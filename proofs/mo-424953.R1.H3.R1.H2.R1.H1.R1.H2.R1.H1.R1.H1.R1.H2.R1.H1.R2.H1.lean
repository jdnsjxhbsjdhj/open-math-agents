import OMAReductions.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

open Set Topology
open scoped BigOperators

namespace OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev GeomReal (m : ℕ) (T : Finset (Finset (Fin m))) : Type :=
  {x : Fin m → ℝ // (∀ v, 0 ≤ x v) ∧ (∑ v, x v = 1) ∧
    ∃ t ∈ T, ∀ v, x v ≠ 0 → v ∈ t}

private noncomputable abbrev affineMap {m : ℕ} {T : Finset (Finset (Fin m))}
    (p : Fin m → E2) (x : GeomReal m T) : E2 :=
  ∑ v : Fin m, x.1 v • p v

private abbrev IsInteriorVertex {m : ℕ} (S : Finset (Finset (Fin m))) (v : Fin m) : Prop :=
  ∃ (d : ℕ) (_ : 3 ≤ d) (cyc : Fin d → Fin m),
    Function.Injective cyc ∧ (∀ k, cyc k ≠ v) ∧
    (∀ t : Finset (Fin m), (t ∈ S ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩})

private abbrev oneSkeleton {m : ℕ} (S : Finset (Finset (Fin m))) : SimpleGraph (Fin m) where
  Adj u v := u ≠ v ∧ ∃ t ∈ S, u ∈ t ∧ v ∈ t
  symm := ⟨fun _ _ ⟨hne, t, ht, hu, hv⟩ => ⟨hne.symm, t, ht, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private abbrev IsSphereTriangulation (m : ℕ) (S : Finset (Finset (Fin m))) : Prop :=
  (∀ t ∈ S, t.card = 3) ∧
  (∀ v : Fin m, IsInteriorVertex S v) ∧
  (oneSkeleton S).Connected ∧
  S.card + 4 = 2 * m

/-! Elementary 2D Cross Product, Segments, and Triangles -/

private lemma e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma norm_sq_E2 (v : E2) : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq]
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  rw [Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_E2 (u v : E2) : @inner ℝ E2 _ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private def cross (a b c : E2) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma cross_cyclic (a b c : E2) : cross a b c = cross b c a := by
  unfold cross; ring

private lemma cross_swap23 (a b c : E2) : cross a b c = -cross a c b := by
  unfold cross; ring

private lemma cross_swap12 (a b c : E2) : cross a b c = -cross b a c := by
  unfold cross; ring

private lemma cross_self_left (a b : E2) : cross a a b = 0 := by
  unfold cross; ring

private lemma cross_self_right (a b : E2) : cross a b b = 0 := by
  unfold cross; ring

private lemma cross_self_mid (a b : E2) : cross a b a = 0 := by
  unfold cross; ring

private lemma cross_affine2 (a b x y : E2) (t : ℝ) :
    cross a b ((1 - t) • x + t • y) = (1 - t) * cross a b x + t * cross a b y := by
  unfold cross
  change (b 0 - a 0) * (((1 - t) * x 1 + t * y 1) - a 1) -
    (b 1 - a 1) * (((1 - t) * x 0 + t * y 0) - a 0) = _
  ring

private lemma cross_affine3 (a b x y z : E2) {α β γ : ℝ} (hsum : α + β + γ = 1) :
    cross a b (α • x + β • y + γ • z) = α * cross a b x + β * cross a b y + γ * cross a b z := by
  unfold cross
  change (b 0 - a 0) * ((α * x 1 + β * y 1 + γ * z 1) - a 1) -
    (b 1 - a 1) * ((α * x 0 + β * y 0 + γ * z 0) - a 0) = _
  have hα : α = 1 - β - γ := by linarith
  subst hα
  ring

private lemma cross_continuous_third (a b : E2) : Continuous (fun q : E2 => cross a b q) := by
  unfold cross
  have h0 : Continuous (fun q : E2 => q 0) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0
  have h1 : Continuous (fun q : E2 => q 1) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1
  exact (continuous_const.mul (h1.sub continuous_const)).sub
    (continuous_const.mul (h0.sub continuous_const))

private lemma barycentric_sum (a b c q : E2) :
    cross b c q + cross c a q + cross a b q = cross a b c := by
  unfold cross; ring

private lemma barycentric_comb (a b c q : E2) (hD : cross a b c ≠ 0) :
    (cross b c q / cross a b c) • a + (cross c a q / cross a b c) • b +
      (cross a b q / cross a b c) • c = q := by
  apply e2_ext
  · change (cross b c q / cross a b c) * a 0 + (cross c a q / cross a b c) * b 0 +
      (cross a b q / cross a b c) * c 0 = q 0
    field_simp [hD]
    unfold cross; ring
  · change (cross b c q / cross a b c) * a 1 + (cross c a q / cross a b c) * b 1 +
      (cross a b q / cross a b c) * c 1 = q 1
    field_simp [hD]
    unfold cross; ring

private lemma barycentric_unique {a b c : E2} (hD : cross a b c ≠ 0)
    {α β γ α' β' γ' : ℝ} (hs : α + β + γ = 1) (hs' : α' + β' + γ' = 1)
    (heq : α • a + β • b + γ • c = α' • a + β' • b + γ' • c) :
    α = α' ∧ β = β' ∧ γ = γ' := by
  have hγ : γ = γ' := by
    have h1 := congrArg (cross a b) heq
    rw [cross_affine3 a b a b c hs, cross_affine3 a b a b c hs',
      cross_self_mid, cross_self_right] at h1
    simp only [mul_zero, zero_add] at h1
    exact mul_right_cancel₀ hD h1
  have hβ : β = β' := by
    have h1 := congrArg (cross c a) heq
    rw [cross_affine3 c a a b c hs, cross_affine3 c a a b c hs',
      cross_self_right, cross_self_mid] at h1
    simp only [mul_zero, zero_add, add_zero] at h1
    have hD' : cross c a b ≠ 0 := by rwa [cross_cyclic]
    exact mul_right_cancel₀ hD' h1
  exact ⟨by linarith, hβ, hγ⟩

/-- Open line segment between `a` and `b`. -/
private def openSeg (a b : E2) : Set E2 :=
  {q | ∃ t : ℝ, 0 < t ∧ t < 1 ∧ q = (1 - t) • a + t • b}

/-- Closed line segment between `a` and `b`. -/
private def closedSeg (a b : E2) : Set E2 :=
  {q | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ q = (1 - t) • a + t • b}

private lemma openSeg_symm (a b : E2) : openSeg a b = openSeg b a := by
  ext q
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

private lemma closedSeg_symm (a b : E2) : closedSeg a b = closedSeg b a := by
  ext q
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
  · rintro ⟨t, ht0, ht1, rfl⟩
    refine ⟨1 - t, by linarith, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

private lemma openSeg_subset_closedSeg (a b : E2) : openSeg a b ⊆ closedSeg a b :=
  fun _ ⟨t, ht0, ht1, hq⟩ => ⟨t, ht0.le, ht1.le, hq⟩

private lemma left_mem_closedSeg (a b : E2) : a ∈ closedSeg a b :=
  ⟨0, le_rfl, by norm_num, by simp⟩

private lemma right_mem_closedSeg (a b : E2) : b ∈ closedSeg a b :=
  ⟨1, by norm_num, le_rfl, by simp⟩

private lemma mem_closedSeg_iff (a b q : E2) :
    q ∈ closedSeg a b ↔ q ∈ openSeg a b ∨ q = a ∨ q = b := by
  constructor
  · rintro ⟨t, ht0, ht1, rfl⟩
    by_cases h0 : t = 0
    · right; left; subst h0; simp
    · by_cases h1 : t = 1
      · right; right; subst h1; simp
      · left; exact ⟨t, lt_of_le_of_ne ht0 (Ne.symm h0), lt_of_le_of_ne ht1 h1, rfl⟩
  · rintro (h | h | h)
    · exact openSeg_subset_closedSeg a b h
    · exact h ▸ left_mem_closedSeg a b
    · exact h ▸ right_mem_closedSeg a b

private lemma isCompact_closedSeg (a b : E2) : IsCompact (closedSeg a b) := by
  have heq : closedSeg a b = (fun t : ℝ => (1 - t) • a + t • b) '' Set.Icc 0 1 := by
    ext q
    simp only [closedSeg, mem_ofPred_eq, mem_image, mem_Icc]
    constructor
    · rintro ⟨t, h0, h1, rfl⟩; exact ⟨t, ⟨h0, h1⟩, rfl⟩
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩; exact ⟨t, h0, h1, rfl⟩
  rw [heq]
  exact isCompact_Icc.image (((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const))

private lemma isClosed_closedSeg (a b : E2) : IsClosed (closedSeg a b) :=
  (isCompact_closedSeg a b).isClosed

private lemma cross_eq_zero_of_mem_closedSeg {a b q : E2} (hq : q ∈ closedSeg a b) :
    cross a b q = 0 := by
  obtain ⟨t, _, _, rfl⟩ := hq
  rw [cross_affine2, cross_self_mid, cross_self_right, mul_zero, mul_zero, add_zero]

private lemma cross_eq_zero_of_mem_openSeg {a b q : E2} (hq : q ∈ openSeg a b) :
    cross a b q = 0 :=
  cross_eq_zero_of_mem_closedSeg (openSeg_subset_closedSeg a b hq)

private lemma closedSeg_subset_closedSeg {a b c d : E2}
    (hc : c ∈ closedSeg a b) (hd : d ∈ closedSeg a b) :
    closedSeg c d ⊆ closedSeg a b := by
  obtain ⟨tc, htc0, htc1, rfl⟩ := hc
  obtain ⟨td, htd0, htd1, rfl⟩ := hd
  rintro _ ⟨s, hs0, hs1, rfl⟩
  refine ⟨(1 - s) * tc + s * td, by nlinarith, by nlinarith, ?_⟩
  apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

private lemma openSeg_subset_openSeg_of_mem_closedSeg {a b c d : E2}
    (hc : c ∈ closedSeg a b) (hd : d ∈ closedSeg a b) (hcd : c ≠ d) :
    openSeg c d ⊆ openSeg a b := by
  obtain ⟨tc, htc0, htc1, rfl⟩ := hc
  obtain ⟨td, htd0, htd1, rfl⟩ := hd
  have hne : tc ≠ td := fun h => hcd (by rw [h])
  rintro _ ⟨s, hs0, hs1, rfl⟩
  refine ⟨(1 - s) * tc + s * td, ?_, ?_, ?_⟩
  · rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  · rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  · apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

/-- Open triangle with vertices `a, b, c`. -/
private def triOpen (a b c : E2) : Set E2 :=
  {q | ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧ q = α • a + β • b + γ • c}

/-- Closed triangle with vertices `a, b, c`. -/
private def triClosed (a b c : E2) : Set E2 :=
  {q | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ q = α • a + β • b + γ • c}

private lemma mem_triOpen_iff {a b c : E2} (hpos : 0 < cross a b c) (q : E2) :
    q ∈ triOpen a b c ↔ 0 < cross a b q ∧ 0 < cross b c q ∧ 0 < cross c a q := by
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [cross_affine3 a b a b c hsum, cross_self_mid, cross_self_right]
      simp only [mul_zero, zero_add]; exact mul_pos hγ hpos
    · rw [cross_affine3 b c a b c hsum, cross_self_mid, cross_self_right, ← cross_cyclic]
      simp only [mul_zero, add_zero]; exact mul_pos hα hpos
    · rw [cross_affine3 c a a b c hsum, cross_self_right, cross_self_mid, cross_cyclic c a b]
      simp only [mul_zero, zero_add, add_zero]; exact mul_pos hβ hpos
  · rintro ⟨h1, h2, h3⟩
    refine ⟨cross b c q / cross a b c, cross c a q / cross a b c, cross a b q / cross a b c,
      div_pos h2 hpos, div_pos h3 hpos, div_pos h1 hpos, ?_, (barycentric_comb a b c q hpos.ne').symm⟩
    rw [← add_div, ← add_div, barycentric_sum, div_self hpos.ne']

private lemma mem_triClosed_iff {a b c : E2} (hpos : 0 < cross a b c) (q : E2) :
    q ∈ triClosed a b c ↔ 0 ≤ cross a b q ∧ 0 ≤ cross b c q ∧ 0 ≤ cross c a q := by
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [cross_affine3 a b a b c hsum, cross_self_mid, cross_self_right]
      simp only [mul_zero, zero_add]; exact mul_nonneg hγ hpos.le
    · rw [cross_affine3 b c a b c hsum, cross_self_mid, cross_self_right, ← cross_cyclic]
      simp only [mul_zero, add_zero]; exact mul_nonneg hα hpos.le
    · rw [cross_affine3 c a a b c hsum, cross_self_right, cross_self_mid, cross_cyclic c a b]
      simp only [mul_zero, zero_add, add_zero]; exact mul_nonneg hβ hpos.le
  · rintro ⟨h1, h2, h3⟩
    refine ⟨cross b c q / cross a b c, cross c a q / cross a b c, cross a b q / cross a b c,
      div_nonneg h2 hpos.le, div_nonneg h3 hpos.le, div_nonneg h1 hpos.le, ?_,
      (barycentric_comb a b c q hpos.ne').symm⟩
    rw [← add_div, ← add_div, barycentric_sum, div_self hpos.ne']

private lemma triOpen_subset_triClosed (a b c : E2) : triOpen a b c ⊆ triClosed a b c :=
  fun _ ⟨α, β, γ, hα, hβ, hγ, hs, hq⟩ => ⟨α, β, γ, hα.le, hβ.le, hγ.le, hs, hq⟩

private lemma isOpen_triOpen {a b c : E2} (hpos : 0 < cross a b c) : IsOpen (triOpen a b c) := by
  have heq : triOpen a b c =
      {q | 0 < cross a b q} ∩ ({q | 0 < cross b c q} ∩ {q | 0 < cross c a q}) := by
    ext q; exact mem_triOpen_iff hpos q
  rw [heq]
  exact (isOpen_lt continuous_const (cross_continuous_third a b)).inter
    ((isOpen_lt continuous_const (cross_continuous_third b c)).inter
      (isOpen_lt continuous_const (cross_continuous_third c a)))

private lemma isClosed_triClosed {a b c : E2} (hpos : 0 < cross a b c) : IsClosed (triClosed a b c) := by
  have heq : triClosed a b c =
      {q | 0 ≤ cross a b q} ∩ ({q | 0 ≤ cross b c q} ∩ {q | 0 ≤ cross c a q}) := by
    ext q; exact mem_triClosed_iff hpos q
  rw [heq]
  exact (isClosed_le continuous_const (cross_continuous_third a b)).inter
    ((isClosed_le continuous_const (cross_continuous_third b c)).inter
      (isClosed_le continuous_const (cross_continuous_third c a)))

private lemma triClosed_convex (a b c : E2) : Convex ℝ (triClosed a b c) := by
  rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩ y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩
    s t hs ht hst
  refine ⟨s * α₁ + t * α₂, s * β₁ + t * β₂, s * γ₁ + t * γ₂,
    by positivity, by positivity, by positivity, by nlinarith, ?_⟩
  apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

private lemma triOpen_convex (a b c : E2) : Convex ℝ (triOpen a b c) := by
  rintro x ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩ y ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩
    s t hs ht hst
  have hpos_st : 0 < s ∨ 0 < t := by
    rcases eq_or_lt_of_le hs with rfl | hs'
    · right; linarith
    · left; exact hs'
  refine ⟨s * α₁ + t * α₂, s * β₁ + t * β₂, s * γ₁ + t * γ₂, ?_, ?_, ?_, by nlinarith, ?_⟩
  · rcases hpos_st with h | h <;> nlinarith
  · rcases hpos_st with h | h <;> nlinarith
  · rcases hpos_st with h | h <;> nlinarith
  · apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

private lemma triOpen_perm_swap23 (a b c : E2) : triOpen a b c = triOpen a c b := by
  ext q
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    refine ⟨α, γ, β, hα, hγ, hβ, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    refine ⟨α, γ, β, hα, hγ, hβ, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

private lemma triOpen_perm_cyclic (a b c : E2) : triOpen a b c = triOpen b c a := by
  ext q
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    refine ⟨β, γ, α, hβ, hγ, hα, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    refine ⟨γ, α, β, hγ, hα, hβ, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

private lemma triClosed_perm_swap23 (a b c : E2) : triClosed a b c = triClosed a c b := by
  ext q
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    refine ⟨α, γ, β, hα, hγ, hβ, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    refine ⟨α, γ, β, hα, hγ, hβ, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

private lemma triClosed_perm_cyclic (a b c : E2) : triClosed a b c = triClosed b c a := by
  ext q
  constructor
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    refine ⟨β, γ, α, hβ, hγ, hα, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
  · rintro ⟨α, β, γ, hα, hβ, hγ, hs, rfl⟩
    refine ⟨γ, α, β, hγ, hα, hβ, by linarith, ?_⟩
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

private lemma triOpen_subset_triOpen_of_mem_triClosed {a b c w : E2}
    (hpos : 0 < cross a b c) (hw : w ∈ triClosed a b c) (hwpos : 0 < cross a b w) :
    triOpen a b w ⊆ triOpen a b c := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hw
  have hγpos : 0 < γ := by
    rw [cross_affine3 a b a b c hsum, cross_self_mid, cross_self_right] at hwpos
    simp only [mul_zero, zero_add] at hwpos
    nlinarith
  rintro q ⟨u, v, s, hu, hv, hs, hqsum, rfl⟩
  refine ⟨u + s * α, v + s * β, s * γ, by nlinarith, by nlinarith, mul_pos hs hγpos,
    by nlinarith, ?_⟩
  apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)

private lemma mem_triClosed_bdry_cases {a b c q : E2} (hq : q ∈ triClosed a b c)
    (hnot : q ∉ triOpen a b c) :
    q ∈ closedSeg a b ∨ q ∈ closedSeg b c ∨ q ∈ closedSeg c a := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hq
  by_cases hα0 : α = 0
  · right; left; refine ⟨γ, hγ, by linarith, ?_⟩
    have hβ' : β = 1 - γ := by linarith
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hα0, hβ']; ring)
  · by_cases hβ0 : β = 0
    · right; right; refine ⟨α, hα, by linarith, ?_⟩
      have hγ' : γ = 1 - α := by linarith
      apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hβ0, hγ']; ring)
    · by_cases hγ0 : γ = 0
      · left; refine ⟨β, hβ, by linarith, ?_⟩
        have hα' : α = 1 - β := by linarith
        apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hγ0, hα']; ring)
      · exact absurd ⟨α, β, γ, lt_of_le_of_ne hα (Ne.symm hα0), lt_of_le_of_ne hβ (Ne.symm hβ0),
          lt_of_le_of_ne hγ (Ne.symm hγ0), hsum, rfl⟩ hnot

private lemma openSeg_enters_triOpen {a b c x y q : E2} (hpos : 0 < cross a b c)
    (hq1 : q ∈ openSeg a c) (hq2 : q ∈ openSeg x y) (hnc : cross a c x ≠ 0) :
    (openSeg x y ∩ triOpen a b c).Nonempty := by
  obtain ⟨t, ht0, ht1, hqt⟩ := hq2
  have hcx0 : cross a c q = 0 := cross_eq_zero_of_mem_openSeg hq1
  have hrel : (1 - t) * cross a c x + t * cross a c y = 0 := by
    rw [← cross_affine2 a c x y t, ← hqt, hcx0]
  have hcross_sign : cross a c x < 0 ∨ cross a c y < 0 := by
    rcases lt_or_gt_of_ne hnc with hlt | hgt
    · exact Or.inl hlt
    · right; nlinarith
  have hq_ab : 0 < cross a b q := by
    obtain ⟨s, hs0, hs1, rfl⟩ := hq1
    rw [cross_affine2 a b a c s, cross_self_mid, mul_zero, zero_add]
    exact mul_pos hs0 hpos
  have hq_bc : 0 < cross b c q := by
    obtain ⟨s, hs0, hs1, rfl⟩ := hq1
    rw [cross_affine2 b c a c s, cross_self_right, mul_zero, add_zero, ← cross_cyclic]
    exact mul_pos (by linarith) hpos
  -- Walk slightly from `q` toward whichever of `x` or `y` has `cross a c < 0` (i.e. `cross c a > 0`).
  rcases hcross_sign with hx | hy
  · let f : ℝ → E2 := fun s => (1 - s) • q + s • x
    have hf_cont : Continuous f :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    have hf0 : f 0 = q := by simp [f]
    have hab_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < cross a b (f s) :=
      ((cross_continuous_third a b).comp hf_cont).continuousAt.eventually (by change ∀ᶠ y in 𝓝 (cross a b (f 0)), 0 < y; rw [hf0]; exact lt_mem_nhds hq_ab)
    have hbc_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < cross b c (f s) :=
      ((cross_continuous_third b c).comp hf_cont).continuousAt.eventually (by change ∀ᶠ y in 𝓝 (cross b c (f 0)), 0 < y; rw [hf0]; exact lt_mem_nhds hq_bc)
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hab_nhds.and hbc_nhds)
    let ε : ℝ := min (δ / 2) (1 / 2)
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hεδ : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ⟨h1, h2⟩ := hδ_prop hεδ
    refine ⟨f ε, ?_, (mem_triOpen_iff hpos (f ε)).mpr ⟨h1, h2, ?_⟩⟩
    · refine ⟨(1 - ε) * t, by nlinarith, by nlinarith, ?_⟩
      dsimp only [f]; rw [hqt]
      apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
    · rw [cross_swap12, cross_affine2 a c q x ε, hcx0, mul_zero, zero_add]
      nlinarith
  · let f : ℝ → E2 := fun s => (1 - s) • q + s • y
    have hf_cont : Continuous f :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    have hf0 : f 0 = q := by simp [f]
    have hab_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < cross a b (f s) :=
      ((cross_continuous_third a b).comp hf_cont).continuousAt.eventually (by change ∀ᶠ y in 𝓝 (cross a b (f 0)), 0 < y; rw [hf0]; exact lt_mem_nhds hq_ab)
    have hbc_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < cross b c (f s) :=
      ((cross_continuous_third b c).comp hf_cont).continuousAt.eventually (by change ∀ᶠ y in 𝓝 (cross b c (f 0)), 0 < y; rw [hf0]; exact lt_mem_nhds hq_bc)
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hab_nhds.and hbc_nhds)
    let ε : ℝ := min (δ / 2) (1 / 2)
    have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hεδ : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have ⟨h1, h2⟩ := hδ_prop hεδ
    refine ⟨f ε, ?_, (mem_triOpen_iff hpos (f ε)).mpr ⟨h1, h2, ?_⟩⟩
    · refine ⟨t + ε * (1 - t), by nlinarith, by nlinarith, ?_⟩
      dsimp only [f]; rw [hqt]
      apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
    · rw [cross_swap12, cross_affine2 a c q y ε, hcx0, mul_zero, zero_add]
      nlinarith

/-- If two collinear open segments intersect and neither endpoint lies in the other open segment,
they have the same endpoint set. -/
private lemma collinear_openSeg_inter_eq {a b x y : E2} (hab : a ≠ b) (hxy : x ≠ y)
    (hx : cross a b x = 0) (hy : cross a b y = 0)
    (hint : (openSeg a b ∩ openSeg x y).Nonempty)
    (hna : a ∉ openSeg x y) (hnb : b ∉ openSeg x y)
    (hnx : x ∉ openSeg a b) (hny : y ∉ openSeg a b) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have hparam : ∀ p : E2, cross a b p = 0 → ∃ s : ℝ, p = (1 - s) • a + s • b := by
    intro p hp
    have hd : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    by_cases h0 : b 0 - a 0 ≠ 0
    · refine ⟨(p 0 - a 0) / (b 0 - a 0), e2_ext ?_ ?_⟩
      · change p 0 = (1 - (p 0 - a 0) / (b 0 - a 0)) * a 0 + ((p 0 - a 0) / (b 0 - a 0)) * b 0
        field_simp [h0]; ring
      · change p 1 = (1 - (p 0 - a 0) / (b 0 - a 0)) * a 1 + ((p 0 - a 0) / (b 0 - a 0)) * b 1
        unfold cross at hp
        field_simp [h0]; linarith
    · push_neg at h0
      have h1 : b 1 - a 1 ≠ 0 := fun h1' => hd (e2_ext h0 h1')
      have hp0 : p 0 - a 0 = 0 := by
        unfold cross at hp
        rw [h0, zero_mul, zero_sub, neg_eq_zero] at hp
        exact (mul_eq_zero.mp hp).resolve_left h1
      refine ⟨(p 1 - a 1) / (b 1 - a 1), e2_ext ?_ ?_⟩
      · change p 0 = (1 - (p 1 - a 1) / (b 1 - a 1)) * a 0 + ((p 1 - a 1) / (b 1 - a 1)) * b 0
        have ha : b 0 = a 0 := by linarith
        have hp' : p 0 = a 0 := by linarith
        rw [ha, hp']; ring
      · change p 1 = (1 - (p 1 - a 1) / (b 1 - a 1)) * a 1 + ((p 1 - a 1) / (b 1 - a 1)) * b 1
        field_simp [h1]; ring
  obtain ⟨sx, hsx⟩ := hparam x hx
  obtain ⟨sy, hsy⟩ := hparam y hy
  have hsne : sx ≠ sy := fun h => hxy (by rw [hsx, hsy, h])
  have hmem_ab : ∀ r : ℝ, ((1 - r) • a + r • b ∈ openSeg a b) ↔ (0 < r ∧ r < 1) := by
    intro r
    constructor
    · rintro ⟨t, ht0, ht1, heq⟩
      have hrt : r = t := by
        have hdiff : (r - t) • (b - a) = 0 := by
          apply e2_ext
          · have h0 := congrArg (fun v : E2 => v 0) heq
            change (1 - r) * a 0 + r * b 0 = (1 - t) * a 0 + t * b 0 at h0
            change (r - t) * (b 0 - a 0) = 0; linarith
          · have h1 := congrArg (fun v : E2 => v 1) heq
            change (1 - r) * a 1 + r * b 1 = (1 - t) * a 1 + t * b 1 at h1
            change (r - t) * (b 1 - a 1) = 0; linarith
        rcases smul_eq_zero.mp hdiff with h0 | h0
        · linarith
        · exact absurd (sub_eq_zero.mp h0).symm hab
      exact hrt ▸ ⟨ht0, ht1⟩
    · rintro ⟨hr0, hr1⟩
      exact ⟨r, hr0, hr1, rfl⟩
  have hmem_xy : ∀ r : ℝ, ((1 - r) • a + r • b ∈ openSeg x y) ↔
      (min sx sy < r ∧ r < max sx sy) := by
    intro r
    constructor
    · rintro ⟨t, ht0, ht1, heq⟩
      rw [hsx, hsy] at heq
      have hr : r = (1 - t) * sx + t * sy := by
        have hdiff : (r - ((1 - t) * sx + t * sy)) • (b - a) = 0 := by
          apply e2_ext
          · have h0 := congrArg (fun v : E2 => v 0) heq
            change (1 - r) * a 0 + r * b 0 =
              (1 - t) * ((1 - sx) * a 0 + sx * b 0) + t * ((1 - sy) * a 0 + sy * b 0) at h0
            change (r - ((1 - t) * sx + t * sy)) * (b 0 - a 0) = 0; linarith
          · have h1 := congrArg (fun v : E2 => v 1) heq
            change (1 - r) * a 1 + r * b 1 =
              (1 - t) * ((1 - sx) * a 1 + sx * b 1) + t * ((1 - sy) * a 1 + sy * b 1) at h1
            change (r - ((1 - t) * sx + t * sy)) * (b 1 - a 1) = 0; linarith
        rcases smul_eq_zero.mp hdiff with h0 | h0
        · linarith
        · exact absurd (sub_eq_zero.mp h0).symm hab
      rw [hr]
      rcases lt_or_gt_of_ne hsne with hlt | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le]; constructor <;> nlinarith
      · rw [min_eq_right hgt.le, max_eq_left hgt.le]; constructor <;> nlinarith
    · rintro ⟨hmin, hmax⟩
      refine ⟨(r - sx) / (sy - sx), ?_, ?_, ?_⟩
      · rcases lt_or_gt_of_ne hsne with hlt | hgt
        · rw [min_eq_left hlt.le] at hmin; exact div_pos (by linarith) (by linarith)
        · rw [max_eq_left hgt.le] at hmax; exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · rcases lt_or_gt_of_ne hsne with hlt | hgt
        · rw [max_eq_right hlt.le] at hmax; rw [div_lt_one (by linarith)]; linarith
        · rw [min_eq_right hgt.le] at hmin
          have hneg : sy - sx < 0 := by linarith
          rw [div_lt_one_of_neg hneg]; linarith
      · rw [hsx, hsy]
        have hne' : sy - sx ≠ 0 := sub_ne_zero.mpr hsne.symm
        apply e2_ext
        · change (1 - r) * a 0 + r * b 0 =
            (1 - (r - sx) / (sy - sx)) * ((1 - sx) * a 0 + sx * b 0) +
              ((r - sx) / (sy - sx)) * ((1 - sy) * a 0 + sy * b 0)
          field_simp [hne']; ring
        · change (1 - r) * a 1 + r * b 1 =
            (1 - (r - sx) / (sy - sx)) * ((1 - sx) * a 1 + sx * b 1) +
              ((r - sx) / (sy - sx)) * ((1 - sy) * a 1 + sy * b 1)
          field_simp [hne']; ring
  obtain ⟨q, hqab, hqxy⟩ := hint
  obtain ⟨r, hr0, hr1, rfl⟩ := hqab
  obtain ⟨hrmin, hrmax⟩ := (hmem_xy r).mp hqxy
  have ha_not : ¬ (min sx sy < 0 ∧ 0 < max sx sy) := fun h =>
    hna ((hmem_xy 0).mpr h |> fun hm => by simpa using hm)
  have hb_not : ¬ (min sx sy < 1 ∧ 1 < max sx sy) := fun h =>
    hnb ((hmem_xy 1).mpr h |> fun hm => by simpa using hm)
  have hx_not : ¬ (0 < sx ∧ sx < 1) := fun h => hnx (hsx ▸ (hmem_ab sx).mpr h)
  have hy_not : ¬ (0 < sy ∧ sy < 1) := fun h => hny (hsy ▸ (hmem_ab sy).mpr h)
  have hmin0 : min sx sy = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact ha_not ⟨hlt, lt_trans hr0 hrmax⟩
    · rcases min_choice sx sy with hm | hm
      · exact hx_not ⟨hm ▸ hgt, hm ▸ lt_trans hrmin hr1⟩
      · exact hy_not ⟨hm ▸ hgt, hm ▸ lt_trans hrmin hr1⟩
  have hmax1 : max sx sy = 1 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rcases max_choice sx sy with hm | hm
      · exact hx_not ⟨hm ▸ lt_trans hr0 hrmax, hm ▸ hlt⟩
      · exact hy_not ⟨hm ▸ lt_trans hr0 hrmax, hm ▸ hlt⟩
    · exact hb_not ⟨lt_trans hrmin hr1, hgt⟩
  rcases lt_or_gt_of_ne hsne with hlt | hgt
  · rw [min_eq_left hlt.le] at hmin0
    rw [max_eq_right hlt.le] at hmax1
    left; exact ⟨by rw [hsx, hmin0]; simp, by rw [hsy, hmax1]; simp⟩
  · rw [min_eq_right hgt.le] at hmin0
    rw [max_eq_left hgt.le] at hmax1
    right; exact ⟨by rw [hsy, hmin0]; simp, by rw [hsx, hmax1]; simp⟩

/-! Complex-Argument Angle Helpers -/

private def toC (v : E2) : ℂ := ⟨v 0, v 1⟩

private lemma toC_ne_zero {v : E2} (hv : v ≠ 0) : toC v ≠ 0 := by
  intro h
  exact hv (e2_ext (congrArg Complex.re h) (congrArg Complex.im h))

private lemma norm_toC (v : E2) : ‖toC v‖ = ‖v‖ := by
  have hsq : ‖toC v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_E2, Complex.sq_norm, Complex.normSq_apply]
    change v 0 * v 0 + v 1 * v 1 = (v 0) ^ 2 + (v 1) ^ 2
    ring
  nlinarith [norm_nonneg (toC v), norm_nonneg v]

private lemma cross_zero_eq_sin_arg (u v : E2) :
    cross 0 u v = ‖u‖ * ‖v‖ * Real.sin (Complex.arg (toC v) - Complex.arg (toC u)) := by
  have hu0 : ‖toC u‖ * Real.cos (Complex.arg (toC u)) = u 0 := Complex.norm_mul_cos_arg (toC u)
  have hu1 : ‖toC u‖ * Real.sin (Complex.arg (toC u)) = u 1 := Complex.norm_mul_sin_arg (toC u)
  have hv0 : ‖toC v‖ * Real.cos (Complex.arg (toC v)) = v 0 := Complex.norm_mul_cos_arg (toC v)
  have hv1 : ‖toC v‖ * Real.sin (Complex.arg (toC v)) = v 1 := Complex.norm_mul_sin_arg (toC v)
  rw [norm_toC] at hu0 hu1 hv0 hv1
  unfold cross
  rw [Real.sin_sub]
  change (u 0 - 0) * (v 1 - 0) - (u 1 - 0) * (v 0 - 0) = _
  rw [← hu0, ← hu1, ← hv0, ← hv1]
  ring

private lemma inner_eq_cos_arg (u v : E2) :
    @inner ℝ E2 _ u v = ‖u‖ * ‖v‖ * Real.cos (Complex.arg (toC v) - Complex.arg (toC u)) := by
  have hu0 : ‖toC u‖ * Real.cos (Complex.arg (toC u)) = u 0 := Complex.norm_mul_cos_arg (toC u)
  have hu1 : ‖toC u‖ * Real.sin (Complex.arg (toC u)) = u 1 := Complex.norm_mul_sin_arg (toC u)
  have hv0 : ‖toC v‖ * Real.cos (Complex.arg (toC v)) = v 0 := Complex.norm_mul_cos_arg (toC v)
  have hv1 : ‖toC v‖ * Real.sin (Complex.arg (toC v)) = v 1 := Complex.norm_mul_sin_arg (toC v)
  rw [norm_toC] at hu0 hu1 hv0 hv1
  rw [inner_E2, Real.cos_sub, ← hu0, ← hu1, ← hv0, ← hv1]
  ring

private noncomputable def ccwAngleDiff (θ₁ θ₂ : ℝ) : ℝ :=
  if θ₁ < θ₂ then θ₂ - θ₁ else θ₂ - θ₁ + 2 * Real.pi

private lemma ccwAngleDiff_eq_angle {u v : E2} (hu : u ≠ 0) (hv : v ≠ 0)
    (hpos : 0 < cross 0 u v) :
    ccwAngleDiff (Complex.arg (toC u)) (Complex.arg (toC v)) = InnerProductGeometry.angle u v ∧
      0 < ccwAngleDiff (Complex.arg (toC u)) (Complex.arg (toC v)) ∧
      ccwAngleDiff (Complex.arg (toC u)) (Complex.arg (toC v)) < Real.pi := by
  set θ₁ := Complex.arg (toC u)
  set θ₂ := Complex.arg (toC v)
  have hθ₁_lo : -Real.pi < θ₁ := Complex.neg_pi_lt_arg (toC u)
  have hθ₁_hi : θ₁ ≤ Real.pi := Complex.arg_le_pi (toC u)
  have hθ₂_lo : -Real.pi < θ₂ := Complex.neg_pi_lt_arg (toC v)
  have hθ₂_hi : θ₂ ≤ Real.pi := Complex.arg_le_pi (toC v)
  have hsin : 0 < Real.sin (θ₂ - θ₁) := by
    rw [cross_zero_eq_sin_arg] at hpos
    have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    nlinarith [mul_pos hnu hnv]
  set δ := ccwAngleDiff θ₁ θ₂
  have hδ_bounds : 0 < δ ∧ δ < Real.pi := by
    dsimp only [δ, ccwAngleDiff]
    split_ifs with hlt
    · refine ⟨by linarith, ?_⟩
      by_contra hge
      push_neg at hge
      have h1 : θ₂ - θ₁ ≤ 2 * Real.pi := by linarith
      have hsin_le : Real.sin (θ₂ - θ₁) ≤ 0 := by
        have hsub : Real.sin (θ₂ - θ₁) = -Real.sin (θ₂ - θ₁ - Real.pi) := by
          rw [Real.sin_sub_pi]; ring
        rw [hsub]
        have hnn : 0 ≤ Real.sin (θ₂ - θ₁ - Real.pi) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      linarith
    · push_neg at hlt
      have hlt' : θ₂ - θ₁ < -Real.pi := by
        by_contra hge
        push_neg at hge
        have hsin_le : Real.sin (θ₂ - θ₁) ≤ 0 := by
          have hsub : Real.sin (θ₂ - θ₁) = -Real.sin (-(θ₂ - θ₁)) := by rw [Real.sin_neg]; ring
          rw [hsub]
          have hnn : 0 ≤ Real.sin (-(θ₂ - θ₁)) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
          linarith
        linarith
      exact ⟨by linarith, by linarith⟩
  have hcos : Real.cos δ = Real.cos (θ₂ - θ₁) := by
    dsimp only [δ, ccwAngleDiff]
    split_ifs
    · rfl
    · exact Real.cos_add_two_pi (θ₂ - θ₁)
  have hang : InnerProductGeometry.angle u v = δ := by
    rw [InnerProductGeometry.angle, inner_eq_cos_arg]
    have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hdiv : ‖u‖ * ‖v‖ * Real.cos (θ₂ - θ₁) / (‖u‖ * ‖v‖) = Real.cos δ := by
      rw [hcos, mul_div_cancel_left₀ _ (mul_ne_zero hnu hnv)]
    rw [hdiv, Real.arccos_cos hδ_bounds.1.le hδ_bounds.2.le]
  exact ⟨hang.symm, hδ_bounds.1, hδ_bounds.2⟩

private lemma same_ray_of_arg_eq {u v : E2} (hu : u ≠ 0) (hv : v ≠ 0)
    (harg : Complex.arg (toC u) = Complex.arg (toC v)) :
    v = (‖v‖ / ‖u‖) • u := by
  have hu0 : ‖u‖ * Real.cos (Complex.arg (toC u)) = u 0 := by
    rw [← norm_toC]; exact Complex.norm_mul_cos_arg (toC u)
  have hu1 : ‖u‖ * Real.sin (Complex.arg (toC u)) = u 1 := by
    rw [← norm_toC]; exact Complex.norm_mul_sin_arg (toC u)
  have hv0 : ‖v‖ * Real.cos (Complex.arg (toC v)) = v 0 := by
    rw [← norm_toC]; exact Complex.norm_mul_cos_arg (toC v)
  have hv1 : ‖v‖ * Real.sin (Complex.arg (toC v)) = v 1 := by
    rw [← norm_toC]; exact Complex.norm_mul_sin_arg (toC v)
  have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  apply e2_ext
  · change v 0 = (‖v‖ / ‖u‖) * u 0
    rw [← hv0, ← hu0, harg]; field_simp [hnu]
  · change v 1 = (‖v‖ / ‖u‖) * u 1
    rw [← hv1, ← hu1, harg]; field_simp [hnu]

/-! Good Non-Crossing Edge Sets and Maximal Completion -/

private def IsGood {m' : ℕ} (p' : Fin m' → E2) (E : Finset (Finset (Fin m'))) : Prop :=
  (∀ e ∈ E, e.card = 2) ∧
  (∀ u v : Fin m', ({u, v} : Finset (Fin m')) ∈ E →
    ∀ w : Fin m', w ≠ u → w ≠ v → p' w ∉ openSeg (p' u) (p' v)) ∧
  (∀ u₁ v₁ u₂ v₂ : Fin m', ({u₁, v₁} : Finset (Fin m')) ∈ E → ({u₂, v₂} : Finset (Fin m')) ∈ E →
    ({u₁, v₁} : Finset (Fin m')) ≠ {u₂, v₂} →
    Disjoint (openSeg (p' u₁) (p' v₁)) (openSeg (p' u₂) (p' v₂)))

private lemma closedSeg_inter_of_isGood {m' : ℕ} {p' : Fin m' → E2} (hp' : Function.Injective p')
    {E : Finset (Finset (Fin m'))} (hE : IsGood p' E)
    {u₁ v₁ u₂ v₂ : Fin m'} (he₁ : ({u₁, v₁} : Finset (Fin m')) ∈ E)
    (he₂ : ({u₂, v₂} : Finset (Fin m')) ∈ E)
    (hne : ({u₁, v₁} : Finset (Fin m')) ≠ {u₂, v₂})
    {q : E2} (hq₁ : q ∈ closedSeg (p' u₁) (p' v₁)) (hq₂ : q ∈ closedSeg (p' u₂) (p' v₂)) :
    ∃ w : Fin m', w ∈ ({u₁, v₁} : Finset (Fin m')) ∧ w ∈ ({u₂, v₂} : Finset (Fin m')) ∧ q = p' w := by
  rw [mem_closedSeg_iff] at hq₁ hq₂
  rcases hq₁ with ho₁ | rfl | rfl
  · rcases hq₂ with ho₂ | rfl | rfl
    · exact absurd ho₂ (Set.disjoint_left.mp (hE.2.2 u₁ v₁ u₂ v₂ he₁ he₂ hne) ho₁)
    · by_cases hmem : u₂ ∈ ({u₁, v₁} : Finset (Fin m'))
      · exact ⟨u₂, hmem, by simp, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        exact absurd ho₁ (hE.2.1 u₁ v₁ he₁ u₂ hmem.1 hmem.2)
    · by_cases hmem : v₂ ∈ ({u₁, v₁} : Finset (Fin m'))
      · exact ⟨v₂, hmem, by simp, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        exact absurd ho₁ (hE.2.1 u₁ v₁ he₁ v₂ hmem.1 hmem.2)
  · rcases hq₂ with ho₂ | heq | heq
    · by_cases hmem : u₁ ∈ ({u₂, v₂} : Finset (Fin m'))
      · exact ⟨u₁, by simp, hmem, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        exact absurd ho₂ (hE.2.1 u₂ v₂ he₂ u₁ hmem.1 hmem.2)
    · exact ⟨u₁, by simp, by rw [hp' heq]; simp, rfl⟩
    · exact ⟨u₁, by simp, by rw [hp' heq]; simp, rfl⟩
  · rcases hq₂ with ho₂ | heq | heq
    · by_cases hmem : v₁ ∈ ({u₂, v₂} : Finset (Fin m'))
      · exact ⟨v₁, by simp, hmem, rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
        exact absurd ho₂ (hE.2.1 u₂ v₂ he₂ v₁ hmem.1 hmem.2)
    · exact ⟨v₁, by simp, by rw [hp' heq]; simp, rfl⟩
    · exact ⟨v₁, by simp, by rw [hp' heq]; simp, rfl⟩

private lemma pair_ne_of_mem {m' : ℕ} {E : Finset (Finset (Fin m'))} (hcard : ∀ e ∈ E, e.card = 2)
    {u v : Fin m'} (huv : ({u, v} : Finset (Fin m')) ∈ E) : u ≠ v := by
  intro h
  subst h
  have := hcard {u} (by simpa using huv)
  simp at this

/-! Left-Clear Vertices and Empty Triangles on the Left of Directed Edges -/

private def GoodPt {m' : ℕ} (p' : Fin m' → E2) (E : Finset (Finset (Fin m')))
    (u v : Fin m') (z : E2) : Prop :=
  0 < cross (p' u) (p' v) z ∧
  ∀ a b : Fin m', ({a, b} : Finset (Fin m')) ∈ E →
    Disjoint (closedSeg (p' a) (p' b)) (triOpen (p' u) (p' v) z)

private lemma mem_triClosed_of_tendsto_triOpen {u v z dir : E2} {δ : ℕ → ℝ} {q : ℕ → E2} {qstar : E2}
    (hpos : 0 < cross u v z)
    (hδ : Filter.Tendsto δ Filter.atTop (𝓝 0))
    (hq : Filter.Tendsto q Filter.atTop (𝓝 qstar))
    (hmem : ∀ n, q n ∈ triOpen u v (z + δ n • dir)) :
    qstar ∈ triClosed u v z := by
  have hz_tend : Filter.Tendsto (fun n => z + δ n • dir) Filter.atTop (𝓝 z) := by
    simpa using tendsto_const_nhds.add (hδ.smul_const dir)
  have hpos_ev : ∀ᶠ n in Filter.atTop, 0 < cross u v (z + δ n • dir) :=
    ((cross_continuous_third u v).continuousAt.tendsto.comp hz_tend).eventually (lt_mem_nhds hpos)
  have hc1 : ∀ᶠ n in Filter.atTop, 0 ≤ cross u v (q n) :=
    hpos_ev.mono fun n hn => ((mem_triOpen_iff hn (q n)).mp (hmem n)).1.le
  have hc2 : ∀ᶠ n in Filter.atTop, 0 ≤ cross v (z + δ n • dir) (q n) :=
    hpos_ev.mono fun n hn => ((mem_triOpen_iff hn (q n)).mp (hmem n)).2.1.le
  have hc3 : ∀ᶠ n in Filter.atTop, 0 ≤ cross (z + δ n • dir) u (q n) :=
    hpos_ev.mono fun n hn => ((mem_triOpen_iff hn (q n)).mp (hmem n)).2.2.le
  have ht1 : Filter.Tendsto (fun n => cross u v (q n)) Filter.atTop (𝓝 (cross u v qstar)) :=
    (cross_continuous_third u v).continuousAt.tendsto.comp hq
  have ht2 : Filter.Tendsto (fun n => cross v (z + δ n • dir) (q n)) Filter.atTop (𝓝 (cross v z qstar)) := by
    have hcont : Continuous (fun p : E2 × E2 => cross v p.1 p.2) := by
      unfold cross
      have hf0 : Continuous (fun p : E2 × E2 => p.1 0) :=
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).comp continuous_fst
      have hf1 : Continuous (fun p : E2 × E2 => p.1 1) :=
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).comp continuous_fst
      have hs0 : Continuous (fun p : E2 × E2 => p.2 0) :=
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).comp continuous_snd
      have hs1 : Continuous (fun p : E2 × E2 => p.2 1) :=
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).comp continuous_snd
      exact ((hf0.sub continuous_const).mul (hs1.sub continuous_const)).sub
        ((hf1.sub continuous_const).mul (hs0.sub continuous_const))
    exact hcont.continuousAt.tendsto.comp (hz_tend.prodMk_nhds hq)
  have ht3 : Filter.Tendsto (fun n => cross (z + δ n • dir) u (q n)) Filter.atTop (𝓝 (cross z u qstar)) := by
    have hcont : Continuous (fun p : E2 × E2 => cross p.1 u p.2) := by
      unfold cross
      have hf0 : Continuous (fun p : E2 × E2 => p.1 0) :=
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).comp continuous_fst
      have hf1 : Continuous (fun p : E2 × E2 => p.1 1) :=
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).comp continuous_fst
      have hs0 : Continuous (fun p : E2 × E2 => p.2 0) :=
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0).comp continuous_snd
      have hs1 : Continuous (fun p : E2 × E2 => p.2 1) :=
        (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1).comp continuous_snd
      exact ((continuous_const.sub hf0).mul (hs1.sub hf1)).sub
        ((continuous_const.sub hf1).mul (hs0.sub hf0))
    exact hcont.continuousAt.tendsto.comp (hz_tend.prodMk_nhds hq)
  exact (mem_triClosed_iff hpos qstar).mpr
    ⟨ge_of_tendsto ht1 hc1, ge_of_tendsto ht2 hc2, ge_of_tendsto ht3 hc3⟩

/-- Pushing a `GoodPt` vertex `z` in direction `dir`: if blocked for arbitrarily small steps,
some edge in `E \ F` meets `triClosed (p' u) (p' v) z` at a point with strictly positive cross. -/
private lemma goodPt_push_blocked {m' : ℕ} {p' : Fin m' → E2} (hp' : Function.Injective p')
    {E F : Finset (Finset (Fin m'))} (hE : IsGood p' E)
    {u v : Fin m'} (huv : ({u, v} : Finset (Fin m')) ∈ E)
    (huvF : ({u, v} : Finset (Fin m')) ∈ F)
    {z dir : E2} (hz : GoodPt p' E u v z)
    (hF_clear : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ δ : ℝ, 0 < δ → δ < η₀ →
      0 < cross (p' u) (p' v) (z + δ • dir) ∧
      ∀ a b : Fin m', ({a, b} : Finset (Fin m')) ∈ F →
        Disjoint (closedSeg (p' a) (p' b)) (triOpen (p' u) (p' v) (z + δ • dir)))
    (hblocked : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < η ∧ ¬ GoodPt p' E u v (z + δ • dir)) :
    ∃ c d : Fin m', ({c, d} : Finset (Fin m')) ∈ E ∧ ({c, d} : Finset (Fin m')) ∉ F ∧
      ∃ y ∈ closedSeg (p' c) (p' d) ∩ triClosed (p' u) (p' v) z, 0 < cross (p' u) (p' v) y := by
  by_contra hnone
  push_neg at hnone
  have hedge_clear : ∀ e ∈ E, e ∉ F → ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η →
      ∀ c d : Fin m', e = {c, d} →
        Disjoint (closedSeg (p' c) (p' d)) (triOpen (p' u) (p' v) (z + δ • dir)) := by
    intro e heE heF
    obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp (hE.1 e heE)
    by_contra hfail
    push_neg at hfail
    have hstep : ∀ n : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 / ((n : ℝ) + 1) ∧
        ∃ q : E2, q ∈ closedSeg (p' c) (p' d) ∧ q ∈ triOpen (p' u) (p' v) (z + δ • dir) := by
      intro n
      have hposn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨δ, hδ0, hδ1, c', d', hcd', hndisj⟩ := hfail (1 / ((n : ℝ) + 1)) hposn
      obtain ⟨q, hq1, hq2⟩ := Set.not_disjoint_iff.mp hndisj
      have hseg_eq : closedSeg (p' c') (p' d') = closedSeg (p' c) (p' d) := by
        have hc' : c' ∈ ({c, d} : Finset (Fin m')) := hcd' ▸ by simp
        have hd' : d' ∈ ({c, d} : Finset (Fin m')) := hcd' ▸ by simp
        have hne' : c' ≠ d' := pair_ne_of_mem hE.1 (hcd' ▸ heE)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc' hd'
        rcases hc' with rfl | rfl <;> rcases hd' with rfl | rfl
        · exact absurd rfl hne'
        · rfl
        · exact closedSeg_symm _ _
        · exact absurd rfl hne'
      exact ⟨δ, hδ0, hδ1, q, hseg_eq ▸ hq1, hq2⟩
    choose δ hδ0 hδ1 q hqseg hqtri using hstep
    obtain ⟨qstar, hqstar_seg, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedSeg (p' c) (p' d)).tendsto_subseq hqseg
    have hδ_lim : Filter.Tendsto (δ ∘ φ) Filter.atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
        (fun n => (hδ0 (φ n)).le) (fun n => (hδ1 (φ n)).le)
    have hqstar_tri : qstar ∈ triClosed (p' u) (p' v) z :=
      mem_triClosed_of_tendsto_triOpen hz.1 hδ_lim hφ_lim (fun n => hqtri (φ n))
    have hcross_le : cross (p' u) (p' v) qstar ≤ 0 := hnone c d heE heF qstar ⟨hqstar_seg, hqstar_tri⟩
    have hcross_ge : 0 ≤ cross (p' u) (p' v) qstar := ((mem_triClosed_iff hz.1 qstar).mp hqstar_tri).1
    have hcross_zero : cross (p' u) (p' v) qstar = 0 := le_antisymm hcross_le hcross_ge
    have hqstar_uv : qstar ∈ closedSeg (p' u) (p' v) := by
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hqstar_tri
      have hγ0 : γ = 0 := by
        rw [cross_affine3 (p' u) (p' v) (p' u) (p' v) z hsum,
          cross_self_mid, cross_self_right] at hcross_zero
        simp only [mul_zero, zero_add] at hcross_zero
        exact (mul_eq_zero.mp hcross_zero).resolve_right hz.1.ne'
      refine ⟨β, hβ, by linarith, ?_⟩
      have hα' : α = 1 - β := by linarith
      apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rw [hγ0, hα']; ring)
    have hne_uv : ({c, d} : Finset (Fin m')) ≠ {u, v} := fun h => heF (h ▸ huvF)
    obtain ⟨w, hw_cd, hw_uv, hqw⟩ :=
      closedSeg_inter_of_isGood hp' hE heE huv hne_uv hqstar_seg hqstar_uv
    -- `qstar = p' w` where `w ∈ {c, d} ∩ {u, v}`. Let `b` be the other vertex of `{c, d}`.
    have hother : ∀ (x₀ b₀ : Fin m'), ({x₀, b₀} : Finset (Fin m')) = {c, d} →
        (x₀ = u ∨ x₀ = v) → b₀ ≠ u → b₀ ≠ v → False := by
      intro x₀ b₀ heq hx₀ hbu hbv
      have hseg_eq : closedSeg (p' c) (p' d) = closedSeg (p' x₀) (p' b₀) := by
        have hx' : x₀ ∈ ({c, d} : Finset (Fin m')) := heq ▸ by simp
        have hb' : b₀ ∈ ({c, d} : Finset (Fin m')) := heq ▸ by simp
        have hne' : x₀ ≠ b₀ := pair_ne_of_mem hE.1 (heq ▸ heE)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hb'
        rcases hx' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact absurd rfl hne'
        · rfl
        · exact closedSeg_symm _ _
        · exact absurd rfl hne'
      have hqseg' : ∀ n, q n ∈ closedSeg (p' x₀) (p' b₀) := fun n => hseg_eq ▸ hqseg n
      have hcb_pos : 0 < cross (p' u) (p' v) (p' b₀) := by
        by_contra hle
        push_neg at hle
        have hq0 := hqtri 0
        have hq0s := hqseg' 0
        obtain ⟨t, ht0, ht1, hqt⟩ := hq0s
        have hcx₀ : cross (p' u) (p' v) (p' x₀) = 0 := by
          rcases hx₀ with rfl | rfl
          · exact cross_self_mid _ _
          · exact cross_self_right _ _
        have hc_le : cross (p' u) (p' v) (q 0) ≤ 0 := by
          rw [hqt, cross_affine2, hcx₀, mul_zero, zero_add]
          exact mul_nonpos_of_nonneg_of_nonpos ht0 hle
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hq0eq⟩ := hq0
        -- wait: need `0 < cross (p' u) (p' v) (z + δ 0 • dir)`, use large n instead!
        have hz_tend : Filter.Tendsto (fun n => z + δ (φ n) • dir) Filter.atTop (𝓝 z) := by
          simpa using tendsto_const_nhds.add (hδ_lim.smul_const dir)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
          (((cross_continuous_third (p' u) (p' v)).continuousAt.tendsto.comp hz_tend).eventually
            (lt_mem_nhds hz.1))
        have hposN := hN N le_rfl
        have hqN_pos : 0 < cross (p' u) (p' v) (q (φ N)) :=
          ((mem_triOpen_iff hposN (q (φ N))).mp (hqtri (φ N))).1
        obtain ⟨tN, htN0, _, hqtN⟩ := hqseg' (φ N)
        rw [hqtN, cross_affine2, hcx₀, mul_zero, zero_add] at hqN_pos
        linarith [mul_nonpos_of_nonneg_of_nonpos htN0 hle]
      rcases hx₀ with hx₀ | hx₀
      · subst x₀ -- `x₀ = u`, check `cross (p' u) z (p' b₀) > 0`
        have hstrict : 0 < cross (p' u) z (p' b₀) := by
          by_contra hle
          push_neg at hle
          -- Then for small `ε ∈ (0, 1)`, `y = (1 - ε) • p' u + ε • p' b₀` lies in `triClosed` with `cross > 0`!
          have hvzu : 0 < cross (p' v) z (p' u) := by rw [← cross_cyclic]; exact hz.1
          let f : ℝ → E2 := fun s => (1 - s) • p' u + s • p' b₀
          have hf_cont : Continuous f :=
            ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
          have hnhds : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < cross (p' v) z (f s) :=
            ((cross_continuous_third (p' v) z).comp hf_cont).continuousAt.eventually
              (by simpa [f] using lt_mem_nhds hvzu)
          obtain ⟨ε₀, hε₀, hεprop⟩ := Metric.eventually_nhds_iff.mp hnhds
          let ε : ℝ := min (ε₀ / 2) (1 / 2)
          have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
          have hε_lt1 : ε ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
          have hε_in : dist ε 0 < ε₀ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hy_vz : 0 < cross (p' v) z (f ε) := hεprop hε_in
          have hy_uv : 0 < cross (p' u) (p' v) (f ε) := by
            dsimp only [f]; rw [cross_affine2, cross_self_mid, mul_zero, zero_add]
            exact mul_pos hε_pos hcb_pos
          have hy_zu : 0 ≤ cross z (p' u) (f ε) := by
            dsimp only [f]; rw [cross_swap12, cross_affine2, cross_self_mid, mul_zero, zero_add]
            nlinarith
          have hy_tri : f ε ∈ triClosed (p' u) (p' v) z :=
            (mem_triClosed_iff hz.1 (f ε)).mpr ⟨hy_uv.le, hy_vz.le, hy_zu⟩
          have hy_seg : f ε ∈ closedSeg (p' c) (p' d) := hseg_eq.symm ▸ ⟨ε, hε_pos.le, hε_lt1, rfl⟩
          linarith [hnone c d heE heF (f ε) ⟨hy_seg, hy_tri⟩]
        have hz_tend : Filter.Tendsto (fun n => z + δ (φ n) • dir) Filter.atTop (𝓝 z) := by
          simpa using tendsto_const_nhds.add (hδ_lim.smul_const dir)
        have hcont_mid : Continuous (fun w : E2 => cross (p' u) w (p' b₀)) := by
          have : (fun w : E2 => cross (p' u) w (p' b₀)) = fun w => -cross (p' u) (p' b₀) w := by
            funext w; exact cross_swap23 _ _ _
          rw [this]; exact (cross_continuous_third _ _).neg
        have hev1 : ∀ᶠ n in Filter.atTop, 0 < cross (p' u) (z + δ (φ n) • dir) (p' b₀) :=
          (hcont_mid.continuousAt.tendsto.comp hz_tend).eventually (lt_mem_nhds hstrict)
        have hev2 : ∀ᶠ n in Filter.atTop, 0 < cross (p' u) (p' v) (z + δ (φ n) • dir) :=
          ((cross_continuous_third (p' u) (p' v)).continuousAt.tendsto.comp hz_tend).eventually
            (lt_mem_nhds hz.1)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
        have ⟨hN1, hN2⟩ := hN N le_rfl
        have hqN := ((mem_triOpen_iff hN2 (q (φ N))).mp (hqtri (φ N))).2.2
        obtain ⟨t, ht0, _, hqt⟩ := hqseg' (φ N)
        rw [hqt, cross_swap12, cross_affine2, cross_self_mid, mul_zero, zero_add] at hqN
        nlinarith
      · subst x₀ -- `x₀ = v`, check `cross z (p' v) (p' b₀) > 0`
        have hstrict : 0 < cross z (p' v) (p' b₀) := by
          by_contra hle
          push_neg at hle
          have hzuv : 0 < cross z (p' u) (p' v) := by rw [cross_cyclic]; exact hz.1
          let f : ℝ → E2 := fun s => (1 - s) • p' v + s • p' b₀
          have hf_cont : Continuous f :=
            ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
          have hnhds : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < cross z (p' u) (f s) :=
            ((cross_continuous_third z (p' u)).comp hf_cont).continuousAt.eventually
              (by simpa [f] using lt_mem_nhds hzuv)
          obtain ⟨ε₀, hε₀, hεprop⟩ := Metric.eventually_nhds_iff.mp hnhds
          let ε : ℝ := min (ε₀ / 2) (1 / 2)
          have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
          have hε_lt1 : ε ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
          have hε_in : dist ε 0 < ε₀ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          have hy_zu : 0 < cross z (p' u) (f ε) := hεprop hε_in
          have hy_uv : 0 < cross (p' u) (p' v) (f ε) := by
            dsimp only [f]; rw [cross_affine2, cross_self_right, mul_zero, zero_add]
            exact mul_pos hε_pos hcb_pos
          have hy_vz : 0 ≤ cross (p' v) z (f ε) := by
            dsimp only [f]; rw [cross_swap12, cross_affine2, cross_self_right, mul_zero, zero_add]
            nlinarith
          have hy_tri : f ε ∈ triClosed (p' u) (p' v) z :=
            (mem_triClosed_iff hz.1 (f ε)).mpr ⟨hy_uv.le, hy_vz, hy_zu.le⟩
          have hy_seg : f ε ∈ closedSeg (p' c) (p' d) := hseg_eq.symm ▸ ⟨ε, hε_pos.le, hε_lt1, rfl⟩
          linarith [hnone c d heE heF (f ε) ⟨hy_seg, hy_tri⟩]
        have hz_tend : Filter.Tendsto (fun n => z + δ (φ n) • dir) Filter.atTop (𝓝 z) := by
          simpa using tendsto_const_nhds.add (hδ_lim.smul_const dir)
        have hcont_first : Continuous (fun w : E2 => cross w (p' v) (p' b₀)) := by
          have : (fun w : E2 => cross w (p' v) (p' b₀)) = fun w => cross (p' v) (p' b₀) w := by
            funext w; exact cross_cyclic _ _ _
          rw [this]; exact cross_continuous_third _ _
        have hev1 : ∀ᶠ n in Filter.atTop, 0 < cross (z + δ (φ n) • dir) (p' v) (p' b₀) :=
          (hcont_first.continuousAt.tendsto.comp hz_tend).eventually (lt_mem_nhds hstrict)
        have hev2 : ∀ᶠ n in Filter.atTop, 0 < cross (p' u) (p' v) (z + δ (φ n) • dir) :=
          ((cross_continuous_third (p' u) (p' v)).continuousAt.tendsto.comp hz_tend).eventually
            (lt_mem_nhds hz.1)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
        have ⟨hN1, hN2⟩ := hN N le_rfl
        have hqN := ((mem_triOpen_iff hN2 (q (φ N))).mp (hqtri (φ N))).2.1
        obtain ⟨t, ht0, _, hqt⟩ := hqseg' (φ N)
        rw [hqt, cross_swap12, cross_affine2, cross_self_right, mul_zero, zero_add] at hqN
        nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_cd hw_uv
    rcases hw_cd with hwc | hwd
    · subst w
      have hdu : d ≠ u := by
        intro h; rcases hw_uv with hcu | hcv
        · exact hcd (hcu.trans h.symm)
        · exact hne_uv (by rw [hcv, h]; exact Finset.pair_comm v u)
      have hdv : d ≠ v := by
        intro h; rcases hw_uv with hcu | hcv
        · exact hne_uv (by rw [hcu, h])
        · exact hcd (hcv.trans h.symm)
      exact hother c d rfl hw_uv hdu hdv
    · subst w
      have hcu : c ≠ u := by
        intro h; rcases hw_uv with hdu | hdv
        · exact hcd (h.trans hdu.symm)
        · exact hne_uv (by rw [h, hdv])
      have hcv : c ≠ v := by
        intro h; rcases hw_uv with hdu | hdv
        · exact hne_uv (by rw [h, hdu]; exact Finset.pair_comm v u)
        · exact hcd (h.trans hdv.symm)
      exact hother d c (Finset.pair_comm d c) hw_uv hcu hcv
  -- Combine the finitely many `η` values over `E \ F` with `η₀`.
  obtain ⟨η₀, hη₀, hFprop⟩ := hF_clear
  have hall : ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η → GoodPt p' E u v (z + δ • dir) := by
    have hfin : ∀ S : Finset (Finset (Fin m')), (∀ e ∈ S, e ∈ E ∧ e ∉ F) →
        ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → δ < η → ∀ e ∈ S, ∀ c d : Fin m', e = {c, d} →
          Disjoint (closedSeg (p' c) (p' d)) (triOpen (p' u) (p' v) (z + δ • dir)) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        intro _; exact ⟨1, by norm_num, fun _ _ _ _ he => absurd he (Finset.notMem_empty _)⟩
      | insert e S heS ih =>
        intro hS
        obtain ⟨η₁, hη₁, h1⟩ := ih fun e' he' => hS e' (Finset.mem_insert_of_mem he')
        have heEF := hS e (Finset.mem_insert_self e S)
        obtain ⟨η₂, hη₂, h2⟩ := hedge_clear e heEF.1 heEF.2
        refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun δ hδ0 hδ1 e' he' c d hcd => ?_⟩
        rcases Finset.mem_insert.mp he' with rfl | he'S
        · exact h2 δ hδ0 (lt_of_lt_of_le hδ1 (min_le_right _ _)) c d hcd
        · exact h1 δ hδ0 (lt_of_lt_of_le hδ1 (min_le_left _ _)) e' he'S c d hcd
    obtain ⟨η₁, hη₁, h1⟩ := hfin (E \ F) fun e he => Finset.mem_sdiff.mp he
    refine ⟨min η₀ η₁, lt_min hη₀ hη₁, fun δ hδ0 hδ1 => ?_⟩
    have hδF := hFprop δ hδ0 (lt_of_lt_of_le hδ1 (min_le_left _ _))
    refine ⟨hδF.1, fun a b hab => ?_⟩
    by_cases hmemF : ({a, b} : Finset (Fin m')) ∈ F
    · exact hδF.2 a b hmemF
    · exact h1 δ hδ0 (lt_of_lt_of_le hδ1 (min_le_right _ _)) {a, b}
        (Finset.mem_sdiff.mpr ⟨hab, hmemF⟩) a b rfl
  obtain ⟨η, hη, hgood⟩ := hall
  obtain ⟨δ, hδ0, hδ1, hnot⟩ := hblocked η hη
  exact hnot (hgood δ hδ0 hδ1)

private lemma goodPt_touch_cases {m' : ℕ} {p' : Fin m' → E2} (hp' : Function.Injective p')
    {E : Finset (Finset (Fin m'))} (hE : IsGood p' E) {u v : Fin m'}
    {z : E2} (hz : GoodPt p' E u v z)
    {a b : Fin m'} (hab : ({a, b} : Finset (Fin m')) ∈ E)
    {y : E2} (hyseg : y ∈ closedSeg (p' a) (p' b))
    (hytri : y ∈ triClosed (p' u) (p' v) z) (hypos : 0 < cross (p' u) (p' v) y) :
    (∃ w : Fin m', GoodPt p' E u v (p' w)) ∨
      (z ∈ openSeg (p' a) (p' b) ∧
        ((0 ≤ cross (p' a) (p' b) (p' u) ∧ 0 ≤ cross (p' a) (p' b) (p' v)) ∨
          (cross (p' a) (p' b) (p' u) ≤ 0 ∧ cross (p' a) (p' b) (p' v) ≤ 0))) := by
  have hab_ne : a ≠ b := pair_ne_of_mem hE.1 hab
  have hpab_ne : p' a ≠ p' b := fun h => hab_ne (hp' h)
  by_cases ha_in : p' a ∈ triClosed (p' u) (p' v) z ∧ 0 < cross (p' u) (p' v) (p' a)
  · left
    refine ⟨a, ha_in.2, fun c d hcd => ?_⟩
    exact (hz.2 c d hcd).mono_right (triOpen_subset_triOpen_of_mem_triClosed hz.1 ha_in.1 ha_in.2)
  · by_cases hb_in : p' b ∈ triClosed (p' u) (p' v) z ∧ 0 < cross (p' u) (p' v) (p' b)
    · left
      refine ⟨b, hb_in.2, fun c d hcd => ?_⟩
      exact (hz.2 c d hcd).mono_right (triOpen_subset_triOpen_of_mem_triClosed hz.1 hb_in.1 hb_in.2)
    · right
      have hy_not_open : y ∉ triOpen (p' u) (p' v) z := fun h =>
        Set.disjoint_left.mp (hz.2 a b hab) hyseg h
      have hy_open_ab : y ∈ openSeg (p' a) (p' b) := by
        rcases (mem_closedSeg_iff (p' a) (p' b) y).mp hyseg with ho | rfl | rfl
        · exact ho
        · exact absurd ⟨hytri, hypos⟩ ha_in
        · exact absurd ⟨hytri, hypos⟩ hb_in
      have hz_open_ab : z ∈ openSeg (p' a) (p' b) := by
        by_cases hyz : y = z
        · exact hyz ▸ hy_open_ab
        · rcases mem_triClosed_bdry_cases hytri hy_not_open with huvs | hvzs | hzus
          · linarith [cross_eq_zero_of_mem_closedSeg huvs]
          · have hy_open_zv : y ∈ openSeg z (p' v) := by
              rw [openSeg_symm]
              rcases (mem_closedSeg_iff (p' v) z y).mp hvzs with ho | rfl | rfl
              · exact ho
              · linarith [cross_self_right (p' u) (p' v)]
              · exact absurd rfl hyz
            have hpos_zuv : 0 < cross z (p' u) (p' v) := by rw [cross_cyclic]; exact hz.1
            have htri_eq : triOpen z (p' u) (p' v) = triOpen (p' u) (p' v) z :=
              triOpen_perm_cyclic z (p' u) (p' v)
            have hcol_a : cross z (p' v) (p' a) = 0 := by
              by_contra hnc
              obtain ⟨q, hq1, hq2⟩ := openSeg_enters_triOpen hpos_zuv hy_open_zv hy_open_ab hnc
              rw [htri_eq] at hq2
              exact Set.disjoint_left.mp (hz.2 a b hab) (openSeg_subset_closedSeg _ _ hq1) hq2
            have hcol_b : cross z (p' v) (p' b) = 0 := by
              by_contra hnc
              obtain ⟨q, hq1, hq2⟩ := openSeg_enters_triOpen hpos_zuv hy_open_zv
                (openSeg_symm (p' a) (p' b) ▸ hy_open_ab) hnc
              rw [htri_eq] at hq2
              exact Set.disjoint_left.mp (hz.2 a b hab)
                (closedSeg_symm (p' a) (p' b) ▸ openSeg_subset_closedSeg _ _ hq1) hq2
            have hzv_ne : z ≠ p' v := fun h => by have := hz.1; rw [h, cross_self_right] at this; linarith
            have hna_zv : p' a ∉ openSeg z (p' v) := by
              intro h
              obtain ⟨t, ht0, ht1, heq⟩ := h
              have hmem : p' a ∈ triClosed (p' u) (p' v) z := by
                refine ⟨0, t, 1 - t, le_rfl, ht0.le, by linarith, by ring, ?_⟩
                rw [heq]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
              have hpos' : 0 < cross (p' u) (p' v) (p' a) := by
                rw [heq, cross_affine2, cross_self_right, mul_zero, add_zero]
                exact mul_pos (by linarith) hz.1
              exact ha_in ⟨hmem, hpos'⟩
            have hnb_zv : p' b ∉ openSeg z (p' v) := by
              intro h
              obtain ⟨t, ht0, ht1, heq⟩ := h
              have hmem : p' b ∈ triClosed (p' u) (p' v) z := by
                refine ⟨0, t, 1 - t, le_rfl, ht0.le, by linarith, by ring, ?_⟩
                rw [heq]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
              have hpos' : 0 < cross (p' u) (p' v) (p' b) := by
                rw [heq, cross_affine2, cross_self_right, mul_zero, add_zero]
                exact mul_pos (by linarith) hz.1
              exact hb_in ⟨hmem, hpos'⟩
            have hnv_ab : p' v ∉ openSeg (p' a) (p' b) := by
              intro hv_in
              by_cases hva : v = a
              · subst hva
                obtain ⟨t, ht0, ht1, heq⟩ := hv_in
                have : t • (p' b - p' v) = 0 := by
                  apply e2_ext
                  · have h0 := congrArg (fun x : E2 => x 0) heq
                    change p' v 0 = (1 - t) * p' v 0 + t * p' b 0 at h0
                    change t * (p' b 0 - p' v 0) = 0; linarith
                  · have h1 := congrArg (fun x : E2 => x 1) heq
                    change p' v 1 = (1 - t) * p' v 1 + t * p' b 1 at h1
                    change t * (p' b 1 - p' v 1) = 0; linarith
                rcases smul_eq_zero.mp this with ht | hsub
                · linarith
                · exact hpab_ne (sub_eq_zero.mp hsub).symm
              · by_cases hvb : v = b
                · subst hvb
                  obtain ⟨t, ht0, ht1, heq⟩ := hv_in
                  have : (1 - t) • (p' a - p' v) = 0 := by
                    apply e2_ext
                    · have h0 := congrArg (fun x : E2 => x 0) heq
                      change p' v 0 = (1 - t) * p' a 0 + t * p' v 0 at h0
                      change (1 - t) * (p' a 0 - p' v 0) = 0; linarith
                    · have h1 := congrArg (fun x : E2 => x 1) heq
                      change p' v 1 = (1 - t) * p' a 1 + t * p' v 1 at h1
                      change (1 - t) * (p' a 1 - p' v 1) = 0; linarith
                  rcases smul_eq_zero.mp this with ht | hsub
                  · linarith
                  · exact hpab_ne (sub_eq_zero.mp hsub)
                · exact hE.2.1 a b hab v hva hvb hv_in
            by_contra hnz_ab
            have heqs := collinear_openSeg_inter_eq hzv_ne hpab_ne hcol_a hcol_b
              ⟨y, hy_open_zv, hy_open_ab⟩ hnz_ab hnv_ab hna_zv hnb_zv
            rcases heqs with ⟨hza, _⟩ | ⟨hzb, _⟩
            · exact ha_in ⟨hza ▸ ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩,
                hza ▸ hz.1⟩
            · exact hb_in ⟨hzb ▸ ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩,
                hzb ▸ hz.1⟩
          · have hy_open_uz : y ∈ openSeg (p' u) z := by
              rw [openSeg_symm]
              rcases (mem_closedSeg_iff z (p' u) y).mp hzus with ho | rfl | rfl
              · exact ho
              · exact absurd rfl hyz
              · linarith [cross_self_mid (p' u) (p' v)]
            have hcol_a : cross (p' u) z (p' a) = 0 := by
              by_contra hnc
              obtain ⟨q, hq1, hq2⟩ := openSeg_enters_triOpen hz.1 hy_open_uz hy_open_ab hnc
              exact Set.disjoint_left.mp (hz.2 a b hab) (openSeg_subset_closedSeg _ _ hq1) hq2
            have hcol_b : cross (p' u) z (p' b) = 0 := by
              by_contra hnc
              obtain ⟨q, hq1, hq2⟩ := openSeg_enters_triOpen hz.1 hy_open_uz
                (openSeg_symm (p' a) (p' b) ▸ hy_open_ab) hnc
              exact Set.disjoint_left.mp (hz.2 a b hab)
                (closedSeg_symm (p' a) (p' b) ▸ openSeg_subset_closedSeg _ _ hq1) hq2
            have huz_ne : p' u ≠ z := fun h => by have := hz.1; rw [← h, cross_self_mid] at this; linarith
            have hna_uz : p' a ∉ openSeg (p' u) z := by
              intro h
              obtain ⟨t, ht0, ht1, heq⟩ := h
              have hmem : p' a ∈ triClosed (p' u) (p' v) z := by
                refine ⟨1 - t, 0, t, by linarith, le_rfl, ht0.le, by ring, ?_⟩
                rw [heq]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
              have hpos' : 0 < cross (p' u) (p' v) (p' a) := by
                rw [heq, cross_affine2, cross_self_mid, mul_zero, zero_add]
                exact mul_pos ht0 hz.1
              exact ha_in ⟨hmem, hpos'⟩
            have hnb_uz : p' b ∉ openSeg (p' u) z := by
              intro h
              obtain ⟨t, ht0, ht1, heq⟩ := h
              have hmem : p' b ∈ triClosed (p' u) (p' v) z := by
                refine ⟨1 - t, 0, t, by linarith, le_rfl, ht0.le, by ring, ?_⟩
                rw [heq]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
              have hpos' : 0 < cross (p' u) (p' v) (p' b) := by
                rw [heq, cross_affine2, cross_self_mid, mul_zero, zero_add]
                exact mul_pos ht0 hz.1
              exact hb_in ⟨hmem, hpos'⟩
            have hnu_ab : p' u ∉ openSeg (p' a) (p' b) := by
              intro hu_in
              by_cases hua : u = a
              · subst hua
                obtain ⟨t, ht0, ht1, heq⟩ := hu_in
                have : t • (p' b - p' u) = 0 := by
                  apply e2_ext
                  · have h0 := congrArg (fun x : E2 => x 0) heq
                    change p' u 0 = (1 - t) * p' u 0 + t * p' b 0 at h0
                    change t * (p' b 0 - p' u 0) = 0; linarith
                  · have h1 := congrArg (fun x : E2 => x 1) heq
                    change p' u 1 = (1 - t) * p' u 1 + t * p' b 1 at h1
                    change t * (p' b 1 - p' u 1) = 0; linarith
                rcases smul_eq_zero.mp this with ht | hsub
                · linarith
                · exact hpab_ne (sub_eq_zero.mp hsub).symm
              · by_cases hub : u = b
                · subst hub
                  obtain ⟨t, ht0, ht1, heq⟩ := hu_in
                  have : (1 - t) • (p' a - p' u) = 0 := by
                    apply e2_ext
                    · have h0 := congrArg (fun x : E2 => x 0) heq
                      change p' u 0 = (1 - t) * p' a 0 + t * p' u 0 at h0
                      change (1 - t) * (p' a 0 - p' u 0) = 0; linarith
                    · have h1 := congrArg (fun x : E2 => x 1) heq
                      change p' u 1 = (1 - t) * p' a 1 + t * p' u 1 at h1
                      change (1 - t) * (p' a 1 - p' u 1) = 0; linarith
                  rcases smul_eq_zero.mp this with ht | hsub
                  · linarith
                  · exact hpab_ne (sub_eq_zero.mp hsub)
                · exact hE.2.1 a b hab u hua hub hu_in
            by_contra hnz_ab
            have heqs := collinear_openSeg_inter_eq huz_ne hpab_ne hcol_a hcol_b
              ⟨y, hy_open_uz, hy_open_ab⟩ hnu_ab hnz_ab hna_uz hnb_uz
            rcases heqs with ⟨_, hzb⟩ | ⟨_, hza⟩
            · exact hb_in ⟨hzb ▸ ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩,
                hzb ▸ hz.1⟩
            · exact ha_in ⟨hza ▸ ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩,
                hza ▸ hz.1⟩
      refine ⟨hz_open_ab, ?_⟩
      by_contra hsep
      push Not at hsep
      have hopp : (cross (p' a) (p' b) (p' u) < 0 ∧ 0 < cross (p' a) (p' b) (p' v)) ∨
          (0 < cross (p' a) (p' b) (p' u) ∧ cross (p' a) (p' b) (p' v) < 0) := by
        rcases lt_or_ge (cross (p' a) (p' b) (p' u)) 0 with hu1 | hu2
        · left; exact ⟨hu1, hsep.2 hu1.le⟩
        · right
          rcases eq_or_lt_of_le hu2 with hu0 | hupos
          · exfalso
            rcases le_or_gt (cross (p' a) (p' b) (p' v)) 0 with hv1 | hv2
            · exact absurd hv1 (not_le.mpr (hsep.2 (le_of_eq hu0.symm)))
            · exact absurd hv2.le (not_le.mpr (hsep.1 hu2))
          · exact ⟨hupos, hsep.1 hu2⟩
      -- Build `q ∈ openSeg (p' u) (p' v)` with `cross (p' a) (p' b) q = 0`.
      set cu := cross (p' a) (p' b) (p' u)
      set cv := cross (p' a) (p' b) (p' v)
      have hdiff : cv - cu ≠ 0 := by rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
      let s : ℝ := -cu / (cv - cu)
      have hs0 : 0 < s := by
        dsimp only [s]
        rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      have hs1 : s < 1 := by
        dsimp only [s]
        rcases hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [div_lt_one (by linarith)]; linarith
        · rw [div_lt_one_of_neg (by linarith)]; linarith
      let q : E2 := (1 - s) • p' u + s • p' v
      have hcq : cross (p' a) (p' b) q = 0 := by
        dsimp only [q]
        rw [cross_affine2]
        change (1 - s) * cu + s * cv = 0
        dsimp only [s]
        field_simp [hdiff]; ring
      -- Express `q` along line `ab`, and step from `z ∈ openSeg (p' a) (p' b)` slightly toward `q`.
      obtain ⟨tz, htz0, htz1, hzeq⟩ := hz_open_ab
      have hq_param : ∃ tq : ℝ, q = (1 - tq) • p' a + tq • p' b := by
        have hd : p' b - p' a ≠ 0 := sub_ne_zero.mpr hpab_ne.symm
        by_cases h0 : p' b 0 - p' a 0 ≠ 0
        · refine ⟨(q 0 - p' a 0) / (p' b 0 - p' a 0), e2_ext ?_ ?_⟩
          · change q 0 = (1 - (q 0 - p' a 0) / (p' b 0 - p' a 0)) * p' a 0 +
              ((q 0 - p' a 0) / (p' b 0 - p' a 0)) * p' b 0
            field_simp [h0]; ring
          · change q 1 = (1 - (q 0 - p' a 0) / (p' b 0 - p' a 0)) * p' a 1 +
              ((q 0 - p' a 0) / (p' b 0 - p' a 0)) * p' b 1
            unfold cross at hcq
            field_simp [h0]; linarith
        · push Not at h0
          have h1 : p' b 1 - p' a 1 ≠ 0 := fun h1' => hd (e2_ext h0 h1')
          have hq0 : q 0 - p' a 0 = 0 := by
            unfold cross at hcq
            rw [h0, zero_mul, zero_sub, neg_eq_zero] at hcq
            exact (mul_eq_zero.mp hcq).resolve_left h1
          refine ⟨(q 1 - p' a 1) / (p' b 1 - p' a 1), e2_ext ?_ ?_⟩
          · change q 0 = (1 - (q 1 - p' a 1) / (p' b 1 - p' a 1)) * p' a 0 +
              ((q 1 - p' a 1) / (p' b 1 - p' a 1)) * p' b 0
            have ha : p' b 0 = p' a 0 := by linarith
            have hq' : q 0 = p' a 0 := by linarith
            rw [ha, hq']; ring
          · change q 1 = (1 - (q 1 - p' a 1) / (p' b 1 - p' a 1)) * p' a 1 +
              ((q 1 - p' a 1) / (p' b 1 - p' a 1)) * p' b 1
            field_simp [h1]; ring
      obtain ⟨tq, htq⟩ := hq_param
      have hstep_pos : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ 0 < (1 - ε) * tz + ε * tq ∧ (1 - ε) * tz + ε * tq < 1 := by
        let f : ℝ → ℝ := fun ε => (1 - ε) * tz + ε * tq
        have hf_cont : Continuous f :=
          ((continuous_const.sub continuous_id).mul continuous_const).add
            (continuous_id.mul continuous_const)
        have hf0 : f 0 = tz := by simp [f]
        have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < f ε :=
          hf_cont.continuousAt.eventually (show ∀ᶠ y in 𝓝 (f 0), 0 < y from hf0.symm ▸ lt_mem_nhds htz0)
        have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), f ε < 1 :=
          hf_cont.continuousAt.eventually (show ∀ᶠ y in 𝓝 (f 0), y < 1 from hf0.symm ▸ gt_mem_nhds htz1)
        obtain ⟨δ, hδ, hprop⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
        let ε : ℝ := min (δ / 2) (1 / 2)
        have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
        have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
        have hεδ : dist ε 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
          exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
        exact ⟨ε, hε0, hε1, (hprop hεδ).1, (hprop hεδ).2⟩
      obtain ⟨ε, hε0, hε1, hlo, hhi⟩ := hstep_pos
      let wpt : E2 := (1 - ε) • z + ε • q
      have hw_seg : wpt ∈ closedSeg (p' a) (p' b) := by
        refine ⟨(1 - ε) * tz + ε * tq, hlo.le, hhi.le, ?_⟩
        dsimp only [wpt]; rw [hzeq, htq]
        apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
      have hw_tri : wpt ∈ triOpen (p' u) (p' v) z := by
        refine ⟨ε * (1 - s), ε * s, 1 - ε, mul_pos hε0 (by linarith), mul_pos hε0 hs0,
          by linarith, by ring, ?_⟩
        dsimp only [wpt, q]
        apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
      exact Set.disjoint_left.mp (hz.2 a b hab) hw_seg hw_tri

private lemma exists_left_clear_stage0 {m' : ℕ} {p' : Fin m' → E2} (hp' : Function.Injective p')
    {E : Finset (Finset (Fin m'))} (hE : IsGood p' E)
    {u v : Fin m'} (huv : ({u, v} : Finset (Fin m')) ∈ E) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ GoodPt p' E u v
      ((1 / 2 : ℝ) • (p' u + p' v) + t₀ • WithLp.toLp 2 ![-(p' v 1 - p' u 1), p' v 0 - p' u 0]) := by
  have huv_ne : u ≠ v := pair_ne_of_mem hE.1 huv
  have hpu_pv : p' u ≠ p' v := fun h => huv_ne (hp' h)
  let m₀ : E2 := (1 / 2 : ℝ) • (p' u + p' v)
  let n : E2 := WithLp.toLp 2 ![-(p' v 1 - p' u 1), p' v 0 - p' u 0]
  have hn_norm_sq : (p' v 0 - p' u 0) ^ 2 + (p' v 1 - p' u 1) ^ 2 > 0 := by
    by_contra hle; push Not at hle
    exact hpu_pv (e2_ext (by nlinarith) (by nlinarith))
  have hcross_ray : ∀ t : ℝ, cross (p' u) (p' v) (m₀ + t • n) =
      t * ((p' v 0 - p' u 0) ^ 2 + (p' v 1 - p' u 1) ^ 2) := by
    intro t; unfold cross m₀ n
    change (p' v 0 - p' u 0) * ((1 / 2 * (p' u 1 + p' v 1) + t * (p' v 0 - p' u 0)) - p' u 1) -
      (p' v 1 - p' u 1) * ((1 / 2 * (p' u 0 + p' v 0) + t * (-(p' v 1 - p' u 1))) - p' u 0) = _
    ring
  -- Every edge `e ∈ E \ {{u, v}}` is disjoint from `triOpen (p' u) (p' v) (m₀ + t • n)` for small `t > 0`.
  have hedge_small : ∀ e ∈ E, e ≠ {u, v} → ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
      ∀ a b : Fin m', e = {a, b} →
        Disjoint (closedSeg (p' a) (p' b)) (triOpen (p' u) (p' v) (m₀ + t • n)) := by
    intro e heE hene
    obtain ⟨a, b, hab_ne, rfl⟩ := Finset.card_eq_two.mp (hE.1 e heE)
    by_contra hfail
    push Not at hfail
    have hstep : ∀ k : ℕ, ∃ t : ℝ, 0 < t ∧ t < 1 / ((k : ℝ) + 1) ∧
        ∃ q : E2, q ∈ closedSeg (p' a) (p' b) ∧ q ∈ triOpen (p' u) (p' v) (m₀ + t • n) := by
      intro k
      have hposk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨t, ht0, ht1, a', b', hab', hnd⟩ := hfail (1 / ((k : ℝ) + 1)) hposk
      obtain ⟨q, hq1, hq2⟩ := Set.not_disjoint_iff.mp hnd
      have hseg : closedSeg (p' a') (p' b') = closedSeg (p' a) (p' b) := by
        have ha' : a' ∈ ({a, b} : Finset (Fin m')) := hab' ▸ by simp
        have hb' : b' ∈ ({a, b} : Finset (Fin m')) := hab' ▸ by simp
        have hne' : a' ≠ b' := pair_ne_of_mem hE.1 (hab' ▸ heE)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact absurd rfl hne'
        · rfl
        · exact closedSeg_symm _ _
        · exact absurd rfl hne'
      exact ⟨t, ht0, ht1, q, hseg ▸ hq1, hq2⟩
    choose ts hts0 hts1 qs hqseg hqtri using hstep
    obtain ⟨qstar, hqstar_seg, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedSeg (p' a) (p' b)).tendsto_subseq hqseg
    have hts_lim : Filter.Tendsto (ts ∘ φ) Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
        (fun k => (hts0 (φ k)).le) (fun k => (hts1 (φ k)).le)
    -- Show `qstar ∈ closedSeg (p' u) (p' v)`.
    have hqstar_uv : qstar ∈ closedSeg (p' u) (p' v) := by
      have hmem_comb : ∀ k, ∃ α β γ : ℝ, 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = 1 ∧
          qs (φ k) = α • p' u + β • p' v + γ • (m₀ + ts (φ k) • n) := fun k => hqtri (φ k)
      choose α β γ hα hβ hγ hsum hqeq using hmem_comb
      have hqeq' : ∀ k, qs (φ k) = ((1 - (β k + γ k / 2)) • p' u + (β k + γ k / 2) • p' v) +
          (γ k * ts (φ k)) • n := by
        intro k
        rw [hqeq k]
        dsimp only [m₀]
        have hα' : α k = 1 - β k - γ k := by linarith [hsum k]
        apply e2_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hα']; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          rw [hα']; ring
      have hparam_bdd : ∀ k, (β k + γ k / 2) ∈ Set.Icc (0 : ℝ) 1 := by
        intro k; constructor <;> linarith [hα k, hβ k, hγ k, hsum k]
      obtain ⟨sstar, hsstar, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.tendsto_subseq hparam_bdd
      have hγt_lim : Filter.Tendsto (fun k => γ (ψ k) * ts (φ (ψ k))) Filter.atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (hts_lim.comp hψ_mono.tendsto_atTop) (fun k => mul_nonneg (hγ _).le (hts0 _).le)
          (fun k => ?_)
        have hγle : γ (ψ k) ≤ 1 := by linarith [hα (ψ k), hβ (ψ k), hsum (ψ k)]
        change γ (ψ k) * ts (φ (ψ k)) ≤ ts (φ (ψ k))
        nlinarith [hts0 (φ (ψ k))]
      have hlim2 : Filter.Tendsto (fun k => qs (φ (ψ k))) Filter.atTop
          (𝓝 ((1 - sstar) • p' u + sstar • p' v)) := by
        have hrew : (fun k => qs (φ (ψ k))) = fun k =>
            ((1 - (β (ψ k) + γ (ψ k) / 2)) • p' u + (β (ψ k) + γ (ψ k) / 2) • p' v) +
              (γ (ψ k) * ts (φ (ψ k))) • n := funext fun k => hqeq' (ψ k)
        rw [hrew]
        have h1 := ((((tendsto_const_nhds (x := (1 : ℝ))).sub hψ_lim).smul_const (p' u)).add
          (hψ_lim.smul_const (p' v))).add (hγt_lim.smul_const n)
        simpa only [zero_smul, add_zero, Function.comp_apply] using h1
      have hqeq_star : qstar = (1 - sstar) • p' u + sstar • p' v :=
        tendsto_nhds_unique (hφ_lim.comp hψ_mono.tendsto_atTop) hlim2
      exact ⟨sstar, hsstar.1, hsstar.2, hqeq_star⟩
    obtain ⟨w, hw_ab, hw_uv, hqw⟩ :=
      closedSeg_inter_of_isGood hp' hE heE huv hene hqstar_seg hqstar_uv
    -- Now `{a, b}` shares endpoint `w ∈ {u, v}` with `{u, v}`; the other endpoint `d` has positive cross
    -- and its ray has a fixed positive slope, so for small `t` it stays outside `triOpen (p' u) (p' v) (m₀ + t • n)`.
    have hbad_pair : ∀ (x₀ d₀ : Fin m'), ({x₀, d₀} : Finset (Fin m')) = {a, b} →
        (x₀ = u ∨ x₀ = v) → d₀ ≠ u → d₀ ≠ v → False := by
      intro x₀ d₀ hpair hx₀ hdu hdv
      have hseg_eq : closedSeg (p' a) (p' b) = closedSeg (p' x₀) (p' d₀) := by
        have hx' : x₀ ∈ ({a, b} : Finset (Fin m')) := hpair ▸ by simp
        have hd' : d₀ ∈ ({a, b} : Finset (Fin m')) := hpair ▸ by simp
        have hne' : x₀ ≠ d₀ := pair_ne_of_mem hE.1 (hpair ▸ heE)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hd'
        rcases hx' with rfl | rfl <;> rcases hd' with rfl | rfl
        · exact absurd rfl hne'
        · rfl
        · exact closedSeg_symm _ _
        · exact absurd rfl hne'
      have hcd_pos : 0 < cross (p' u) (p' v) (p' d₀) := by
        by_contra hle
        push Not at hle
        have hpos0 : 0 < cross (p' u) (p' v) (m₀ + ts 0 • n) := by
          rw [hcross_ray]; exact mul_pos (hts0 0) hn_norm_sq
        have hq0 := ((mem_triOpen_iff hpos0 (qs 0)).mp (hqtri 0)).1
        obtain ⟨r, hr0, _, hqr⟩ := hseg_eq ▸ hqseg 0
        have hcx : cross (p' u) (p' v) (p' x₀) = 0 := by
          rcases hx₀ with rfl | rfl
          · exact cross_self_mid _ _
          · exact cross_self_right _ _
        rw [hqr, cross_affine2, hcx, mul_zero, zero_add] at hq0
        linarith [mul_nonpos_of_nonneg_of_nonpos hr0 hle]
      rcases hx₀ with hx₀ | hx₀
      · subst x₀ -- `x₀ = u`: as `t → 0⁺`, `cross (p' u) (m₀ + t • n) (p' d₀) → (1/2) * cross (p' u) (p' v) (p' d₀) > 0`.
        have hlim : Filter.Tendsto (fun k => cross (p' u) (m₀ + ts (φ k) • n) (p' d₀))
            Filter.atTop (𝓝 (cross (p' u) m₀ (p' d₀))) := by
          have hcont : Continuous (fun z : E2 => cross (p' u) z (p' d₀)) := by
            have : (fun z : E2 => cross (p' u) z (p' d₀)) = fun z => -cross (p' u) (p' d₀) z := by
              funext z; exact cross_swap23 _ _ _
            rw [this]; exact (cross_continuous_third _ _).neg
          exact hcont.continuousAt.tendsto.comp
            (by simpa using tendsto_const_nhds.add (hts_lim.smul_const n))
        have hm₀_pos : 0 < cross (p' u) m₀ (p' d₀) := by
          have h1 : cross (p' u) m₀ (p' d₀) = (1 / 2 : ℝ) * cross (p' u) (p' v) (p' d₀) := by
            unfold cross m₀
            change ((1 / 2 * (p' u 0 + p' v 0)) - p' u 0) * (p' d₀ 1 - p' u 1) -
              ((1 / 2 * (p' u 1 + p' v 1)) - p' u 1) * (p' d₀ 0 - p' u 0) = _
            ring
          linarith
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds hm₀_pos))
        have hN' := hN N le_rfl
        have hposN : 0 < cross (p' u) (p' v) (m₀ + ts (φ N) • n) := by
          rw [hcross_ray]; exact mul_pos (hts0 (φ N)) hn_norm_sq
        have hqN := ((mem_triOpen_iff hposN (qs (φ N))).mp (hqtri (φ N))).2.2
        obtain ⟨r, hr0, _, hqr⟩ := hseg_eq ▸ hqseg (φ N)
        rw [hqr, cross_swap12, cross_affine2, cross_self_mid, mul_zero, zero_add] at hqN
        nlinarith
      · subst x₀ -- `x₀ = v`: as `t → 0⁺`, `cross (m₀ + t • n) (p' v) (p' d₀) → (1/2) * cross (p' u) (p' v) (p' d₀) > 0`.
        have hlim : Filter.Tendsto (fun k => cross (m₀ + ts (φ k) • n) (p' v) (p' d₀))
            Filter.atTop (𝓝 (cross m₀ (p' v) (p' d₀))) := by
          have hcont : Continuous (fun z : E2 => cross z (p' v) (p' d₀)) := by
            have : (fun z : E2 => cross z (p' v) (p' d₀)) = fun z => cross (p' v) (p' d₀) z := by
              funext z; exact cross_cyclic _ _ _
            rw [this]; exact cross_continuous_third _ _
          exact hcont.continuousAt.tendsto.comp
            (by simpa using tendsto_const_nhds.add (hts_lim.smul_const n))
        have hm₀_pos : 0 < cross m₀ (p' v) (p' d₀) := by
          have h1 : cross m₀ (p' v) (p' d₀) = (1 / 2 : ℝ) * cross (p' u) (p' v) (p' d₀) := by
            unfold cross m₀
            change (p' v 0 - (1 / 2 * (p' u 0 + p' v 0))) * (p' d₀ 1 - (1 / 2 * (p' u 1 + p' v 1))) -
              (p' v 1 - (1 / 2 * (p' u 1 + p' v 1))) * (p' d₀ 0 - (1 / 2 * (p' u 0 + p' v 0))) = _
            ring
          linarith
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (lt_mem_nhds hm₀_pos))
        have hN' := hN N le_rfl
        have hposN : 0 < cross (p' u) (p' v) (m₀ + ts (φ N) • n) := by
          rw [hcross_ray]; exact mul_pos (hts0 (φ N)) hn_norm_sq
        have hqN := ((mem_triOpen_iff hposN (qs (φ N))).mp (hqtri (φ N))).2.1
        obtain ⟨r, hr0, _, hqr⟩ := hseg_eq ▸ hqseg (φ N)
        rw [hqr, cross_swap12, cross_affine2, cross_self_right, mul_zero, zero_add] at hqN
        nlinarith
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_ab hw_uv
    rcases hw_ab with hwa | hwb
    · subst w
      have hbu : b ≠ u := fun h => by
        rcases hw_uv with hau | hav
        · exact hab_ne (hau.trans h.symm)
        · exact hene (by rw [hav, h]; exact Finset.pair_comm v u)
      have hbv : b ≠ v := fun h => by
        rcases hw_uv with hau | hav
        · exact hene (by rw [hau, h])
        · exact hab_ne (hav.trans h.symm)
      exact hbad_pair a b rfl hw_uv hbu hbv
    · subst w
      have hau : a ≠ u := fun h => by
        rcases hw_uv with hbu | hbv
        · exact hab_ne (h.trans hbu.symm)
        · exact hene (by rw [h, hbv])
      have hav : a ≠ v := fun h => by
        rcases hw_uv with hbu | hbv
        · exact hene (by rw [h, hbu]; exact Finset.pair_comm v u)
        · exact hab_ne (h.trans hbv.symm)
      exact hbad_pair b a (Finset.pair_comm b a) hw_uv hau hav
  have hfin : ∀ S : Finset (Finset (Fin m')), (∀ e ∈ S, e ∈ E ∧ e ≠ {u, v}) →
      ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η → ∀ e ∈ S, ∀ a b : Fin m', e = {a, b} →
        Disjoint (closedSeg (p' a) (p' b)) (triOpen (p' u) (p' v) (m₀ + t • n)) := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨1, by norm_num, fun _ _ _ _ he => absurd he (Finset.notMem_empty _)⟩
    | insert e S heS ih =>
      intro hS
      obtain ⟨η₁, hη₁, h1⟩ := ih fun e' he' => hS e' (Finset.mem_insert_of_mem he')
      have he := hS e (Finset.mem_insert_self e S)
      obtain ⟨η₂, hη₂, h2⟩ := hedge_small e he.1 he.2
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun t ht0 ht1 e' he' a b hab => ?_⟩
      rcases Finset.mem_insert.mp he' with rfl | he'S
      · exact h2 t ht0 (lt_of_lt_of_le ht1 (min_le_right _ _)) a b hab
      · exact h1 t ht0 (lt_of_lt_of_le ht1 (min_le_left _ _)) e' he'S a b hab
  obtain ⟨η, hη, hclear⟩ := hfin (E.erase {u, v}) fun e he =>
    ⟨(Finset.mem_erase.mp he).2, (Finset.mem_erase.mp he).1⟩
  refine ⟨η / 2, by linarith, ?_, fun a b hab => ?_⟩
  · rw [hcross_ray]; exact mul_pos (by linarith) hn_norm_sq
  · by_cases heq : ({a, b} : Finset (Fin m')) = {u, v}
    · rw [Set.disjoint_left]
      intro q hq1 hq2
      have hpos : 0 < cross (p' u) (p' v) (m₀ + (η / 2) • n) := by
        rw [hcross_ray]; exact mul_pos (by linarith) hn_norm_sq
      have hqpos := ((mem_triOpen_iff hpos q).mp hq2).1
      have hseg : closedSeg (p' a) (p' b) = closedSeg (p' u) (p' v) := by
        have ha : a ∈ ({u, v} : Finset (Fin m')) := heq ▸ by simp
        have hb : b ∈ ({u, v} : Finset (Fin m')) := heq ▸ by simp
        have hne' : a ≠ b := pair_ne_of_mem hE.1 hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hne'
        · rfl
        · exact closedSeg_symm _ _
        · exact absurd rfl hne'
      linarith [cross_eq_zero_of_mem_closedSeg (hseg ▸ hq1)]
    · exact hclear (η / 2) (by linarith) (by linarith) {a, b}
        (Finset.mem_erase.mpr ⟨heq, hab⟩) a b rfl

/-- Starting from an edge `{u, v} ∈ E`, if `z = mid + t • n` enters `triOpen A B C` for small `t > 0`,
there exists a left-clear vertex `w` with `GoodPt p' E u v (p' w)`. -/
private lemma exists_left_clear {m' : ℕ} {p' : Fin m' → E2} (hp' : Function.Injective p')
    {E : Finset (Finset (Fin m'))} (hE : IsGood p' E)
    {A B C : Fin m'} (hABC : 0 < cross (p' A) (p' B) (p' C))
    (hAB : ({A, B} : Finset (Fin m')) ∈ E)
    (hBC : ({B, C} : Finset (Fin m')) ∈ E)
    (hCA : ({C, A} : Finset (Fin m')) ∈ E)
    {u v : Fin m'} (huv : ({u, v} : Finset (Fin m')) ∈ E)
    (hinto : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t : ℝ, 0 < t → t < ε₀ →
      ((1 / 2 : ℝ) • (p' u + p' v) + t • WithLp.toLp 2 ![-(p' v 1 - p' u 1), p' v 0 - p' u 0]) ∈
        triOpen (p' A) (p' B) (p' C)) :
    ∃ w : Fin m', GoodPt p' E u v (p' w) := by
  have huv_ne : u ≠ v := pair_ne_of_mem hE.1 huv
  have hpu_pv : p' u ≠ p' v := fun h => huv_ne (hp' h)
  let m₀ : E2 := (1 / 2 : ℝ) • (p' u + p' v)
  let n : E2 := WithLp.toLp 2 ![-(p' v 1 - p' u 1), p' v 0 - p' u 0]
  have hn_norm_sq : (p' v 0 - p' u 0) ^ 2 + (p' v 1 - p' u 1) ^ 2 > 0 := by
    by_contra hle
    push Not at hle
    have h0 : p' v 0 - p' u 0 = 0 := by nlinarith
    have h1 : p' v 1 - p' u 1 = 0 := by nlinarith
    exact hpu_pv (e2_ext (by linarith) (by linarith))
  have hcross_ray : ∀ t : ℝ, cross (p' u) (p' v) (m₀ + t • n) =
      t * ((p' v 0 - p' u 0) ^ 2 + (p' v 1 - p' u 1) ^ 2) := by
    intro t
    unfold cross m₀ n
    change (p' v 0 - p' u 0) * ((1 / 2 * (p' u 1 + p' v 1) + t * (p' v 0 - p' u 0)) - p' u 1) -
      (p' v 1 - p' u 1) * ((1 / 2 * (p' u 0 + p' v 0) + t * (-(p' v 1 - p' u 1))) - p' u 0) = _
    ring
  -- Using `goodPt_touch_cases`.
  have hsmall : ∃ t₀ : ℝ, 0 < t₀ ∧ GoodPt p' E u v (m₀ + t₀ • n) := exists_left_clear_stage0 hp' hE huv
  -- Stage 1: Bound `t` above using the outer triangle `{A, B, C}`.
  obtain ⟨ε₀, hε₀, hinto'⟩ := hinto
  have hbdd : BddAbove {t : ℝ | 0 < t ∧ GoodPt p' E u v (m₀ + t • n)} := by
    -- Pick `M` large enough that `m₀ + t • n ∉ triClosed (p' A) (p' B) (p' C)` for `t ≥ M`.
    have hbd_outer : ∃ M : ℝ, 0 < M ∧ ∀ t : ℝ, M ≤ t → m₀ + t • n ∉ triClosed (p' A) (p' B) (p' C) := by
      have hn_ne : n ≠ 0 := by
        intro hn0
        have h0 : -(p' v 1 - p' u 1) = 0 := congrArg (fun x : E2 => x 0) hn0
        have h1 : p' v 0 - p' u 0 = 0 := congrArg (fun x : E2 => x 1) hn0
        nlinarith
      have hcomp_tri : IsCompact (triClosed (p' A) (p' B) (p' C)) := by
        have hsub : triClosed (p' A) (p' B) (p' C) ⊆
            Metric.closedBall (0 : E2) (‖p' A‖ + ‖p' B‖ + ‖p' C‖) := by
          rintro q ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
          rw [mem_closedBall_zero_iff]
          calc ‖α • p' A + β • p' B + γ • p' C‖
              ≤ ‖α • p' A + β • p' B‖ + ‖γ • p' C‖ := norm_add_le _ _
            _ ≤ (‖α • p' A‖ + ‖β • p' B‖) + ‖γ • p' C‖ := add_le_add (norm_add_le _ _) le_rfl
            _ = α * ‖p' A‖ + β * ‖p' B‖ + γ * ‖p' C‖ := by
                rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hα,
                  Real.norm_of_nonneg hβ, Real.norm_of_nonneg hγ]
            _ ≤ 1 * ‖p' A‖ + 1 * ‖p' B‖ + 1 * ‖p' C‖ := by
                have hα1 : α ≤ 1 := by linarith
                have hβ1 : β ≤ 1 := by linarith
                have hγ1 : γ ≤ 1 := by linarith
                nlinarith [norm_nonneg (p' A), norm_nonneg (p' B), norm_nonneg (p' C)]
            _ = ‖p' A‖ + ‖p' B‖ + ‖p' C‖ := by ring
        exact (isCompact_closedBall (0 : E2) _).of_isClosed_subset (isClosed_triClosed hABC) hsub
      set R₀ : ℝ := ‖p' A‖ + ‖p' B‖ + ‖p' C‖
      refine ⟨(‖m₀‖ + R₀ + 1) / ‖n‖, div_pos (by positivity) (norm_pos_iff.mpr hn_ne), fun t ht hmem => ?_⟩
      have hnorm_le : ‖m₀ + t • n‖ ≤ R₀ := by
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, heq⟩ := hmem
        rw [heq]
        calc ‖α • p' A + β • p' B + γ • p' C‖
            ≤ ‖α • p' A + β • p' B‖ + ‖γ • p' C‖ := norm_add_le _ _
          _ ≤ (‖α • p' A‖ + ‖β • p' B‖) + ‖γ • p' C‖ := add_le_add (norm_add_le _ _) le_rfl
          _ = α * ‖p' A‖ + β * ‖p' B‖ + γ * ‖p' C‖ := by
              rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hα,
                Real.norm_of_nonneg hβ, Real.norm_of_nonneg hγ]
          _ ≤ 1 * ‖p' A‖ + 1 * ‖p' B‖ + 1 * ‖p' C‖ := by
              nlinarith [norm_nonneg (p' A), norm_nonneg (p' B), norm_nonneg (p' C)]
          _ = R₀ := by ring
      have htn : t * ‖n‖ ≥ ‖m₀‖ + R₀ + 1 := by
        have hnpos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
        have := mul_le_mul_of_nonneg_right ht hnpos.le
        rwa [div_mul_cancel₀ _ hnpos.ne'] at this
      have htri : t * ‖n‖ - ‖m₀‖ ≤ ‖m₀ + t • n‖ := by
        have ht0 : 0 ≤ t := le_trans (div_nonneg (by positivity) (norm_nonneg n)) ht
        have h1 : ‖t • n‖ = t * ‖n‖ := by rw [norm_smul, Real.norm_of_nonneg ht0]
        have h2 : ‖t • n‖ ≤ ‖m₀ + t • n‖ + ‖m₀‖ := by
          calc ‖t • n‖ = ‖(m₀ + t • n) - m₀‖ := by abel_nf
            _ ≤ ‖m₀ + t • n‖ + ‖m₀‖ := norm_sub_le _ _
        linarith
      linarith
    obtain ⟨M, hMpos, hMout⟩ := hbd_outer
    refine ⟨max M ε₀, fun t ⟨htpos, hgt⟩ => ?_⟩
    by_contra hlt
    push Not at hlt
    have htM : t ≥ M := le_trans (le_max_left M ε₀) hlt.le
    have htε : t > ε₀ / 2 := lt_of_lt_of_le (by linarith) (le_trans (le_max_right M ε₀) hlt.le)
    have hin : m₀ + (ε₀ / 2) • n ∈ triOpen (p' A) (p' B) (p' C) := hinto' (ε₀ / 2) (by linarith) (by linarith)
    have hout : m₀ + t • n ∉ triClosed (p' A) (p' B) (p' C) := hMout t htM
    -- Along `[m₀ + (ε₀/2)•n, m₀ + t•n]`, the ray exits `triClosed A B C` through one of its 3 edges!
    have hexit : ∃ s ∈ Set.Ioo (ε₀ / 2) t,
        m₀ + s • n ∈ closedSeg (p' A) (p' B) ∪ closedSeg (p' B) (p' C) ∪ closedSeg (p' C) (p' A) := by
      let S : Set ℝ := {s | ε₀ / 2 ≤ s ∧ s ≤ t ∧ m₀ + s • n ∈ triClosed (p' A) (p' B) (p' C)}
      have hSne : S.Nonempty := ⟨ε₀ / 2, le_rfl, htε.le, triOpen_subset_triClosed _ _ _ hin⟩
      have hSbdd : BddAbove S := ⟨t, fun _ hs => hs.2.1⟩
      set sstar := sSup S
      have hSclosed : IsClosed S := by
        have h1 : S = Set.Icc (ε₀ / 2) t ∩ (fun s : ℝ => m₀ + s • n) ⁻¹' triClosed (p' A) (p' B) (p' C) := by
          ext s; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage]; tauto
        rw [h1]
        exact isClosed_Icc.inter ((isClosed_triClosed hABC).preimage
          (continuous_const.add (continuous_id.smul continuous_const)))
      have hsstar_mem : sstar ∈ S := hSclosed.csSup_mem hSne hSbdd
      have hsstar_lt : sstar < t := lt_of_le_of_ne hsstar_mem.2.1 fun heq => hout (heq ▸ hsstar_mem.2.2)
      have hsstar_gt : ε₀ / 2 < sstar := by
        have hopen : IsOpen ((fun s : ℝ => m₀ + s • n) ⁻¹' triOpen (p' A) (p' B) (p' C)) :=
          (isOpen_triOpen hABC).preimage (continuous_const.add (continuous_id.smul continuous_const))
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (ε₀ / 2) hin
        let s₁ := min (ε₀ / 2 + δ / 2) t
        have hs₁_gt : ε₀ / 2 < s₁ := lt_min (by linarith) htε
        have hs₁_in : s₁ ∈ S := ⟨hs₁_gt.le, min_le_right _ _,
          triOpen_subset_triClosed _ _ _ (hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
            exact lt_of_le_of_lt (show s₁ - ε₀ / 2 ≤ δ / 2 by linarith [min_le_left (ε₀ / 2 + δ / 2) t]) (by linarith)))⟩
        exact lt_of_lt_of_le hs₁_gt (le_csSup hSbdd hs₁_in)
      have hnot_open : m₀ + sstar • n ∉ triOpen (p' A) (p' B) (p' C) := by
        intro hop
        have hopen : IsOpen ((fun s : ℝ => m₀ + s • n) ⁻¹' triOpen (p' A) (p' B) (p' C)) :=
          (isOpen_triOpen hABC).preimage (continuous_const.add (continuous_id.smul continuous_const))
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen sstar hop
        let s₁ := min (sstar + δ / 2) t
        have hs₁_gt : sstar < s₁ := lt_min (by linarith) hsstar_lt
        have hs₁_in : s₁ ∈ S := ⟨le_trans hsstar_mem.1 hs₁_gt.le, min_le_right _ _,
          triOpen_subset_triClosed _ _ _ (hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
            exact lt_of_le_of_lt (show s₁ - sstar ≤ δ / 2 by linarith [min_le_left (sstar + δ / 2) t]) (by linarith)))⟩
        linarith [le_csSup hSbdd hs₁_in]
      refine ⟨sstar, ⟨hsstar_gt, hsstar_lt⟩, ?_⟩
      rcases mem_triClosed_bdry_cases hsstar_mem.2.2 hnot_open with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    obtain ⟨s, ⟨hs1, hs2⟩, hsbd⟩ := hexit
    have hs_in_tri : m₀ + s • n ∈ triOpen (p' u) (p' v) (m₀ + t • n) := by
      have hs0 : 0 < s := by linarith
      refine ⟨(1 - s / t) / 2, (1 - s / t) / 2, s / t, ?_, ?_, div_pos hs0 htpos, by ring, ?_⟩
      · have : s / t < 1 := (div_lt_one htpos).mpr hs2
        linarith
      · have : s / t < 1 := (div_lt_one htpos).mpr hs2
        linarith
      · dsimp only [m₀]
        apply e2_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [htpos.ne']; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          field_simp [htpos.ne']; ring
    rcases hsbd with (h1 | h2) | h3
    · exact Set.disjoint_left.mp (hgt.2 A B hAB) h1 hs_in_tri
    · exact Set.disjoint_left.mp (hgt.2 B C hBC) h2 hs_in_tri
    · exact Set.disjoint_left.mp (hgt.2 C A hCA) h3 hs_in_tri
  obtain ⟨t₀, ht₀pos, hgt₀⟩ := hsmall
  let S₁ : Set ℝ := {t : ℝ | 0 < t ∧ GoodPt p' E u v (m₀ + t • n)}
  have hS₁_ne : S₁.Nonempty := ⟨t₀, ht₀pos, hgt₀⟩
  set tstar := sSup S₁
  have htstar_pos : 0 < tstar := lt_of_lt_of_le ht₀pos (le_csSup hbdd ⟨ht₀pos, hgt₀⟩)
  -- `GoodPt p' E u v (m₀ + tstar • n)` holds by taking `t < tstar` close to `tstar`.
  have hgtstar : GoodPt p' E u v (m₀ + tstar • n) := by
    refine ⟨by rw [hcross_ray]; exact mul_pos htstar_pos hn_norm_sq, fun a b hab => ?_⟩
    rw [Set.disjoint_left]
    intro q hq1 hq2
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hqeq⟩ := hq2
    let δ : ℝ := min α β
    have hδ : 0 < δ := lt_min hα hβ
    have ht_lt : γ / (γ + δ) * tstar < tstar := by
      have : γ / (γ + δ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith
    obtain ⟨t, ⟨htpos, hgt⟩, ht_gt⟩ := exists_lt_of_lt_csSup hS₁_ne ht_lt
    have ht_le : t ≤ tstar := le_csSup hbdd ⟨htpos, hgt⟩
    set c := γ * tstar / t
    have hc_pos : 0 < c := div_pos (mul_pos hγ htstar_pos) htpos
    have hc_lt : c < γ + δ := by
      dsimp only [c]
      rw [div_lt_iff₀ htpos]
      have := mul_lt_mul_of_pos_right ht_gt (show 0 < γ + δ by linarith)
      rw [mul_right_comm, div_mul_cancel₀ _ (show γ + δ ≠ 0 by linarith)] at this
      linarith
    have hc_ge : γ ≤ c := by
      dsimp only [c]
      rw [le_div_iff₀ htpos]
      nlinarith
    have hq_in_t : q ∈ triOpen (p' u) (p' v) (m₀ + t • n) := by
      refine ⟨α - (c - γ) / 2, β - (c - γ) / 2, c,
        by linarith [min_le_left α β], by linarith [min_le_right α β], hc_pos, by linarith, ?_⟩
      rw [hqeq]
      dsimp only [m₀, c]
      apply e2_ext
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [htpos.ne']; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [htpos.ne']; ring
    exact Set.disjoint_left.mp (hgt.2 a b hab) hq1 hq_in_t
  set zstar : E2 := m₀ + tstar • n
  have hF1_clear : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ δ : ℝ, 0 < δ → δ < η₀ →
      0 < cross (p' u) (p' v) (zstar + δ • n) ∧
      ∀ a b : Fin m', ({a, b} : Finset (Fin m')) ∈ ({({u, v} : Finset (Fin m'))} : Finset _) →
        Disjoint (closedSeg (p' a) (p' b)) (triOpen (p' u) (p' v) (zstar + δ • n)) := by
    refine ⟨1, by norm_num, fun δ hδ0 _ => ⟨?_, fun a b hab => ?_⟩⟩
    · have : zstar + δ • n = m₀ + (tstar + δ) • n := by dsimp only [zstar]; rw [add_smul, add_assoc]
      rw [this, hcross_ray]; exact mul_pos (by linarith) hn_norm_sq
    · rw [Finset.mem_singleton] at hab
      rw [Set.disjoint_left]
      intro q hq1 hq2
      have hpos : 0 < cross (p' u) (p' v) (zstar + δ • n) := by
        have : zstar + δ • n = m₀ + (tstar + δ) • n := by dsimp only [zstar]; rw [add_smul, add_assoc]
        rw [this, hcross_ray]; exact mul_pos (by linarith) hn_norm_sq
      have hqpos := ((mem_triOpen_iff hpos q).mp hq2).1
      have hseg : closedSeg (p' a) (p' b) = closedSeg (p' u) (p' v) := by
        have ha : a ∈ ({u, v} : Finset (Fin m')) := hab ▸ by simp
        have hb : b ∈ ({u, v} : Finset (Fin m')) := hab ▸ by simp
        have hne' : a ≠ b := pair_ne_of_mem hE.1 (hab ▸ huv)
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hne'
        · rfl
        · exact closedSeg_symm _ _
        · exact absurd rfl hne'
      linarith [cross_eq_zero_of_mem_closedSeg (hseg ▸ hq1)]
  have hblocked1 : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < η ∧ ¬ GoodPt p' E u v (zstar + δ • n) := by
    intro η hη
    refine ⟨η / 2, by linarith, by linarith, fun hgood => ?_⟩
    have hmem : tstar + η / 2 ∈ S₁ := by
      refine ⟨by linarith, ?_⟩
      have : m₀ + (tstar + η / 2) • n = zstar + (η / 2) • n := by dsimp only [zstar]; rw [add_smul, add_assoc]
      rwa [this]
    linarith [le_csSup hbdd hmem]
  obtain ⟨a, b, habE, hab_notF, y₁, ⟨hy₁_seg, hy₁_tri⟩, hy₁_pos⟩ :=
    goodPt_push_blocked hp' hE huv (Finset.mem_singleton_self _) hgtstar hF1_clear hblocked1
  rcases goodPt_touch_cases hp' hE hgtstar habE hy₁_seg hy₁_tri hy₁_pos with hwin | ⟨hzstar_ab, hsame_side⟩
  · exact hwin
  -- Stage 2: Slide along `closedSeg (p' a) (p' b)` from `zstar` toward an endpoint with `cross > 0`.
  obtain ⟨tz, htz0, htz1, hzeq⟩ := hzstar_ab
  have hab_pos : 0 < cross (p' u) (p' v) (p' a) ∨ 0 < cross (p' u) (p' v) (p' b) := by
    by_contra hle
    push Not at hle
    have := hgtstar.1
    rw [hzeq, cross_affine2] at this
    nlinarith
  -- WLOG slide toward `a₀` where `{a₀, b₀} = {a, b}` and `cross (p' u) (p' v) (p' a₀) > 0`.
  have hstage2 : ∀ (a₀ b₀ : Fin m'), ({a₀, b₀} : Finset (Fin m')) = {a, b} →
      0 < cross (p' u) (p' v) (p' a₀) → ∃ w : Fin m', GoodPt p' E u v (p' w) := by
    intro a₀ b₀ hpair ha₀_pos
    have ha₀b₀_E : ({a₀, b₀} : Finset (Fin m')) ∈ E := hpair ▸ habE
    have hseg_eq : closedSeg (p' a₀) (p' b₀) = closedSeg (p' a) (p' b) := by
      have ha' : a₀ ∈ ({a, b} : Finset (Fin m')) := hpair ▸ by simp
      have hb' : b₀ ∈ ({a, b} : Finset (Fin m')) := hpair ▸ by simp
      have hne' : a₀ ≠ b₀ := pair_ne_of_mem hE.1 ha₀b₀_E
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact absurd rfl hne'
      · rfl
      · exact closedSeg_symm _ _
      · exact absurd rfl hne'
    have hopen_eq : openSeg (p' a₀) (p' b₀) = openSeg (p' a) (p' b) := by
      have ha' : a₀ ∈ ({a, b} : Finset (Fin m')) := hpair ▸ by simp
      have hb' : b₀ ∈ ({a, b} : Finset (Fin m')) := hpair ▸ by simp
      have hne' : a₀ ≠ b₀ := pair_ne_of_mem hE.1 ha₀b₀_E
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact absurd rfl hne'
      · rfl
      · exact openSeg_symm _ _
      · exact absurd rfl hne'
    have hsame' : (0 ≤ cross (p' a₀) (p' b₀) (p' u) ∧ 0 ≤ cross (p' a₀) (p' b₀) (p' v)) ∨
        (cross (p' a₀) (p' b₀) (p' u) ≤ 0 ∧ cross (p' a₀) (p' b₀) (p' v) ≤ 0) := by
      have ha' : a₀ ∈ ({a, b} : Finset (Fin m')) := hpair ▸ by simp
      have hb' : b₀ ∈ ({a, b} : Finset (Fin m')) := hpair ▸ by simp
      have hne' : a₀ ≠ b₀ := pair_ne_of_mem hE.1 ha₀b₀_E
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hne'
      · rw [ha', hb']; exact hsame_side
      · rw [ha', hb']
        rcases hsame_side with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right
          rw [cross_swap12 (p' b) (p' a) (p' u), cross_swap12 (p' b) (p' a) (p' v)]
          exact ⟨by linarith, by linarith⟩
        · left
          rw [cross_swap12 (p' b) (p' a) (p' u), cross_swap12 (p' b) (p' a) (p' v)]
          exact ⟨by linarith, by linarith⟩
      · exact absurd (ha'.trans hb'.symm) hne'
    let zfun : ℝ → E2 := fun s => zstar + s • (p' a₀ - zstar)
    have hzfun_eq : ∀ s : ℝ, zfun s = (1 - s) • zstar + s • p' a₀ := by
      intro s; dsimp only [zfun]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
    have hzfun_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < cross (p' u) (p' v) (zfun s) := by
      intro s ⟨hs0, hs1⟩
      rw [hzfun_eq s, cross_affine2]
      rcases eq_or_lt_of_le hs0 with h0 | hpos
      · rw [← h0]; simpa using hgtstar.1
      · nlinarith [hgtstar.1, ha₀_pos]
    have hzfun_open : ∀ s ∈ Set.Ico (0 : ℝ) 1, zfun s ∈ openSeg (p' a₀) (p' b₀) := by
      intro s ⟨hs0, hs1⟩
      have hz_in_open : zstar ∈ openSeg (p' a₀) (p' b₀) :=
        hopen_eq.symm ▸ (⟨tz, htz0, htz1, hzeq⟩ : zstar ∈ openSeg (p' a) (p' b))
      obtain ⟨r, hr0, hr1, hr⟩ := hz_in_open
      refine ⟨(1 - s) * r, by nlinarith, by nlinarith, ?_⟩
      rw [hzfun_eq s, hr]
      apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
    have hzfun_ab_disj : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        Disjoint (closedSeg (p' a₀) (p' b₀)) (triOpen (p' u) (p' v) (zfun s)) := by
      intro s hs
      rw [Set.disjoint_left]
      intro q hq1 hq2
      have hcq : cross (p' a₀) (p' b₀) q = 0 := cross_eq_zero_of_mem_closedSeg hq1
      have hcz : cross (p' a₀) (p' b₀) (zfun s) = 0 := by
        have hmem : zfun s ∈ closedSeg (p' a₀) (p' b₀) := by
          rcases eq_or_lt_of_le hs.2 with rfl | hlt
          · rw [hzfun_eq]; simpa using left_mem_closedSeg (p' a₀) (p' b₀)
          · exact openSeg_subset_closedSeg _ _ (hzfun_open s ⟨hs.1, hlt⟩)
        exact cross_eq_zero_of_mem_closedSeg hmem
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hqeq⟩ := hq2
      rw [hqeq, cross_affine3 (p' a₀) (p' b₀) (p' u) (p' v) (zfun s) hsum, hcz, mul_zero, add_zero] at hcq
      have hnot_both0 : ¬ (cross (p' a₀) (p' b₀) (p' u) = 0 ∧ cross (p' a₀) (p' b₀) (p' v) = 0) := by
        rintro ⟨hu0, hv0⟩
        -- Then `u, v` are both on line `a₀ b₀`, hence `zfun s` is on line `u v`, contradicting `cross > 0`!
        have h1 : cross (p' u) (p' v) (zfun s) = 0 := by
          have hab_ne' : p' a₀ ≠ p' b₀ := fun h => pair_ne_of_mem hE.1 ha₀b₀_E (hp' h)
          have hparam : ∀ x : E2, cross (p' a₀) (p' b₀) x = 0 → ∃ r : ℝ, x = (1 - r) • p' a₀ + r • p' b₀ := by
            intro x hx
            have hd : p' b₀ - p' a₀ ≠ 0 := sub_ne_zero.mpr hab_ne'.symm
            by_cases h0 : p' b₀ 0 - p' a₀ 0 ≠ 0
            · refine ⟨(x 0 - p' a₀ 0) / (p' b₀ 0 - p' a₀ 0), e2_ext ?_ ?_⟩
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h0]; ring
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; unfold cross at hx; field_simp [h0]; linarith
            · push Not at h0
              have h1' : p' b₀ 1 - p' a₀ 1 ≠ 0 := fun h' => hd (e2_ext h0 h')
              have hx0 : x 0 - p' a₀ 0 = 0 := by
                unfold cross at hx; rw [h0, zero_mul, zero_sub, neg_eq_zero] at hx
                exact (mul_eq_zero.mp hx).resolve_left h1'
              refine ⟨(x 1 - p' a₀ 1) / (p' b₀ 1 - p' a₀ 1), e2_ext ?_ ?_⟩
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                have ha : p' b₀ 0 = p' a₀ 0 := by linarith
                have hx' : x 0 = p' a₀ 0 := by linarith
                rw [ha, hx']; ring
              · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [h1']; ring
          obtain ⟨ru, hru⟩ := hparam (p' u) hu0
          obtain ⟨rv, hrv⟩ := hparam (p' v) hv0
          obtain ⟨rz, hrz⟩ := hparam (zfun s) hcz
          rw [hru, hrv, hrz]; unfold cross
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        linarith [hzfun_pos s hs]
      rcases hsame' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases eq_or_lt_of_le h1 with hu0 | hupos
        · rcases eq_or_lt_of_le h2 with hv0 | hvpos
          · exact hnot_both0 ⟨hu0.symm, hv0.symm⟩
          · nlinarith
        · nlinarith
      · rcases eq_or_lt_of_le h1 with hu0 | huneg
        · rcases eq_or_lt_of_le h2 with hv0 | hvneg
          · exact hnot_both0 ⟨hu0, hv0⟩
          · nlinarith
        · nlinarith
    let S₂ : Set ℝ := {s : ℝ | 0 ≤ s ∧ s ≤ 1 ∧ GoodPt p' E u v (zfun s)}
    have hS₂_ne : S₂.Nonempty := ⟨0, le_rfl, by norm_num, by simpa [zfun] using hgtstar⟩
    have hS₂_bdd : BddAbove S₂ := ⟨1, fun _ hs => hs.2.1⟩
    set sstar := sSup S₂
    have hsstar_0 : 0 ≤ sstar := le_csSup hS₂_bdd ⟨le_rfl, by norm_num, by simpa [zfun] using hgtstar⟩
    have hsstar_1 : sstar ≤ 1 := csSup_le hS₂_ne fun _ hs => hs.2.1
    have hgsstar : GoodPt p' E u v (zfun sstar) := by
      rcases eq_or_lt_of_le hsstar_0 with h0 | hpos
      · rw [← h0]; simpa [zfun] using hgtstar
      · refine ⟨hzfun_pos sstar ⟨hsstar_0, hsstar_1⟩, fun c d hcd => ?_⟩
        rw [Set.disjoint_left]
        intro q hq1 hq2
        have hpos_s := hzfun_pos sstar ⟨hsstar_0, hsstar_1⟩
        have h1 := ((mem_triOpen_iff hpos_s q).mp hq2).1
        have h2 := ((mem_triOpen_iff hpos_s q).mp hq2).2.1
        have h3 := ((mem_triOpen_iff hpos_s q).mp hq2).2.2
        have hzfun_cont : Continuous zfun :=
          continuous_const.add (continuous_id.smul continuous_const)
        have hc2 : Continuous (fun s : ℝ => cross (p' v) (zfun s) q) := by
          have : (fun s : ℝ => cross (p' v) (zfun s) q) = fun s => -cross (p' v) q (zfun s) := by
            funext s; exact cross_swap23 _ _ _
          rw [this]; exact ((cross_continuous_third _ _).comp hzfun_cont).neg
        have hc3 : Continuous (fun s : ℝ => cross (zfun s) (p' u) q) := by
          have : (fun s : ℝ => cross (zfun s) (p' u) q) = fun s => cross (p' u) q (zfun s) := by
            funext s; exact cross_cyclic _ _ _
          rw [this]; exact (cross_continuous_third _ _).comp hzfun_cont
        have hev : ∀ᶠ s in 𝓝 sstar, 0 < cross (p' v) (zfun s) q ∧ 0 < cross (zfun s) (p' u) q :=
          (hc2.continuousAt.eventually (lt_mem_nhds h2)).and (hc3.continuousAt.eventually (lt_mem_nhds h3))
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
        obtain ⟨s, ⟨hs0, hs1, hgs⟩, hsgt⟩ := exists_lt_of_lt_csSup hS₂_ne (show sstar - δ < sstar by linarith)
        have hsle : s ≤ sstar := le_csSup hS₂_bdd ⟨hs0, hs1, hgs⟩
        have hdist : dist s sstar < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
        have ⟨hq2', hq3'⟩ := hball hdist
        have hq_in_s : q ∈ triOpen (p' u) (p' v) (zfun s) :=
          (mem_triOpen_iff hgs.1 q).mpr ⟨h1, hq2', hq3'⟩
        exact Set.disjoint_left.mp (hgs.2 c d hcd) hq1 hq_in_s
    by_cases hs1 : sstar = 1
    · refine ⟨a₀, ?_⟩
      have : zfun sstar = p' a₀ := by rw [hs1, hzfun_eq]; simp
      rwa [← this]
    · have hs_lt1 : sstar < 1 := lt_of_le_of_ne hsstar_1 hs1
      let F₂ : Finset (Finset (Fin m')) := {{u, v}, {a₀, b₀}}
      have hF2_clear : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ δ : ℝ, 0 < δ → δ < η₀ →
          0 < cross (p' u) (p' v) (zfun sstar + δ • (p' a₀ - zstar)) ∧
          ∀ c d : Fin m', ({c, d} : Finset (Fin m')) ∈ F₂ →
            Disjoint (closedSeg (p' c) (p' d))
              (triOpen (p' u) (p' v) (zfun sstar + δ • (p' a₀ - zstar))) := by
        refine ⟨1 - sstar, by linarith, fun δ hδ0 hδ1 => ?_⟩
        have hshift : zfun sstar + δ • (p' a₀ - zstar) = zfun (sstar + δ) := by
          dsimp only [zfun]; rw [add_smul, add_assoc]
        rw [hshift]
        have hsδ : sstar + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        refine ⟨hzfun_pos (sstar + δ) hsδ, fun c d hcd => ?_⟩
        simp only [F₂, Finset.mem_insert, Finset.mem_singleton] at hcd
        rcases hcd with h1 | h2
        · rw [Set.disjoint_left]
          intro q hq1 hq2
          have hqpos := ((mem_triOpen_iff (hzfun_pos (sstar + δ) hsδ) q).mp hq2).1
          have hseg : closedSeg (p' c) (p' d) = closedSeg (p' u) (p' v) := by
            have hc : c ∈ ({u, v} : Finset (Fin m')) := h1 ▸ by simp
            have hd : d ∈ ({u, v} : Finset (Fin m')) := h1 ▸ by simp
            have hne' : c ≠ d := pair_ne_of_mem hE.1 (h1 ▸ huv)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
            rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
            · exact absurd rfl hne'
            · rfl
            · exact closedSeg_symm _ _
            · exact absurd rfl hne'
          linarith [cross_eq_zero_of_mem_closedSeg (hseg ▸ hq1)]
        · have hseg : closedSeg (p' c) (p' d) = closedSeg (p' a₀) (p' b₀) := by
            have hc : c ∈ ({a₀, b₀} : Finset (Fin m')) := h2 ▸ by simp
            have hd : d ∈ ({a₀, b₀} : Finset (Fin m')) := h2 ▸ by simp
            have hne' : c ≠ d := pair_ne_of_mem hE.1 (h2 ▸ ha₀b₀_E)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
            rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
            · exact absurd rfl hne'
            · rfl
            · exact closedSeg_symm _ _
            · exact absurd rfl hne'
          rw [hseg]
          exact hzfun_ab_disj (sstar + δ) hsδ
      have hblocked2 : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
          ¬ GoodPt p' E u v (zfun sstar + δ • (p' a₀ - zstar)) := by
        intro η hη
        let δ := min (η / 2) ((1 - sstar) / 2)
        refine ⟨δ, lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith),
          fun hgood => ?_⟩
        have hshift : zfun sstar + δ • (p' a₀ - zstar) = zfun (sstar + δ) := by
          dsimp only [zfun]; rw [add_smul, add_assoc]
        rw [hshift] at hgood
        have hmem : sstar + δ ∈ S₂ :=
          ⟨by linarith [lt_min (show 0 < η / 2 by linarith) (show 0 < (1 - sstar) / 2 by linarith)],
           by linarith [min_le_right (η / 2) ((1 - sstar) / 2)], hgood⟩
        have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
        linarith [le_csSup hS₂_bdd hmem]
      obtain ⟨c, d, hcdE, hcd_notF, y₂, ⟨hy₂_seg, hy₂_tri⟩, hy₂_pos⟩ :=
        goodPt_push_blocked hp' hE huv (Finset.mem_insert_self _ _) hgsstar hF2_clear hblocked2
      rcases goodPt_touch_cases hp' hE hgsstar hcdE hy₂_seg hy₂_tri hy₂_pos with hwin | ⟨hz_cd, _⟩
      · exact hwin
      · exfalso
        have hne_ab : ({c, d} : Finset (Fin m')) ≠ {a₀, b₀} := fun h =>
          hcd_notF (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact Set.disjoint_left.mp (hE.2.2 c d a₀ b₀ hcdE ha₀b₀_E hne_ab) hz_cd
          (hzfun_open sstar ⟨hsstar_0, hs_lt1⟩)
  rcases hab_pos with ha | hb
  · exact hstage2 a b rfl ha
  · exact hstage2 b a (Finset.pair_comm b a) hb


private lemma edge_mem_of_tri_eq {m' : ℕ} {E : Finset (Finset (Fin m'))}
    {a b c x y : Fin m'} (hab : ({a, b} : Finset (Fin m')) ∈ E)
    (hbc : ({b, c} : Finset (Fin m')) ∈ E) (hca : ({c, a} : Finset (Fin m')) ∈ E)
    (hx : x ∈ ({a, b, c} : Finset (Fin m'))) (hy : y ∈ ({a, b, c} : Finset (Fin m'))) (hxy : x ≠ y) :
    ({x, y} : Finset (Fin m')) ∈ E := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with h1 | h1 | h1 <;> rcases hy with h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hxy
  · rw [h1, h2]; exact hab
  · rw [h1, h2, Finset.pair_comm]; exact hca
  · rw [h1, h2, Finset.pair_comm]; exact hab
  · exact absurd (h1.trans h2.symm) hxy
  · rw [h1, h2]; exact hbc
  · rw [h1, h2]; exact hca
  · rw [h1, h2, Finset.pair_comm]; exact hbc
  · exact absurd (h1.trans h2.symm) hxy

private lemma seg_eq_of_pair_eq {m' : ℕ} (p' : Fin m' → E2) {a b c d : Fin m'}
    (hne : a ≠ b) (heq : ({a, b} : Finset (Fin m')) = {c, d}) :
    closedSeg (p' a) (p' b) = closedSeg (p' c) (p' d) := by
  have ha : a ∈ ({c, d} : Finset (Fin m')) := heq ▸ by simp
  have hb : b ∈ ({c, d} : Finset (Fin m')) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with h1 | h1 <;> rcases hb with h2 | h2
  · exact absurd (h1.trans h2.symm) hne
  · rw [h1, h2]
  · rw [h1, h2]; exact closedSeg_symm _ _
  · exact absurd (h1.trans h2.symm) hne

/-- Empty triangles formed by a good edge set `E`. -/
private noncomputable def emptyTris {m' : ℕ} (p' : Fin m' → E2) (E : Finset (Finset (Fin m'))) :
    Finset (Finset (Fin m')) := by
  classical
  exact ((Finset.univ : Finset (Fin m')).powersetCard 3).filter fun t =>
    ∃ u v w : Fin m', t = {u, v, w} ∧
      ({u, v} : Finset (Fin m')) ∈ E ∧ ({v, w} : Finset (Fin m')) ∈ E ∧ ({w, u} : Finset (Fin m')) ∈ E ∧
      0 < cross (p' u) (p' v) (p' w) ∧
      ∀ z : Fin m', z ∉ t → p' z ∉ triClosed (p' u) (p' v) (p' w)

private lemma mem_emptyTris_iff {m' : ℕ} {p' : Fin m' → E2} {E : Finset (Finset (Fin m'))}
    {t : Finset (Fin m')} :
    t ∈ emptyTris p' E ↔
      t.card = 3 ∧ ∃ u v w : Fin m', t = {u, v, w} ∧
        ({u, v} : Finset (Fin m')) ∈ E ∧ ({v, w} : Finset (Fin m')) ∈ E ∧ ({w, u} : Finset (Fin m')) ∈ E ∧
        0 < cross (p' u) (p' v) (p' w) ∧
        ∀ z : Fin m', z ∉ t → p' z ∉ triClosed (p' u) (p' v) (p' w) := by
  classical
  simp [emptyTris, Finset.mem_filter, Finset.mem_powersetCard]

private lemma emptyTri_triOpen_disjoint_closedSeg {m' : ℕ} {p' : Fin m' → E2}
    (hp' : Function.Injective p') {E : Finset (Finset (Fin m'))} (hE : IsGood p' E)
    {u v w : Fin m'} (huv : ({u, v} : Finset (Fin m')) ∈ E)
    (hvw : ({v, w} : Finset (Fin m')) ∈ E) (hwu : ({w, u} : Finset (Fin m')) ∈ E)
    (hpos : 0 < cross (p' u) (p' v) (p' w))
    (hempty : ∀ z : Fin m', z ∉ ({u, v, w} : Finset (Fin m')) → p' z ∉ triClosed (p' u) (p' v) (p' w))
    {a b : Fin m'} (hab : ({a, b} : Finset (Fin m')) ∈ E) :
    Disjoint (closedSeg (p' a) (p' b)) (triOpen (p' u) (p' v) (p' w)) := by
  rw [Set.disjoint_left]
  intro q hqseg hqtri
  -- Neither `p' a` nor `p' b` can lie in `triOpen (p' u) (p' v) (p' w)`:
  -- if `a ∈ {u, v, w}` it has a zero barycentric coord; if `a ∉ {u, v, w}`, `hempty` rules it out!
  have hnot_open : ∀ z : Fin m', p' z ∉ triOpen (p' u) (p' v) (p' w) := by
    intro z hz
    by_cases hmem : z ∈ ({u, v, w} : Finset (Fin m'))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      have h3 := (mem_triOpen_iff hpos (p' z)).mp hz
      rcases hmem with hz | hz | hz
      · rw [hz] at h3; linarith [cross_self_mid (p' u) (p' v)]
      · rw [hz] at h3; linarith [cross_self_right (p' u) (p' v)]
      · rw [hz] at h3; linarith [cross_self_right (p' v) (p' w)]
    · exact hempty z hmem (triOpen_subset_triClosed _ _ _ hz)
  -- Since `q ∈ triOpen` and `p' a, p' b ∉ triOpen`, the segment `[q, p' a]` exits `triOpen` through an edge of `{u, v, w}`.
  obtain ⟨t, ht0, ht1, hqt⟩ := hqseg
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h => hnot_open a (by rw [← h, sub_zero, one_smul, zero_smul, add_zero] at hqt; exact hqt ▸ hqtri)
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 fun h => hnot_open b (by rw [h, sub_self, zero_smul, one_smul, zero_add] at hqt; exact hqt ▸ hqtri)
  -- Find exit point on `[q, p' b]` (i.e. parameter `s ∈ (t, 1]` where `(1 - s)•p' a + s•p' b` leaves `triOpen`).
  let f : ℝ → E2 := fun s => (1 - s) • p' a + s • p' b
  have hf_cont : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  let S : Set ℝ := {s | t ≤ s ∧ s ≤ 1 ∧ f s ∈ triClosed (p' u) (p' v) (p' w)}
  have hSne : S.Nonempty := ⟨t, le_rfl, ht1, by show (1 - t) • p' a + t • p' b ∈ triClosed (p' u) (p' v) (p' w); rw [← hqt]; exact triOpen_subset_triClosed _ _ _ hqtri⟩
  have hSbdd : BddAbove S := ⟨1, fun _ hs => hs.2.1⟩
  have hSclosed : IsClosed S := by
    have h1 : S = Set.Icc t 1 ∩ f ⁻¹' triClosed (p' u) (p' v) (p' w) := by
      ext s; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage]; tauto
    rw [h1]; exact isClosed_Icc.inter ((isClosed_triClosed hpos).preimage hf_cont)
  set sstar := sSup S
  have hsstar_mem : sstar ∈ S := hSclosed.csSup_mem hSne hSbdd
  have hsstar_gt : t < sstar := by
    have hopen : IsOpen (f ⁻¹' triOpen (p' u) (p' v) (p' w)) := (isOpen_triOpen hpos).preimage hf_cont
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t (by change (1 - t) • p' a + t • p' b ∈ triOpen (p' u) (p' v) (p' w); rw [← hqt]; exact hqtri)
    let s₁ := min (t + δ / 2) 1
    have hs₁_gt : t < s₁ := lt_min (by linarith) ht_lt1
    have hs₁_in : s₁ ∈ S := ⟨hs₁_gt.le, min_le_right _ _,
      triOpen_subset_triClosed _ _ _ (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        exact lt_of_le_of_lt (show s₁ - t ≤ δ / 2 by linarith [min_le_left (t + δ / 2) 1]) (by linarith)))⟩
    exact lt_of_lt_of_le hs₁_gt (le_csSup hSbdd hs₁_in)
  have hnot_open_sstar : f sstar ∉ triOpen (p' u) (p' v) (p' w) := by
    by_cases hs1 : sstar = 1
    · rw [hs1]; simpa [f] using hnot_open b
    · intro hop
      have hopen : IsOpen (f ⁻¹' triOpen (p' u) (p' v) (p' w)) := (isOpen_triOpen hpos).preimage hf_cont
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen sstar hop
      let s₁ := min (sstar + δ / 2) 1
      have hs₁_gt : sstar < s₁ := lt_min (by linarith) (lt_of_le_of_ne hsstar_mem.2.1 hs1)
      have hs₁_in : s₁ ∈ S := ⟨le_trans hsstar_mem.1 hs₁_gt.le, min_le_right _ _,
        triOpen_subset_triClosed _ _ _ (hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
          exact lt_of_le_of_lt (show s₁ - sstar ≤ δ / 2 by linarith [min_le_left (sstar + δ / 2) 1]) (by linarith)))⟩
      linarith [le_csSup hSbdd hs₁_in]
  -- Now `f sstar` lies on one of the 3 closed edges of `{u, v, w}`, and `f sstar ∈ closedSeg (p' a) (p' b)`.
  -- If `sstar < 1`, then `f sstar ∈ openSeg (p' a) (p' b)` cannot meet any other edge of `E`!
  -- If `sstar = 1`, then `p' b ∈ triClosed (p' u) (p' v) (p' w)`, so `b ∈ {u, v, w}`, and symmetrically `a ∈ {u, v, w}`,
  -- so `{a, b}` is an edge of `{u, v, w}`, contradicting `q ∈ triOpen`!
  have hbdry_hit : ∀ s₀ : ℝ, 0 < s₀ → s₀ < 1 → f s₀ ∈ triClosed (p' u) (p' v) (p' w) →
      f s₀ ∉ triOpen (p' u) (p' v) (p' w) → False := by
    intro s₀ hs₀0 hs₀1 hs₀tri hs₀nopen
    have hf_open : f s₀ ∈ openSeg (p' a) (p' b) := ⟨s₀, hs₀0, hs₀1, rfl⟩
    have hnot_edge : ∀ x y : Fin m', ({x, y} : Finset (Fin m')) ∈ E →
        f s₀ ∈ closedSeg (p' x) (p' y) → ({a, b} : Finset (Fin m')) = {x, y} := by
      intro x y hxy hmem
      by_contra hne
      obtain ⟨z, hz1, _, hqz⟩ :=
        closedSeg_inter_of_isGood hp' hE hab hxy hne (openSeg_subset_closedSeg _ _ hf_open) hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
      rcases hz1 with hza | hzb
      · rw [hza] at hqz
        have hab_ne : p' a ≠ p' b := fun h => pair_ne_of_mem hE.1 hab (hp' h)
        have : s₀ • (p' b - p' a) = 0 := by
          apply e2_ext
          · have h0 := congrArg (fun p : E2 => p 0) hqz
            change (1 - s₀) * p' a 0 + s₀ * p' b 0 = p' a 0 at h0
            change s₀ * (p' b 0 - p' a 0) = 0; linarith
          · have h1 := congrArg (fun p : E2 => p 1) hqz
            change (1 - s₀) * p' a 1 + s₀ * p' b 1 = p' a 1 at h1
            change s₀ * (p' b 1 - p' a 1) = 0; linarith
        rcases smul_eq_zero.mp this with h0 | hsub
        · linarith
        · exact hab_ne (sub_eq_zero.mp hsub).symm
      · rw [hzb] at hqz
        have hab_ne : p' a ≠ p' b := fun h => pair_ne_of_mem hE.1 hab (hp' h)
        have : (1 - s₀) • (p' a - p' b) = 0 := by
          apply e2_ext
          · have h0 := congrArg (fun p : E2 => p 0) hqz
            change (1 - s₀) * p' a 0 + s₀ * p' b 0 = p' b 0 at h0
            change (1 - s₀) * (p' a 0 - p' b 0) = 0; linarith
          · have h1 := congrArg (fun p : E2 => p 1) hqz
            change (1 - s₀) * p' a 1 + s₀ * p' b 1 = p' b 1 at h1
            change (1 - s₀) * (p' a 1 - p' b 1) = 0; linarith
        rcases smul_eq_zero.mp this with h0 | hsub
        · linarith
        · exact hab_ne (sub_eq_zero.mp hsub)
    have hnot_side : ∀ x y : Fin m', ({x, y} : Finset (Fin m')) = {u, v} ∨
        ({x, y} : Finset (Fin m')) = {v, w} ∨ ({x, y} : Finset (Fin m')) = {w, u} →
        ({a, b} : Finset (Fin m')) = {x, y} → False := by
      intro x y hside heq
      have hseg_eq : closedSeg (p' a) (p' b) = closedSeg (p' x) (p' y) := by
        have ha : a ∈ ({x, y} : Finset (Fin m')) := heq ▸ by simp
        have hb : b ∈ ({x, y} : Finset (Fin m')) := heq ▸ by simp
        have hne' : a ≠ b := pair_ne_of_mem hE.1 hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hne'
        · rfl
        · exact closedSeg_symm _ _
        · exact absurd rfl hne'
      have hq3 := (mem_triOpen_iff hpos q).mp hqtri
      have hqxy : q ∈ closedSeg (p' x) (p' y) := hseg_eq ▸ ⟨t, ht0, ht1, hqt⟩
      rcases hside with h1 | h2 | h3
      · have hseg2 : closedSeg (p' x) (p' y) = closedSeg (p' u) (p' v) := by
          have hx : x ∈ ({u, v} : Finset (Fin m')) := h1 ▸ by simp
          have hy : y ∈ ({u, v} : Finset (Fin m')) := h1 ▸ by simp
          have hne' : x ≠ y := pair_ne_of_mem hE.1 (heq ▸ hab)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hne'
          · rfl
          · exact closedSeg_symm _ _
          · exact absurd rfl hne'
        linarith [cross_eq_zero_of_mem_closedSeg (hseg2 ▸ hqxy)]
      · have hseg2 : closedSeg (p' x) (p' y) = closedSeg (p' v) (p' w) := by
          have hx : x ∈ ({v, w} : Finset (Fin m')) := h2 ▸ by simp
          have hy : y ∈ ({v, w} : Finset (Fin m')) := h2 ▸ by simp
          have hne' : x ≠ y := pair_ne_of_mem hE.1 (heq ▸ hab)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hne'
          · rfl
          · exact closedSeg_symm _ _
          · exact absurd rfl hne'
        linarith [cross_eq_zero_of_mem_closedSeg (hseg2 ▸ hqxy)]
      · have hseg2 : closedSeg (p' x) (p' y) = closedSeg (p' w) (p' u) := by
          have hx : x ∈ ({w, u} : Finset (Fin m')) := h3 ▸ by simp
          have hy : y ∈ ({w, u} : Finset (Fin m')) := h3 ▸ by simp
          have hne' : x ≠ y := pair_ne_of_mem hE.1 (heq ▸ hab)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact absurd rfl hne'
          · rfl
          · exact closedSeg_symm _ _
          · exact absurd rfl hne'
        linarith [cross_eq_zero_of_mem_closedSeg (hseg2 ▸ hqxy)]
    rcases mem_triClosed_bdry_cases hs₀tri hs₀nopen with h1 | h2 | h3
    · exact hnot_side u v (Or.inl rfl) (hnot_edge u v huv h1)
    · exact hnot_side v w (Or.inr (Or.inl rfl)) (hnot_edge v w hvw h2)
    · exact hnot_side w u (Or.inr (Or.inr rfl)) (hnot_edge w u hwu h3)
  by_cases hs1 : sstar < 1
  · exact hbdry_hit sstar (lt_trans ht_pos hsstar_gt) hs1 hsstar_mem.2.2 hnot_open_sstar
  · have hseq1 : sstar = 1 := le_antisymm hsstar_mem.2.1 (not_lt.mp hs1)
    have hb_in : p' b ∈ triClosed (p' u) (p' v) (p' w) := by
      have := hsstar_mem.2.2; rw [hseq1] at this; simpa [f] using this
    have hb_mem : b ∈ ({u, v, w} : Finset (Fin m')) := by
      by_contra hnot; exact hempty b hnot hb_in
    -- Symmetrically check the infimum toward `a` (parameter `0`)!
    let S' : Set ℝ := {s | 0 ≤ s ∧ s ≤ t ∧ f s ∈ triClosed (p' u) (p' v) (p' w)}
    have hS'ne : S'.Nonempty := ⟨t, ht0, le_rfl, by show (1 - t) • p' a + t • p' b ∈ triClosed (p' u) (p' v) (p' w); rw [← hqt]; exact triOpen_subset_triClosed _ _ _ hqtri⟩
    have hS'bdd : BddBelow S' := ⟨0, fun _ hs => hs.1⟩
    have hS'closed : IsClosed S' := by
      have h1 : S' = Set.Icc 0 t ∩ f ⁻¹' triClosed (p' u) (p' v) (p' w) := by
        ext s; simp only [S', mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage]; tauto
      rw [h1]; exact isClosed_Icc.inter ((isClosed_triClosed hpos).preimage hf_cont)
    set smin := sInf S'
    have hsmin_mem : smin ∈ S' := hS'closed.csInf_mem hS'ne hS'bdd
    have hsmin_lt : smin < t := by
      have hopen : IsOpen (f ⁻¹' triOpen (p' u) (p' v) (p' w)) := (isOpen_triOpen hpos).preimage hf_cont
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen t (by change (1 - t) • p' a + t • p' b ∈ triOpen (p' u) (p' v) (p' w); rw [← hqt]; exact hqtri)
      let s₁ := max (t - δ / 2) 0
      have hs₁_lt : s₁ < t := max_lt (by linarith) ht_pos
      have hs₁_in : s₁ ∈ S' := ⟨le_max_right _ _, hs₁_lt.le,
        triOpen_subset_triClosed _ _ _ (hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
          exact lt_of_le_of_lt (show -(s₁ - t) ≤ δ / 2 by linarith [le_max_left (t - δ / 2) 0]) (by linarith)))⟩
      exact lt_of_le_of_lt (csInf_le hS'bdd hs₁_in) hs₁_lt
    have hnot_open_smin : f smin ∉ triOpen (p' u) (p' v) (p' w) := by
      by_cases hs0 : smin = 0
      · rw [hs0]; simpa [f] using hnot_open a
      · intro hop
        have hopen : IsOpen (f ⁻¹' triOpen (p' u) (p' v) (p' w)) := (isOpen_triOpen hpos).preimage hf_cont
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen smin hop
        let s₁ := max (smin - δ / 2) 0
        have hs₁_lt : s₁ < smin := max_lt (by linarith) (lt_of_le_of_ne hsmin_mem.1 (Ne.symm hs0))
        have hs₁_in : s₁ ∈ S' := ⟨le_max_right _ _, le_trans hs₁_lt.le hsmin_mem.2.1,
          triOpen_subset_triClosed _ _ _ (hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
            exact lt_of_le_of_lt (show -(s₁ - smin) ≤ δ / 2 by linarith [le_max_left (smin - δ / 2) 0]) (by linarith)))⟩
        linarith [csInf_le hS'bdd hs₁_in]
    by_cases hs0 : 0 < smin
    · exact hbdry_hit smin hs0 (lt_trans hsmin_lt ht_lt1) hsmin_mem.2.2 hnot_open_smin
    · have hseq0 : smin = 0 := le_antisymm (not_lt.mp hs0) hsmin_mem.1
      have ha_in : p' a ∈ triClosed (p' u) (p' v) (p' w) := by
        have := hsmin_mem.2.2; rw [hseq0] at this; simpa [f] using this
      have ha_mem : a ∈ ({u, v, w} : Finset (Fin m')) := by
        by_contra hnot; exact hempty a hnot ha_in
      have hab_ne : a ≠ b := pair_ne_of_mem hE.1 hab
      have hq3 := (mem_triOpen_iff hpos q).mp hqtri
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
      have hqseg_ab : q ∈ closedSeg (p' a) (p' b) := ⟨t, ht0, ht1, hqt⟩
      rcases ha_mem with ha | ha | ha <;> rcases hb_mem with hb | hb | hb
      · exact hab_ne (ha.trans hb.symm)
      · rw [ha, hb] at hqseg_ab; linarith [cross_eq_zero_of_mem_closedSeg hqseg_ab]
      · rw [ha, hb, closedSeg_symm] at hqseg_ab; linarith [cross_eq_zero_of_mem_closedSeg hqseg_ab]
      · rw [ha, hb, closedSeg_symm] at hqseg_ab; linarith [cross_eq_zero_of_mem_closedSeg hqseg_ab]
      · exact hab_ne (ha.trans hb.symm)
      · rw [ha, hb] at hqseg_ab; linarith [cross_eq_zero_of_mem_closedSeg hqseg_ab]
      · rw [ha, hb] at hqseg_ab; linarith [cross_eq_zero_of_mem_closedSeg hqseg_ab]
      · rw [ha, hb, closedSeg_symm] at hqseg_ab; linarith [cross_eq_zero_of_mem_closedSeg hqseg_ab]
      · exact hab_ne (ha.trans hb.symm)

/-- Maximality of `E` + a left-clear vertex gives an empty triangle `{u, v, w} ∈ emptyTris p' E`. -/
private lemma exists_left_triangle {m' : ℕ} {p' : Fin m' → E2} (hp' : Function.Injective p')
    {E : Finset (Finset (Fin m'))} (hE : IsGood p' E)
    (hmax : ∀ E' : Finset (Finset (Fin m')), E ⊆ E' → IsGood p' E' → E' = E)
    {u v : Fin m'} (huv : ({u, v} : Finset (Fin m')) ∈ E)
    (hclear : ∃ w : Fin m', GoodPt p' E u v (p' w)) :
    ∃ w : Fin m', 0 < cross (p' u) (p' v) (p' w) ∧ ({u, v, w} : Finset (Fin m')) ∈ emptyTris p' E := by
  classical
  let W : Finset (Fin m') := Finset.univ.filter fun w => GoodPt p' E u v (p' w)
  have hWne : W.Nonempty := by
    obtain ⟨w, hw⟩ := hclear
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  obtain ⟨w, hwW, hw_min⟩ := W.exists_min_image (fun x => cross (p' u) (p' v) (p' x)) hWne
  have hw : GoodPt p' E u v (p' w) := (Finset.mem_filter.mp hwW).2
  have huv_ne : u ≠ v := pair_ne_of_mem hE.1 huv
  have huw_ne : u ≠ w := fun h => by subst h; linarith [hw.1, cross_self_mid (p' u) (p' v)]
  have hvw_ne : v ≠ w := fun h => by subst h; linarith [hw.1, cross_self_right (p' u) (p' v)]
  -- 1. No vertex `z ∉ {u, v, w}` lies in `triClosed (p' u) (p' v) (p' w)`.
  have hempty : ∀ z : Fin m', z ∉ ({u, v, w} : Finset (Fin m')) →
      p' z ∉ triClosed (p' u) (p' v) (p' w) := by
    intro z hz hzin
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    have hnot_open : p' z ∉ triOpen (p' u) (p' v) (p' w) := by
      intro hop
      -- Wait: if `z` is in `triOpen`, then `z` is also left-clear with STRICTLY smaller `cross`!
      have hz_cross : 0 < cross (p' u) (p' v) (p' z) := ((mem_triOpen_iff hw.1 (p' z)).mp hop).1
      have hz_lt : cross (p' u) (p' v) (p' z) < cross (p' u) (p' v) (p' w) := by
        obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hzeq⟩ := hop
        rw [hzeq, cross_affine3 (p' u) (p' v) (p' u) (p' v) (p' w) hsum,
          cross_self_mid, cross_self_right]
        simp only [mul_zero, zero_add]
        have hγ1 : γ < 1 := by linarith
        nlinarith [hw.1]
      have hz_good : GoodPt p' E u v (p' z) :=
        ⟨hz_cross, fun a b hab => (hw.2 a b hab).mono_right
          (triOpen_subset_triOpen_of_mem_triClosed hw.1 hzin hz_cross)⟩
      have := hw_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_good⟩)
      linarith
    rcases mem_triClosed_bdry_cases hzin hnot_open with huvs | hvws | hwus
    · rcases (mem_closedSeg_iff (p' u) (p' v) (p' z)).mp huvs with ho | heq | heq
      · exact hE.2.1 u v huv z hz.1 hz.2.1 ho
      · exact hz.1 (hp' heq)
      · exact hz.2.1 (hp' heq)
    · rcases (mem_closedSeg_iff (p' v) (p' w) (p' z)).mp hvws with ho | heq | heq
      · obtain ⟨t, ht0, ht1, hzeq⟩ := ho
        have hz_cross : 0 < cross (p' u) (p' v) (p' z) := by
          rw [hzeq, cross_affine2, cross_self_right, mul_zero, zero_add]
          exact mul_pos ht0 hw.1
        have hz_lt : cross (p' u) (p' v) (p' z) < cross (p' u) (p' v) (p' w) := by
          rw [hzeq, cross_affine2, cross_self_right, mul_zero, zero_add]
          nlinarith [hw.1]
        have hz_good : GoodPt p' E u v (p' z) :=
          ⟨hz_cross, fun a b hab => (hw.2 a b hab).mono_right
            (triOpen_subset_triOpen_of_mem_triClosed hw.1 hzin hz_cross)⟩
        linarith [hw_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_good⟩)]
      · exact hz.2.1 (hp' heq)
      · exact hz.2.2 (hp' heq)
    · rcases (mem_closedSeg_iff (p' w) (p' u) (p' z)).mp hwus with ho | heq | heq
      · obtain ⟨t, ht0, ht1, hzeq⟩ := ho
        have hz_cross : 0 < cross (p' u) (p' v) (p' z) := by
          rw [hzeq, cross_affine2, cross_self_mid, mul_zero, add_zero]
          exact mul_pos (by linarith) hw.1
        have hz_lt : cross (p' u) (p' v) (p' z) < cross (p' u) (p' v) (p' w) := by
          rw [hzeq, cross_affine2, cross_self_mid, mul_zero, add_zero]
          nlinarith [hw.1]
        have hz_good : GoodPt p' E u v (p' z) :=
          ⟨hz_cross, fun a b hab => (hw.2 a b hab).mono_right
            (triOpen_subset_triOpen_of_mem_triClosed hw.1 hzin hz_cross)⟩
        linarith [hw_min z (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz_good⟩)]
      · exact hz.2.2 (hp' heq)
      · exact hz.1 (hp' heq)
  -- 2. By maximality of `E`, both `{w, u}` and `{v, w}` belong to `E`!
  have hadd_edge : ∀ (x y : Fin m'), ((x = u ∧ y = w) ∨ (x = v ∧ y = w)) →
      ({x, y} : Finset (Fin m')) ∈ E := by
    intro x y hxy
    have hne : x ≠ y := by rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> (subst x; subst y; assumption)
    have hpxy : p' x ≠ p' y := fun h => hne (hp' h)
    have hno_vert : ∀ z : Fin m', z ≠ x → z ≠ y → p' z ∉ openSeg (p' x) (p' y) := by
      intro z hzx hzy hzopen
      have hzin : p' z ∈ triClosed (p' u) (p' v) (p' w) := by
        obtain ⟨t, ht0, ht1, hzeq⟩ := hzopen
        rw [hzeq]
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · rw [hx, hy]; refine ⟨1 - t, 0, t, by linarith, le_rfl, ht0.le, by ring, ?_⟩
          apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        · rw [hx, hy]; refine ⟨0, 1 - t, t, le_rfl, by linarith, ht0.le, by ring, ?_⟩
          apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      by_cases hmem : z ∈ ({u, v, w} : Finset (Fin m'))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · subst x; subst y; rcases hmem with hzu | hzv | hzw
          · exact hzx hzu
          · rw [hzv] at hzopen; linarith [cross_eq_zero_of_mem_openSeg hzopen, cross_swap23 (p' u) (p' v) (p' w), hw.1]
          · exact hzy hzw
        · subst x; subst y; rcases hmem with hzu | hzv | hzw
          · rw [hzu] at hzopen; linarith [cross_eq_zero_of_mem_openSeg hzopen, cross_cyclic (p' u) (p' v) (p' w), hw.1]
          · exact hzx hzv
          · exact hzy hzw
      · exact hempty z hmem hzin
    by_contra hnotE
    have hgood' : IsGood p' (insert ({x, y} : Finset (Fin m')) E) := by
      refine ⟨fun e he => ?_, fun a b hab z hza hzb => ?_, fun a₁ b₁ a₂ b₂ h1 h2 hne12 => ?_⟩
      · rcases Finset.mem_insert.mp he with rfl | heE
        · exact Finset.card_pair hne
        · exact hE.1 e heE
      · rcases Finset.mem_insert.mp hab with h1 | heE
        · have hseg : openSeg (p' a) (p' b) = openSeg (p' x) (p' y) := by
            have ha : a ∈ ({x, y} : Finset (Fin m')) := h1 ▸ by simp
            have hb : b ∈ ({x, y} : Finset (Fin m')) := h1 ▸ by simp
            have hne' : a ≠ b := by
              intro h; subst h; have := Finset.card_pair hne; rw [← h1] at this; simp at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hne'
            · rfl
            · exact openSeg_symm _ _
            · exact absurd rfl hne'
          rw [hseg]
          have hzx : z ≠ x := fun h => by
            subst h
            have hx : z ∈ ({a, b} : Finset (Fin m')) := h1.symm ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> contradiction
          have hzy : z ≠ y := fun h => by
            subst h
            have hy : z ∈ ({a, b} : Finset (Fin m')) := h1.symm ▸ by simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl <;> contradiction
          exact hno_vert z hzx hzy
        · exact hE.2.1 a b heE z hza hzb
      · have hdisj_new : ∀ a b : Fin m', ({a, b} : Finset (Fin m')) ∈ E →
            Disjoint (openSeg (p' x) (p' y)) (openSeg (p' a) (p' b)) := by
          intro a b hab
          rw [Set.disjoint_left]
          intro q hqxy hqab
          have hcol_a : cross (p' x) (p' y) (p' a) = 0 := by
            by_contra hnc
            rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · subst x; subst y
              obtain ⟨q', hq'1, hq'2⟩ := openSeg_enters_triOpen hw.1 hqxy hqab hnc
              exact Set.disjoint_left.mp (hw.2 a b hab) (openSeg_subset_closedSeg _ _ hq'1) hq'2
            · subst x; subst y
              have hpos' : 0 < cross (p' w) (p' u) (p' v) := by rw [cross_cyclic]; exact hw.1
              have htri' : triOpen (p' w) (p' u) (p' v) = triOpen (p' u) (p' v) (p' w) :=
                triOpen_perm_cyclic _ _ _
              have hnc' : cross (p' w) (p' v) (p' a) ≠ 0 := by
                rwa [cross_swap12, neg_ne_zero]
              obtain ⟨q', hq'1, hq'2⟩ := openSeg_enters_triOpen hpos'
                (openSeg_symm (p' v) (p' w) ▸ hqxy) hqab hnc'
              rw [htri'] at hq'2
              exact Set.disjoint_left.mp (hw.2 a b hab) (openSeg_subset_closedSeg _ _ hq'1) hq'2
          have hcol_b : cross (p' x) (p' y) (p' b) = 0 := by
            by_contra hnc
            rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · subst x; subst y
              obtain ⟨q', hq'1, hq'2⟩ := openSeg_enters_triOpen hw.1 hqxy
                (openSeg_symm (p' a) (p' b) ▸ hqab) hnc
              exact Set.disjoint_left.mp (hw.2 a b hab)
                (closedSeg_symm (p' a) (p' b) ▸ openSeg_subset_closedSeg _ _ hq'1) hq'2
            · subst x; subst y
              have hpos' : 0 < cross (p' w) (p' u) (p' v) := by rw [cross_cyclic]; exact hw.1
              have htri' : triOpen (p' w) (p' u) (p' v) = triOpen (p' u) (p' v) (p' w) :=
                triOpen_perm_cyclic _ _ _
              have hnc' : cross (p' w) (p' v) (p' b) ≠ 0 := by
                rwa [cross_swap12, neg_ne_zero]
              obtain ⟨q', hq'1, hq'2⟩ := openSeg_enters_triOpen hpos'
                (openSeg_symm (p' v) (p' w) ▸ hqxy) (openSeg_symm (p' a) (p' b) ▸ hqab) hnc'
              rw [htri'] at hq'2
              exact Set.disjoint_left.mp (hw.2 a b hab)
                (closedSeg_symm (p' a) (p' b) ▸ openSeg_subset_closedSeg _ _ hq'1) hq'2
          have hab_ne : a ≠ b := pair_ne_of_mem hE.1 hab
          have hpab : p' a ≠ p' b := fun h => hab_ne (hp' h)
          have hnot_open_self : ∀ (z₁ z₂ : Fin m'), z₁ ≠ z₂ → p' z₁ ∉ openSeg (p' z₁) (p' z₂) := by
            intro z₁ z₂ hz12 ⟨t, ht0, ht1, heq⟩
            have : t • (p' z₂ - p' z₁) = 0 := by
              apply e2_ext
              · have h0 := congrArg (fun p : E2 => p 0) heq
                change p' z₁ 0 = (1 - t) * p' z₁ 0 + t * p' z₂ 0 at h0
                change t * (p' z₂ 0 - p' z₁ 0) = 0; linarith
              · have h1 := congrArg (fun p : E2 => p 1) heq
                change p' z₁ 1 = (1 - t) * p' z₁ 1 + t * p' z₂ 1 at h1
                change t * (p' z₂ 1 - p' z₁ 1) = 0; linarith
            rcases smul_eq_zero.mp this with ht | hsub
            · linarith
            · exact hz12 (hp' (sub_eq_zero.mp hsub).symm)
          have hnx : p' x ∉ openSeg (p' a) (p' b) := by
            by_cases hxa : x = a
            · exact hxa ▸ hnot_open_self a b hab_ne
            · by_cases hxb : x = b
              · rw [hxb, openSeg_symm]; exact hnot_open_self b a hab_ne.symm
              · exact hE.2.1 a b hab x hxa hxb
          have hny : p' y ∉ openSeg (p' a) (p' b) := by
            by_cases hya : y = a
            · exact hya ▸ hnot_open_self a b hab_ne
            · by_cases hyb : y = b
              · rw [hyb, openSeg_symm]; exact hnot_open_self b a hab_ne.symm
              · exact hE.2.1 a b hab y hya hyb
          have hna : p' a ∉ openSeg (p' x) (p' y) := by
            by_cases hax : a = x
            · exact hax ▸ hnot_open_self x y hne
            · by_cases hay : a = y
              · rw [hay, openSeg_symm]; exact hnot_open_self y x hne.symm
              · exact hno_vert a hax hay
          have hnb : p' b ∉ openSeg (p' x) (p' y) := by
            by_cases hbx : b = x
            · exact hbx ▸ hnot_open_self x y hne
            · by_cases hby : b = y
              · rw [hby, openSeg_symm]; exact hnot_open_self y x hne.symm
              · exact hno_vert b hbx hby
          rcases collinear_openSeg_inter_eq hpxy hpab hcol_a hcol_b ⟨q, hqxy, hqab⟩ hnx hny hna hnb with
            ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hnotE (by rw [hp' h1, hp' h2]; exact hab)
          · exact hnotE (by rw [hp' h1, hp' h2, Finset.pair_comm]; exact hab)
        rcases Finset.mem_insert.mp h1 with h1' | h1E <;> rcases Finset.mem_insert.mp h2 with h2' | h2E
        · exact absurd (h1'.trans h2'.symm) hne12
        · have hseg : openSeg (p' a₁) (p' b₁) = openSeg (p' x) (p' y) := by
            have ha : a₁ ∈ ({x, y} : Finset (Fin m')) := h1' ▸ by simp
            have hb : b₁ ∈ ({x, y} : Finset (Fin m')) := h1' ▸ by simp
            have hne' : a₁ ≠ b₁ := by
              intro h; subst h; have := Finset.card_pair hne; rw [← h1'] at this; simp at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hne'
            · rfl
            · exact openSeg_symm _ _
            · exact absurd rfl hne'
          rw [hseg]; exact hdisj_new a₂ b₂ h2E
        · have hseg : openSeg (p' a₂) (p' b₂) = openSeg (p' x) (p' y) := by
            have ha : a₂ ∈ ({x, y} : Finset (Fin m')) := h2' ▸ by simp
            have hb : b₂ ∈ ({x, y} : Finset (Fin m')) := h2' ▸ by simp
            have hne' : a₂ ≠ b₂ := by
              intro h; subst h; have := Finset.card_pair hne; rw [← h2'] at this; simp at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hne'
            · rfl
            · exact openSeg_symm _ _
            · exact absurd rfl hne'
          rw [hseg]; exact (hdisj_new a₁ b₁ h1E).symm
        · exact hE.2.2 a₁ b₁ a₂ b₂ h1E h2E hne12
    have heq := hmax (insert ({x, y} : Finset (Fin m')) E) (Finset.subset_insert _ _) hgood'
    exact hnotE (heq ▸ Finset.mem_insert_self _ _)
  have huwE : ({u, w} : Finset (Fin m')) ∈ E := hadd_edge u w (Or.inl ⟨rfl, rfl⟩)
  have hvwE : ({v, w} : Finset (Fin m')) ∈ E := hadd_edge v w (Or.inr ⟨rfl, rfl⟩)
  have hwuE : ({w, u} : Finset (Fin m')) ∈ E := Finset.pair_comm u w ▸ huwE
  refine ⟨w, hw.1, mem_emptyTris_iff.mpr ⟨Finset.card_eq_three.mpr ⟨u, v, w, huv_ne, huw_ne, hvw_ne, rfl⟩,
    u, v, w, rfl, huv, hvwE, hwuE, hw.1, hempty⟩⟩

private lemma emptyTris_triOpen_disjoint {m' : ℕ} {p' : Fin m' → E2} (hp' : Function.Injective p')
    {E : Finset (Finset (Fin m'))} (hE : IsGood p' E)
    {u₁ v₁ w₁ u₂ v₂ w₂ : Fin m'}
    (ht₁ : ({u₁, v₁, w₁} : Finset (Fin m')) ∈ emptyTris p' E)
    (ht₂ : ({u₂, v₂, w₂} : Finset (Fin m')) ∈ emptyTris p' E)
    (hpos₁ : 0 < cross (p' u₁) (p' v₁) (p' w₁))
    (hpos₂ : 0 < cross (p' u₂) (p' v₂) (p' w₂))
    (hne : ({u₁, v₁, w₁} : Finset (Fin m')) ≠ {u₂, v₂, w₂}) :
    Disjoint (triOpen (p' u₁) (p' v₁) (p' w₁)) (triOpen (p' u₂) (p' v₂) (p' w₂)) := by
  -- Extract edge memberships and emptiness for both triangles.
  have hex : ∀ {u v w : Fin m'}, ({u, v, w} : Finset (Fin m')) ∈ emptyTris p' E →
      0 < cross (p' u) (p' v) (p' w) →
      ({u, v} : Finset (Fin m')) ∈ E ∧ ({v, w} : Finset (Fin m')) ∈ E ∧ ({w, u} : Finset (Fin m')) ∈ E ∧
      ∀ z : Fin m', z ∉ ({u, v, w} : Finset (Fin m')) → p' z ∉ triClosed (p' u) (p' v) (p' w) := by
    intro u v w ht hpos
    obtain ⟨_, a, b, c, heq, hab, hbc, hca, _, hemp⟩ := mem_emptyTris_iff.mp ht
    have htri_eq : triClosed (p' a) (p' b) (p' c) = triClosed (p' u) (p' v) (p' w) := by
      have ha : a ∈ ({u, v, w} : Finset (Fin m')) := heq ▸ by simp
      have hb : b ∈ ({u, v, w} : Finset (Fin m')) := heq ▸ by simp
      have hc : c ∈ ({u, v, w} : Finset (Fin m')) := heq ▸ by simp
      have hab' : a ≠ b := pair_ne_of_mem hE.1 hab
      have hbc' : b ≠ c := pair_ne_of_mem hE.1 hbc
      have hca' : c ≠ a := pair_ne_of_mem hE.1 hca
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab' | exact absurd rfl hbc' | exact absurd rfl hca'
        | rfl
        | exact triClosed_perm_swap23 _ _ _
        | exact triClosed_perm_cyclic _ _ _
        | exact (triClosed_perm_cyclic _ _ _).symm
        | (rw [triClosed_perm_cyclic]; exact triClosed_perm_swap23 _ _ _)
        | (rw [triClosed_perm_swap23]; exact triClosed_perm_cyclic _ _ _)
    have hedge : ∀ x y : Fin m', x ∈ ({u, v, w} : Finset (Fin m')) →
        y ∈ ({u, v, w} : Finset (Fin m')) → x ≠ y → ({x, y} : Finset (Fin m')) ∈ E := by
      intro x y hx hy hxy
      exact edge_mem_of_tri_eq hab hbc hca (heq ▸ hx) (heq ▸ hy) hxy
    have huv_ne : u ≠ v := fun h => by have := hpos; rw [h, cross_self_left] at this; linarith
    have hvw_ne : v ≠ w := fun h => by have := hpos; rw [h, cross_self_right] at this; linarith
    have hwu_ne : w ≠ u := fun h => by have := hpos; rw [h, cross_self_mid] at this; linarith
    refine ⟨hedge u v (by simp) (by simp) huv_ne, hedge v w (by simp) (by simp) hvw_ne,
      hedge w u (by simp) (by simp) hwu_ne, fun z hz => ?_⟩
    rw [← htri_eq]
    exact hemp z (heq ▸ hz)
  obtain ⟨huv₁, hvw₁, hwu₁, hemp₁⟩ := hex ht₁ hpos₁
  obtain ⟨huv₂, hvw₂, hwu₂, hemp₂⟩ := hex ht₂ hpos₂
  rw [Set.disjoint_left]
  intro q hq₁ hq₂
  -- Pick a vertex `a ∈ {u₁, v₁, w₁} \ {u₂, v₂, w₂}`.
  have hcard₁ : ({u₁, v₁, w₁} : Finset (Fin m')).card = 3 := (mem_emptyTris_iff.mp ht₁).1
  have hcard₂ : ({u₂, v₂, w₂} : Finset (Fin m')).card = 3 := (mem_emptyTris_iff.mp ht₂).1
  have hnot_sub : ¬ ({u₁, v₁, w₁} : Finset (Fin m')) ⊆ {u₂, v₂, w₂} := fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard₁, hcard₂]))
  obtain ⟨a, ha₁, ha₂⟩ := Finset.not_subset.mp hnot_sub
  -- Segment `[q, p' a]` starts in `triOpen₂` and ends outside `triClosed₂` (`hemp₂ a ha₂`).
  -- Its exit point `y` lies on `∂ triClosed₂` (hence on an edge of `t₂`) AND in `triOpen₁`!
  let f : ℝ → E2 := fun s => (1 - s) • q + s • p' a
  have hf_cont : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  let S : Set ℝ := {s | 0 ≤ s ∧ s ≤ 1 ∧ f s ∈ triClosed (p' u₂) (p' v₂) (p' w₂)}
  have hSne : S.Nonempty := ⟨0, le_rfl, by norm_num, by simpa [f] using triOpen_subset_triClosed _ _ _ hq₂⟩
  have hSbdd : BddAbove S := ⟨1, fun _ hs => hs.2.1⟩
  have hSclosed : IsClosed S := by
    have h1 : S = Set.Icc 0 1 ∩ f ⁻¹' triClosed (p' u₂) (p' v₂) (p' w₂) := by
      ext s; simp only [S, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage]; tauto
    rw [h1]; exact isClosed_Icc.inter ((isClosed_triClosed hpos₂).preimage hf_cont)
  set sstar := sSup S
  have hsstar_mem : sstar ∈ S := hSclosed.csSup_mem hSne hSbdd
  have hsstar_lt1 : sstar < 1 := lt_of_le_of_ne hsstar_mem.2.1 fun h1 =>
    hemp₂ a ha₂ (by have := hsstar_mem.2.2; rw [h1] at this; simpa [f] using this)
  have hsstar_nopen : f sstar ∉ triOpen (p' u₂) (p' v₂) (p' w₂) := by
    intro hop
    have hopen : IsOpen (f ⁻¹' triOpen (p' u₂) (p' v₂) (p' w₂)) := (isOpen_triOpen hpos₂).preimage hf_cont
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen sstar hop
    let s₁ := min (sstar + δ / 2) 1
    have hs₁_gt : sstar < s₁ := lt_min (by linarith) hsstar_lt1
    have hs₁_in : s₁ ∈ S := ⟨le_trans hsstar_mem.1 hs₁_gt.le, min_le_right _ _,
      triOpen_subset_triClosed _ _ _ (hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        exact lt_of_le_of_lt (show s₁ - sstar ≤ δ / 2 by linarith [min_le_left (sstar + δ / 2) 1]) (by linarith)))⟩
    linarith [le_csSup hSbdd hs₁_in]
  -- Show `f sstar ∈ triOpen (p' u₁) (p' v₁) (p' w₁)` because `q ∈ triOpen₁`, `a ∈ {u₁, v₁, w₁}`, `0 ≤ sstar < 1`!
  have hfs_in₁ : f sstar ∈ triOpen (p' u₁) (p' v₁) (p' w₁) := by
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hqeq⟩ := hq₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁
    dsimp only [f]; rw [hqeq]
    rcases ha₁ with ha | ha | ha
    · rw [ha]; refine ⟨(1 - sstar) * α + sstar, (1 - sstar) * β, (1 - sstar) * γ,
        by nlinarith [hsstar_mem.1], mul_pos (by linarith) hβ, mul_pos (by linarith) hγ,
        by nlinarith, ?_⟩
      apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
    · rw [ha]; refine ⟨(1 - sstar) * α, (1 - sstar) * β + sstar, (1 - sstar) * γ,
        mul_pos (by linarith) hα, by nlinarith [hsstar_mem.1], mul_pos (by linarith) hγ,
        by nlinarith, ?_⟩
      apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
    · rw [ha]; refine ⟨(1 - sstar) * α, (1 - sstar) * β, (1 - sstar) * γ + sstar,
        mul_pos (by linarith) hα, mul_pos (by linarith) hβ, by nlinarith [hsstar_mem.1],
        by nlinarith, ?_⟩
      apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
  rcases mem_triClosed_bdry_cases hsstar_mem.2.2 hsstar_nopen with h1 | h2 | h3
  · exact Set.disjoint_left.mp (emptyTri_triOpen_disjoint_closedSeg hp' hE huv₁ hvw₁ hwu₁ hpos₁ hemp₁ huv₂) h1 hfs_in₁
  · exact Set.disjoint_left.mp (emptyTri_triOpen_disjoint_closedSeg hp' hE huv₁ hvw₁ hwu₁ hpos₁ hemp₁ hvw₂) h2 hfs_in₁
  · exact Set.disjoint_left.mp (emptyTri_triOpen_disjoint_closedSeg hp' hE huv₁ hvw₁ hwu₁ hpos₁ hemp₁ hwu₂) h3 hfs_in₁

private lemma exists_left_triangle_unique {m' : ℕ} {p' : Fin m' → E2} (hp' : Function.Injective p')
    {E : Finset (Finset (Fin m'))} (hE : IsGood p' E)
    {u v w₁ w₂ : Fin m'}
    (ht₁ : ({u, v, w₁} : Finset (Fin m')) ∈ emptyTris p' E)
    (ht₂ : ({u, v, w₂} : Finset (Fin m')) ∈ emptyTris p' E)
    (hpos₁ : 0 < cross (p' u) (p' v) (p' w₁))
    (hpos₂ : 0 < cross (p' u) (p' v) (p' w₂)) : w₁ = w₂ := by
  by_contra hne
  have htne : ({u, v, w₁} : Finset (Fin m')) ≠ {u, v, w₂} := by
    intro heq
    have hw₁_in : w₁ ∈ ({u, v, w₂} : Finset (Fin m')) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw₁_in
    rcases hw₁_in with rfl | rfl | rfl
    · linarith [cross_self_mid (p' w₁) (p' v)]
    · linarith [cross_self_right (p' u) (p' w₁)]
    · exact hne rfl
  -- Near midpoint `m₀ = (p' u + p' v) / 2` along left normal `n`, points lie in BOTH `triOpen`s!
  let m₀ : E2 := (1 / 2 : ℝ) • (p' u + p' v)
  let n : E2 := WithLp.toLp 2 ![-(p' v 1 - p' u 1), p' v 0 - p' u 0]
  have huv_ne : p' u ≠ p' v := fun h => by
    have : cross (p' u) (p' v) (p' w₁) = 0 := by rw [h, cross_self_left]
    linarith
  have hn_pos : (p' v 0 - p' u 0) ^ 2 + (p' v 1 - p' u 1) ^ 2 > 0 := by
    by_contra hle; push Not at hle
    exact huv_ne (e2_ext (by nlinarith) (by nlinarith))
  have hm₀_pos₁ : 0 < cross (p' v) (p' w₁) m₀ ∧ 0 < cross (p' w₁) (p' u) m₀ := by
    have h1 : cross (p' v) (p' w₁) m₀ = (1 / 2 : ℝ) * cross (p' u) (p' v) (p' w₁) := by
      unfold cross m₀
      change (p' w₁ 0 - p' v 0) * ((1 / 2 * (p' u 1 + p' v 1)) - p' v 1) -
        (p' w₁ 1 - p' v 1) * ((1 / 2 * (p' u 0 + p' v 0)) - p' v 0) = _
      ring
    have h2 : cross (p' w₁) (p' u) m₀ = (1 / 2 : ℝ) * cross (p' u) (p' v) (p' w₁) := by
      unfold cross m₀
      change (p' u 0 - p' w₁ 0) * ((1 / 2 * (p' u 1 + p' v 1)) - p' w₁ 1) -
        (p' u 1 - p' w₁ 1) * ((1 / 2 * (p' u 0 + p' v 0)) - p' w₁ 0) = _
      ring
    exact ⟨by linarith, by linarith⟩
  have hm₀_pos₂ : 0 < cross (p' v) (p' w₂) m₀ ∧ 0 < cross (p' w₂) (p' u) m₀ := by
    have h1 : cross (p' v) (p' w₂) m₀ = (1 / 2 : ℝ) * cross (p' u) (p' v) (p' w₂) := by
      unfold cross m₀
      change (p' w₂ 0 - p' v 0) * ((1 / 2 * (p' u 1 + p' v 1)) - p' v 1) -
        (p' w₂ 1 - p' v 1) * ((1 / 2 * (p' u 0 + p' v 0)) - p' v 0) = _
      ring
    have h2 : cross (p' w₂) (p' u) m₀ = (1 / 2 : ℝ) * cross (p' u) (p' v) (p' w₂) := by
      unfold cross m₀
      change (p' u 0 - p' w₂ 0) * ((1 / 2 * (p' u 1 + p' v 1)) - p' w₂ 1) -
        (p' u 1 - p' w₂ 1) * ((1 / 2 * (p' u 0 + p' v 0)) - p' w₂ 0) = _
      ring
    exact ⟨by linarith, by linarith⟩
  let r : ℝ → E2 := fun t => m₀ + t • n
  have hr_cont : Continuous r := continuous_const.add (continuous_id.smul continuous_const)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
      0 < cross (p' v) (p' w₁) (r t) ∧ 0 < cross (p' w₁) (p' u) (r t) ∧
      0 < cross (p' v) (p' w₂) (r t) ∧ 0 < cross (p' w₂) (p' u) (r t) :=
    (((cross_continuous_third _ _).comp hr_cont).continuousAt.eventually (by simpa [r] using lt_mem_nhds hm₀_pos₁.1)).and
      ((((cross_continuous_third _ _).comp hr_cont).continuousAt.eventually (by simpa [r] using lt_mem_nhds hm₀_pos₁.2)).and
        ((((cross_continuous_third _ _).comp hr_cont).continuousAt.eventually (by simpa [r] using lt_mem_nhds hm₀_pos₂.1)).and
          (((cross_continuous_third _ _).comp hr_cont).continuousAt.eventually (by simpa [r] using lt_mem_nhds hm₀_pos₂.2))))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem := hball (show dist (δ / 2) 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  have hcross_uv : 0 < cross (p' u) (p' v) (r (δ / 2)) := by
    have h1 : cross (p' u) (p' v) (r (δ / 2)) =
        (δ / 2) * ((p' v 0 - p' u 0) ^ 2 + (p' v 1 - p' u 1) ^ 2) := by
      unfold cross r m₀ n
      change (p' v 0 - p' u 0) * ((1 / 2 * (p' u 1 + p' v 1) + (δ / 2) * (p' v 0 - p' u 0)) - p' u 1) -
        (p' v 1 - p' u 1) * ((1 / 2 * (p' u 0 + p' v 0) + (δ / 2) * (-(p' v 1 - p' u 1))) - p' u 0) = _
      ring
    rw [h1]; exact mul_pos (by linarith) hn_pos
  have hin₁ : r (δ / 2) ∈ triOpen (p' u) (p' v) (p' w₁) :=
    (mem_triOpen_iff hpos₁ _).mpr ⟨hcross_uv, hmem.1, hmem.2.1⟩
  have hin₂ : r (δ / 2) ∈ triOpen (p' u) (p' v) (p' w₂) :=
    (mem_triOpen_iff hpos₂ _).mpr ⟨hcross_uv, hmem.2.2.1, hmem.2.2.2⟩
  exact Set.disjoint_left.mp (emptyTris_triOpen_disjoint hp' hE ht₁ ht₂ hpos₁ hpos₂ htne) hin₁ hin₂

/-! Injectivity of `affineMap` on `emptyTris` -/

private lemma affineMap_emptyTris_injective {m' : ℕ} {p' : Fin m' → E2} (hp' : Function.Injective p')
    {E : Finset (Finset (Fin m'))} (hE : IsGood p' E) :
    Function.Injective (affineMap (T := emptyTris p' E) p') := by
  classical
  -- Express `affineMap p' x` by classifying `support(x)` of size 1, 2, or 3.
  have hclassify : ∀ x : GeomReal m' (emptyTris p' E),
      (∃ u : Fin m', x.1 u = 1 ∧ (∀ z, z ≠ u → x.1 z = 0) ∧ affineMap p' x = p' u) ∨
      (∃ u v : Fin m', ({u, v} : Finset (Fin m')) ∈ E ∧ 0 < x.1 u ∧ 0 < x.1 v ∧
        x.1 u + x.1 v = 1 ∧ (∀ z, z ≠ u → z ≠ v → x.1 z = 0) ∧
        affineMap p' x = x.1 u • p' u + x.1 v • p' v ∧ affineMap p' x ∈ openSeg (p' u) (p' v)) ∨
      (∃ u v w : Fin m', ({u, v, w} : Finset (Fin m')) ∈ emptyTris p' E ∧
        0 < cross (p' u) (p' v) (p' w) ∧
        0 < x.1 u ∧ 0 < x.1 v ∧ 0 < x.1 w ∧ x.1 u + x.1 v + x.1 w = 1 ∧
        (∀ z, z ≠ u → z ≠ v → z ≠ w → x.1 z = 0) ∧
        affineMap p' x = x.1 u • p' u + x.1 v • p' v + x.1 w • p' w ∧
        affineMap p' x ∈ triOpen (p' u) (p' v) (p' w)) := by
    intro x
    obtain ⟨t, ht, hsupp⟩ := x.2.2.2
    obtain ⟨_, u, v, w, rfl, huv, hvw, hwu, hpos, _⟩ := mem_emptyTris_iff.mp ht
    have huv_ne : u ≠ v := pair_ne_of_mem hE.1 huv
    have hvw_ne : v ≠ w := pair_ne_of_mem hE.1 hvw
    have hwu_ne : w ≠ u := pair_ne_of_mem hE.1 hwu
    have hsum : x.1 u + x.1 v + x.1 w = 1 := by
      have hsub : ∑ z ∈ ({u, v, w} : Finset (Fin m')), x.1 z = ∑ z : Fin m', x.1 z := by
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        by_contra hne; exact hz (hsupp z hne)
      have hxsum : ∑ z : Fin m', x.1 z = 1 := x.2.2.1
      rw [Finset.sum_insert (by simp [huv_ne, hwu_ne.symm]),
        Finset.sum_insert (by simp [hvw_ne]), Finset.sum_singleton] at hsub
      linarith
    have haff : affineMap p' x = x.1 u • p' u + x.1 v • p' v + x.1 w • p' w := by
      unfold affineMap
      have hsub : ∑ z ∈ ({u, v, w} : Finset (Fin m')), x.1 z • p' z = ∑ z : Fin m', x.1 z • p' z := by
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        have h0 : x.1 z = 0 := by by_contra hne; exact hz (hsupp z hne)
        simp [h0]
      rw [← hsub, Finset.sum_insert (by simp [huv_ne, hwu_ne.symm]),
        Finset.sum_insert (by simp [hvw_ne]), Finset.sum_singleton, add_assoc]
    have hrest : ∀ z, z ≠ u → z ≠ v → z ≠ w → x.1 z = 0 := by
      intro z hzu hzv hzw; by_contra hne
      have := hsupp z hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl <;> contradiction
    by_cases hu0 : x.1 u = 0
    · by_cases hv0 : x.1 v = 0
      · left; refine ⟨w, by linarith, fun z hzw => ?_, by rw [haff, hu0, hv0]; simp [show x.1 w = 1 by linarith]⟩
        by_cases hzu : z = u; exact hzu ▸ hu0
        by_cases hzv : z = v; exact hzv ▸ hv0
        exact hrest z hzu hzv hzw
      · by_cases hw0 : x.1 w = 0
        · left; refine ⟨v, by linarith, fun z hzv => ?_, by rw [haff, hu0, hw0]; simp [show x.1 v = 1 by linarith]⟩
          by_cases hzu : z = u; exact hzu ▸ hu0
          by_cases hzw : z = w; exact hzw ▸ hw0
          exact hrest z hzu hzv hzw
        · right; left
          have hvpos : 0 < x.1 v := lt_of_le_of_ne (x.2.1 v) (Ne.symm hv0)
          have hwpos : 0 < x.1 w := lt_of_le_of_ne (x.2.1 w) (Ne.symm hw0)
          refine ⟨v, w, hvw, hvpos, hwpos, by linarith, fun z hzv hzw => ?_,
            by rw [haff, hu0]; simp, ⟨x.1 w, hwpos, by linarith, ?_⟩⟩
          · by_cases hzu : z = u; exact hzu ▸ hu0
            exact hrest z hzu hzv hzw
          · rw [haff, hu0, zero_smul, zero_add, show 1 - x.1 w = x.1 v by linarith]
    · by_cases hv0 : x.1 v = 0
      · by_cases hw0 : x.1 w = 0
        · left; refine ⟨u, by linarith, fun z hzu => ?_, by rw [haff, hv0, hw0]; simp [show x.1 u = 1 by linarith]⟩
          by_cases hzv : z = v; exact hzv ▸ hv0
          by_cases hzw : z = w; exact hzw ▸ hw0
          exact hrest z hzu hzv hzw
        · right; left
          have hupos : 0 < x.1 u := lt_of_le_of_ne (x.2.1 u) (Ne.symm hu0)
          have hwpos : 0 < x.1 w := lt_of_le_of_ne (x.2.1 w) (Ne.symm hw0)
          refine ⟨w, u, hwu, hwpos, hupos, by linarith, fun z hzw hzu => ?_,
            by rw [haff, hv0, zero_smul, add_zero, add_comm], ⟨x.1 u, hupos, by linarith, ?_⟩⟩
          · by_cases hzv : z = v; exact hzv ▸ hv0
            exact hrest z hzu hzv hzw
          · rw [haff, hv0, zero_smul, add_zero, show 1 - x.1 u = x.1 w by linarith, add_comm]
      · by_cases hw0 : x.1 w = 0
        · right; left
          have hupos : 0 < x.1 u := lt_of_le_of_ne (x.2.1 u) (Ne.symm hu0)
          have hvpos : 0 < x.1 v := lt_of_le_of_ne (x.2.1 v) (Ne.symm hv0)
          refine ⟨u, v, huv, hupos, hvpos, by linarith, fun z hzu hzv => ?_,
            by rw [haff, hw0, zero_smul, add_zero], ⟨x.1 v, hvpos, by linarith, ?_⟩⟩
          · by_cases hzw : z = w; exact hzw ▸ hw0
            exact hrest z hzu hzv hzw
          · rw [haff, hw0, zero_smul, add_zero, show 1 - x.1 v = x.1 u by linarith]
        · right; right
          have hupos : 0 < x.1 u := lt_of_le_of_ne (x.2.1 u) (Ne.symm hu0)
          have hvpos : 0 < x.1 v := lt_of_le_of_ne (x.2.1 v) (Ne.symm hv0)
          have hwpos : 0 < x.1 w := lt_of_le_of_ne (x.2.1 w) (Ne.symm hw0)
          exact ⟨u, v, w, ht, hpos, hupos, hvpos, hwpos, hsum, hrest, haff,
            ⟨x.1 u, x.1 v, x.1 w, hupos, hvpos, hwpos, hsum, haff⟩⟩
  have htri_no_vert : ∀ {u v w z : Fin m'}, ({u, v, w} : Finset (Fin m')) ∈ emptyTris p' E →
      0 < cross (p' u) (p' v) (p' w) → p' z ∉ triOpen (p' u) (p' v) (p' w) := by
    intro u v w z ht hpos hz
    obtain ⟨_, a, b, c, heq, hab, hbc, hca, _, hemp⟩ := mem_emptyTris_iff.mp ht
    by_cases hmem : z ∈ ({u, v, w} : Finset (Fin m'))
    · have h3 := (mem_triOpen_iff hpos (p' z)).mp hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hz | hz | hz
      · rw [hz] at h3; linarith [cross_self_mid (p' u) (p' v)]
      · rw [hz] at h3; linarith [cross_self_right (p' u) (p' v)]
      · rw [hz] at h3; linarith [cross_self_right (p' v) (p' w)]
    · have htri_eq : triClosed (p' a) (p' b) (p' c) = triClosed (p' u) (p' v) (p' w) := by
        have ha : a ∈ ({u, v, w} : Finset (Fin m')) := heq ▸ by simp
        have hb : b ∈ ({u, v, w} : Finset (Fin m')) := heq ▸ by simp
        have hc : c ∈ ({u, v, w} : Finset (Fin m')) := heq ▸ by simp
        have hab' : a ≠ b := pair_ne_of_mem hE.1 hab
        have hbc' : b ≠ c := pair_ne_of_mem hE.1 hbc
        have hca' : c ≠ a := pair_ne_of_mem hE.1 hca
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hab' | exact absurd rfl hbc' | exact absurd rfl hca'
          | rfl | exact triClosed_perm_swap23 _ _ _ | exact triClosed_perm_cyclic _ _ _
          | exact (triClosed_perm_cyclic _ _ _).symm
          | (rw [triClosed_perm_cyclic]; exact triClosed_perm_swap23 _ _ _)
          | (rw [triClosed_perm_swap23]; exact triClosed_perm_cyclic _ _ _)
      exact hemp z (heq ▸ hmem) (htri_eq ▸ triOpen_subset_triClosed _ _ _ hz)
  have htri_no_seg : ∀ {u v w a b : Fin m'}, ({u, v, w} : Finset (Fin m')) ∈ emptyTris p' E →
      0 < cross (p' u) (p' v) (p' w) → ({a, b} : Finset (Fin m')) ∈ E →
      Disjoint (openSeg (p' a) (p' b)) (triOpen (p' u) (p' v) (p' w)) := by
    intro u v w a b ht hpos hab
    obtain ⟨_, a', b', c', heq, ha'b', hb'c', hc'a', hpos', hemp'⟩ := mem_emptyTris_iff.mp ht
    have htri_eq : triOpen (p' a') (p' b') (p' c') = triOpen (p' u) (p' v) (p' w) := by
      have ha : a' ∈ ({u, v, w} : Finset (Fin m')) := heq ▸ by simp
      have hb : b' ∈ ({u, v, w} : Finset (Fin m')) := heq ▸ by simp
      have hc : c' ∈ ({u, v, w} : Finset (Fin m')) := heq ▸ by simp
      have hab' : a' ≠ b' := pair_ne_of_mem hE.1 ha'b'
      have hbc' : b' ≠ c' := pair_ne_of_mem hE.1 hb'c'
      have hca' : c' ≠ a' := pair_ne_of_mem hE.1 hc'a'
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab' | exact absurd rfl hbc' | exact absurd rfl hca'
        | rfl | exact triOpen_perm_swap23 _ _ _ | exact triOpen_perm_cyclic _ _ _
        | exact (triOpen_perm_cyclic _ _ _).symm
        | (rw [triOpen_perm_cyclic]; exact triOpen_perm_swap23 _ _ _)
        | (rw [triOpen_perm_swap23]; exact triOpen_perm_cyclic _ _ _)
    rw [← htri_eq]
    exact (emptyTri_triOpen_disjoint_closedSeg hp' hE ha'b' hb'c' hc'a' hpos'
      (fun z hz => hemp' z (heq.symm ▸ hz)) hab).mono_left (openSeg_subset_closedSeg _ _)
  have hseg_no_vert : ∀ {a b z : Fin m'}, ({a, b} : Finset (Fin m')) ∈ E → p' z ∉ openSeg (p' a) (p' b) := by
    intro a b z hab hz
    have hab_ne : a ≠ b := pair_ne_of_mem hE.1 hab
    by_cases hza : z = a
    · subst hza; obtain ⟨t, ht0, ht1, heq⟩ := hz
      have : t • (p' b - p' z) = 0 := by
        apply e2_ext
        · have h0 := congrArg (fun q : E2 => q 0) heq; change p' z 0 = (1 - t) * p' z 0 + t * p' b 0 at h0
          change t * (p' b 0 - p' z 0) = 0; linarith
        · have h1 := congrArg (fun q : E2 => q 1) heq; change p' z 1 = (1 - t) * p' z 1 + t * p' b 1 at h1
          change t * (p' b 1 - p' z 1) = 0; linarith
      rcases smul_eq_zero.mp this with h0 | hsub; linarith; exact hab_ne (hp' (sub_eq_zero.mp hsub).symm)
    · by_cases hzb : z = b
      · subst hzb; obtain ⟨t, ht0, ht1, heq⟩ := hz
        have : (1 - t) • (p' a - p' z) = 0 := by
          apply e2_ext
          · have h0 := congrArg (fun q : E2 => q 0) heq; change p' z 0 = (1 - t) * p' a 0 + t * p' z 0 at h0
            change (1 - t) * (p' a 0 - p' z 0) = 0; linarith
          · have h1 := congrArg (fun q : E2 => q 1) heq; change p' z 1 = (1 - t) * p' a 1 + t * p' z 1 at h1
            change (1 - t) * (p' a 1 - p' z 1) = 0; linarith
        rcases smul_eq_zero.mp this with h0 | hsub; linarith; exact hab_ne (hp' (sub_eq_zero.mp hsub))
      · exact hE.2.1 a b hab z hza hzb hz
  intro x y hxy
  rcases hclassify x with ⟨ux, hux1, hux0, haffx⟩ | ⟨ux, vx, huvx, huxp, hvxp, hsx, hrx, haffx, hsegx⟩ |
      ⟨ux, vx, wx, htx, hpx, huxp, hvxp, hwxp, hsx, hrx, haffx, htrix⟩ <;>
    rcases hclassify y with ⟨uy, huy1, huy0, haffy⟩ | ⟨uy, vy, huvy, huyp, hvyp, hsy, hry, haffy, hsegy⟩ |
      ⟨uy, vy, wy, hty, hpy, huyp, hvyp, hwyp, hsy, hry, haffy, htriy⟩
  · -- V vs V
    have hu : ux = uy := hp' (haffx.symm.trans (hxy.trans haffy))
    subst hu; apply Subtype.ext; funext z
    by_cases hz : z = ux; rw [hz, hux1, huy1]; rw [hux0 z hz, huy0 z hz]
  · -- V vs E
    rw [← hxy, haffx] at hsegy; exact False.elim (hseg_no_vert huvy hsegy)
  · -- V vs T
    rw [← hxy, haffx] at htriy; exact False.elim (htri_no_vert hty hpy htriy)
  · -- E vs V
    rw [hxy, haffy] at hsegx; exact False.elim (hseg_no_vert huvx hsegx)
  · -- E vs E
    have heq_set : ({ux, vx} : Finset (Fin m')) = {uy, vy} := by
      by_contra hne
      exact Set.disjoint_left.mp (hE.2.2 ux vx uy vy huvx huvy hne) hsegx (hxy ▸ hsegy)
    have hux_in : ux ∈ ({uy, vy} : Finset (Fin m')) := heq_set ▸ by simp
    have hvx_in : vx ∈ ({uy, vy} : Finset (Fin m')) := heq_set ▸ by simp
    have huvx_ne : ux ≠ vx := pair_ne_of_mem hE.1 huvx
    have hpu_pv : p' ux ≠ p' vx := fun h => huvx_ne (hp' h)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hux_in hvx_in
    have hmatch : (ux = uy ∧ vx = vy) ∨ (ux = vy ∧ vx = uy) := by
      rcases hux_in with rfl | rfl <;> rcases hvx_in with rfl | rfl
      · exact absurd rfl huvx_ne
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact absurd rfl huvx_ne
    have hlin_uniq : ∀ (a b c d : ℝ), a + b = 1 → c + d = 1 →
        a • p' ux + b • p' vx = c • p' ux + d • p' vx → a = c ∧ b = d := by
      intro a b c d hab hcd heq
      have hdiff : (a - c) • (p' ux - p' vx) = 0 := by
        have hb : b = 1 - a := by linarith
        have hd : d = 1 - c := by linarith
        apply e2_ext
        · have h0 := congrArg (fun q : E2 => q 0) heq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0
          rw [hb, hd] at h0
          simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
          linarith
        · have h1 := congrArg (fun q : E2 => q 1) heq
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
          rw [hb, hd] at h1
          simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, PiLp.zero_apply]
          linarith
      rcases smul_eq_zero.mp hdiff with h0 | hsub
      · exact ⟨by linarith, by linarith⟩
      · exact absurd (sub_eq_zero.mp hsub) hpu_pv
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have ⟨h1, h2⟩ := hlin_uniq (x.1 ux) (x.1 vx) (y.1 ux) (y.1 vx) hsx hsy (haffx.symm.trans (hxy.trans haffy))
      apply Subtype.ext; funext z
      by_cases hzu : z = ux; rw [hzu, h1]
      by_cases hzv : z = vx; rw [hzv, h2]
      rw [hrx z hzu hzv, hry z hzu hzv]
    · have ⟨h1, h2⟩ := hlin_uniq (x.1 ux) (x.1 vx) (y.1 ux) (y.1 vx) hsx (by linarith)
        (haffx.symm.trans (hxy.trans (haffy.trans (add_comm _ _))))
      apply Subtype.ext; funext z
      by_cases hzu : z = ux; rw [hzu, h1]
      by_cases hzv : z = vx; rw [hzv, h2]
      rw [hrx z hzu hzv, hry z hzv hzu]
  · -- E vs T
    exact absurd (hxy ▸ htriy) (Set.disjoint_left.mp (htri_no_seg hty hpy huvx) hsegx)
  · -- T vs V
    rw [hxy, haffy] at htrix; exact False.elim (htri_no_vert htx hpx htrix)
  · -- T vs E
    exact absurd (hxy.symm ▸ htrix) (Set.disjoint_left.mp (htri_no_seg htx hpx huvy) hsegy)
  · -- T vs T
    have heq_set : ({ux, vx, wx} : Finset (Fin m')) = {uy, vy, wy} := by
      by_contra hne
      exact Set.disjoint_left.mp (emptyTris_triOpen_disjoint hp' hE htx hty hpx hpy hne) htrix (hxy ▸ htriy)
    have hy_comb : affineMap p' y = y.1 ux • p' ux + y.1 vx • p' vx + y.1 wx • p' wx ∧
        y.1 ux + y.1 vx + y.1 wx = 1 := by
      have hux_in : ux ∈ ({uy, vy, wy} : Finset (Fin m')) := heq_set ▸ by simp
      have hvx_in : vx ∈ ({uy, vy, wy} : Finset (Fin m')) := heq_set ▸ by simp
      have hwx_in : wx ∈ ({uy, vy, wy} : Finset (Fin m')) := heq_set ▸ by simp
      have huv_ne : ux ≠ vx := fun h => by have := hpx; rw [h, cross_self_left] at this; linarith
      have hvw_ne : vx ≠ wx := fun h => by have := hpx; rw [h, cross_self_right] at this; linarith
      have hwu_ne : wx ≠ ux := fun h => by have := hpx; rw [h, cross_self_mid] at this; linarith
      simp only [Finset.mem_insert, Finset.mem_singleton] at hux_in hvx_in hwx_in
      rcases hux_in with h1 | h1 | h1 <;> rcases hvx_in with h2 | h2 | h2 <;> rcases hwx_in with h3 | h3 | h3
      all_goals first
        | exact absurd (h1.trans h2.symm) huv_ne
        | exact absurd (h2.trans h3.symm) hvw_ne
        | exact absurd (h3.trans h1.symm) hwu_ne
        | exact ⟨by rw [haffy, h1, h2, h3]; try abel, by rw [h1, h2, h3]; linarith⟩
    have ⟨h1, h2, h3⟩ := barycentric_unique hpx.ne' hsx hy_comb.2
      (haffx.symm.trans (hxy.trans hy_comb.1))
    apply Subtype.ext; funext z
    by_cases hzu : z = ux; rw [hzu, h1]
    by_cases hzv : z = vx; rw [hzv, h2]
    by_cases hzw : z = wx; rw [hzw, h3]
    have hznot : z ∉ ({uy, vy, wy} : Finset (Fin m')) := by
      rw [← heq_set]; simp [hzu, hzv, hzw]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hznot
    rw [hrx z hzu hzv hzw, hry z hznot.1 hznot.2.1 hznot.2.2]

/-! Angular Sorting, Interior Vertices, Connectedness, and Euler Formula -/

/-- If `w` lies strictly in the CCW sector between `u` and `v` around `x`, then `p' w` or a point
on `openSeg (p' x) (p' w)` enters `triOpen (p' x) (p' u) (p' v)`. -/
private lemma openSeg_enters_sector_triOpen {x u v w : E2}
    (hpos : 0 < cross x u v)
    (h1 : 0 < cross x u w) (h2 : 0 < cross x w v) :
    (openSeg x w ∩ triOpen x u v).Nonempty := by
  -- For small `t ∈ (0, 1)`, `q = (1 - t) • x + t • w` has:
  -- `cross x u q = t * cross x u w > 0`,
  -- `cross v x q = t * cross v x w = t * cross x w v > 0`,
  -- `cross u v q = (1 - t) * cross u v x + t * cross u v w` where `cross u v x = cross x u v > 0`.
  let f : ℝ → E2 := fun t => (1 - t) • x + t • w
  have hf_cont : Continuous f :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  have h0 : 0 < cross u v (f 0) := by
    have : f 0 = x := by simp [f]
    rw [this, ← cross_cyclic]; exact hpos
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < cross u v (f t) :=
    ((cross_continuous_third u v).comp hf_cont).continuousAt.eventually (lt_mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let ε : ℝ := min (δ / 2) (1 / 2)
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεδ : dist ε 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨f ε, ⟨ε, hε0, hε1, rfl⟩, (mem_triOpen_iff hpos (f ε)).mpr ⟨?_, hball hεδ, ?_⟩⟩
  · dsimp only [f]; rw [cross_affine2, cross_self_mid, mul_zero, zero_add]
    exact mul_pos hε0 h1
  · dsimp only [f]; rw [cross_affine2, cross_self_right, mul_zero, zero_add, cross_cyclic]
    exact mul_pos hε0 h2

/-- Between two angles `θ₁, θ₂ ∈ (-π, π]` with `ccwAngleDiff θ₁ θ₂ < π`, an angle `θ ∈ (-π, π]`
lies strictly in the CCW arc from `θ₁` to `θ₂` iff `cross 0 u w > 0` and `cross 0 w v > 0`. -/
private lemma cross_pos_of_between_arg {u v w : E2} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : 0 < cross 0 u v)
    (hbet : (Complex.arg (toC u) < Complex.arg (toC v) ∧
        Complex.arg (toC u) < Complex.arg (toC w) ∧ Complex.arg (toC w) < Complex.arg (toC v)) ∨
      (Complex.arg (toC v) < Complex.arg (toC u) ∧
        (Complex.arg (toC u) < Complex.arg (toC w) ∨ Complex.arg (toC w) < Complex.arg (toC v)))) :
    0 < cross 0 u w ∧ 0 < cross 0 w v := by
  set θu := Complex.arg (toC u)
  set θv := Complex.arg (toC v)
  set θw := Complex.arg (toC w)
  have hδ := ccwAngleDiff_eq_angle hu hv huv
  have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hθu_lo : -Real.pi < θu := Complex.neg_pi_lt_arg (toC u)
  have hθu_hi : θu ≤ Real.pi := Complex.arg_le_pi (toC u)
  have hθv_lo : -Real.pi < θv := Complex.neg_pi_lt_arg (toC v)
  have hθv_hi : θv ≤ Real.pi := Complex.arg_le_pi (toC v)
  have hθw_lo : -Real.pi < θw := Complex.neg_pi_lt_arg (toC w)
  have hθw_hi : θw ≤ Real.pi := Complex.arg_le_pi (toC w)
  have hsin_pos : ∀ α : ℝ, (0 < α ∧ α < Real.pi) ∨ (-2 * Real.pi < α ∧ α < -Real.pi) → 0 < Real.sin α := by
    intro α h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Real.sin_pos_of_pos_of_lt_pi h1 h2
    · have : Real.sin α = Real.sin (α + 2 * Real.pi) := (Real.sin_add_two_pi α).symm
      rw [this]; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  rw [cross_zero_eq_sin_arg, cross_zero_eq_sin_arg]
  rcases hbet with ⟨hlt, h1, h2⟩ | ⟨hlt, h1 | h2⟩
  · have hδeq : ccwAngleDiff θu θv = θv - θu := if_pos hlt
    have hlt_pi : θv - θu < Real.pi := hδeq ▸ hδ.2.2
    exact ⟨mul_pos (mul_pos hnu hnw) (hsin_pos _ (Or.inl ⟨by linarith, by linarith⟩)),
      mul_pos (mul_pos hnw hnv) (hsin_pos _ (Or.inl ⟨by linarith, by linarith⟩))⟩
  · have hδeq : ccwAngleDiff θu θv = θv - θu + 2 * Real.pi := if_neg (not_lt.mpr hlt.le)
    have hlt_pi : θv - θu + 2 * Real.pi < Real.pi := hδeq ▸ hδ.2.2
    exact ⟨mul_pos (mul_pos hnu hnw) (hsin_pos _ (Or.inl ⟨by linarith, by linarith⟩)),
      mul_pos (mul_pos hnw hnv) (hsin_pos _ (Or.inr ⟨by linarith, by linarith⟩))⟩
  · have hδeq : ccwAngleDiff θu θv = θv - θu + 2 * Real.pi := if_neg (not_lt.mpr hlt.le)
    have hlt_pi : θv - θu + 2 * Real.pi < Real.pi := hδeq ▸ hδ.2.2
    exact ⟨mul_pos (mul_pos hnu hnw) (hsin_pos _ (Or.inr ⟨by linarith, by linarith⟩)),
      mul_pos (mul_pos hnw hnv) (hsin_pos _ (Or.inl ⟨by linarith, by linarith⟩))⟩

private lemma cross_shift (x u v : E2) : cross x u v = cross 0 (u - x) (v - x) := by
  unfold cross
  simp only [PiLp.sub_apply, PiLp.zero_apply, sub_zero]

private lemma arg_of_eq_neg_pi_div_two {v : E2} (h0 : v 0 = 0) (h1 : v 1 < 0) :
    Complex.arg (toC v) = -(Real.pi / 2) :=
  Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨h0, h1⟩

private lemma arg_of_eq_pi_div_two {v : E2} (h0 : v 0 = 0) (h1 : 0 < v 1) :
    Complex.arg (toC v) = Real.pi / 2 :=
  Complex.arg_eq_pi_div_two_iff.mpr ⟨h0, h1⟩

private lemma arg_of_eq_zero {v : E2} (h0 : 0 ≤ v 0) (h1 : v 1 = 0) :
    Complex.arg (toC v) = 0 :=
  Complex.arg_eq_zero_iff.mpr ⟨h0, h1⟩

private lemma arg_of_eq_pi {v : E2} (h0 : v 0 < 0) (h1 : v 1 = 0) :
    Complex.arg (toC v) = Real.pi :=
  Complex.arg_eq_pi_iff.mpr ⟨h0, h1⟩

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < Complex.arg z :=
  lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le)
    (fun h => by linarith [(Complex.arg_eq_zero_iff.mp h.symm).2])

private lemma arg_neg_one_one {r : ℝ} (hr : 0 < r) :
    Complex.arg (toC (WithLp.toLp 2 ![-r, r])) = 3 * Real.pi / 4 := by
  have hz : toC (WithLp.toLp 2 ![-r, r]) = ((r * Real.sqrt 2 : ℝ) : ℂ) *
      Complex.exp (((3 * Real.pi / 4 : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [toC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
      change -r = r * Real.sqrt 2 * Real.cos (3 * Real.pi / 4)
      have hc : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
        rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
      rw [hc]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [show r * Real.sqrt 2 * -(Real.sqrt 2 / 2) = -r * ((Real.sqrt 2 * Real.sqrt 2) / 2) by ring, hsq]; ring
    · simp only [toC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im]
      change r = r * Real.sqrt 2 * Real.sin (3 * Real.pi / 4)
      have hs : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
        rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.sin_pi_div_four]
      rw [hs]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [show r * Real.sqrt 2 * (Real.sqrt 2 / 2) = r * ((Real.sqrt 2 * Real.sqrt 2) / 2) by ring, hsq]; ring
  rw [hz, Complex.arg_real_mul _ (by positivity), Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma arg_one_neg_one {r : ℝ} (hr : 0 < r) :
    Complex.arg (toC (WithLp.toLp 2 ![r, -r])) = -(Real.pi / 4) := by
  have hz : toC (WithLp.toLp 2 ![r, -r]) = ((r * Real.sqrt 2 : ℝ) : ℂ) *
      Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [toC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_four]
      change r = r * Real.sqrt 2 * (Real.sqrt 2 / 2)
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [show r * Real.sqrt 2 * (Real.sqrt 2 / 2) = r * ((Real.sqrt 2 * Real.sqrt 2) / 2) by ring, hsq]; ring
    · simp only [toC, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_four]
      change -r = r * Real.sqrt 2 * -(Real.sqrt 2 / 2)
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [show r * Real.sqrt 2 * -(Real.sqrt 2 / 2) = -r * ((Real.sqrt 2 * Real.sqrt 2) / 2) by ring, hsq]; ring
  rw [hz, Complex.arg_real_mul _ (by positivity), Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- Every triangle in `T'` has interior angles summing to `π`. -/
private lemma tri_angle_sum_eq_pi {m' : ℕ} {p' : Fin m' → E2} {u v w : Fin m'}
    (hpos : 0 < cross (p' u) (p' v) (p' w)) :
    InnerProductGeometry.angle (p' v - p' u) (p' w - p' u) +
    InnerProductGeometry.angle (p' w - p' v) (p' u - p' v) +
    InnerProductGeometry.angle (p' u - p' w) (p' v - p' w) = Real.pi := by
  have huv : p' v ≠ p' u := fun h => by
    have : cross (p' u) (p' v) (p' w) = 0 := by rw [h, cross_self_left]
    linarith
  have h1 := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := p' u) (p₂ := p' v) (p' w) huv
  simp only [EuclideanGeometry.angle, vsub_eq_sub] at h1
  rw [InnerProductGeometry.angle_comm (p' u - p' v) (p' w - p' v),
    InnerProductGeometry.angle_comm (p' v - p' w) (p' u - p' w),
    InnerProductGeometry.angle_comm (p' w - p' u) (p' v - p' u)] at h1
  linarith

/-- Interior angle of triangle `t` at vertex `v` (returns `0` if `v ∉ t` or `t.card ≠ 3`). -/
private noncomputable def triAngleAt {m' : ℕ} (p' : Fin m' → E2) (t : Finset (Fin m')) (v : Fin m') : ℝ := by
  classical
  exact if h : ∃ u w : Fin m', u ≠ w ∧ u ≠ v ∧ w ≠ v ∧ t = {v, u, w} then
    let u := h.choose
    let w := h.choose_spec.choose
    InnerProductGeometry.angle (p' u - p' v) (p' w - p' v)
  else 0

private lemma triAngleAt_eq {m' : ℕ} (p' : Fin m' → E2) {v u w : Fin m'}
    (huv : u ≠ v) (hwv : w ≠ v) (huw : u ≠ w) :
    triAngleAt p' {v, u, w} v = InnerProductGeometry.angle (p' u - p' v) (p' w - p' v) := by
  classical
  have hex : ∃ u' w' : Fin m', u' ≠ w' ∧ u' ≠ v ∧ w' ≠ v ∧ ({v, u, w} : Finset (Fin m')) = {v, u', w'} :=
    ⟨u, w, huw, huv, hwv, rfl⟩
  unfold triAngleAt
  rw [dif_pos hex]
  dsimp only
  have hspec := hex.choose_spec.choose_spec
  have hu'_in : hex.choose ∈ ({v, u, w} : Finset (Fin m')) :=
    (Finset.ext_iff.mp hspec.2.2.2 hex.choose).mpr (by simp)
  have hw'_in : hex.choose_spec.choose ∈ ({v, u, w} : Finset (Fin m')) :=
    (Finset.ext_iff.mp hspec.2.2.2 hex.choose_spec.choose).mpr (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu'_in hw'_in
  rcases hu'_in with h1 | h1 | h1 <;> rcases hw'_in with h2 | h2 | h2
  · exact absurd h1 hspec.2.1
  · exact absurd h1 hspec.2.1
  · exact absurd h1 hspec.2.1
  · exact absurd h2 hspec.2.2.1
  · exact absurd (h1.trans h2.symm) hspec.1
  · exact congrArg₂ InnerProductGeometry.angle (by rw [h1]) (by rw [h2])
  · exact absurd h2 hspec.2.2.1
  · exact (congrArg₂ InnerProductGeometry.angle (by rw [h1]) (by rw [h2])).trans
      (InnerProductGeometry.angle_comm _ _)
  · exact absurd (h1.trans h2.symm) hspec.1

private lemma sum_triAngleAt_eq_pi {m' : ℕ} (p' : Fin m' → E2) {u v w : Fin m'}
    (hpos : 0 < cross (p' u) (p' v) (p' w)) :
    ∑ z ∈ ({u, v, w} : Finset (Fin m')), triAngleAt p' {u, v, w} z = Real.pi := by
  have huv : u ≠ v := fun h => by have := hpos; rw [h, cross_self_left] at this; linarith
  have hvw : v ≠ w := fun h => by have := hpos; rw [h, cross_self_right] at this; linarith
  have hwu : w ≠ u := fun h => by have := hpos; rw [h, cross_self_mid] at this; linarith
  rw [Finset.sum_insert (by simp [huv, hwu.symm]),
    Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
  have h1 : triAngleAt p' {u, v, w} u = InnerProductGeometry.angle (p' v - p' u) (p' w - p' u) :=
    triAngleAt_eq p' huv.symm hwu hvw
  have h2 : triAngleAt p' {u, v, w} v = InnerProductGeometry.angle (p' w - p' v) (p' u - p' v) := by
    have heq : ({u, v, w} : Finset (Fin m')) = {v, w, u} := by ext z; simp; tauto
    rw [heq]; exact triAngleAt_eq p' hvw.symm huv hwu
  have h3 : triAngleAt p' {u, v, w} w = InnerProductGeometry.angle (p' u - p' w) (p' v - p' w) := by
    have heq : ({u, v, w} : Finset (Fin m')) = {w, u, v} := by ext z; simp; tauto
    rw [heq]; exact triAngleAt_eq p' hwu.symm hvw huv
  rw [h1, h2, h3]
  linarith [tri_angle_sum_eq_pi hpos]

private lemma sum_telescope_fin {d : ℕ} (hd : 1 ≤ d) (θ : Fin d → ℝ) (n : ℕ) (hn : n < d) :
    ∑ k ∈ Finset.range n, (if hk : k + 1 < d then θ ⟨k + 1, hk⟩ - θ ⟨k, by omega⟩ else 0) =
      θ ⟨n, hn⟩ - θ ⟨0, by omega⟩ := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih (by omega), dif_pos hn]
    ring

private lemma sum_ccwAngleDiff_cycle {d : ℕ} (hd : 1 ≤ d) (θ : Fin d → ℝ)
    (hmono : StrictMono θ) :
    ∑ k : Fin d, ccwAngleDiff (θ k) (θ ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩) = 2 * Real.pi := by
  let g : ℕ → ℝ := fun k =>
    if hk : k < d then ccwAngleDiff (θ ⟨k, hk⟩) (θ ⟨(k + 1) % d, Nat.mod_lt _ (by omega)⟩) else 0
  have hsplit : ∑ k : Fin d, ccwAngleDiff (θ k) (θ ⟨(k.val + 1) % d, Nat.mod_lt _ (by omega)⟩) =
      ∑ k ∈ Finset.range ((d - 1) + 1), g k := by
    rw [show (d - 1) + 1 = d by omega, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [g]; rw [dif_pos k.isLt]
  rw [hsplit, Finset.sum_range_succ]
  have hlast : g (d - 1) = θ ⟨0, by omega⟩ - θ ⟨d - 1, by omega⟩ + 2 * Real.pi := by
    dsimp only [g]; rw [dif_pos (by omega)]
    have hmod : ((d - 1) + 1) % d = 0 := by rw [show d - 1 + 1 = d by omega, Nat.mod_self]
    simp only [hmod]
    unfold ccwAngleDiff
    have hle : ¬ θ ⟨d - 1, by omega⟩ < θ ⟨0, by omega⟩ := by
      rcases eq_or_lt_of_le (show 0 ≤ d - 1 by omega) with h0 | hlt
      · have heq : (⟨d - 1, by omega⟩ : Fin d) = ⟨0, by omega⟩ := Fin.ext h0.symm
        rw [heq]; exact lt_irrefl _
      · exact not_lt.mpr (hmono (show (⟨0, by omega⟩ : Fin d) < ⟨d - 1, by omega⟩ from hlt)).le
    rw [if_neg hle]
  have hinit : ∑ k ∈ Finset.range (d - 1), g k =
      ∑ k ∈ Finset.range (d - 1), (if hk : k + 1 < d then θ ⟨k + 1, hk⟩ - θ ⟨k, by omega⟩ else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < d - 1 := Finset.mem_range.mp hk
    dsimp only [g]; rw [dif_pos (by omega), dif_pos (by omega)]
    have hmod : (k + 1) % d = k + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    unfold ccwAngleDiff
    exact if_pos (hmono (show (⟨k, by omega⟩ : Fin d) < ⟨k + 1, by omega⟩ from Nat.lt_succ_self k))
  rw [hlast, hinit, sum_telescope_fin hd θ (d - 1) (by omega)]
  ring

private lemma sum_ccwAngleDiff_path {d : ℕ} (hd : 1 ≤ d) (θ : Fin d → ℝ)
    (hmono : StrictMono θ) :
    ∑ k ∈ Finset.range (d - 1),
      (if hk : k + 1 < d then ccwAngleDiff (θ ⟨k, by omega⟩) (θ ⟨k + 1, hk⟩) else 0) =
      θ ⟨d - 1, by omega⟩ - θ ⟨0, by omega⟩ := by
  have heq : ∑ k ∈ Finset.range (d - 1),
      (if hk : k + 1 < d then ccwAngleDiff (θ ⟨k, by omega⟩) (θ ⟨k + 1, hk⟩) else 0) =
      ∑ k ∈ Finset.range (d - 1), (if hk : k + 1 < d then θ ⟨k + 1, hk⟩ - θ ⟨k, by omega⟩ else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hklt : k < d - 1 := Finset.mem_range.mp hk
    rw [dif_pos (by omega), dif_pos (by omega)]
    unfold ccwAngleDiff
    exact if_pos (hmono (show (⟨k, by omega⟩ : Fin d) < ⟨k + 1, by omega⟩ from Nat.lt_succ_self k))
  rw [heq, sum_telescope_fin hd θ (d - 1) (by omega)]

private abbrev vA (m : ℕ) : Fin (m + 3) := ⟨m, by omega⟩
private abbrev vB (m : ℕ) : Fin (m + 3) := ⟨m + 1, by omega⟩
private abbrev vC (m : ℕ) : Fin (m + 3) := ⟨m + 2, by omega⟩
private abbrev outerTri (m : ℕ) : Finset (Fin (m + 3)) := {vA m, vB m, vC m}

private lemma vA_ne_vB (m : ℕ) : vA m ≠ vB m := by
  intro h; have := congrArg Fin.val h; dsimp [vA, vB] at this; omega

private lemma vB_ne_vC (m : ℕ) : vB m ≠ vC m := by
  intro h; have := congrArg Fin.val h; dsimp [vB, vC] at this; omega

private lemma vC_ne_vA (m : ℕ) : vC m ≠ vA m := by
  intro h; have := congrArg Fin.val h; dsimp [vC, vA] at this; omega

private lemma init_edges_good {m : ℕ} {p : Fin m → E2} {E₀ : Finset (Finset (Fin m))}
    {p' : Fin (m + 3) → E2}
    (hE₀_good : IsGood p E₀)
    (hp'_ext : ∀ v : Fin m, p' (Fin.castLE (Nat.le_add_right m 3) v) = p v)
    (hABC_pos : 0 < cross (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hmem_triOpen_ABC : ∀ v : Fin m, p v ∈ triOpen (p' (vA m)) (p' (vB m)) (p' (vC m))) :
    IsGood p'
      ((E₀.image (Finset.image (Fin.castLE (Nat.le_add_right m 3)))) ∪
        {{vA m, vB m}, {vB m, vC m}, {vC m, vA m}}) := by
  classical
  let m' : ℕ := m + 3
  have hm : m ≤ m' := Nat.le_add_right m 3
  let A : Fin m' := ⟨m, by omega⟩
  let B : Fin m' := ⟨m + 1, by omega⟩
  let C : Fin m' := ⟨m + 2, by omega⟩
  have hAB_ne : A ≠ B := vA_ne_vB m
  have hBC_ne : B ≠ C := vB_ne_vC m
  have hCA_ne : C ≠ A := vC_ne_vA m
  let E_old : Finset (Finset (Fin m')) := E₀.image (Finset.image (Fin.castLE hm))
  let E_outer : Finset (Finset (Fin m')) := {{A, B}, {B, C}, {C, A}}
  let E_init : Finset (Finset (Fin m')) := E_old ∪ E_outer
  have hE_old_char : ∀ {u v : Fin m'}, ({u, v} : Finset (Fin m')) ∈ E_old →
      ∃ (u₀ v₀ : Fin m), ({u₀, v₀} : Finset (Fin m)) ∈ E₀ ∧ u₀ ≠ v₀ ∧
        u = Fin.castLE hm u₀ ∧ v = Fin.castLE hm v₀ := by
    intro u v huv
    obtain ⟨e, he, heq⟩ := Finset.mem_image.mp huv
    have hcard : e.card = 2 := hE₀_good.1 e he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
    have himg : ({Fin.castLE hm a, Fin.castLE hm b} : Finset (Fin m')) = {u, v} := by
      simpa using heq
    have hu_in : u ∈ ({Fin.castLE hm a, Fin.castLE hm b} : Finset (Fin m')) := himg.symm ▸ by simp
    have hv_in : v ∈ ({Fin.castLE hm a, Fin.castLE hm b} : Finset (Fin m')) := himg.symm ▸ by simp
    have huv_ne : u ≠ v := by
      intro h; subst h
      have hc := Finset.card_pair (show Fin.castLE hm a ≠ Fin.castLE hm b from fun h' => hab (Fin.castLE_injective hm h'))
      rw [himg] at hc; simp at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in hv_in
    rcases hu_in with rfl | rfl <;> rcases hv_in with rfl | rfl
    · exact absurd rfl huv_ne
    · exact ⟨a, b, he, hab, rfl, rfl⟩
    · exact ⟨b, a, Finset.pair_comm a b ▸ he, hab.symm, rfl, rfl⟩
    · exact absurd rfl huv_ne
  change IsGood p' E_init
  refine ⟨fun e he => ?_, fun u v huv w hwu hwv hwopen => ?_,
    fun u₁ v₁ u₂ v₂ h1 h2 hne12 => ?_⟩
  · rcases Finset.mem_union.mp he with h1 | h2
    · obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp h1
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hm)]
      exact hE₀_good.1 e₀ he₀
    · simp only [E_outer, Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · exact Finset.card_pair hAB_ne
      · exact Finset.card_pair hBC_ne
      · exact Finset.card_pair hCA_ne
  · rcases Finset.mem_union.mp huv with hold | hout
    · obtain ⟨u₀, v₀, he₀, _, rfl, rfl⟩ := hE_old_char hold
      rw [hp'_ext, hp'_ext] at hwopen
      by_cases hwlt : w.val < m
      · let w₀ : Fin m := ⟨w.val, hwlt⟩
        have hw' : w = Fin.castLE hm w₀ := Fin.ext rfl
        rw [hw', hp'_ext] at hwopen
        exact hE₀_good.2.1 u₀ v₀ he₀ w₀
          (fun h => hwu (hw'.trans (congrArg (Fin.castLE hm) h)))
          (fun h => hwv (hw'.trans (congrArg (Fin.castLE hm) h))) hwopen
      · obtain ⟨s, hs0, hs1, hweq⟩ := hwopen
        have htri : p' w ∈ triOpen (p' A) (p' B) (p' C) := by
          rw [hweq]
          exact triOpen_convex (p' A) (p' B) (p' C) (hmem_triOpen_ABC u₀) (hmem_triOpen_ABC v₀)
            (by linarith) hs0.le (by ring)
        have hw_out : w = A ∨ w = B ∨ w = C := by
          have hlt := w.isLt
          have : w.val = m ∨ w.val = m + 1 ∨ w.val = m + 2 := by omega
          rcases this with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        have h3 := (mem_triOpen_iff hABC_pos (p' w)).mp htri
        rcases hw_out with rfl | rfl | rfl
        · linarith [cross_self_mid (p' A) (p' B)]
        · linarith [cross_self_right (p' A) (p' B)]
        · linarith [cross_self_right (p' B) (p' C)]
    · simp only [E_outer, Finset.mem_insert, Finset.mem_singleton] at hout
      have hcross_out : ∀ x y : Fin m', ({x, y} : Finset (Fin m')) = {u, v} →
          cross (p' x) (p' y) (p' w) = 0 := by
        intro x y hxy
        have hseg : openSeg (p' u) (p' v) = openSeg (p' x) (p' y) := by
          have hu : u ∈ ({x, y} : Finset (Fin m')) := hxy.symm ▸ by simp
          have hv : v ∈ ({x, y} : Finset (Fin m')) := hxy.symm ▸ by simp
          have hne' : u ≠ v := by
            intro h; subst h; rcases hout with h1 | h1 | h1
            · have := Finset.card_pair hAB_ne; rw [← h1] at this; simp at this
            · have := Finset.card_pair hBC_ne; rw [← h1] at this; simp at this
            · have := Finset.card_pair hCA_ne; rw [← h1] at this; simp at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl hne'
          · rfl
          · exact openSeg_symm _ _
          · exact absurd rfl hne'
        exact cross_eq_zero_of_mem_openSeg (hseg ▸ hwopen)
      by_cases hwlt : w.val < m
      · have hw_in : p' w ∈ triOpen (p' A) (p' B) (p' C) := by
          have : w = Fin.castLE hm ⟨w.val, hwlt⟩ := Fin.ext rfl
          rw [this, hp'_ext]; exact hmem_triOpen_ABC _
        have h3 := (mem_triOpen_iff hABC_pos (p' w)).mp hw_in
        rcases hout with h1 | h2 | h3'
        · linarith [hcross_out A B h1.symm]
        · linarith [hcross_out B C h2.symm]
        · linarith [hcross_out C A h3'.symm]
      · have hw_out : w = A ∨ w = B ∨ w = C := by
          have hlt := w.isLt
          have : w.val = m ∨ w.val = m + 1 ∨ w.val = m + 2 := by omega
          rcases this with h | h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Or.inl (Fin.ext h))
          · exact Or.inr (Or.inr (Fin.ext h))
        rcases hout with h1 | h2 | h3'
        · have hw_eq : w = C := by
            rcases hw_out with rfl | rfl | rfl
            · exact absurd (h1.symm ▸ (by simp : A ∈ ({A, B} : Finset (Fin m')))) (by simp [hwu, hwv])
            · exact absurd (h1.symm ▸ (by simp : B ∈ ({A, B} : Finset (Fin m')))) (by simp [hwu, hwv])
            · rfl
          subst hw_eq; linarith [hcross_out A B h1.symm]
        · have hw_eq : w = A := by
            rcases hw_out with rfl | rfl | rfl
            · rfl
            · exact absurd (h2.symm ▸ (by simp : B ∈ ({B, C} : Finset (Fin m')))) (by simp [hwu, hwv])
            · exact absurd (h2.symm ▸ (by simp : C ∈ ({B, C} : Finset (Fin m')))) (by simp [hwu, hwv])
          subst hw_eq; linarith [hcross_out B C h2.symm, cross_cyclic (p' A) (p' B) (p' C)]
        · have hw_eq : w = B := by
            rcases hw_out with rfl | rfl | rfl
            · exact absurd (h3'.symm ▸ (by simp : A ∈ ({C, A} : Finset (Fin m')))) (by simp [hwu, hwv])
            · rfl
            · exact absurd (h3'.symm ▸ (by simp : C ∈ ({C, A} : Finset (Fin m')))) (by simp [hwu, hwv])
          subst hw_eq; linarith [hcross_out C A h3'.symm, cross_cyclic (p' C) (p' A) (p' B)]
  · rw [Set.disjoint_left]
    intro q hq1 hq2
    rcases Finset.mem_union.mp h1 with h1old | h1out <;>
      rcases Finset.mem_union.mp h2 with h2old | h2out
    · obtain ⟨u₁₀, v₁₀, he₁, _, rfl, rfl⟩ := hE_old_char h1old
      obtain ⟨u₂₀, v₂₀, he₂, _, rfl, rfl⟩ := hE_old_char h2old
      rw [hp'_ext, hp'_ext] at hq1 hq2
      have hne0 : ({u₁₀, v₁₀} : Finset (Fin m)) ≠ {u₂₀, v₂₀} := fun heq => by
        apply hne12
        have := congrArg (Finset.image (Fin.castLE hm)) heq
        simpa using this
      exact Set.disjoint_left.mp (hE₀_good.2.2 u₁₀ v₁₀ u₂₀ v₂₀ he₁ he₂ hne0) hq1 hq2
    · obtain ⟨u₁₀, v₁₀, _, _, rfl, rfl⟩ := hE_old_char h1old
      rw [hp'_ext, hp'_ext] at hq1
      obtain ⟨s, hs0, hs1, rfl⟩ := hq1
      have hqin : (1 - s) • p u₁₀ + s • p v₁₀ ∈ triOpen (p' A) (p' B) (p' C) :=
        triOpen_convex _ _ _ (hmem_triOpen_ABC u₁₀) (hmem_triOpen_ABC v₁₀) (by linarith) hs0.le (by ring)
      have h3 := (mem_triOpen_iff hABC_pos _).mp hqin
      simp only [E_outer, Finset.mem_insert, Finset.mem_singleton] at h2out
      have hzero : ∀ x y : Fin m', ({x, y} : Finset (Fin m')) = {u₂, v₂} →
          cross (p' x) (p' y) ((1 - s) • p u₁₀ + s • p v₁₀) = 0 := by
        intro x y hxy
        have hseg : openSeg (p' u₂) (p' v₂) = openSeg (p' x) (p' y) := by
          have hu : u₂ ∈ ({x, y} : Finset (Fin m')) := hxy.symm ▸ by simp
          have hv : v₂ ∈ ({x, y} : Finset (Fin m')) := hxy.symm ▸ by simp
          have hne' : u₂ ≠ v₂ := by
            intro h; subst h; rcases h2out with ha | ha | ha
            · have := Finset.card_pair hAB_ne; rw [← ha] at this; simp at this
            · have := Finset.card_pair hBC_ne; rw [← ha] at this; simp at this
            · have := Finset.card_pair hCA_ne; rw [← ha] at this; simp at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl hne'
          · rfl
          · exact openSeg_symm _ _
          · exact absurd rfl hne'
        exact cross_eq_zero_of_mem_openSeg (hseg ▸ hq2)
      rcases h2out with ha | hb | hc
      · linarith [hzero A B ha.symm]
      · linarith [hzero B C hb.symm]
      · linarith [hzero C A hc.symm]
    · obtain ⟨u₂₀, v₂₀, _, _, rfl, rfl⟩ := hE_old_char h2old
      rw [hp'_ext, hp'_ext] at hq2
      obtain ⟨s, hs0, hs1, rfl⟩ := hq2
      have hqin : (1 - s) • p u₂₀ + s • p v₂₀ ∈ triOpen (p' A) (p' B) (p' C) :=
        triOpen_convex _ _ _ (hmem_triOpen_ABC u₂₀) (hmem_triOpen_ABC v₂₀) (by linarith) hs0.le (by ring)
      have h3 := (mem_triOpen_iff hABC_pos _).mp hqin
      simp only [E_outer, Finset.mem_insert, Finset.mem_singleton] at h1out
      have hzero : ∀ x y : Fin m', ({x, y} : Finset (Fin m')) = {u₁, v₁} →
          cross (p' x) (p' y) ((1 - s) • p u₂₀ + s • p v₂₀) = 0 := by
        intro x y hxy
        have hseg : openSeg (p' u₁) (p' v₁) = openSeg (p' x) (p' y) := by
          have hu : u₁ ∈ ({x, y} : Finset (Fin m')) := hxy.symm ▸ by simp
          have hv : v₁ ∈ ({x, y} : Finset (Fin m')) := hxy.symm ▸ by simp
          have hne' : u₁ ≠ v₁ := by
            intro h; subst h; rcases h1out with ha | ha | ha
            · have := Finset.card_pair hAB_ne; rw [← ha] at this; simp at this
            · have := Finset.card_pair hBC_ne; rw [← ha] at this; simp at this
            · have := Finset.card_pair hCA_ne; rw [← ha] at this; simp at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl hne'
          · rfl
          · exact openSeg_symm _ _
          · exact absurd rfl hne'
        exact cross_eq_zero_of_mem_openSeg (hseg ▸ hq1)
      rcases h1out with ha | hb | hc
      · linarith [hzero A B ha.symm]
      · linarith [hzero B C hb.symm]
      · linarith [hzero C A hc.symm]
    · simp only [E_outer, Finset.mem_insert, Finset.mem_singleton] at h1out h2out
      have hconv : ∀ (a b x y : Fin m'), ({a, b} : Finset (Fin m')) = {x, y} → x ≠ y →
          openSeg (p' a) (p' b) = openSeg (p' x) (p' y) := by
        intro a b x y hxy hne
        have ha : a ∈ ({x, y} : Finset (Fin m')) := hxy ▸ by simp
        have hb : b ∈ ({x, y} : Finset (Fin m')) := hxy ▸ by simp
        have hne' : a ≠ b := by intro h; subst h; have := Finset.card_pair hne; rw [← hxy] at this; simp at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hne'
        · rfl
        · exact openSeg_symm _ _
        · exact absurd rfl hne'
      rcases h1out with h1a | h1b | h1c <;> rcases h2out with h2a | h2b | h2c
      · exact hne12 (h1a.trans h2a.symm)
      · rw [hconv _ _ _ _ h1a hAB_ne] at hq1; rw [hconv _ _ _ _ h2b hBC_ne] at hq2
        obtain ⟨s, hs0, hs1, rfl⟩ := hq1
        have h0 := cross_eq_zero_of_mem_openSeg hq2
        rw [cross_affine2, cross_self_mid, mul_zero, add_zero, ← cross_cyclic] at h0; nlinarith
      · rw [hconv _ _ _ _ h1a hAB_ne] at hq1; rw [hconv _ _ _ _ h2c hCA_ne] at hq2
        obtain ⟨s, hs0, hs1, rfl⟩ := hq1
        have h0 := cross_eq_zero_of_mem_openSeg hq2
        rw [cross_affine2, cross_self_right, mul_zero, zero_add, cross_cyclic] at h0; nlinarith
      · rw [hconv _ _ _ _ h1b hBC_ne] at hq1; rw [hconv _ _ _ _ h2a hAB_ne] at hq2
        obtain ⟨s, hs0, hs1, rfl⟩ := hq2
        have h0 := cross_eq_zero_of_mem_openSeg hq1
        rw [cross_affine2, cross_self_mid, mul_zero, add_zero, ← cross_cyclic] at h0; nlinarith
      · exact hne12 (h1b.trans h2b.symm)
      · rw [hconv _ _ _ _ h1b hBC_ne] at hq1; rw [hconv _ _ _ _ h2c hCA_ne] at hq2
        obtain ⟨s, hs0, hs1, rfl⟩ := hq1
        have h0 := cross_eq_zero_of_mem_openSeg hq2
        rw [cross_affine2, cross_self_mid, mul_zero, add_zero, cross_cyclic] at h0; nlinarith
      · rw [hconv _ _ _ _ h1c hCA_ne] at hq1; rw [hconv _ _ _ _ h2a hAB_ne] at hq2
        obtain ⟨s, hs0, hs1, rfl⟩ := hq2
        have h0 := cross_eq_zero_of_mem_openSeg hq1
        rw [cross_affine2, cross_self_right, mul_zero, zero_add, cross_cyclic] at h0; nlinarith
      · rw [hconv _ _ _ _ h1c hCA_ne] at hq1; rw [hconv _ _ _ _ h2b hBC_ne] at hq2
        obtain ⟨s, hs0, hs1, rfl⟩ := hq2
        have h0 := cross_eq_zero_of_mem_openSeg hq1
        rw [cross_affine2, cross_self_mid, mul_zero, add_zero, cross_cyclic] at h0; nlinarith
      · exact hne12 (h1c.trans h2c.symm)

private lemma eq_of_left_mem_openSeg {x y : E2} (h : x ∈ openSeg x y) : x = y := by
  obtain ⟨s, hs0, hs1, hpe⟩ := h
  apply e2_ext
  · have := congrArg (fun z : E2 => z 0) hpe
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith
  · have := congrArg (fun z : E2 => z 1) hpe
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith

private lemma eq_of_right_mem_openSeg {x y : E2} (h : y ∈ openSeg x y) : x = y := by
  obtain ⟨s, hs0, hs1, hpe⟩ := h
  apply e2_ext
  · have := congrArg (fun z : E2 => z 0) hpe
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith
  · have := congrArg (fun z : E2 => z 1) hpe
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith

private lemma exists_incident_edge_case2_disjoint
    (m : ℕ) (p' : Fin (m + 3) → E2) (E : Finset (Finset (Fin (m + 3))))
    (v a b : Fin (m + 3)) (x₀ : E2)
    (hp'_inj : Function.Injective p') (hE_good : IsGood p' E)
    (hv_notin : ∀ x y : Fin (m + 3), ({x, y} : Finset (Fin (m + 3))) ∈ E → v ≠ x ∧ v ≠ y)
    (hadd_contra : ∀ w : Fin (m + 3), w ≠ v →
      (∀ z : Fin (m + 3), z ≠ v → z ≠ w → p' z ∉ openSeg (p' v) (p' w)) →
      (∀ x y : Fin (m + 3), ({x, y} : Finset (Fin (m + 3))) ∈ E →
        Disjoint (openSeg (p' v) (p' w)) (openSeg (p' x) (p' y))) → False)
    (hab : ({a, b} : Finset (Fin (m + 3))) ∈ E) (hD : 0 < cross (p' v) x₀ (p' a))
    (hopen_notK : ∀ q ∈ openSeg (p' v) x₀, q ∉ (⋃ x : Fin (m + 3), ⋃ y : Fin (m + 3),
      ⋃ (_ : ({x, y} : Finset (Fin (m + 3))) ∈ E), closedSeg (p' x) (p' y)) ∪
      ⋃ u : Fin (m + 3), ⋃ (_ : u ≠ v), {p' u})
    (tab : ℝ) (htab0 : 0 < tab) (htab1 : tab < 1) (hx₀eq_ab : x₀ = (1 - tab) • p' a + tab • p' b)
    (hseg_sub_open : ∀ q ∈ closedSeg x₀ (p' a), q ≠ p' a → q ∈ openSeg (p' a) (p' b))
    (rstar : ℝ) (hrstar_pos : 0 < rstar) (hrstar_le1 : rstar ≤ 1)
    (wstar : Fin (m + 3)) (hwstar_ne : wstar ≠ v)
    (ystar : E2) (hystar : ystar = (1 - rstar) • x₀ + rstar • p' a)
    (hDstar : 0 < cross (p' v) x₀ ystar)
    (sstar : ℝ) (hsstar0 : 0 < sstar) (hsstar1 : sstar ≤ 1)
    (hwstar_eq : p' wstar = (1 - sstar) • p' v + sstar • ystar)
    (hno_vert_triOpen : ∀ z : Fin (m + 3), p' z ∉ triOpen (p' v) x₀ ystar)
    (hno_vert_seg : ∀ z : Fin (m + 3), z ≠ v → z ≠ wstar → p' z ∉ openSeg (p' v) (p' wstar)) :
    False := by
  let m' := m + 3
  apply hadd_contra wstar hwstar_ne hno_vert_seg
  intro c d hcd
  rw [Set.disjoint_left]
  intro q hq_vw hq_cd
  obtain ⟨hvc, hvd⟩ := hv_notin c d hcd
  have hcd_ne_ab : ({c, d} : Finset (Fin m')) ≠ {a, b} := by
    intro heq
    have hseg_eq : closedSeg (p' c) (p' d) = closedSeg (p' a) (p' b) :=
      seg_eq_of_pair_eq p' (pair_ne_of_mem hE_good.1 hcd) heq
    have hq0 : cross (p' a) (p' b) q = 0 := cross_eq_zero_of_mem_closedSeg (hseg_eq ▸ openSeg_subset_closedSeg _ _ hq_cd)
    obtain ⟨t, ht0, ht1, rfl⟩ := hq_vw
    have hcr_ab_y : cross (p' a) (p' b) ystar = 0 := by
      rw [hystar]; rw [cross_affine2, cross_self_mid, mul_zero, add_zero]
      rw [cross_eq_zero_of_mem_openSeg ⟨tab, htab0, htab1, hx₀eq_ab⟩, mul_zero]
    have hcr_ab_v : cross (p' a) (p' b) (p' v) ≠ 0 := by
      intro h0; have : cross (p' v) x₀ (p' a) = 0 := by
        rw [hx₀eq_ab, cross_cyclic (p' v), cross_cyclic, cross_affine2, cross_self_mid, mul_zero, zero_add]
        rw [cross_swap23, h0]; ring
      linarith
    rw [hwstar_eq] at hq0
    have hcr_w : cross (p' a) (p' b) ((1 - t) • p' v + t • ((1 - sstar) • p' v + sstar • ystar)) =
        (1 - t * sstar) * cross (p' a) (p' b) (p' v) := by
      have hlin : (1 - t) • p' v + t • ((1 - sstar) • p' v + sstar • ystar) =
          (1 - t * sstar) • p' v + (t * sstar) • ystar := by
        apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [hlin, cross_affine2, hcr_ab_y, mul_zero, add_zero]
    rw [hcr_w] at hq0
    have h1ts : 1 - t * sstar > 0 := by nlinarith
    exact hcr_ab_v ((mul_eq_zero.mp hq0).resolve_left h1ts.ne')
  have hq_vy : q ∈ openSeg (p' v) ystar := by
    obtain ⟨t, ht0, ht1, rfl⟩ := hq_vw
    refine ⟨t * sstar, mul_pos ht0 hsstar0, by nlinarith, ?_⟩
    rw [hwstar_eq]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hcr_q : cross ystar (p' v) q = 0 := by
    rw [cross_swap12]; exact neg_eq_zero.mpr (cross_eq_zero_of_mem_openSeg hq_vy)
  have hnot_both0 : ¬ (cross ystar (p' v) (p' c) = 0 ∧ cross ystar (p' v) (p' d) = 0) := by
    rintro ⟨hc0, hd0⟩
    have hvw_ne : p' wstar - p' v ≠ 0 := sub_ne_zero.mpr fun h => hwstar_ne (hp'_inj h)
    have hdir : ∀ z : E2, cross ystar (p' v) z = 0 → ∃ lam : ℝ, z = p' v + lam • (p' wstar - p' v) := by
      intro z hz0
      have hy_ne : ystar - p' v ≠ 0 := sub_ne_zero.mpr fun h => by
        have := hDstar; rw [h, cross_self_mid] at this; linarith
      have hwy : p' wstar - p' v = sstar • (ystar - p' v) := by
        rw [hwstar_eq]; apply e2_ext <;> (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      have hcr0 : (ystar 0 - p' v 0) * (z 1 - p' v 1) - (ystar 1 - p' v 1) * (z 0 - p' v 0) = 0 := by
        unfold cross at hz0; linarith
      by_cases h0 : ystar 0 - p' v 0 ≠ 0
      · refine ⟨((z 0 - p' v 0) / (ystar 0 - p' v 0)) / sstar, ?_⟩
        rw [hwy]; apply e2_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [h0, hsstar0.ne']; ring
        · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [h0, hsstar0.ne']; linear_combination hcr0
      · push Not at h0
        have h1 : ystar 1 - p' v 1 ≠ 0 := fun h1 => hy_ne (e2_ext (by simpa using h0) (by simpa using h1))
        refine ⟨((z 1 - p' v 1) / (ystar 1 - p' v 1)) / sstar, ?_⟩
        rw [hwy]; apply e2_ext
        · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [h1, hsstar0.ne']; linear_combination -hcr0
        · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [h1, hsstar0.ne']; ring
    obtain ⟨lc, hlc⟩ := hdir (p' c) hc0
    obtain ⟨ld, hld⟩ := hdir (p' d) hd0
    obtain ⟨t₁, ht₁0, ht₁1, hq1⟩ := hq_vw
    obtain ⟨t₂, ht₂0, ht₂1, hq2⟩ := hq_cd
    have hlin_eq : t₁ = (1 - t₂) * lc + t₂ * ld := by
      have heq : p' v + t₁ • (p' wstar - p' v) = p' v + ((1 - t₂) * lc + t₂ * ld) • (p' wstar - p' v) := by
        have h1 : q = p' v + t₁ • (p' wstar - p' v) := by
          rw [hq1]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
        have h2 : q = p' v + ((1 - t₂) * lc + t₂ * ld) • (p' wstar - p' v) := by
          rw [hq2, hlc, hld]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
        exact h1.symm.trans h2
      have hsm : (t₁ - ((1 - t₂) * lc + t₂ * ld)) • (p' wstar - p' v) = 0 := by
        rw [sub_smul, sub_eq_zero]; exact add_left_cancel heq
      rcases smul_eq_zero.mp hsm with h0 | h0
      · linarith
      · exact absurd h0 hvw_ne
    have hlc0 : lc ≠ 0 := fun h => hvc (hp'_inj (by rw [hlc, h, zero_smul, add_zero])).symm
    have hld0 : ld ≠ 0 := fun h => hvd (hp'_inj (by rw [hld, h, zero_smul, add_zero])).symm
    have hnotin_open : ∀ lam : ℝ, (∃ z : Fin m', z ≠ v ∧ z ≠ wstar ∧ p' z = p' v + lam • (p' wstar - p' v)) → ¬ (0 < lam ∧ lam < 1) := by
      rintro lam ⟨z, hzv, hzw, hzeq⟩ ⟨h0, h1⟩
      exact hno_vert_seg z hzv hzw ⟨lam, h0, h1, by rw [hzeq]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)⟩
    have hv_notcd : ¬ ((lc < 0 ∧ 0 < ld) ∨ (ld < 0 ∧ 0 < lc)) := by
      rintro (⟨hc, hd⟩ | ⟨hd, hc⟩)
      · exact hE_good.2.1 c d hcd v hvc hvd ⟨-lc / (ld - lc), div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith), by
            rw [hlc, hld]; apply e2_ext <;>
              (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [(show ld - lc ≠ 0 by linarith)]; ring)⟩
      · exact hE_good.2.1 c d hcd v hvc hvd ⟨lc / (lc - ld), div_pos (by linarith) (by linarith),
          (div_lt_one (by linarith)).mpr (by linarith), by
            rw [hlc, hld]; apply e2_ext <;>
              (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; field_simp [(show lc - ld ≠ 0 by linarith)]; ring)⟩
    have hc_pos : 0 < lc ∧ 0 < ld := by
      rcases lt_or_gt_of_ne hlc0 with hc | hc <;> rcases lt_or_gt_of_ne hld0 with hd | hd
      · nlinarith
      · exact absurd (Or.inl ⟨hc, hd⟩) hv_notcd
      · exact absurd (Or.inr ⟨hd, hc⟩) hv_notcd
      · exact ⟨hc, hd⟩
    have hc_ge1 : 1 ≤ lc := by
      by_contra hlt; push Not at hlt
      exact hnotin_open lc ⟨c, hvc.symm, fun h => by
        subst h; have : (1 - lc) • (p' c - p' v) = 0 := by
          rw [sub_smul, one_smul, sub_eq_zero]; exact sub_eq_iff_eq_add'.mpr hlc
        rcases smul_eq_zero.mp this with h0 | h0; linarith; exact hvw_ne h0, hlc⟩ ⟨hc_pos.1, hlt⟩
    have hd_ge1 : 1 ≤ ld := by
      by_contra hlt; push Not at hlt
      exact hnotin_open ld ⟨d, hvd.symm, fun h => by
        subst h; have : (1 - ld) • (p' d - p' v) = 0 := by
          rw [sub_smul, one_smul, sub_eq_zero]; exact sub_eq_iff_eq_add'.mpr hld
        rcases smul_eq_zero.mp this with h0 | h0; linarith; exact hvw_ne h0, hld⟩ ⟨hc_pos.2, hlt⟩
    nlinarith
  have hex_pos : ∃ e_pos : Fin m', (e_pos = c ∨ e_pos = d) ∧ 0 < cross ystar (p' v) (p' e_pos) := by
    obtain ⟨t₂, ht₂0, ht₂1, hq2⟩ := hq_cd
    have hsum0 : (1 - t₂) * cross ystar (p' v) (p' c) + t₂ * cross ystar (p' v) (p' d) = 0 := by
      rw [← cross_affine2, ← hq2, hcr_q]
    by_cases hc : 0 < cross ystar (p' v) (p' c)
    · exact ⟨c, Or.inl rfl, hc⟩
    · by_cases hd : 0 < cross ystar (p' v) (p' d)
      · exact ⟨d, Or.inr rfl, hd⟩
      · push Not at hc hd
        exfalso; apply hnot_both0
        exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨e_pos, he_cd, he_pos⟩ := hex_pos
  have hopen_sub : openSeg q (p' e_pos) ⊆ openSeg (p' c) (p' d) := by
    rcases he_cd with he | he
    · rw [he]
      exact openSeg_subset_openSeg_of_mem_closedSeg (openSeg_subset_closedSeg _ _ hq_cd)
        (left_mem_closedSeg _ _) fun h =>
          pair_ne_of_mem hE_good.1 hcd (hp'_inj (eq_of_left_mem_openSeg (h ▸ hq_cd)))
    · rw [he]
      exact openSeg_subset_openSeg_of_mem_closedSeg (openSeg_subset_closedSeg _ _ hq_cd)
        (right_mem_closedSeg _ _) fun h =>
          pair_ne_of_mem hE_good.1 hcd (hp'_inj (eq_of_right_mem_openSeg (h ▸ hq_cd)))
  have hent : (openSeg q (p' e_pos) ∩ triOpen (p' v) x₀ ystar).Nonempty := by
    let γ : ℝ → E2 := fun s => (1 - s) • q + s • p' e_pos
    have hγ_cont : Continuous γ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = q := by simp [γ]
    obtain ⟨tq, htq0, htq1, hqeq⟩ := hq_vy
    have hq_vx : 0 < cross (p' v) x₀ q := by
      rw [hqeq, cross_affine2, cross_self_mid, mul_zero, zero_add]; exact mul_pos htq0 hDstar
    have hq_xy : 0 < cross x₀ ystar q := by
      rw [hqeq, cross_affine2, cross_self_right, mul_zero, add_zero, ← cross_cyclic]; exact mul_pos (by linarith) hDstar
    have h1_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < cross (p' v) x₀ (γ s) :=
      ((cross_continuous_third (p' v) x₀).comp hγ_cont).continuousAt.eventually
        (by change ∀ᶠ y in 𝓝 (cross (p' v) x₀ (γ 0)), 0 < y; rw [hγ0]; exact lt_mem_nhds hq_vx)
    have h2_nhds : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < cross x₀ ystar (γ s) :=
      ((cross_continuous_third x₀ ystar).comp hγ_cont).continuousAt.eventually
        (by change ∀ᶠ y in 𝓝 (cross x₀ ystar (γ 0)), 0 < y; rw [hγ0]; exact lt_mem_nhds hq_xy)
    obtain ⟨δ, hδ, hδp⟩ := Metric.eventually_nhds_iff.mp (h1_nhds.and h2_nhds)
    let s₀ : ℝ := min (δ / 2) (1 / 2)
    have hs₀0 : 0 < s₀ := lt_min (by linarith) (by norm_num)
    have hs₀1 : s₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hs₀δ : dist s₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs₀0]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hmem := hδp hs₀δ
    refine ⟨γ s₀, ⟨s₀, hs₀0, hs₀1, rfl⟩, (mem_triOpen_iff hDstar (γ s₀)).mpr ⟨hmem.1, hmem.2, ?_⟩⟩
    dsimp [γ]; rw [cross_affine2, hcr_q, mul_zero, zero_add]; exact mul_pos hs₀0 he_pos
  obtain ⟨q₀, ⟨t₀', ht₀'0, ht₀'1, hq₀eq⟩, hq₀_open⟩ := hent
  let γ : ℝ → E2 := fun s => (1 - s) • q + s • p' e_pos
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  let Sexit : Set ℝ := Set.Icc t₀' 1 ∩ (γ ⁻¹' (triOpen (p' v) x₀ ystar)ᶜ)
  have hSexit_closed : IsClosed Sexit :=
    isClosed_Icc.inter ((isOpen_triOpen hDstar).isClosed_compl.preimage hγ_cont)
  have hSexit_ne : Sexit.Nonempty := ⟨1, ⟨ht₀'1.le, le_rfl⟩, by simpa [γ] using hno_vert_triOpen e_pos⟩
  have hSexit_bdd : BddBelow Sexit := ⟨t₀', fun t ht => ht.1.1⟩
  let tstar : ℝ := sInf Sexit
  have htstar_mem : tstar ∈ Sexit := hSexit_closed.csInf_mem hSexit_ne hSexit_bdd
  have htstar_gt : t₀' < tstar := by
    have hopen_pre : IsOpen (γ ⁻¹' triOpen (p' v) x₀ ystar) := (isOpen_triOpen hDstar).preimage hγ_cont
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_pre t₀' (by simpa [γ, hq₀eq] using hq₀_open)
    have hle : min 1 (t₀' + δ / 2) ≤ tstar := le_csInf hSexit_ne fun t ht => by
      by_contra hlt; push Not at hlt
      have hdist : dist t t₀' < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1.1])]
        linarith [min_le_right 1 (t₀' + δ / 2)]
      exact ht.2 (hball hdist)
    exact lt_of_lt_of_le (lt_min ht₀'1 (by linarith)) hle
  have hγstar_cl : γ tstar ∈ triClosed (p' v) x₀ ystar := by
    let seq : ℕ → ℝ := fun n => tstar - (tstar - t₀') / ((n : ℝ) + 2)
    have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 tstar) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (tstar - t₀') / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    have hseq_mem : ∀ n : ℕ, γ (seq n) ∈ triClosed (p' v) x₀ ystar := by
      intro n
      have hgt : t₀' < seq n := by
        dsimp [seq]
        have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hdiv : (tstar - t₀') / ((n : ℝ) + 2) < tstar - t₀' := div_lt_self (by linarith) h2
        linarith
      have hlt : seq n < tstar := by
        dsimp [seq]
        have hpos : 0 < (tstar - t₀') / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
      have hnotS : seq n ∉ Sexit := fun h => not_le_of_gt hlt (csInf_le hSexit_bdd h)
      have hopen : γ (seq n) ∈ triOpen (p' v) x₀ ystar := by
        by_contra hno_op
        exact hnotS ⟨⟨hgt.le, hlt.le.trans htstar_mem.1.2⟩, hno_op⟩
      exact triOpen_subset_triClosed _ _ _ hopen
    exact (isClosed_triClosed hDstar).mem_of_tendsto (hγ_cont.continuousAt.tendsto.comp hseq_tend)
      (Filter.Eventually.of_forall hseq_mem)
  have hcr_star : 0 < cross ystar (p' v) (γ tstar) := by
    dsimp [γ]; rw [cross_affine2, hcr_q, mul_zero, zero_add]
    exact mul_pos (ht₀'0.trans htstar_gt) he_pos
  have hbdry := mem_triClosed_bdry_cases hγstar_cl htstar_mem.2
  rcases hbdry with hvx | hxy | hyv
  · by_cases ht1 : tstar = 1
    · have heq : γ tstar = p' e_pos := by rw [ht1]; simp [γ]
      rw [heq] at hvx
      have he_ne_v : e_pos ≠ v := by rcases he_cd with rfl | rfl; exact hvc.symm; exact hvd.symm
      rcases (mem_closedSeg_iff (p' v) x₀ (p' e_pos)).mp hvx with hop | h1 | h1
      · exact hopen_notK (p' e_pos) hop (Or.inr (Set.mem_iUnion.mpr ⟨e_pos, Set.mem_iUnion.mpr ⟨he_ne_v, rfl⟩⟩))
      · exact he_ne_v (hp'_inj h1)
      · have h_op : p' e_pos ∈ openSeg (p' a) (p' b) := h1 ▸ ⟨tab, htab0, htab1, hx₀eq_ab⟩
        have hne_a : e_pos ≠ a := fun h => by
          rw [h] at h_op; exact pair_ne_of_mem hE_good.1 hab (hp'_inj (eq_of_left_mem_openSeg h_op))
        have hne_b : e_pos ≠ b := fun h => by
          rw [h] at h_op; exact pair_ne_of_mem hE_good.1 hab (hp'_inj (eq_of_right_mem_openSeg h_op))
        exact hE_good.2.1 a b hab e_pos hne_a hne_b h_op
    · have hmem_cd : γ tstar ∈ openSeg (p' c) (p' d) :=
        hopen_sub ⟨tstar, ht₀'0.trans htstar_gt, lt_of_le_of_ne htstar_mem.1.2 ht1, rfl⟩
      rcases (mem_closedSeg_iff (p' v) x₀ (γ tstar)).mp hvx with hop | h1 | h1
      · exact hopen_notK (γ tstar) hop (Or.inl (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨d,
          Set.mem_iUnion.mpr ⟨hcd, openSeg_subset_closedSeg _ _ hmem_cd⟩⟩⟩))
      · exact hE_good.2.1 c d hcd v hvc hvd (h1 ▸ hmem_cd)
      · exact Set.disjoint_left.mp (hE_good.2.2 c d a b hcd hab hcd_ne_ab) hmem_cd
          (h1 ▸ ⟨tab, htab0, htab1, hx₀eq_ab⟩)
  · have hxy_a : γ tstar ∈ closedSeg x₀ (p' a) :=
      closedSeg_subset_closedSeg (left_mem_closedSeg _ _) ⟨rstar, hrstar_pos.le, hrstar_le1, hystar⟩ hxy
    have hne_a : γ tstar ≠ p' a := by
      intro hpa
      by_cases hr1 : rstar = 1
      · have hya : ystar = p' a := by rw [hystar]; rw [hr1]; simp
        rw [hpa, hya, cross_self_mid] at hcr_star; linarith
      · obtain ⟨s, hs0, hs1, heq⟩ := hxy
        have hsr : s * rstar < 1 := by
          have hrlt : rstar < 1 := lt_of_le_of_ne hrstar_le1 hr1
          nlinarith
        have heq' : p' a = (1 - s * rstar) • x₀ + (s * rstar) • p' a := by
          calc p' a = γ tstar := hpa.symm
            _ = (1 - s) • x₀ + s • ((1 - rstar) • x₀ + rstar • p' a) := by rw [heq, hystar]
            _ = (1 - s * rstar) • x₀ + (s * rstar) • p' a := by
              apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        have hax : p' a = x₀ := by
          apply e2_ext
          · have := congrArg (fun z : E2 => z 0) heq'
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith
          · have := congrArg (fun z : E2 => z 1) heq'
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at this; nlinarith
        have : cross (p' v) x₀ (p' a) = 0 := by rw [← hax, cross_self_right]
        linarith
    have hmem_ab : γ tstar ∈ openSeg (p' a) (p' b) := hseg_sub_open _ hxy_a hne_a
    by_cases ht1 : tstar = 1
    · have heq : γ tstar = p' e_pos := by rw [ht1]; simp [γ]
      rw [heq] at hmem_ab
      have hnea : e_pos ≠ a := fun h => hne_a (heq.trans (congrArg p' h))
      have hneb : e_pos ≠ b := fun h => by
        rw [h] at hmem_ab; exact pair_ne_of_mem hE_good.1 hab (hp'_inj (eq_of_right_mem_openSeg hmem_ab))
      exact hE_good.2.1 a b hab e_pos hnea hneb hmem_ab
    · have hmem_cd : γ tstar ∈ openSeg (p' c) (p' d) :=
        hopen_sub ⟨tstar, ht₀'0.trans htstar_gt, lt_of_le_of_ne htstar_mem.1.2 ht1, rfl⟩
      exact Set.disjoint_left.mp (hE_good.2.2 c d a b hcd hab hcd_ne_ab) hmem_cd hmem_ab
  · linarith [cross_eq_zero_of_mem_closedSeg hyv]

private lemma exists_incident_edge_case2 {m : ℕ} {p' : Fin (m + 3) → E2}
    {E : Finset (Finset (Fin (m + 3)))} {v a b : Fin (m + 3)} {x₀ : E2} {K : Set E2}
    (hp'_inj : Function.Injective p') (hE_good : IsGood p' E)
    (hv_notin : ∀ x y : Fin (m + 3), ({x, y} : Finset (Fin (m + 3))) ∈ E → v ≠ x ∧ v ≠ y)
    (hadd_contra : ∀ w : Fin (m + 3), w ≠ v →
      (∀ z : Fin (m + 3), z ≠ v → z ≠ w → p' z ∉ openSeg (p' v) (p' w)) →
      (∀ x y : Fin (m + 3), ({x, y} : Finset (Fin (m + 3))) ∈ E →
        Disjoint (openSeg (p' v) (p' w)) (openSeg (p' x) (p' y))) → False)
    (hK_def : K =
      (⋃ x : Fin (m + 3), ⋃ y : Fin (m + 3), ⋃ (_ : ({x, y} : Finset (Fin (m + 3))) ∈ E), closedSeg (p' x) (p' y)) ∪
      (⋃ u : Fin (m + 3), ⋃ (_ : u ≠ v), ({p' u} : Set E2)))
    (hopen_notK : ∀ q ∈ openSeg (p' v) x₀, q ∉ K)
    (hab : ({a, b} : Finset (Fin (m + 3))) ∈ E)
    (hx₀ab : x₀ ∈ openSeg (p' a) (p' b)) (hD : 0 < cross (p' v) x₀ (p' a)) : False := by
  classical
  let m' : ℕ := m + 3
  subst hK_def
  obtain ⟨hva, hvb⟩ := hv_notin a b hab
  obtain ⟨tab, htab0, htab1, hx₀eq_ab⟩ := hx₀ab
  have hseg_sub_open : ∀ q ∈ closedSeg x₀ (p' a), q ≠ p' a → q ∈ openSeg (p' a) (p' b) := by
    rintro q ⟨s, hs0, hs1, rfl⟩ hne
    have hs1' : s < 1 := lt_of_le_of_ne hs1 fun h => hne (by rw [h]; simp)
    refine ⟨(1 - s) * tab, by nlinarith, by nlinarith, ?_⟩
    rw [hx₀eq_ab]; apply e2_ext <;>
      (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  let W : Finset (Fin m') := Finset.univ.filter fun w => w ≠ v ∧ p' w ∈ triClosed (p' v) x₀ (p' a)
  have haW : a ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva.symm,
    ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩⟩
  let ratio : Fin m' → ℝ := fun w =>
    cross (p' v) x₀ (p' w) / (cross (p' a) (p' v) (p' w) + cross (p' v) x₀ (p' w))
  have hW_props : ∀ w ∈ W,
      0 < cross (p' a) (p' v) (p' w) + cross (p' v) x₀ (p' w) ∧
      0 < cross (p' v) x₀ (p' w) ∧ 0 < ratio w ∧ ratio w ≤ 1 := by
    intro w hw
    obtain ⟨_, hwv, hwcl⟩ := Finset.mem_filter.mp hw
    have h3 := (mem_triClosed_iff hD (p' w)).mp hwcl
    have hden : 0 < cross (p' a) (p' v) (p' w) + cross (p' v) x₀ (p' w) := by
      by_contra hle; push Not at hle
      have h1 : cross (p' a) (p' v) (p' w) = 0 := by linarith
      have h2 : cross (p' v) x₀ (p' w) = 0 := by linarith
      have hbc := barycentric_comb (p' v) x₀ (p' a) (p' w) hD.ne'
      have hsum := barycentric_sum (p' v) x₀ (p' a) (p' w)
      rw [h1, h2, zero_div, zero_smul, add_zero, zero_smul, add_zero] at hbc
      have h1' : cross x₀ (p' a) (p' w) = cross (p' v) x₀ (p' a) := by linarith
      rw [h1', div_self hD.ne', one_smul] at hbc
      exact hwv (hp'_inj hbc.symm)
    have hnum : 0 < cross (p' v) x₀ (p' w) := by
      refine lt_of_le_of_ne h3.1 (Ne.symm fun h0 => ?_)
      have hbc := barycentric_comb (p' v) x₀ (p' a) (p' w) hD.ne'
      have hsum := barycentric_sum (p' v) x₀ (p' a) (p' w)
      rw [h0, zero_div, zero_smul, add_zero] at hbc
      have hmem_seg : p' w ∈ closedSeg (p' v) x₀ := by
        refine ⟨cross (p' a) (p' v) (p' w) / cross (p' v) x₀ (p' a),
          div_nonneg h3.2.2 hD.le, (div_le_one hD).mpr (by linarith), ?_⟩
        have h1m : 1 - cross (p' a) (p' v) (p' w) / cross (p' v) x₀ (p' a) =
            cross x₀ (p' a) (p' w) / cross (p' v) x₀ (p' a) := by
          field_simp [hD.ne']; linarith
        rw [h1m, hbc]
      rcases (mem_closedSeg_iff (p' v) x₀ (p' w)).mp hmem_seg with hop | heq | heq
      · exact hopen_notK (p' w) hop (Or.inr (Set.mem_iUnion.mpr ⟨w, Set.mem_iUnion.mpr ⟨hwv, rfl⟩⟩))
      · exact hwv (hp'_inj heq)
      · have hw_op : p' w ∈ openSeg (p' a) (p' b) := heq ▸ ⟨tab, htab0, htab1, hx₀eq_ab⟩
        have hwa : w ≠ a := fun h => by
          rw [h] at hw_op
          exact pair_ne_of_mem hE_good.1 hab (hp'_inj (eq_of_left_mem_openSeg hw_op))
        have hwb : w ≠ b := fun h => by
          rw [h] at hw_op
          exact pair_ne_of_mem hE_good.1 hab (hp'_inj (eq_of_right_mem_openSeg hw_op))
        exact hE_good.2.1 a b hab w hwa hwb hw_op
    refine ⟨hden, hnum, div_pos hnum hden, (div_le_one hden).mpr (by linarith)⟩
  obtain ⟨w₁, hw₁W, hw₁_min⟩ := W.exists_min_image ratio ⟨a, haW⟩
  let rstar : ℝ := ratio w₁
  have hrstar_pos : 0 < rstar := (hW_props w₁ hw₁W).2.2.1
  have hrstar_le1 : rstar ≤ 1 := (hW_props w₁ hw₁W).2.2.2
  let W' : Finset (Fin m') := W.filter fun w => ratio w = rstar
  have hW'ne : W'.Nonempty := ⟨w₁, Finset.mem_filter.mpr ⟨hw₁W, rfl⟩⟩
  obtain ⟨wstar, hwstarW', hwstar_min⟩ := W'.exists_min_image (fun w => ‖p' w - p' v‖) hW'ne
  obtain ⟨hwstarW, hwstar_rat⟩ := Finset.mem_filter.mp hwstarW'
  have hwstar_ne : wstar ≠ v := (Finset.mem_filter.mp hwstarW).2.1
  let ystar : E2 := (1 - rstar) • x₀ + rstar • p' a
  have hDstar : 0 < cross (p' v) x₀ ystar := by
    dsimp [ystar]; rw [cross_affine2, cross_self_right, mul_zero, zero_add]
    exact mul_pos hrstar_pos hD
  have hwstar_on_ray : ∃ sstar : ℝ, 0 < sstar ∧ sstar ≤ 1 ∧ p' wstar = (1 - sstar) • p' v + sstar • ystar := by
    have h3 := (mem_triClosed_iff hD (p' wstar)).mp (Finset.mem_filter.mp hwstarW).2.2
    obtain ⟨hden, hnum, _, _⟩ := hW_props wstar hwstarW
    let sstar : ℝ := (cross (p' a) (p' v) (p' wstar) + cross (p' v) x₀ (p' wstar)) / cross (p' v) x₀ (p' a)
    refine ⟨sstar, div_pos hden hD, (div_le_one hD).mpr (by linarith [barycentric_sum (p' v) x₀ (p' a) (p' wstar)]), ?_⟩
    have hbc := barycentric_comb (p' v) x₀ (p' a) (p' wstar) hD.ne'
    have hsum := barycentric_sum (p' v) x₀ (p' a) (p' wstar)
    have hrat : cross (p' v) x₀ (p' wstar) = rstar * (cross (p' a) (p' v) (p' wstar) + cross (p' v) x₀ (p' wstar)) := by
      have := hwstar_rat; dsimp [ratio] at this; exact (div_eq_iff hden.ne').mp this
    rw [← hbc]; dsimp [sstar, ystar]
    apply e2_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hD.ne']
      linear_combination (p' v 0) * hsum + (p' a 0 - x₀ 0) * hrat
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp [hD.ne']
      linear_combination (p' v 1) * hsum + (p' a 1 - x₀ 1) * hrat
  obtain ⟨sstar, hsstar0, hsstar1, hwstar_eq⟩ := hwstar_on_ray
  have htri_sub : triClosed (p' v) x₀ ystar ⊆ triClosed (p' v) x₀ (p' a) := by
    rintro q ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    refine ⟨α, β + γ * (1 - rstar), γ * rstar, hα, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    dsimp [ystar]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hno_vert_triOpen : ∀ z : Fin m', p' z ∉ triOpen (p' v) x₀ ystar := by
    intro z hzin
    have hzv : z ≠ v := fun h => by
      rw [h] at hzin; linarith [((mem_triOpen_iff hDstar (p' v)).mp hzin).1, cross_self_mid (p' v) x₀]
    have hzW : z ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv,
      htri_sub (triOpen_subset_triClosed _ _ _ hzin)⟩
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hzeq⟩ := hzin
    have hden_z : cross (p' a) (p' v) (p' z) + cross (p' v) x₀ (p' z) = (β + γ) * cross (p' v) x₀ (p' a) := by
      rw [hzeq, cross_affine3 _ _ _ _ _ hsum, cross_affine3 _ _ _ _ _ hsum,
        cross_self_right, cross_self_mid, cross_self_right]
      dsimp [ystar]
      rw [cross_affine2, cross_affine2, cross_self_mid, cross_self_right, cross_cyclic (p' a)]
      ring
    have hnum_z : cross (p' v) x₀ (p' z) = γ * rstar * cross (p' v) x₀ (p' a) := by
      rw [hzeq, cross_affine3 _ _ _ _ _ hsum, cross_self_mid, cross_self_right]
      dsimp [ystar]; rw [cross_affine2, cross_self_right]; ring
    have hlt : ratio z < rstar := by
      dsimp [ratio]; rw [hden_z, hnum_z]
      have hpos_den : 0 < (β + γ) * cross (p' v) x₀ (p' a) := mul_pos (by linarith) hD
      rw [div_lt_iff₀ hpos_den]; have hβD : 0 < β * rstar * cross (p' v) x₀ (p' a) := mul_pos (mul_pos hβ hrstar_pos) hD; linarith
    linarith [hw₁_min z hzW]
  have hno_vert_seg : ∀ z : Fin m', z ≠ v → z ≠ wstar → p' z ∉ openSeg (p' v) (p' wstar) := by
    intro z hzv hzw ⟨t, ht0, ht1, hzeq⟩
    have hz_ray : p' z = (1 - t * sstar) • p' v + (t * sstar) • ystar := by
      rw [hzeq, hwstar_eq]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    have hzW : z ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzv,
      htri_sub ⟨1 - t * sstar, 0, t * sstar, by nlinarith, le_rfl, by nlinarith, by ring,
        by rw [hz_ray]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)⟩⟩
    have hrat_z : ratio z = rstar := by
      have hden_z : cross (p' a) (p' v) (p' z) + cross (p' v) x₀ (p' z) =
          (t * sstar) * cross (p' v) x₀ (p' a) := by
        rw [hz_ray, cross_affine2, cross_affine2, cross_self_right, cross_self_mid]
        dsimp [ystar]; rw [cross_affine2, cross_affine2, cross_self_mid, cross_self_right, cross_cyclic (p' a)]
        ring
      have hnum_z : cross (p' v) x₀ (p' z) = (t * sstar) * rstar * cross (p' v) x₀ (p' a) := by
        rw [hz_ray, cross_affine2, cross_self_mid]
        dsimp [ystar]; rw [cross_affine2, cross_self_right]; ring
      dsimp [ratio]; rw [hden_z, hnum_z]
      have hne_d : (t * sstar) * cross (p' v) x₀ (p' a) ≠ 0 := (mul_pos (mul_pos ht0 hsstar0) hD).ne'
      field_simp [hne_d]
    have hzW' : z ∈ W' := Finset.mem_filter.mpr ⟨hzW, hrat_z⟩
    have hnorm_lt : ‖p' z - p' v‖ < ‖p' wstar - p' v‖ := by
      have hsub : p' z - p' v = t • (p' wstar - p' v) := by
        rw [hzeq]; apply e2_ext <;> (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le]
      have hpos_w : 0 < ‖p' wstar - p' v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hwstar_ne (hp'_inj h))
      nlinarith
    linarith [hwstar_min z hzW']
  exact exists_incident_edge_case2_disjoint m p' E v a b x₀ hp'_inj hE_good hv_notin
    hadd_contra hab hD hopen_notK tab htab0 htab1 hx₀eq_ab hseg_sub_open rstar hrstar_pos
    hrstar_le1 wstar hwstar_ne ystar rfl hDstar sstar hsstar0 hsstar1 hwstar_eq
    hno_vert_triOpen hno_vert_seg

private lemma exists_incident_edge_of_maximal {m : ℕ} {p' : Fin (m + 3) → E2}
    {E : Finset (Finset (Fin (m + 3)))}
    (hp'_inj : Function.Injective p')
    (hE_good : IsGood p' E)
    (hE_max : ∀ E' : Finset (Finset (Fin (m + 3))), E ⊆ E' → IsGood p' E' → E' = E)
    (v : Fin (m + 3)) (hv : v.val < m) :
    ∃ u : Fin (m + 3), ({v, u} : Finset (Fin (m + 3))) ∈ E := by
  classical
  let m' : ℕ := m + 3
  by_contra hno
  push Not at hno
  have hv_notin : ∀ a b : Fin m', ({a, b} : Finset (Fin m')) ∈ E → v ≠ a ∧ v ≠ b := fun a b hab =>
    ⟨fun h => hno b (h ▸ hab), fun h => hno a (by rw [h, Finset.pair_comm]; exact hab)⟩
  have hadd_contra : ∀ w : Fin m', w ≠ v →
      (∀ z : Fin m', z ≠ v → z ≠ w → p' z ∉ openSeg (p' v) (p' w)) →
      (∀ a b : Fin m', ({a, b} : Finset (Fin m')) ∈ E →
        Disjoint (openSeg (p' v) (p' w)) (openSeg (p' a) (p' b))) → False := by
    intro w hwv hno_v hdisj
    have hE' : IsGood p' (insert ({v, w} : Finset (Fin m')) E) := by
      refine ⟨fun e he => ?_, fun a b hab z hza hzb hz => ?_, fun a₁ b₁ a₂ b₂ h1 h2 hne12 => ?_⟩
      · rcases Finset.mem_insert.mp he with rfl | heE
        · exact Finset.card_pair hwv.symm
        · exact hE_good.1 e heE
      · rcases Finset.mem_insert.mp hab with heq | habE
        · have ha : a ∈ ({v, w} : Finset (Fin m')) := heq ▸ by simp
          have hb : b ∈ ({v, w} : Finset (Fin m')) := heq ▸ by simp
          have hab_ne : a ≠ b := by
            intro h; subst h; have := Finset.card_pair hwv.symm; rw [← heq] at this; simp at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab_ne
          · exact hno_v z hza hzb hz
          · exact hno_v z hzb hza (openSeg_symm _ _ ▸ hz)
          · exact absurd rfl hab_ne
        · exact hE_good.2.1 a b habE z hza hzb hz
      · rcases Finset.mem_insert.mp h1 with h1eq | h1E <;> rcases Finset.mem_insert.mp h2 with h2eq | h2E
        · exact absurd (h1eq.trans h2eq.symm) hne12
        · have hseg : openSeg (p' a₁) (p' b₁) = openSeg (p' v) (p' w) := by
            have ha : a₁ ∈ ({v, w} : Finset (Fin m')) := h1eq ▸ by simp
            have hb : b₁ ∈ ({v, w} : Finset (Fin m')) := h1eq ▸ by simp
            have hne : a₁ ≠ b₁ := by
              intro h; subst h; have := Finset.card_pair hwv.symm; rw [← h1eq] at this; simp at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hne
            · rfl
            · exact openSeg_symm _ _
            · exact absurd rfl hne
          rw [hseg]; exact hdisj a₂ b₂ h2E
        · have hseg : openSeg (p' a₂) (p' b₂) = openSeg (p' v) (p' w) := by
            have ha : a₂ ∈ ({v, w} : Finset (Fin m')) := h2eq ▸ by simp
            have hb : b₂ ∈ ({v, w} : Finset (Fin m')) := h2eq ▸ by simp
            have hne : a₂ ≠ b₂ := by
              intro h; subst h; have := Finset.card_pair hwv.symm; rw [← h2eq] at this; simp at this
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact absurd rfl hne
            · rfl
            · exact openSeg_symm _ _
            · exact absurd rfl hne
          rw [hseg]; exact (hdisj a₁ b₁ h1E).symm
        · exact hE_good.2.2 a₁ b₁ a₂ b₂ h1E h2E hne12
    have heq := hE_max (insert ({v, w} : Finset (Fin m')) E) (Finset.subset_insert _ _) hE'
    exact hno w (heq ▸ Finset.mem_insert_self _ _)
  let K : Set E2 :=
    (⋃ a : Fin m', ⋃ b : Fin m', ⋃ (_ : ({a, b} : Finset (Fin m')) ∈ E), closedSeg (p' a) (p' b)) ∪
    (⋃ u : Fin m', ⋃ (_ : u ≠ v), ({p' u} : Set E2))
  have hK_comp : IsCompact K := by
    refine IsCompact.union ?_ ?_
    · refine isCompact_iUnion fun a => isCompact_iUnion fun b => ?_
      by_cases hab : ({a, b} : Finset (Fin m')) ∈ E
      · simpa [hab] using isCompact_closedSeg (p' a) (p' b)
      · simp [hab]
    · refine isCompact_iUnion fun u => ?_
      by_cases huv : u ≠ v
      · simpa [huv] using isCompact_singleton
      · simp [huv]
  have hK_ne : K.Nonempty := by
    refine ⟨p' (vA m), Or.inr (Set.mem_iUnion.mpr ⟨vA m, Set.mem_iUnion.mpr ⟨?_, rfl⟩⟩)⟩
    intro h; have := congrArg Fin.val h; dsimp [vA] at this; omega
  have hv_notK : p' v ∉ K := by
    rintro (h1 | h2)
    · simp only [Set.mem_iUnion] at h1
      obtain ⟨a, b, hab, hmem⟩ := h1
      obtain ⟨hva, hvb⟩ := hv_notin a b hab
      rcases (mem_closedSeg_iff (p' a) (p' b) (p' v)).mp hmem with hop | heq | heq
      · exact hE_good.2.1 a b hab v hva hvb hop
      · exact hva (hp'_inj heq)
      · exact hvb (hp'_inj heq)
    · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at h2
      obtain ⟨u, huv, heq⟩ := h2
      exact huv (hp'_inj heq).symm
  obtain ⟨x₀, hx₀K, hx₀_min⟩ := hK_comp.exists_isMinOn hK_ne
    (continuous_id.sub continuous_const).norm.continuousOn
  have hdist_pos : 0 < ‖x₀ - p' v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hv_notK (h ▸ hx₀K))
  have hopen_notK : ∀ q ∈ openSeg (p' v) x₀, q ∉ K := by
    rintro q ⟨t, ht0, ht1, rfl⟩ hqK
    have hsub : ((1 - t) • p' v + t • x₀) - p' v = t • (x₀ - p' v) := by
      apply e2_ext <;> (simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
    have hle : ‖x₀ - p' v‖ ≤ ‖((1 - t) • p' v + t • x₀) - p' v‖ := hx₀_min hqK
    rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le] at hle
    nlinarith
  have hvert_case : ∀ w : Fin m', w ≠ v → x₀ = p' w → False := by
    intro w hwv hx₀w
    apply hadd_contra w hwv
    · intro z hzv hzw hzin
      exact hopen_notK (p' z) (hx₀w ▸ hzin)
        (Or.inr (Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hzv, rfl⟩⟩))
    · intro a b hab
      rw [Set.disjoint_left]
      intro q hq1 hq2
      exact hopen_notK q (hx₀w ▸ hq1)
        (Or.inl (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hab,
          openSeg_subset_closedSeg _ _ hq2⟩⟩⟩))
  rcases hx₀K with h1 | h2
  · simp only [Set.mem_iUnion] at h1
    obtain ⟨a₀, b₀, hab₀, hx₀seg⟩ := h1
    obtain ⟨hva₀, hvb₀⟩ := hv_notin a₀ b₀ hab₀
    rcases (mem_closedSeg_iff (p' a₀) (p' b₀) x₀).mp hx₀seg with hx₀op | rfl | rfl
    · obtain ⟨t₀, ht₀0, ht₀1, hx₀eq⟩ := hx₀op
      have hinner0 : @inner ℝ E2 _ (x₀ - p' v) (p' b₀ - p' a₀) = 0 := by
        have hquad : ∀ s : ℝ, 0 ≤ t₀ + s → t₀ + s ≤ 1 →
            0 ≤ 2 * s * @inner ℝ E2 _ (x₀ - p' v) (p' b₀ - p' a₀) + s ^ 2 * ‖p' b₀ - p' a₀‖ ^ 2 := by
          intro s hs0 hs1
          let q : E2 := (1 - (t₀ + s)) • p' a₀ + (t₀ + s) • p' b₀
          have hqK : q ∈ K := Or.inl (Set.mem_iUnion.mpr ⟨a₀, Set.mem_iUnion.mpr ⟨b₀,
            Set.mem_iUnion.mpr ⟨hab₀, ⟨t₀ + s, hs0, hs1, rfl⟩⟩⟩⟩)
          have hle : ‖x₀ - p' v‖ ^ 2 ≤ ‖q - p' v‖ ^ 2 := by
            have := hx₀_min hqK; dsimp at this
            nlinarith [norm_nonneg (x₀ - p' v), norm_nonneg (q - p' v)]
          have hdiff : q - p' v = (x₀ - p' v) + s • (p' b₀ - p' a₀) := by
            rw [hx₀eq]; apply e2_ext <;>
              (simp only [q, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
          rw [hdiff] at hle
          rw [norm_sq_E2, norm_sq_E2] at hle
          rw [norm_sq_E2, inner_E2]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hle
          nlinarith
        by_contra hne
        let B := @inner ℝ E2 _ (x₀ - p' v) (p' b₀ - p' a₀)
        let A2 := ‖p' b₀ - p' a₀‖ ^ 2
        have hA2 : 0 ≤ A2 := sq_nonneg _
        let δ : ℝ := min (min t₀ (1 - t₀)) (|B| / (A2 + 1))
        have hδ_pos : 0 < δ := lt_min (lt_min ht₀0 (by linarith)) (div_pos (abs_pos.mpr hne) (by linarith))
        have hδ1 : δ ≤ t₀ := (min_le_left _ _).trans (min_le_left _ _)
        have hδ2 : δ ≤ 1 - t₀ := (min_le_left _ _).trans (min_le_right _ _)
        have hδ3 : δ * (A2 + 1) ≤ |B| := (le_div_iff₀ (show (0 : ℝ) < A2 + 1 by linarith)).mp (min_le_right _ _)
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hq := hquad δ (by linarith) (by linarith)
          have hBabs : |B| = -B := abs_of_neg hneg
          nlinarith
        · have hq := hquad (-δ) (by linarith) (by linarith)
          have hBabs : |B| = B := abs_of_pos hpos
          nlinarith
      have hcross_ne : cross (p' v) (p' a₀) (p' b₀) ≠ 0 := by
        have hab_ne : p' b₀ - p' a₀ ≠ 0 := sub_ne_zero.mpr fun h =>
          pair_ne_of_mem hE_good.1 hab₀ (hp'_inj h).symm
        have hnorm_ab : 0 < ‖p' b₀ - p' a₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hab_ne)
        have hlag : (cross (p' v) (p' a₀) (p' b₀)) ^ 2 + (@inner ℝ E2 _ (x₀ - p' v) (p' b₀ - p' a₀)) ^ 2 =
            ‖x₀ - p' v‖ ^ 2 * ‖p' b₀ - p' a₀‖ ^ 2 := by
          rw [norm_sq_E2, norm_sq_E2, inner_E2, hx₀eq]
          unfold cross
          simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hinner0] at hlag
        intro h0; rw [h0] at hlag; nlinarith [sq_pos_of_pos hdist_pos]
      have horient : ∃ a b : Fin m', ({a, b} : Finset (Fin m')) ∈ E ∧
          ({a, b} : Finset (Fin m')) = {a₀, b₀} ∧
          x₀ ∈ openSeg (p' a) (p' b) ∧ 0 < cross (p' v) x₀ (p' a) := by
        rcases lt_or_gt_of_ne hcross_ne with hneg | hpos
        · refine ⟨a₀, b₀, hab₀, rfl, ⟨t₀, ht₀0, ht₀1, hx₀eq⟩, ?_⟩
          rw [hx₀eq, cross_cyclic (p' v), cross_cyclic, cross_affine2, cross_self_mid, mul_zero, zero_add]
          have hcr : cross (p' a₀) (p' v) (p' b₀) = -cross (p' v) (p' a₀) (p' b₀) := cross_swap12 _ _ _
          nlinarith
        · refine ⟨b₀, a₀, Finset.pair_comm a₀ b₀ ▸ hab₀, Finset.pair_comm _ _,
            openSeg_symm (p' a₀) (p' b₀) ▸ ⟨t₀, ht₀0, ht₀1, hx₀eq⟩, ?_⟩
          rw [hx₀eq, cross_cyclic (p' v), cross_cyclic, cross_affine2, cross_self_mid, mul_zero, add_zero]
          have hcr : cross (p' b₀) (p' v) (p' a₀) = cross (p' v) (p' a₀) (p' b₀) := by
            rw [cross_cyclic, cross_cyclic]
          nlinarith
      obtain ⟨a, b, hab, _, hx₀ab, hD⟩ := horient
      exact exists_incident_edge_case2 hp'_inj hE_good hv_notin hadd_contra rfl hopen_notK hab hx₀ab hD
    · exact hvert_case a₀ hva₀.symm rfl
    · exact hvert_case b₀ hvb₀.symm rfl
  · simp only [Set.mem_iUnion, Set.mem_singleton_iff] at h2
    obtain ⟨w, hwv, heq⟩ := h2
    exact hvert_case w hwv heq

private lemma triClosed_subset_range_affineMap {m' : ℕ} {p' : Fin m' → E2}
    {T' : Finset (Finset (Fin m'))} {a b c : Fin m'}
    (ht : ({a, b, c} : Finset (Fin m')) ∈ T') (hpos : 0 < cross (p' a) (p' b) (p' c)) :
    triClosed (p' a) (p' b) (p' c) ⊆ Set.range (affineMap (T := T') p') := by
  classical
  have hab : a ≠ b := fun h => by subst h; linarith [cross_self_left (p' a) (p' c)]
  have hbc : b ≠ c := fun h => by subst h; linarith [cross_self_right (p' a) (p' b)]
  have hca : c ≠ a := fun h => by rw [h] at hpos; linarith [cross_self_mid (p' a) (p' b)]
  rintro q ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
  let f : Fin m' → ℝ := fun z => if z = a then α else if z = b then β else if z = c then γ else 0
  have hf_nn : ∀ z, 0 ≤ f z := fun z => by dsimp [f]; split_ifs <;> linarith
  have hf_sum : ∑ z : Fin m', f z = 1 := by
    have hsub : ∑ z ∈ ({a, b, c} : Finset (Fin m')), f z = ∑ z : Fin m', f z := by
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      dsimp [f]; rw [if_neg hz.1, if_neg hz.2.1, if_neg hz.2.2]
    rw [← hsub, Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_insert (by simp [hbc]),
      Finset.sum_singleton]
    dsimp [f]; rw [if_pos rfl, if_neg hab.symm, if_pos rfl, if_neg hca, if_neg hbc.symm, if_pos rfl]
    linarith
  have hf_supp : ∃ t ∈ T', ∀ z, f z ≠ 0 → z ∈ t := by
    refine ⟨{a, b, c}, ht, fun z hz => ?_⟩
    dsimp [f] at hz; split_ifs at hz with h1 h2 h3
    · simp [h1]
    · simp [h2]
    · simp [h3]
    · exact absurd rfl hz
  refine ⟨⟨f, hf_nn, hf_sum, hf_supp⟩, ?_⟩
  unfold affineMap
  have hsub : ∑ z ∈ ({a, b, c} : Finset (Fin m')), f z • p' z = ∑ z : Fin m', f z • p' z := by
    refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    dsimp [f]; rw [if_neg hz.1, if_neg hz.2.1, if_neg hz.2.2, zero_smul]
  rw [← hsub, Finset.sum_insert (by simp [hab, hca.symm]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  dsimp [f]; rw [if_pos rfl, if_neg hab.symm, if_pos rfl, if_neg hca, if_neg hbc.symm, if_pos rfl]
  abel

private lemma left_tri_of_maximal {m : ℕ} {p : Fin m → E2} {R : ℝ}
    {p' : Fin (m + 3) → E2} {E : Finset (Finset (Fin (m + 3)))}
    (hR_pos : 0 < R)
    (hp'_ext : ∀ v : Fin m, p' (Fin.castLE (Nat.le_add_right m 3) v) = p v)
    (hp'A : p' (vA m) = WithLp.toLp 2 ![-R, -R])
    (hp'B : p' (vB m) = WithLp.toLp 2 ![4 * R, -R])
    (hp'C : p' (vC m) = WithLp.toLp 2 ![-R, 4 * R])
    (hABC_pos : 0 < cross (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hmem_triOpen_ABC : ∀ v : Fin m, p v ∈ triOpen (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hp'_inj : Function.Injective p')
    (hE_good : IsGood p' E)
    (hE_max : ∀ E' : Finset (Finset (Fin (m + 3))), E ⊆ E' → IsGood p' E' → E' = E)
    (hAB_E : ({vA m, vB m} : Finset (Fin (m + 3))) ∈ E)
    (hBC_E : ({vB m, vC m} : Finset (Fin (m + 3))) ∈ E)
    (hCA_E : ({vC m, vA m} : Finset (Fin (m + 3))) ∈ E) :
    ∀ u v : Fin (m + 3), ({u, v} : Finset (Fin (m + 3))) ∈ E →
      ¬ ((u = vB m ∧ v = vA m) ∨ (u = vC m ∧ v = vB m) ∨ (u = vA m ∧ v = vC m)) →
      ∃! w : Fin (m + 3), 0 < cross (p' u) (p' v) (p' w) ∧
        ({u, v, w} : Finset (Fin (m + 3))) ∈ emptyTris p' E := by
  classical
  let m' : ℕ := m + 3
  have hm : m ≤ m' := Nat.le_add_right m 3
  let A : Fin m' := ⟨m, by omega⟩
  let B : Fin m' := ⟨m + 1, by omega⟩
  let C : Fin m' := ⟨m + 2, by omega⟩
  let T' : Finset (Finset (Fin m')) := emptyTris p' E
  intro u v huv hnot_cw
  have hinto : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ t : ℝ, 0 < t → t < ε₀ →
      ((1 / 2 : ℝ) • (p' u + p' v) + t • WithLp.toLp 2 ![-(p' v 1 - p' u 1), p' v 0 - p' u 0]) ∈
        triOpen (p' A) (p' B) (p' C) := by
    have hp'_in_closed : ∀ z : Fin m', p' z ∈ triClosed (p' A) (p' B) (p' C) := by
      intro z
      by_cases hz : z.val < m
      · have : z = Fin.castLE hm ⟨z.val, hz⟩ := Fin.ext rfl
        rw [this, hp'_ext]; exact triOpen_subset_triClosed _ _ _ (hmem_triOpen_ABC _)
      · have hlt := z.isLt; dsimp [m'] at hlt
        have : z.val = m ∨ z.val = m + 1 ∨ z.val = m + 2 := by omega
        rcases this with h | h | h
        · rw [show z = A from Fin.ext h]; exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩
        · rw [show z = B from Fin.ext h]; exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩
        · rw [show z = C from Fin.ext h]; exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩
    by_cases hmid_in : (1 / 2 : ℝ) • (p' u + p' v) ∈ triOpen (p' A) (p' B) (p' C)
    · let f : ℝ → E2 := fun t =>
        (1 / 2 : ℝ) • (p' u + p' v) + t • WithLp.toLp 2 ![-(p' v 1 - p' u 1), p' v 0 - p' u 0]
      have hf_cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
      have hopen : IsOpen (f ⁻¹' triOpen (p' A) (p' B) (p' C)) := (isOpen_triOpen hABC_pos).preimage hf_cont
      obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.mp hopen 0 (by simpa [f] using hmid_in)
      exact ⟨ε₀, hε₀, fun t ht0 ht1 => hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht1)⟩
    · -- Then neither `u < m` nor `v < m`, so both `u, v ∈ {A, B, C}`!
      have hu_ge : ¬ u.val < m := by
        intro hult
        apply hmid_in
        have hu' : p' u ∈ triOpen (p' A) (p' B) (p' C) := by
          have : u = Fin.castLE hm ⟨u.val, hult⟩ := Fin.ext rfl
          rw [this, hp'_ext]; exact hmem_triOpen_ABC _
        have h1 := (mem_triOpen_iff hABC_pos (p' u)).mp hu'
        have h2 := (mem_triClosed_iff hABC_pos (p' v)).mp (hp'_in_closed v)
        have hmid_eq : (1 / 2 : ℝ) • (p' u + p' v) = (1 - (1 / 2 : ℝ)) • p' u + (1 / 2 : ℝ) • p' v := by
          apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [hmid_eq]
        exact (mem_triOpen_iff hABC_pos _).mpr
          ⟨by rw [cross_affine2]; linarith, by rw [cross_affine2]; linarith, by rw [cross_affine2]; linarith⟩
      have hv_ge : ¬ v.val < m := by
        intro hvlt
        apply hmid_in
        have hv' : p' v ∈ triOpen (p' A) (p' B) (p' C) := by
          have : v = Fin.castLE hm ⟨v.val, hvlt⟩ := Fin.ext rfl
          rw [this, hp'_ext]; exact hmem_triOpen_ABC _
        have h1 := (mem_triClosed_iff hABC_pos (p' u)).mp (hp'_in_closed u)
        have h2 := (mem_triOpen_iff hABC_pos (p' v)).mp hv'
        have hmid_eq : (1 / 2 : ℝ) • (p' u + p' v) = (1 - (1 / 2 : ℝ)) • p' u + (1 / 2 : ℝ) • p' v := by
          apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
        rw [hmid_eq]
        exact (mem_triOpen_iff hABC_pos _).mpr
          ⟨by rw [cross_affine2]; linarith, by rw [cross_affine2]; linarith, by rw [cross_affine2]; linarith⟩
      have hne_uv : u ≠ v := pair_ne_of_mem hE_good.1 huv
      have hu_out : u = A ∨ u = B ∨ u = C := by
        have hlt := u.isLt
        have : u.val = m ∨ u.val = m + 1 ∨ u.val = m + 2 := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have hv_out : v = A ∨ v = B ∨ v = C := by
        have hlt := v.isLt
        have : v.val = m ∨ v.val = m + 1 ∨ v.val = m + 2 := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have hR2 : 0 < R * R := mul_pos hR_pos hR_pos
      rcases hu_out with rfl | rfl | rfl <;> rcases hv_out with rfl | rfl | rfl
      · exact absurd rfl hne_uv
      · refine ⟨1 / 4, by norm_num, fun t ht0 ht1 => (mem_triOpen_iff hABC_pos _).mpr ⟨?_, ?_, ?_⟩⟩
        · rw [hp'A, hp'B]; unfold cross
          change (4 * R - -R) * ((1 / 2 * (-R + -R) + t * (4 * R - -R)) - -R) -
            (-R - -R) * ((1 / 2 * (-R + 4 * R) + t * -(-R - -R)) - -R) > 0
          nlinarith [hR2, mul_pos hR2 ht0, mul_pos hR2 (show 0 < 1 / 4 - t by linarith)]
        · rw [hp'A, hp'B, hp'C]; unfold cross
          change (-R - 4 * R) * ((1 / 2 * (-R + -R) + t * (4 * R - -R)) - -R) -
            (4 * R - -R) * ((1 / 2 * (-R + 4 * R) + t * -(-R - -R)) - 4 * R) > 0
          nlinarith [hR2, mul_pos hR2 ht0, mul_pos hR2 (show 0 < 1 / 4 - t by linarith)]
        · rw [hp'A, hp'B, hp'C]; unfold cross
          change (-R - -R) * ((1 / 2 * (-R + -R) + t * (4 * R - -R)) - 4 * R) -
            (-R - 4 * R) * ((1 / 2 * (-R + 4 * R) + t * -(-R - -R)) - -R) > 0
          nlinarith [hR2, mul_pos hR2 ht0, mul_pos hR2 (show 0 < 1 / 4 - t by linarith)]
      · exact absurd (Or.inr (Or.inr ⟨rfl, rfl⟩)) hnot_cw
      · exact absurd (Or.inl ⟨rfl, rfl⟩) hnot_cw
      · exact absurd rfl hne_uv
      · refine ⟨1 / 4, by norm_num, fun t ht0 ht1 => (mem_triOpen_iff hABC_pos _).mpr ⟨?_, ?_, ?_⟩⟩
        · rw [hp'A, hp'B, hp'C]; unfold cross
          change (4 * R - -R) * ((1 / 2 * (-R + 4 * R) + t * (-R - 4 * R)) - -R) -
            (-R - -R) * ((1 / 2 * (4 * R + -R) + t * -(4 * R - -R)) - -R) > 0
          nlinarith [hR2, mul_pos hR2 ht0, mul_pos hR2 (show 0 < 1 / 4 - t by linarith)]
        · rw [hp'B, hp'C]; unfold cross
          change (-R - 4 * R) * ((1 / 2 * (-R + 4 * R) + t * (-R - 4 * R)) - -R) -
            (4 * R - -R) * ((1 / 2 * (4 * R + -R) + t * -(4 * R - -R)) - 4 * R) > 0
          nlinarith [hR2, mul_pos hR2 ht0, mul_pos hR2 (show 0 < 1 / 4 - t by linarith)]
        · rw [hp'A, hp'B, hp'C]; unfold cross
          change (-R - -R) * ((1 / 2 * (-R + 4 * R) + t * (-R - 4 * R)) - 4 * R) -
            (-R - 4 * R) * ((1 / 2 * (4 * R + -R) + t * -(4 * R - -R)) - -R) > 0
          nlinarith [hR2, mul_pos hR2 ht0, mul_pos hR2 (show 0 < 1 / 4 - t by linarith)]
      · refine ⟨1 / 4, by norm_num, fun t ht0 ht1 => (mem_triOpen_iff hABC_pos _).mpr ⟨?_, ?_, ?_⟩⟩
        · rw [hp'A, hp'B, hp'C]; unfold cross
          change (4 * R - -R) * ((1 / 2 * (4 * R + -R) + t * (-R - -R)) - -R) -
            (-R - -R) * ((1 / 2 * (-R + -R) + t * -(-R - 4 * R)) - -R) > 0
          nlinarith [hR2, mul_pos hR2 ht0, mul_pos hR2 (show 0 < 1 / 4 - t by linarith)]
        · rw [hp'A, hp'B, hp'C]; unfold cross
          change (-R - 4 * R) * ((1 / 2 * (4 * R + -R) + t * (-R - -R)) - -R) -
            (4 * R - -R) * ((1 / 2 * (-R + -R) + t * -(-R - 4 * R)) - 4 * R) > 0
          nlinarith [hR2, mul_pos hR2 ht0, mul_pos hR2 (show 0 < 1 / 4 - t by linarith)]
        · rw [hp'A, hp'C]; unfold cross
          change (-R - -R) * ((1 / 2 * (4 * R + -R) + t * (-R - -R)) - 4 * R) -
            (-R - 4 * R) * ((1 / 2 * (-R + -R) + t * -(-R - 4 * R)) - -R) > 0
          nlinarith [hR2, mul_pos hR2 ht0, mul_pos hR2 (show 0 < 1 / 4 - t by linarith)]
      · exact absurd (Or.inr (Or.inl ⟨rfl, rfl⟩)) hnot_cw
      · exact absurd rfl hne_uv
  obtain ⟨w, hwpos, hwt⟩ := exists_left_triangle hp'_inj hE_good hE_max huv
    (exists_left_clear hp'_inj hE_good hABC_pos hAB_E hBC_E hCA_E huv hinto)
  exact ⟨w, ⟨hwpos, hwt⟩, fun w' ⟨hw'pos, hw't⟩ =>
    exists_left_triangle_unique hp'_inj hE_good hw't hwt hw'pos hwpos⟩
private lemma outer_sector_data {m : ℕ} {p' : Fin (m + 3) → E2}
    {E : Finset (Finset (Fin (m + 3)))} {v : Fin (m + 3)}
    (hp'_inj : Function.Injective p') (hE_good : IsGood p' E)
    (houter_notmem : outerTri m ∉ emptyTris p' E)
    (hleft : ∀ u₁ u₂ : Fin (m + 3), ({u₁, u₂} : Finset (Fin (m + 3))) ∈ E →
      ¬ ((u₁ = vB m ∧ u₂ = vA m) ∨ (u₁ = vC m ∧ u₂ = vB m) ∨ (u₁ = vA m ∧ u₂ = vC m)) →
      ∃! w : Fin (m + 3), 0 < cross (p' u₁) (p' u₂) (p' w) ∧
        ({u₁, u₂, w} : Finset (Fin (m + 3))) ∈ emptyTris p' E)
    {d : ℕ} (hd_pos : 0 < d) (cyc : Fin d → Fin (m + 3))
    (hcycN : ∀ k : Fin d, cyc k ∈ Finset.univ.filter fun u => ({v, u} : Finset (Fin (m + 3))) ∈ E)
    (hd_eq : d = (Finset.univ.filter fun u => ({v, u} : Finset (Fin (m + 3))) ∈ E).card)
    (hcyc_mono : StrictMono (fun k : Fin d => Complex.arg (toC (p' (cyc k) - p' v))))
    (hcyc_inj : Function.Injective cyc)
    (hcyc_surj : ∀ u ∈ Finset.univ.filter fun u => ({v, u} : Finset (Fin (m + 3))) ∈ E,
      ∃ k : Fin d, cyc k = u)
    (hcyc_ne : ∀ k : Fin d, cyc k ≠ v)
    (hsucc_tri : ∀ k : Fin d,
      ¬ ((v = vB m ∧ cyc k = vA m) ∨ (v = vC m ∧ cyc k = vB m) ∨ (v = vA m ∧ cyc k = vC m)) →
      0 < cross (p' v) (p' (cyc k)) (p' (cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩)) ∧
      ({v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩} : Finset (Fin (m + 3))) ∈ emptyTris p' E)
    (hT'_mem_iff : ∀ t : Finset (Fin (m + 3)), (t ∈ emptyTris p' E ∧ v ∈ t) ↔
      ∃ k : Fin d, ¬ ((v = vB m ∧ cyc k = vA m) ∨ (v = vC m ∧ cyc k = vB m) ∨ (v = vA m ∧ cyc k = vC m)) ∧
        t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩})
    (u₀ u₁ : Fin (m + 3)) (α₀ α₁ : ℝ)
    (hu₀N : u₀ ∈ Finset.univ.filter fun u => ({v, u} : Finset (Fin (m + 3))) ∈ E)
    (hu₁N : u₁ ∈ Finset.univ.filter fun u => ({v, u} : Finset (Fin (m + 3))) ∈ E)
    (hu₀₁ : u₀ ≠ u₁)
    (houter_eq : outerTri m = {v, u₁, u₀})
    (hcw_iff : ∀ k : Fin d,
      ((v = vB m ∧ cyc k = vA m) ∨ (v = vC m ∧ cyc k = vB m) ∨ (v = vA m ∧ cyc k = vC m)) ↔ cyc k = u₁)
    (hθu₀ : Complex.arg (toC (p' u₀ - p' v)) = α₀)
    (hθu₁ : Complex.arg (toC (p' u₁ - p' v)) = α₁)
    (hbetween : ∀ u ∈ Finset.univ.filter fun u => ({v, u} : Finset (Fin (m + 3))) ∈ E,
      u ≠ u₀ → u ≠ u₁ → α₀ < Complex.arg (toC (p' u - p' v)) ∧ Complex.arg (toC (p' u - p' v)) < α₁) :
    IsInteriorVertex (insert (outerTri m) (emptyTris p' E)) v ∧
    ∑ t ∈ (emptyTris p' E).filter (fun t => v ∈ t), triAngleAt p' t v = α₁ - α₀ := by
  classical
  let m' : ℕ := m + 3
  let A : Fin m' := ⟨m, by omega⟩
  let B : Fin m' := ⟨m + 1, by omega⟩
  let C : Fin m' := ⟨m + 2, by omega⟩
  let outer : Finset (Fin m') := outerTri m
  let T' : Finset (Finset (Fin m')) := emptyTris p' E
  let N : Finset (Fin m') := Finset.univ.filter fun u => ({v, u} : Finset (Fin m')) ∈ E
  let θ : Fin m' → ℝ := fun u => Complex.arg (toC (p' u - p' v))
  have hT'_card : ∀ t ∈ T', t.card = 3 := fun t ht => (mem_emptyTris_iff.mp ht).1
  have hα_lt : α₀ < α₁ := by
    obtain ⟨k₀, hk₀⟩ := hcyc_surj u₀ hu₀N
    have hnot_cw0 : ¬ ((v = B ∧ cyc k₀ = A) ∨ (v = C ∧ cyc k₀ = B) ∨ (v = A ∧ cyc k₀ = C)) := by
      rw [hcw_iff, hk₀]; exact hu₀₁
    obtain ⟨w, ⟨_, hwt⟩, _⟩ := hleft v u₀ (Finset.mem_filter.mp hu₀N).2 (hk₀ ▸ hnot_cw0)
    have hw_not_outer : w ≠ u₀ ∧ w ≠ u₁ := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [h] at hwt
        have hc := hT'_card {v, u₀, u₀} hwt
        have hle : ({v, u₀, u₀} : Finset (Fin m')).card ≤ 2 := by
          have : ({v, u₀, u₀} : Finset (Fin m')) = {v, u₀} := by ext z; simp
          rw [this]; exact Finset.card_le_two
        omega
      · rw [h] at hwt
        have : ({v, u₀, u₁} : Finset (Fin m')) = outerTri m :=
          (congrArg (insert v) (Finset.pair_comm u₀ u₁)).trans houter_eq.symm
        exact houter_notmem (this ▸ hwt)
    obtain ⟨_, a, b, c, heq, hab, hbc, hca, _, _⟩ := mem_emptyTris_iff.mp hwt
    have hwN : w ∈ N := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hv_in : v ∈ ({a, b, c} : Finset (Fin m')) := heq ▸ by simp
      have hw_in : w ∈ ({a, b, c} : Finset (Fin m')) := heq ▸ by simp
      have hvw_ne : v ≠ w := fun h => by
        rw [← h] at hwt; have hc := hT'_card {v, u₀, v} hwt
        have : ({v, u₀, v} : Finset (Fin m')) = {v, u₀} := by ext z; simp; tauto
        rw [this] at hc; linarith [Finset.card_le_two (a := v) (b := u₀)]
      exact edge_mem_of_tri_eq hab hbc hca hv_in hw_in hvw_ne
    have ⟨h1, h2⟩ := hbetween w hwN hw_not_outer.1 hw_not_outer.2
    linarith
  have hcyc0 : cyc ⟨0, hd_pos⟩ = u₀ := by
    obtain ⟨k₀, hk₀⟩ := hcyc_surj u₀ hu₀N
    have hk₀0 : k₀ = ⟨0, hd_pos⟩ := by
      by_contra hne
      have hlt : (⟨0, hd_pos⟩ : Fin d) < k₀ := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
      have hθlt : θ (cyc ⟨0, hd_pos⟩) < α₀ := hθu₀ ▸ hk₀ ▸ hcyc_mono hlt
      have hne0 : cyc ⟨0, hd_pos⟩ ≠ u₀ := fun h => hne (hcyc_inj (hk₀.trans h.symm))
      by_cases hne1 : cyc ⟨0, hd_pos⟩ = u₁
      · linarith [hne1 ▸ hθu₁]
      · linarith [(hbetween (cyc ⟨0, hd_pos⟩) (hcycN _) hne0 hne1).1]
    exact hk₀0 ▸ hk₀
  have hcyclast : cyc ⟨d - 1, by omega⟩ = u₁ := by
    obtain ⟨k₁, hk₁⟩ := hcyc_surj u₁ hu₁N
    have hk₁last : k₁ = ⟨d - 1, by omega⟩ := by
      by_contra hne
      have hlt : k₁ < ⟨d - 1, by omega⟩ := by
        change k₁.val < d - 1
        have : k₁.val ≠ d - 1 := fun h => hne (Fin.ext h)
        have := k₁.isLt; omega
      have hθlt : α₁ < θ (cyc ⟨d - 1, by omega⟩) := hθu₁ ▸ hk₁ ▸ hcyc_mono hlt
      have hne1 : cyc ⟨d - 1, by omega⟩ ≠ u₁ := fun h => hne (hcyc_inj (hk₁.trans h.symm))
      by_cases hne0 : cyc ⟨d - 1, by omega⟩ = u₀
      · linarith [hne0 ▸ hθu₀]
      · linarith [(hbetween (cyc ⟨d - 1, by omega⟩) (hcycN _) hne0 hne1).2]
    exact hk₁last ▸ hk₁
  have hd_ge3 : 3 ≤ d := by
    have hnot_cw0 : ¬ ((v = B ∧ cyc ⟨0, hd_pos⟩ = A) ∨ (v = C ∧ cyc ⟨0, hd_pos⟩ = B) ∨ (v = A ∧ cyc ⟨0, hd_pos⟩ = C)) := by
      rw [hcw_iff, hcyc0]; exact hu₀₁
    obtain ⟨w, ⟨_, hwt⟩, _⟩ := hleft v u₀ (Finset.mem_filter.mp hu₀N).2 (hcyc0 ▸ hnot_cw0)
    have hw_not0 : w ≠ u₀ := fun h => by
      rw [h] at hwt; have hc := hT'_card {v, u₀, u₀} hwt
      have : ({v, u₀, u₀} : Finset (Fin m')) = {v, u₀} := by ext z; simp
      rw [this] at hc; linarith [Finset.card_le_two (a := v) (b := u₀)]
    have hw_not1 : w ≠ u₁ := fun h => by
      rw [h] at hwt
      have : ({v, u₀, u₁} : Finset (Fin m')) = outerTri m :=
        (congrArg (insert v) (Finset.pair_comm u₀ u₁)).trans houter_eq.symm
      exact houter_notmem (this ▸ hwt)
    obtain ⟨_, a, b, c, heq, hab, hbc, hca, _, _⟩ := mem_emptyTris_iff.mp hwt
    have hwN : w ∈ N := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hv_in : v ∈ ({a, b, c} : Finset (Fin m')) := heq ▸ by simp
      have hw_in : w ∈ ({a, b, c} : Finset (Fin m')) := heq ▸ by simp
      have hvw_ne : v ≠ w := fun h => by
        rw [← h] at hwt; have hc := hT'_card {v, u₀, v} hwt
        have : ({v, u₀, v} : Finset (Fin m')) = {v, u₀} := by ext z; simp; tauto
        rw [this] at hc; linarith [Finset.card_le_two (a := v) (b := u₀)]
      exact edge_mem_of_tri_eq hab hbc hca hv_in hw_in hvw_ne
    have hsub : ({u₀, u₁, w} : Finset (Fin m')) ⊆ N := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    have hcard3 : ({u₀, u₁, w} : Finset (Fin m')).card = 3 :=
      Finset.card_eq_three.mpr ⟨u₀, u₁, w, hu₀₁, hw_not0.symm, hw_not1.symm, rfl⟩
    rw [hd_eq]
    calc 3 = ({u₀, u₁, w} : Finset (Fin m')).card := hcard3.symm
      _ ≤ N.card := Finset.card_le_card hsub
  have hcw_k : ∀ k : Fin d,
      ((v = B ∧ cyc k = A) ∨ (v = C ∧ cyc k = B) ∨ (v = A ∧ cyc k = C)) ↔ k.val = d - 1 := by
    intro k
    rw [hcw_iff, ← hcyclast]
    exact ⟨fun h => congrArg Fin.val (hcyc_inj h), fun h => by rw [show k = ⟨d - 1, by omega⟩ from Fin.ext h]⟩
  have hlast_outer : ({v, cyc ⟨d - 1, by omega⟩, cyc ⟨((d - 1) + 1) % d, Nat.mod_lt _ hd_pos⟩} : Finset (Fin m')) = outerTri m := by
    have hmod0 : ((d - 1) + 1) % d = 0 := by rw [show d - 1 + 1 = d by omega, Nat.mod_self]
    simp only [hmod0, hcyclast, hcyc0, houter_eq]
  have hlink : ∀ t : Finset (Fin m'), (t ∈ insert (outerTri m) (emptyTris p' E) ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩} := by
    intro t
    constructor
    · rintro ⟨ht, hvt⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact ⟨⟨d - 1, by omega⟩, hlast_outer.symm⟩
      · obtain ⟨k, _, rfl⟩ := (hT'_mem_iff t).mp ⟨ht', hvt⟩
        exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      by_cases hk : k.val = d - 1
      · have hkeq : k = ⟨d - 1, by omega⟩ := Fin.ext hk
        rw [hkeq, hlast_outer]
        exact ⟨Finset.mem_insert_self _ _, by rw [houter_eq]; simp⟩
      · have hnot_cw : ¬ ((v = B ∧ cyc k = A) ∨ (v = C ∧ cyc k = B) ∨ (v = A ∧ cyc k = C)) :=
          fun h => hk ((hcw_k k).mp h)
        exact ⟨Finset.mem_insert_of_mem (hsucc_tri k hnot_cw).2, by simp⟩
  let ftri : ℕ → Finset (Fin m') := fun k =>
    if hk : k < d - 1 then {v, cyc ⟨k, by omega⟩, cyc ⟨k + 1, by omega⟩} else ∅
  have hftri_inj : Set.InjOn ftri (Finset.range (d - 1) : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < d - 1 := Finset.mem_range.mp hi
    have hj' : j < d - 1 := Finset.mem_range.mp hj
    simp only [ftri, dif_pos hi', dif_pos hj'] at hij
    by_contra hne
    have h1 : cyc ⟨i, by omega⟩ ∈ ({v, cyc ⟨j, by omega⟩, cyc ⟨j + 1, by omega⟩} : Finset (Fin m')) :=
      hij ▸ by simp
    have h2 : cyc ⟨i + 1, by omega⟩ ∈ ({v, cyc ⟨j, by omega⟩, cyc ⟨j + 1, by omega⟩} : Finset (Fin m')) :=
      hij ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h | h | h
    · exact hcyc_ne _ h
    · exact hne (congrArg Fin.val (hcyc_inj h))
    · have hij1 : i = j + 1 := congrArg Fin.val (hcyc_inj h)
      rcases h2 with h' | h' | h'
      · exact hcyc_ne _ h'
      · have hval := congrArg Fin.val (hcyc_inj h'); dsimp at hval; omega
      · have hval := congrArg Fin.val (hcyc_inj h'); dsimp at hval; omega
  have hfilt_eq : (emptyTris p' E).filter (fun t => v ∈ t) = (Finset.range (d - 1)).image ftri := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, hT'_mem_iff]
    constructor
    · rintro ⟨k, hnot_cw, rfl⟩
      have hk_lt : k.val < d - 1 := by
        have hne : k.val ≠ d - 1 := fun h => hnot_cw ((hcw_k k).mpr h)
        have := k.isLt; omega
      refine ⟨k.val, hk_lt, ?_⟩
      simp only [ftri, dif_pos hk_lt]
      have hmod : (k.val + 1) % d = k.val + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
    · rintro ⟨k, hk, rfl⟩
      simp only [ftri, dif_pos hk]
      have hnot_cw : ¬ ((v = B ∧ cyc ⟨k, by omega⟩ = A) ∨ (v = C ∧ cyc ⟨k, by omega⟩ = B) ∨
          (v = A ∧ cyc ⟨k, by omega⟩ = C)) := fun h => by
        have := (hcw_k ⟨k, by omega⟩).mp h; dsimp at this; omega
      refine ⟨⟨k, by omega⟩, hnot_cw, ?_⟩
      have hmod : (k + 1) % d = k + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
  have hang_sum : ∑ t ∈ (emptyTris p' E).filter (fun t => v ∈ t), triAngleAt p' t v = α₁ - α₀ := by
    rw [hfilt_eq, Finset.sum_image hftri_inj]
    have hcongr : ∑ k ∈ Finset.range (d - 1), triAngleAt p' (ftri k) v =
        ∑ k ∈ Finset.range (d - 1),
          (if hk : k + 1 < d then ccwAngleDiff (θ (cyc ⟨k, by omega⟩)) (θ (cyc ⟨k + 1, hk⟩)) else 0) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have hklt : k < d - 1 := Finset.mem_range.mp hk
      have hk1 : k + 1 < d := by omega
      simp only [ftri, dif_pos hklt, dif_pos hk1]
      have hnot_cw : ¬ ((v = B ∧ cyc ⟨k, by omega⟩ = A) ∨ (v = C ∧ cyc ⟨k, by omega⟩ = B) ∨
          (v = A ∧ cyc ⟨k, by omega⟩ = C)) := fun h => by
        have := (hcw_k ⟨k, by omega⟩).mp h; dsimp at this; omega
      have hpos := (hsucc_tri ⟨k, by omega⟩ hnot_cw).1
      have hmod : (k + 1) % d = k + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod] at hpos
      have h1 := ccwAngleDiff_eq_angle
        (sub_ne_zero.mpr fun h => hcyc_ne ⟨k, by omega⟩ (hp'_inj h))
        (sub_ne_zero.mpr fun h => hcyc_ne ⟨k + 1, by omega⟩ (hp'_inj h))
        (by rw [← cross_shift]; exact hpos)
      have hne_kk' : cyc ⟨k, by omega⟩ ≠ cyc ⟨k + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val (hcyc_inj h); dsimp at this; omega
      rw [triAngleAt_eq p' (hcyc_ne _) (hcyc_ne _) hne_kk', h1.1]
    rw [hcongr, sum_ccwAngleDiff_path hd_pos (fun k => θ (cyc k)) hcyc_mono, hcyclast, hcyc0]
    dsimp only [θ]
    rw [hθu₁, hθu₀]
  exact ⟨⟨d, hd_ge3, cyc, hcyc_inj, hcyc_ne, hlink⟩, hang_sum⟩

private lemma bet_angle_A {m : ℕ} {p : Fin m → E2} {R : ℝ} {p' : Fin (m + 3) → E2}
    (hR_pos : 0 < R)
    (hp'_ext : ∀ v : Fin m, p' (Fin.castLE (Nat.le_add_right m 3) v) = p v)
    (hp'A : p' (vA m) = WithLp.toLp 2 ![-R, -R])
    (hp'B : p' (vB m) = WithLp.toLp 2 ![4 * R, -R])
    (hp'C : p' (vC m) = WithLp.toLp 2 ![-R, 4 * R])
    (hABC_pos : 0 < cross (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hmem_triOpen_ABC : ∀ v : Fin m, p v ∈ triOpen (p' (vA m)) (p' (vB m)) (p' (vC m)))
    {u : Fin (m + 3)} (huA : u ≠ vA m) (huB : u ≠ vB m) (huC : u ≠ vC m) :
    (0 : ℝ) < Complex.arg (toC (p' u - p' (vA m))) ∧
      Complex.arg (toC (p' u - p' (vA m))) < Real.pi / 2 := by
  have hult : u.val < m := by
    have hlt := u.isLt
    by_contra hge
    have : u.val = m ∨ u.val = m + 1 ∨ u.val = m + 2 := by omega
    rcases this with h | h | h
    · exact huA (Fin.ext h)
    · exact huB (Fin.ext h)
    · exact huC (Fin.ext h)
  have hu_in : p' u ∈ triOpen (p' (vA m)) (p' (vB m)) (p' (vC m)) := by
    have : u = Fin.castLE (Nat.le_add_right m 3) ⟨u.val, hult⟩ := Fin.ext rfl
    rw [this, hp'_ext]; exact hmem_triOpen_ABC _
  have h3 := (mem_triOpen_iff hABC_pos (p' u)).mp hu_in
  have hx_pos : 0 < (toC (p' u - p' (vA m))).re := by
    change 0 < p' u 0 - p' (vA m) 0
    have hca := h3.2.2; rw [hp'C, hp'A] at hca; unfold cross at hca
    change (-R - -R) * (p' u 1 - 4 * R) - (-R - 4 * R) * (p' u 0 - -R) > 0 at hca
    rw [hp'A]; change 0 < p' u 0 - -R; nlinarith
  have hy_pos : 0 < (toC (p' u - p' (vA m))).im := by
    change 0 < p' u 1 - p' (vA m) 1
    have hab := h3.1; rw [hp'A, hp'B] at hab; unfold cross at hab
    change (4 * R - -R) * (p' u 1 - -R) - (-R - -R) * (p' u 0 - -R) > 0 at hab
    rw [hp'A]; change 0 < p' u 1 - -R; nlinarith
  exact ⟨arg_pos_of_im_pos hy_pos,
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx_pos) |> abs_lt.mp).2⟩

private lemma bet_angle_B {m : ℕ} {p : Fin m → E2} {R : ℝ} {p' : Fin (m + 3) → E2}
    (hR_pos : 0 < R)
    (hp'_ext : ∀ v : Fin m, p' (Fin.castLE (Nat.le_add_right m 3) v) = p v)
    (hp'A : p' (vA m) = WithLp.toLp 2 ![-R, -R])
    (hp'B : p' (vB m) = WithLp.toLp 2 ![4 * R, -R])
    (hp'C : p' (vC m) = WithLp.toLp 2 ![-R, 4 * R])
    (hABC_pos : 0 < cross (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hmem_triOpen_ABC : ∀ v : Fin m, p v ∈ triOpen (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hp'_inj : Function.Injective p')
    {u : Fin (m + 3)} (huB : u ≠ vB m) (huC : u ≠ vC m) (huA : u ≠ vA m) :
    3 * Real.pi / 4 < Complex.arg (toC (p' u - p' (vB m))) ∧
      Complex.arg (toC (p' u - p' (vB m))) < Real.pi := by
  have hθC : Complex.arg (toC (p' (vC m) - p' (vB m))) = 3 * Real.pi / 4 := by
    rw [hp'B, hp'C]
    have hsub : (WithLp.toLp 2 ![-R, 4 * R] : E2) - WithLp.toLp 2 ![4 * R, -R] =
        WithLp.toLp 2 ![-(5 * R), 5 * R] :=
      e2_ext (by change -R - 4 * R = -(5 * R); ring) (by change 4 * R - -R = 5 * R; ring)
    rw [hsub]; exact arg_neg_one_one (by linarith)
  have hult : u.val < m := by
    have hlt := u.isLt
    by_contra hge
    have : u.val = m ∨ u.val = m + 1 ∨ u.val = m + 2 := by omega
    rcases this with h | h | h
    · exact huA (Fin.ext h)
    · exact huB (Fin.ext h)
    · exact huC (Fin.ext h)
  have hu_in : p' u ∈ triOpen (p' (vA m)) (p' (vB m)) (p' (vC m)) := by
    have : u = Fin.castLE (Nat.le_add_right m 3) ⟨u.val, hult⟩ := Fin.ext rfl
    rw [this, hp'_ext]; exact hmem_triOpen_ABC _
  have h3 := (mem_triOpen_iff hABC_pos (p' u)).mp hu_in
  have hne_u : p' u - p' (vB m) ≠ 0 := sub_ne_zero.mpr fun h => huB (hp'_inj h)
  have hne_C : p' (vC m) - p' (vB m) ≠ 0 := sub_ne_zero.mpr fun h => (vB_ne_vC m).symm (hp'_inj h)
  have hy_pos : 0 < (toC (p' u - p' (vB m))).im := by
    change 0 < p' u 1 - p' (vB m) 1
    have hab := h3.1; rw [hp'A, hp'B] at hab; unfold cross at hab
    change (4 * R - -R) * (p' u 1 - -R) - (-R - -R) * (p' u 0 - -R) > 0 at hab
    rw [hp'B]; change 0 < p' u 1 - -R; nlinarith
  have hlt_pi : Complex.arg (toC (p' u - p' (vB m))) < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi _) fun heq => ?_
    have him0 := (Complex.arg_eq_pi_iff.mp heq).2
    linarith
  have hpos_cu : 0 < cross 0 (p' (vC m) - p' (vB m)) (p' u - p' (vB m)) := by
    rw [← cross_shift]; exact h3.2.1
  have hsin : 0 < Real.sin (Complex.arg (toC (p' u - p' (vB m))) - 3 * Real.pi / 4) := by
    rw [cross_zero_eq_sin_arg, hθC] at hpos_cu
    nlinarith [mul_pos (norm_pos_iff.mpr hne_C) (norm_pos_iff.mpr hne_u)]
  have hgt : 3 * Real.pi / 4 < Complex.arg (toC (p' u - p' (vB m))) := by
    have h0 : 0 < Complex.arg (toC (p' u - p' (vB m))) := arg_pos_of_im_pos hy_pos
    by_contra hle
    have hle' : Complex.arg (toC (p' u - p' (vB m))) ≤ 3 * Real.pi / 4 := le_of_not_gt hle
    have hsub : Real.sin (Complex.arg (toC (p' u - p' (vB m))) - 3 * Real.pi / 4) =
        -Real.sin (3 * Real.pi / 4 - Complex.arg (toC (p' u - p' (vB m)))) := by
      rw [← Real.sin_neg]; congr 1; ring
    have hnn : 0 ≤ Real.sin (3 * Real.pi / 4 - Complex.arg (toC (p' u - p' (vB m)))) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    linarith
  exact ⟨hgt, hlt_pi⟩

private lemma bet_angle_C {m : ℕ} {p : Fin m → E2} {R : ℝ} {p' : Fin (m + 3) → E2}
    (hR_pos : 0 < R)
    (hp'_ext : ∀ v : Fin m, p' (Fin.castLE (Nat.le_add_right m 3) v) = p v)
    (hp'A : p' (vA m) = WithLp.toLp 2 ![-R, -R])
    (hp'B : p' (vB m) = WithLp.toLp 2 ![4 * R, -R])
    (hp'C : p' (vC m) = WithLp.toLp 2 ![-R, 4 * R])
    (hABC_pos : 0 < cross (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hmem_triOpen_ABC : ∀ v : Fin m, p v ∈ triOpen (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hp'_inj : Function.Injective p')
    {u : Fin (m + 3)} (huC : u ≠ vC m) (huA : u ≠ vA m) (huB : u ≠ vB m) :
    -(Real.pi / 2) < Complex.arg (toC (p' u - p' (vC m))) ∧
      Complex.arg (toC (p' u - p' (vC m))) < -(Real.pi / 4) := by
  have hθB : Complex.arg (toC (p' (vB m) - p' (vC m))) = -(Real.pi / 4) := by
    rw [hp'C, hp'B]
    have hsub : (WithLp.toLp 2 ![4 * R, -R] : E2) - WithLp.toLp 2 ![-R, 4 * R] =
        WithLp.toLp 2 ![5 * R, -(5 * R)] :=
      e2_ext (by change 4 * R - -R = 5 * R; ring) (by change -R - 4 * R = -(5 * R); ring)
    rw [hsub]; exact arg_one_neg_one (by linarith)
  have hult : u.val < m := by
    have hlt := u.isLt
    by_contra hge
    have : u.val = m ∨ u.val = m + 1 ∨ u.val = m + 2 := by omega
    rcases this with h | h | h
    · exact huA (Fin.ext h)
    · exact huB (Fin.ext h)
    · exact huC (Fin.ext h)
  have hu_in : p' u ∈ triOpen (p' (vA m)) (p' (vB m)) (p' (vC m)) := by
    have : u = Fin.castLE (Nat.le_add_right m 3) ⟨u.val, hult⟩ := Fin.ext rfl
    rw [this, hp'_ext]; exact hmem_triOpen_ABC _
  have h3 := (mem_triOpen_iff hABC_pos (p' u)).mp hu_in
  have hne_u : p' u - p' (vC m) ≠ 0 := sub_ne_zero.mpr fun h => huC (hp'_inj h)
  have hne_B : p' (vB m) - p' (vC m) ≠ 0 := sub_ne_zero.mpr fun h => vB_ne_vC m (hp'_inj h)
  have hx_pos : 0 < (toC (p' u - p' (vC m))).re := by
    change 0 < p' u 0 - p' (vC m) 0
    have hca := h3.2.2; rw [hp'C, hp'A] at hca; unfold cross at hca
    change (-R - -R) * (p' u 1 - 4 * R) - (-R - 4 * R) * (p' u 0 - -R) > 0 at hca
    rw [hp'C]; change 0 < p' u 0 - -R; nlinarith
  have hgt : -(Real.pi / 2) < Complex.arg (toC (p' u - p' (vC m))) :=
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx_pos) |> abs_lt.mp).1
  have hlt_pi2 : Complex.arg (toC (p' u - p' (vC m))) < Real.pi / 2 :=
    (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx_pos) |> abs_lt.mp).2
  have hpos_ub : 0 < cross 0 (p' u - p' (vC m)) (p' (vB m) - p' (vC m)) := by
    rw [← cross_shift, cross_swap23, cross_swap12, neg_neg]; exact h3.2.1
  have hsin : 0 < Real.sin (-(Real.pi / 4) - Complex.arg (toC (p' u - p' (vC m)))) := by
    rw [cross_zero_eq_sin_arg, hθB] at hpos_ub
    nlinarith [mul_pos (norm_pos_iff.mpr hne_u) (norm_pos_iff.mpr hne_B)]
  have hlt : Complex.arg (toC (p' u - p' (vC m))) < -(Real.pi / 4) := by
    by_contra hge
    have hge' : -(Real.pi / 4) ≤ Complex.arg (toC (p' u - p' (vC m))) := le_of_not_gt hge
    have hsub : Real.sin (-(Real.pi / 4) - Complex.arg (toC (p' u - p' (vC m)))) =
        -Real.sin (Complex.arg (toC (p' u - p' (vC m))) + Real.pi / 4) := by
      rw [← Real.sin_neg]; congr 1; ring
    have hnn : 0 ≤ Real.sin (Complex.arg (toC (p' u - p' (vC m))) + Real.pi / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    linarith
  exact ⟨hgt, hlt⟩

private lemma inner_vert_data {m : ℕ} {p' : Fin (m + 3) → E2}
    {E : Finset (Finset (Fin (m + 3)))} {v : Fin (m + 3)}
    (hp'_inj : Function.Injective p') (hv : v.val < m)
    {d : ℕ} (hd_pos : 0 < d) (cyc : Fin d → Fin (m + 3))
    (hcyc_mono : StrictMono (fun k : Fin d => Complex.arg (toC (p' (cyc k) - p' v))))
    (hcyc_inj : Function.Injective cyc)
    (hcyc_ne : ∀ k : Fin d, cyc k ≠ v)
    (hsucc_tri : ∀ k : Fin d,
      ¬ ((v = vB m ∧ cyc k = vA m) ∨ (v = vC m ∧ cyc k = vB m) ∨ (v = vA m ∧ cyc k = vC m)) →
      0 < cross (p' v) (p' (cyc k)) (p' (cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩)) ∧
      ({v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩} : Finset (Fin (m + 3))) ∈ emptyTris p' E)
    (hT'_mem_iff : ∀ t : Finset (Fin (m + 3)), (t ∈ emptyTris p' E ∧ v ∈ t) ↔
      ∃ k : Fin d, ¬ ((v = vB m ∧ cyc k = vA m) ∨ (v = vC m ∧ cyc k = vB m) ∨ (v = vA m ∧ cyc k = vC m)) ∧
        t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩}) :
    IsInteriorVertex (insert (outerTri m) (emptyTris p' E)) v ∧
    (∑ t ∈ (emptyTris p' E).filter (fun t => v ∈ t), triAngleAt p' t v =
      if v = vA m then Real.pi / 2 else if v = vB m then Real.pi / 4 else if v = vC m then Real.pi / 4
      else 2 * Real.pi) ∧
    (v.val < m → ∃ u : Fin (m + 3),
      (oneSkeleton (insert (outerTri m) (emptyTris p' E))).Adj v u ∧ p' u 0 < p' v 0) ∧
    (v.val < m → ∃ V : Set E2, IsOpen V ∧ p' v ∈ V ∧
      V ⊆ Set.range (affineMap (T := emptyTris p' E) p')) := by
  classical
  let θ : Fin (m + 3) → ℝ := fun u => Complex.arg (toC (p' u - p' v))
  have hnot_all : ∀ k : Fin d,
      ¬ ((v = vB m ∧ cyc k = vA m) ∨ (v = vC m ∧ cyc k = vB m) ∨ (v = vA m ∧ cyc k = vC m)) := by
    intro k h; rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (dsimp [vA, vB, vC] at hv; omega)
  have hnot_outer : v ∉ outerTri m := by
    simp only [outerTri, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
      (have := congrArg Fin.val h; dsimp [vA, vB, vC] at this; omega)
  have hne_A : v ≠ vA m := fun h => by have := congrArg Fin.val h; dsimp [vA] at this; omega
  have hne_B : v ≠ vB m := fun h => by have := congrArg Fin.val h; dsimp [vB] at this; omega
  have hne_C : v ≠ vC m := fun h => by have := congrArg Fin.val h; dsimp [vC] at this; omega
  have hang_k : ∀ k : Fin d,
      ccwAngleDiff (θ (cyc k)) (θ (cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩)) =
        triAngleAt p' {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩} v ∧
      ccwAngleDiff (θ (cyc k)) (θ (cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩)) < Real.pi := by
    intro k
    let k' : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩
    have hpos := (hsucc_tri k (hnot_all k)).1
    have h1 := ccwAngleDiff_eq_angle
      (sub_ne_zero.mpr fun h => hcyc_ne k (hp'_inj h))
      (sub_ne_zero.mpr fun h => hcyc_ne k' (hp'_inj h))
      (by rw [← cross_shift]; exact hpos)
    have hne_kk' : cyc k ≠ cyc k' := fun h => by
      have : cross (p' v) (p' (cyc k)) (p' (cyc k')) = 0 := by rw [h, cross_self_right]
      linarith
    have htri_a := triAngleAt_eq p' (hcyc_ne k) (hcyc_ne k') hne_kk'
    exact ⟨h1.1.trans htri_a.symm, h1.2.2⟩
  have hd_ge3 : 3 ≤ d := by
    have hsum := sum_ccwAngleDiff_cycle hd_pos (fun k => θ (cyc k)) hcyc_mono
    have hlt : ∑ k : Fin d, ccwAngleDiff (θ (cyc k)) (θ (cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩)) <
        ∑ _k : Fin d, Real.pi :=
      Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd_pos⟩⟩) fun k _ => (hang_k k).2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    rw [hsum] at hlt
    have h2lt : (2 : ℝ) < (d : ℝ) := by nlinarith [Real.pi_pos]
    have h2lt' : 2 < d := by exact_mod_cast h2lt
    omega
  have hlink : ∀ t : Finset (Fin (m + 3)), (t ∈ insert (outerTri m) (emptyTris p' E) ∧ v ∈ t) ↔
      ∃ k : Fin d, t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩} := by
    intro t
    have hmem_ins : (t ∈ insert (outerTri m) (emptyTris p' E) ∧ v ∈ t) ↔ (t ∈ emptyTris p' E ∧ v ∈ t) := by
      constructor
      · rintro ⟨ht, hvt⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · exact absurd hvt hnot_outer
        · exact ⟨ht', hvt⟩
      · rintro ⟨ht', hvt⟩; exact ⟨Finset.mem_insert_of_mem ht', hvt⟩
    rw [hmem_ins, hT'_mem_iff]
    constructor
    · rintro ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, hnot_all k, rfl⟩
  let ftri : Fin d → Finset (Fin (m + 3)) := fun k => {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩}
  have hftri_inj : Function.Injective ftri := by
    intro i j hij
    by_contra hne
    have hi_in : cyc i ∈ ftri j := hij ▸ by simp [ftri]
    have hi'_in : cyc ⟨(i.val + 1) % d, Nat.mod_lt _ hd_pos⟩ ∈ ftri j := hij ▸ by simp [ftri]
    simp only [ftri, Finset.mem_insert, Finset.mem_singleton] at hi_in hi'_in
    have hi_eq : i = ⟨(j.val + 1) % d, Nat.mod_lt _ hd_pos⟩ := by
      rcases hi_in with h1 | h2 | h3
      · exact absurd h1 (hcyc_ne i)
      · exact absurd (hcyc_inj h2) hne
      · exact hcyc_inj h3
    have hi'_eq : ⟨(i.val + 1) % d, Nat.mod_lt _ hd_pos⟩ = j := by
      rcases hi'_in with h1 | h2 | h3
      · exact absurd h1 (hcyc_ne _)
      · exact hcyc_inj h2
      · exact absurd (hcyc_inj h3) (by
          intro heq; have h1 := congrArg Fin.val hi_eq; have h2 := congrArg Fin.val heq
          dsimp at h1 h2
          rw [← h1] at h2
          by_cases hi1 : i.val + 1 < d
          · rw [Nat.mod_eq_of_lt hi1] at h2; omega
          · have : i.val + 1 = d := by omega
            rw [this, Nat.mod_self] at h2; omega)
    have h1 := congrArg Fin.val hi_eq
    have h2 := congrArg Fin.val hi'_eq
    dsimp at h1 h2
    have hmod : (j.val + 2) % d = j.val % d := by
      calc (j.val + 2) % d = ((j.val + 1) + 1) % d := by ring_nf
        _ = (((j.val + 1) % d) + 1) % d := by simp [Nat.add_mod]
        _ = (i.val + 1) % d := by rw [← h1]
        _ = j.val := h2
        _ = j.val % d := (Nat.mod_eq_of_lt j.isLt).symm
    have hjlt := j.isLt
    by_cases hj2 : j.val + 2 < d
    · rw [Nat.mod_eq_of_lt hj2, Nat.mod_eq_of_lt hjlt] at hmod; omega
    · have hsub : (j.val + 2) % d = j.val + 2 - d := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hsub, Nat.mod_eq_of_lt hjlt] at hmod; omega
  have hfilt_eq : (emptyTris p' E).filter (fun t => v ∈ t) = Finset.univ.image ftri := by
    ext t; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, hT'_mem_iff]
    constructor
    · rintro ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩; exact ⟨k, hnot_all k, rfl⟩
  have hang_sum : ∑ t ∈ (emptyTris p' E).filter (fun t => v ∈ t), triAngleAt p' t v = 2 * Real.pi := by
    rw [hfilt_eq, Finset.sum_image (fun a _ b _ h => hftri_inj h)]
    have hcongr : ∑ k : Fin d, triAngleAt p' (ftri k) v =
        ∑ k : Fin d, ccwAngleDiff (θ (cyc k)) (θ (cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩)) :=
      Finset.sum_congr rfl fun k _ => (hang_k k).1.symm
    rw [hcongr, sum_ccwAngleDiff_cycle hd_pos (fun k => θ (cyc k)) hcyc_mono]
  have hsmall_x : ∃ u : Fin (m + 3), (oneSkeleton (insert (outerTri m) (emptyTris p' E))).Adj v u ∧ p' u 0 < p' v 0 := by
    by_contra hnone; push Not at hnone
    have hall_ge : ∀ k : Fin d, p' v 0 ≤ p' (cyc k) 0 := by
      intro k
      apply hnone (cyc k)
      refine ⟨(hcyc_ne k).symm, ftri k, (hlink (ftri k)).mpr ⟨k, rfl⟩ |>.1, by simp [ftri], by simp [ftri]⟩
    have hθ_range : ∀ k : Fin d, -(Real.pi / 2) ≤ θ (cyc k) ∧ θ (cyc k) ≤ Real.pi / 2 := by
      intro k
      have hre : 0 ≤ (toC (p' (cyc k) - p' v)).re := by
        change 0 ≤ p' (cyc k) 0 - p' v 0; linarith [hall_ge k]
      exact Complex.abs_arg_le_pi_div_two_iff.mpr hre |> abs_le.mp
    let klast : Fin d := ⟨d - 1, by omega⟩
    have hmod0 : (klast.val + 1) % d = 0 := by
      dsimp [klast]; rw [show d - 1 + 1 = d by omega, Nat.mod_self]
    have hgap := (hang_k klast).2
    have hlt_neg : ¬ θ (cyc klast) < θ (cyc ⟨(klast.val + 1) % d, Nat.mod_lt _ hd_pos⟩) := by
      simp only [hmod0]
      exact not_lt.mpr (hcyc_mono (show (⟨0, hd_pos⟩ : Fin d) < klast by change 0 < d - 1; omega)).le
    unfold ccwAngleDiff at hgap
    rw [if_neg hlt_neg] at hgap
    simp only [hmod0] at hgap
    linarith [(hθ_range ⟨0, hd_pos⟩).1, (hθ_range klast).2]
  have hnbhd : ∃ V : Set E2, IsOpen V ∧ p' v ∈ V ∧
      V ⊆ Set.range (affineMap (T := emptyTris p' E) p') := by
    let V : Set E2 := ⋂ k : Fin d,
      {z : E2 | 0 < cross (p' (cyc k)) (p' (cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩)) z}
    refine ⟨V, isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (cross_continuous_third _ _), ?_, ?_⟩
    · simp only [V, Set.mem_iInter, Set.mem_ofPred_eq]
      intro k
      rw [← cross_cyclic]; exact (hsucc_tri k (hnot_all k)).1
    · intro z hzV
      by_cases hzv : z = p' v
      · subst hzv
        have h0 := hsucc_tri ⟨0, hd_pos⟩ (hnot_all ⟨0, hd_pos⟩)
        exact triClosed_subset_range_affineMap h0.2 h0.1
          ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩
      · have hne_z : z - p' v ≠ 0 := sub_ne_zero.mpr hzv
        let θz : ℝ := Complex.arg (toC (z - p' v))
        let S : Finset (Fin d) := Finset.univ.filter fun k => θ (cyc k) ≤ θz
        let k : Fin d := if hS : S.Nonempty then S.max' hS else ⟨d - 1, by omega⟩
        let k1 : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩
        have htri := hsucc_tri k (hnot_all k)
        have hcr_outer : 0 < cross (p' (cyc k)) (p' (cyc k1)) z := Set.mem_iInter.mp hzV k
        have hne_u : p' (cyc k) - p' v ≠ 0 := sub_ne_zero.mpr fun h => hcyc_ne k (hp'_inj h)
        have hne_w : p' (cyc k1) - p' v ≠ 0 := sub_ne_zero.mpr fun h => hcyc_ne k1 (hp'_inj h)
        have htwo : 0 ≤ cross (p' v) (p' (cyc k)) z ∧ 0 ≤ cross (p' (cyc k1)) (p' v) z := by
          by_cases heq1 : θ (cyc k) = θz
          · have hray := same_ray_of_arg_eq hne_u hne_z heq1
            let c : ℝ := ‖z - p' v‖ / ‖p' (cyc k) - p' v‖
            have hc_pos : 0 < c := div_pos (norm_pos_iff.mpr hne_z) (norm_pos_iff.mpr hne_u)
            have hz_eq : z = p' v + c • (p' (cyc k) - p' v) := by
              change z = p' v + (‖z - p' v‖ / ‖p' (cyc k) - p' v‖) • (p' (cyc k) - p' v); rw [← hray]; abel
            have h1 : cross (p' v) (p' (cyc k)) z = 0 := by
              rw [hz_eq]; unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
            have h2 : cross (p' (cyc k1)) (p' v) z = c * cross (p' v) (p' (cyc k)) (p' (cyc k1)) := by
              rw [hz_eq]; unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
            exact ⟨h1.ge, by rw [h2]; exact (mul_pos hc_pos htri.1).le⟩
          · by_cases heq2 : θ (cyc k1) = θz
            · have hray := same_ray_of_arg_eq hne_w hne_z heq2
              let c : ℝ := ‖z - p' v‖ / ‖p' (cyc k1) - p' v‖
              have hc_pos : 0 < c := div_pos (norm_pos_iff.mpr hne_z) (norm_pos_iff.mpr hne_w)
              have hz_eq : z = p' v + c • (p' (cyc k1) - p' v) := by
                change z = p' v + (‖z - p' v‖ / ‖p' (cyc k1) - p' v‖) • (p' (cyc k1) - p' v); rw [← hray]; abel
              have h1 : cross (p' v) (p' (cyc k)) z = c * cross (p' v) (p' (cyc k)) (p' (cyc k1)) := by
                rw [hz_eq]; unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
              have h2 : cross (p' (cyc k1)) (p' v) z = 0 := by
                rw [hz_eq]; unfold cross; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
              exact ⟨by rw [h1]; exact (mul_pos hc_pos htri.1).le, h2.ge⟩
            · have hbet : (θ (cyc k) < θ (cyc k1) ∧ θ (cyc k) < θz ∧ θz < θ (cyc k1)) ∨
                  (θ (cyc k1) < θ (cyc k) ∧ (θ (cyc k) < θz ∨ θz < θ (cyc k1))) := by
                by_cases hS : S.Nonempty
                · have hk_eq : k = S.max' hS := dif_pos hS
                  have hkS : k ∈ S := hk_eq.symm ▸ Finset.max'_mem S hS
                  have hk_le : θ (cyc k) ≤ θz := (Finset.mem_filter.mp hkS).2
                  have hk_lt : θ (cyc k) < θz := lt_of_le_of_ne hk_le heq1
                  by_cases hlast : k.val + 1 < d
                  · left
                    have hk1_val : k1.val = k.val + 1 := Nat.mod_eq_of_lt hlast
                    have hkk1 : k < k1 := by change k.val < k1.val; omega
                    have hk1_notS : k1 ∉ S := fun hm => not_lt_of_ge (hk_eq ▸ Finset.le_max' S k1 hm) hkk1
                    have hk1_gt : θz < θ (cyc k1) := lt_of_not_ge fun hle =>
                      hk1_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
                    exact ⟨hcyc_mono hkk1, hk_lt, hk1_gt⟩
                  · right
                    have hk1_eq : k1 = ⟨0, hd_pos⟩ := Fin.ext (by dsimp [k1]; rw [show k.val + 1 = d by have := k.isLt; omega, Nat.mod_self])
                    have hk_pos : (⟨0, hd_pos⟩ : Fin d) < k := by change 0 < k.val; have := k.isLt; omega
                    exact ⟨hk1_eq ▸ hcyc_mono hk_pos, Or.inl hk_lt⟩
                · right
                  have hk_eq : k = ⟨d - 1, by omega⟩ := dif_neg hS
                  have hk1_eq : k1 = ⟨0, hd_pos⟩ := Fin.ext (by dsimp [k1]; rw [hk_eq]; dsimp; rw [show d - 1 + 1 = d by omega, Nat.mod_self])
                  have hk_pos : k1 < k := by rw [hk_eq, hk1_eq]; change 0 < d - 1; omega
                  have hk1_notS : k1 ∉ S := fun hm => hS ⟨k1, hm⟩
                  have hk1_gt : θz < θ (cyc k1) := lt_of_not_ge fun hle =>
                    hk1_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
                  exact ⟨hcyc_mono hk_pos, Or.inr hk1_gt⟩
              have ⟨hc1, hc2⟩ := cross_pos_of_between_arg hne_u hne_w hne_z
                (by rw [← cross_shift]; exact htri.1) hbet
              rw [← cross_shift] at hc1 hc2
              exact ⟨hc1.le, by rw [cross_cyclic]; exact hc2.le⟩
        exact triClosed_subset_range_affineMap htri.2 htri.1
          ((mem_triClosed_iff htri.1 z).mpr ⟨htwo.1, hcr_outer.le, htwo.2⟩)
  refine ⟨⟨d, hd_ge3, cyc, hcyc_inj, hcyc_ne, hlink⟩, ?_, fun _ => hsmall_x, fun _ => hnbhd⟩
  rw [if_neg hne_A, if_neg hne_B, if_neg hne_C]
  exact hang_sum

private lemma vert_data_of_maximal {m : ℕ} {p : Fin m → E2} {R : ℝ}
    {p' : Fin (m + 3) → E2} {E : Finset (Finset (Fin (m + 3)))}
    (hR_pos : 0 < R)
    (hp'_ext : ∀ v : Fin m, p' (Fin.castLE (Nat.le_add_right m 3) v) = p v)
    (hp'A : p' (vA m) = WithLp.toLp 2 ![-R, -R])
    (hp'B : p' (vB m) = WithLp.toLp 2 ![4 * R, -R])
    (hp'C : p' (vC m) = WithLp.toLp 2 ![-R, 4 * R])
    (hABC_pos : 0 < cross (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hmem_triOpen_ABC : ∀ v : Fin m, p v ∈ triOpen (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hp'_inj : Function.Injective p')
    (hE_good : IsGood p' E)
    (hE_max : ∀ E' : Finset (Finset (Fin (m + 3))), E ⊆ E' → IsGood p' E' → E' = E)
    (hAB_E : ({vA m, vB m} : Finset (Fin (m + 3))) ∈ E)
    (hBC_E : ({vB m, vC m} : Finset (Fin (m + 3))) ∈ E)
    (hCA_E : ({vC m, vA m} : Finset (Fin (m + 3))) ∈ E)
    (houter_notmem : outerTri m ∉ emptyTris p' E)
    (hleft : ∀ u v : Fin (m + 3), ({u, v} : Finset (Fin (m + 3))) ∈ E →
      ¬ ((u = vB m ∧ v = vA m) ∨ (u = vC m ∧ v = vB m) ∨ (u = vA m ∧ v = vC m)) →
      ∃! w : Fin (m + 3), 0 < cross (p' u) (p' v) (p' w) ∧
        ({u, v, w} : Finset (Fin (m + 3))) ∈ emptyTris p' E) :
    ∀ v : Fin (m + 3),
      IsInteriorVertex (insert (outerTri m) (emptyTris p' E)) v ∧
      (∑ t ∈ (emptyTris p' E).filter (fun t => v ∈ t), triAngleAt p' t v =
        if v = vA m then Real.pi / 2 else if v = vB m then Real.pi / 4 else if v = vC m then Real.pi / 4
        else 2 * Real.pi) ∧
      (v.val < m → ∃ u : Fin (m + 3),
        (oneSkeleton (insert (outerTri m) (emptyTris p' E))).Adj v u ∧ p' u 0 < p' v 0) ∧
      (v.val < m → ∃ V : Set E2, IsOpen V ∧ p' v ∈ V ∧
        V ⊆ Set.range (affineMap (T := emptyTris p' E) p')) := by
  classical
  let m' : ℕ := m + 3
  have hm : m ≤ m' := Nat.le_add_right m 3
  let A : Fin m' := ⟨m, by omega⟩
  let B : Fin m' := ⟨m + 1, by omega⟩
  let C : Fin m' := ⟨m + 2, by omega⟩
  let outer : Finset (Fin m') := outerTri m
  have hAB_ne : A ≠ B := vA_ne_vB m
  have hBC_ne : B ≠ C := vB_ne_vC m
  have hCA_ne : C ≠ A := vC_ne_vA m
  let T' : Finset (Finset (Fin m')) := emptyTris p' E
  intro v
  let N : Finset (Fin m') := Finset.univ.filter fun u => ({v, u} : Finset (Fin m')) ∈ E
  have hv_notN : v ∉ N := fun h => pair_ne_of_mem hE_good.1 (Finset.mem_filter.mp h).2 rfl
  have hN_ne : N.Nonempty := by
    by_cases hv : v.val < m
    · obtain ⟨u, hu⟩ := exists_incident_edge_of_maximal hp'_inj hE_good hE_max v hv
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    · have hlt := v.isLt
      have : v.val = m ∨ v.val = m + 1 ∨ v.val = m + 2 := by omega
      rcases this with h | h | h
      · dsimp only [N]; rw [show v = A from Fin.ext h]; exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB_E⟩⟩
      · dsimp only [N]; rw [show v = B from Fin.ext h]; exact ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBC_E⟩⟩
      · dsimp only [N]; rw [show v = C from Fin.ext h]; exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCA_E⟩⟩
  let θ : Fin m' → ℝ := fun u => Complex.arg (toC (p' u - p' v))
  have hθ_inj : Set.InjOn θ (N : Set (Fin m')) := by
    intro u₁ hu₁ u₂ hu₂ harg
    have h1E : ({v, u₁} : Finset (Fin m')) ∈ E := (Finset.mem_filter.mp hu₁).2
    have h2E : ({v, u₂} : Finset (Fin m')) ∈ E := (Finset.mem_filter.mp hu₂).2
    have hne1 : p' u₁ - p' v ≠ 0 := sub_ne_zero.mpr fun h => pair_ne_of_mem hE_good.1 h1E (hp'_inj h).symm
    have hne2 : p' u₂ - p' v ≠ 0 := sub_ne_zero.mpr fun h => pair_ne_of_mem hE_good.1 h2E (hp'_inj h).symm
    have hray := same_ray_of_arg_eq hne1 hne2 harg
    by_contra hne
    have hc_ne : ‖p' u₂ - p' v‖ / ‖p' u₁ - p' v‖ ≠ 1 := by
      intro hc1
      rw [hc1, one_smul] at hray
      exact hne (hp'_inj (sub_left_inj.mp hray)).symm
    have hc_pos : 0 < ‖p' u₂ - p' v‖ / ‖p' u₁ - p' v‖ :=
      div_pos (norm_pos_iff.mpr hne2) (norm_pos_iff.mpr hne1)
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · have hin : p' u₂ ∈ openSeg (p' v) (p' u₁) := by
        let c : ℝ := ‖p' u₂ - p' v‖ / ‖p' u₁ - p' v‖
        refine ⟨c, hc_pos, hlt, ?_⟩
        have hstep : p' u₂ = p' v + c • (p' u₁ - p' v) := by
          dsimp only [c]; rw [← hray]; abel
        rw [hstep]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
      exact hE_good.2.1 v u₁ h1E u₂ (pair_ne_of_mem hE_good.1 h2E).symm (Ne.symm hne) hin
    · have hinv0 : 0 < ‖p' u₁ - p' v‖ / ‖p' u₂ - p' v‖ :=
        div_pos (norm_pos_iff.mpr hne1) (norm_pos_iff.mpr hne2)
      have hinv1 : ‖p' u₁ - p' v‖ / ‖p' u₂ - p' v‖ < 1 := by
        rw [div_lt_one (norm_pos_iff.mpr hne2)]
        exact (one_lt_div (norm_pos_iff.mpr hne1)).mp hgt
      have hin : p' u₁ ∈ openSeg (p' v) (p' u₂) := by
        let c : ℝ := ‖p' u₁ - p' v‖ / ‖p' u₂ - p' v‖
        refine ⟨c, hinv0, hinv1, ?_⟩
        have hray' : p' u₁ - p' v = c • (p' u₂ - p' v) :=
          same_ray_of_arg_eq hne2 hne1 harg.symm
        have hstep : p' u₁ = p' v + c • (p' u₂ - p' v) := by
          rw [← hray']; abel
        rw [hstep]; apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring)
      exact hE_good.2.1 v u₂ h2E u₁ (pair_ne_of_mem hE_good.1 h1E).symm hne hin
  -- Sort `N` by increasing `θ` using `orderEmbOfFin`.
  let d : ℕ := N.card
  have hd_pos : 0 < d := Finset.card_pos.mpr hN_ne
  let Sθ : Finset ℝ := N.image θ
  have hSθ_card : Sθ.card = d := Finset.card_image_of_injOn hθ_inj
  let emb : Fin d ↪o ℝ := Sθ.orderEmbOfFin hSθ_card
  have hchoose : ∀ k : Fin d, ∃ u ∈ N, θ u = emb k := fun k =>
    Finset.mem_image.mp (Sθ.orderEmbOfFin_mem hSθ_card k)
  choose cyc hcycN hcycθ using hchoose
  have hcyc_mono : StrictMono (fun k : Fin d => θ (cyc k)) := by
    intro i j hij; dsimp only; rw [hcycθ i, hcycθ j]; exact emb.strictMono hij
  have hcyc_inj : Function.Injective cyc := by
    intro i j hij
    have : emb i = emb j := by rw [← hcycθ i, ← hcycθ j, hij]
    exact emb.injective this
  have hcyc_surj : ∀ u ∈ N, ∃ k : Fin d, cyc k = u := by
    intro u hu
    have hmem : θ u ∈ Sθ := Finset.mem_image_of_mem θ hu
    have hrange : θ u ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hmem
    obtain ⟨k, hk⟩ := hrange
    exact ⟨k, hθ_inj (hcycN k) hu ((hcycθ k).trans hk)⟩
  have hcyc_ne : ∀ k : Fin d, cyc k ≠ v := fun k h => hv_notN (h ▸ hcycN k)
  -- Key CCW successor lemma: for any non-outer-CW directed edge `(v, cyc k)`, its left triangle
  -- has third vertex `cyc ((k + 1) % d)`!
  have hsucc_tri : ∀ k : Fin d,
      ¬ ((v = B ∧ cyc k = A) ∨ (v = C ∧ cyc k = B) ∨ (v = A ∧ cyc k = C)) →
      0 < cross (p' v) (p' (cyc k)) (p' (cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩)) ∧
      ({v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩} : Finset (Fin m')) ∈ T' := by
    intro k hnot_cw
    have hkE : ({v, cyc k} : Finset (Fin m')) ∈ E := (Finset.mem_filter.mp (hcycN k)).2
    obtain ⟨w, ⟨hwpos, hwt⟩, _⟩ := hleft v (cyc k) hkE hnot_cw
    obtain ⟨_, a, b, c, heq, hab, hbc, hca, hpos_abc, hemp⟩ := mem_emptyTris_iff.mp hwt
    have hwN : w ∈ N := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hv_in : v ∈ ({a, b, c} : Finset (Fin m')) := heq ▸ by simp
      have hw_in : w ∈ ({a, b, c} : Finset (Fin m')) := heq ▸ by simp
      have hvw_ne : v ≠ w := fun h => by have := hwpos; rw [h, cross_self_mid] at this; linarith
      exact edge_mem_of_tri_eq hab hbc hca hv_in hw_in hvw_ne
    obtain ⟨j, rfl⟩ := hcyc_surj w hwN
    let k' : Fin d := ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩
    have hjk' : j = k' := by
      by_contra hne
      have hkj : k ≠ j := fun h => by have := hwpos; rw [h, cross_self_right] at this; linarith
      have hkk' : k ≠ k' := by
        intro h
        have hval := congrArg Fin.val h
        dsimp [k'] at hval
        have hd1 : d = 1 := by
          by_cases hk1 : k.val + 1 < d
          · rw [Nat.mod_eq_of_lt hk1] at hval; omega
          · have : k.val + 1 = d := by omega
            rw [this, Nat.mod_self] at hval; omega
        have : k = j := Fin.ext (by omega)
        exact hkj this
      have hbet : (θ (cyc k) < θ (cyc j) ∧ θ (cyc k) < θ (cyc k') ∧ θ (cyc k') < θ (cyc j)) ∨
          (θ (cyc j) < θ (cyc k) ∧ (θ (cyc k) < θ (cyc k') ∨ θ (cyc k') < θ (cyc j))) := by
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · left
          have hk'val : k'.val = k.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hk'ltj : k' < j := by
            change k'.val < j.val
            have hne_val : j.val ≠ k'.val := fun h => hne (Fin.ext h)
            omega
          exact ⟨hcyc_mono hlt, hcyc_mono (show k < k' by change k.val < k'.val; omega),
            hcyc_mono hk'ltj⟩
        · right
          refine ⟨hcyc_mono hgt, ?_⟩
          by_cases hk1 : k.val + 1 < d
          · left
            have hk'val : k'.val = k.val + 1 := Nat.mod_eq_of_lt hk1
            exact hcyc_mono (show k < k' by change k.val < k'.val; omega)
          · right
            have hk'val : k'.val = 0 := by
              have : k.val + 1 = d := by omega
              dsimp [k']; rw [this, Nat.mod_self]
            have hne_val : j.val ≠ 0 := fun h => hne (Fin.ext (h.trans hk'val.symm))
            exact hcyc_mono (show k' < j by change k'.val < j.val; omega)
      have hne_u : p' (cyc k) - p' v ≠ 0 := sub_ne_zero.mpr fun h => hcyc_ne k (hp'_inj h)
      have hne_w : p' (cyc j) - p' v ≠ 0 := sub_ne_zero.mpr fun h => hcyc_ne j (hp'_inj h)
      have hne_k' : p' (cyc k') - p' v ≠ 0 := sub_ne_zero.mpr fun h => hcyc_ne k' (hp'_inj h)
      have ⟨hc1, hc2⟩ := cross_pos_of_between_arg hne_u hne_w hne_k'
        (by rw [← cross_shift]; exact hwpos) hbet
      rw [← cross_shift] at hc1 hc2
      obtain ⟨q, hq1, hq2⟩ := openSeg_enters_sector_triOpen hwpos hc1 hc2
      have htri_eq : triOpen (p' a) (p' b) (p' c) = triOpen (p' v) (p' (cyc k)) (p' (cyc j)) := by
        have ha' : a ∈ ({v, cyc k, cyc j} : Finset (Fin m')) := heq ▸ by simp
        have hb' : b ∈ ({v, cyc k, cyc j} : Finset (Fin m')) := heq ▸ by simp
        have hc' : c ∈ ({v, cyc k, cyc j} : Finset (Fin m')) := heq ▸ by simp
        have hab' : a ≠ b := pair_ne_of_mem hE_good.1 hab
        have hbc' : b ≠ c := pair_ne_of_mem hE_good.1 hbc
        have hca' : c ≠ a := pair_ne_of_mem hE_good.1 hca
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb' hc'
        rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl
        all_goals first
          | exact absurd rfl hab' | exact absurd rfl hbc' | exact absurd rfl hca'
          | rfl | exact triOpen_perm_swap23 _ _ _ | exact triOpen_perm_cyclic _ _ _
          | exact (triOpen_perm_cyclic _ _ _).symm
          | (rw [triOpen_perm_cyclic]; exact triOpen_perm_swap23 _ _ _)
          | (rw [triOpen_perm_swap23]; exact triOpen_perm_cyclic _ _ _)
      exact Set.disjoint_left.mp
        (emptyTri_triOpen_disjoint_closedSeg hp'_inj hE_good hab hbc hca hpos_abc
          (fun z hz => hemp z (heq.symm ▸ hz))
          (Finset.mem_filter.mp (hcycN k')).2)
        (openSeg_subset_closedSeg _ _ hq1) (htri_eq ▸ hq2)
    change 0 < cross (p' v) (p' (cyc k)) (p' (cyc k')) ∧ ({v, cyc k, cyc k'} : Finset (Fin m')) ∈ T'
    rw [← hjk']
    exact ⟨hwpos, hwt⟩
  -- Notice: we will clean up `hpos_abc` by keeping it in `obtain`!
  -- Now split into 4 cases: `v = A`, `v = B`, `v = C`, or `v.val < m`!
  have hnot_cw_of_lt : v.val < m → ∀ k : Fin d,
      ¬ ((v = B ∧ cyc k = A) ∨ (v = C ∧ cyc k = B) ∨ (v = A ∧ cyc k = C)) := by
    intro hv k h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (dsimp [A, B, C] at hv; omega)
  -- Every `t ∈ T'` with `v ∈ t` is `{v, cyc k, cyc ((k + 1) % d)}` for a unique `k`!
  have hT'_mem_iff : ∀ t : Finset (Fin m'), (t ∈ T' ∧ v ∈ t) ↔
      ∃ k : Fin d, ¬ ((v = B ∧ cyc k = A) ∨ (v = C ∧ cyc k = B) ∨ (v = A ∧ cyc k = C)) ∧
        t = {v, cyc k, cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩} := by
    intro t
    constructor
    · rintro ⟨htT', hvt⟩
      obtain ⟨_, a, b, c, heq, hab, hbc, hca, hpos_abc, _⟩ := mem_emptyTris_iff.mp htT'
      have hvt' : v ∈ ({a, b, c} : Finset (Fin m')) := heq ▸ hvt
      have hrot : ∃ u₁ u₂ : Fin m', t = {v, u₁, u₂} ∧ ({v, u₁} : Finset (Fin m')) ∈ E ∧
          0 < cross (p' v) (p' u₁) (p' u₂) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvt'
        rcases hvt' with rfl | rfl | rfl
        · exact ⟨b, c, heq, hab, hpos_abc⟩
        · exact ⟨c, a, by rw [heq]; ext z; simp; tauto, hbc, by rw [← cross_cyclic]; exact hpos_abc⟩
        · exact ⟨a, b, by rw [heq]; ext z; simp; tauto, hca, by rw [cross_cyclic]; exact hpos_abc⟩
      obtain ⟨u₁, u₂, hteq, hvu₁E, hpos_t⟩ := hrot
      obtain ⟨k, rfl⟩ := hcyc_surj u₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu₁E⟩)
      have hnot_cw : ¬ ((v = B ∧ cyc k = A) ∨ (v = C ∧ cyc k = B) ∨ (v = A ∧ cyc k = C)) := by
        -- Every vertex `u₂` lies in `triClosed A B C`, so `cross` with any outer CW edge is `≤ 0`!
        have hu₂_cl : p' u₂ ∈ triClosed (p' A) (p' B) (p' C) := by
          by_cases hlt : u₂.val < m
          · have : u₂ = Fin.castLE hm ⟨u₂.val, hlt⟩ := Fin.ext rfl
            rw [this, hp'_ext]; exact triOpen_subset_triClosed _ _ _ (hmem_triOpen_ABC _)
          · have hlt' := u₂.isLt; dsimp [m'] at hlt'
            have : u₂.val = m ∨ u₂.val = m + 1 ∨ u₂.val = m + 2 := by omega
            rcases this with h | h | h
            · rw [show u₂ = A from Fin.ext h]; exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩
            · rw [show u₂ = B from Fin.ext h]; exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩
            · rw [show u₂ = C from Fin.ext h]; exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩
        have h3 := (mem_triClosed_iff hABC_pos (p' u₂)).mp hu₂_cl
        rintro (⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩)
        · rw [hk, cross_swap12] at hpos_t; linarith
        · rw [hk, cross_swap12] at hpos_t; linarith
        · rw [hk, cross_swap12] at hpos_t; linarith
      have ⟨hpos_succ, ht_succ⟩ := hsucc_tri k hnot_cw
      have hu₂_eq : u₂ = cyc ⟨(k.val + 1) % d, Nat.mod_lt _ hd_pos⟩ :=
        exists_left_triangle_unique hp'_inj hE_good (hteq ▸ htT') ht_succ hpos_t hpos_succ
      exact ⟨k, hnot_cw, hteq.trans (by rw [hu₂_eq])⟩
    · rintro ⟨k, hnot_cw, rfl⟩
      exact ⟨(hsucc_tri k hnot_cw).2, by simp⟩
  -- Prove the three conclusions for `v.val < m` vs `v = A, B, C`!
  by_cases hv : v.val < m
  · exact inner_vert_data hp'_inj hv hd_pos cyc hcyc_mono hcyc_inj hcyc_ne hsucc_tri hT'_mem_iff
  · -- Outer vertex `v ∈ {A, B, C}`!
    have hv_out : v = A ∨ v = B ∨ v = C := by
      have hlt := v.isLt
      have : v.val = m ∨ v.val = m + 1 ∨ v.val = m + 2 := by omega
      rcases this with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    have houter_case := fun u₀ u₁ α₀ α₁ hu₀N hu₁N hu₀₁ houter_eq hcw_iff hθu₀ hθu₁ hbetween =>
      outer_sector_data hp'_inj hE_good houter_notmem hleft hd_pos cyc hcycN rfl hcyc_mono hcyc_inj
        hcyc_surj hcyc_ne hsucc_tri hT'_mem_iff u₀ u₁ α₀ α₁ hu₀N hu₁N hu₀₁ houter_eq hcw_iff
        hθu₀ hθu₁ hbetween
    rcases hv_out with rfl | rfl | rfl
    · -- `v = A`: `u₀ = B` (`θ = 0`), `u₁ = C` (`θ = π / 2`).
      have hθB : θ B = 0 := by
        dsimp [θ]; rw [hp'A, hp'B]
        exact arg_of_eq_zero (show 4 * R - -R ≥ 0 by linarith) (show -R - -R = 0 by ring)
      have hθC : θ C = Real.pi / 2 := by
        dsimp [θ]; rw [hp'A, hp'C]
        exact arg_of_eq_pi_div_two (show -R - -R = 0 by ring) (show 4 * R - -R > 0 by linarith)
      have hbetA : ∀ u ∈ N, u ≠ B → u ≠ C → (0 : ℝ) < θ u ∧ θ u < Real.pi / 2 :=
        fun u huN huB huC =>
          bet_angle_A hR_pos hp'_ext hp'A hp'B hp'C hABC_pos hmem_triOpen_ABC
            (fun h => hv_notN ((show u = A from h) ▸ huN)) huB huC
      have ⟨hint, hsum⟩ := houter_case B C 0 (Real.pi / 2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hAB_E⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.pair_comm C A ▸ hCA_E⟩)
        hBC_ne (congrArg (insert A) (Finset.pair_comm B C))
        (fun k => ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩); exact absurd h hAB_ne; exact absurd h hCA_ne.symm; exact h,
          fun h => Or.inr (Or.inr ⟨rfl, h⟩)⟩) hθB hθC hbetA
      refine ⟨hint, ?_, fun h => absurd h (by dsimp [A]; omega), fun h => absurd h (by dsimp [A]; omega)⟩
      rw [if_pos rfl, hsum]; ring
    · -- `v = B`: `u₀ = C` (`θ = 3π/4`), `u₁ = A` (`θ = π`).
      have hθC : θ C = 3 * Real.pi / 4 := by
        dsimp [θ]; rw [hp'B, hp'C]
        have hsub : (WithLp.toLp 2 ![-R, 4 * R] : E2) - WithLp.toLp 2 ![4 * R, -R] =
            WithLp.toLp 2 ![-(5 * R), 5 * R] :=
          e2_ext (by change -R - 4 * R = -(5 * R); ring) (by change 4 * R - -R = 5 * R; ring)
        rw [hsub]; exact arg_neg_one_one (by linarith)
      have hθA : θ A = Real.pi := by
        dsimp [θ]; rw [hp'B, hp'A]
        exact arg_of_eq_pi (show -R - 4 * R < 0 by linarith) (show -R - -R = 0 by ring)
      have hbetB : ∀ u ∈ N, u ≠ C → u ≠ A → 3 * Real.pi / 4 < θ u ∧ θ u < Real.pi :=
        fun u huN huC huA =>
          bet_angle_B hR_pos hp'_ext hp'A hp'B hp'C hABC_pos hmem_triOpen_ABC hp'_inj
            (fun h => hv_notN ((show u = B from h) ▸ huN)) huC huA
      have ⟨hint, hsum⟩ := houter_case C A (3 * Real.pi / 4) Real.pi
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBC_E⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.pair_comm A B ▸ hAB_E⟩)
        hCA_ne (Finset.insert_comm A B {C})
        (fun k => ⟨by rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩); exact h; exact absurd h hBC_ne; exact absurd h hAB_ne.symm,
          fun h => Or.inl ⟨rfl, h⟩⟩) hθC hθA hbetB
      refine ⟨hint, ?_, fun h => absurd h (by dsimp [B]; omega), fun h => absurd h (by dsimp [B]; omega)⟩
      rw [if_neg (show B ≠ vA m from hAB_ne.symm), if_pos rfl, hsum]; ring
    · -- `v = C`: `u₀ = A` (`θ = -π/2`), `u₁ = B` (`θ = -π/4`).
      have hθA : θ A = -(Real.pi / 2) := by
        dsimp [θ]; rw [hp'C, hp'A]
        exact arg_of_eq_neg_pi_div_two (show -R - -R = 0 by ring) (show -R - 4 * R < 0 by linarith)
      have hθB : θ B = -(Real.pi / 4) := by
        dsimp [θ]; rw [hp'C, hp'B]
        have hsub : (WithLp.toLp 2 ![4 * R, -R] : E2) - WithLp.toLp 2 ![-R, 4 * R] =
            WithLp.toLp 2 ![5 * R, -(5 * R)] :=
          e2_ext (by change 4 * R - -R = 5 * R; ring) (by change -R - 4 * R = -(5 * R); ring)
        rw [hsub]; exact arg_one_neg_one (by linarith)
      have hbetC : ∀ u ∈ N, u ≠ A → u ≠ B → -(Real.pi / 2) < θ u ∧ θ u < -(Real.pi / 4) :=
        fun u huN huA huB =>
          bet_angle_C hR_pos hp'_ext hp'A hp'B hp'C hABC_pos hmem_triOpen_ABC hp'_inj
            (fun h => hv_notN ((show u = C from h) ▸ huN)) huA huB
      have ⟨hint, hsum⟩ := houter_case A B (-(Real.pi / 2)) (-(Real.pi / 4))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCA_E⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.pair_comm B C ▸ hBC_E⟩)
        hAB_ne ((Finset.insert_comm A B {C}).trans ((congrArg (insert B) (Finset.pair_comm A C)).trans (Finset.insert_comm B C {A})))
        (fun k => ⟨by rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩); exact absurd h hBC_ne.symm; exact h; exact absurd h hCA_ne,
          fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩) hθA hθB hbetC
      refine ⟨hint, ?_, fun h => absurd h (by dsimp [C]; omega), fun h => absurd h (by dsimp [C]; omega)⟩
      rw [if_neg (show C ≠ vA m from hCA_ne), if_neg (show C ≠ vB m from hBC_ne.symm), if_pos rfl, hsum]; ring
private lemma range_emptyTris_eq_triClosed {m : ℕ} {p : Fin m → E2}
    {p' : Fin (m + 3) → E2} {E : Finset (Finset (Fin (m + 3)))}
    (hp'_ext : ∀ v : Fin m, p' (Fin.castLE (Nat.le_add_right m 3) v) = p v)
    (hABC_pos : 0 < cross (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hmem_triOpen_ABC : ∀ v : Fin m, p v ∈ triOpen (p' (vA m)) (p' (vB m)) (p' (vC m)))
    (hp'_inj : Function.Injective p')
    (hE_good : IsGood p' E)
    (hAB_E : ({vA m, vB m} : Finset (Fin (m + 3))) ∈ E)
    (hleft : ∀ u v : Fin (m + 3), ({u, v} : Finset (Fin (m + 3))) ∈ E →
      ¬ ((u = vB m ∧ v = vA m) ∨ (u = vC m ∧ v = vB m) ∨ (u = vA m ∧ v = vC m)) →
      ∃! w : Fin (m + 3), 0 < cross (p' u) (p' v) (p' w) ∧
        ({u, v, w} : Finset (Fin (m + 3))) ∈ emptyTris p' E)
    (hvert_nbhd : ∀ v : Fin (m + 3), v.val < m →
      ∃ V : Set E2, IsOpen V ∧ p' v ∈ V ∧ V ⊆ Set.range (affineMap (T := emptyTris p' E) p')) :
    Set.range (affineMap (T := emptyTris p' E) p') = triClosed (p' (vA m)) (p' (vB m)) (p' (vC m)) := by
  classical
  let m' : ℕ := m + 3
  have hm : m ≤ m' := Nat.le_add_right m 3
  let A : Fin m' := vA m
  let B : Fin m' := vB m
  let C : Fin m' := vC m
  let T' : Finset (Finset (Fin m')) := emptyTris p' E
  let U : Set E2 := Set.range (affineMap (T := T') p')
  have hp'_cl : ∀ z : Fin m', p' z ∈ triClosed (p' A) (p' B) (p' C) := by
    intro z
    by_cases hz : z.val < m
    · have : z = Fin.castLE hm ⟨z.val, hz⟩ := Fin.ext rfl
      rw [this, hp'_ext]; exact triOpen_subset_triClosed _ _ _ (hmem_triOpen_ABC _)
    · have hlt := z.isLt; dsimp [m'] at hlt
      have : z.val = m ∨ z.val = m + 1 ∨ z.val = m + 2 := by omega
      rcases this with h | h | h
      · rw [show z = A from Fin.ext h]; exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩
      · rw [show z = B from Fin.ext h]; exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩
      · rw [show z = C from Fin.ext h]; exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩
  have hsub_cl : U ⊆ triClosed (p' A) (p' B) (p' C) := by
    rintro q ⟨x, rfl⟩
    exact (triClosed_convex (p' A) (p' B) (p' C)).sum_mem (fun z _ => x.2.1 z) x.2.2.1
      (fun z _ => hp'_cl z)
  have hU_closed : IsClosed U := by
    let P : Finset (Fin m' × Fin m' × Fin m') :=
      Finset.univ.filter fun t =>
        ({t.1, t.2.1, t.2.2} : Finset (Fin m')) ∈ T' ∧ 0 < cross (p' t.1) (p' t.2.1) (p' t.2.2)
    have hU_eq : U = ⋃ t ∈ P, triClosed (p' t.1) (p' t.2.1) (p' t.2.2) := by
      ext q; constructor
      · rintro ⟨x, rfl⟩
        obtain ⟨t, ht, hsupp⟩ := x.2.2.2
        obtain ⟨_, a, b, c, rfl, hab, hbc, hca, hpos, _⟩ := mem_emptyTris_iff.mp ht
        have hab_ne : a ≠ b := pair_ne_of_mem hE_good.1 hab
        have hbc_ne : b ≠ c := pair_ne_of_mem hE_good.1 hbc
        have hca_ne : c ≠ a := pair_ne_of_mem hE_good.1 hca
        refine Set.mem_iUnion₂.mpr ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hpos⟩, ?_⟩
        have hsum : x.1 a + x.1 b + x.1 c = 1 := by
          have hsub : ∑ z ∈ ({a, b, c} : Finset (Fin m')), x.1 z = ∑ z : Fin m', x.1 z :=
            Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by by_contra hne; exact hz (hsupp z hne)
          calc x.1 a + x.1 b + x.1 c
              = ∑ z ∈ ({a, b, c} : Finset (Fin m')), x.1 z := by
                rw [Finset.sum_insert (by simp [hab_ne, hca_ne.symm]), Finset.sum_insert (by simp [hbc_ne]),
                  Finset.sum_singleton]; ring
            _ = ∑ z : Fin m', x.1 z := hsub
            _ = 1 := x.2.2.1
        have haff : affineMap p' x = x.1 a • p' a + x.1 b • p' b + x.1 c • p' c := by
          unfold affineMap
          have hsub : ∑ z ∈ ({a, b, c} : Finset (Fin m')), x.1 z • p' z = ∑ z : Fin m', x.1 z • p' z :=
            Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
              have : x.1 z = 0 := by by_contra hne; exact hz (hsupp z hne)
              rw [this, zero_smul]
          rw [← hsub, Finset.sum_insert (by simp [hab_ne, hca_ne.symm]),
            Finset.sum_insert (by simp [hbc_ne]), Finset.sum_singleton]; abel
        exact ⟨x.1 a, x.1 b, x.1 c, x.2.1 a, x.2.1 b, x.2.1 c, hsum, haff⟩
      · intro hq
        obtain ⟨⟨a, b, c⟩, hmem, hcl⟩ := Set.mem_iUnion₂.mp hq
        obtain ⟨_, ht, hpos⟩ := Finset.mem_filter.mp hmem
        exact triClosed_subset_range_affineMap ht hpos hcl
    rw [hU_eq]
    exact P.finite_toSet.isClosed_biUnion fun t ht =>
      isClosed_triClosed (Finset.mem_filter.mp ht).2.2
  have hU_open : IsOpen (triOpen (p' A) (p' B) (p' C) ∩ U) := by
    rw [Metric.isOpen_iff]
    rintro q ⟨hq_in, x, rfl⟩
    obtain ⟨t, ht, hsupp⟩ := x.2.2.2
    obtain ⟨_, a, b, c, rfl, hab, hbc, hca, hpos, _⟩ := mem_emptyTris_iff.mp ht
    have hab_ne : a ≠ b := pair_ne_of_mem hE_good.1 hab
    have hbc_ne : b ≠ c := pair_ne_of_mem hE_good.1 hbc
    have hca_ne : c ≠ a := pair_ne_of_mem hE_good.1 hca
    have hsum : x.1 a + x.1 b + x.1 c = 1 := by
      have hsub : ∑ z ∈ ({a, b, c} : Finset (Fin m')), x.1 z = ∑ z : Fin m', x.1 z :=
        Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by by_contra hne; exact hz (hsupp z hne)
      calc x.1 a + x.1 b + x.1 c
          = ∑ z ∈ ({a, b, c} : Finset (Fin m')), x.1 z := by
            rw [Finset.sum_insert (by simp [hab_ne, hca_ne.symm]), Finset.sum_insert (by simp [hbc_ne]),
              Finset.sum_singleton]; ring
        _ = ∑ z : Fin m', x.1 z := hsub
        _ = 1 := x.2.2.1
    have haff : affineMap p' x = x.1 a • p' a + x.1 b • p' b + x.1 c • p' c := by
      unfold affineMap
      have hsub : ∑ z ∈ ({a, b, c} : Finset (Fin m')), x.1 z • p' z = ∑ z : Fin m', x.1 z • p' z :=
        Finset.sum_subset (Finset.subset_univ _) fun z _ hz => by
          have : x.1 z = 0 := by by_contra hne; exact hz (hsupp z hne)
          rw [this, zero_smul]
      rw [← hsub, Finset.sum_insert (by simp [hab_ne, hca_ne.symm]),
        Finset.sum_insert (by simp [hbc_ne]), Finset.sum_singleton]; abel
    suffices hV : ∃ V : Set E2, IsOpen V ∧ affineMap p' x ∈ V ∧ V ⊆ U by
      obtain ⟨V, hVopen, hqV, hVU⟩ := hV
      have hopen : IsOpen (triOpen (p' A) (p' B) (p' C) ∩ V) := (isOpen_triOpen hABC_pos).inter hVopen
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (affineMap p' x) ⟨hq_in, hqV⟩
      exact ⟨ε, hε, hball.trans (Set.inter_subset_inter_right _ hVU)⟩
    have hedge_nbhd : ∀ u v : Fin m', ({u, v} : Finset (Fin m')) ∈ E →
        affineMap p' x ∈ openSeg (p' u) (p' v) → ∃ V : Set E2, IsOpen V ∧ affineMap p' x ∈ V ∧ V ⊆ U := by
      intro u v huv hq_seg
      have hnot_cw : ∀ x₁ y₁ : Fin m', ({x₁, y₁} : Finset (Fin m')) = {u, v} →
          ¬ ((x₁ = B ∧ y₁ = A) ∨ (x₁ = C ∧ y₁ = B) ∨ (x₁ = A ∧ y₁ = C)) := by
        intro x₁ y₁ hxy hcw
        have hseg_eq : closedSeg (p' u) (p' v) = closedSeg (p' x₁) (p' y₁) :=
          seg_eq_of_pair_eq p' (pair_ne_of_mem hE_good.1 huv) hxy.symm
        have h0 := cross_eq_zero_of_mem_closedSeg (hseg_eq ▸ openSeg_subset_closedSeg _ _ hq_seg)
        have h3 := (mem_triOpen_iff hABC_pos (affineMap p' x)).mp hq_in
        rcases hcw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [cross_swap12] at h0; linarith
        · rw [cross_swap12] at h0; linarith
        · rw [cross_swap12] at h0; linarith
      obtain ⟨w₁, ⟨hw₁pos, hw₁t⟩, _⟩ := hleft u v huv (hnot_cw u v rfl)
      obtain ⟨w₂, ⟨hw₂pos, hw₂t⟩, _⟩ := hleft v u (Finset.pair_comm u v ▸ huv) (hnot_cw v u (Finset.pair_comm v u))
      let V : Set E2 := {z : E2 | 0 < cross (p' v) (p' w₁) z ∧ 0 < cross (p' w₁) (p' u) z ∧
          0 < cross (p' u) (p' w₂) z ∧ 0 < cross (p' w₂) (p' v) z}
      refine ⟨V, ((isOpen_lt continuous_const (cross_continuous_third _ _)).inter
        ((isOpen_lt continuous_const (cross_continuous_third _ _)).inter
        ((isOpen_lt continuous_const (cross_continuous_third _ _)).inter
          (isOpen_lt continuous_const (cross_continuous_third _ _))))), ?_, ?_⟩
      · obtain ⟨s, hs0, hs1, hseq⟩ := hq_seg
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hseq, cross_affine2, cross_self_mid, mul_zero, add_zero, ← cross_cyclic]; exact mul_pos (by linarith) hw₁pos
        · rw [hseq, cross_affine2, cross_self_right, mul_zero, zero_add, cross_cyclic]; exact mul_pos hs0 hw₁pos
        · rw [hseq, cross_affine2, cross_self_mid, mul_zero, zero_add, ← cross_cyclic]; exact mul_pos hs0 hw₂pos
        · rw [hseq, cross_affine2, cross_self_right, mul_zero, add_zero, cross_cyclic]; exact mul_pos (by linarith) hw₂pos
      · rintro z ⟨h1, h2, h3, h4⟩
        by_cases hside : 0 ≤ cross (p' u) (p' v) z
        · exact triClosed_subset_range_affineMap hw₁t hw₁pos ((mem_triClosed_iff hw₁pos z).mpr ⟨hside, h1.le, h2.le⟩)
        · push Not at hside
          have hside' : 0 ≤ cross (p' v) (p' u) z := by rw [cross_swap12]; linarith
          exact triClosed_subset_range_affineMap hw₂t hw₂pos ((mem_triClosed_iff hw₂pos z).mpr ⟨hside', h3.le, h4.le⟩)
    have hvert_pt : ∀ v : Fin m', affineMap p' x = p' v → ∃ V : Set E2, IsOpen V ∧ affineMap p' x ∈ V ∧ V ⊆ U := by
      intro v hv
      have hv_lt : v.val < m := by
        by_contra hge
        have hlt := v.isLt; dsimp [m'] at hlt
        have h3 := (mem_triOpen_iff hABC_pos (p' v)).mp (hv ▸ hq_in)
        have : v.val = m ∨ v.val = m + 1 ∨ v.val = m + 2 := by omega
        rcases this with h | h | h
        · rw [show v = A from Fin.ext h] at h3; linarith [cross_self_mid (p' A) (p' B)]
        · rw [show v = B from Fin.ext h] at h3; linarith [cross_self_right (p' A) (p' B)]
        · rw [show v = C from Fin.ext h] at h3; linarith [cross_self_right (p' B) (p' C)]
      rw [hv]; exact hvert_nbhd v hv_lt
    by_cases ha0 : x.1 a = 0
    · by_cases hb0 : x.1 b = 0
      · exact hvert_pt c (by rw [haff, ha0, hb0, show x.1 c = 1 by linarith]; simp)
      · by_cases hc0 : x.1 c = 0
        · exact hvert_pt b (by rw [haff, ha0, hc0, show x.1 b = 1 by linarith]; simp)
        · exact hedge_nbhd b c hbc ⟨x.1 c, lt_of_le_of_ne (x.2.1 c) (Ne.symm hc0),
            by have := lt_of_le_of_ne (x.2.1 b) (Ne.symm hb0); linarith,
            by rw [haff, ha0, zero_smul, zero_add, show 1 - x.1 c = x.1 b by linarith]⟩
    · by_cases hb0 : x.1 b = 0
      · by_cases hc0 : x.1 c = 0
        · exact hvert_pt a (by rw [haff, hb0, hc0, show x.1 a = 1 by linarith]; simp)
        · exact hedge_nbhd c a hca ⟨x.1 a, lt_of_le_of_ne (x.2.1 a) (Ne.symm ha0),
            by have := lt_of_le_of_ne (x.2.1 c) (Ne.symm hc0); linarith,
            by rw [haff, hb0, zero_smul, add_zero, show 1 - x.1 a = x.1 c by linarith]; abel⟩
      · by_cases hc0 : x.1 c = 0
        · exact hedge_nbhd a b hab ⟨x.1 b, lt_of_le_of_ne (x.2.1 b) (Ne.symm hb0),
            by have := lt_of_le_of_ne (x.2.1 a) (Ne.symm ha0); linarith,
            by rw [haff, hc0, zero_smul, add_zero, show 1 - x.1 b = x.1 a by linarith]⟩
        · exact ⟨triOpen (p' a) (p' b) (p' c), isOpen_triOpen hpos,
            ⟨x.1 a, x.1 b, x.1 c, lt_of_le_of_ne (x.2.1 a) (Ne.symm ha0),
              lt_of_le_of_ne (x.2.1 b) (Ne.symm hb0), lt_of_le_of_ne (x.2.1 c) (Ne.symm hc0), hsum, haff⟩,
            (triOpen_subset_triClosed _ _ _).trans (triClosed_subset_range_affineMap ht hpos)⟩
  have hne_inter : (triOpen (p' A) (p' B) (p' C) ∩ U).Nonempty := by
    have hnot_cw : ¬ ((A = B ∧ B = A) ∨ (A = C ∧ B = B) ∨ (A = A ∧ B = C)) := by
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
      · exact vA_ne_vB m h
      · exact (vC_ne_vA m).symm h
      · exact vB_ne_vC m h
    obtain ⟨w, ⟨hwpos, hwt⟩, _⟩ := hleft A B hAB_E hnot_cw
    let c₀ : E2 := (1 / 3 : ℝ) • p' A + (1 / 3 : ℝ) • p' B + (1 / 3 : ℝ) • p' w
    have hc₀_op : c₀ ∈ triOpen (p' A) (p' B) (p' w) :=
      ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
    have hc₀_ABC : c₀ ∈ triOpen (p' A) (p' B) (p' C) :=
      triOpen_subset_triOpen_of_mem_triClosed hABC_pos (hp'_cl w) hwpos hc₀_op
    exact ⟨c₀, hc₀_ABC, triClosed_subset_range_affineMap hwt hwpos (triOpen_subset_triClosed _ _ _ hc₀_op)⟩
  have hopen_sub : triOpen (p' A) (p' B) (p' C) ⊆ U := by
    have hconn := (triOpen_convex (p' A) (p' B) (p' C)).isPreconnected
    by_contra hnot
    obtain ⟨q, hq_in, hq_notU⟩ := Set.not_subset.mp hnot
    have hcov : triOpen (p' A) (p' B) (p' C) ⊆ (triOpen (p' A) (p' B) (p' C) ∩ U) ∪ Uᶜ := fun z hz => by
      by_cases hzU : z ∈ U; exact Or.inl ⟨hz, hzU⟩; exact Or.inr hzU
    have hne2 : (triOpen (p' A) (p' B) (p' C) ∩ Uᶜ).Nonempty := ⟨q, hq_in, hq_notU⟩
    have hne1 : (triOpen (p' A) (p' B) (p' C) ∩ (triOpen (p' A) (p' B) (p' C) ∩ U)).Nonempty := by
      obtain ⟨z, hz1, hz2⟩ := hne_inter; exact ⟨z, hz1, hz1, hz2⟩
    obtain ⟨z, _, ⟨_, hzU⟩, hznotU⟩ := hconn _ _ hU_open hU_closed.isOpen_compl hcov hne1 hne2
    exact hznotU hzU
  refine Set.Subset.antisymm hsub_cl fun q hq => ?_
  let c₀ : E2 := (1 / 3 : ℝ) • p' A + (1 / 3 : ℝ) • p' B + (1 / 3 : ℝ) • p' C
  have hc₀ : c₀ ∈ triOpen (p' A) (p' B) (p' C) :=
    ⟨1 / 3, 1 / 3, 1 / 3, by norm_num, by norm_num, by norm_num, by norm_num, rfl⟩
  let seq : ℕ → E2 := fun n => (1 - 1 / ((n : ℝ) + 2)) • q + (1 / ((n : ℝ) + 2)) • c₀
  have hseq_tend : Filter.Tendsto seq Filter.atTop (𝓝 q) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h1 : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h0
    simpa [seq] using (h1.smul_const q).add (h0.smul_const c₀)
  have hseq_U : ∀ n : ℕ, seq n ∈ U := by
    intro n
    apply hopen_sub
    obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hqeq⟩ := hq
    let t : ℝ := 1 / ((n : ℝ) + 2)
    have ht0 : 0 < t := div_pos one_pos (by positivity)
    have ht1 : t < 1 := by
      dsimp [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ⟨(1 - t) * α + t * (1 / 3), (1 - t) * β + t * (1 / 3), (1 - t) * γ + t * (1 / 3),
      by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
    dsimp [seq, t, c₀]; rw [hqeq]
    apply e2_ext <;> (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  exact hU_closed.mem_of_tendsto hseq_tend (Filter.Eventually.of_forall hseq_U)

theorem solve : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by
  classical
  intro m p E₀ hm_pos hp_vert_inj hE₀_in
  let R : ℝ := 1 + ∑ v : Fin m, (|p v 0| + |p v 1|)
  have hR_pos : 0 < R := by
    have hnn : 0 ≤ ∑ v : Fin m, (|p v 0| + |p v 1|) :=
      Finset.sum_nonneg fun v _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hp_bound : ∀ v : Fin m, |p v 0| + |p v 1| < R := by
    intro v
    have hle : |p v 0| + |p v 1| ≤ ∑ u : Fin m, (|p u 0| + |p u 1|) :=
      Finset.single_le_sum (f := fun u : Fin m => |p u 0| + |p u 1|)
        (fun u _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ v)
    linarith
  let m' : ℕ := m + 3
  have hm : m ≤ m' := Nat.le_add_right m 3
  let A : Fin m' := ⟨m, by omega⟩
  let B : Fin m' := ⟨m + 1, by omega⟩
  let C : Fin m' := ⟨m + 2, by omega⟩
  let outer : Finset (Fin m') := outerTri m
  have hAB_ne : A ≠ B := vA_ne_vB m
  have hBC_ne : B ≠ C := vB_ne_vC m
  have hCA_ne : C ≠ A := vC_ne_vA m
  have houter_card : outer.card = 3 :=
    Finset.card_eq_three.mpr ⟨A, B, C, hAB_ne, hCA_ne.symm, hBC_ne, rfl⟩
  let p' : Fin m' → E2 := fun v =>
    if hv : v.val < m then p ⟨v.val, hv⟩
    else if v.val = m then WithLp.toLp 2 ![-R, -R]
    else if v.val = m + 1 then WithLp.toLp 2 ![4 * R, -R]
    else WithLp.toLp 2 ![-R, 4 * R]
  have hp'_ext : ∀ v : Fin m, p' (Fin.castLE hm v) = p v := by
    intro v; simp only [p', Fin.val_castLE, dif_pos v.isLt, Fin.eta]
  have hp'A : p' A = WithLp.toLp 2 ![-R, -R] := by
    dsimp only [p', A]; rw [dif_neg (by omega), if_pos rfl]
  have hp'B : p' B = WithLp.toLp 2 ![4 * R, -R] := by
    dsimp only [p', B]; rw [dif_neg (by omega), if_neg (by omega), if_pos rfl]
  have hp'C : p' C = WithLp.toLp 2 ![-R, 4 * R] := by
    dsimp only [p', C]; rw [dif_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hABC_pos : 0 < cross (p' A) (p' B) (p' C) := by
    rw [hp'A, hp'B, hp'C]; unfold cross
    change (4 * R - -R) * (4 * R - -R) - (-R - -R) * (-R - -R) > 0
    nlinarith
  have hmem_triOpen_ABC : ∀ v : Fin m, p v ∈ triOpen (p' A) (p' B) (p' C) := by
    intro v
    have hb := hp_bound v
    have h0lt : -R < p v 0 ∧ p v 0 < R := abs_lt.mp (lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hb)
    have h1lt : -R < p v 1 ∧ p v 1 < R := abs_lt.mp (lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hb)
    refine (mem_triOpen_iff hABC_pos (p v)).mpr ⟨?_, ?_, ?_⟩
    · rw [hp'A, hp'B]; unfold cross
      change (4 * R - -R) * (p v 1 - -R) - (-R - -R) * (p v 0 - -R) > 0; nlinarith
    · rw [hp'B, hp'C]; unfold cross
      change (-R - 4 * R) * (p v 1 - -R) - (4 * R - -R) * (p v 0 - 4 * R) > 0; nlinarith
    · rw [hp'C, hp'A]; unfold cross
      change (-R - -R) * (p v 1 - 4 * R) - (-R - 4 * R) * (p v 0 - -R) > 0; nlinarith
  have hp'_inj : Function.Injective p' := by
    intro u v huv
    by_cases hu : u.val < m <;> by_cases hv : v.val < m
    · have hu' : u = Fin.castLE hm ⟨u.val, hu⟩ := Fin.ext rfl
      have hv' : v = Fin.castLE hm ⟨v.val, hv⟩ := Fin.ext rfl
      rw [hu', hv', hp'_ext, hp'_ext] at huv
      exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) (hp_vert_inj huv))
    · exfalso
      have hu' : p' u ∈ triOpen (p' A) (p' B) (p' C) := by
        have : u = Fin.castLE hm ⟨u.val, hu⟩ := Fin.ext rfl
        rw [this, hp'_ext]; exact hmem_triOpen_ABC _
      have hv_out : v = A ∨ v = B ∨ v = C := by
        have hlt := v.isLt; dsimp [m'] at hlt
        have : v.val = m ∨ v.val = m + 1 ∨ v.val = m + 2 := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have h3 := (mem_triOpen_iff hABC_pos (p' v)).mp (huv ▸ hu')
      rcases hv_out with rfl | rfl | rfl
      · linarith [cross_self_mid (p' A) (p' B)]
      · linarith [cross_self_right (p' A) (p' B)]
      · linarith [cross_self_right (p' B) (p' C)]
    · exfalso
      have hv' : p' v ∈ triOpen (p' A) (p' B) (p' C) := by
        have : v = Fin.castLE hm ⟨v.val, hv⟩ := Fin.ext rfl
        rw [this, hp'_ext]; exact hmem_triOpen_ABC _
      have hu_out : u = A ∨ u = B ∨ u = C := by
        have hlt := u.isLt; dsimp [m'] at hlt
        have : u.val = m ∨ u.val = m + 1 ∨ u.val = m + 2 := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have h3 := (mem_triOpen_iff hABC_pos (p' u)).mp (huv.symm ▸ hv')
      rcases hu_out with rfl | rfl | rfl
      · linarith [cross_self_mid (p' A) (p' B)]
      · linarith [cross_self_right (p' A) (p' B)]
      · linarith [cross_self_right (p' B) (p' C)]
    · have hult := u.isLt; have hvlt := v.isLt; dsimp [m'] at hult hvlt
      have hu_out : u = A ∨ u = B ∨ u = C := by
        have : u.val = m ∨ u.val = m + 1 ∨ u.val = m + 2 := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      have hv_out : v = A ∨ v = B ∨ v = C := by
        have : v.val = m ∨ v.val = m + 1 ∨ v.val = m + 2 := by omega
        rcases this with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      rcases hu_out with rfl | rfl | rfl <;> rcases hv_out with rfl | rfl | rfl
      · rfl
      · exfalso; rw [hp'A, hp'B] at huv; have h0 := congrArg (fun q : E2 => q 0) huv; change -R = 4 * R at h0; linarith
      · exfalso; rw [hp'A, hp'C] at huv; have h1 := congrArg (fun q : E2 => q 1) huv; change -R = 4 * R at h1; linarith
      · exfalso; rw [hp'B, hp'A] at huv; have h0 := congrArg (fun q : E2 => q 0) huv; change 4 * R = -R at h0; linarith
      · rfl
      · exfalso; rw [hp'B, hp'C] at huv; have h0 := congrArg (fun q : E2 => q 0) huv; change 4 * R = -R at h0; linarith
      · exfalso; rw [hp'C, hp'A] at huv; have h1 := congrArg (fun q : E2 => q 1) huv; change 4 * R = -R at h1; linarith
      · exfalso; rw [hp'C, hp'B] at huv; have h0 := congrArg (fun q : E2 => q 0) huv; change -R = 4 * R at h0; linarith
      · rfl
  let E_old : Finset (Finset (Fin m')) := E₀.image (Finset.image (Fin.castLE hm))
  let E_outer : Finset (Finset (Fin m')) := {{A, B}, {B, C}, {C, A}}
  let E_init : Finset (Finset (Fin m')) := E_old ∪ E_outer
  have hE_init_good : IsGood p' E_init :=
    init_edges_good hE₀_in hp'_ext hABC_pos hmem_triOpen_ABC
  let allPairs : Finset (Finset (Fin m')) := (Finset.univ : Finset (Fin m')).powersetCard 2
  have hE_init_sub : E_init ⊆ allPairs := fun e he =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hE_init_good.1 e he⟩
  let goodSets : Finset (Finset (Finset (Fin m'))) :=
    allPairs.powerset.filter fun E => E_init ⊆ E ∧ IsGood p' E
  have hgoodSets_ne : goodSets.Nonempty :=
    ⟨E_init, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE_init_sub, Finset.Subset.rfl, hE_init_good⟩⟩
  obtain ⟨E, hE_mem, hE_max_card⟩ := goodSets.exists_max_image Finset.card hgoodSets_ne
  obtain ⟨_, hE₀E, hE_good⟩ := Finset.mem_filter.mp hE_mem
  have hE_max : ∀ E' : Finset (Finset (Fin m')), E ⊆ E' → IsGood p' E' → E' = E := by
    intro E' hEE' hE'good
    have hE'sub : E' ⊆ allPairs := fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hE'good.1 e he⟩
    have hE'mem : E' ∈ goodSets :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE'sub, hE₀E.trans hEE', hE'good⟩
    exact (Finset.eq_of_subset_of_card_le hEE' (hE_max_card E' hE'mem)).symm
  have hAB_E : ({A, B} : Finset (Fin m')) ∈ E := hE₀E (Finset.mem_union_right _ (by simp [E_outer]))
  have hBC_E : ({B, C} : Finset (Fin m')) ∈ E := hE₀E (Finset.mem_union_right _ (by simp [E_outer]))
  have hCA_E : ({C, A} : Finset (Fin m')) ∈ E := hE₀E (Finset.mem_union_right _ (by simp [E_outer]))
  let T' : Finset (Finset (Fin m')) := emptyTris p' E
  have hT'_card : ∀ t ∈ T', t.card = 3 := fun t ht => (mem_emptyTris_iff.mp ht).1
  have houter_notmem : outer ∉ T' := by
    intro hmem
    obtain ⟨_, u, v, w, heq, hab, hbc, hca, _, hemp⟩ := mem_emptyTris_iff.mp hmem
    let a₀ : Fin m := ⟨0, hm_pos⟩
    have ha₀_notin : Fin.castLE hm a₀ ∉ outer := by
      simp only [outer, outerTri, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
        (have := congrArg Fin.val h; dsimp [vA, vB, vC, a₀] at this; omega)
    have htri_eq : triClosed (p' u) (p' v) (p' w) = triClosed (p' A) (p' B) (p' C) := by
      have hu : u ∈ ({A, B, C} : Finset (Fin m')) := show u ∈ outer from heq.symm ▸ by simp
      have hv : v ∈ ({A, B, C} : Finset (Fin m')) := show v ∈ outer from heq.symm ▸ by simp
      have hw : w ∈ ({A, B, C} : Finset (Fin m')) := show w ∈ outer from heq.symm ▸ by simp
      have huv' : u ≠ v := pair_ne_of_mem hE_good.1 hab
      have hvw' : v ≠ w := pair_ne_of_mem hE_good.1 hbc
      have hwu' : w ≠ u := pair_ne_of_mem hE_good.1 hca
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hw
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl huv' | exact absurd rfl hvw' | exact absurd rfl hwu'
        | rfl | exact triClosed_perm_swap23 _ _ _ | exact triClosed_perm_cyclic _ _ _
        | exact (triClosed_perm_cyclic _ _ _).symm
        | (rw [triClosed_perm_cyclic]; exact triClosed_perm_swap23 _ _ _)
        | (rw [triClosed_perm_swap23]; exact triClosed_perm_cyclic _ _ _)
    exact hemp (Fin.castLE hm a₀) (heq ▸ ha₀_notin)
      (htri_eq.symm ▸ hp'_ext a₀ ▸ triOpen_subset_triClosed _ _ _ (hmem_triOpen_ABC a₀))
  have hleft :=
    left_tri_of_maximal hR_pos hp'_ext hp'A hp'B hp'C hABC_pos hmem_triOpen_ABC hp'_inj
      hE_good hE_max hAB_E hBC_E hCA_E
  have hvert_data :=
    vert_data_of_maximal hR_pos hp'_ext hp'A hp'B hp'C hABC_pos hmem_triOpen_ABC
      hp'_inj hE_good hE_max hAB_E hBC_E hCA_E houter_notmem hleft
  have hconn : (oneSkeleton (insert outer T')).Connected := by
    refine SimpleGraph.Connected.mk fun u v => ?_
    suffices hall : ∀ z : Fin m', (oneSkeleton (insert outer T')).Reachable A z by
      exact (hall u).symm.trans (hall v)
    by_contra hnot_all; push Not at hnot_all
    let U : Finset (Fin m') := Finset.univ.filter fun z => ¬ (oneSkeleton (insert outer T')).Reachable A z
    have hUne : U.Nonempty := by obtain ⟨z, hz⟩ := hnot_all; exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
    obtain ⟨z, hzU, hz_min⟩ := U.exists_min_image (fun w => p' w 0) hUne
    have hz_nreach : ¬ (oneSkeleton (insert outer T')).Reachable A z := (Finset.mem_filter.mp hzU).2
    have hA_reach : (oneSkeleton (insert outer T')).Reachable A A := SimpleGraph.Reachable.refl A
    have hB_reach : (oneSkeleton (insert outer T')).Reachable A B :=
      SimpleGraph.Adj.reachable ⟨hAB_ne, outer, Finset.mem_insert_self _ _,
        by simp [outer, outerTri, A, vA], by simp [outer, outerTri, B, vB]⟩
    have hC_reach : (oneSkeleton (insert outer T')).Reachable A C :=
      SimpleGraph.Adj.reachable ⟨hCA_ne.symm, outer, Finset.mem_insert_self _ _,
        by simp [outer, outerTri, A, vA], by simp [outer, outerTri, C, vC]⟩
    have hz_lt : z.val < m := by
      by_contra hge
      have hlt := z.isLt; dsimp [m'] at hlt
      have : z.val = m ∨ z.val = m + 1 ∨ z.val = m + 2 := by omega
      rcases this with h | h | h
      · exact hz_nreach ((show A = z from Fin.ext h.symm) ▸ hA_reach)
      · exact hz_nreach ((show B = z from Fin.ext h.symm) ▸ hB_reach)
      · exact hz_nreach ((show C = z from Fin.ext h.symm) ▸ hC_reach)
    obtain ⟨w, hadj, hwlt⟩ := (hvert_data z).2.2.1 hz_lt
    have hw_reach : (oneSkeleton (insert outer T')).Reachable A w := by
      by_contra hwn
      have := hz_min w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwn⟩); linarith
    exact hz_nreach (hw_reach.trans hadj.symm.reachable)
  have heuler : (insert outer T').card + 4 = 2 * m' := by
    have hsum_lhs : ∑ t ∈ T', ∑ v ∈ t, triAngleAt p' t v = (T'.card : ℝ) * Real.pi := by
      have h1 : ∑ t ∈ T', ∑ v ∈ t, triAngleAt p' t v = ∑ _t ∈ T', Real.pi := by
        refine Finset.sum_congr rfl fun t ht => ?_
        obtain ⟨_, u, v, w, rfl, _, _, _, hpos, _⟩ := mem_emptyTris_iff.mp ht
        exact sum_triAngleAt_eq_pi p' hpos
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    have hsum_swap : ∑ t ∈ T', ∑ v ∈ t, triAngleAt p' t v =
        ∑ v : Fin m', ∑ t ∈ T'.filter (fun t => v ∈ t), triAngleAt p' t v := by
      have h1 : ∀ t ∈ T', ∑ v ∈ t, triAngleAt p' t v =
          ∑ v : Fin m', if v ∈ t then triAngleAt p' t v else 0 := fun t _ => by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
    have hsum_rhs : ∑ v : Fin m', ∑ t ∈ T'.filter (fun t => v ∈ t), triAngleAt p' t v =
        (2 * (m : ℝ) + 1) * Real.pi := by
      have hcongr : ∑ v : Fin m', ∑ t ∈ T'.filter (fun t => v ∈ t), triAngleAt p' t v =
          ∑ v : Fin m', (if v = A then Real.pi / 2 else if v = B then Real.pi / 4
            else if v = C then Real.pi / 4 else 2 * Real.pi) :=
        Finset.sum_congr rfl fun v _ => (hvert_data v).2.1
      rw [hcongr]
      have hsplit : (Finset.univ : Finset (Fin m')) = outer ∪ (Finset.univ \ outer) := by
        ext z; simp [Finset.mem_sdiff]
      rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
      have hsum_out : ∑ v ∈ outer, (if v = A then Real.pi / 2 else if v = B then Real.pi / 4
          else if v = C then Real.pi / 4 else 2 * Real.pi) = Real.pi := by
        have houter_eq : outer = {A, B, C} := rfl
        rw [houter_eq, Finset.sum_insert (by simp [hAB_ne, hCA_ne.symm]),
          Finset.sum_insert (by simp [hBC_ne]), Finset.sum_singleton]
        rw [if_pos rfl, if_neg hAB_ne.symm, if_pos rfl, if_neg hCA_ne, if_neg hBC_ne.symm, if_pos rfl]
        ring
      have hsum_in : ∑ v ∈ (Finset.univ \ outer), (if v = A then Real.pi / 2 else if v = B then Real.pi / 4
          else if v = C then Real.pi / 4 else 2 * Real.pi) = (m : ℝ) * (2 * Real.pi) := by
        have h1 : ∑ v ∈ (Finset.univ \ outer), (if v = A then Real.pi / 2 else if v = B then Real.pi / 4
            else if v = C then Real.pi / 4 else 2 * Real.pi) =
            ∑ _v ∈ (Finset.univ \ outer), (2 * Real.pi) := by
          refine Finset.sum_congr rfl fun v hv => ?_
          have hnot : v ∉ ({A, B, C} : Finset (Fin m')) := (Finset.mem_sdiff.mp hv).2
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          rw [if_neg hnot.1, if_neg hnot.2.1, if_neg hnot.2.2]
        rw [h1, Finset.sum_const, nsmul_eq_mul]
        have hcard_in : (Finset.univ \ outer).card = m := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, houter_card]
          dsimp [m']; omega
        rw [hcard_in]
      rw [hsum_out, hsum_in]; ring
    have hcard_real : (T'.card : ℝ) * Real.pi = (2 * (m : ℝ) + 1) * Real.pi :=
      hsum_lhs.symm.trans (hsum_swap.trans hsum_rhs)
    have hcard_eq_real : (T'.card : ℝ) = (2 * m + 1 : ℕ) := by
      have := mul_right_cancel₀ Real.pi_pos.ne' hcard_real; push_cast; exact this
    have hcard_nat : T'.card = 2 * m + 1 := Nat.cast_injective hcard_eq_real
    rw [Finset.card_insert_of_notMem houter_notmem, hcard_nat]; dsimp [m']; omega
  have hrange := range_emptyTris_eq_triClosed hp'_ext hABC_pos hmem_triOpen_ABC hp'_inj hE_good
    hAB_E hleft (fun v hv => (hvert_data v).2.2.2 hv)
  refine ⟨T', p', E, hp'_ext, hp'_inj, hABC_pos, hmem_triOpen_ABC, hE_good,
    fun e he => hE₀E (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)),
    fun a b hab => ?_, houter_notmem,
    ⟨fun t ht => by rcases Finset.mem_insert.mp ht with rfl | ht'; exact houter_card; exact hT'_card t ht',
     fun v => (hvert_data v).1, hconn, heuler⟩,
    fun t ht a b ha hb hab => ?_, fun a b c hemp => ?_,
    affineMap_emptyTris_injective hp'_inj hE_good, hrange⟩
  · have hmemE : ({Fin.castLE hm a, Fin.castLE hm b} : Finset (Fin m')) ∈ E := by
      have := hE₀E (Finset.mem_union_left _ (Finset.mem_image_of_mem (Finset.image (Fin.castLE hm)) hab))
      simpa using this
    have hnot_cw : ¬ ((Fin.castLE hm a = B ∧ Fin.castLE hm b = A) ∨
        (Fin.castLE hm a = C ∧ Fin.castLE hm b = B) ∨ (Fin.castLE hm a = A ∧ Fin.castLE hm b = C)) := by
      rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> (have := congrArg Fin.val h; dsimp [A, B, C, vA, vB, vC] at this; omega)
    obtain ⟨w, ⟨_, hwt⟩, _⟩ := hleft _ _ hmemE hnot_cw
    exact ⟨_, hwt, by simp, by simp⟩
  · obtain ⟨_, u, v, w, rfl, huv, hvw, hwu, _, _⟩ := mem_emptyTris_iff.mp ht
    exact edge_mem_of_tri_eq huv hvw hwu ha hb hab
  · obtain ⟨hab, hbc, hca, hpos, hem⟩ := hemp
    have hab_ne : a ≠ b := pair_ne_of_mem hE_good.1 hab
    have hbc_ne : b ≠ c := pair_ne_of_mem hE_good.1 hbc
    have hca_ne : c ≠ a := pair_ne_of_mem hE_good.1 hca
    exact mem_emptyTris_iff.mpr ⟨Finset.card_eq_three.mpr ⟨a, b, c, hab_ne, hca_ne.symm, hbc_ne, rfl⟩,
      a, b, c, rfl, hab, hbc, hca, hpos, hem⟩

end OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1

theorem OMA.solution : OMA.R_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1 :=
  OMA.P_mo_424953_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1.solve
