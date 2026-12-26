import OMAReductions.R_Erdos1083_erdos_1083_R1_H1_R1

/-!
# Beck's theorem in three dimensions under sublinear collinearity

We prove `OMA.R_Erdos1083_erdos_1083_R1_H1_R1.H1` with `C = 65536`:
1. **Generic projection `ℝ^3 →ₗ[ℝ] ℝ × ℝ`:** choose `a, b, c : ℝ` avoiding finitely many bad
   values so `π p = (p 0 + a * p 1 + b * p 2, p 1 + c * p 2)` has pairwise distinct first
   coordinates on `P` and preserves collinearity of all triples in `P`.
2. **Szemeredi-Trotter rich-line bound:** apply the algebraic vertical sweep-line planar bound
   (`|E| ≤ 4 |Q|`) and Bernoulli-weighted crossing lemma (`e ≥ 8 v → e^3 ≤ 128 v^2 cr`) to the
   consecutive-point graph of `k`-rich slope-intercept lines in `ℝ × ℝ`, obtaining
   `m ≤ 1024 * n^2 / k^3 + 16 * n / k` for every `k ≥ 2`.
3. **Dyadic shell sum:** partitioning pairs on lines with `> 2^16` points into dyadic richness
   shells `2^j ≤ |L ∩ P| < 2^(j+1)` (up to `n^(2/3)`) bounds bad pairs by `n^2 / 8 + 128 n^(5/3)`,
   which is `≤ n^2 / 4` for all `n ≥ 1024^3 + 4`, leaving `≥ n^2 / 2` pairs on `≤ 2^16`-point lines.
-/

namespace OMA.P_Erdos1083_erdos_1083_R1_H1_R1_H1

open Filter Finset EuclideanGeometry
open scoped Classical

private abbrev P2 := ℝ × ℝ
private abbrev Edge := P2 × P2

private noncomputable def evalEdge (e : Edge) (x : ℝ) : ℝ :=
  e.1.2 + (e.2.2 - e.1.2) * (x - e.1.1) / (e.2.1 - e.1.1)

private lemma evalEdge_left {e : Edge} (_h : e.1.1 < e.2.1) : evalEdge e e.1.1 = e.1.2 := by
  unfold evalEdge
  simp

private lemma evalEdge_right {e : Edge} (h : e.1.1 < e.2.1) : evalEdge e e.2.1 = e.2.2 := by
  unfold evalEdge
  have hne : e.2.1 - e.1.1 ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma evalEdge_affine {e : Edge} (h : e.1.1 < e.2.1) (x₁ x₂ x : ℝ) (hx : x₁ ≠ x₂) :
    evalEdge e x =
      ((x₂ - x) * evalEdge e x₁ + (x - x₁) * evalEdge e x₂) / (x₂ - x₁) := by
  unfold evalEdge
  have h1 : e.2.1 - e.1.1 ≠ 0 := by linarith
  have h2 : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  field_simp [h1, h2]
  ring

private lemma evalEdge_eq_of_two_points {e₁ e₂ : Edge}
    (h₁ : e₁.1.1 < e₁.2.1) (h₂ : e₂.1.1 < e₂.2.1)
    {x₁ x₂ : ℝ} (hne : x₁ ≠ x₂)
    (heq₁ : evalEdge e₁ x₁ = evalEdge e₂ x₁)
    (heq₂ : evalEdge e₁ x₂ = evalEdge e₂ x₂) (x : ℝ) :
    evalEdge e₁ x = evalEdge e₂ x := by
  rw [evalEdge_affine h₁ x₁ x₂ x hne, evalEdge_affine h₂ x₁ x₂ x hne, heq₁, heq₂]

private lemma affine_pos_on_open_and_nonneg_on_closed {e₁ e₂ : Edge}
    (h₁ : e₁.1.1 < e₁.2.1) (h₂ : e₂.1.1 < e₂.2.1)
    {xL xR : ℝ} (hLR : xL < xR)
    (hno : ∀ x : ℝ, xL < x → x < xR → evalEdge e₁ x ≠ evalEdge e₂ x)
    (hmid : evalEdge e₁ ((xL + xR) / 2) < evalEdge e₂ ((xL + xR) / 2)) :
    (∀ x : ℝ, xL < x → x < xR → evalEdge e₁ x < evalEdge e₂ x) ∧
      evalEdge e₁ xL ≤ evalEdge e₂ xL ∧ evalEdge e₁ xR ≤ evalEdge e₂ xR := by
  let f : ℝ → ℝ := fun x => evalEdge e₂ x - evalEdge e₁ x
  have hf_aff : ∀ a b x : ℝ, a ≠ b →
      f x = ((b - x) * f a + (x - a) * f b) / (b - a) := by
    intro a b x hab
    dsimp [f]
    rw [evalEdge_affine h₁ a b x hab, evalEdge_affine h₂ a b x hab]
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    field_simp [hne]
    ring
  have hf_ne : ∀ x : ℝ, xL < x → x < xR → f x ≠ 0 :=
    fun x hx1 hx2 hz => hno x hx1 hx2 (sub_eq_zero.mp hz).symm
  have hf_mid : 0 < f ((xL + xR) / 2) := sub_pos.mpr hmid
  have hpos_of_gt : ∀ x : ℝ, xL < x → x < xR → 0 < f x := by
    intro x hx1 hx2
    by_contra hle
    push Not at hle
    have hlt : f x < 0 := lt_of_le_of_ne hle (hf_ne x hx1 hx2)
    let m := (xL + xR) / 2
    have hxm : x ≠ m := by
      intro heq
      rw [heq] at hlt
      linarith
    have hden : f m - f x > 0 := by linarith
    let z := (f m * x - f x * m) / (f m - f x)
    have hzx : z = x + (-f x) / (f m - f x) * (m - x) := by
      dsimp [z]
      field_simp [hden.ne']
      ring
    have ht0 : 0 < (-f x) / (f m - f x) := div_pos (by linarith) hden
    have ht1 : (-f x) / (f m - f x) < 1 := (div_lt_one hden).mpr (by linarith)
    have hz_in : xL < z ∧ z < xR := by
      have hm1 : xL < m := by dsimp [m]; linarith
      have hm2 : m < xR := by dsimp [m]; linarith
      rw [hzx]
      rcases lt_or_gt_of_ne hxm with hlt' | hgt'
      · constructor <;> nlinarith
      · constructor <;> nlinarith
    have hfz : f z = 0 := by
      rw [hf_aff x m z hxm]
      have hmx : m - x ≠ 0 := sub_ne_zero.mpr hxm.symm
      dsimp [z]
      field_simp [hden.ne', hmx]
      ring
    exact hf_ne z hz_in.1 hz_in.2 hfz
  have hfL : 0 ≤ f xL := by
    by_contra hlt
    push Not at hlt
    let m := (xL + xR) / 2
    have hxm : xL ≠ m := by dsimp [m]; linarith
    have hden : f m - f xL > 0 := by linarith
    let z := (f m * xL - f xL * m) / (f m - f xL)
    have hzx : z = xL + (-f xL) / (f m - f xL) * (m - xL) := by
      dsimp [z]
      field_simp [hden.ne']
      ring
    have ht0 : 0 < (-f xL) / (f m - f xL) := div_pos (by linarith) hden
    have ht1 : (-f xL) / (f m - f xL) < 1 := (div_lt_one hden).mpr (by linarith)
    have hz_in : xL < z ∧ z < xR := by
      have hm1 : xL < m := by dsimp [m]; linarith
      have hm2 : m < xR := by dsimp [m]; linarith
      rw [hzx]
      constructor <;> nlinarith
    have hfz : f z = 0 := by
      rw [hf_aff xL m z hxm]
      have hmx : m - xL ≠ 0 := sub_ne_zero.mpr hxm.symm
      dsimp [z]
      field_simp [hden.ne', hmx]
      ring
    exact hf_ne z hz_in.1 hz_in.2 hfz
  have hfR : 0 ≤ f xR := by
    by_contra hlt
    push Not at hlt
    let m := (xL + xR) / 2
    have hxm : m ≠ xR := by dsimp [m]; linarith
    have hden : f m - f xR > 0 := by linarith
    let z := (f m * xR - f xR * m) / (f m - f xR)
    have hzx : z = m + f m / (f m - f xR) * (xR - m) := by
      dsimp [z]
      field_simp [hden.ne']
      ring
    have ht0 : 0 < f m / (f m - f xR) := div_pos hf_mid hden
    have ht1 : f m / (f m - f xR) < 1 := (div_lt_one hden).mpr (by linarith)
    have hz_in : xL < z ∧ z < xR := by
      have hm1 : xL < m := by dsimp [m]; linarith
      have hm2 : m < xR := by dsimp [m]; linarith
      rw [hzx]
      constructor <;> nlinarith
    have hfz : f z = 0 := by
      rw [hf_aff m xR z hxm]
      have hmx : xR - m ≠ 0 := sub_ne_zero.mpr hxm.symm
      dsimp [z]
      field_simp [hden.ne', hmx]
      ring
    exact hf_ne z hz_in.1 hz_in.2 hfz
  exact ⟨fun x h1 h2 => sub_pos.mp (hpos_of_gt x h1 h2), sub_nonneg.mp hfL, sub_nonneg.mp hfR⟩

private lemma sweep_edge_bound
    (Q : Finset P2) (hx_inj : ∀ p ∈ Q, ∀ q ∈ Q, p.1 = q.1 → p = q)
    (E : Finset Edge)
    (hE_mem : ∀ e ∈ E, e.1 ∈ Q ∧ e.2 ∈ Q ∧ e.1.1 < e.2.1)
    (hE_no_vert : ∀ e ∈ E, ∀ p ∈ Q, e.1.1 < p.1 → p.1 < e.2.1 → evalEdge e p.1 ≠ p.2)
    (hE_no_cross : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ x : ℝ,
      e₁.1.1 < x → x < e₁.2.1 → e₂.1.1 < x → x < e₂.2.1 → evalEdge e₁ x ≠ evalEdge e₂ x) :
    E.card ≤ 4 * Q.card := by
  let v := Q.card
  by_cases hv2 : v < 2
  · have hE0 : E = ∅ := by
      ext e
      simp only [notMem_empty, iff_false]
      intro he
      obtain ⟨h1, h2, hlt⟩ := hE_mem e he
      have hne : e.1 ≠ e.2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have h2le : 2 ≤ Q.card := one_lt_card.mpr ⟨e.1, h1, e.2, h2, hne⟩
      omega
    rw [hE0, card_empty]
    omega
  have hv : 2 ≤ v := by omega
  let xs := Q.image Prod.fst
  have hxs_card : xs.card = v := by
    rw [card_image_of_injOn]
    intro p hp q hq h
    exact hx_inj p (mem_coe.mp hp) q (mem_coe.mp hq) h
  let ordX : Fin v ≃o xs := xs.orderIsoOfFin hxs_card
  let px : Fin v → ℝ := fun i => (ordX i).1
  have hpx_strict : StrictMono px := fun _ _ h => ordX.strictMono h
  have hpx_mem : ∀ i : Fin v, ∃ q ∈ Q, q.1 = px i := fun i => mem_image.mp (ordX i).2
  let pt : Fin v → P2 := fun i => Classical.choose (hpx_mem i)
  have hpt_mem : ∀ i : Fin v, pt i ∈ Q := fun i => (Classical.choose_spec (hpx_mem i)).1
  have hpt_x : ∀ i : Fin v, (pt i).1 = px i := fun i => (Classical.choose_spec (hpx_mem i)).2
  have hpt_inj : Function.Injective pt := by
    intro i j h
    have hx : px i = px j := by rw [← hpt_x i, ← hpt_x j, h]
    exact hpx_strict.injective hx
  have hpt_surj : ∀ q ∈ Q, ∃ i : Fin v, pt i = q := by
    intro q hq
    have hqxs : q.1 ∈ xs := mem_image_of_mem Prod.fst hq
    let i := ordX.symm ⟨q.1, hqxs⟩
    refine ⟨i, hx_inj (pt i) (hpt_mem i) q hq ?_⟩
    rw [hpt_x i]
    exact congrArg Subtype.val (ordX.apply_symm_apply ⟨q.1, hqxs⟩)
  have hpt_eq_of_x : ∀ (i : Fin v) (q : P2), q ∈ Q → q.1 = px i → q = pt i :=
    fun i q hq hx => hx_inj q hq (pt i) (hpt_mem i) (hx.trans (hpt_x i).symm)
  let mid : (i : ℕ) → i + 1 < v → ℝ :=
    fun i hi => (px ⟨i, by omega⟩ + px ⟨i + 1, hi⟩) / 2
  let slabA : (i : ℕ) → i + 1 < v → Finset Edge :=
    fun i hi => E.filter fun e => e.1.1 ≤ px ⟨i, by omega⟩ ∧ px ⟨i + 1, hi⟩ ≤ e.2.1
  have hslab_lt : ∀ (i : ℕ) (hi : i + 1 < v), px ⟨i, by omega⟩ < px ⟨i + 1, hi⟩ :=
    fun i hi => hpx_strict (show (⟨i, by omega⟩ : Fin v) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
  have hslab_ne : ∀ (i : ℕ) (hi : i + 1 < v) {e₁ e₂ : Edge},
      e₁ ∈ slabA i hi → e₂ ∈ slabA i hi → e₁ ≠ e₂ →
      ∀ x : ℝ, px ⟨i, by omega⟩ < x → x < px ⟨i + 1, hi⟩ → evalEdge e₁ x ≠ evalEdge e₂ x := by
    intro i hi e₁ e₂ he₁ he₂ hne x hx1 hx2
    obtain ⟨he₁E, h1L, h1R⟩ := mem_filter.mp he₁
    obtain ⟨he₂E, h2L, h2R⟩ := mem_filter.mp he₂
    exact hE_no_cross e₁ he₁E e₂ he₂E hne x (lt_of_le_of_lt h1L hx1) (lt_of_lt_of_le hx2 h1R)
      (lt_of_le_of_lt h2L hx1) (lt_of_lt_of_le hx2 h2R)
  have hslab_order : ∀ (i : ℕ) (hi : i + 1 < v) {e₁ e₂ : Edge},
      e₁ ∈ slabA i hi → e₂ ∈ slabA i hi → evalEdge e₁ (mid i hi) < evalEdge e₂ (mid i hi) →
      (∀ x : ℝ, px ⟨i, by omega⟩ < x → x < px ⟨i + 1, hi⟩ → evalEdge e₁ x < evalEdge e₂ x) ∧
      evalEdge e₁ (px ⟨i, by omega⟩) ≤ evalEdge e₂ (px ⟨i, by omega⟩) ∧
      evalEdge e₁ (px ⟨i + 1, hi⟩) ≤ evalEdge e₂ (px ⟨i + 1, hi⟩) := by
    intro i hi e₁ e₂ he₁ he₂ hlt
    have hne : e₁ ≠ e₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    exact affine_pos_on_open_and_nonneg_on_closed
      (hE_mem e₁ (mem_filter.mp he₁).1).2.2
      (hE_mem e₂ (mem_filter.mp he₂).1).2.2
      (hslab_lt i hi) (hslab_ne i hi he₁ he₂ hne) hlt
  have hbdry_right_strict : ∀ (i : ℕ) (hi : i + 1 < v) {e₁ e₂ : Edge},
      e₁ ∈ slabA i hi → e₂ ∈ slabA i hi → evalEdge e₁ (mid i hi) < evalEdge e₂ (mid i hi) →
      (e₁.2 ≠ pt ⟨i + 1, hi⟩ ∨ e₂.2 ≠ pt ⟨i + 1, hi⟩) →
      evalEdge e₁ (px ⟨i + 1, hi⟩) < evalEdge e₂ (px ⟨i + 1, hi⟩) := by
    intro i hi e₁ e₂ he₁ he₂ hlt hnotboth
    have hle := (hslab_order i hi he₁ he₂ hlt).2.2
    refine lt_of_le_of_ne hle fun heq => ?_
    have hne : e₁ ≠ e₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    obtain ⟨he₁E, h1L, h1R⟩ := mem_filter.mp he₁
    obtain ⟨he₂E, h2L, h2R⟩ := mem_filter.mp he₂
    have hltLR := hslab_lt i hi
    by_cases h1eq : e₁.2.1 = px ⟨i + 1, hi⟩
    · have hp1 : e₁.2 = pt ⟨i + 1, hi⟩ := hpt_eq_of_x ⟨i + 1, hi⟩ e₁.2 (hE_mem e₁ he₁E).2.1 h1eq
      have h2ne : e₂.2 ≠ pt ⟨i + 1, hi⟩ := hnotboth.resolve_left (not_not.mpr hp1)
      have h2gt : px ⟨i + 1, hi⟩ < e₂.2.1 := lt_of_le_of_ne h2R fun h =>
        h2ne (hpt_eq_of_x ⟨i + 1, hi⟩ e₂.2 (hE_mem e₂ he₂E).2.1 h.symm)
      have hv1 : evalEdge e₁ (px ⟨i + 1, hi⟩) = (pt ⟨i + 1, hi⟩).2 := by
        rw [← h1eq, evalEdge_right (hE_mem e₁ he₁E).2.2, hp1]
      exact hE_no_vert e₂ he₂E (pt ⟨i + 1, hi⟩) (hpt_mem _)
        (by rw [hpt_x]; exact lt_of_le_of_lt h2L hltLR)
        (by rw [hpt_x]; exact h2gt)
        (by rw [hpt_x, ← heq, hv1])
    · have h1gt : px ⟨i + 1, hi⟩ < e₁.2.1 := lt_of_le_of_ne h1R (Ne.symm h1eq)
      by_cases h2eq : e₂.2.1 = px ⟨i + 1, hi⟩
      · have hp2 : e₂.2 = pt ⟨i + 1, hi⟩ := hpt_eq_of_x ⟨i + 1, hi⟩ e₂.2 (hE_mem e₂ he₂E).2.1 h2eq
        have hv2 : evalEdge e₂ (px ⟨i + 1, hi⟩) = (pt ⟨i + 1, hi⟩).2 := by
          rw [← h2eq, evalEdge_right (hE_mem e₂ he₂E).2.2, hp2]
        exact hE_no_vert e₁ he₁E (pt ⟨i + 1, hi⟩) (hpt_mem _)
          (by rw [hpt_x]; exact lt_of_le_of_lt h1L hltLR)
          (by rw [hpt_x]; exact h1gt)
          (by rw [hpt_x, heq, hv2])
      · have h2gt : px ⟨i + 1, hi⟩ < e₂.2.1 := lt_of_le_of_ne h2R (Ne.symm h2eq)
        exact hE_no_cross e₁ he₁E e₂ he₂E hne (px ⟨i + 1, hi⟩)
          (lt_of_le_of_lt h1L hltLR) h1gt (lt_of_le_of_lt h2L hltLR) h2gt heq
  have hbdry_left_strict : ∀ (i : ℕ) (hi : i + 1 < v) {e₁ e₂ : Edge},
      e₁ ∈ slabA i hi → e₂ ∈ slabA i hi → evalEdge e₁ (mid i hi) < evalEdge e₂ (mid i hi) →
      (e₁.1 ≠ pt ⟨i, by omega⟩ ∨ e₂.1 ≠ pt ⟨i, by omega⟩) →
      evalEdge e₁ (px ⟨i, by omega⟩) < evalEdge e₂ (px ⟨i, by omega⟩) := by
    intro i hi e₁ e₂ he₁ he₂ hlt hnotboth
    have hle := (hslab_order i hi he₁ he₂ hlt).2.1
    refine lt_of_le_of_ne hle fun heq => ?_
    have hne : e₁ ≠ e₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
    obtain ⟨he₁E, h1L, h1R⟩ := mem_filter.mp he₁
    obtain ⟨he₂E, h2L, h2R⟩ := mem_filter.mp he₂
    have hltLR := hslab_lt i hi
    by_cases h1eq : e₁.1.1 = px ⟨i, by omega⟩
    · have hp1 : e₁.1 = pt ⟨i, by omega⟩ := hpt_eq_of_x ⟨i, by omega⟩ e₁.1 (hE_mem e₁ he₁E).1 h1eq
      have h2ne : e₂.1 ≠ pt ⟨i, by omega⟩ := hnotboth.resolve_left (not_not.mpr hp1)
      have h2lt : e₂.1.1 < px ⟨i, by omega⟩ := lt_of_le_of_ne h2L fun h =>
        h2ne (hpt_eq_of_x ⟨i, by omega⟩ e₂.1 (hE_mem e₂ he₂E).1 h)
      have hv1 : evalEdge e₁ (px ⟨i, by omega⟩) = (pt ⟨i, by omega⟩).2 := by
        rw [← h1eq, evalEdge_left (hE_mem e₁ he₁E).2.2, hp1]
      exact hE_no_vert e₂ he₂E (pt ⟨i, by omega⟩) (hpt_mem _)
        (by rw [hpt_x]; exact h2lt)
        (by rw [hpt_x]; exact lt_of_lt_of_le hltLR h2R)
        (by rw [hpt_x, ← heq, hv1])
    · have h1lt : e₁.1.1 < px ⟨i, by omega⟩ := lt_of_le_of_ne h1L h1eq
      by_cases h2eq : e₂.1.1 = px ⟨i, by omega⟩
      · have hp2 : e₂.1 = pt ⟨i, by omega⟩ := hpt_eq_of_x ⟨i, by omega⟩ e₂.1 (hE_mem e₂ he₂E).1 h2eq
        have hv2 : evalEdge e₂ (px ⟨i, by omega⟩) = (pt ⟨i, by omega⟩).2 := by
          rw [← h2eq, evalEdge_left (hE_mem e₂ he₂E).2.2, hp2]
        exact hE_no_vert e₁ he₁E (pt ⟨i, by omega⟩) (hpt_mem _)
          (by rw [hpt_x]; exact h1lt)
          (by rw [hpt_x]; exact lt_of_lt_of_le hltLR h1R)
          (by rw [hpt_x, heq, hv2])
      · have h2lt : e₂.1.1 < px ⟨i, by omega⟩ := lt_of_le_of_ne h2L h2eq
        exact hE_no_cross e₁ he₁E e₂ he₂E hne (px ⟨i, by omega⟩)
          h1lt (lt_of_lt_of_le hltLR h1R) h2lt (lt_of_lt_of_le hltLR h2R) heq
  let AdjSlab : (i : ℕ) → i + 1 < v → Edge → Edge → Prop :=
    fun i hi e₁ e₂ =>
      e₁ ∈ slabA i hi ∧ e₂ ∈ slabA i hi ∧ evalEdge e₁ (mid i hi) < evalEdge e₂ (mid i hi) ∧
      ∀ e ∈ slabA i hi, ¬ (evalEdge e₁ (mid i hi) < evalEdge e (mid i hi) ∧
        evalEdge e (mid i hi) < evalEdge e₂ (mid i hi))
  let T1 : Finset (Edge × Edge) :=
    (E ×ˢ E).filter fun p => ∃ (i : ℕ) (hi : i + 1 < v),
      p.1.1 = pt ⟨i, by omega⟩ ∧ p.2.1 = pt ⟨i, by omega⟩ ∧ AdjSlab i hi p.1 p.2
  have hlower : E.card ≤ T1.card + v := by
    let R : Fin v → Finset Edge := fun i => E.filter fun e => e.1 = pt i
    let T1i : Fin v → Finset (Edge × Edge) := fun i => T1.filter fun p => p.1.1 = pt i
    have hE_sum : E.card = ∑ i : Fin v, (R i).card := by
      have hpart : E = univ.biUnion R := by
        ext e
        simp only [mem_biUnion, mem_univ, true_and, R, mem_filter]
        constructor
        · intro he
          obtain ⟨i, hi⟩ := hpt_surj e.1 (hE_mem e he).1
          exact ⟨i, he, hi.symm⟩
        · rintro ⟨_, he, _⟩; exact he
      have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin v)) R := by
        intro i _ j _ hij
        refine disjoint_left.mpr fun e hei hej => hij ?_
        exact hpt_inj ((mem_filter.mp hei).2.symm.trans (mem_filter.mp hej).2)
      rw [hpart, card_biUnion hdisj]
    have hT1_sum : ∑ i : Fin v, (T1i i).card ≤ T1.card := by
      have hdisj : Set.PairwiseDisjoint (univ : Finset (Fin v)) T1i := by
        intro i _ j _ hij
        refine disjoint_left.mpr fun p hpi hpj => hij ?_
        exact hpt_inj ((mem_filter.mp hpi).2.symm.trans (mem_filter.mp hpj).2)
      rw [← card_biUnion hdisj]
      exact card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ _)
    have hstep : ∀ i : Fin v, (R i).card ≤ (T1i i).card + 1 := by
      intro i
      by_cases hi : i.1 + 1 < v
      · by_cases hr : (R i).card ≤ 1
        · omega
        have hR_sub : R i ⊆ slabA i.1 hi := by
          intro e he
          obtain ⟨heE, he1⟩ := mem_filter.mp he
          obtain ⟨_, h2Q, h12⟩ := hE_mem e heE
          obtain ⟨j, hj⟩ := hpt_surj e.2 h2Q
          have hij : i < j := hpx_strict.lt_iff_lt.mp (by
            rw [← hpt_x i, ← hpt_x j, ← he1, hj]; exact h12)
          have hj_ge : px ⟨i.1 + 1, hi⟩ ≤ px j :=
            hpx_strict.monotone (show (⟨i.1 + 1, hi⟩ : Fin v) ≤ j from hij)
          refine mem_filter.mpr ⟨heE, ?_, ?_⟩
          · rw [he1, hpt_x]
          · rw [← hj, hpt_x]; exact hj_ge
        let ym := fun e : Edge => evalEdge e (mid i.1 hi)
        have hym_inj : Set.InjOn ym (R i : Set Edge) := by
          intro e₁ he₁ e₂ he₂ heq
          by_contra hne
          have hltLR := hslab_lt i.1 hi
          have hm1 : px ⟨i.1, by omega⟩ < mid i.1 hi := by dsimp [mid]; linarith
          have hm2 : mid i.1 hi < px ⟨i.1 + 1, hi⟩ := by dsimp [mid]; linarith
          exact hslab_ne i.1 hi (hR_sub (mem_coe.mp he₁)) (hR_sub (mem_coe.mp he₂)) hne
            (mid i.1 hi) hm1 hm2 heq
        let ys := (R i).image ym
        have hys_card : ys.card = (R i).card := card_image_of_injOn hym_inj
        let ordR : Fin (R i).card ≃o ys := ys.orderIsoOfFin hys_card
        have hf_ex : ∀ t : Fin (R i).card, ∃ e ∈ R i, ym e = (ordR t).1 :=
          fun t => mem_image.mp (ordR t).2
        let f : Fin (R i).card → Edge := fun t => Classical.choose (hf_ex t)
        have hf_mem : ∀ t, f t ∈ R i := fun t => (Classical.choose_spec (hf_ex t)).1
        have hf_ym : ∀ t, ym (f t) = (ordR t).1 := fun t => (Classical.choose_spec (hf_ex t)).2
        have hf_strict : StrictMono (fun t => ym (f t)) := by
          intro t₁ t₂ hlt
          dsimp only
          rw [hf_ym t₁, hf_ym t₂]
          exact ordR.strictMono hlt
        let g : Fin ((R i).card - 1) → Edge × Edge :=
          fun t => (f ⟨t.1, by omega⟩, f ⟨t.1 + 1, by omega⟩)
        have hg_mem : ∀ t, g t ∈ T1i i := by
          intro t
          let e₁ := f ⟨t.1, by omega⟩
          let e₂ := f ⟨t.1 + 1, by omega⟩
          have he₁R : e₁ ∈ R i := hf_mem _
          have he₂R : e₂ ∈ R i := hf_mem _
          have he₁A : e₁ ∈ slabA i.1 hi := hR_sub he₁R
          have he₂A : e₂ ∈ slabA i.1 hi := hR_sub he₂R
          have hlt12 : ym e₁ < ym e₂ := hf_strict (Nat.lt_succ_self t.1)
          have hadj : AdjSlab i.1 hi e₁ e₂ := by
            refine ⟨he₁A, he₂A, hlt12, fun e heA ⟨h1, h2⟩ => ?_⟩
            by_cases heR : e ∈ R i
            · have hey : ym e ∈ ys := mem_image_of_mem ym heR
              let s := ordR.symm ⟨ym e, hey⟩
              have hs : ym (f s) = ym e := by
                rw [hf_ym s]
                exact congrArg Subtype.val (ordR.apply_symm_apply ⟨ym e, hey⟩)
              have hs1 : (⟨t.1, by omega⟩ : Fin (R i).card) < s :=
                hf_strict.lt_iff_lt.mp (by rw [hs]; exact h1)
              have hs2 : s < (⟨t.1 + 1, by omega⟩ : Fin (R i).card) :=
                hf_strict.lt_iff_lt.mp (by rw [hs]; exact h2)
              change t.1 < s.1 at hs1
              change s.1 < t.1 + 1 at hs2
              omega
            · have he1ne : e.1 ≠ pt ⟨i.1, by omega⟩ := fun heq =>
                heR (mem_filter.mpr ⟨(mem_filter.mp heA).1, heq⟩)
              have hlt1 := hbdry_left_strict i.1 hi he₁A heA h1 (Or.inr he1ne)
              have hlt2 := hbdry_left_strict i.1 hi heA he₂A h2 (Or.inl he1ne)
              have hv1 : evalEdge e₁ (px ⟨i.1, by omega⟩) = (pt i).2 := by
                have h1p : e₁.1 = pt i := (mem_filter.mp he₁R).2
                rw [show (⟨i.1, by omega⟩ : Fin v) = i from Fin.eta i _, ← hpt_x i, ← h1p,
                  evalEdge_left (hE_mem e₁ (mem_filter.mp he₁R).1).2.2]
              have hv2 : evalEdge e₂ (px ⟨i.1, by omega⟩) = (pt i).2 := by
                have h2p : e₂.1 = pt i := (mem_filter.mp he₂R).2
                rw [show (⟨i.1, by omega⟩ : Fin v) = i from Fin.eta i _, ← hpt_x i, ← h2p,
                  evalEdge_left (hE_mem e₂ (mem_filter.mp he₂R).1).2.2]
              linarith
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
            ⟨(mem_filter.mp he₁R).1, (mem_filter.mp he₂R).1⟩,
            ⟨i.1, hi, (mem_filter.mp he₁R).2, (mem_filter.mp he₂R).2, hadj⟩⟩,
            (mem_filter.mp he₁R).2⟩
        have hg_inj : Function.Injective g := by
          intro t₁ t₂ h
          have h1 : f ⟨t₁.1, by omega⟩ = f ⟨t₂.1, by omega⟩ := congrArg Prod.fst h
          have h2 : ym (f ⟨t₁.1, by omega⟩) = ym (f ⟨t₂.1, by omega⟩) := congrArg ym h1
          have h3 : (⟨t₁.1, by omega⟩ : Fin (R i).card) = ⟨t₂.1, by omega⟩ :=
            hf_strict.injective h2
          exact Fin.ext (by simpa using congrArg Fin.val h3)
        have hcard_le : (R i).card - 1 ≤ (T1i i).card := by
          have := card_le_card_of_injOn g (fun t _ => hg_mem t)
            (fun t₁ _ t₂ _ h => hg_inj h) (s := univ) (t := T1i i)
          simpa using this
        omega
      · have hR0 : R i = ∅ := by
          ext e
          simp only [notMem_empty, iff_false, R, mem_filter]
          rintro ⟨heE, he1⟩
          obtain ⟨_, h2Q, h12⟩ := hE_mem e heE
          obtain ⟨j, hj⟩ := hpt_surj e.2 h2Q
          have hij : i < j := hpx_strict.lt_iff_lt.mp (by
            rw [← hpt_x i, ← hpt_x j, ← he1, hj]; exact h12)
          have := j.2
          omega
        rw [hR0, card_empty]
        omega
    have hsum_le : ∑ i : Fin v, (R i).card ≤ ∑ i : Fin v, ((T1i i).card + 1) :=
      sum_le_sum fun i _ => hstep i
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum_le
    omega
  have hupper : T1.card ≤ 3 * v := by
    have hlast_ex : ∀ p ∈ T1, ∃ (k : ℕ), ∃ (hk : k + 1 < v), AdjSlab k hk p.1 p.2 ∧
        (∀ (k' : ℕ) (hk' : k' + 1 < v), AdjSlab k' hk' p.1 p.2 → k' ≤ k) := by
      intro p hp
      obtain ⟨_, i, hi, _, _, hadj⟩ := mem_filter.mp hp
      let S := (range (v - 1)).filter fun k => ∃ hk : k + 1 < v, AdjSlab k hk p.1 p.2
      have hSne : S.Nonempty := ⟨i, mem_filter.mpr ⟨mem_range.mpr (by omega), hi, hadj⟩⟩
      let k := S.max' hSne
      have hkS : k ∈ S := max'_mem S hSne
      obtain ⟨_, hk, hkad⟩ := mem_filter.mp hkS
      refine ⟨k, hk, hkad, fun k' hk' hk'ad => ?_⟩
      exact le_max' S k' (mem_filter.mpr ⟨mem_range.mpr (by omega), hk', hk'ad⟩)
    let kOf : (p : Edge × Edge) → p ∈ T1 → ℕ := fun p hp => Classical.choose (hlast_ex p hp)
    have hkOf_spec : ∀ p (hp : p ∈ T1),
        ∃ hk : kOf p hp + 1 < v, AdjSlab (kOf p hp) hk p.1 p.2 ∧
          (∀ (k' : ℕ) (hk' : k' + 1 < v), AdjSlab k' hk' p.1 p.2 → k' ≤ kOf p hp) :=
      fun p hp => Classical.choose_spec (hlast_ex p hp)
    let tag : Edge × Edge → Fin v × Fin 3 := fun p =>
      if hp : p ∈ T1 then
        let k := kOf p hp
        let hk : k + 1 < v := (hkOf_spec p hp).1
        let j : Fin v := ⟨k + 1, hk⟩
        if p.1.2 = pt j then (j, 0)
        else if p.2.2 = pt j then (j, 1)
        else (j, 2)
      else (⟨0, by omega⟩, 0)
    have htag_inj : Set.InjOn tag (T1 : Set (Edge × Edge)) := by
      intro p hp q hq heq
      have hp' : p ∈ T1 := mem_coe.mp hp
      have hq' : q ∈ T1 := mem_coe.mp hq
      obtain ⟨hkp, hadj_p, hmax_p⟩ := hkOf_spec p hp'
      obtain ⟨hkq, hadj_q, hmax_q⟩ := hkOf_spec q hq'
      have hp_same_left : p.1.1 = p.2.1 ∧ p.1 ≠ p.2 := by
        obtain ⟨_, i, hi, h1, h2, had⟩ := mem_filter.mp hp'
        refine ⟨h1.trans h2.symm, fun he => ?_⟩
        have hlt := had.2.2.1
        rw [he] at hlt
        exact lt_irrefl _ hlt
      have hq_same_left : q.1.1 = q.2.1 ∧ q.1 ≠ q.2 := by
        obtain ⟨_, i, hi, h1, h2, had⟩ := mem_filter.mp hq'
        refine ⟨h1.trans h2.symm, fun he => ?_⟩
        have hlt := had.2.2.1
        rw [he] at hlt
        exact lt_irrefl _ hlt
      let kp := kOf p hp'
      let kq := kOf q hq'
      let jp : Fin v := ⟨kp + 1, hkp⟩
      let jq : Fin v := ⟨kq + 1, hkq⟩
      have htag_p : tag p = if p.1.2 = pt jp then (jp, 0) else if p.2.2 = pt jp then (jp, 1) else (jp, 2) := by
        simp [tag, hp', kp, jp]
      have htag_q : tag q = if q.1.2 = pt jq then (jq, 0) else if q.2.2 = pt jq then (jq, 1) else (jq, 2) := by
        simp [tag, hq', kq, jq]
      rw [htag_p, htag_q] at heq
      have hjpq : jp = jq := by
        split_ifs at heq <;> exact congrArg Prod.fst heq
      have hk_eq : kp = kq := by
        have := congrArg Fin.val hjpq
        dsimp [jp, jq] at this
        omega
      have hadj_cast : ∀ {k₁ k₂ : ℕ} (h1 : k₁ + 1 < v) (h2 : k₂ + 1 < v) (e₁ e₂ : Edge),
          k₁ = k₂ → AdjSlab k₁ h1 e₁ e₂ → AdjSlab k₂ h2 e₁ e₂ := by
        rintro k _ h1 h2 e₁ e₂ rfl h
        exact h
      have hadj_q' : AdjSlab kp hkp q.1 q.2 := hadj_cast hkq hkp q.1 q.2 hk_eq.symm hadj_q
      have hnot_both_p : ¬ (p.1.2 = pt jp ∧ p.2.2 = pt jp) := by
        rintro ⟨h1, h2⟩
        exact hp_same_left.2 (Prod.ext hp_same_left.1 (h1.trans h2.symm))
      have hnot_both_q : ¬ (q.1.2 = pt jp ∧ q.2.2 = pt jp) := by
        rintro ⟨h1, h2⟩
        exact hq_same_left.2 (Prod.ext hq_same_left.1 (h1.trans h2.symm))
      have hcase2_straddle : ∀ (r : Edge × Edge) (hr : r ∈ T1),
          kOf r hr = kp → r.1.2 ≠ pt jp → r.2.2 ≠ pt jp →
          evalEdge r.1 (px jp) < (pt jp).2 ∧ (pt jp).2 < evalEdge r.2 (px jp) := by
        intro r hr hkr hr1 hr2
        obtain ⟨hkr_lt, hadj_r, hmax_r⟩ := hkOf_spec r hr
        have hadj_r' : AdjSlab kp hkp r.1 r.2 := hadj_cast hkr_lt hkp r.1 r.2 hkr hadj_r
        have hjp_next : jp.1 + 1 < v := by
          obtain ⟨hr1E, _, h1R⟩ := mem_filter.mp hadj_r'.1
          obtain ⟨j2, hj2⟩ := hpt_surj r.1.2 (hE_mem r.1 hr1E).2.1
          have hj_lt : jp < j2 := hpx_strict.lt_iff_lt.mp (by
            rw [← hpt_x j2, hj2]
            exact lt_of_le_of_ne h1R fun h =>
              hr1 (hpt_eq_of_x jp r.1.2 (hE_mem r.1 hr1E).2.1 h.symm))
          have := j2.2
          change kp + 1 < j2.1 at hj_lt
          change kp + 1 + 1 < v
          omega
        have hr1_next : r.1 ∈ slabA jp.1 hjp_next := by
          obtain ⟨hr1E, h1L, h1R⟩ := mem_filter.mp hadj_r'.1
          obtain ⟨j2, hj2⟩ := hpt_surj r.1.2 (hE_mem r.1 hr1E).2.1
          have hj_lt : jp < j2 := hpx_strict.lt_iff_lt.mp (by
            rw [← hpt_x j2, hj2]
            exact lt_of_le_of_ne h1R fun h =>
              hr1 (hpt_eq_of_x jp r.1.2 (hE_mem r.1 hr1E).2.1 h.symm))
          refine mem_filter.mpr ⟨hr1E, h1L.trans (hslab_lt kp hkp).le, ?_⟩
          rw [← hj2, hpt_x]
          exact hpx_strict.monotone hj_lt
        have hr2_next : r.2 ∈ slabA jp.1 hjp_next := by
          obtain ⟨hr2E, h2L, h2R⟩ := mem_filter.mp hadj_r'.2.1
          obtain ⟨j2, hj2⟩ := hpt_surj r.2.2 (hE_mem r.2 hr2E).2.1
          have hj_lt : jp < j2 := hpx_strict.lt_iff_lt.mp (by
            rw [← hpt_x j2, hj2]
            exact lt_of_le_of_ne h2R fun h =>
              hr2 (hpt_eq_of_x jp r.2.2 (hE_mem r.2 hr2E).2.1 h.symm))
          refine mem_filter.mpr ⟨hr2E, h2L.trans (hslab_lt kp hkp).le, ?_⟩
          rw [← hj2, hpt_x]
          exact hpx_strict.monotone hj_lt
        have hstrict_jp : evalEdge r.1 (px jp) < evalEdge r.2 (px jp) :=
          hbdry_right_strict kp hkp hadj_r'.1 hadj_r'.2.1 hadj_r'.2.2.1 (Or.inl hr1)
        have hlt_mid_next : evalEdge r.1 (mid jp.1 hjp_next) < evalEdge r.2 (mid jp.1 hjp_next) := by
          have hne : r.1 ≠ r.2 := fun h => by rw [h] at hstrict_jp; exact lt_irrefl _ hstrict_jp
          have hm1 : px ⟨jp.1, by omega⟩ < mid jp.1 hjp_next := by
            dsimp [mid]; linarith [hslab_lt jp.1 hjp_next]
          have hm2 : mid jp.1 hjp_next < px ⟨jp.1 + 1, hjp_next⟩ := by
            dsimp [mid]; linarith [hslab_lt jp.1 hjp_next]
          have hne_mid := hslab_ne jp.1 hjp_next hr1_next hr2_next hne (mid jp.1 hjp_next) hm1 hm2
          rcases lt_or_gt_of_ne hne_mid with h | h
          · exact h
          · exfalso
            have hle := (hslab_order jp.1 hjp_next hr2_next hr1_next h).2.1
            have : px ⟨jp.1, by omega⟩ = px jp := rfl
            rw [this] at hle
            linarith
        have hnot_adj_next : ¬ AdjSlab jp.1 hjp_next r.1 r.2 := fun h => by
          have := hmax_r jp.1 hjp_next h
          change kp + 1 ≤ kOf r hr at this
          omega
        have hex_mid : ∃ e₃ ∈ slabA jp.1 hjp_next,
            evalEdge r.1 (mid jp.1 hjp_next) < evalEdge e₃ (mid jp.1 hjp_next) ∧
            evalEdge e₃ (mid jp.1 hjp_next) < evalEdge r.2 (mid jp.1 hjp_next) := by
          by_contra hno
          push Not at hno
          exact hnot_adj_next ⟨hr1_next, hr2_next, hlt_mid_next,
            fun e he ⟨h1, h2⟩ => (not_lt_of_ge (hno e he h1)) h2⟩
        obtain ⟨e₃, he₃A, he₃_1, he₃_2⟩ := hex_mid
        have he₃_start : e₃.1 = pt jp := by
          by_contra hne_start
          obtain ⟨he₃E, h3L, h3R⟩ := mem_filter.mp he₃A
          have h3_lt : e₃.1.1 < px jp := lt_of_le_of_ne h3L fun h =>
            hne_start (hpt_eq_of_x jp e₃.1 (hE_mem e₃ he₃E).1 h)
          obtain ⟨i3, hi3⟩ := hpt_surj e₃.1 (hE_mem e₃ he₃E).1
          have hi3_lt : i3 < jp := hpx_strict.lt_iff_lt.mp (by rw [← hpt_x i3, hi3]; exact h3_lt)
          have h3_le_kp : e₃.1.1 ≤ px ⟨kp, by omega⟩ := by
            rw [← hi3, hpt_x]
            exact hpx_strict.monotone (show i3 ≤ ⟨kp, by omega⟩ from Nat.le_of_lt_succ hi3_lt)
          have he₃_prev : e₃ ∈ slabA kp hkp :=
            mem_filter.mpr ⟨he₃E, h3_le_kp, (hslab_lt jp.1 hjp_next).le.trans h3R⟩
          have hr1_ne_start : r.1.1 ≠ pt jp := by
            intro h
            have h1L := (mem_filter.mp hadj_r'.1).2.1
            have := hslab_lt kp hkp
            rw [h, hpt_x] at h1L
            linarith
          have hr2_ne_start : r.2.1 ≠ pt jp := by
            intro h
            have h2L := (mem_filter.mp hadj_r'.2.1).2.1
            have := hslab_lt kp hkp
            rw [h, hpt_x] at h2L
            linarith
          have h13 : evalEdge r.1 (px jp) < evalEdge e₃ (px jp) :=
            hbdry_left_strict jp.1 hjp_next hr1_next he₃A he₃_1 (Or.inl hr1_ne_start)
          have h32 : evalEdge e₃ (px jp) < evalEdge r.2 (px jp) :=
            hbdry_left_strict jp.1 hjp_next he₃A hr2_next he₃_2 (Or.inr hr2_ne_start)
          have h13_prev : evalEdge r.1 (mid kp hkp) < evalEdge e₃ (mid kp hkp) := by
            have hne : r.1 ≠ e₃ := fun h => by rw [h] at h13; exact lt_irrefl _ h13
            have hm1 : px ⟨kp, by omega⟩ < mid kp hkp := by dsimp [mid]; linarith [hslab_lt kp hkp]
            have hm2 : mid kp hkp < px jp := by dsimp [mid]; linarith [hslab_lt kp hkp]
            rcases lt_or_gt_of_ne (hslab_ne kp hkp hadj_r'.1 he₃_prev hne (mid kp hkp) hm1 hm2) with h | h
            · exact h
            · exfalso
              have hle := (hslab_order kp hkp he₃_prev hadj_r'.1 h).2.2
              linarith
          have h32_prev : evalEdge e₃ (mid kp hkp) < evalEdge r.2 (mid kp hkp) := by
            have hne : e₃ ≠ r.2 := fun h => by rw [h] at h32; exact lt_irrefl _ h32
            have hm1 : px ⟨kp, by omega⟩ < mid kp hkp := by dsimp [mid]; linarith [hslab_lt kp hkp]
            have hm2 : mid kp hkp < px jp := by dsimp [mid]; linarith [hslab_lt kp hkp]
            rcases lt_or_gt_of_ne (hslab_ne kp hkp he₃_prev hadj_r'.2.1 hne (mid kp hkp) hm1 hm2) with h | h
            · exact h
            · exfalso
              have hle := (hslab_order kp hkp hadj_r'.2.1 he₃_prev h).2.2
              linarith
          exact hadj_r'.2.2.2 e₃ he₃_prev ⟨h13_prev, h32_prev⟩
        have hr1_ne_start : r.1.1 ≠ pt jp := by
          intro h
          have h1L := (mem_filter.mp hadj_r'.1).2.1
          rw [h, hpt_x] at h1L
          linarith [hslab_lt kp hkp]
        have hr2_ne_start : r.2.1 ≠ pt jp := by
          intro h
          have h2L := (mem_filter.mp hadj_r'.2.1).2.1
          rw [h, hpt_x] at h2L
          linarith [hslab_lt kp hkp]
        have he₃_val : evalEdge e₃ (px jp) = (pt jp).2 := by
          rw [← hpt_x jp, ← he₃_start, evalEdge_left (hE_mem e₃ (mem_filter.mp he₃A).1).2.2]
        have h13 := hbdry_left_strict jp.1 hjp_next hr1_next he₃A he₃_1 (Or.inl hr1_ne_start)
        have h32 := hbdry_left_strict jp.1 hjp_next he₃A hr2_next he₃_2 (Or.inr hr2_ne_start)
        rw [show px ⟨jp.1, by omega⟩ = px jp from rfl, he₃_val] at h13 h32
        exact ⟨h13, h32⟩
      have huniq_right_pair : ∀ (a₁ a₂ b₁ b₂ : Edge),
          AdjSlab kp hkp a₁ a₂ → AdjSlab kp hkp b₁ b₂ → a₁ = b₁ → a₂ = b₂ := by
        intro a₁ a₂ b₁ b₂ ha hb h1
        subst h1
        by_contra hne
        have hm1 : px ⟨kp, by omega⟩ < mid kp hkp := by dsimp [mid]; linarith [hslab_lt kp hkp]
        have hm2 : mid kp hkp < px jp := by dsimp [mid]; linarith [hslab_lt kp hkp]
        rcases lt_or_gt_of_ne (hslab_ne kp hkp ha.2.1 hb.2.1 hne (mid kp hkp) hm1 hm2) with h | h
        · exact hb.2.2.2 a₂ ha.2.1 ⟨ha.2.2.1, h⟩
        · exact ha.2.2.2 b₂ hb.2.1 ⟨hb.2.2.1, h⟩
      have huniq_left_pair : ∀ (a₁ a₂ b₁ b₂ : Edge),
          AdjSlab kp hkp a₁ a₂ → AdjSlab kp hkp b₁ b₂ → a₂ = b₂ → a₁ = b₁ := by
        intro a₁ a₂ b₁ b₂ ha hb h2
        subst h2
        by_contra hne
        have hm1 : px ⟨kp, by omega⟩ < mid kp hkp := by dsimp [mid]; linarith [hslab_lt kp hkp]
        have hm2 : mid kp hkp < px jp := by dsimp [mid]; linarith [hslab_lt kp hkp]
        rcases lt_or_gt_of_ne (hslab_ne kp hkp ha.1 hb.1 hne (mid kp hkp) hm1 hm2) with h | h
        · exact ha.2.2.2 b₁ hb.1 ⟨h, hb.2.2.1⟩
        · exact hb.2.2.2 a₁ ha.1 ⟨h, ha.2.2.1⟩
      have htag_snd : (if p.1.2 = pt jp then (0 : Fin 3) else if p.2.2 = pt jp then 1 else 2) =
          (if q.1.2 = pt jp then (0 : Fin 3) else if q.2.2 = pt jp then 1 else 2) := by
        have hsnd := congrArg Prod.snd heq
        rw [← hjpq] at hsnd
        split_ifs at hsnd ⊢ <;> exact hsnd
      by_cases hp1 : p.1.2 = pt jp
      · have hq1 : q.1.2 = pt jp := by
          by_contra hq1'
          rw [if_pos hp1, if_neg hq1'] at htag_snd
          split_ifs at htag_snd <;> exact absurd htag_snd (by decide)
        have hp2 : p.2.2 ≠ pt jp := fun h => hnot_both_p ⟨hp1, h⟩
        have hq2 : q.2.2 ≠ pt jp := fun h => hnot_both_q ⟨hq1, h⟩
        have he1 : p.1 = q.1 := by
          by_contra hne
          have hm1 : px ⟨kp, by omega⟩ < mid kp hkp := by dsimp [mid]; linarith [hslab_lt kp hkp]
          have hm2 : mid kp hkp < px jp := by dsimp [mid]; linarith [hslab_lt kp hkp]
          have hv_p1 : evalEdge p.1 (px jp) = (pt jp).2 := by
            rw [← hpt_x jp, ← hp1, evalEdge_right (hE_mem p.1 (mem_filter.mp hadj_p.1).1).2.2]
          have hv_q1 : evalEdge q.1 (px jp) = (pt jp).2 := by
            rw [← hpt_x jp, ← hq1, evalEdge_right (hE_mem q.1 (mem_filter.mp hadj_q'.1).1).2.2]
          rcases lt_or_gt_of_ne (hslab_ne kp hkp hadj_p.1 hadj_q'.1 hne (mid kp hkp) hm1 hm2) with h | h
          · have hp2_le : evalEdge p.2 (mid kp hkp) ≤ evalEdge q.1 (mid kp hkp) := by
              by_contra hlt
              push Not at hlt
              exact hadj_p.2.2.2 q.1 hadj_q'.1 ⟨h, hlt⟩
            have hp2_ne : p.2 ≠ q.1 := fun h => hp2 (h ▸ hq1)
            have hp2_lt : evalEdge p.2 (mid kp hkp) < evalEdge q.1 (mid kp hkp) :=
              lt_of_le_of_ne hp2_le (hslab_ne kp hkp hadj_p.2.1 hadj_q'.1 hp2_ne (mid kp hkp) hm1 hm2)
            have hlt1 := hbdry_right_strict kp hkp hadj_p.1 hadj_p.2.1 hadj_p.2.2.1 (Or.inr hp2)
            have hle2 := (hslab_order kp hkp hadj_p.2.1 hadj_q'.1 hp2_lt).2.2
            linarith
          · have hq2_le : evalEdge q.2 (mid kp hkp) ≤ evalEdge p.1 (mid kp hkp) := by
              by_contra hlt
              push Not at hlt
              exact hadj_q'.2.2.2 p.1 hadj_p.1 ⟨h, hlt⟩
            have hq2_ne : q.2 ≠ p.1 := fun h => hq2 (h ▸ hp1)
            have hq2_lt : evalEdge q.2 (mid kp hkp) < evalEdge p.1 (mid kp hkp) :=
              lt_of_le_of_ne hq2_le (hslab_ne kp hkp hadj_q'.2.1 hadj_p.1 hq2_ne (mid kp hkp) hm1 hm2)
            have hlt1 := hbdry_right_strict kp hkp hadj_q'.1 hadj_q'.2.1 hadj_q'.2.2.1 (Or.inr hq2)
            have hle2 := (hslab_order kp hkp hadj_q'.2.1 hadj_p.1 hq2_lt).2.2
            linarith
        exact Prod.ext he1 (huniq_right_pair p.1 p.2 q.1 q.2 hadj_p hadj_q' he1)
      · by_cases hp2 : p.2.2 = pt jp
        · have hq1 : q.1.2 ≠ pt jp := by
            intro hq1'
            rw [if_neg hp1, if_pos hp2, if_pos hq1'] at htag_snd
            exact absurd htag_snd (by decide)
          have hq2 : q.2.2 = pt jp := by
            by_contra hq2'
            rw [if_neg hp1, if_pos hp2, if_neg hq1, if_neg hq2'] at htag_snd
            exact absurd htag_snd (by decide)
          have he2 : p.2 = q.2 := by
            by_contra hne
            have hm1 : px ⟨kp, by omega⟩ < mid kp hkp := by dsimp [mid]; linarith [hslab_lt kp hkp]
            have hm2 : mid kp hkp < px jp := by dsimp [mid]; linarith [hslab_lt kp hkp]
            have hv_p2 : evalEdge p.2 (px jp) = (pt jp).2 := by
              rw [← hpt_x jp, ← hp2, evalEdge_right (hE_mem p.2 (mem_filter.mp hadj_p.2.1).1).2.2]
            have hv_q2 : evalEdge q.2 (px jp) = (pt jp).2 := by
              rw [← hpt_x jp, ← hq2, evalEdge_right (hE_mem q.2 (mem_filter.mp hadj_q'.2.1).1).2.2]
            rcases lt_or_gt_of_ne (hslab_ne kp hkp hadj_p.2.1 hadj_q'.2.1 hne (mid kp hkp) hm1 hm2) with h | h
            · have hq1_ge : evalEdge p.2 (mid kp hkp) ≤ evalEdge q.1 (mid kp hkp) := by
                by_contra hlt
                push Not at hlt
                exact hadj_q'.2.2.2 p.2 hadj_p.2.1 ⟨hlt, h⟩
              have hq1_ne : p.2 ≠ q.1 := fun h => hq1 (h ▸ hp2)
              have hq1_lt : evalEdge p.2 (mid kp hkp) < evalEdge q.1 (mid kp hkp) :=
                lt_of_le_of_ne hq1_ge (hslab_ne kp hkp hadj_p.2.1 hadj_q'.1 hq1_ne (mid kp hkp) hm1 hm2)
              have hle1 := (hslab_order kp hkp hadj_p.2.1 hadj_q'.1 hq1_lt).2.2
              have hlt2 := hbdry_right_strict kp hkp hadj_q'.1 hadj_q'.2.1 hadj_q'.2.2.1 (Or.inl hq1)
              linarith
            · have hp1_ge : evalEdge q.2 (mid kp hkp) ≤ evalEdge p.1 (mid kp hkp) := by
                by_contra hlt
                push Not at hlt
                exact hadj_p.2.2.2 q.2 hadj_q'.2.1 ⟨hlt, h⟩
              have hp1_ne : q.2 ≠ p.1 := fun h => hp1 (h ▸ hq2)
              have hp1_lt : evalEdge q.2 (mid kp hkp) < evalEdge p.1 (mid kp hkp) :=
                lt_of_le_of_ne hp1_ge (hslab_ne kp hkp hadj_q'.2.1 hadj_p.1 hp1_ne (mid kp hkp) hm1 hm2)
              have hle1 := (hslab_order kp hkp hadj_q'.2.1 hadj_p.1 hp1_lt).2.2
              have hlt2 := hbdry_right_strict kp hkp hadj_p.1 hadj_p.2.1 hadj_p.2.2.1 (Or.inl hp1)
              linarith
          exact Prod.ext (huniq_left_pair p.1 p.2 q.1 q.2 hadj_p hadj_q' he2) he2
        · have hq1 : q.1.2 ≠ pt jp := by
            intro hq1'
            rw [if_neg hp1, if_neg hp2, if_pos hq1'] at htag_snd
            exact absurd htag_snd (by decide)
          have hq2 : q.2.2 ≠ pt jp := by
            intro hq2'
            rw [if_neg hp1, if_neg hp2, if_neg hq1, if_pos hq2'] at htag_snd
            exact absurd htag_snd (by decide)
          obtain ⟨hp_lo, hp_hi⟩ := hcase2_straddle p hp' rfl hp1 hp2
          obtain ⟨hq_lo, hq_hi⟩ := hcase2_straddle q hq' hk_eq.symm hq1 hq2
          have he1 : p.1 = q.1 := by
            by_contra hne
            have hm1 : px ⟨kp, by omega⟩ < mid kp hkp := by dsimp [mid]; linarith [hslab_lt kp hkp]
            have hm2 : mid kp hkp < px jp := by dsimp [mid]; linarith [hslab_lt kp hkp]
            rcases lt_or_gt_of_ne (hslab_ne kp hkp hadj_p.1 hadj_q'.1 hne (mid kp hkp) hm1 hm2) with h | h
            · have hp2_le : evalEdge p.2 (mid kp hkp) ≤ evalEdge q.1 (mid kp hkp) := by
                by_contra hlt
                push Not at hlt
                exact hadj_p.2.2.2 q.1 hadj_q'.1 ⟨h, hlt⟩
              have hle : evalEdge p.2 (px jp) ≤ evalEdge q.1 (px jp) := by
                rcases eq_or_lt_of_le hp2_le with he | hlt
                · have : p.2 = q.1 := by
                    by_contra hne'
                    exact hslab_ne kp hkp hadj_p.2.1 hadj_q'.1 hne' (mid kp hkp) hm1 hm2 he
                  rw [this]
                · exact (hslab_order kp hkp hadj_p.2.1 hadj_q'.1 hlt).2.2
              linarith
            · have hq2_le : evalEdge q.2 (mid kp hkp) ≤ evalEdge p.1 (mid kp hkp) := by
                by_contra hlt
                push Not at hlt
                exact hadj_q'.2.2.2 p.1 hadj_p.1 ⟨h, hlt⟩
              have hle : evalEdge q.2 (px jp) ≤ evalEdge p.1 (px jp) := by
                rcases eq_or_lt_of_le hq2_le with he | hlt
                · have : q.2 = p.1 := by
                    by_contra hne'
                    exact hslab_ne kp hkp hadj_q'.2.1 hadj_p.1 hne' (mid kp hkp) hm1 hm2 he
                  rw [this]
                · exact (hslab_order kp hkp hadj_q'.2.1 hadj_p.1 hlt).2.2
              linarith
          exact Prod.ext he1 (huniq_right_pair p.1 p.2 q.1 q.2 hadj_p hadj_q' he1)
    have hcard := card_le_card_of_injOn tag (fun _ _ => mem_univ _) htag_inj
      (s := T1) (t := (univ : Finset (Fin v × Fin 3)))
    simpa [mul_comm] using hcard
  omega

private def isCross (e₁ e₂ : Edge) : Prop :=
  e₁ ≠ e₂ ∧ ∃ x : ℝ,
    e₁.1.1 < x ∧ x < e₁.2.1 ∧ e₂.1.1 < x ∧ x < e₂.2.1 ∧ evalEdge e₁ x = evalEdge e₂ x

private noncomputable def crossings (E : Finset Edge) : Finset (Edge × Edge) :=
  (E ×ˢ E).filter fun p => isCross p.1 p.2

private lemma linear_crossing_bound
    (Q : Finset P2) (hx_inj : ∀ p ∈ Q, ∀ q ∈ Q, p.1 = q.1 → p = q)
    (E : Finset Edge)
    (hE_mem : ∀ e ∈ E, e.1 ∈ Q ∧ e.2 ∈ Q ∧ e.1.1 < e.2.1)
    (hE_no_vert : ∀ e ∈ E, ∀ p ∈ Q, e.1.1 < p.1 → p.1 < e.2.1 → evalEdge e p.1 ≠ p.2) :
    E.card ≤ 4 * Q.card + (crossings E).card := by
  induction hn : E.card generalizing E with
  | zero => simp
  | succ m ih =>
    by_cases hcr : (crossings E).Nonempty
    · obtain ⟨⟨e₁, e₂⟩, hmem⟩ := hcr
      obtain ⟨hprod, hcross⟩ := mem_filter.mp hmem
      have he₁E : e₁ ∈ E := (mem_product.mp hprod).1
      let E' := E.erase e₁
      have hE'_card : E'.card = m := by
        rw [card_erase_of_mem he₁E, hn]; omega
      have hE'_sub : E' ⊆ E := erase_subset e₁ E
      have hcr_sub : crossings E' ⊆ (crossings E).erase (e₁, e₂) := by
        intro p hp
        obtain ⟨hp_prod, hp_cr⟩ := mem_filter.mp hp
        obtain ⟨hp1, hp2⟩ := mem_product.mp hp_prod
        have hp_ne : p ≠ (e₁, e₂) := fun h => by
          rw [h] at hp1
          exact (mem_erase.mp hp1).1 rfl
        exact mem_erase.mpr ⟨hp_ne, mem_filter.mpr
          ⟨mem_product.mpr ⟨hE'_sub hp1, hE'_sub hp2⟩, hp_cr⟩⟩
      have hcr_lt : (crossings E').card < (crossings E).card := by
        have h1 := card_le_card hcr_sub
        rw [card_erase_of_mem hmem] at h1
        have hpos : 0 < (crossings E).card := card_pos.mpr ⟨(e₁, e₂), hmem⟩
        omega
      have hih := ih E' (fun e he => hE_mem e (hE'_sub he))
        (fun e he => hE_no_vert e (hE'_sub he)) hE'_card
      omega
    · rw [not_nonempty_iff_eq_empty] at hcr
      have hno_cross : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → ∀ x : ℝ,
          e₁.1.1 < x → x < e₁.2.1 → e₂.1.1 < x → x < e₂.2.1 → evalEdge e₁ x ≠ evalEdge e₂ x := by
        intro e₁ he₁ e₂ he₂ hne x h1 h2 h3 h4 heq
        have hmem : (e₁, e₂) ∈ crossings E :=
          mem_filter.mpr ⟨mem_product.mpr ⟨he₁, he₂⟩, hne, x, h1, h2, h3, h4, heq⟩
        rw [hcr] at hmem
        exact notMem_empty _ hmem
      have hb := sweep_edge_bound Q hx_inj E hE_mem hE_no_vert hno_cross
      omega

private lemma crossing_four_endpoints
    (Q : Finset P2) (E : Finset Edge)
    (hE_mem : ∀ e ∈ E, e.1 ∈ Q ∧ e.2 ∈ Q ∧ e.1.1 < e.2.1)
    (hE_no_vert : ∀ e ∈ E, ∀ p ∈ Q, e.1.1 < p.1 → p.1 < e.2.1 → evalEdge e p.1 ≠ p.2)
    {e₁ e₂ : Edge} (he₁ : e₁ ∈ E) (he₂ : e₂ ∈ E) (hcr : isCross e₁ e₂) :
    ({e₁.1, e₁.2, e₂.1, e₂.2} : Finset P2).card = 4 := by
  obtain ⟨hne, x, h1L, h1R, h2L, h2R, heq⟩ := hcr
  obtain ⟨h11Q, h12Q, h1lt⟩ := hE_mem e₁ he₁
  obtain ⟨h21Q, h22Q, h2lt⟩ := hE_mem e₂ he₂
  have h12 : e₁.1 ≠ e₁.2 := fun h => by rw [h] at h1lt; exact lt_irrefl _ h1lt
  have h34 : e₂.1 ≠ e₂.2 := fun h => by rw [h] at h2lt; exact lt_irrefl _ h2lt
  have h14 : e₁.1 ≠ e₂.2 := fun h => by rw [h] at h1L; linarith
  have h23 : e₁.2 ≠ e₂.1 := fun h => by rw [h] at h1R; linarith
  have h13 : e₁.1 ≠ e₂.1 := by
    intro h
    have hev_all : ∀ t : ℝ, evalEdge e₁ t = evalEdge e₂ t :=
      evalEdge_eq_of_two_points h1lt h2lt (by linarith : e₁.1.1 ≠ x)
        (by rw [evalEdge_left h1lt, h, evalEdge_left h2lt]) heq
    rcases lt_trichotomy e₁.2.1 e₂.2.1 with hlt | heqx | hgt
    · exact hE_no_vert e₂ he₂ e₁.2 h12Q (by rw [← h]; exact h1lt) hlt
        ((hev_all e₁.2.1).symm.trans (evalEdge_right h1lt))
    · have heqy : e₁.2.2 = e₂.2.2 := by
        rw [← evalEdge_right h1lt, hev_all e₁.2.1, heqx, evalEdge_right h2lt]
      exact hne (Prod.ext h (Prod.ext heqx heqy))
    · exact hE_no_vert e₁ he₁ e₂.2 h22Q (by rw [h]; exact h2lt) hgt
        ((hev_all e₂.2.1).trans (evalEdge_right h2lt))
  have h24 : e₁.2 ≠ e₂.2 := by
    intro h
    have hev_all : ∀ t : ℝ, evalEdge e₁ t = evalEdge e₂ t :=
      evalEdge_eq_of_two_points h1lt h2lt (by linarith : x ≠ e₁.2.1) heq
        (by rw [evalEdge_right h1lt, h, evalEdge_right h2lt])
    rcases lt_trichotomy e₁.1.1 e₂.1.1 with hlt | heqx | hgt
    · exact hE_no_vert e₁ he₁ e₂.1 h21Q hlt (by rw [h]; exact h2lt)
        ((hev_all e₂.1.1).trans (evalEdge_left h2lt))
    · have heqy : e₁.1.2 = e₂.1.2 := by
        rw [← evalEdge_left h1lt, hev_all e₁.1.1, heqx, evalEdge_left h2lt]
      exact hne (Prod.ext (Prod.ext heqx heqy) h)
    · exact hE_no_vert e₂ he₂ e₁.1 h11Q hgt (by rw [← h]; exact h1lt)
        ((hev_all e₁.1.1).symm.trans (evalEdge_left h1lt))
  simp [h12, h13, h14, h23, h24, h34]

private lemma bernoulli_subset_sum {α : Type*} [DecidableEq α]
    (Q K : Finset α) (hKQ : K ⊆ Q) (p : ℝ) :
    ∑ S ∈ Q.powerset.filter (fun S => K ⊆ S),
      p ^ S.card * (1 - p) ^ (Q.card - S.card) = p ^ K.card := by
  have htot : ∀ R : Finset α,
      ∑ T ∈ R.powerset, p ^ T.card * (1 - p) ^ (R.card - T.card) = 1 := by
    intro R
    induction R using Finset.induction_on with
    | empty => simp
    | @insert a R ha ih =>
      rw [powerset_insert, sum_union]
      · rw [card_insert_of_notMem ha, sum_image]
        · have h1 : ∑ T ∈ R.powerset,
              p ^ (insert a T).card * (1 - p) ^ (R.card + 1 - (insert a T).card) =
              p * ∑ T ∈ R.powerset, p ^ T.card * (1 - p) ^ (R.card - T.card) := by
            rw [mul_sum]
            refine sum_congr rfl fun T hT => ?_
            have haT : a ∉ T := fun h => ha (mem_powerset.mp hT h)
            rw [card_insert_of_notMem haT, pow_succ', Nat.add_sub_add_right]
            ring
          have h2 : ∑ T ∈ R.powerset,
              p ^ T.card * (1 - p) ^ (R.card + 1 - T.card) =
              (1 - p) * ∑ T ∈ R.powerset, p ^ T.card * (1 - p) ^ (R.card - T.card) := by
            rw [mul_sum]
            refine sum_congr rfl fun T hT => ?_
            have hle : T.card ≤ R.card := card_le_card (mem_powerset.mp hT)
            rw [show R.card + 1 - T.card = (R.card - T.card) + 1 by omega, pow_succ']
            ring
          rw [h1, h2, ih]
          ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha1 : a ∉ T₁ := fun h => ha (mem_powerset.mp (mem_coe.mp hT₁) h)
          have ha2 : a ∉ T₂ := fun h => ha (mem_powerset.mp (mem_coe.mp hT₂) h)
          have := congrArg (fun s => s.erase a) heq
          simpa [erase_insert ha1, erase_insert ha2] using this
      · refine disjoint_left.mpr fun T hT1 hT2 => ?_
        obtain ⟨U, _, rfl⟩ := mem_image.mp hT2
        exact ha (mem_powerset.mp hT1 (mem_insert_self a U))
  let R := Q \ K
  have hcard_Q : Q.card = K.card + R.card := by
    have := card_sdiff_add_card_eq_card hKQ
    dsimp only [R]
    omega
  have hsum_eq : ∑ S ∈ Q.powerset.filter (fun S => K ⊆ S),
      p ^ S.card * (1 - p) ^ (Q.card - S.card) =
      ∑ T ∈ R.powerset, p ^ (K.card + T.card) * (1 - p) ^ (R.card - T.card) := by
    refine sum_bij (fun S _ => S \ K) ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSQ, _⟩ := mem_filter.mp hS
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp hSQ) Subset.rfl)
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (mem_filter.mp hS₁).2
      have h2 := (mem_filter.mp hS₂).2
      rw [← sdiff_union_of_subset h1, ← sdiff_union_of_subset h2, heq]
    · intro T hT
      have hTR : T ⊆ R := mem_powerset.mp hT
      have hdisj : Disjoint T K := disjoint_of_subset_left hTR sdiff_disjoint
      refine ⟨T ∪ K, mem_filter.mpr ⟨mem_powerset.mpr (union_subset (hTR.trans sdiff_subset) hKQ),
        subset_union_right⟩, ?_⟩
      ext x
      rw [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxT | hxK, hxnotK⟩
        · exact hxT
        · exact (hxnotK hxK).elim
      · intro hxT
        exact ⟨Or.inl hxT, fun hxK => disjoint_left.mp hdisj hxT hxK⟩
    · intro S hS
      have hKS := (mem_filter.mp hS).2
      have hS_card : S.card = K.card + (S \ K).card := by
        have := card_sdiff_add_card_eq_card hKS
        omega
      rw [hS_card, hcard_Q, Nat.add_sub_add_left]
  rw [hsum_eq]
  have hfactor : ∑ T ∈ R.powerset, p ^ (K.card + T.card) * (1 - p) ^ (R.card - T.card) =
      p ^ K.card * ∑ T ∈ R.powerset, p ^ T.card * (1 - p) ^ (R.card - T.card) := by
    rw [mul_sum]
    refine sum_congr rfl fun T _ => ?_
    rw [pow_add, mul_assoc]
  rw [hfactor, htot R, mul_one]

private lemma crossing_lemma
    (Q : Finset P2) (hx_inj : ∀ p ∈ Q, ∀ q ∈ Q, p.1 = q.1 → p = q)
    (E : Finset Edge)
    (hE_mem : ∀ e ∈ E, e.1 ∈ Q ∧ e.2 ∈ Q ∧ e.1.1 < e.2.1)
    (hE_no_vert : ∀ e ∈ E, ∀ p ∈ Q, e.1.1 < p.1 → p.1 < e.2.1 → evalEdge e p.1 ≠ p.2)
    (hlarge : 8 * Q.card ≤ E.card) :
    (E.card : ℝ) ^ 3 ≤ 128 * (Q.card : ℝ) ^ 2 * ((crossings E).card : ℝ) := by
  by_cases hQ0 : Q.card = 0
  · have hE0 : E = ∅ := by
      ext e
      simp only [notMem_empty, iff_false]
      intro he
      have := (hE_mem e he).1
      rw [card_eq_zero.mp hQ0] at this
      exact notMem_empty _ this
    rw [hE0, card_empty]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  have hQpos : (0 : ℝ) < Q.card := by exact_mod_cast Nat.pos_of_ne_zero hQ0
  have hEpos : (0 : ℝ) < E.card := by
    have : (8 : ℝ) * Q.card ≤ E.card := by exact_mod_cast hlarge
    linarith
  let p : ℝ := 8 * (Q.card : ℝ) / (E.card : ℝ)
  have hp0 : 0 < p := div_pos (by positivity) hEpos
  have hp1 : p ≤ 1 := (div_le_one hEpos).mpr (by exact_mod_cast hlarge)
  let w : Finset P2 → ℝ := fun S => p ^ S.card * (1 - p) ^ (Q.card - S.card)
  have hw_nonneg : ∀ S : Finset P2, 0 ≤ w S := fun S =>
    mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg (by linarith) _)
  let indE : Finset P2 → Finset Edge := fun S => E.filter fun e => e.1 ∈ S ∧ e.2 ∈ S
  have hineq_S : ∀ S ∈ Q.powerset,
      w S * ((indE S).card : ℝ) ≤
        w S * (4 * (S.card : ℝ) + ((crossings (indE S)).card : ℝ)) := by
    intro S hS
    have hSQ : S ⊆ Q := mem_powerset.mp hS
    have hlin := linear_crossing_bound S
      (fun a ha b hb => hx_inj a (hSQ ha) b (hSQ hb))
      (indE S)
      (fun e he => by
        obtain ⟨heE, h1, h2⟩ := mem_filter.mp he
        exact ⟨h1, h2, (hE_mem e heE).2.2⟩)
      (fun e he q hq => hE_no_vert e (mem_filter.mp he).1 q (hSQ hq))
    have hlinR : ((indE S).card : ℝ) ≤ 4 * (S.card : ℝ) + ((crossings (indE S)).card : ℝ) := by
      exact_mod_cast hlin
    exact mul_le_mul_of_nonneg_left hlinR (hw_nonneg S)
  have hsum := sum_le_sum hineq_S
  have hE_exp : ∑ S ∈ Q.powerset, w S * ((indE S).card : ℝ) = p ^ 2 * (E.card : ℝ) := by
    have h1 : ∀ S ∈ Q.powerset,
        w S * ((indE S).card : ℝ) = ∑ e ∈ E, if ({e.1, e.2} : Finset P2) ⊆ S then w S else 0 := by
      intro S _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      exact_mod_cast congrArg Finset.card (by
        ext e
        simp [indE, insert_subset_iff])
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ e ∈ E,
        (∑ S ∈ Q.powerset, if ({e.1, e.2} : Finset P2) ⊆ S then w S else 0) = p ^ 2 := by
      intro e he
      rw [← sum_filter]
      obtain ⟨h1Q, h2Q, hlt⟩ := hE_mem e he
      have hne : e.1 ≠ e.2 := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      have hsub : ({e.1, e.2} : Finset P2) ⊆ Q := insert_subset h1Q (singleton_subset_iff.mpr h2Q)
      rw [bernoulli_subset_sum Q {e.1, e.2} hsub p, card_pair hne]
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]
  have hV_exp : ∑ S ∈ Q.powerset, w S * (S.card : ℝ) = p * (Q.card : ℝ) := by
    have h1 : ∀ S ∈ Q.powerset,
        w S * (S.card : ℝ) = ∑ q ∈ Q, if ({q} : Finset P2) ⊆ S then w S else 0 := by
      intro S hS
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      exact_mod_cast congrArg Finset.card (by
        ext q
        simp only [mem_filter, singleton_subset_iff]
        exact ⟨fun h => ⟨mem_powerset.mp hS h, h⟩, And.right⟩)
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ q ∈ Q,
        (∑ S ∈ Q.powerset, if ({q} : Finset P2) ⊆ S then w S else 0) = p := by
      intro q hq
      rw [← sum_filter]
      rw [bernoulli_subset_sum Q {q} (singleton_subset_iff.mpr hq) p, card_singleton, pow_one]
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]
  have hCr_exp : ∑ S ∈ Q.powerset, w S * ((crossings (indE S)).card : ℝ) =
      p ^ 4 * ((crossings E).card : ℝ) := by
    have h1 : ∀ S ∈ Q.powerset,
        w S * ((crossings (indE S)).card : ℝ) =
          ∑ c ∈ crossings E, if ({c.1.1, c.1.2, c.2.1, c.2.2} : Finset P2) ⊆ S then w S else 0 := by
      intro S _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      congr 1
      exact_mod_cast congrArg Finset.card (by
        ext ⟨e₁, e₂⟩
        simp only [crossings, indE, mem_filter, mem_product, insert_subset_iff, singleton_subset_iff]
        tauto)
    rw [sum_congr rfl h1, sum_comm]
    have h2 : ∀ c ∈ crossings E,
        (∑ S ∈ Q.powerset, if ({c.1.1, c.1.2, c.2.1, c.2.2} : Finset P2) ⊆ S then w S else 0) =
          p ^ 4 := by
      intro c hc
      rw [← sum_filter]
      obtain ⟨hprod, hcr⟩ := mem_filter.mp hc
      obtain ⟨h1E, h2E⟩ := mem_product.mp hprod
      have hsub : ({c.1.1, c.1.2, c.2.1, c.2.2} : Finset P2) ⊆ Q :=
        insert_subset (hE_mem c.1 h1E).1
          (insert_subset (hE_mem c.1 h1E).2.1
            (insert_subset (hE_mem c.2 h2E).1 (singleton_subset_iff.mpr (hE_mem c.2 h2E).2.1)))
      rw [bernoulli_subset_sum Q _ hsub p, crossing_four_endpoints Q E hE_mem hE_no_vert h1E h2E hcr]
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]
  have hrhs_split :
      ∑ S ∈ Q.powerset, w S * (4 * (S.card : ℝ) + ((crossings (indE S)).card : ℝ)) =
        4 * (∑ S ∈ Q.powerset, w S * (S.card : ℝ)) +
          ∑ S ∈ Q.powerset, w S * ((crossings (indE S)).card : ℝ) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S _ => by ring
  rw [hE_exp, hrhs_split, hV_exp, hCr_exp] at hsum
  have hmain : p ^ 2 * (E.card : ℝ) ≤ 4 * (p * (Q.card : ℝ)) + p ^ 4 * ((crossings E).card : ℝ) := hsum
  have hclear : (32 : ℝ) * (Q.card : ℝ) ^ 2 / (E.card : ℝ) ≤
      4096 * (Q.card : ℝ) ^ 4 / (E.card : ℝ) ^ 4 * ((crossings E).card : ℝ) := by
    have hp2 : p ^ 2 * (E.card : ℝ) = 64 * (Q.card : ℝ) ^ 2 / (E.card : ℝ) := by
      dsimp [p]; field_simp [hEpos.ne']; ring
    have hp1' : 4 * (p * (Q.card : ℝ)) = 32 * (Q.card : ℝ) ^ 2 / (E.card : ℝ) := by
      dsimp [p]; field_simp [hEpos.ne']; ring
    have hp4 : p ^ 4 = 4096 * (Q.card : ℝ) ^ 4 / (E.card : ℝ) ^ 4 := by
      dsimp [p]; field_simp [hEpos.ne']; ring
    rw [hp2, hp1', hp4] at hmain
    have hdiff : (64 : ℝ) * (Q.card : ℝ) ^ 2 / (E.card : ℝ) -
        32 * (Q.card : ℝ) ^ 2 / (E.card : ℝ) =
        32 * (Q.card : ℝ) ^ 2 / (E.card : ℝ) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_right hclear (show (0 : ℝ) ≤ (E.card : ℝ) ^ 4 by positivity)
  have hlhs' : 32 * (Q.card : ℝ) ^ 2 / (E.card : ℝ) * (E.card : ℝ) ^ 4 =
      32 * (Q.card : ℝ) ^ 2 * (E.card : ℝ) ^ 3 := by field_simp [hEpos.ne']
  have hrhs' : 4096 * (Q.card : ℝ) ^ 4 / (E.card : ℝ) ^ 4 * ((crossings E).card : ℝ) *
      (E.card : ℝ) ^ 4 = 32 * (Q.card : ℝ) ^ 2 * (128 * (Q.card : ℝ) ^ 2 * ((crossings E).card : ℝ)) := by
    field_simp [hEpos.ne']; ring
  rw [hlhs', hrhs'] at hmul
  exact le_of_mul_le_mul_left hmul (by positivity)

private lemma szemeredi_trotter_lines
    (Q : Finset P2) (hx_inj : ∀ p ∈ Q, ∀ q ∈ Q, p.1 = q.1 → p = q)
    (k : ℕ) (hk : 2 ≤ k)
    (Lines : Finset (ℝ × ℝ))
    (hrich : ∀ L ∈ Lines, k ≤ (Q.filter fun r => r.2 = L.1 * r.1 + L.2).card) :
    (Lines.card : ℝ) ≤
      1024 * (Q.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + 16 * (Q.card : ℝ) / (k : ℝ) := by
  by_cases hL0 : Lines.card = 0
  · rw [hL0, Nat.cast_zero]
    positivity
  have hline_uniq : ∀ L₁ L₂ : ℝ × ℝ, ∀ u w : P2, u.1 ≠ w.1 →
      u.2 = L₁.1 * u.1 + L₁.2 → w.2 = L₁.1 * w.1 + L₁.2 →
      u.2 = L₂.1 * u.1 + L₂.2 → w.2 = L₂.1 * w.1 + L₂.2 → L₁ = L₂ := by
    intro L₁ L₂ u w hne hu1 hw1 hu2 hw2
    have hdiff : (L₁.1 - L₂.1) * (u.1 - w.1) = 0 := by linarith
    have hm : L₁.1 = L₂.1 := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne))
    have hd : L₁.2 = L₂.2 := by rw [hm] at hu1; linarith
    exact Prod.ext hm hd
  have heval_on_line : ∀ (L : ℝ × ℝ) (e : Edge), e.1.1 < e.2.1 →
      e.1.2 = L.1 * e.1.1 + L.2 → e.2.2 = L.1 * e.2.1 + L.2 →
      ∀ x : ℝ, evalEdge e x = L.1 * x + L.2 := by
    intro L e hlt h1 h2 x
    unfold evalEdge
    rw [h1, h2]
    have hne : e.2.1 - e.1.1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  let QL : ℝ × ℝ → Finset P2 := fun L => Q.filter fun r => r.2 = L.1 * r.1 + L.2
  have hQL_sub : ∀ L, QL L ⊆ Q := fun L => filter_subset _ _
  have hQL_xinj : ∀ L, Set.InjOn Prod.fst (QL L : Set P2) := fun L p hp q hq h =>
    hx_inj p (hQL_sub L (mem_coe.mp hp)) q (hQL_sub L (mem_coe.mp hq)) h
  let xsL : ℝ × ℝ → Finset ℝ := fun L => (QL L).image Prod.fst
  have hxsL_card : ∀ L, (xsL L).card = (QL L).card := fun L =>
    card_image_of_injOn (hQL_xinj L)
  let ptL : (L : ℝ × ℝ) → Fin (QL L).card → P2 := fun L i =>
    Classical.choose (mem_image.mp (((xsL L).orderIsoOfFin (hxsL_card L)) i).2)
  have hptL_mem : ∀ L i, ptL L i ∈ QL L := fun L i =>
    (Classical.choose_spec (mem_image.mp (((xsL L).orderIsoOfFin (hxsL_card L)) i).2)).1
  have hptL_x : ∀ L i, (ptL L i).1 = (((xsL L).orderIsoOfFin (hxsL_card L)) i).1 := fun L i =>
    (Classical.choose_spec (mem_image.mp (((xsL L).orderIsoOfFin (hxsL_card L)) i).2)).2
  have hptL_strict : ∀ L, StrictMono (fun i => (ptL L i).1) := fun L i j hij => by
    dsimp only
    rw [hptL_x L i, hptL_x L j]
    exact ((xsL L).orderIsoOfFin (hxsL_card L)).strictMono hij
  have hptL_surj : ∀ L, ∀ q ∈ QL L, ∃ i : Fin (QL L).card, ptL L i = q := by
    intro L q hq
    let iso := (xsL L).orderIsoOfFin (hxsL_card L)
    let i := iso.symm ⟨q.1, mem_image_of_mem Prod.fst hq⟩
    refine ⟨i, hx_inj (ptL L i) (hQL_sub L (hptL_mem L i)) q (hQL_sub L hq) ?_⟩
    rw [hptL_x L i]
    exact congrArg Subtype.val (iso.apply_symm_apply ⟨q.1, mem_image_of_mem Prod.fst hq⟩)
  let edgeOfL : (L : ℝ × ℝ) → Fin ((QL L).card - 1) → Edge :=
    fun L t => (ptL L ⟨t.1, by omega⟩, ptL L ⟨t.1 + 1, by omega⟩)
  let EL : ℝ × ℝ → Finset Edge := fun L => univ.image (edgeOfL L)
  have hEL_card : ∀ L, (EL L).card = (QL L).card - 1 := by
    intro L
    rw [card_image_of_injective]
    · simp
    · intro t₁ t₂ h
      have hf : (ptL L ⟨t₁.1, by omega⟩).1 = (ptL L ⟨t₂.1, by omega⟩).1 :=
        congrArg (fun e : Edge => e.1.1) h
      have hfin : (⟨t₁.1, by omega⟩ : Fin (QL L).card) = ⟨t₂.1, by omega⟩ :=
        (hptL_strict L).injective hf
      exact Fin.ext (by simpa using congrArg Fin.val hfin)
  have hEL_mem : ∀ L, ∀ e ∈ EL L,
      e.1 ∈ QL L ∧ e.2 ∈ QL L ∧ e.1.1 < e.2.1 ∧
      (∀ q ∈ QL L, ¬ (e.1.1 < q.1 ∧ q.1 < e.2.1)) := by
    intro L e he
    obtain ⟨t, _, rfl⟩ := mem_image.mp he
    refine ⟨hptL_mem L _, hptL_mem L _, hptL_strict L (Nat.lt_succ_self t.1), fun q hq ⟨h1, h2⟩ => ?_⟩
    obtain ⟨j, rfl⟩ := hptL_surj L q hq
    have hj1 : (⟨t.1, by omega⟩ : Fin (QL L).card) < j := (hptL_strict L).lt_iff_lt.mp h1
    have hj2 : j < (⟨t.1 + 1, by omega⟩ : Fin (QL L).card) := (hptL_strict L).lt_iff_lt.mp h2
    change t.1 < j.1 at hj1
    change j.1 < t.1 + 1 at hj2
    omega
  have hEL_disj : Set.PairwiseDisjoint (Lines : Set (ℝ × ℝ)) EL := by
    intro L₁ _ L₂ _ hne
    refine disjoint_left.mpr fun e he₁ he₂ => hne ?_
    obtain ⟨h1a, h1b, hlt, _⟩ := hEL_mem L₁ e he₁
    obtain ⟨h2a, h2b, _, _⟩ := hEL_mem L₂ e he₂
    exact hline_uniq L₁ L₂ e.1 e.2 hlt.ne (mem_filter.mp h1a).2 (mem_filter.mp h1b).2
      (mem_filter.mp h2a).2 (mem_filter.mp h2b).2
  let E : Finset Edge := Lines.biUnion EL
  have hE_card_ge : Lines.card * k ≤ 2 * E.card := by
    rw [card_biUnion hEL_disj, mul_sum]
    calc
      Lines.card * k = ∑ _L ∈ Lines, k := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ L ∈ Lines, 2 * (EL L).card := by
        refine sum_le_sum fun L hL => ?_
        have hhit : k ≤ (QL L).card := hrich L hL
        rw [hEL_card L]
        omega
  have hE_mem : ∀ e ∈ E, e.1 ∈ Q ∧ e.2 ∈ Q ∧ e.1.1 < e.2.1 := by
    intro e he
    obtain ⟨L, _, heL⟩ := mem_biUnion.mp he
    obtain ⟨h1, h2, hlt, _⟩ := hEL_mem L e heL
    exact ⟨hQL_sub L h1, hQL_sub L h2, hlt⟩
  have hE_no_vert : ∀ e ∈ E, ∀ q ∈ Q, e.1.1 < q.1 → q.1 < e.2.1 → evalEdge e q.1 ≠ q.2 := by
    intro e he q hq h1 h2 heq
    obtain ⟨L, _, heL⟩ := mem_biUnion.mp he
    obtain ⟨h1L, h2L, hlt, hno⟩ := hEL_mem L e heL
    have hev : evalEdge e q.1 = L.1 * q.1 + L.2 :=
      heval_on_line L e hlt (mem_filter.mp h1L).2 (mem_filter.mp h2L).2 q.1
    have hqQL : q ∈ QL L := mem_filter.mpr ⟨hq, heq.symm.trans hev⟩
    exact hno q hqQL ⟨h1, h2⟩
  have hEL_open_disj : ∀ L, ∀ e₁ ∈ EL L, ∀ e₂ ∈ EL L, e₁ ≠ e₂ →
      ∀ x : ℝ, ¬ (e₁.1.1 < x ∧ x < e₁.2.1 ∧ e₂.1.1 < x ∧ x < e₂.2.1) := by
    intro L e₁ he₁ e₂ he₂ hne x ⟨h1L, h1R, h2L, h2R⟩
    obtain ⟨t₁, _, rfl⟩ := mem_image.mp he₁
    obtain ⟨t₂, _, rfl⟩ := mem_image.mp he₂
    have htne : t₁.1 ≠ t₂.1 := fun h => hne (by
      have : t₁ = t₂ := Fin.ext h
      rw [this])
    rcases lt_or_gt_of_ne htne with hlt | hgt
    · have hle : (ptL L ⟨t₁.1 + 1, by omega⟩).1 ≤ (ptL L ⟨t₂.1, by omega⟩).1 :=
        (hptL_strict L).monotone (show (⟨t₁.1 + 1, by omega⟩ : Fin (QL L).card) ≤ ⟨t₂.1, by omega⟩ by
          change t₁.1 + 1 ≤ t₂.1; omega)
      linarith
    · have hle : (ptL L ⟨t₂.1 + 1, by omega⟩).1 ≤ (ptL L ⟨t₁.1, by omega⟩).1 :=
        (hptL_strict L).monotone (show (⟨t₂.1 + 1, by omega⟩ : Fin (QL L).card) ≤ ⟨t₁.1, by omega⟩ by
          change t₂.1 + 1 ≤ t₁.1; omega)
      linarith
  have hcr_le : (crossings E).card ≤ Lines.card ^ 2 := by
    have hL_of_e : ∀ e ∈ E, ∃ L ∈ Lines, e ∈ EL L := fun e he => mem_biUnion.mp he
    let lineOf : Edge → ℝ × ℝ := fun e =>
      if he : e ∈ E then Classical.choose (hL_of_e e he) else (0, 0)
    have hlineOf_mem : ∀ e (he : e ∈ E), lineOf e ∈ Lines ∧ e ∈ EL (lineOf e) := fun e he => by
      simpa [lineOf, he] using Classical.choose_spec (hL_of_e e he)
    let φ : Edge × Edge → (ℝ × ℝ) × (ℝ × ℝ) := fun c => (lineOf c.1, lineOf c.2)
    have hφ_maps : ∀ c ∈ crossings E, φ c ∈ Lines ×ˢ Lines := by
      intro c hc
      obtain ⟨hprod, _⟩ := mem_filter.mp hc
      obtain ⟨h1, h2⟩ := mem_product.mp hprod
      exact mem_product.mpr ⟨(hlineOf_mem c.1 h1).1, (hlineOf_mem c.2 h2).1⟩
    have hφ_inj : Set.InjOn φ (crossings E : Set (Edge × Edge)) := by
      intro c₁ hc₁ c₂ hc₂ heq
      obtain ⟨hp₁, hne₁, x₁, hx₁1L, hx₁1R, hx₁2L, hx₁2R, hev₁⟩ := mem_filter.mp (mem_coe.mp hc₁)
      obtain ⟨hp₂, hne₂, x₂, hx₂1L, hx₂1R, hx₂2L, hx₂2R, hev₂⟩ := mem_filter.mp (mem_coe.mp hc₂)
      obtain ⟨hc₁1, hc₁2⟩ := mem_product.mp hp₁
      obtain ⟨hc₂1, hc₂2⟩ := mem_product.mp hp₂
      let L₁ := lineOf c₁.1
      let L₂ := lineOf c₁.2
      have hL1eq : L₁ = lineOf c₂.1 := congrArg Prod.fst heq
      have hL2eq : L₂ = lineOf c₂.2 := congrArg Prod.snd heq
      have hc₁1L : c₁.1 ∈ EL L₁ := (hlineOf_mem c₁.1 hc₁1).2
      have hc₁2L : c₁.2 ∈ EL L₂ := (hlineOf_mem c₁.2 hc₁2).2
      have hc₂1L : c₂.1 ∈ EL L₁ := by rw [hL1eq]; exact (hlineOf_mem c₂.1 hc₂1).2
      have hc₂2L : c₂.2 ∈ EL L₂ := by rw [hL2eq]; exact (hlineOf_mem c₂.2 hc₂2).2
      have hLne : L₁ ≠ L₂ := by
        intro hLeq
        rw [← hLeq] at hc₁2L
        exact hEL_open_disj L₁ c₁.1 hc₁1L c₁.2 hc₁2L hne₁ x₁ ⟨hx₁1L, hx₁1R, hx₁2L, hx₁2R⟩
      have he11 := heval_on_line L₁ c₁.1 (hE_mem c₁.1 hc₁1).2.2
        (mem_filter.mp (hEL_mem L₁ c₁.1 hc₁1L).1).2 (mem_filter.mp (hEL_mem L₁ c₁.1 hc₁1L).2.1).2 x₁
      have he12 := heval_on_line L₂ c₁.2 (hE_mem c₁.2 hc₁2).2.2
        (mem_filter.mp (hEL_mem L₂ c₁.2 hc₁2L).1).2 (mem_filter.mp (hEL_mem L₂ c₁.2 hc₁2L).2.1).2 x₁
      have he21 := heval_on_line L₁ c₂.1 (hE_mem c₂.1 hc₂1).2.2
        (mem_filter.mp (hEL_mem L₁ c₂.1 hc₂1L).1).2 (mem_filter.mp (hEL_mem L₁ c₂.1 hc₂1L).2.1).2 x₂
      have he22 := heval_on_line L₂ c₂.2 (hE_mem c₂.2 hc₂2).2.2
        (mem_filter.mp (hEL_mem L₂ c₂.2 hc₂2L).1).2 (mem_filter.mp (hEL_mem L₂ c₂.2 hc₂2L).2.1).2 x₂
      have hx_eq : x₁ = x₂ := by
        by_contra hxne
        exact hLne (hline_uniq L₁ L₂ (x₁, evalEdge c₁.1 x₁) (x₂, evalEdge c₂.1 x₂) hxne
          he11 he21 (hev₁.trans he12) (hev₂.trans he22))
      have h1_eq : c₁.1 = c₂.1 := by
        by_contra hne
        exact hEL_open_disj L₁ c₁.1 hc₁1L c₂.1 hc₂1L hne x₁
          ⟨hx₁1L, hx₁1R, hx_eq ▸ hx₂1L, hx_eq ▸ hx₂1R⟩
      have h2_eq : c₁.2 = c₂.2 := by
        by_contra hne
        exact hEL_open_disj L₂ c₁.2 hc₁2L c₂.2 hc₂2L hne x₁
          ⟨hx₁2L, hx₁2R, hx_eq ▸ hx₂2L, hx_eq ▸ hx₂2R⟩
      exact Prod.ext h1_eq h2_eq
    have hcard := card_le_card_of_injOn φ hφ_maps hφ_inj
    simpa [card_product, sq] using hcard
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  by_cases hsmall : E.card < 8 * Q.card
  · have hmk : (Lines.card : ℝ) * (k : ℝ) ≤ 16 * (Q.card : ℝ) := by
      have h1 : (Lines.card : ℝ) * (k : ℝ) ≤ 2 * (E.card : ℝ) := by exact_mod_cast hE_card_ge
      have h2 : (E.card : ℝ) ≤ 8 * (Q.card : ℝ) := by exact_mod_cast hsmall.le
      linarith
    have h1 : (Lines.card : ℝ) ≤ 16 * (Q.card : ℝ) / (k : ℝ) := (le_div_iff₀ hkpos).mpr hmk
    have hnonneg : (0 : ℝ) ≤ 1024 * (Q.card : ℝ) ^ 2 / (k : ℝ) ^ 3 :=
      div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (pow_nonneg hkpos.le 3)
    linarith
  · push Not at hsmall
    have hcr_bnd := crossing_lemma Q hx_inj E hE_mem hE_no_vert hsmall
    have hmk : (Lines.card : ℝ) * (k : ℝ) ≤ 2 * (E.card : ℝ) := by exact_mod_cast hE_card_ge
    have hcrR : ((crossings E).card : ℝ) ≤ (Lines.card : ℝ) ^ 2 := by exact_mod_cast hcr_le
    have hm0 : (0 : ℝ) < (Lines.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
    have hcube1 : ((Lines.card : ℝ) * (k : ℝ)) ^ 3 ≤ (2 * (E.card : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (mul_nonneg hm0.le hkpos.le) hmk 3
    have hcube2 : 8 * (E.card : ℝ) ^ 3 ≤ 8 * (128 * (Q.card : ℝ) ^ 2 * ((crossings E).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hcr_bnd (by norm_num)
    have hcube3 : 8 * (128 * (Q.card : ℝ) ^ 2 * ((crossings E).card : ℝ)) ≤
        8 * (128 * (Q.card : ℝ) ^ 2 * (Lines.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcrR (mul_nonneg (by norm_num) (sq_nonneg _))) (by norm_num)
    have h2e : (2 * (E.card : ℝ)) ^ 3 = 8 * (E.card : ℝ) ^ 3 := by ring
    have h1024 : 8 * (128 * (Q.card : ℝ) ^ 2 * (Lines.card : ℝ) ^ 2) =
        1024 * (Q.card : ℝ) ^ 2 * (Lines.card : ℝ) ^ 2 := by ring
    have hcube : ((Lines.card : ℝ) * (k : ℝ)) ^ 3 ≤ 1024 * (Q.card : ℝ) ^ 2 * (Lines.card : ℝ) ^ 2 := by
      linarith
    have hk3 : (Lines.card : ℝ) * (k : ℝ) ^ 3 ≤ 1024 * (Q.card : ℝ) ^ 2 := by
      have hfac : ((Lines.card : ℝ) * (k : ℝ)) ^ 3 =
          ((Lines.card : ℝ) * (k : ℝ) ^ 3) * (Lines.card : ℝ) ^ 2 := by ring
      rw [hfac] at hcube
      exact le_of_mul_le_mul_right hcube (pow_pos hm0 2)
    have h1 : (Lines.card : ℝ) ≤ 1024 * (Q.card : ℝ) ^ 2 / (k : ℝ) ^ 3 :=
      (le_div_iff₀ (pow_pos hkpos 3)).mpr hk3
    have hnonneg : (0 : ℝ) ≤ 16 * (Q.card : ℝ) / (k : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hkpos.le
    linarith

private lemma exists_generic_proj (P : Finset (ℝ^3)) :
    ∃ π : (ℝ^3) →ₗ[ℝ] P2,
      (∀ p ∈ P, ∀ q ∈ P, (π p).1 = (π q).1 → p = q) ∧
      (∀ u ∈ P, ∀ v ∈ P, u ≠ v → ∀ w ∈ P,
        ((π v).1 - (π u).1) * ((π w).2 - (π u).2) -
          ((π v).2 - (π u).2) * ((π w).1 - (π u).1) = 0 ↔
        w ∈ Set.range (fun t : ℝ => AffineMap.lineMap u v t)) := by
  let badA : Finset ℝ := P.offDiag.image fun pq => -(pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset badA
  have ha_inj : ∀ p ∈ P, ∀ q ∈ P, p 0 + a * p 1 = q 0 + a * q 1 → p 2 = q 2 → p = q := by
    intro p hp q hq heq h2
    by_contra hne
    by_cases h1 : p 1 = q 1
    · apply hne
      ext i
      fin_cases i
      · change p 0 = q 0; rw [h1] at heq; linarith
      · change p 1 = q 1; exact h1
      · change p 2 = q 2; exact h2
    · apply ha
      refine mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hne⟩, ?_⟩
      have hdy : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      field_simp [hdy]
      linarith
  let badB : Finset ℝ := P.offDiag.image fun pq =>
    -((pq.1 0 + a * pq.1 1) - (pq.2 0 + a * pq.2 1)) / (pq.1 2 - pq.2 2)
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset badB
  let xCoord : ℝ^3 → ℝ := fun p => p 0 + a * p 1 + b * p 2
  have hx_inj : ∀ p ∈ P, ∀ q ∈ P, xCoord p = xCoord q → p = q := by
    intro p hp q hq heq
    by_cases h2 : p 2 = q 2
    · apply ha_inj p hp q hq _ h2
      dsimp [xCoord] at heq
      rw [h2] at heq
      linarith
    · by_contra hne
      apply hb
      refine mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hne⟩, ?_⟩
      have hdz : p 2 - q 2 ≠ 0 := sub_ne_zero.mpr h2
      dsimp [xCoord] at heq
      field_simp [hdz]
      linarith
  let A0 : (ℝ^3) × (ℝ^3) × (ℝ^3) → ℝ := fun t =>
    (xCoord t.2.1 - xCoord t.1) * (t.2.2 1 - t.1 1) -
      (t.2.1 1 - t.1 1) * (xCoord t.2.2 - xCoord t.1)
  let A1 : (ℝ^3) × (ℝ^3) × (ℝ^3) → ℝ := fun t =>
    (xCoord t.2.1 - xCoord t.1) * (t.2.2 2 - t.1 2) -
      (t.2.1 2 - t.1 2) * (xCoord t.2.2 - xCoord t.1)
  let badC : Finset ℝ := (P ×ˢ P ×ˢ P).image fun t => -A0 t / A1 t
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset badC
  let π : (ℝ^3) →ₗ[ℝ] P2 :=
    { toFun := fun p => (xCoord p, p 1 + c * p 2)
      map_add' := fun p q => by
        apply Prod.ext
        · simp only [Prod.fst_add, xCoord, PiLp.add_apply]; ring
        · simp only [Prod.snd_add, PiLp.add_apply]; ring
      map_smul' := fun r p => by
        apply Prod.ext
        · simp only [Prod.smul_fst, xCoord, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        · simp only [Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨π, hx_inj, fun u hu v hv huv w hw => ?_⟩
  constructor
  · intro hcr
    have hlin : A0 (u, v, w) + c * A1 (u, v, w) = 0 := by
      have hcalc : ((π v).1 - (π u).1) * ((π w).2 - (π u).2) -
          ((π v).2 - (π u).2) * ((π w).1 - (π u).1) =
          A0 (u, v, w) + c * A1 (u, v, w) := by
        simp only [π, LinearMap.coe_mk, AddHom.coe_mk, A0, A1]
        ring
      linarith
    have hA1z : A1 (u, v, w) = 0 := by
      by_contra hne1
      apply hc
      refine mem_image.mpr ⟨(u, v, w), mem_product.mpr ⟨hu, mem_product.mpr ⟨hv, hw⟩⟩, ?_⟩
      field_simp [hne1]
      linarith
    have hA0z : A0 (u, v, w) = 0 := by rw [hA1z, mul_zero, add_zero] at hlin; exact hlin
    have hdx : xCoord v - xCoord u ≠ 0 := fun h => huv (hx_inj u hu v hv (sub_eq_zero.mp h).symm)
    let t : ℝ := (xCoord w - xCoord u) / (xCoord v - xCoord u)
    have ht_x : xCoord w - xCoord u = t * (xCoord v - xCoord u) := by
      dsimp [t]; field_simp [hdx]
    have ht_1 : w 1 - u 1 = t * (v 1 - u 1) := by
      dsimp [A0] at hA0z
      dsimp [t]
      field_simp [hdx]
      linarith
    have ht_2 : w 2 - u 2 = t * (v 2 - u 2) := by
      dsimp [A1] at hA1z
      dsimp [t]
      field_simp [hdx]
      linarith
    have ht_0 : w 0 - u 0 = t * (v 0 - u 0) := by
      dsimp [xCoord] at ht_x
      linear_combination ht_x - a * ht_1 - b * ht_2
    refine ⟨t, ?_⟩
    dsimp only
    rw [AffineMap.lineMap_apply_module]
    ext i
    fin_cases i
    · change ((1 - t) • u + t • v) 0 = w 0; simp; linarith
    · change ((1 - t) • u + t • v) 1 = w 1; simp; linarith
    · change ((1 - t) • u + t • v) 2 = w 2; simp; linarith
  · rintro ⟨t, rfl⟩
    have hmap : π (AffineMap.lineMap u v t) = (1 - t) • π u + t • π v := by
      rw [AffineMap.lineMap_apply_module, map_add, map_smul, map_smul]
    rw [hmap]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

private lemma geom_half_sum (a b : ℕ) :
    ∑ j ∈ Ico a b, ((1 / 2 : ℝ) ^ j) ≤ 2 * (1 / 2 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hexact : ∑ j ∈ Ico a (k + 1), ((1 / 2 : ℝ) ^ j) =
          2 * (1 / 2 : ℝ) ^ a - 2 * (1 / 2 : ℝ) ^ (k + 1) := by
        clear ih
        induction k, hk using Nat.le_induction with
        | base =>
          rw [Nat.Ico_succ_singleton, sum_singleton, pow_succ]
          ring
        | succ m hm ih2 =>
          rw [sum_Ico_succ_top (by omega), ih2, pow_succ, pow_succ]
          ring
      rw [hexact]
      have hpos : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (k + 1) := by positivity
      linarith
  · rw [Ico_eq_empty (by omega), sum_empty]
    positivity

private lemma geom_two_sum (k : ℕ) :
    ∑ j ∈ range (k + 1), ((2 : ℝ) ^ j) ≤ 2 * (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    linarith

end OMA.P_Erdos1083_erdos_1083_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R1_H1_R1.H1 := by
  classical
  open Filter Finset EuclideanGeometry in
  open OMA.P_Erdos1083_erdos_1083_R1_H1_R1_H1 in
  refine ⟨65536, eventually_atTop.mpr ⟨1024 ^ 3 + 4, fun n hn P hP hsparse => ?_⟩⟩
  obtain ⟨π, hx_inj, hcol_iff⟩ := exists_generic_proj P
  let Q : Finset P2 := P.image π
  have hπ_inj : Set.InjOn π (P : Set (ℝ^3)) := fun p hp q hq h =>
    hx_inj p (mem_coe.mp hp) q (mem_coe.mp hq) (congrArg Prod.fst h)
  have hQ_card : Q.card = n := by
    rw [card_image_of_injOn hπ_inj, hP]
  have hQx_inj : ∀ p ∈ Q, ∀ q ∈ Q, p.1 = q.1 → p = q := by
    intro p hp q hq heq
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hp
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hq
    exact congrArg π (hx_inj u hu v hv heq)
  let lineSet : (ℝ^3) × (ℝ^3) → Set (ℝ^3) :=
    fun a => Set.range (fun t : ℝ => AffineMap.lineMap a.1 a.2 t)
  let lineParams : (ℝ^3) × (ℝ^3) → ℝ × ℝ := fun a =>
    let m := ((π a.2).2 - (π a.1).2) / ((π a.2).1 - (π a.1).1)
    (m, (π a.1).2 - m * (π a.1).1)
  have hmem_params_iff : ∀ a ∈ P.offDiag, ∀ w ∈ P,
      (π w).2 = (lineParams a).1 * (π w).1 + (lineParams a).2 ↔ w ∈ lineSet a := by
    intro a ha w hw
    obtain ⟨ha1, ha2, hne⟩ := mem_offDiag.mp ha
    have hdx : (π a.2).1 - (π a.1).1 ≠ 0 := fun h =>
      hne (hx_inj a.1 ha1 a.2 ha2 (sub_eq_zero.mp h).symm)
    rw [← hcol_iff a.1 ha1 a.2 ha2 hne w hw]
    dsimp [lineParams]
    constructor
    · intro heq
      have hmul := congrArg (fun z => z * ((π a.2).1 - (π a.1).1)) heq
      field_simp [hdx] at hmul
      linarith
    · intro hcr
      field_simp [hdx]
      linarith
  let hitsQ : ℝ × ℝ → ℕ := fun L => (Q.filter fun r => r.2 = L.1 * r.1 + L.2).card
  have hhits_eq : ∀ a ∈ P.offDiag,
      (P.filter fun w => w ∈ lineSet a).card = hitsQ (lineParams a) := by
    intro a ha
    have hsub : (P.filter fun w => w ∈ lineSet a).image π =
        Q.filter fun r => r.2 = (lineParams a).1 * r.1 + (lineParams a).2 := by
      ext r
      simp only [mem_image, mem_filter, Q]
      constructor
      · rintro ⟨w, ⟨hwP, hwL⟩, rfl⟩
        exact ⟨⟨w, hwP, rfl⟩, (hmem_params_iff a ha w hwP).mpr hwL⟩
      · rintro ⟨⟨w, hwP, rfl⟩, hr⟩
        exact ⟨w, ⟨hwP, (hmem_params_iff a ha w hwP).mp hr⟩, rfl⟩
    dsimp only [hitsQ]
    rw [← hsub, card_image_of_injOn (hπ_inj.mono (coe_subset.mpr (filter_subset _ _)))]
  let B : Finset ((ℝ^3) × (ℝ^3)) :=
    P.offDiag.filter fun a => (P.filter fun w => w ∈ lineSet a).card ≤ 65536
  let Bad : Finset ((ℝ^3) × (ℝ^3)) :=
    P.offDiag.filter fun a => 65536 < (P.filter fun w => w ∈ lineSet a).card
  have hpart : B.card + Bad.card = P.offDiag.card := by
    have hdisj : Disjoint B Bad := by
      refine disjoint_left.mpr fun a haB haBad => ?_
      have h1 := (mem_filter.mp haB).2
      have h2 := (mem_filter.mp haBad).2
      omega
    rw [← card_union_of_disjoint hdisj]
    congr 1
    ext a
    simp only [B, Bad, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
    · intro h
      by_cases hle : (P.filter fun w => w ∈ lineSet a).card ≤ 65536
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, by omega⟩
  let AllLines : Finset (ℝ × ℝ) := P.offDiag.image lineParams
  have hhits_le_n23 : ∀ L ∈ AllLines, (hitsQ L : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    intro L hL
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hL
    rw [← hhits_eq a ha]
    apply hsparse (P.filter fun w => w ∈ lineSet a) (filter_subset _ _)
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨a.1, a.2 - a.1, fun w hw => ?_⟩
    obtain ⟨t, rfl⟩ := (mem_filter.mp (mem_coe.mp hw)).2
    refine ⟨t, ?_⟩
    dsimp only
    rw [AffineMap.lineMap_apply_module, vadd_eq_add, smul_sub, sub_smul, one_smul]
    abel
  let M : ℕ := Nat.floor ((n : ℝ) ^ ((2 : ℝ) / 3))
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hM_ge1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
    exact Nat.le_floor (by simpa using h1)
  let K : ℕ := Nat.log 2 M
  have h2K_le : (2 : ℝ) ^ K ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : 2 ^ K ≤ M := Nat.pow_log_le_self 2 (by omega)
    have h2 : (2 : ℝ) ^ K ≤ (M : ℝ) := by exact_mod_cast h1
    exact h2.trans (Nat.floor_le (by positivity))
  let Shell : ℕ → Finset (ℝ × ℝ) := fun j =>
    AllLines.filter fun L => 2 ^ j ≤ hitsQ L ∧ hitsQ L < 2 ^ (j + 1)
  have hBad_card : Bad.card ≤ ∑ j ∈ Ico 16 (K + 1), 4 * 2 ^ (2 * j) * (Shell j).card := by
    let BadJ : ℕ → Finset ((ℝ^3) × (ℝ^3)) := fun j =>
      Bad.filter fun a => Nat.log 2 (hitsQ (lineParams a)) = j
    have hBad_cover : Bad ⊆ (Ico 16 (K + 1)).biUnion BadJ := by
      intro a ha
      obtain ⟨haOff, hgt⟩ := mem_filter.mp ha
      rw [hhits_eq a haOff] at hgt
      have hLmem : lineParams a ∈ AllLines := mem_image_of_mem lineParams haOff
      have hleM : hitsQ (lineParams a) ≤ M :=
        Nat.le_floor (hhits_le_n23 _ hLmem)
      have hlog_ge : 16 ≤ Nat.log 2 (hitsQ (lineParams a)) := by
        refine (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega)).mpr ?_
        norm_num
        omega
      have hlog_le : Nat.log 2 (hitsQ (lineParams a)) ≤ K :=
        Nat.log_mono_right hleM
      exact mem_biUnion.mpr ⟨Nat.log 2 (hitsQ (lineParams a)),
        mem_Ico.mpr ⟨hlog_ge, by omega⟩, mem_filter.mpr ⟨ha, rfl⟩⟩
    refine (card_le_card hBad_cover).trans (card_biUnion_le.trans (sum_le_sum fun j hj => ?_))
    have hmaps : ∀ a ∈ BadJ j, lineParams a ∈ Shell j := by
      intro a ha
      obtain ⟨haBad, hlog⟩ := mem_filter.mp ha
      obtain ⟨haOff, hgt⟩ := mem_filter.mp haBad
      rw [hhits_eq a haOff] at hgt
      have hpos : hitsQ (lineParams a) ≠ 0 := by omega
      have hlo : 2 ^ j ≤ hitsQ (lineParams a) := by
        rw [← hlog]; exact Nat.pow_log_le_self 2 hpos
      have hhi : hitsQ (lineParams a) < 2 ^ (j + 1) := by
        rw [← hlog]; exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
      exact mem_filter.mpr ⟨mem_image_of_mem lineParams haOff, hlo, hhi⟩
    have hfib : ∀ L ∈ Shell j, ((BadJ j).filter fun a => lineParams a = L).card ≤ 4 * 2 ^ (2 * j) := by
      intro L hL
      have hhi : hitsQ L < 2 ^ (j + 1) := (mem_filter.mp hL).2.2
      let PL := P.filter fun w => (π w).2 = L.1 * (π w).1 + L.2
      have hPL_card : PL.card = hitsQ L := by
        have himg : PL.image π = Q.filter fun r => r.2 = L.1 * r.1 + L.2 := by
          ext r
          simp only [PL, Q, mem_image, mem_filter]
          constructor
          · rintro ⟨w, ⟨hwP, hwL⟩, rfl⟩; exact ⟨⟨w, hwP, rfl⟩, hwL⟩
          · rintro ⟨⟨w, hwP, rfl⟩, hr⟩; exact ⟨w, ⟨hwP, hr⟩, rfl⟩
        dsimp only [hitsQ]
        rw [← himg, card_image_of_injOn (hπ_inj.mono (coe_subset.mpr (filter_subset _ _)))]
      have hsub : (BadJ j).filter (fun a => lineParams a = L) ⊆ PL ×ˢ PL := by
        intro a ha
        obtain ⟨haBJ, hLP⟩ := mem_filter.mp ha
        have haOff : a ∈ P.offDiag := (mem_filter.mp (mem_filter.mp haBJ).1).1
        obtain ⟨ha1, ha2, _⟩ := mem_offDiag.mp haOff
        have h1 : a.1 ∈ lineSet a := ⟨0, by simp⟩
        have h2 : a.2 ∈ lineSet a := ⟨1, by simp⟩
        have hm1 := (hmem_params_iff a haOff a.1 ha1).mpr h1
        have hm2 := (hmem_params_iff a haOff a.2 ha2).mpr h2
        rw [hLP] at hm1 hm2
        exact mem_product.mpr ⟨mem_filter.mpr ⟨ha1, hm1⟩, mem_filter.mpr ⟨ha2, hm2⟩⟩
      have hle1 : ((BadJ j).filter fun a => lineParams a = L).card ≤ hitsQ L * hitsQ L := by
        have := card_le_card hsub
        rwa [card_product, hPL_card] at this
      have hle2 : hitsQ L * hitsQ L ≤ 2 ^ (j + 1) * 2 ^ (j + 1) :=
        Nat.mul_le_mul hhi.le hhi.le
      have hpow : 2 ^ (j + 1) * 2 ^ (j + 1) = 4 * 2 ^ (2 * j) := by
        rw [pow_succ, pow_mul']; ring
      omega
    have hsum_fib := card_eq_sum_card_fiberwise (f := lineParams) hmaps
    rw [hsum_fib]
    calc
      ∑ L ∈ Shell j, ((BadJ j).filter fun a => lineParams a = L).card
          ≤ ∑ _L ∈ Shell j, 4 * 2 ^ (2 * j) := sum_le_sum hfib
      _ = 4 * 2 ^ (2 * j) * (Shell j).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hBad_real : (Bad.card : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    have h1 : (Bad.card : ℝ) ≤
        ∑ j ∈ Ico 16 (K + 1), (4 * (2 : ℝ) ^ (2 * j)) * ((Shell j).card : ℝ) := by
      exact_mod_cast hBad_card
    have h2 : ∑ j ∈ Ico 16 (K + 1), (4 * (2 : ℝ) ^ (2 * j)) * ((Shell j).card : ℝ) ≤
        ∑ j ∈ Ico 16 (K + 1),
          (4096 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j + 64 * (n : ℝ) * (2 : ℝ) ^ j) := by
      refine sum_le_sum fun j hj => ?_
      have hj16 : 16 ≤ j := (mem_Ico.mp hj).1
      have h2j_ge2 : 2 ≤ 2 ^ j := by
        have h16 : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        simpa using h16
      have hst := szemeredi_trotter_lines Q hQx_inj (2 ^ j) h2j_ge2 (Shell j)
        (fun L hL => (mem_filter.mp hL).2.1)
      rw [hQ_card] at hst
      have hmul := mul_le_mul_of_nonneg_left hst (show (0 : ℝ) ≤ 4 * (2 : ℝ) ^ (2 * j) by positivity)
      have h2ne : (2 : ℝ) ^ j ≠ 0 := by positivity
      have hrhs_eq :
          4 * (2 : ℝ) ^ (2 * j) *
            (1024 * (n : ℝ) ^ 2 / ((2 ^ j : ℕ) : ℝ) ^ 3 + 16 * (n : ℝ) / ((2 ^ j : ℕ) : ℝ)) =
          4096 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j + 64 * (n : ℝ) * (2 : ℝ) ^ j := by
        push_cast
        have h22 : (2 : ℝ) ^ (2 * j) = ((2 : ℝ) ^ j) ^ 2 := by rw [pow_mul', pow_two]
        have hhalf : (1 / 2 : ℝ) ^ j = ((2 : ℝ) ^ j)⁻¹ := by rw [one_div, inv_pow]
        rw [h22, hhalf]
        field_simp [h2ne]
        ring
      linarith
    have hsplit :
        ∑ j ∈ Ico 16 (K + 1),
          (4096 * (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j + 64 * (n : ℝ) * (2 : ℝ) ^ j) =
        4096 * (n : ℝ) ^ 2 * (∑ j ∈ Ico 16 (K + 1), (1 / 2 : ℝ) ^ j) +
          64 * (n : ℝ) * (∑ j ∈ Ico 16 (K + 1), (2 : ℝ) ^ j) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hterm1 : 4096 * (n : ℝ) ^ 2 * (∑ j ∈ Ico 16 (K + 1), (1 / 2 : ℝ) ^ j) ≤ (n : ℝ) ^ 2 / 8 := by
      have hgs := geom_half_sum 16 (K + 1)
      linarith [mul_le_mul_of_nonneg_left hgs (show (0 : ℝ) ≤ 4096 * (n : ℝ) ^ 2 by positivity),
        show 4096 * (n : ℝ) ^ 2 * (2 * (1 / 2 : ℝ) ^ 16) = (n : ℝ) ^ 2 / 8 by ring]
    have hterm2 : 64 * (n : ℝ) * (∑ j ∈ Ico 16 (K + 1), (2 : ℝ) ^ j) ≤ (n : ℝ) ^ 2 / 8 := by
      have hsub : Ico 16 (K + 1) ⊆ range (K + 1) := fun j hj => mem_range.mpr (mem_Ico.mp hj).2
      have hsum_le : ∑ j ∈ Ico 16 (K + 1), ((2 : ℝ) ^ j) ≤ 2 * (2 : ℝ) ^ K :=
        (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans (geom_two_sum K)
      have hsum_n23 : ∑ j ∈ Ico 16 (K + 1), ((2 : ℝ) ^ j) ≤ 2 * (n : ℝ) ^ ((2 : ℝ) / 3) :=
        hsum_le.trans (mul_le_mul_of_nonneg_left h2K_le (by norm_num))
      have h1024 : (1024 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
        have h3 : (1024 : ℝ) ^ (3 : ℕ) ≤ (n : ℝ) := by
          have : 1024 ^ 3 ≤ n := by omega
          exact_mod_cast this
        have h3' : ((1024 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h3 (by norm_num)
        have hpow : ((1024 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = 1024 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hprod : (1024 : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) ≤ (n : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right h1024 (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3))
        have hadd : (n : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((2 : ℝ) / 3) = (n : ℝ) := by
          rw [← Real.rpow_add hnpos]
          norm_num
        linarith
      have hmul1 := mul_le_mul_of_nonneg_left hsum_n23 (show (0 : ℝ) ≤ 64 * (n : ℝ) by positivity)
      have hmul2 := mul_le_mul_of_nonneg_left hprod (show (0 : ℝ) ≤ (n : ℝ) / 8 by positivity)
      linarith
    linarith
  have hoff : P.offDiag.card = n * n - n := by
    rw [offDiag_card, hP]
  have hB_ge : n ^ 2 ≤ 2 * B.card := by
    have hreal : (n : ℝ) ^ 2 ≤ 2 * (B.card : ℝ) := by
      have hpartR : (B.card : ℝ) + (Bad.card : ℝ) = (P.offDiag.card : ℝ) := by exact_mod_cast hpart
      have hoffR : (P.offDiag.card : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by
        rw [hoff, Nat.cast_sub (Nat.le_mul_self n), Nat.cast_mul, sq]
      have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
      nlinarith
    exact_mod_cast hreal
  refine ⟨B, filter_subset _ _, by omega, fun a ha => (mem_filter.mp ha).2⟩
