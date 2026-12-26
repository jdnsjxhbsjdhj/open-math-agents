import OMAStatements.S_mo_273272
import Mathlib

open Metric Set Filter Topology

namespace OMA_Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def rad (φ : ℝ → ℝ) (x : E) : E := (φ ‖x‖ / ‖x‖) • x

lemma norm_rad {φ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) (h1 : φ 0 = 0) (x : E) :
    ‖rad φ x‖ = φ ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rad, h1]
  · have := norm_pos_iff.2 hx
    rw [rad, norm_smul, Real.norm_of_nonneg (div_nonneg (h0 _ this.le) this.le)]
    field_simp

lemma rad_cont {φ : ℝ → ℝ} (hc : Continuous φ) (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) (h1 : φ 0 = 0) :
    Continuous (rad φ : E → E) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, show rad φ (0:E) = 0 by simp [rad], tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [norm_rad h0 h1]
    have : Continuous fun x : E => φ ‖x‖ := by fun_prop
    simpa [h1] using this.tendsto 0
  · unfold rad
    exact ContinuousAt.smul (ContinuousAt.div (by fun_prop) (by fun_prop)
      (norm_ne_zero_iff.2 hx)) continuousAt_id

lemma rad_rad {φ ψ : ℝ → ℝ} (h0 : ∀ t, 0 ≤ t → 0 ≤ φ t) (h1 : φ 0 = 0)
    (h : ∀ t, ψ (φ t) = t) (x : E) : rad ψ (rad φ x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rad]
  · have h2 := norm_ne_zero_iff.2 hx
    have h3 : φ ‖x‖ ≠ 0 := by
      intro h4
      have h5 := h ‖x‖
      have h6 := h 0
      rw [h4] at h5
      rw [h1] at h6
      exact h2 (h5.symm.trans h6)
    rw [rad, norm_rad h0 h1, h, rad, smul_smul]
    rw [show ‖x‖ / φ ‖x‖ * (φ ‖x‖ / ‖x‖) = 1 by field_simp, one_smul]

lemma exists_radial (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : ℝ → ℝ) (hc : Continuous φ) (hm : StrictMono φ) (h1 : φ 0 = 0)
    (hbot : ∀ t ≤ 0, φ t ≤ t) (k b : ℝ) (hk : 0 < k) (htop : ∀ t, 0 ≤ t → k * t - b ≤ φ t) :
    ∃ F : E ≃ₜ E, (∀ x, F x = (φ ‖x‖ / ‖x‖) • x) ∧ ∀ x, ‖F x‖ = φ ‖x‖ := by
  have hs : Function.Surjective φ := by
    apply hc.surjective
    · refine tendsto_atTop_mono' atTop ((eventually_ge_atTop 0).mono htop) ?_
      exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hk)
    · exact tendsto_atBot_mono' atBot ((eventually_le_atBot 0).mono hbot) tendsto_id
  let e : ℝ ≃o ℝ := hm.orderIsoOfSurjective φ hs
  have he : ∀ t, e t = φ t := fun t => rfl
  have h0 : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht => h1 ▸ hm.monotone ht
  have e1 : e.symm 0 = 0 := by rw [e.symm_apply_eq, he, h1]
  have e0 : ∀ t, 0 ≤ t → 0 ≤ e.symm t := fun t ht => e1 ▸ e.symm.monotone ht
  exact ⟨{ toFun := rad φ
           invFun := rad e.symm
           left_inv := rad_rad h0 h1 (fun t => e.symm_apply_apply t)
           right_inv := rad_rad e0 e1 (fun t => e.apply_symm_apply t)
           continuous_toFun := rad_cont hc h0 h1
           continuous_invFun := rad_cont e.symm.continuous e0 e1 }, fun x => rfl, norm_rad h0 h1⟩

lemma slope (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b c : ℝ} (ha : 0 ≤ a) (hb : a < b) (hc : a < c) :
    ∃ F : E ≃ₜ E, (∀ x, ‖x‖ ≤ a → F x = x) ∧ F '' closedBall 0 b = closedBall 0 c := by
  obtain ⟨k, hk, hkk⟩ : ∃ k : ℝ, 0 < k ∧ k * (b - a) = c - a :=
    ⟨(c - a) / (b - a), div_pos (by linarith) (by linarith),
      div_mul_cancel₀ _ (by linarith : (0:ℝ) < b - a).ne'⟩
  have p1 : ∀ t ≤ a, min t a + k * max (t - a) 0 = t := fun t ht => by
    rw [min_eq_left ht, max_eq_right (by linarith)]; ring
  have p2 : ∀ t, a ≤ t → min t a + k * max (t - a) 0 = a + k * (t - a) := fun t ht => by
    rw [min_eq_right ht, max_eq_left (by linarith)]
  have hm : StrictMono fun t => min t a + k * max (t - a) 0 := by
    intro s t hst
    dsimp only
    rcases le_total t a with h | h
    · rw [p1 t h, p1 s (by linarith)]; exact hst
    · rw [p2 t h]
      rcases le_total s a with h' | h'
      · rw [p1 s h']
        rcases h.eq_or_lt with h2 | h2
        · subst h2; simpa using hst
        · have := mul_pos hk (sub_pos.2 h2); linarith
      · rw [p2 s h']
        have := mul_pos hk (sub_pos.2 hst); linarith
  obtain ⟨F, hF, hF'⟩ := exists_radial E (fun t => min t a + k * max (t - a) 0) (by fun_prop) hm
    (p1 0 ha) (fun t ht => (p1 t (by linarith)).le) k (k * a) hk (fun t ht => by
      have h1 : 0 ≤ min t a := le_min ht ha
      have h2 := mul_le_mul_of_nonneg_left (le_max_left (t - a) 0) hk.le
      try dsimp only
      linarith)
  refine ⟨F, fun x hx => ?_, ?_⟩
  · rw [hF]
    try dsimp only
    rw [p1 _ hx]
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · rw [div_self (norm_ne_zero_iff.2 h), one_smul]
  · have hbc : (fun t => min t a + k * max (t - a) 0) b = c := by
      dsimp only
      rw [p2 b hb.le]; linarith
    have key : ∀ x, ‖F x‖ ≤ c ↔ ‖x‖ ≤ b := fun x => by
      rw [hF', ← hbc]
      exact hm.le_iff_le
    ext y
    simp only [mem_image, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (key x).2 hx
    · intro hy
      exact ⟨F.symm y, (key _).1 (by simpa using hy), by simp⟩

lemma shrink (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) :
    ∃ F : E ≃ₜ E, (∀ x, ‖x‖ ≤ M → ‖F x‖ ≤ ε) ∧ ∀ x, 2 * M ≤ ‖x‖ → F x = x := by
  obtain ⟨k, hk, hkk⟩ : ∃ k : ℝ, 0 < k ∧ k * M = ε := ⟨ε / M, by positivity, by field_simp⟩
  have hm : StrictMono fun t : ℝ => min t (max (k * t) (2 * t - 2 * M)) := by
    intro s t h
    exact min_lt_min h (max_lt_max (mul_lt_mul_of_pos_left h hk) (by linarith))
  obtain ⟨F, hF, hF'⟩ := exists_radial E (fun t : ℝ => min t (max (k * t) (2 * t - 2 * M)))
    (by fun_prop) hm (by simp [hM.le]) (fun t ht => min_le_left _ _) 1 (2 * M) one_pos
    (fun t ht => le_min (by linarith) (le_max_of_le_right (by linarith)))
  refine ⟨F, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hF']
    refine (min_le_right _ _).trans (max_le ?_ (by linarith))
    rw [← hkk]; exact mul_le_mul_of_nonneg_left hx hk.le
  · rw [hF]
    try dsimp only
    rw [min_eq_left (le_max_of_le_right (by linarith)), div_self (by linarith), one_smul]

def Loc (h : E ≃ₜ E) : Prop := ∀ r : ℝ, ∃ g : E ≃ₜ E, (∀ x, ‖x‖ ≤ r → g x = h x) ∧
  ∃ S : ℝ, ∀ x, S ≤ ‖x‖ → g x = x

lemma bdd [ProperSpace E] (h : E ≃ₜ E) (r : ℝ) : ∃ S, ∀ x, ‖x‖ ≤ r → ‖h x‖ ≤ S := by
  obtain ⟨S, hS⟩ := ((isCompact_closedBall (0:E) r).image h.continuous).isBounded.exists_norm_le
  exact ⟨S, fun x hx => hS _ ⟨x, by simpa using hx, rfl⟩⟩

lemma loc_gen [ProperSpace E] (h : E ≃ₜ E) (U : Set E) (hU : IsOpen U) (hn : U.Nonempty)
    (hf : ∀ x ∈ U, h x = x) : Loc h := by
  intro r
  obtain ⟨c, hc⟩ := hn
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU c hc
  have hM : 0 < |r| + ‖c‖ + 1 := by positivity
  obtain ⟨F, hF1, hF2⟩ := shrink E (half_pos hε) hM
  let G : E ≃ₜ E := (Homeomorph.addRight (-c)).trans (F.trans (Homeomorph.addRight c))
  have hG : ∀ x, G x = F (x - c) + c := fun x => by simp [G, sub_eq_add_neg]
  set T := 2 * (|r| + ‖c‖ + 1) + ‖c‖ with hT
  have hG2 : ∀ x, T ≤ ‖x‖ → G x = x := fun x hx => by
    rw [hG, hF2, sub_add_cancel]
    have := norm_sub_norm_le x c
    linarith
  have hG3 : ∀ x, T ≤ ‖x‖ → G.symm x = x := fun x hx => by
    rw [G.symm_apply_eq, hG2 x hx]
  obtain ⟨S, hS⟩ := bdd h T
  refine ⟨G.trans (h.symm.trans (G.symm.trans h)), fun x hx => ?_, max T (S + 1), fun x hx => ?_⟩
  · have h1 : G x ∈ U := hεU (by
      rw [mem_ball, dist_eq_norm, hG, add_sub_cancel_right]
      have := hF1 (x - c) (by have := norm_sub_le x c; have := le_abs_self r; linarith)
      linarith)
    have h2 : h.symm (G x) = G x := by rw [h.symm_apply_eq, hf _ h1]
    simp [h2]
  · have h1 := hG2 x ((le_max_left _ _).trans hx)
    have h2 : T ≤ ‖h.symm x‖ := by
      by_contra hcon
      have := hS _ (not_le.1 hcon).le
      rw [h.apply_symm_apply] at this
      have := (le_max_right T (S+1)).trans hx
      linarith
    simp [h1, hG3 _ h2]

lemma loc_mul [ProperSpace E] (h k : E ≃ₜ E) (hh : Loc h) (hk : Loc k) : Loc (k.trans h) := by
  intro r
  obtain ⟨g, hg, S, hS⟩ := hk r
  obtain ⟨T, hT⟩ := bdd k r
  obtain ⟨g', hg', S', hS'⟩ := hh T
  refine ⟨g.trans g', fun x hx => ?_, max S S', fun x hx => ?_⟩
  · simp [hg x hx, hg' _ (hT x hx)]
  · simp [hS x ((le_max_left _ _).trans hx), hS' x ((le_max_right _ _).trans hx)]

lemma loc_inv [ProperSpace E] (h : E ≃ₜ E) (hh : Loc h) : Loc h.symm := by
  intro r
  obtain ⟨T, hT⟩ := bdd h.symm r
  obtain ⟨g, hg, S, hS⟩ := hh T
  refine ⟨g.symm, fun x hx => ?_, S, fun x hx => ?_⟩
  · rw [g.symm_apply_eq, hg _ (hT x hx), h.apply_symm_apply]
  · rw [g.symm_apply_eq, hS x hx]

lemma loc_main [ProperSpace E] (h : E ≃ₜ E) (hh : Loc h) (R : ℝ)
    (hR : h '' closedBall 0 1 ⊆ ball 0 R) :
    ∃ Φ : E ≃ₜ E, (∀ x ∈ closedBall 0 1, Φ x = h x) ∧
      Φ '' (closedBall 0 2 \ ball 0 1) = closedBall 0 R \ h '' ball 0 1 := by
  obtain ⟨g, hg, S, hS⟩ := hh 1
  obtain ⟨x0, hx0, hmax⟩ := (isCompact_closedBall (0:E) 1).exists_isMaxOn
    ⟨0, by simp⟩ (h.continuous.norm.continuousOn)
  have hr : ‖h x0‖ < R := by simpa using hR ⟨x0, hx0, rfl⟩
  set S' := max S (max 2 (‖h x0‖ + 1)) with hS'
  have s1 : S ≤ S' := le_max_left _ _
  have s2 : 2 ≤ S' := (le_max_left _ _).trans (le_max_right _ _)
  have s3 : ‖h x0‖ + 1 ≤ S' := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨ρ, hρ1, hρ2⟩ := slope E (a := 1) (b := 2) (c := S') (by norm_num) (by norm_num)
    (by linarith)
  obtain ⟨σ, hσ1, hσ2⟩ := slope E (a := ‖h x0‖) (b := S') (c := R) (norm_nonneg _) (by linarith) hr
  have hgS : g '' closedBall 0 S' = closedBall 0 S' := by
    ext y
    simp only [mem_image, mem_closedBall_zero_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      by_contra hcon
      have := g.injective (hS (g x) (s1.trans (not_le.1 hcon).le))
      rw [this] at hcon
      exact hcon hx
    · intro hy
      refine ⟨g.symm y, ?_, by simp⟩
      by_contra hcon
      have := hS (g.symm y) (s1.trans (not_le.1 hcon).le)
      rw [g.apply_symm_apply] at this
      rw [← this] at hcon
      exact hcon hy
  have hΦ : ∀ x ∈ closedBall (0:E) 1, (ρ.trans (g.trans σ)) x = h x := fun x hx => by
    have hx' : ‖x‖ ≤ 1 := by simpa using hx
    simp only [Homeomorph.trans_apply]
    rw [hρ1 x hx', hg x hx', hσ1 _ (hmax hx)]
  refine ⟨ρ.trans (g.trans σ), hΦ, ?_⟩
  rw [image_diff (Homeomorph.injective _), image_congr (fun x hx => hΦ x (ball_subset_closedBall hx))]
  congr 1
  show (σ ∘ g ∘ ρ) '' closedBall 0 2 = closedBall 0 R
  rw [image_comp, image_comp, hρ2, hgS, hσ2]

noncomputable def annH : (closedBall (0:E) 2 \ ball 0 1 : Set E) ≃ₜ
    sphere (0:E) 1 × Icc (0:ℝ) 1 where
  toFun x := (⟨‖x.1‖⁻¹ • x.1, by
      have h : 1 ≤ ‖x.1‖ := by simpa using x.2.2
      have h' : ‖x.1‖ ≠ 0 := by linarith
      simp [norm_smul, h']⟩, ⟨‖x.1‖ - 1, by
      have h : 1 ≤ ‖x.1‖ := by simpa using x.2.2
      have h' : ‖x.1‖ ≤ 2 := by simpa using x.2.1
      constructor <;> linarith⟩)
  invFun p := ⟨(1 + p.2.1) • p.1.1, by
      have h : ‖p.1.1‖ = 1 := by simpa using p.1.2
      have h1 := p.2.2.1
      have h2 := p.2.2.2
      have h3 : ‖(1 + p.2.1) • p.1.1‖ = 1 + p.2.1 := by
        rw [norm_smul, h, mul_one, Real.norm_of_nonneg (by linarith)]
      constructor
      · rw [mem_closedBall_zero_iff, h3]; linarith
      · rw [mem_ball_zero_iff, h3]; linarith⟩
  left_inv x := by
    have h : 1 ≤ ‖x.1‖ := by simpa using x.2.2
    have h' : ‖x.1‖ ≠ 0 := by linarith
    apply Subtype.ext
    simp [smul_smul, h']
  right_inv p := by
    have h : ‖p.1.1‖ = 1 := by simpa using p.1.2
    have h1 := p.2.2.1
    have h3 : ‖(1 + p.2.1) • p.1.1‖ = 1 + p.2.1 := by
      rw [norm_smul, h, mul_one, Real.norm_of_nonneg (by linarith)]
    have h4 : 1 + p.2.1 ≠ 0 := by linarith
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · dsimp only
      rw [h3, smul_smul, inv_mul_cancel₀ h4, one_smul]
    · dsimp only
      rw [h3]; ring
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop)
      fun x => ?_) (by fun_prop)) _) (Continuous.subtype_mk (by fun_prop) _)
    have h : 1 ≤ ‖x.1‖ := by simpa using x.2.2
    linarith
  continuous_invFun := by
    refine Continuous.subtype_mk (by fun_prop) _

noncomputable def u (x : E) : E := (1 + ‖x‖)⁻¹ • x
noncomputable def v (x : E) : E := (1 - ‖x‖)⁻¹ • x

lemma norm_u (x : E) : 1 - ‖u x‖ = (1 + ‖x‖)⁻¹ := by
  have h : 0 < 1 + ‖x‖ := by positivity
  rw [u, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp; ring

lemma norm_u_lt (x : E) : ‖u x‖ < 1 := by
  have h : 0 < (1 + ‖x‖)⁻¹ := by positivity
  rw [← norm_u] at h; linarith

lemma v_u (x : E) : v (u x) = x := by
  have h : 1 + ‖x‖ ≠ 0 := by positivity
  rw [v, norm_u, inv_inv, u, smul_smul, mul_inv_cancel₀ h, one_smul]

lemma norm_v {y : E} (hy : ‖y‖ < 1) : (1 + ‖v y‖)⁻¹ = 1 - ‖y‖ := by
  have h : 0 < 1 - ‖y‖ := by linarith
  rw [v, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp; ring

lemma u_v {y : E} (hy : ‖y‖ < 1) : u (v y) = y := by
  have h : 1 - ‖y‖ ≠ 0 := by linarith
  rw [u, norm_v hy, v, smul_smul, mul_inv_cancel₀ h, one_smul]

lemma u_dist (x z : E) : ‖u z - u x‖ ≤ 2 * ‖z - x‖ * (1 + ‖x‖)⁻¹ := by
  have hx : 0 < 1 + ‖x‖ := by positivity
  have hz : 0 < 1 + ‖z‖ := by positivity
  have e : u z - u x = (1 + ‖x‖)⁻¹ • (z - x) + ((1 + ‖x‖)⁻¹ * ((‖x‖ - ‖z‖) * (1 + ‖z‖)⁻¹)) • z := by
    have : (1 + ‖z‖)⁻¹ = (1 + ‖x‖)⁻¹ + (1 + ‖x‖)⁻¹ * ((‖x‖ - ‖z‖) * (1 + ‖z‖)⁻¹) := by
      field_simp; ring
    rw [u, u]
    nth_rewrite 1 [this]
    module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_mul, norm_mul, Real.norm_of_nonneg (inv_pos.2 hx).le,
    Real.norm_of_nonneg (inv_pos.2 hz).le]
  have h1 : ‖‖x‖ - ‖z‖‖ ≤ ‖z - x‖ := by
    rw [norm_sub_rev z x]; exact abs_norm_sub_norm_le x z
  have h2 : (1 + ‖z‖)⁻¹ * ‖z‖ ≤ 1 := by
    rw [inv_mul_le_iff₀ hz]; linarith
  have h3 : ‖‖x‖ - ‖z‖‖ * ((1 + ‖z‖)⁻¹ * ‖z‖) ≤ ‖z - x‖ * 1 :=
    mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  have h4 := mul_le_mul_of_nonneg_left h3 (inv_pos.2 hx).le
  linarith

open Classical in
noncomputable def ex (h : E → E) (y : E) : E := if ‖y‖ < 1 then u (h (v y)) else y

lemma ex_ex (h k : E → E) (hk : ∀ x, k (h x) = x) (y : E) : ex k (ex h y) = y := by
  by_cases hy : ‖y‖ < 1
  · rw [show ex h y = u (h (v y)) from if_pos hy, ex, if_pos (norm_u_lt _), v_u, hk, u_v hy]
  · rw [show ex h y = y from if_neg hy, ex, if_neg hy]

lemma ex_cont (h : E → E) (hc : Continuous h) (C : ℝ) (hC : ∀ x, ‖h x - x‖ ≤ C) :
    Continuous (ex h) := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have est : ∀ y, ‖ex h y - y‖ ≤ 2 * C * max (1 - ‖y‖) 0 := by
    intro y
    by_cases hy : ‖y‖ < 1
    · rw [ex, if_pos hy, max_eq_left (by linarith)]
      have := u_dist (v y) (h (v y))
      rw [u_v hy, norm_v hy] at this
      refine this.trans (mul_le_mul_of_nonneg_right ?_ (by linarith))
      linarith [hC (v y)]
    · rw [ex, if_neg hy, sub_self, norm_zero]; positivity
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : ‖y‖ < 1
  · have hev : ex h =ᶠ[𝓝 y] fun y => u (h (v y)) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      exact if_pos hz
    refine ContinuousAt.congr ?_ hev.symm
    have hu : Continuous (u : E → E) := by
      unfold u
      exact Continuous.smul (Continuous.inv₀ (by fun_prop) fun x => by positivity) continuous_id
    have hv : ContinuousAt (v : E → E) y := by
      unfold v
      exact ContinuousAt.smul (ContinuousAt.inv₀ (by fun_prop) (by linarith)) continuousAt_id
    exact (hu.comp hc).continuousAt.comp hv
  · have h1 : Tendsto (fun z => ex h z - z) (𝓝 y) (𝓝 0) := by
      refine squeeze_zero_norm est ?_
      have : Continuous fun z : E => 2 * C * max (1 - ‖z‖) 0 := by fun_prop
      have h2 := this.tendsto y
      rwa [max_eq_right (by linarith), mul_zero] at h2
    have h2 := h1.add (tendsto_id (x := 𝓝 y))
    rw [ContinuousAt, show ex h y = y from if_neg hy]
    simpa using h2

lemma exists_P (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : ℝ) (hM : 0 < M) :
    ∃ P : E ≃ₜ E, ∀ x, ‖x‖ < M → P x = u x := by
  have hm0 : StrictMono fun t : ℝ => t / (1 + |t|) := by
    intro s t hst
    dsimp only
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    rcases abs_cases s with ⟨h1, h1'⟩ | ⟨h1, h1'⟩ <;> rcases abs_cases t with ⟨h2, h2'⟩ | ⟨h2, h2'⟩ <;>
      rw [h1, h2] <;> nlinarith
  have hm : StrictMono fun t : ℝ => t / (1 + |t|) + (max (t - M) 0 + min t 0) := by
    refine hm0.add_monotone ?_
    intro s t hst
    exact add_le_add (max_le_max (by linarith) le_rfl) (min_le_min hst le_rfl)
  have hc : Continuous fun t : ℝ => t / (1 + |t|) + (max (t - M) 0 + min t 0) := by
    refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun t => by positivity)
      (by fun_prop)
  obtain ⟨P, hP, -⟩ := exists_radial E _ hc hm (by simp [hM.le]) (fun t ht => by
      have : t / (1 + |t|) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht (by positivity)
      rw [max_eq_right (by linarith), min_eq_left ht]; linarith) 1 M one_pos (fun t ht => by
      have : 0 ≤ t / (1 + |t|) := by positivity
      have := le_max_left (t - M) 0
      rw [min_eq_right ht]; linarith)
  refine ⟨P, fun x hx => ?_⟩
  rw [hP]
  try dsimp only
  rw [max_eq_right (by linarith), min_eq_right (norm_nonneg _), abs_of_nonneg (norm_nonneg _), u]
  rcases eq_or_ne x 0 with rfl | h
  · simp
  · have := norm_ne_zero_iff.2 h
    congr 1
    field_simp
    try ring

open OMA.S_mo_273272

lemma annulus_of {n : ℕ} (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (H : ∀ R : ℝ, h '' closedBall 0 1 ⊆ ball 0 R →
      ∃ Φ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      (∀ x ∈ closedBall 0 1, Φ x = h x) ∧ Φ '' (closedBall 0 2 \ ball 0 1) = region h R) :
    AnnulusTheorem h := by
  intro R hR
  obtain ⟨Φ, h1, h2⟩ := H R hR
  refine ⟨⟨Φ, h1, h2⟩, ?_⟩
  rw [← h2]
  exact ⟨(Φ.image _).symm.trans annH⟩

lemma part1 {n : ℕ} (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hh : h ∈ Stable n) : AnnulusTheorem h := by
  have hl : Loc h := by
    unfold Stable at hh
    induction hh using Subgroup.closure_induction with
    | mem x hx => obtain ⟨U, h1, h2, h3⟩ := hx; exact loc_gen x U h1 h2 h3
    | one => exact fun r => ⟨1, fun x _ => rfl, 0, fun x _ => rfl⟩
    | mul x y _ _ hx hy => exact loc_mul x y hx hy
    | inv x _ hx => exact loc_inv x hx
  exact annulus_of h (fun R hR => loc_main h hl R hR)

lemma part2 {n : ℕ} (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hh : ∃ C : ℝ, ∀ x, dist (h x) x ≤ C) : h ∈ Stable n := by
  obtain ⟨C, hC⟩ := hh
  simp_rw [dist_eq_norm] at hC
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin n)) with hs | hs
  · exact Subgroup.subset_closure ⟨univ, isOpen_univ, univ_nonempty, fun x _ => Subsingleton.elim _ _⟩
  have hC' : ∀ x, ‖h.symm x - x‖ ≤ C := fun x => by
    have := hC (h.symm x)
    rwa [h.apply_symm_apply, norm_sub_rev] at this
  let G : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
    { toFun := ex h
      invFun := ex h.symm
      left_inv := ex_ex _ _ h.symm_apply_apply
      right_inv := ex_ex _ _ h.apply_symm_apply
      continuous_toFun := ex_cont _ h.continuous C hC
      continuous_invFun := ex_cont _ h.symm.continuous C hC' }
  have hG : ∀ x, G x = ex h x := fun x => rfl
  obtain ⟨P, hP⟩ := exists_P (EuclideanSpace ℝ (Fin n)) (‖h 0‖ + 1) (by positivity)
  let q : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) := P.trans (G.trans P.symm)
  have hq : ∀ x, q x = P.symm (G (P x)) := fun x => rfl
  have q1 : q ∈ Stable n := by
    refine Subgroup.subset_closure ⟨P ⁻¹' {x | 1 < ‖x‖},
      (isOpen_lt continuous_const continuous_norm).preimage P.continuous, ?_, fun x hx => ?_⟩
    · obtain ⟨z, hz⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin n)) 1
      exact ⟨P.symm z, by simpa using hz⟩
    · have hx' : 1 < ‖P x‖ := hx
      rw [hq, hG, ex, if_neg (by linarith), P.symm_apply_apply]
  have q2 : q⁻¹ * h ∈ Stable n := by
    refine Subgroup.subset_closure ⟨{x | ‖x‖ < ‖h 0‖ + 1} ∩ {x | ‖h x‖ < ‖h 0‖ + 1},
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_lt h.continuous.norm continuous_const), ⟨0, ?_, ?_⟩, fun x hx => ?_⟩
    · show ‖(0 : EuclideanSpace ℝ (Fin n))‖ < _
      rw [norm_zero]; positivity
    · show ‖h 0‖ < _
      linarith
    · show q.symm (h x) = x
      rw [q.symm_apply_eq, hq, hP x hx.1, hG, ex, if_pos (norm_u_lt _), v_u, ← hP _ hx.2,
        P.symm_apply_apply]
  have := (Stable n).mul_mem q1 q2
  rwa [mul_inv_cancel_left] at this

lemma part3 {n : ℕ} (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hh : ∀ (m : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)),
        h (x + WithLp.toLp 2 fun i => (m i : ℝ)) = h x + WithLp.toLp 2 fun i => (m i : ℝ)) :
    ∃ C : ℝ, ∀ x, dist (h x) x ≤ C := by
  have hK : IsCompact ((WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) '' Icc 0 1) :=
    isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (f := fun x => h x - x) (h.continuous.sub continuous_id).continuousOn
  refine ⟨C, fun x => ?_⟩
  set y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i => Int.fract (x i) with hy
  have hxy : x = y + WithLp.toLp 2 fun i => ((⌊x i⌋ : ℤ) : ℝ) := by
    ext i; simp [hy]
  have h1 := hC y ⟨_, ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, rfl⟩
  have h2 := hh (fun i => ⌊x i⌋) y
  rw [← hxy] at h2
  have gen : ∀ a b w z : EuclideanSpace ℝ (Fin n), z = b + w → a + w - z = a - b := by
    rintro a b w _ rfl
    abel
  have h3 : h x - x = h y - y := by
    rw [h2]
    exact gen _ _ _ _ hxy
  rw [dist_eq_norm, h3]
  exact h1

lemma part4 {n : ℕ} (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (hA : AnnulusTheorem (h * A.toHomeomorph)) : AnnulusTheorem h := by
  have e : ⇑(h * A.toHomeomorph) = h ∘ A := rfl
  have a1 : A '' closedBall 0 1 = closedBall 0 1 := by simp
  have a2 : A '' ball 0 1 = ball 0 1 := by simp
  have a3 : A.symm '' (closedBall 0 2 \ ball 0 1) = closedBall 0 2 \ ball 0 1 := by
    rw [image_diff A.symm.injective]; simp
  refine annulus_of h fun R hR => ?_
  obtain ⟨⟨Φ, h1, h2⟩, -⟩ := hA R (by rw [e, image_comp, a1]; exact hR)
  refine ⟨A.symm.toHomeomorph.trans Φ, fun x hx => ?_, ?_⟩
  · show Φ (A.symm x) = h x
    rw [h1 _ (by simpa using hx), e]
    simp
  · have e2 : ⇑(A.symm.toHomeomorph.trans Φ) = Φ ∘ A.symm := rfl
    rw [e2, image_comp, a3, h2, region, region, e, image_comp, a2]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_273272.main := by
  intro n
  refine ⟨OMA_Helpers.part1, OMA_Helpers.part2,
    fun h hh => OMA_Helpers.part2 h (OMA_Helpers.part3 h hh), fun H h => ?_⟩
  obtain ⟨A, hA⟩ := H h
  exact OMA_Helpers.part4 h A (OMA_Helpers.part1 _ hA)
