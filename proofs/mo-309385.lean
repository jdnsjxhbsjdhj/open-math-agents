import OMAStatements.S_mo_309385
import Mathlib
open Filter Topology OMA.S_mo_309385
namespace OMA_Helpers

lemma endpoint {g p : ℝ → ℝ} {a b : ℝ} {l : Filter ℝ} [l.NeBot]
    (hl : l = atBot ∨ l = atTop) (hg : ∀ x, HasDerivAt g (p x) x)
    (h : Tendsto g l (𝓝 a)) (hp : Tendsto p l (𝓝 b)) : b = 0 := by
  have hs : Tendsto (fun x : ℝ => x + 1) l l := by
    rcases hl with rfl | rfl
    · exact tendsto_atBot_add_const_right _ _ tendsto_id
    · exact tendsto_atTop_add_const_right _ _ tendsto_id
  choose t ht he using fun x : ℝ => exists_hasDerivAt_eq_slope g p
    (show x < x + 1 by linarith) (continuous_iff_continuousAt.mpr
      fun y => (hg y).continuousAt).continuousOn (fun y _ => hg y)
  have ht' : Tendsto t l l := by
    rcases hl with rfl | rfl
    · exact tendsto_atBot_mono (fun x => (ht x).2.le) hs
    · exact tendsto_atTop_mono (fun x => (ht x).1.le) tendsto_id
  apply tendsto_nhds_unique (hp.comp ht')
  simpa [Function.comp_def, he] using (h.comp hs).sub h

lemma system (n : ℕ) (C D : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (R : (Fin n → ℝ) → Fin n → ℝ) (c : ℝ) (uL uR : Fin n → ℝ)
    (u v w : ℝ → Fin n → ℝ) (hC : Continuous C) (hD : Continuous D)
    (hR : Continuous R) (hf : SystemFront n C D R c uL uR u v w) :
    R uL = 0 ∧ R uR = 0 := by
  obtain ⟨_, hw, eq, ul, ur, vl, vr⟩ := hf
  suffices ∀ (l : Filter ℝ) [l.NeBot], l = atBot ∨ l = atTop →
      ∀ a, Tendsto u l (𝓝 a) → Tendsto v l (𝓝 0) → R a = 0 from
    ⟨this _ (.inl rfl) _ ul vl, this _ (.inr rfl) _ ur vr⟩
  intro l inst hl a hu hv
  have mv (A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ha : Continuous A) :
      Tendsto (fun x => (A (u x)).mulVec (v x)) l (𝓝 0) := by
    have hc : Continuous (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        (A z.1).mulVec z.2) := (ha.comp continuous_fst).matrix_mulVec continuous_snd
    simpa [Function.comp_def] using (hc.tendsto (a, 0)).comp (hu.prodMk_nhds hv)
  have tw : Tendsto w l (𝓝 (-R a)) := by
    have ew : w = fun x => -(c • v x + (C (u x)).mulVec (v x) + R (u x)) := by
      funext x
      linear_combination (norm := abel) eq x
    rw [ew]
    simpa [Function.comp_def] using (((hv.const_smul c).add (mv C hC)).add
      ((hR.tendsto a).comp hu)).neg
  apply neg_eq_zero.mp
  funext i
  exact endpoint hl (fun x => hasDerivAt_pi.mp (hw x) i)
    (tendsto_pi_nhds.mp (mv D hD) i) (tendsto_pi_nhds.mp tw i)

lemma equal_limits {g p : ℝ → ℝ} {a b : ℝ} (hg : ∀ x, HasDerivAt g (p x) x)
    (hl : Tendsto g atBot (𝓝 a)) (hr : Tendsto g atTop (𝓝 b))
    (hz : ∀ x, p x = 0) : a = b := by
  have hc : g = fun _ => g 0 := funext fun x => is_const_of_deriv_eq_zero
    (fun y => (hg y).differentiableAt) (fun y => (hg y).deriv.trans (hz y)) x 0
  rw [hc] at hl hr
  exact (tendsto_nhds_unique hl tendsto_const_nhds).trans
    (tendsto_nhds_unique hr tendsto_const_nhds).symm

lemma scalar (κ d c : ℝ) (f : ℝ → ℝ) (uL uR : ℝ) (U V W : ℝ → ℝ)
    (hd : 0 < d) (hf : Continuous f) (hne : uL ≠ uR)
    (front : Front κ d c f uL uR U V W) :
    f uL = 0 ∧ f uR = 0 ∧
    (0 < c + κ ↔ 0 < ∫ s in uL..uR, f s) ∧
    (c + κ = 0 ↔ ∫ s in uL..uR, f s = 0) ∧
    (c + κ < 0 ↔ ∫ s in uL..uR, f s < 0) := by
  obtain ⟨hu, hv, eq, ul, ur, vl, vr⟩ := front
  have ends (l : Filter ℝ) [l.NeBot] (hl : l = atBot ∨ l = atTop)
      (a : ℝ) (tu : Tendsto U l (𝓝 a)) (tv : Tendsto V l (𝓝 0)) : f a = 0 := by
    have tw : Tendsto W l (𝓝 (-f a / d)) := by
      have ew : W = fun x => (c * V x + κ * V x - f (U x)) / d := by
        funext x
        apply (eq_div_iff hd.ne').mpr
        linarith [eq x]
      rw [ew]
      simpa [Function.comp_def] using (((tv.const_mul c).add (tv.const_mul κ)).sub
        ((hf.tendsto a).comp tu)).div_const d
    exact neg_eq_zero.mp ((div_eq_zero_iff.mp (endpoint hl hv tv tw)).resolve_right hd.ne')
  refine ⟨ends _ (.inl rfl) _ ul vl, ends _ (.inr rfl) _ ur vr, ?_⟩
  let F := fun y => ∫ s in uL..y, f s
  have df (y) : HasDerivAt F (f y) y := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  let E := fun x => F (U x) + d / 2 * (V x * V x)
  have de (x) : HasDerivAt E ((c + κ) * V x ^ 2) x := by
    convert! ((df (U x)).comp x (hu x)).add (((hv x).mul (hv x)).const_mul (d / 2)) using 1
    linear_combination V x * eq x
  have el : Tendsto E atBot (𝓝 0) := by
    simpa [E, Function.comp_def, F] using (((df uL).continuousAt.tendsto.comp ul).add
      ((vl.mul vl).const_mul (d / 2)))
  have er : Tendsto E atTop (𝓝 (F uR)) := by
    simpa [E, Function.comp_def] using (((df uR).continuousAt.tendsto.comp ur).add
      ((vr.mul vr).const_mul (d / 2)))
  have hz (h : c + κ = 0) : F uR = 0 :=
    (equal_limits de el er (fun x => by rw [h, zero_mul])).symm
  have pos (h : c + κ ≠ 0) : 0 < (c + κ) * F uR := by
    have dm (x) := (de x).const_mul (c + κ)
    have hm := monotone_of_hasDerivAt_nonneg dm (fun x => by
      rw [← mul_assoc, ← sq]; positivity)
    have left := el.const_mul (c + κ)
    rw [mul_zero] at left
    by_contra! hn
    have ec : (fun x => (c + κ) * E x) = fun _ => (0 : ℝ) :=
      funext fun x => le_antisymm ((hm.ge_of_tendsto (er.const_mul (c + κ)) x).trans hn)
        (hm.le_of_tendsto left x)
    apply hne
    apply equal_limits hu ul ur
    intro x
    have dx := dm x
    rw [ec] at dx
    have z := dx.unique (hasDerivAt_const x (0 : ℝ))
    simpa [h] using z
  change (0 < c + κ ↔ 0 < F uR) ∧ (c + κ = 0 ↔ F uR = 0) ∧ (c + κ < 0 ↔ F uR < 0)
  by_cases h : c + κ = 0
  · simp [h, hz h]
  rcases mul_pos_iff.mp (pos h) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> grind

lemma wave (a κ : ℝ) :
    ∃ U V W, Front κ 1 (Real.sqrt 2 * (1/2 - a) - κ) (cubic a) 0 1 U V W := by
  let r := Real.sqrt 2 / 2
  have hr : 0 < r := by unfold r; positivity
  let U := fun x : ℝ => (Real.exp (x * -r) + 1)⁻¹
  let V := fun x => r * (U x * (1 - U x))
  have du (x) : HasDerivAt U (V x) x := by
    have h := (((hasDerivAt_id' x).mul_const (-r)).exp.add_const 1).inv
      (by dsimp; positivity)
    convert! h using 1
    dsimp [V, U]
    field_simp
    ring
  refine ⟨U, V, fun x => r * (V x * (1 - U x) + U x * -V x), du,
    fun x => ((du x).mul ((du x).const_sub 1)).const_mul r, ?_, ?_⟩
  · intro x
    unfold cubic V r
    linear_combination (U x * (1 - U x) * (U x - a) / 2) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ul : Tendsto U atBot (𝓝 0) := by
    apply Tendsto.inv_tendsto_atTop
    apply tendsto_atTop_add_const_right
    exact Real.tendsto_exp_atTop.comp (tendsto_id.atBot_mul_const_of_neg (neg_lt_zero.mpr hr))
  have ur : Tendsto U atTop (𝓝 1) := by
    have t : Tendsto (fun x : ℝ => Real.exp (x * -r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (neg_lt_zero.mpr hr))
    simpa [U] using (t.add_const 1).inv₀ (by norm_num)
  exact ⟨ul, ur, by simpa [V] using (ul.mul (ul.const_sub 1)).const_mul r,
    by simpa [V] using (ur.mul (ur.const_sub 1)).const_mul r⟩

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_309385.main := by
  refine ⟨system, scalar, wave, ?_⟩
  intro a κ
  obtain ⟨U, V, W, hw⟩ := wave a κ
  have hf : Continuous (cubic a) := by unfold cubic; fun_prop
  have hs := (scalar _ _ _ _ _ _ _ _ _ zero_lt_one hf zero_ne_one hw).2.2.1
  constructor
  · rintro ⟨c, u, v, w, hc, h⟩
    have hp := hs.mpr ((scalar _ _ _ _ _ _ _ _ _ zero_lt_one hf zero_ne_one h).2.2.1.mp hc)
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2) (sub_nonpos.mpr hn)]
  · intro ha
    refine ⟨_, U, V, W, ?_, hw⟩
    rw [sub_add_cancel]
    exact mul_pos (by positivity) (sub_pos.mpr ha)
