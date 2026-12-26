import OMAStatements.S_arxiv_1803_04590
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_1803_04590

lemma circ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x u : E) (hx : ‖x‖ = 1)
    (hu : ‖u‖ = 1) (h : inner ℝ x u = (0:ℝ)) (a : ℝ) : ‖Real.cos a • x + Real.sin a • u‖ = 1 := by
  have h2 : ‖Real.cos a • x + Real.sin a • u‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, h, hx, hu]
    simp [sq_abs]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

lemma sky {m : ℕ} (p q : ℝ × EuclideanSpace ℝ (Fin m)) (hpq : p ≠ q) :
    (minkowskiSky p ∩ minkowskiSky q).Nonempty ↔ ‖q.2 - p.2‖ = |q.1 - p.1| := by
  constructor
  · rintro ⟨z, ⟨u, hu, h1⟩, ⟨w, hw, h2⟩⟩
    rw [h1, Prod.mk.injEq] at h2
    obtain ⟨h3, h4⟩ := h2
    subst h4
    have : q.2 - p.2 = (q.1 - p.1) • u := by
      rw [sub_smul]
      rw [sub_eq_sub_iff_sub_eq_sub] at h3
      rw [← neg_sub p.2 q.2, h3, neg_sub]
    rw [this, norm_smul, show ‖u‖ = 1 from hu, mul_one, Real.norm_eq_abs]
  · intro h
    have ha : q.1 - p.1 ≠ 0 := by
      intro h0
      rw [h0, abs_zero, norm_eq_zero, sub_eq_zero] at h
      exact hpq (Prod.ext (sub_eq_zero.1 h0).symm h.symm)
    set u := (q.1 - p.1)⁻¹ • (q.2 - p.2) with hudef
    have hu : u ∈ UnitSphere m := by
      show ‖u‖ = 1
      rw [hudef, norm_smul, h, norm_inv, Real.norm_eq_abs, inv_mul_cancel₀ (abs_ne_zero.2 ha)]
    have hv : q.2 - p.2 = (q.1 - p.1) • u := by
      rw [hudef, smul_inv_smul₀ ha]
    refine ⟨(p.2 - p.1 • u, u), ⟨u, hu, rfl⟩, ⟨u, hu, ?_⟩⟩
    rw [Prod.mk.injEq]
    refine ⟨?_, rfl⟩
    have h2 : q.2 = p.2 + (q.1 - p.1) • u := by rw [← hv]; abel
    show p.2 - p.1 • u = q.2 - q.1 • u
    rw [h2, sub_smul]
    abel

lemma unitex {m : ℕ} (hm : 1 ≤ m) (v : EuclideanSpace ℝ (Fin m)) :
    ∃ u ∈ UnitSphere m, inner ℝ v u = ‖v‖ := by
  by_cases hv : v = 0
  · refine ⟨EuclideanSpace.single ⟨0, hm⟩ 1, ?_, by simp [hv]⟩
    show ‖_‖ = 1
    simp
  · have : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · show ‖_‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp

lemma flow0 {m : ℕ} (s : ℝ) (hc : Real.cos s = 1) (hs : Real.sin s = 0)
    (z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1))) :
    sphereGeodesicFlow s z = z := by
  simp [sphereGeodesicFlow, hc, hs]

lemma perp {m : ℕ} (hm : 1 ≤ m) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    ∃ e : EuclideanSpace ℝ (Fin (m + 1)), ‖e‖ = 1 ∧ inner ℝ x e = (0:ℝ) := by
  let i : Fin (m+1) := 0
  let j : Fin (m+1) := ⟨1, by omega⟩
  have hij : i ≠ j := by
    intro h
    exact absurd (congrArg Fin.val h) (by simp [i, j])
  let z : EuclideanSpace ℝ (Fin (m + 1)) :=
    EuclideanSpace.single i (x j) - EuclideanSpace.single j (x i)
  by_cases hz : z = 0
  · have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin (m + 1)) => w j) hz
    have h2 : x i = 0 := by
      simpa [z, hij.symm] using h1
    refine ⟨EuclideanSpace.single i 1, by simp, ?_⟩
    simp [EuclideanSpace.inner_single_right, h2]
  · have : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
    refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]
    · rw [real_inner_smul_right]
      have : inner ℝ x z = (0:ℝ) := by
        simp [z, inner_sub_right, EuclideanSpace.inner_single_right, mul_comm]
      rw [this, mul_zero]

lemma frame {m : ℕ} (hm : 1 ≤ m) (x y : EuclideanSpace ℝ (Fin (m + 1)))
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : x ≠ y) :
    ∃ e : EuclideanSpace ℝ (Fin (m + 1)), ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi ∧ ‖e‖ = 1 ∧
      inner ℝ x e = (0:ℝ) ∧ y = Real.cos θ • x + Real.sin θ • e := by
  set k : ℝ := inner ℝ x y with hk
  have hk1 : |k| ≤ 1 := by
    have := abs_real_inner_le_norm x y
    rwa [hx, hy, mul_one] at this
  obtain ⟨hka, hkb⟩ := abs_le.1 hk1
  set w := y - k • x with hw
  have hxw : inner ℝ x w = (0:ℝ) := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, ← hk]
    ring
  have hwn : ‖w‖ ^ 2 = 1 - k ^ 2 := by
    rw [hw, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, ← hk, norm_smul, hx, hy,
      Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hc : Real.cos (Real.arccos k) = k := Real.cos_arccos hka hkb
  have hs : Real.sin (Real.arccos k) = ‖w‖ := by
    rw [Real.sin_arccos, ← hwn, Real.sqrt_sq (norm_nonneg _)]
  have hy' : y = k • x + w := by rw [hw]; abel
  by_cases h0 : w = 0
  · obtain ⟨e, he, hxe⟩ := perp hm x
    refine ⟨e, Real.arccos k, Real.arccos_nonneg _, Real.arccos_le_pi _, he, hxe, ?_⟩
    rw [hc, hs, h0, norm_zero, zero_smul, add_zero]
    rw [h0, add_zero] at hy'
    exact hy'
  · have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ⟨‖w‖⁻¹ • w, Real.arccos k, Real.arccos_nonneg _, Real.arccos_le_pi _, ?_, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]
    · rw [real_inner_smul_right, hxw, mul_zero]
    · rw [hc, hs, smul_inv_smul₀ this]
      exact hy'

end OMA_H_S

open OMA.S_arxiv_1803_04590 OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_04590.main := by
  refine ⟨fun p q h => sky p q h, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm p q
    have hd : ∀ u, minkowskiSupport q u - minkowskiSupport p u
        = inner ℝ (q.2 - p.2) u - (q.1 - p.1) := by
      intro u
      simp only [minkowskiSupport, inner_sub_left]
      ring
    obtain ⟨u1, hu1, e1⟩ := unitex hm (q.2 - p.2)
    obtain ⟨u2, hu2, e2⟩ := unitex hm (-(q.2 - p.2))
    rw [inner_neg_left, norm_neg] at e2
    have hb : ∀ u ∈ UnitSphere m, -‖q.2 - p.2‖ ≤ inner ℝ (q.2 - p.2) u ∧
        inner ℝ (q.2 - p.2) u ≤ ‖q.2 - p.2‖ := by
      intro u hu
      have := abs_real_inner_le_norm (q.2 - p.2) u
      rw [show ‖u‖ = 1 from hu, mul_one] at this
      exact abs_le.1 this
    constructor
    · rw [le_abs]
      constructor
      · rintro (h | h)
        · right
          intro u hu
          linarith [hd u, (hb u hu).2]
        · left
          intro u hu
          linarith [hd u, (hb u hu).1]
      · rintro (h | h)
        · right
          linarith [hd u2, h u2 hu2]
        · left
          linarith [hd u1, h u1 hu1]
    · rw [lt_abs]
      constructor
      · rintro (h | h)
        · right
          intro u hu
          linarith [hd u, (hb u hu).2]
        · left
          intro u hu
          linarith [hd u, (hb u hu).1]
      · rintro (h | h)
        · right
          linarith [hd u2, h u2 hu2]
        · left
          linarith [hd u1, h u1 hu1]
  · intro m hm p q q' h1 h2 γ hγ h0 h3
    have hf : ContinuousOn (fun s => ‖(γ s).2 - p.2‖ - |(γ s).1 - p.1|) (Set.Icc 0 1) :=
      ((hγ.snd.sub continuousOn_const).norm).sub ((hγ.fst.sub continuousOn_const).abs)
    have := intermediate_value_Ioo (zero_le_one) hf
    have hz : (0:ℝ) ∈ Set.Ioo (‖(γ 0).2 - p.2‖ - |(γ 0).1 - p.1|)
        (‖(γ 1).2 - p.2‖ - |(γ 1).1 - p.1|) := by
      rw [h0, h3]
      constructor <;> linarith
    obtain ⟨s, hs, hs0⟩ := this hz
    refine ⟨s, hs, ?_⟩
    by_cases hp : p = γ s
    · rw [← hp, Set.inter_self]
      obtain ⟨u, hu, -⟩ := unitex hm 0
      exact ⟨_, u, hu, rfl⟩
    · rw [sky p _ hp]
      simp only at hs0
      linarith
  · intro m p q h
    have hn : ∀ s : ℝ, 0 ≤ s → ‖(p.2 + (1+s) • (q.2 - p.2)) - p.2‖ = (1 + s) * ‖q.2 - p.2‖ := by
      intro s hs
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by linarith)]
    refine ⟨fun s => (q.1, p.2 + (1+s) • (q.2 - p.2)), by fun_prop, ?_, ?_, hn⟩
    · simp
    · intro s hs
      have hlt : |q.1 - p.1| < ‖(p.2 + (1+s) • (q.2 - p.2)) - p.2‖ := by
        rw [hn s hs]
        nlinarith [norm_nonneg (q.2 - p.2)]
      have hne : p ≠ (q.1, p.2 + (1+s) • (q.2 - p.2)) := by
        intro e
        have e2 := congrArg Prod.snd e
        simp only at e2
        rw [← e2, sub_self, norm_zero] at hlt
        exact absurd hlt (not_lt.2 (abs_nonneg _))
      rw [← Set.not_nonempty_iff_eq_empty, sky p _ hne]
      exact ne_of_gt hlt
  · intro m s xu ⟨h1, h2, h3⟩
    refine ⟨⟨circ _ _ h1 h2 h3 s, ?_, ?_⟩, flow0 _ Real.cos_two_pi Real.sin_two_pi _⟩
    · have := circ xu.1 xu.2 h1 h2 h3 (s + Real.pi / 2)
      rwa [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at this
    · simp only [sphereGeodesicFlow, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_self_eq_norm_sq, h1, h2, h3, real_inner_comm xu.1 xu.2]
      ring
  · intro m hm x y hx hy hxy
    have f1 : ∀ z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)),
        sphereGeodesicFlow (-(2 * Real.pi)) z = z :=
      flow0 _ (by simp) (by simp)
    have f2 : ∀ z : EuclideanSpace ℝ (Fin (m + 1)) × EuclideanSpace ℝ (Fin (m + 1)),
        sphereGeodesicFlow (-0) z = z := flow0 _ (by simp) (by simp)
    have heq : einsteinSky (2 * Real.pi) y = einsteinSky 0 y := by
      simp only [einsteinSky, f1, f2]
    refine ⟨heq, ?_, ?_⟩
    · rw [heq, Set.eq_empty_iff_forall_notMem]
      rintro z ⟨⟨u, _, h1⟩, ⟨w, _, h2⟩⟩
      rw [f2] at h1 h2
      rw [h1, Prod.mk.injEq] at h2
      exact hxy h2.1.symm
    · obtain ⟨e, θ, h0, hπ, he, hxe, hye⟩ := frame hm x y hx hy hxy
      have hpi := Real.pi_pos
      set c := θ / (2 * Real.pi) with hc
      have hc0 : 0 ≤ c := div_nonneg h0 (by positivity)
      have hc1 : c < 1 := by
        rw [hc, div_lt_one (by positivity)]
        linarith
      have h2 : c * (2 * Real.pi) = θ := by
        rw [hc]; field_simp
      refine ⟨fun t => Real.cos (c*t) • x + Real.sin (c*t) • e,
        fun t => c • ((-Real.sin (c*t)) • x + Real.cos (c*t) • e), by simp, ?_, ?_, ?_, ?_⟩
      · simp only [h2]
        exact hye.symm
      · intro t
        exact circ x e hx he hxe _
      · intro t
        have hl : HasDerivAt (fun t : ℝ => c * t) c t := by
          simpa using (hasDerivAt_id t).const_mul c
        have := (hl.cos.smul_const x).add (hl.sin.smul_const e)
        refine this.congr_deriv ?_
        beta_reduce
        rw [smul_add, smul_smul, smul_smul]
        congr 2 <;> ring
      · intro t
        have := circ x e hx he hxe (c*t + Real.pi / 2)
        rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two] at this
        rw [norm_smul, this, mul_one, Real.norm_of_nonneg hc0]
        exact hc1
