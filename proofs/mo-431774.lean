import OMAStatements.S_mo_431774

open OMA.S_mo_431774
open scoped Manifold ContDiff EuclideanSpace

noncomputable section

namespace SphereTransport

abbrev V := EuclideanSpace ℝ (Fin (2 + 1))
abbrev SpaceTime := ℝ × S2 × S2
abbrev timeModel := 𝓘(ℝ, ℝ).prod productModel

/-- 关于法向量 u 的正交平面作镜面反射。 -/
def mirror (u : V) (y : S2) : S2 :=
  ⟨(ℝ ∙ u)ᗮ.reflection (y : V), by
    rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]⟩

theorem twice (u : V) (y : S2) : mirror u (mirror u y) = y := by
  apply Subtype.ext
  exact Submodule.reflection_reflection _ _

theorem exchange (a b : S2) : mirror ((a : V) - (b : V)) a = b := by
  apply Subtype.ext
  exact Submodule.reflection_sub ((norm_eq_of_mem_sphere a).trans (norm_eq_of_mem_sphere b).symm)

theorem mirror_dist (u : V) (y z : S2) : dist (mirror u y) (mirror u z) = dist y z :=
  (ℝ ∙ u)ᗮ.reflection.dist_map (y : V) (z : V)

/-- 采用 t² 使法向量在整个实时间轴上非零。 -/
def normal (t : ℝ) (a b : S2) : V := (a : V) - (t * t) • (b : V)

theorem normal_ne (t : ℝ) {a b : S2} (hab : a ≠ b) : normal t a b ≠ 0 := by
  intro hz
  have he : (a : V) = (t * t) • (b : V) := sub_eq_zero.mp hz
  have ht := congrArg norm he
  rw [norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one,
    Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg t)] at ht
  rw [← ht, one_smul] at he
  exact hab (Subtype.ext he)

theorem smooth_coe : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ (fun x : S2 => (x : V)) :=
  contMDiff_coe_sphere (n := 2) (E := V)

theorem smooth_inner {u v : SpaceTime → V}
    (hu : ContMDiff timeModel 𝓘(ℝ, V) ∞ u)
    (hv : ContMDiff timeModel 𝓘(ℝ, V) ∞ v) :
    ContMDiff timeModel 𝓘(ℝ, ℝ) ∞ (fun p => inner ℝ (u p) (v p)) :=
  (contDiff_inner (𝕜 := ℝ) (E := V)).contMDiff.comp (hu.prodMk_space hv)

theorem smooth_mirror {u : SpaceTime → V} {y : SpaceTime → S2}
    (hu : ContMDiff timeModel 𝓘(ℝ, V) ∞ u) (hne : ∀ p, u p ≠ 0)
    (hy : ContMDiff timeModel (𝓡 2) ∞ y) :
    ContMDiff timeModel (𝓡 2) ∞ (fun p => mirror (u p) (y p)) := by
  have hv := smooth_coe.comp hy
  have hq := (smooth_inner hu hv).div₀ (smooth_inner hu hu)
    (fun p => inner_self_ne_zero.mpr (hne p))
  have hw := hq.smul hu
  apply ContMDiff.codRestrict_sphere (n := 2) (E := V)
  simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
    two_smul, RCLike.ofReal_real_eq_id, id_eq, ← real_inner_self_eq_norm_sq]
  exact ((hw.add hw).sub hv).neg

variable {h f g : S2 → S2}

theorem smooth_step (hh : ContMDiff (𝓡 2) (𝓡 2) ∞ h)
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hf' : ∀ x, h x ≠ f x)
    {y : SpaceTime → S2} (hy : ContMDiff timeModel (𝓡 2) ∞ y) :
    ContMDiff timeModel (𝓡 2) ∞
      (fun p : SpaceTime => mirror (normal p.1 (h p.2.1) (f p.2.1)) (y p)) := by
  have ht : ContMDiff timeModel 𝓘(ℝ, ℝ) ∞ (fun p : SpaceTime => p.1) := contMDiff_fst
  have hx : ContMDiff timeModel (𝓡 2) ∞ (fun p : SpaceTime => p.2.1) := contMDiff_snd.fst
  refine smooth_mirror ?_ (fun p => normal_ne p.1 (hf' p.2.1)) hy
  exact (smooth_coe.comp (hh.comp hx)).sub ((ht.mul ht).smul (smooth_coe.comp (hf.comp hx)))

/-- 两次反射在 t = 0 时相消，在 t = 1 时经由 h 把 f 送到 g。 -/
def move (h f g : S2 → S2) (t : ℝ) (p : S2 × S2) : S2 × S2 :=
  (p.1, mirror (normal t (h p.1) (g p.1)) (mirror (normal t (h p.1) (f p.1)) p.2))

theorem undo (h f g : S2 → S2) (t : ℝ) (p : S2 × S2) :
    move h g f t (move h f g t p) = p := by
  simp only [move, twice]

theorem smooth_move (hh : ContMDiff (𝓡 2) (𝓡 2) ∞ h)
    (hf : ContMDiff (𝓡 2) (𝓡 2) ∞ f) (hg : ContMDiff (𝓡 2) (𝓡 2) ∞ g)
    (hf' : ∀ x, h x ≠ f x) (hg' : ∀ x, h x ≠ g x) :
    ContMDiff timeModel productModel ∞ (fun p : SpaceTime => move h f g p.1 p.2) := by
  have hx : ContMDiff timeModel (𝓡 2) ∞ (fun p : SpaceTime => p.2.1) := contMDiff_snd.fst
  have hy : ContMDiff timeModel (𝓡 2) ∞ (fun p : SpaceTime => p.2.2) := contMDiff_snd.snd
  exact hx.prodMk (smooth_step hh hg hg' (smooth_step hh hf hf' hy))

theorem slice {F : ℝ → S2 × S2 → S2 × S2}
    (hF : ContMDiff timeModel productModel ∞ (fun p : SpaceTime => F p.1 p.2)) (t : ℝ) :
    ContMDiff productModel productModel ∞ (F t) := by
  have ht : ContMDiff productModel 𝓘(ℝ, ℝ) ∞ (fun _ : S2 × S2 => t) := contMDiff_const
  exact hF.comp (ht.prodMk contMDiff_id)

theorem at_one (h f g : S2 → S2) (x : S2) : move h f g 1 (x, f x) = (x, g x) := by
  have he : mirror ((h x : V) - (f x : V)) (f x) = h x := by
    calc
      _ = mirror ((h x : V) - (f x : V)) (mirror ((h x : V) - (f x : V)) (h x)) :=
        congrArg (mirror ((h x : V) - (f x : V))) (exchange (h x) (f x)).symm
      _ = h x := twice _ _
  simp only [move, normal, one_mul, one_smul, he, exchange]

end SphereTransport

open SphereTransport

theorem OMA.solution : type_of% @OMA.S_mo_431774.main := by
  intro f g h hf hg hh hf' hg'
  have forward := smooth_move hh hf hg hf' hg'
  have backward := smooth_move hh hg hf hg' hf'
  let Φ : ℝ → Diffeomorph productModel productModel (S2 × S2) (S2 × S2) ∞ := fun t =>
    { toFun := move h f g t
      invFun := move h g f t
      left_inv := undo h f g t
      right_inv := undo h g f t
      contMDiff_toFun := slice forward t
      contMDiff_invFun := slice backward t }
  refine ⟨Φ, forward, backward, ?_, at_one h f g, ?_, ?_, ?_⟩
  · intro p
    change move h f g 0 p = p
    simp only [move, normal, zero_mul, zero_smul, sub_zero, twice]
  · intro t x y
    rfl
  · intro t x y z
    change dist (move h f g t (x, y)).2 (move h f g t (x, z)).2 = dist y z
    simp only [move, mirror_dist]
  · intro x hx t y
    change move h f g t (x, y) = (x, y)
    simp only [move, hx, twice]

end
