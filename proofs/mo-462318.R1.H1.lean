-- Credit: @longvvy
import OMAReductions.R_mo_462318_R1

/-!
# Proof of `mo-462318.R1.H1` (1D Bi-Lipschitz Stable Homeomorphism Theorem on `S¹`)

Every orientation-preserving (`TopStable`) bi-Lipschitz permutation `f` of the unit circle `Sph 1`
is `LipStable` (a finite product of bi-Lipschitz permutations each fixing a nonempty open arc).

Proof outline:
1. Establish exact chordal-vs-circular distance equivalence `(2/π) d_circ ≤ d ≤ d_circ` via
   `γ(θ) = (cos θ, sin θ)` and Jordan's inequality.
2. Show every rotation `rot θ` is `LipStable` by factoring small rotations into two piecewise-linear
   bi-Lipschitz arc-fixing maps.
3. Prove every `TopStable` permutation preserves the counterclockwise triple determinant `ccw > 0`.
4. Compose `f` with a rotation so `h = rot θ * f` fixes `γ 0`; by (3), `h` induces a strictly
   increasing bi-Lipschitz bijection `φ : [0, 2π] → [0, 2π]` fixing `0` and `2π`.
5. Factor `φ = ψ ∘ (ψ⁻¹ ∘ φ)` where `ψ` matches `φ` on `[0, δ]`, interpolates linearly on `[δ, π]`,
   and is the identity on `[π, 2π]`; both factors are bi-Lipschitz and fix nonempty open arcs.
-/

namespace MO462318H1

open OMA.S_mo_462318

/-! ### Part 1: Basic Closure Properties of `IsBiLipschitz`, `FixesOpen`, `TopStable`, `LipStable` -/

private lemma isBiLipschitz_one {X : Type} [PseudoMetricSpace X] :
    IsBiLipschitz (1 : Equiv.Perm X) :=
  ⟨1, LipschitzWith.id, LipschitzWith.id⟩

private lemma isBiLipschitz_inv {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (hg : IsBiLipschitz g) : IsBiLipschitz g⁻¹ := by
  rcases hg with ⟨K, h1, h2⟩
  exact ⟨K, h2, h1⟩

private lemma isBiLipschitz_mul {X : Type} [PseudoMetricSpace X] {f g : Equiv.Perm X}
    (hf : IsBiLipschitz f) (hg : IsBiLipschitz g) : IsBiLipschitz (f * g) := by
  rcases hf with ⟨Kf, hf1, hf2⟩
  rcases hg with ⟨Kg, hg1, hg2⟩
  refine ⟨Kf * Kg, hf1.comp hg1, ?_⟩
  rw [mul_comm]; exact hg2.comp hf2

private lemma isHomeo_of_isBiLipschitz {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (hg : IsBiLipschitz g) : IsHomeo g := by
  rcases hg with ⟨_, h1, h2⟩
  exact ⟨h1.continuous, h2.continuous⟩

private lemma fixesOpen_inv {X : Type} [TopologicalSpace X] {g : Equiv.Perm X}
    (hg : FixesOpen g) : FixesOpen g⁻¹ := by
  rcases hg with ⟨U, hU, hne, hfix⟩
  refine ⟨U, hU, hne, fun x hx => ?_⟩
  change g.symm x = x
  rw [Equiv.symm_apply_eq]
  exact (hfix x hx).symm

private lemma lipStable_one {X : Type} [PseudoMetricSpace X] :
    LipStable (1 : Equiv.Perm X) :=
  ⟨[], by simp, rfl⟩

private lemma lipStable_single {X : Type} [PseudoMetricSpace X] {g : Equiv.Perm X}
    (h1 : IsBiLipschitz g) (h2 : FixesOpen g) : LipStable g :=
  ⟨[g], by simpa using And.intro h1 h2, by simp⟩

private lemma lipStable_mul {X : Type} [PseudoMetricSpace X] {f g : Equiv.Perm X}
    (hf : LipStable f) (hg : LipStable g) : LipStable (f * g) := by
  rcases hf with ⟨lf, hlf, rfl⟩
  rcases hg with ⟨lg, hlg, rfl⟩
  refine ⟨lf ++ lg, ?_, List.prod_append⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hlf x h
  · exact hlg x h

private lemma lipStable_inv {X : Type} [PseudoMetricSpace X] {f : Equiv.Perm X}
    (hf : LipStable f) : LipStable f⁻¹ := by
  rcases hf with ⟨l, hl, rfl⟩
  refine ⟨l.reverse.map (·⁻¹), ?_, ?_⟩
  · intro g hg
    rcases List.mem_map.mp hg with ⟨x, hx, rfl⟩
    have hx' := hl x (List.mem_reverse.mp hx)
    exact ⟨isBiLipschitz_inv hx'.1, fixesOpen_inv hx'.2⟩
  · clear hl
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_inv_rev, ih]

private lemma lipStable_pow {X : Type} [PseudoMetricSpace X] {f : Equiv.Perm X}
    (hf : LipStable f) : ∀ n : ℕ, LipStable (f ^ n)
  | 0 => by simp [lipStable_one]
  | n + 1 => by rw [pow_succ]; exact lipStable_mul (lipStable_pow hf n) hf

private lemma topStable_of_lipStable {X : Type} [PseudoMetricSpace X] {f : Equiv.Perm X}
    (hf : LipStable f) : TopStable f := by
  rcases hf with ⟨l, hl, rfl⟩
  exact ⟨l, fun g hg => ⟨isHomeo_of_isBiLipschitz (hl g hg).1, (hl g hg).2⟩, rfl⟩

private lemma topStable_mul {X : Type} [TopologicalSpace X] {f g : Equiv.Perm X}
    (hf : TopStable f) (hg : TopStable g) : TopStable (f * g) := by
  rcases hf with ⟨lf, hlf, rfl⟩
  rcases hg with ⟨lg, hlg, rfl⟩
  refine ⟨lf ++ lg, ?_, List.prod_append⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hlf x h
  · exact hlg x h

/-! ### Part 2: Geometry of `Sph 1`, Angle Coordinates, and Chordal-vs-Circular Distance -/

private noncomputable def mkSph (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : Sph 1 :=
  ⟨WithLp.toLp 2 ![x, y], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, h]⟩

private lemma mkSph_coord0 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : (mkSph x y h).1 0 = x := rfl
private lemma mkSph_coord1 (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) : (mkSph x y h).1 1 = y := rfl

private lemma sph_sq_sum (p : Sph 1) : (p.1 0) ^ 2 + (p.1 1) ^ 2 = 1 := by
  have hnorm : ‖p.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hsq : ‖p.1‖ ^ 2 = 1 := by rw [hnorm]; norm_num
  rw [EuclideanSpace.norm_eq] at hsq
  have hnn : 0 ≤ (p.1 0) ^ 2 + (p.1 1) ^ 2 := by positivity
  have h2 : ∑ i : Fin 2, ‖p.1 i‖ ^ 2 = (p.1 0) ^ 2 + (p.1 1) ^ 2 := by
    simp [Fin.sum_univ_two]
  rw [h2, Real.sq_sqrt hnn] at hsq
  exact hsq

private lemma sph_ext {p q : Sph 1} (h0 : p.1 0 = q.1 0) (h1 : p.1 1 = q.1 1) : p = q := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

private lemma sph_dist_eq (p q : Sph 1) :
    dist p q = Real.sqrt ((p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2) := by
  change dist p.1 q.1 = _
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_two]

private noncomputable def γ (θ : ℝ) : Sph 1 :=
  mkSph (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ)

private lemma γ_coord0 (θ : ℝ) : (γ θ).1 0 = Real.cos θ := rfl
private lemma γ_coord1 (θ : ℝ) : (γ θ).1 1 = Real.sin θ := rfl

private lemma γ_add_two_pi (θ : ℝ) : γ (θ + 2 * Real.pi) = γ θ :=
  sph_ext (Real.cos_add_two_pi θ) (Real.sin_add_two_pi θ)

private lemma γ_dist_eq (a b : ℝ) :
    dist (γ a) (γ b) = 2 * |Real.sin ((a - b) / 2)| := by
  rw [sph_dist_eq, γ_coord0, γ_coord0, γ_coord1, γ_coord1]
  have htrig : (Real.cos a - Real.cos b) ^ 2 + (Real.sin a - Real.sin b) ^ 2 =
      (2 * |Real.sin ((a - b) / 2)|) ^ 2 := by
    have hc1 := Real.cos_sq_add_sin_sq a
    have hc2 := Real.cos_sq_add_sin_sq b
    have hsub := Real.cos_sub a b
    have hhalf : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have := Real.cos_two_mul ((a - b) / 2)
      have hsq := Real.cos_sq_add_sin_sq ((a - b) / 2)
      have hmul : 2 * ((a - b) / 2) = a - b := by ring
      rw [hmul] at this
      linarith
    rw [mul_pow, sq_abs]
    nlinarith
  rw [htrig, Real.sqrt_sq (by positivity)]

private noncomputable def dCirc (a b : ℝ) : ℝ :=
  min |a - b| (2 * Real.pi - |a - b|)

private lemma dCirc_nonneg {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi))
    (hb : b ∈ Set.Icc 0 (2 * Real.pi)) : 0 ≤ dCirc a b := by
  have hab : |a - b| ≤ 2 * Real.pi := by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  exact le_min (abs_nonneg _) (by linarith)

private lemma dCirc_le_pi {a b : ℝ} : dCirc a b ≤ Real.pi := by
  unfold dCirc
  rcases le_total |a - b| Real.pi with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

private lemma dist_γ_le_dCirc {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi))
    (hb : b ∈ Set.Icc 0 (2 * Real.pi)) :
    dist (γ a) (γ b) ≤ dCirc a b := by
  rw [γ_dist_eq]
  have hab : |a - b| ≤ 2 * Real.pi := by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have h1 : 2 * |Real.sin ((a - b) / 2)| ≤ |a - b| := by
    have h : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    linarith
  have h2 : 2 * |Real.sin ((a - b) / 2)| ≤ 2 * Real.pi - |a - b| := by
    have hsin : |Real.sin ((a - b) / 2)| = Real.sin ((2 * Real.pi - |a - b|) / 2) := by
      have harg : (2 * Real.pi - |a - b|) / 2 = Real.pi - |a - b| / 2 := by ring
      rw [harg, Real.sin_pi_sub]
      have hnn : 0 ≤ Real.sin (|a - b| / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
      rcases le_total 0 (a - b) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (by rwa [abs_of_nonneg hpos] at hnn)]
      · rw [abs_of_nonpos hneg]
        have heq : (a - b) / 2 = -(-(a - b) / 2) := by ring
        rw [heq, Real.sin_neg, abs_neg, abs_of_nonneg (by rwa [abs_of_nonpos hneg] at hnn)]
    rw [hsin]
    have h := Real.sin_le (by linarith : 0 ≤ (2 * Real.pi - |a - b|) / 2)
    linarith
  exact le_min h1 h2

private lemma dCirc_le_pi_div_two_mul_dist_γ {a b : ℝ} (ha : a ∈ Set.Icc 0 (2 * Real.pi))
    (hb : b ∈ Set.Icc 0 (2 * Real.pi)) :
    (2 / Real.pi) * dCirc a b ≤ dist (γ a) (γ b) := by
  rw [γ_dist_eq]
  have hab : |a - b| ≤ 2 * Real.pi := by
    rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hsin_eq : |Real.sin ((a - b) / 2)| = Real.sin (dCirc a b / 2) := by
    unfold dCirc
    rcases le_total |a - b| Real.pi with hle | hge
    · rw [min_eq_left (by linarith)]
      have hnn : 0 ≤ Real.sin (|a - b| / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
      rcases le_total 0 (a - b) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (by rwa [abs_of_nonneg hpos] at hnn)]
      · rw [abs_of_nonpos hneg]
        have heq : (a - b) / 2 = -(-(a - b) / 2) := by ring
        rw [heq, Real.sin_neg, abs_neg, abs_of_nonneg (by rwa [abs_of_nonpos hneg] at hnn)]
    · rw [min_eq_right (by linarith)]
      have harg : (2 * Real.pi - |a - b|) / 2 = Real.pi - |a - b| / 2 := by ring
      rw [harg, Real.sin_pi_sub]
      have hnn : 0 ≤ Real.sin (|a - b| / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
      rcases le_total 0 (a - b) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (by rwa [abs_of_nonneg hpos] at hnn)]
      · rw [abs_of_nonpos hneg]
        have heq : (a - b) / 2 = -(-(a - b) / 2) := by ring
        rw [heq, Real.sin_neg, abs_neg, abs_of_nonneg (by rwa [abs_of_nonpos hneg] at hnn)]
  rw [hsin_eq]
  have h0 : 0 ≤ dCirc a b / 2 := by linarith [dCirc_nonneg ha hb]
  have hpi : dCirc a b / 2 ≤ Real.pi / 2 := by linarith [dCirc_le_pi (a := a) (b := b)]
  have hjordan := Real.mul_le_sin h0 hpi
  linarith

private lemma γ_injOn_Ico : Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) := by
  intro a ha b hb heq
  have hdist : dist (γ a) (γ b) = 0 := by rw [heq, dist_self]
  have hd0 : dCirc a b ≤ 0 := by
    have h := dCirc_le_pi_div_two_mul_dist_γ ⟨ha.1, le_of_lt ha.2⟩ ⟨hb.1, le_of_lt hb.2⟩
    rw [hdist] at h
    have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    nlinarith
  have hd : dCirc a b = 0 := le_antisymm hd0 (dCirc_nonneg ⟨ha.1, le_of_lt ha.2⟩ ⟨hb.1, le_of_lt hb.2⟩)
  unfold dCirc at hd
  rcases min_cases |a - b| (2 * Real.pi - |a - b|) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hd; exact sub_eq_zero.mp (abs_eq_zero.mp hd)
  · rw [h] at hd
    have : |a - b| = 2 * Real.pi := by linarith
    rcases le_total a b with hle | hge
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at this; linarith [ha.1, hb.2]
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at this; linarith [hb.1, ha.2]

private noncomputable def arg (p : Sph 1) : ℝ :=
  let a := Complex.arg ⟨p.1 0, p.1 1⟩
  if 0 ≤ a then a else a + 2 * Real.pi

private lemma arg_mem_Ico (p : Sph 1) : arg p ∈ Set.Ico 0 (2 * Real.pi) := by
  dsimp only [arg]
  have hlo := Complex.neg_pi_lt_arg ⟨p.1 0, p.1 1⟩
  have hhi := Complex.arg_le_pi ⟨p.1 0, p.1 1⟩
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · exact ⟨by linarith, by linarith⟩

private lemma γ_arg (p : Sph 1) : γ (arg p) = p := by
  let z : ℂ := ⟨p.1 0, p.1 1⟩
  have hznorm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    change Real.sqrt (p.1 0 * p.1 0 + p.1 1 * p.1 1) = 1
    rw [← sq, ← sq, sph_sq_sum p, Real.sqrt_one]
  have hcos : Real.cos (Complex.arg z) = p.1 0 := by
    have := Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hznorm; norm_num at hznorm)
    rw [hznorm, div_one] at this
    exact this
  have hsin : Real.sin (Complex.arg z) = p.1 1 := by
    have := Complex.sin_arg z
    rw [hznorm, div_one] at this
    exact this
  dsimp only [arg]
  split_ifs
  · exact sph_ext hcos hsin
  · rw [γ_add_two_pi]; exact sph_ext hcos hsin

private lemma arg_γ {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) : arg (γ θ) = θ :=
  γ_injOn_Ico (arg_mem_Ico (γ θ)) hθ (γ_arg (γ θ))

private lemma γ_continuous : Continuous γ := by
  apply Continuous.subtype_mk
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_cos
  · exact Real.continuous_sin

private lemma isOpen_γ_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 2 * Real.pi) :
    IsOpen (γ '' Set.Ioo a b) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨t, ht, rfl⟩
  let r : ℝ := min (t - a) (b - t)
  have hr : 0 < r := lt_min (by linarith [ht.1]) (by linarith [ht.2])
  refine ⟨(2 / Real.pi) * r, mul_pos (div_pos two_pos Real.pi_pos) hr, fun p hp => ?_⟩
  rw [Metric.mem_ball] at hp
  have hp_mem := arg_mem_Ico p
  have ht_mem : t ∈ Set.Icc 0 (2 * Real.pi) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcirc : dCirc (arg p) t < r := by
    have h1 := dCirc_le_pi_div_two_mul_dist_γ ⟨hp_mem.1, le_of_lt hp_mem.2⟩ ht_mem
    rw [γ_arg p] at h1
    have hpos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    nlinarith
  have habs : |arg p - t| < r := by
    unfold dCirc at hcirc
    rcases min_cases |arg p - t| (2 * Real.pi - |arg p - t|) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rwa [hm] at hcirc
    · rw [hm] at hcirc
      have hr1 : r ≤ t := by linarith [min_le_left (t - a) (b - t)]
      have hr2 : r ≤ 2 * Real.pi - t := by linarith [min_le_right (t - a) (b - t)]
      rcases le_total (arg p) t with hle | hge
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hcirc; linarith [hp_mem.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hcirc; linarith [hp_mem.2]
  have habs' := abs_lt.mp habs
  have hmem : arg p ∈ Set.Ioo a b :=
    ⟨by linarith [min_le_left (t - a) (b - t)], by linarith [min_le_right (t - a) (b - t)]⟩
  exact ⟨arg p, hmem, γ_arg p⟩

private lemma continuousOn_arg : ContinuousOn arg {p : Sph 1 | p ≠ γ 0} := by
  intro p hp
  have harg_ne : arg p ≠ 0 := by
    intro h0; exact hp (by rw [← γ_arg p, h0])
  have hp_mem := arg_mem_Ico p
  have hpos : 0 < arg p := lt_of_le_of_ne hp_mem.1 (Ne.symm harg_ne)
  have hlt : arg p < 2 * Real.pi := hp_mem.2
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let r : ℝ := min ε (min (arg p) (2 * Real.pi - arg p))
  have hr : 0 < r := lt_min hε (lt_min hpos (by linarith))
  refine ⟨(2 / Real.pi) * r, mul_pos (div_pos two_pos Real.pi_pos) hr, fun q _ hq => ?_⟩
  have hq_mem := arg_mem_Ico q
  have hcirc : dCirc (arg q) (arg p) < r := by
    have h1 := dCirc_le_pi_div_two_mul_dist_γ ⟨hq_mem.1, le_of_lt hq_mem.2⟩ ⟨hp_mem.1, le_of_lt hp_mem.2⟩
    rw [γ_arg q, γ_arg p] at h1
    have h2pi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    nlinarith
  have habs : |arg q - arg p| < r := by
    unfold dCirc at hcirc
    rcases min_cases |arg q - arg p| (2 * Real.pi - |arg q - arg p|) with ⟨hm, _⟩ | ⟨hm, _⟩
    · rwa [hm] at hcirc
    · rw [hm] at hcirc
      have hr1 : r ≤ arg p := (min_le_right _ _).trans (min_le_left _ _)
      have hr2 : r ≤ 2 * Real.pi - arg p := (min_le_right _ _).trans (min_le_right _ _)
      rcases le_total (arg q) (arg p) with hle | hge
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hcirc; linarith [hq_mem.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hcirc; linarith [hq_mem.2]
  rw [Real.dist_eq]
  exact lt_of_lt_of_le habs (min_le_left _ _)

/-! ### Part 3: Building Bi-Lipschitz Circle Maps from `[0, 2π]` Bijections -/

private noncomputable def permOfInterval (φ ψ : ℝ → ℝ)
    (hφ_mem : ∀ t ∈ Set.Ico 0 (2 * Real.pi), φ t ∈ Set.Ico 0 (2 * Real.pi))
    (hψ_mem : ∀ t ∈ Set.Ico 0 (2 * Real.pi), ψ t ∈ Set.Ico 0 (2 * Real.pi))
    (hleft : ∀ t ∈ Set.Ico 0 (2 * Real.pi), ψ (φ t) = t)
    (hright : ∀ t ∈ Set.Ico 0 (2 * Real.pi), φ (ψ t) = t) : Equiv.Perm (Sph 1) where
  toFun p := γ (φ (arg p))
  invFun p := γ (ψ (arg p))
  left_inv p := by dsimp only; rw [arg_γ (hφ_mem _ (arg_mem_Ico p)), hleft _ (arg_mem_Ico p), γ_arg p]
  right_inv p := by dsimp only; rw [arg_γ (hψ_mem _ (arg_mem_Ico p)), hright _ (arg_mem_Ico p), γ_arg p]

private noncomputable def piDiv2 : NNReal := ⟨Real.pi / 2, by positivity⟩

private lemma lipschitz_of_interval {φ : ℝ → ℝ} {L : NNReal}
    (hmono : MonotoneOn φ (Set.Icc 0 (2 * Real.pi)))
    (h0 : φ 0 = 0) (h2pi : φ (2 * Real.pi) = 2 * Real.pi)
    (hlip : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |φ x - φ y| ≤ (L : ℝ) * |x - y|) :
    LipschitzWith (piDiv2 * L) (fun p : Sph 1 => γ (φ (arg p))) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  have hp := arg_mem_Ico p
  have hq := arg_mem_Ico q
  have hp' : arg p ∈ Set.Icc 0 (2 * Real.pi) := ⟨hp.1, le_of_lt hp.2⟩
  have hq' : arg q ∈ Set.Icc 0 (2 * Real.pi) := ⟨hq.1, le_of_lt hq.2⟩
  have hφp : φ (arg p) ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨h0 ▸ hmono ⟨le_rfl, by positivity⟩ hp' hp.1, h2pi ▸ hmono hp' ⟨by positivity, le_rfl⟩ hp'.2⟩
  have hφq : φ (arg q) ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨h0 ▸ hmono ⟨le_rfl, by positivity⟩ hq' hq.1, h2pi ▸ hmono hq' ⟨by positivity, le_rfl⟩ hq'.2⟩
  have hdcirc : dCirc (φ (arg p)) (φ (arg q)) ≤ (L : ℝ) * dCirc (arg p) (arg q) := by
    have h1 : |φ (arg p) - φ (arg q)| ≤ (L : ℝ) * |arg p - arg q| := hlip _ hp' _ hq'
    have h2 : 2 * Real.pi - |φ (arg p) - φ (arg q)| ≤ (L : ℝ) * (2 * Real.pi - |arg p - arg q|) := by
      rcases le_total (arg p) (arg q) with hle | hge
      · have hφle : φ (arg p) ≤ φ (arg q) := hmono hp' hq' hle
        rw [abs_of_nonpos (sub_nonpos.mpr hle), abs_of_nonpos (sub_nonpos.mpr hφle)]
        have ha := hlip _ hp' 0 ⟨le_rfl, by positivity⟩
        have hb := hlip (2 * Real.pi) ⟨by positivity, le_rfl⟩ _ hq'
        rw [h0, sub_zero, sub_zero, abs_of_nonneg hφp.1, abs_of_nonneg hp.1] at ha
        rw [h2pi, abs_of_nonneg (by linarith [hφq.2]), abs_of_nonneg (by linarith [hq'.2])] at hb
        linarith
      · have hφge : φ (arg q) ≤ φ (arg p) := hmono hq' hp' hge
        rw [abs_of_nonneg (sub_nonneg.mpr hge), abs_of_nonneg (sub_nonneg.mpr hφge)]
        have ha := hlip _ hq' 0 ⟨le_rfl, by positivity⟩
        have hb := hlip (2 * Real.pi) ⟨by positivity, le_rfl⟩ _ hp'
        rw [h0, sub_zero, sub_zero, abs_of_nonneg hφq.1, abs_of_nonneg hq.1] at ha
        rw [h2pi, abs_of_nonneg (by linarith [hφp.2]), abs_of_nonneg (by linarith [hp'.2])] at hb
        linarith
    unfold dCirc
    rcases le_total |arg p - arg q| (2 * Real.pi - |arg p - arg q|) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans h1
    · rw [min_eq_right h]; exact (min_le_right _ _).trans h2
  have hstep1 := dist_γ_le_dCirc hφp hφq
  have hstep2 := dCirc_le_pi_div_two_mul_dist_γ hp' hq'
  rw [γ_arg p, γ_arg q] at hstep2
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL : (0 : ℝ) ≤ (L : ℝ) := L.2
  have hstep2' : dCirc (arg p) (arg q) ≤ (Real.pi / 2) * dist p q := by
    have : (Real.pi / 2) * ((2 / Real.pi) * dCirc (arg p) (arg q)) ≤ (Real.pi / 2) * dist p q :=
      mul_le_mul_of_nonneg_left hstep2 (by positivity)
    have hcancel : (Real.pi / 2) * ((2 / Real.pi) * dCirc (arg p) (arg q)) = dCirc (arg p) (arg q) := by
      field_simp [hpi.ne']
    rwa [hcancel] at this
  calc dist (γ (φ (arg p))) (γ (φ (arg q)))
      ≤ dCirc (φ (arg p)) (φ (arg q)) := hstep1
    _ ≤ (L : ℝ) * dCirc (arg p) (arg q) := hdcirc
    _ ≤ (L : ℝ) * ((Real.pi / 2) * dist p q) := mul_le_mul_of_nonneg_left hstep2' hL
    _ = ↑(piDiv2 * L) * dist p q := by
        rw [NNReal.coe_mul]; change _ = (Real.pi / 2 * (L : ℝ)) * dist p q; ring

/-! ### Part 4: Rotations Are `LipStable` -/

private noncomputable def rot (θ : ℝ) : Equiv.Perm (Sph 1) where
  toFun p := mkSph (p.1 0 * Real.cos θ - p.1 1 * Real.sin θ)
                   (p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) (by
    have h1 := sph_sq_sum p
    have h2 := Real.cos_sq_add_sin_sq θ
    nlinarith)
  invFun p := mkSph (p.1 0 * Real.cos θ + p.1 1 * Real.sin θ)
                    (-p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) (by
    have h1 := sph_sq_sum p
    have h2 := Real.cos_sq_add_sin_sq θ
    nlinarith)
  left_inv p := sph_ext (by
    change (p.1 0 * Real.cos θ - p.1 1 * Real.sin θ) * Real.cos θ +
      (p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) * Real.sin θ = p.1 0
    linear_combination p.1 0 * Real.cos_sq_add_sin_sq θ) (by
    change -(p.1 0 * Real.cos θ - p.1 1 * Real.sin θ) * Real.sin θ +
      (p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) * Real.cos θ = p.1 1
    linear_combination p.1 1 * Real.cos_sq_add_sin_sq θ)
  right_inv p := sph_ext (by
    change (p.1 0 * Real.cos θ + p.1 1 * Real.sin θ) * Real.cos θ -
      (-p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) * Real.sin θ = p.1 0
    linear_combination p.1 0 * Real.cos_sq_add_sin_sq θ) (by
    change (p.1 0 * Real.cos θ + p.1 1 * Real.sin θ) * Real.sin θ +
      (-p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) * Real.cos θ = p.1 1
    linear_combination p.1 1 * Real.cos_sq_add_sin_sq θ)

private lemma rot_γ (θ t : ℝ) : rot θ (γ t) = γ (t + θ) :=
  sph_ext (by
    change Real.cos t * Real.cos θ - Real.sin t * Real.sin θ = Real.cos (t + θ)
    rw [Real.cos_add]) (by
    change Real.cos t * Real.sin θ + Real.sin t * Real.cos θ = Real.sin (t + θ)
    rw [Real.sin_add]; ring)

private lemma rot_isBiLipschitz (θ : ℝ) : IsBiLipschitz (rot θ) := by
  refine ⟨1, ?_, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    simp only [NNReal.coe_one, one_mul]
    rw [sph_dist_eq, sph_dist_eq]
    apply le_of_eq; congr 1
    have h := Real.cos_sq_add_sin_sq θ
    change ((p.1 0 * Real.cos θ - p.1 1 * Real.sin θ) - (q.1 0 * Real.cos θ - q.1 1 * Real.sin θ)) ^ 2 +
      ((p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) - (q.1 0 * Real.sin θ + q.1 1 * Real.cos θ)) ^ 2 =
      (p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2
    nlinarith
  · rw [lipschitzWith_iff_dist_le_mul]
    intro p q
    simp only [NNReal.coe_one, one_mul]
    rw [sph_dist_eq, sph_dist_eq]
    apply le_of_eq; congr 1
    have h := Real.cos_sq_add_sin_sq θ
    change ((p.1 0 * Real.cos θ + p.1 1 * Real.sin θ) - (q.1 0 * Real.cos θ + q.1 1 * Real.sin θ)) ^ 2 +
      ((-p.1 0 * Real.sin θ + p.1 1 * Real.cos θ) - (-q.1 0 * Real.sin θ + q.1 1 * Real.cos θ)) ^ 2 =
      (p.1 0 - q.1 0) ^ 2 + (p.1 1 - q.1 1) ^ 2
    nlinarith

private lemma rot_add (θ₁ θ₂ : ℝ) : rot (θ₁ + θ₂) = rot θ₁ * rot θ₂ := by
  apply Equiv.ext; intro p
  let t := arg p
  have hp : p = γ t := (γ_arg p).symm
  rw [hp]
  change rot (θ₁ + θ₂) (γ t) = rot θ₁ (rot θ₂ (γ t))
  rw [rot_γ, rot_γ, rot_γ]; congr 1; ring

private lemma rot_zero : rot 0 = 1 := by
  apply Equiv.ext; intro p
  let t := arg p
  have hp : p = γ t := (γ_arg p).symm
  rw [hp]
  change rot 0 (γ t) = γ t
  rw [rot_γ, add_zero]

private lemma rot_neg (θ : ℝ) : rot (-θ) = (rot θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← rot_add, neg_add_cancel, rot_zero]

private lemma rot_nsmul (θ : ℝ) : ∀ n : ℕ, rot (n * θ) = (rot θ) ^ n
  | 0 => by simp [rot_zero]
  | n + 1 => by
    rw [Nat.cast_succ, add_mul, one_mul, rot_add, rot_nsmul θ n, pow_succ]

/-- Helper: a 3-piece or 4-piece bi-Lipschitz gluing lemma on `[0, 2π]`. -/
private lemma glue_lip_2 {f : ℝ → ℝ} {a b c L : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |f x - f y| ≤ L * |x - y|)
    (h2 : ∀ x ∈ Set.Icc b c, ∀ y ∈ Set.Icc b c, |f x - f y| ≤ L * |x - y|) :
    ∀ x ∈ Set.Icc a c, ∀ y ∈ Set.Icc a c, |f x - f y| ≤ L * |x - y| := by
  intro x hx y hy
  by_cases hxb : x ≤ b <;> by_cases hyb : y ≤ b
  · exact h1 x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩
  · push Not at hyb
    have h1' := h1 x ⟨hx.1, hxb⟩ b ⟨hab, le_rfl⟩
    have h2' := h2 b ⟨le_rfl, hbc⟩ y ⟨le_of_lt hyb, hy.2⟩
    have htri : |f x - f y| ≤ |f x - f b| + |f b - f y| := by
      have : f x - f y = (f x - f b) + (f b - f y) := by ring
      rw [this]; exact abs_add_le _ _
    have habs : |x - b| + |b - y| = |x - y| := by
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      ring
    calc |f x - f y| ≤ |f x - f b| + |f b - f y| := htri
      _ ≤ L * |x - b| + L * |b - y| := add_le_add h1' h2'
      _ = L * (|x - b| + |b - y|) := by ring
      _ = L * |x - y| := by rw [habs]
  · push Not at hxb
    have h2' := h2 x ⟨le_of_lt hxb, hx.2⟩ b ⟨le_rfl, hbc⟩
    have h1' := h1 b ⟨hab, le_rfl⟩ y ⟨hy.1, hyb⟩
    have htri : |f x - f y| ≤ |f x - f b| + |f b - f y| := by
      have : f x - f y = (f x - f b) + (f b - f y) := by ring
      rw [this]; exact abs_add_le _ _
    have habs : |x - b| + |b - y| = |x - y| := by
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      ring
    calc |f x - f y| ≤ |f x - f b| + |f b - f y| := htri
      _ ≤ L * |x - b| + L * |b - y| := add_le_add h2' h1'
      _ = L * (|x - b| + |b - y|) := by ring
      _ = L * |x - y| := by rw [habs]
  · push Not at hxb hyb
    exact h2 x ⟨le_of_lt hxb, hx.2⟩ y ⟨le_of_lt hyb, hy.2⟩

private lemma mono_glue_2 {f : ℝ → ℝ} {a b c : ℝ}
    (h1 : MonotoneOn f (Set.Icc a b)) (h2 : MonotoneOn f (Set.Icc b c)) :
    MonotoneOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  by_cases hxb : x ≤ b <;> by_cases hyb : y ≤ b
  · exact h1 ⟨hx.1, hxb⟩ ⟨hy.1, hyb⟩ hxy
  · push Not at hyb
    exact (h1 ⟨hx.1, hxb⟩ ⟨hx.1.trans hxb, le_rfl⟩ hxb).trans
      (h2 ⟨le_rfl, (le_of_lt hyb).trans hy.2⟩ ⟨le_of_lt hyb, hy.2⟩ (le_of_lt hyb))
  · linarith
  · push Not at hxb hyb
    exact h2 ⟨le_of_lt hxb, hx.2⟩ ⟨le_of_lt hyb, hy.2⟩ hxy

private noncomputable def rS1 (δ : ℝ) : ℝ := (Real.pi / 2 + δ) / (Real.pi / 2)
private noncomputable def rS2 (δ : ℝ) : ℝ := (Real.pi / 2 - δ) / (Real.pi / 2)

private noncomputable def rotAlpha (δ t : ℝ) : ℝ :=
  if t ≤ Real.pi / 2 then t
  else if t ≤ Real.pi then Real.pi / 2 + rS1 δ * (t - Real.pi / 2)
  else if t ≤ 3 * Real.pi / 2 then t + δ
  else 2 * Real.pi - rS2 δ * (2 * Real.pi - t)

private noncomputable def rotBeta (δ y : ℝ) : ℝ :=
  if y ≤ Real.pi / 2 then y
  else if y ≤ Real.pi + δ then Real.pi / 2 + (y - Real.pi / 2) / rS1 δ
  else if y ≤ 3 * Real.pi / 2 + δ then y - δ
  else 2 * Real.pi - (2 * Real.pi - y) / rS2 δ

private lemma rotAlpha_pieces {δ : ℝ} (_hδ0 : 0 ≤ δ) :
    (∀ t ∈ Set.Icc 0 (Real.pi / 2), rotAlpha δ t = t) ∧
    (∀ t ∈ Set.Icc (Real.pi / 2) Real.pi, rotAlpha δ t = Real.pi / 2 + rS1 δ * (t - Real.pi / 2)) ∧
    (∀ t ∈ Set.Icc Real.pi (3 * Real.pi / 2), rotAlpha δ t = t + δ) ∧
    (∀ t ∈ Set.Icc (3 * Real.pi / 2) (2 * Real.pi), rotAlpha δ t = 2 * Real.pi - rS2 δ * (2 * Real.pi - t)) := by
  have hpi := Real.pi_pos
  have hs1_mul : rS1 δ * (Real.pi / 2) = Real.pi / 2 + δ := by dsimp [rS1]; field_simp [hpi.ne']
  have hs2_mul : rS2 δ * (Real.pi / 2) = Real.pi / 2 - δ := by dsimp [rS2]; field_simp [hpi.ne']
  refine ⟨fun t ht => if_pos ht.2, ?_, ?_, ?_⟩
  · intro t ht; unfold rotAlpha
    by_cases h1 : t ≤ Real.pi / 2
    · rw [if_pos h1]; have : t = Real.pi / 2 := le_antisymm h1 ht.1; subst this; ring
    · rw [if_neg h1, if_pos ht.2]
  · intro t ht; unfold rotAlpha
    have h1 : ¬ t ≤ Real.pi / 2 := by linarith [ht.1]
    rw [if_neg h1]
    by_cases h2 : t ≤ Real.pi
    · rw [if_pos h2]; have : t = Real.pi := le_antisymm h2 ht.1; subst this
      have : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
      rw [this, hs1_mul]; ring
    · rw [if_neg h2, if_pos ht.2]
  · intro t ht; unfold rotAlpha
    have h1 : ¬ t ≤ Real.pi / 2 := by linarith [ht.1]
    have h2 : ¬ t ≤ Real.pi := by linarith [ht.1]
    rw [if_neg h1, if_neg h2]
    by_cases h3 : t ≤ 3 * Real.pi / 2
    · rw [if_pos h3]; have : t = 3 * Real.pi / 2 := le_antisymm h3 ht.1; subst this
      have : 2 * Real.pi - 3 * Real.pi / 2 = Real.pi / 2 := by ring
      rw [this, hs2_mul]; ring
    · rw [if_neg h3]

private lemma rotBeta_pieces {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 4) :
    (∀ y ∈ Set.Icc 0 (Real.pi / 2), rotBeta δ y = y) ∧
    (∀ y ∈ Set.Icc (Real.pi / 2) (Real.pi + δ), rotBeta δ y = Real.pi / 2 + (y - Real.pi / 2) / rS1 δ) ∧
    (∀ y ∈ Set.Icc (Real.pi + δ) (3 * Real.pi / 2 + δ), rotBeta δ y = y - δ) ∧
    (∀ y ∈ Set.Icc (3 * Real.pi / 2 + δ) (2 * Real.pi), rotBeta δ y = 2 * Real.pi - (2 * Real.pi - y) / rS2 δ) := by
  have hpi := Real.pi_pos
  have hs1_pos : 0 < rS1 δ := by dsimp [rS1]; positivity
  have hs2_pos : 0 < rS2 δ := by dsimp [rS2]; exact div_pos (by linarith) (by positivity)
  have hs1_mul : rS1 δ * (Real.pi / 2) = Real.pi / 2 + δ := by dsimp [rS1]; field_simp [hpi.ne']
  have hs2_mul : rS2 δ * (Real.pi / 2) = Real.pi / 2 - δ := by dsimp [rS2]; field_simp [hpi.ne']
  refine ⟨fun y hy => if_pos hy.2, ?_, ?_, ?_⟩
  · intro y hy; unfold rotBeta
    by_cases h1 : y ≤ Real.pi / 2
    · rw [if_pos h1]; have : y = Real.pi / 2 := le_antisymm h1 hy.1; subst this; ring
    · rw [if_neg h1, if_pos hy.2]
  · intro y hy; unfold rotBeta
    have h1 : ¬ y ≤ Real.pi / 2 := by linarith [hy.1]
    rw [if_neg h1]
    by_cases h2 : y ≤ Real.pi + δ
    · rw [if_pos h2]; have : y = Real.pi + δ := le_antisymm h2 hy.1; subst this
      have : Real.pi + δ - Real.pi / 2 = rS1 δ * (Real.pi / 2) := by linarith [hs1_mul]
      rw [this, mul_div_cancel_left₀ _ hs1_pos.ne']; ring
    · rw [if_neg h2, if_pos hy.2]
  · intro y hy; unfold rotBeta
    have h1 : ¬ y ≤ Real.pi / 2 := by linarith [hy.1]
    have h2 : ¬ y ≤ Real.pi + δ := by linarith [hy.1]
    rw [if_neg h1, if_neg h2]
    by_cases h3 : y ≤ 3 * Real.pi / 2 + δ
    · rw [if_pos h3]; have : y = 3 * Real.pi / 2 + δ := le_antisymm h3 hy.1; subst this
      have : 2 * Real.pi - (3 * Real.pi / 2 + δ) = rS2 δ * (Real.pi / 2) := by linarith [hs2_mul]
      rw [this, mul_div_cancel_left₀ _ hs2_pos.ne']; ring
    · rw [if_neg h3]

private lemma rotAlpha_lip {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 4) :
    MonotoneOn (rotAlpha δ) (Set.Icc 0 (2 * Real.pi)) ∧
    rotAlpha δ 0 = 0 ∧ rotAlpha δ (2 * Real.pi) = 2 * Real.pi ∧
    (∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |rotAlpha δ x - rotAlpha δ y| ≤ (2 : ℝ) * |x - y|) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2, h3, h4⟩ := rotAlpha_pieces hδ0
  have hs1_pos : 0 < rS1 δ := by dsimp [rS1]; positivity
  have hs1_hi : rS1 δ ≤ 2 := by dsimp [rS1]; rw [div_le_iff₀ (by positivity)]; linarith
  have hs2_pos : 0 < rS2 δ := by dsimp [rS2]; exact div_pos (by linarith) (by positivity)
  have hs2_hi : rS2 δ ≤ 2 := by dsimp [rS2]; rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨?_, h1 0 ⟨le_rfl, by positivity⟩, by rw [h4 _ ⟨by linarith, le_rfl⟩]; ring, ?_⟩
  · apply mono_glue_2 (b := Real.pi)
    · apply mono_glue_2 (b := Real.pi / 2)
      · intro x hx y hy hxy; rw [h1 x hx, h1 y hy]; exact hxy
      · intro x hx y hy hxy; rw [h2 x hx, h2 y hy]; nlinarith
    · apply mono_glue_2 (b := 3 * Real.pi / 2)
      · intro x hx y hy hxy; rw [h3 x hx, h3 y hy]; linarith
      · intro x hx y hy hxy; rw [h4 x hx, h4 y hy]; nlinarith
  · apply glue_lip_2 (b := Real.pi) (by positivity) (by linarith)
    · apply glue_lip_2 (b := Real.pi / 2) (by positivity) (by linarith)
      · intro x hx y hy; rw [h1 x hx, h1 y hy]; linarith [abs_nonneg (x - y)]
      · intro x hx y hy; rw [h2 x hx, h2 y hy]
        have heq : Real.pi / 2 + rS1 δ * (x - Real.pi / 2) - (Real.pi / 2 + rS1 δ * (y - Real.pi / 2)) =
            rS1 δ * (x - y) := by ring
        rw [heq, abs_mul, abs_of_pos hs1_pos]
        exact mul_le_mul_of_nonneg_right hs1_hi (abs_nonneg _)
    · apply glue_lip_2 (b := 3 * Real.pi / 2) (by linarith) (by linarith)
      · intro x hx y hy; rw [h3 x hx, h3 y hy]
        have heq : x + δ - (y + δ) = x - y := by ring
        rw [heq]; linarith [abs_nonneg (x - y)]
      · intro x hx y hy; rw [h4 x hx, h4 y hy]
        have heq : 2 * Real.pi - rS2 δ * (2 * Real.pi - x) - (2 * Real.pi - rS2 δ * (2 * Real.pi - y)) =
            rS2 δ * (x - y) := by ring
        rw [heq, abs_mul, abs_of_pos hs2_pos]
        exact mul_le_mul_of_nonneg_right hs2_hi (abs_nonneg _)

private lemma rotBeta_lip {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 4) :
    MonotoneOn (rotBeta δ) (Set.Icc 0 (2 * Real.pi)) ∧
    rotBeta δ 0 = 0 ∧ rotBeta δ (2 * Real.pi) = 2 * Real.pi ∧
    (∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |rotBeta δ x - rotBeta δ y| ≤ (2 : ℝ) * |x - y|) := by
  have hpi := Real.pi_pos
  obtain ⟨h1, h2, h3, h4⟩ := rotBeta_pieces hδ0 hδ1
  have hs1_lo : 1 ≤ rS1 δ := by dsimp [rS1]; rw [le_div_iff₀ (by positivity)]; linarith
  have hs2_lo : 1 / 2 ≤ rS2 δ := by dsimp [rS2]; rw [le_div_iff₀ (by positivity)]; linarith
  have hs1_pos : 0 < rS1 δ := by linarith
  have hs2_pos : 0 < rS2 δ := by linarith
  refine ⟨?_, h1 0 ⟨le_rfl, by positivity⟩, by rw [h4 _ ⟨by linarith, le_rfl⟩]; ring, ?_⟩
  · apply mono_glue_2 (b := Real.pi + δ)
    · apply mono_glue_2 (b := Real.pi / 2)
      · intro x hx y hy hxy; rw [h1 x hx, h1 y hy]; exact hxy
      · intro x hx y hy hxy; rw [h2 x hx, h2 y hy]
        linarith [div_le_div_of_nonneg_right (by linarith : x - Real.pi / 2 ≤ y - Real.pi / 2) hs1_pos.le]
    · apply mono_glue_2 (b := 3 * Real.pi / 2 + δ)
      · intro x hx y hy hxy; rw [h3 x hx, h3 y hy]; linarith
      · intro x hx y hy hxy; rw [h4 x hx, h4 y hy]
        linarith [div_le_div_of_nonneg_right (by linarith : 2 * Real.pi - y ≤ 2 * Real.pi - x) hs2_pos.le]
  · apply glue_lip_2 (b := Real.pi + δ) (by linarith) (by linarith)
    · apply glue_lip_2 (b := Real.pi / 2) (by positivity) (by linarith)
      · intro x hx y hy; rw [h1 x hx, h1 y hy]; linarith [abs_nonneg (x - y)]
      · intro x hx y hy; rw [h2 x hx, h2 y hy]
        have heq : Real.pi / 2 + (x - Real.pi / 2) / rS1 δ - (Real.pi / 2 + (y - Real.pi / 2) / rS1 δ) =
            (x - y) / rS1 δ := by ring
        rw [heq, abs_div, abs_of_pos hs1_pos, div_le_iff₀ hs1_pos]
        nlinarith [abs_nonneg (x - y)]
    · apply glue_lip_2 (b := 3 * Real.pi / 2 + δ) (by linarith) (by linarith)
      · intro x hx y hy; rw [h3 x hx, h3 y hy]
        have heq : x - δ - (y - δ) = x - y := by ring
        rw [heq]; linarith [abs_nonneg (x - y)]
      · intro x hx y hy; rw [h4 x hx, h4 y hy]
        have heq : 2 * Real.pi - (2 * Real.pi - x) / rS2 δ - (2 * Real.pi - (2 * Real.pi - y) / rS2 δ) =
            (x - y) / rS2 δ := by ring
        rw [heq, abs_div, abs_of_pos hs2_pos, div_le_iff₀ hs2_pos]
        nlinarith [abs_nonneg (x - y)]

private lemma rot_small_lipStable {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ Real.pi / 4) :
    LipStable (rot δ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs1_pos : 0 < rS1 δ := by dsimp [rS1]; positivity
  have hs2_pos : 0 < rS2 δ := by dsimp [rS2]; exact div_pos (by linarith) (by positivity)
  have hs1_mul : rS1 δ * (Real.pi / 2) = Real.pi / 2 + δ := by dsimp [rS1]; field_simp [hpi.ne']
  have hs2_mul : rS2 δ * (Real.pi / 2) = Real.pi / 2 - δ := by dsimp [rS2]; field_simp [hpi.ne']
  obtain ⟨hα_p1, hα_p2, hα_p3, hα_p4⟩ := rotAlpha_pieces hδ0
  obtain ⟨hβ_p1, hβ_p2, hβ_p3, hβ_p4⟩ := rotBeta_pieces hδ0 hδ1
  obtain ⟨hα_mono, hα_0, hα_2pi, hα_lip⟩ := rotAlpha_lip hδ0 hδ1
  obtain ⟨hβ_mono, hβ_0, hβ_2pi, hβ_lip⟩ := rotBeta_lip hδ0 hδ1
  have hα_mem : ∀ t ∈ Set.Ico 0 (2 * Real.pi), rotAlpha δ t ∈ Set.Ico 0 (2 * Real.pi) := by
    intro t ht
    refine ⟨hα_0 ▸ hα_mono ⟨le_rfl, by positivity⟩ ⟨ht.1, le_of_lt ht.2⟩ ht.1, ?_⟩
    by_cases h1 : t ≤ Real.pi / 2
    · rw [hα_p1 t ⟨ht.1, h1⟩]; linarith
    · by_cases h2 : t ≤ Real.pi
      · rw [hα_p2 t ⟨by linarith, h2⟩]; nlinarith [hs1_mul]
      · by_cases h3 : t ≤ 3 * Real.pi / 2
        · rw [hα_p3 t ⟨by linarith, h3⟩]; linarith
        · rw [hα_p4 t ⟨by linarith, le_of_lt ht.2⟩]; nlinarith [ht.2]
  have hβ_mem : ∀ y ∈ Set.Ico 0 (2 * Real.pi), rotBeta δ y ∈ Set.Ico 0 (2 * Real.pi) := by
    intro y hy
    refine ⟨hβ_0 ▸ hβ_mono ⟨le_rfl, by positivity⟩ ⟨hy.1, le_of_lt hy.2⟩ hy.1, ?_⟩
    by_cases h1 : y ≤ Real.pi / 2
    · rw [hβ_p1 y ⟨hy.1, h1⟩]; linarith
    · by_cases h2 : y ≤ Real.pi + δ
      · rw [hβ_p2 y ⟨by linarith, h2⟩]
        have : (y - Real.pi / 2) / rS1 δ ≤ (Real.pi / 2 + δ) / rS1 δ :=
          div_le_div_of_nonneg_right (by linarith) hs1_pos.le
        have hval : (Real.pi / 2 + δ) / rS1 δ = Real.pi / 2 := by
          rw [← hs1_mul, mul_div_cancel_left₀ _ hs1_pos.ne']
        linarith
      · by_cases h3 : y ≤ 3 * Real.pi / 2 + δ
        · rw [hβ_p3 y ⟨by linarith, h3⟩]; linarith
        · rw [hβ_p4 y ⟨by linarith, le_of_lt hy.2⟩]
          have : 0 < (2 * Real.pi - y) / rS2 δ := div_pos (by linarith [hy.2]) hs2_pos
          linarith
  have hleft : ∀ t ∈ Set.Ico 0 (2 * Real.pi), rotBeta δ (rotAlpha δ t) = t := by
    intro t ht
    by_cases h1 : t ≤ Real.pi / 2
    · rw [hα_p1 t ⟨ht.1, h1⟩, hβ_p1 t ⟨ht.1, h1⟩]
    · by_cases h2 : t ≤ Real.pi
      · have hαt := hα_p2 t ⟨by linarith, h2⟩
        rw [hβ_p2 _ ⟨by rw [hαt]; nlinarith, by rw [hαt]; nlinarith [hs1_mul]⟩, hαt]
        have : Real.pi / 2 + rS1 δ * (t - Real.pi / 2) - Real.pi / 2 = rS1 δ * (t - Real.pi / 2) := by ring
        rw [this, mul_div_cancel_left₀ _ hs1_pos.ne']; ring
      · by_cases h3 : t ≤ 3 * Real.pi / 2
        · have hαt := hα_p3 t ⟨by linarith, h3⟩
          rw [hβ_p3 _ ⟨by linarith, by linarith⟩, hαt]; ring
        · have hαt := hα_p4 t ⟨by linarith, le_of_lt ht.2⟩
          rw [hβ_p4 _ ⟨by rw [hαt]; nlinarith [hs2_mul], by rw [hαt]; nlinarith [ht.2]⟩, hαt]
          have : 2 * Real.pi - (2 * Real.pi - rS2 δ * (2 * Real.pi - t)) = rS2 δ * (2 * Real.pi - t) := by ring
          rw [this, mul_div_cancel_left₀ _ hs2_pos.ne']; ring
  have hright : ∀ y ∈ Set.Ico 0 (2 * Real.pi), rotAlpha δ (rotBeta δ y) = y := by
    intro y hy
    by_cases h1 : y ≤ Real.pi / 2
    · rw [hβ_p1 y ⟨hy.1, h1⟩, hα_p1 y ⟨hy.1, h1⟩]
    · by_cases h2 : y ≤ Real.pi + δ
      · have hβy := hβ_p2 y ⟨by linarith, h2⟩
        have hlo : Real.pi / 2 ≤ rotBeta δ y := by
          rw [hβy]; linarith [div_nonneg (by linarith : 0 ≤ y - Real.pi / 2) hs1_pos.le]
        have hhi : rotBeta δ y ≤ Real.pi := by
          rw [hβy]
          have : (y - Real.pi / 2) / rS1 δ ≤ (Real.pi / 2 + δ) / rS1 δ :=
            div_le_div_of_nonneg_right (by linarith) hs1_pos.le
          have hval : (Real.pi / 2 + δ) / rS1 δ = Real.pi / 2 := by
            rw [← hs1_mul, mul_div_cancel_left₀ _ hs1_pos.ne']
          linarith
        rw [hα_p2 _ ⟨hlo, hhi⟩, hβy]
        have : Real.pi / 2 + (y - Real.pi / 2) / rS1 δ - Real.pi / 2 = (y - Real.pi / 2) / rS1 δ := by ring
        rw [this, mul_div_cancel₀ _ hs1_pos.ne']; ring
      · by_cases h3 : y ≤ 3 * Real.pi / 2 + δ
        · have hβy := hβ_p3 y ⟨by linarith, h3⟩
          rw [hα_p3 _ ⟨by linarith, by linarith⟩, hβy]; ring
        · have hβy := hβ_p4 y ⟨by linarith, le_of_lt hy.2⟩
          have hlo : 3 * Real.pi / 2 ≤ rotBeta δ y := by
            rw [hβy]
            have : (2 * Real.pi - y) / rS2 δ ≤ (Real.pi / 2 - δ) / rS2 δ :=
              div_le_div_of_nonneg_right (by linarith) hs2_pos.le
            have hval : (Real.pi / 2 - δ) / rS2 δ = Real.pi / 2 := by
              rw [← hs2_mul, mul_div_cancel_left₀ _ hs2_pos.ne']
            linarith
          have hhi : rotBeta δ y ≤ 2 * Real.pi := by
            rw [hβy]; linarith [div_nonneg (by linarith [hy.2] : 0 ≤ 2 * Real.pi - y) hs2_pos.le]
          rw [hα_p4 _ ⟨hlo, hhi⟩, hβy]
          have : 2 * Real.pi - (2 * Real.pi - (2 * Real.pi - y) / rS2 δ) = (2 * Real.pi - y) / rS2 δ := by ring
          rw [this, mul_div_cancel₀ _ hs2_pos.ne']; ring
  let g := permOfInterval (rotAlpha δ) (rotBeta δ) hα_mem hβ_mem hleft hright
  have hg_lip : IsBiLipschitz g :=
    ⟨piDiv2 * 2,
     lipschitz_of_interval (L := 2) hα_mono hα_0 hα_2pi (by simpa using hα_lip),
     lipschitz_of_interval (L := 2) hβ_mono hβ_0 hβ_2pi (by simpa using hβ_lip)⟩
  have hg_fix : FixesOpen g := by
    refine ⟨γ '' Set.Ioo 0 (Real.pi / 2), isOpen_γ_Ioo le_rfl (by linarith),
      ⟨γ (Real.pi / 4), ⟨Real.pi / 4, ⟨by positivity, by linarith⟩, rfl⟩⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change γ (rotAlpha δ (arg (γ t))) = γ t
    rw [arg_γ ⟨le_of_lt ht.1, by linarith [ht.2]⟩, hα_p1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
  have h2_lip : IsBiLipschitz (g⁻¹ * rot δ) :=
    isBiLipschitz_mul (isBiLipschitz_inv hg_lip) (rot_isBiLipschitz δ)
  have h2_fix : FixesOpen (g⁻¹ * rot δ) := by
    refine ⟨γ '' Set.Ioo Real.pi (3 * Real.pi / 2), isOpen_γ_Ioo (by positivity) (by linarith),
      ⟨γ (5 * Real.pi / 4), ⟨5 * Real.pi / 4, ⟨by linarith, by linarith⟩, rfl⟩⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change g.symm (rot δ (γ t)) = γ t
    rw [rot_γ, Equiv.symm_apply_eq]
    change γ (t + δ) = γ (rotAlpha δ (arg (γ t)))
    rw [arg_γ ⟨by linarith [ht.1], by linarith [ht.2]⟩, hα_p3 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
  have hfact : g * (g⁻¹ * rot δ) = rot δ := by group
  rw [← hfact]
  exact lipStable_mul (lipStable_single hg_lip hg_fix) (lipStable_single h2_lip h2_fix)

private lemma rot_lipStable (θ : ℝ) : LipStable (rot θ) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → LipStable (rot t) := by
    intro t ht
    obtain ⟨n, hn⟩ := exists_nat_gt (t / (Real.pi / 4))
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hδ0 : 0 ≤ t / (n + 1 : ℕ) := div_nonneg ht hn_pos.le
    have hδ1 : t / (n + 1 : ℕ) ≤ Real.pi / 4 := by
      rw [div_le_iff₀ hn_pos]
      have h1 : t < (n : ℝ) * (Real.pi / 4) := (div_lt_iff₀ (by positivity)).mp hn
      push_cast; nlinarith [Real.pi_pos]
    have hstep := rot_small_lipStable hδ0 hδ1
    have hpow := lipStable_pow hstep (n + 1)
    rw [← rot_nsmul, mul_div_cancel₀ _ hn_pos.ne'] at hpow
    exact hpow
  rcases le_total 0 θ with h | h
  · exact hnonneg θ h
  · have := lipStable_inv (hnonneg (-θ) (by linarith))
    rwa [← rot_neg, neg_neg] at this

/-! ### Part 5: Orientation (`ccw`) Preservation by `TopStable` Maps -/

private def ccw (a b c : Sph 1) : ℝ :=
  (b.1 0 - a.1 0) * (c.1 1 - a.1 1) - (b.1 1 - a.1 1) * (c.1 0 - a.1 0)

private lemma ccw_rot (θ : ℝ) (a b c : Sph 1) :
    ccw (rot θ a) (rot θ b) (rot θ c) = ccw a b c := by
  dsimp only [ccw, rot, Equiv.coe_fn_mk, mkSph_coord0, mkSph_coord1]
  linear_combination ((b.1 0 - a.1 0) * (c.1 1 - a.1 1) - (b.1 1 - a.1 1) * (c.1 0 - a.1 0)) *
    Real.cos_sq_add_sin_sq θ

private lemma ccw_cyclic (a b c : Sph 1) : ccw a b c = ccw b c a := by
  dsimp only [ccw]; ring

private lemma ccw_γ_formula (t₁ t₂ t₃ : ℝ) :
    ccw (γ t₁) (γ t₂) (γ t₃) =
      4 * Real.sin ((t₂ - t₁) / 2) * Real.sin ((t₃ - t₂) / 2) * Real.sin ((t₃ - t₁) / 2) := by
  dsimp only [ccw, γ, mkSph_coord0, mkSph_coord1]
  have hdet : (Real.cos t₂ - Real.cos t₁) * (Real.sin t₃ - Real.sin t₁) -
      (Real.sin t₂ - Real.sin t₁) * (Real.cos t₃ - Real.cos t₁) =
      Real.sin (t₃ - t₂) + Real.sin (t₂ - t₁) - Real.sin (t₃ - t₁) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  rw [hdet]
  let u : ℝ := (t₂ - t₁) / 2
  let v : ℝ := (t₃ - t₂) / 2
  have hu : (t₂ - t₁) / 2 = u := rfl
  have hv : (t₃ - t₂) / 2 = v := rfl
  have huv : (t₃ - t₁) / 2 = u + v := by dsimp [u, v]; ring
  have h2u : t₂ - t₁ = 2 * u := by dsimp [u]; ring
  have h2v : t₃ - t₂ = 2 * v := by dsimp [v]; ring
  have h2uv : t₃ - t₁ = 2 * (u + v) := by dsimp [u, v]; ring
  rw [hu, hv, huv, h2u, h2v, h2uv, Real.sin_two_mul u, Real.sin_two_mul v, Real.sin_two_mul (u + v),
      Real.sin_add u v, Real.cos_add u v]
  linear_combination -2 * Real.sin u * Real.cos u * Real.cos_sq_add_sin_sq v -
    2 * Real.sin v * Real.cos v * Real.cos_sq_add_sin_sq u

private lemma ccw_γ_pos_of_lt {t₁ t₂ t₃ : ℝ} (h0 : 0 ≤ t₁) (h12 : t₁ < t₂)
    (h23 : t₂ < t₃) (h3 : t₃ < 2 * Real.pi) : 0 < ccw (γ t₁) (γ t₂) (γ t₃) := by
  rw [ccw_γ_formula]
  have s1 : 0 < Real.sin ((t₂ - t₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s2 : 0 < Real.sin ((t₃ - t₂) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have s3 : 0 < Real.sin ((t₃ - t₁) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  positivity

private lemma ccw_γ_pos_iff {t₁ t₂ t₃ : ℝ}
    (h1 : t₁ ∈ Set.Ico 0 (2 * Real.pi)) (h2 : t₂ ∈ Set.Ico 0 (2 * Real.pi))
    (h3 : t₃ ∈ Set.Ico 0 (2 * Real.pi)) :
    0 < ccw (γ t₁) (γ t₂) (γ t₃) ↔
      (t₁ < t₂ ∧ t₂ < t₃) ∨ (t₂ < t₃ ∧ t₃ < t₁) ∨ (t₃ < t₁ ∧ t₁ < t₂) := by
  constructor
  · intro hpos
    have hne12 : t₁ ≠ t₂ := fun h => by
      subst h; have h0 : ccw (γ t₁) (γ t₁) (γ t₃) = 0 := by dsimp [ccw]; ring
      linarith
    have hne23 : t₂ ≠ t₃ := fun h => by
      subst h; have h0 : ccw (γ t₁) (γ t₂) (γ t₂) = 0 := by dsimp [ccw]; ring
      linarith
    have hne13 : t₁ ≠ t₃ := fun h => by
      subst h; have h0 : ccw (γ t₁) (γ t₂) (γ t₁) = 0 := by dsimp [ccw]; ring
      linarith
    have hneg : ∀ a b c : ℝ, 0 ≤ a → a < b → b < c → c < 2 * Real.pi →
        ccw (γ c) (γ b) (γ a) < 0 := fun a b c ha hab hbc hc => by
      have hswap : ccw (γ c) (γ b) (γ a) = -ccw (γ a) (γ b) (γ c) := by dsimp [ccw]; ring
      rw [hswap]; linarith [ccw_γ_pos_of_lt ha hab hbc hc]
    rcases lt_or_gt_of_ne hne12 with h12 | h21
    · rcases lt_or_gt_of_ne hne23 with h23 | h32
      · exact Or.inl ⟨h12, h23⟩
      · rcases lt_or_gt_of_ne hne13 with h13 | h31
        · have := hneg t₁ t₃ t₂ h1.1 h13 h32 h2.2
          rw [ccw_cyclic, ccw_cyclic] at this; linarith
        · exact Or.inr (Or.inr ⟨h31, h12⟩)
    · rcases lt_or_gt_of_ne hne23 with h23 | h32
      · rcases lt_or_gt_of_ne hne13 with h13 | h31
        · have := hneg t₂ t₁ t₃ h2.1 h21 h13 h3.2
          rw [ccw_cyclic] at this; linarith
        · exact Or.inr (Or.inl ⟨h23, h31⟩)
      · have := hneg t₃ t₂ t₁ h3.1 h32 h21 h1.2; linarith
  · rintro (⟨h12, h23⟩ | ⟨h23, h31⟩ | ⟨h31, h12⟩)
    · exact ccw_γ_pos_of_lt h1.1 h12 h23 h3.2
    · rw [ccw_cyclic]; exact ccw_γ_pos_of_lt h2.1 h23 h31 h1.2
    · rw [ccw_cyclic, ccw_cyclic]; exact ccw_γ_pos_of_lt h3.1 h31 h12 h2.2

/-- A continuous injection on an open interval `(a, b)` is strictly monotone or strictly antitone. -/
private lemma continuousOn_injOn_strictMono_or_strictAnti {f : ℝ → ℝ} {a b : ℝ}
    (hc : ContinuousOn f (Set.Ioo a b)) (hinj : Set.InjOn f (Set.Ioo a b)) :
    StrictMonoOn f (Set.Ioo a b) ∨ StrictAntiOn f (Set.Ioo a b) := by
  by_cases hne : ∃ x y, x ∈ Set.Ioo a b ∧ y ∈ Set.Ioo a b ∧ x < y ∧ f x < f y
  · left
    rcases hne with ⟨x₀, y₀, hx₀, hy₀, hxy₀, hf₀⟩
    have hdir : ∀ u ∈ Set.Ioo a b, ∀ v ∈ Set.Ioo a b, u < v → f u < f v := by
      intro u hu v hv huv
      by_contra hnot
      have hfu : f v < f u := lt_of_le_of_ne (not_lt.mp hnot) (fun h => (ne_of_lt huv) (hinj hv hu h).symm)
      -- Continuous path from `(x₀, y₀)` to `(u, v)` in `{(s, t) | a < s < t < b}`
      let g : ℝ → ℝ := fun τ => f ((1 - τ) * u + τ * x₀) - f ((1 - τ) * v + τ * y₀)
      have hseg1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (1 - τ) * u + τ * x₀ ∈ Set.Ioo a b := fun τ hτ => by
        rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
        · simpa using hu
        · exact ⟨by nlinarith [hu.1, hx₀.1, hτ.2], by nlinarith [hu.2, hx₀.2, hτ.2]⟩
      have hseg2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, (1 - τ) * v + τ * y₀ ∈ Set.Ioo a b := fun τ hτ => by
        rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
        · simpa using hv
        · exact ⟨by nlinarith [hv.1, hy₀.1, hτ.2], by nlinarith [hv.2, hy₀.2, hτ.2]⟩
      have hg_cont : ContinuousOn g (Set.Icc 0 1) := by
        have c1 : ContinuousOn (fun τ : ℝ => (1 - τ) * u + τ * x₀) (Set.Icc 0 1) := by fun_prop
        have c2 : ContinuousOn (fun τ : ℝ => (1 - τ) * v + τ * y₀) (Set.Icc 0 1) := by fun_prop
        exact (hc.comp c1 hseg1).sub (hc.comp c2 hseg2)
      have hg0 : 0 < g 0 := by dsimp [g]; simp; linarith
      have hg1 : g 1 < 0 := by dsimp [g]; simp; linarith
      have h0mem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := ⟨le_of_lt hg1, le_of_lt hg0⟩
      obtain ⟨τ, hτ, hgτ⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hg_cont h0mem
      have hlt : (1 - τ) * u + τ * x₀ < (1 - τ) * v + τ * y₀ := by
        rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
        · simpa using huv
        · nlinarith [hτ.2]
      have heq := hinj (hseg1 τ hτ) (hseg2 τ hτ) (sub_eq_zero.mp hgτ)
      linarith
    exact hdir
  · right
    push Not at hne
    intro u hu v hv huv
    exact lt_of_le_of_ne (hne u v hu hv huv) (fun h => (ne_of_lt huv) (hinj hv hu h).symm)

private lemma homeo_fixesOpen_preserves_ccw {g : Equiv.Perm (Sph 1)}
    (hg : IsHomeo g) (hfix : FixesOpen g) :
    ∀ a b c : Sph 1, 0 < ccw a b c → 0 < ccw (g a) (g b) (g c) := by
  rcases hfix with ⟨U, hU_open, ⟨u, huU⟩, hU_fix⟩
  let θ₀ : ℝ := -arg u
  let R := rot θ₀
  let g' : Equiv.Perm (Sph 1) := R * g * R⁻¹
  have hRu : R u = γ 0 := by
    rw [← γ_arg u]; change rot (-arg u) (γ (arg u)) = γ 0
    rw [rot_γ, add_neg_cancel]
  have hg'_homeo : IsHomeo g' := by
    have hR := isHomeo_of_isBiLipschitz (rot_isBiLipschitz θ₀)
    exact ⟨hR.1.comp (hg.1.comp hR.2), hR.1.comp (hg.2.comp hR.2)⟩
  have hg'_fix0 : g' (γ 0) = γ 0 := by
    change R (g (R.symm (γ 0))) = γ 0
    have hsymm : R.symm (γ 0) = u := by rw [Equiv.symm_apply_eq, hRu]
    rw [hsymm, hU_fix u huU, hRu]
  -- `g'` fixes an open neighborhood of `γ 0`, hence fixes `(0, ε)` and `(2π - ε, 2π)`
  have hV_open : IsOpen (R.symm ⁻¹' U) := hU_open.preimage (isHomeo_of_isBiLipschitz (rot_isBiLipschitz θ₀)).2
  have hV_mem : γ 0 ∈ R.symm ⁻¹' U := by
    change R.symm (γ 0) ∈ U
    have : R.symm (γ 0) = u := by rw [Equiv.symm_apply_eq, hRu]
    rwa [this]
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open (γ 0) hV_mem
  let ε : ℝ := min (δ / 2) (Real.pi / 2)
  have hε_pos : 0 < ε := lt_min (by linarith) (by positivity)
  have hfix_near : ∀ t ∈ Set.Ioo 0 (2 * Real.pi), dCirc t 0 < δ → g' (γ t) = γ t := by
    intro t ht hdt
    have hdist : dist (γ t) (γ 0) < δ :=
      lt_of_le_of_lt (dist_γ_le_dCirc ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ⟨le_rfl, by positivity⟩) hdt
    have hmem : γ t ∈ R.symm ⁻¹' U := hball (Metric.mem_ball.mpr hdist)
    change R (g (R.symm (γ t))) = γ t
    rw [hU_fix _ hmem, Equiv.apply_symm_apply]
  -- Induced map `ψ t = arg (g' (γ t))` on `(0, 2π)` is continuous & injective
  let ψ : ℝ → ℝ := fun t => arg (g' (γ t))
  have hψ_mem : ∀ t ∈ Set.Ioo 0 (2 * Real.pi), ψ t ∈ Set.Ioo 0 (2 * Real.pi) := by
    intro t ht
    have hmem := arg_mem_Ico (g' (γ t))
    refine ⟨lt_of_le_of_ne hmem.1 (Ne.symm fun h0 => ?_), hmem.2⟩
    have heq : g' (γ t) = g' (γ 0) := by
      have h0' : arg (g' (γ t)) = 0 := h0
      rw [← γ_arg (g' (γ t)), h0', hg'_fix0]
    have ht0 : γ t = γ 0 := g'.injective heq
    have := γ_injOn_Ico ⟨le_of_lt ht.1, ht.2⟩ ⟨le_rfl, by positivity⟩ ht0
    linarith [ht.1]
  have hψ_cont : ContinuousOn ψ (Set.Ioo 0 (2 * Real.pi)) := by
    refine continuousOn_arg.comp (hg'_homeo.1.comp γ_continuous).continuousOn ?_
    intro t ht
    change g' (γ t) ≠ γ 0
    intro h0
    have heq : g' (γ t) = g' (γ 0) := by rw [h0, hg'_fix0]
    have := γ_injOn_Ico ⟨le_of_lt ht.1, ht.2⟩ ⟨le_rfl, by positivity⟩ (g'.injective heq)
    linarith [ht.1]
  have hψ_inj : Set.InjOn ψ (Set.Ioo 0 (2 * Real.pi)) := by
    intro s hs t ht heq
    have heq' : arg (g' (γ s)) = arg (g' (γ t)) := heq
    have h1 : g' (γ s) = g' (γ t) := by rw [← γ_arg (g' (γ s)), ← γ_arg (g' (γ t)), heq']
    exact γ_injOn_Ico ⟨le_of_lt hs.1, hs.2⟩ ⟨le_of_lt ht.1, ht.2⟩ (g'.injective h1)
  have hψ_mono : StrictMonoOn ψ (Set.Ioo 0 (2 * Real.pi)) := by
    rcases continuousOn_injOn_strictMono_or_strictAnti hψ_cont hψ_inj with hm | ha
    · exact hm
    · exfalso
      have ht1 : ε ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hε_pos, by linarith [min_le_right (δ / 2) (Real.pi / 2), Real.pi_pos]⟩
      have ht2 : 2 * Real.pi - ε ∈ Set.Ioo 0 (2 * Real.pi) :=
        ⟨by linarith [min_le_right (δ / 2) (Real.pi / 2), Real.pi_pos], by linarith⟩
      have h12 : ε < 2 * Real.pi - ε := by linarith [min_le_right (δ / 2) (Real.pi / 2), Real.pi_pos]
      have hd1 : dCirc ε 0 < δ := by
        unfold dCirc; refine lt_of_le_of_lt (min_le_left _ _) ?_
        rw [sub_zero, abs_of_pos hε_pos]; linarith [min_le_left (δ / 2) (Real.pi / 2)]
      have hd2 : dCirc (2 * Real.pi - ε) 0 < δ := by
        unfold dCirc; refine lt_of_le_of_lt (min_le_right _ _) ?_
        rw [sub_zero, abs_of_pos ht2.1]; linarith [min_le_left (δ / 2) (Real.pi / 2)]
      have hψ1 : ψ ε = ε := by dsimp [ψ]; rw [hfix_near ε ht1 hd1, arg_γ ⟨le_of_lt ht1.1, ht1.2⟩]
      have hψ2 : ψ (2 * Real.pi - ε) = 2 * Real.pi - ε := by
        dsimp [ψ]; rw [hfix_near _ ht2 hd2, arg_γ ⟨le_of_lt ht2.1, ht2.2⟩]
      have := ha ht1 ht2 h12
      linarith
  have hψ_mono_Ico : StrictMonoOn ψ (Set.Ico 0 (2 * Real.pi)) := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · have hψ0 : ψ 0 = 0 := by dsimp [ψ]; rw [hg'_fix0, arg_γ ⟨le_rfl, by positivity⟩]
      rw [hψ0]; exact (hψ_mem t ⟨hst, ht.2⟩).1
    · exact hψ_mono ⟨hs0, hs.2⟩ ⟨hs0.trans hst, ht.2⟩ hst
  -- `g'` preserves `ccw > 0`, hence so does `g = R⁻¹ * g' * R`
  have hg'_ccw : ∀ a b c : Sph 1, 0 < ccw a b c → 0 < ccw (g' a) (g' b) (g' c) := by
    intro a b c hpos
    rw [← γ_arg a, ← γ_arg b, ← γ_arg c] at hpos ⊢
    have h1 := arg_mem_Ico a; have h2 := arg_mem_Ico b; have h3 := arg_mem_Ico c
    have hord := (ccw_γ_pos_iff h1 h2 h3).mp hpos
    rw [← γ_arg (g' (γ (arg a))), ← γ_arg (g' (γ (arg b))), ← γ_arg (g' (γ (arg c)))]
    change 0 < ccw (γ (ψ (arg a))) (γ (ψ (arg b))) (γ (ψ (arg c)))
    rw [ccw_γ_pos_iff (arg_mem_Ico _) (arg_mem_Ico _) (arg_mem_Ico _)]
    rcases hord with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
    · exact Or.inl ⟨hψ_mono_Ico h1 h2 hab, hψ_mono_Ico h2 h3 hbc⟩
    · exact Or.inr (Or.inl ⟨hψ_mono_Ico h2 h3 hbc, hψ_mono_Ico h3 h1 hca⟩)
    · exact Or.inr (Or.inr ⟨hψ_mono_Ico h3 h1 hca, hψ_mono_Ico h1 h2 hab⟩)
  intro a b c hpos
  have h1 : 0 < ccw (R a) (R b) (R c) := by rwa [ccw_rot]
  have h2 := hg'_ccw (R a) (R b) (R c) h1
  have heq : ∀ x : Sph 1, g' (R x) = R (g x) := fun x => by
    change R (g (R.symm (R x))) = R (g x); rw [Equiv.symm_apply_apply]
  rw [heq a, heq b, heq c, ccw_rot] at h2
  exact h2

private lemma topStable_preserves_ccw {f : Equiv.Perm (Sph 1)} (hf : TopStable f) :
    ∀ a b c : Sph 1, 0 < ccw a b c → 0 < ccw (f a) (f b) (f c) := by
  rcases hf with ⟨l, hl, rfl⟩
  induction l with
  | nil => intro a b c h; simpa using h
  | cons g gs ih =>
    intro a b c h
    have hgs := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) a b c h
    have hg := hl g (List.mem_cons_self ..)
    simpa [List.prod_cons] using homeo_fixesOpen_preserves_ccw hg.1 hg.2 _ _ _ hgs

/-! ### Part 6: Factorization of Orientation-Preserving Bi-Lipschitz Maps Fixing `γ 0` -/

/-- Telescoping lemma: a continuous monotone lift `φ : [0, 2π] → [0, 2π]` of a `K`-Lipschitz circle
map `f : Sph 1 → Sph 1` is globally `(π K / 2)`-Lipschitz on `[0, 2π]`. -/
private lemma interval_lip_of_circle_lip {f : Sph 1 → Sph 1} {K : NNReal} (hK : LipschitzWith K f)
    {φ : ℝ → ℝ} (hmono : MonotoneOn φ (Set.Icc 0 (2 * Real.pi)))
    (hcont : ContinuousOn φ (Set.Icc 0 (2 * Real.pi)))
    (h0 : φ 0 = 0) (h2pi : φ (2 * Real.pi) = 2 * Real.pi)
    (hγ : ∀ s ∈ Set.Icc 0 (2 * Real.pi), γ (φ s) = f (γ s)) :
    ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |φ x - φ y| ≤ (Real.pi / 2 * (K : ℝ)) * |x - y| := by
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨ρ, hρ_pos, hρ⟩ := huc Real.pi Real.pi_pos
  have hle_case : ∀ x y : ℝ, x ∈ Set.Icc 0 (2 * Real.pi) → y ∈ Set.Icc 0 (2 * Real.pi) →
      x ≤ y → φ y - φ x ≤ (Real.pi / 2 * (K : ℝ)) * (y - x) := by
    intro x y hx hy hxy
    obtain ⟨N, hN⟩ := exists_nat_gt ((y - x) / ρ)
    let M : ℕ := N + 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
    let step : ℝ := (y - x) / (M : ℝ)
    have hstep_nn : 0 ≤ step := div_nonneg (by linarith) hM_pos.le
    have hstep_lt : step < ρ := by
      dsimp [step]
      rw [div_lt_iff₀ hM_pos]
      have h1 : y - x < (N : ℝ) * ρ := (div_lt_iff₀ hρ_pos).mp hN
      have h2 : (N : ℝ) < (M : ℝ) := by dsimp [M]; push_cast; linarith
      nlinarith
    let pt : ℕ → ℝ := fun k => x + (k : ℝ) * step
    have hpt_mem : ∀ k ≤ M, pt k ∈ Set.Icc 0 (2 * Real.pi) := fun k hk => by
      have hkM : (k : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hk
      have hle_y : pt k ≤ y := by
        dsimp [pt, step]
        have : (k : ℝ) * ((y - x) / (M : ℝ)) ≤ (M : ℝ) * ((y - x) / (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hkM hstep_nn
        rw [mul_div_cancel₀ _ hM_pos.ne'] at this; linarith
      exact ⟨by dsimp [pt]; nlinarith [hx.1], hle_y.trans hy.2⟩
    have hstep_bound : ∀ k < M, φ (pt (k + 1)) - φ (pt k) ≤ (Real.pi / 2 * (K : ℝ)) * step := by
      intro k hk
      have hmk := hpt_mem k (le_of_lt hk)
      have hmk1 := hpt_mem (k + 1) hk
      have hdiff : pt (k + 1) - pt k = step := by dsimp [pt]; push_cast; ring
      have hdist_pt : dist (pt (k + 1)) (pt k) < ρ := by
        rw [Real.dist_eq, hdiff, abs_of_nonneg hstep_nn]; exact hstep_lt
      have hφ_lt_pi : φ (pt (k + 1)) - φ (pt k) < Real.pi := by
        have h := hρ (pt (k + 1)) hmk1 (pt k) hmk hdist_pt
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hmk hmk1 (by linarith)))] at h
        exact h
      have hφ_mem_k : φ (pt k) ∈ Set.Icc 0 (2 * Real.pi) :=
        ⟨h0 ▸ hmono ⟨le_rfl, by positivity⟩ hmk hmk.1,
         h2pi ▸ hmono hmk ⟨by positivity, le_rfl⟩ hmk.2⟩
      have hφ_mem_k1 : φ (pt (k + 1)) ∈ Set.Icc 0 (2 * Real.pi) :=
        ⟨h0 ▸ hmono ⟨le_rfl, by positivity⟩ hmk1 hmk1.1,
         h2pi ▸ hmono hmk1 ⟨by positivity, le_rfl⟩ hmk1.2⟩
      have hdcirc_eq : dCirc (φ (pt (k + 1))) (φ (pt k)) = φ (pt (k + 1)) - φ (pt k) := by
        unfold dCirc
        have hnn : 0 ≤ φ (pt (k + 1)) - φ (pt k) := sub_nonneg.mpr (hmono hmk hmk1 (by linarith))
        rw [abs_of_nonneg hnn, min_eq_left (by linarith)]
      have h1 := dCirc_le_pi_div_two_mul_dist_γ hφ_mem_k1 hφ_mem_k
      rw [hdcirc_eq, hγ _ hmk1, hγ _ hmk] at h1
      have h2 : dist (f (γ (pt (k + 1)))) (f (γ (pt k))) ≤ (K : ℝ) * dist (γ (pt (k + 1))) (γ (pt k)) :=
        hK.dist_le_mul _ _
      have h3 : dist (γ (pt (k + 1))) (γ (pt k)) ≤ step := by
        have := dist_γ_le_dCirc hmk1 hmk
        have hmin : dCirc (pt (k + 1)) (pt k) ≤ step := by
          unfold dCirc; refine (min_le_left _ _).trans ?_
          rw [hdiff, abs_of_nonneg hstep_nn]
        exact this.trans hmin
      have h4 : (2 / Real.pi) * (φ (pt (k + 1)) - φ (pt k)) ≤ (K : ℝ) * step :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 K.2))
      have hpi : 0 < Real.pi := Real.pi_pos
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      have hcancel : (Real.pi / 2) * ((2 / Real.pi) * (φ (pt (k + 1)) - φ (pt k))) =
          φ (pt (k + 1)) - φ (pt k) := by field_simp [hpi.ne']
      rw [hcancel] at h5
      linarith
    have htele : φ (pt M) - φ (pt 0) = ∑ k ∈ Finset.range M, (φ (pt (k + 1)) - φ (pt k)) :=
      (Finset.sum_range_sub (fun k => φ (pt k)) M).symm
    have hpt0 : pt 0 = x := by simp [pt]
    have hptM : pt M = y := by dsimp [pt, step]; rw [mul_div_cancel₀ _ hM_pos.ne']; ring
    conv_lhs => rw [← hptM, ← hpt0]
    rw [htele]
    calc ∑ k ∈ Finset.range M, (φ (pt (k + 1)) - φ (pt k))
        ≤ ∑ _k ∈ Finset.range M, ((Real.pi / 2 * (K : ℝ)) * step) :=
          Finset.sum_le_sum fun k hk => hstep_bound k (Finset.mem_range.mp hk)
      _ = (M : ℝ) * ((Real.pi / 2 * (K : ℝ)) * step) := by simp
      _ = (Real.pi / 2 * (K : ℝ)) * (y - x) := by dsimp [step]; field_simp [hM_pos.ne']
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hx hy hxy)), abs_of_nonpos (sub_nonpos.mpr hxy)]
    have := hle_case x y hx hy hxy; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hy hx hyx)), abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hle_case y x hy hx hyx

private lemma fix0_biLip_lipStable {h : Equiv.Perm (Sph 1)}
    (hlip : IsBiLipschitz h) (htop : TopStable h) (hfix0 : h (γ 0) = γ 0) :
    LipStable h := by
  rcases hlip with ⟨K, hK1, hK2⟩
  -- Define `φ, φInv : ℝ → ℝ` on `[0, 2π]` with `φ(0) = 0, φ(2π) = 2π`
  let φ : ℝ → ℝ := fun t => if t = 2 * Real.pi then 2 * Real.pi else arg (h (γ t))
  let φInv : ℝ → ℝ := fun t => if t = 2 * Real.pi then 2 * Real.pi else arg (h.symm (γ t))
  have hfix0_symm : h.symm (γ 0) = γ 0 := by rw [Equiv.symm_apply_eq, hfix0]
  have hφ_0 : φ 0 = 0 := by
    dsimp [φ]; rw [if_neg (by linarith [Real.pi_pos]), hfix0, arg_γ ⟨le_rfl, by positivity⟩]
  have hφ_2pi : φ (2 * Real.pi) = 2 * Real.pi := by simp [φ]
  have hφ_Ioo : ∀ t ∈ Set.Ioo 0 (2 * Real.pi), φ t ∈ Set.Ioo 0 (2 * Real.pi) := by
    intro t ht
    dsimp [φ]; rw [if_neg (ne_of_lt ht.2)]
    have hmem := arg_mem_Ico (h (γ t))
    refine ⟨lt_of_le_of_ne hmem.1 (Ne.symm fun h0 => ?_), hmem.2⟩
    have heq : h (γ t) = h (γ 0) := by rw [← γ_arg (h (γ t)), h0, hfix0]
    have := γ_injOn_Ico ⟨le_of_lt ht.1, ht.2⟩ ⟨le_rfl, by positivity⟩ (h.injective heq)
    linarith [ht.1]
  have hφ_Ico : ∀ t ∈ Set.Ico 0 (2 * Real.pi), φ t = arg (h (γ t)) := fun t ht =>
    if_neg (ne_of_lt ht.2)
  have hφInv_Ico : ∀ t ∈ Set.Ico 0 (2 * Real.pi), φInv t = arg (h.symm (γ t)) := fun t ht =>
    if_neg (ne_of_lt ht.2)
  have hφ_cont_Ioo : ContinuousOn φ (Set.Ioo 0 (2 * Real.pi)) := by
    have h1 : ContinuousOn (fun t => arg (h (γ t))) (Set.Ioo 0 (2 * Real.pi)) := by
      refine continuousOn_arg.comp (hK1.continuous.comp γ_continuous).continuousOn ?_
      intro t ht
      change h (γ t) ≠ γ 0
      intro h0
      have heq : h (γ t) = h (γ 0) := by rw [h0, hfix0]
      have := γ_injOn_Ico ⟨le_of_lt ht.1, ht.2⟩ ⟨le_rfl, by positivity⟩ (h.injective heq)
      linarith [ht.1]
    exact h1.congr fun t ht => hφ_Ico t ⟨le_of_lt ht.1, ht.2⟩
  have hφ_inj_Ioo : Set.InjOn φ (Set.Ioo 0 (2 * Real.pi)) := by
    intro s hs t ht heq
    rw [hφ_Ico s ⟨le_of_lt hs.1, hs.2⟩, hφ_Ico t ⟨le_of_lt ht.1, ht.2⟩] at heq
    have h1 : h (γ s) = h (γ t) := by rw [← γ_arg (h (γ s)), ← γ_arg (h (γ t)), heq]
    exact γ_injOn_Ico ⟨le_of_lt hs.1, hs.2⟩ ⟨le_of_lt ht.1, ht.2⟩ (h.injective h1)
  have hφ_strictMono_Ioo : StrictMonoOn φ (Set.Ioo 0 (2 * Real.pi)) := by
    rcases continuousOn_injOn_strictMono_or_strictAnti hφ_cont_Ioo hφ_inj_Ioo with hm | ha
    · exact hm
    · exfalso
      have hccw0 : 0 < ccw (γ 0) (γ (Real.pi / 2)) (γ Real.pi) :=
        ccw_γ_pos_of_lt le_rfl (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      have hccw1 := topStable_preserves_ccw htop _ _ _ hccw0
      rw [hfix0, ← γ_arg (h (γ (Real.pi / 2))), ← γ_arg (h (γ Real.pi))] at hccw1
      have hord := (ccw_γ_pos_iff ⟨le_rfl, by positivity⟩ (arg_mem_Ico _) (arg_mem_Ico _)).mp hccw1
      have hlt : arg (h (γ (Real.pi / 2))) < arg (h (γ Real.pi)) := by
        have hmem1 := arg_mem_Ico (h (γ (Real.pi / 2)))
        have hmem2 := arg_mem_Ico (h (γ Real.pi))
        rcases hord with ⟨_, h23⟩ | ⟨_, h31⟩ | ⟨h31, _⟩
        · exact h23
        · linarith [hmem2.1]
        · linarith [hmem2.1]
      have hp1 : Real.pi / 2 ∈ Set.Ioo 0 (2 * Real.pi) := ⟨by positivity, by linarith [Real.pi_pos]⟩
      have hp2 : Real.pi ∈ Set.Ioo 0 (2 * Real.pi) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
      have hanti := ha hp1 hp2 (by linarith [Real.pi_pos])
      rw [hφ_Ico _ ⟨le_of_lt hp1.1, hp1.2⟩, hφ_Ico _ ⟨le_of_lt hp2.1, hp2.2⟩] at hanti
      linarith
  have hφ_strictMono : StrictMonoOn φ (Set.Icc 0 (2 * Real.pi)) := by
    intro s hs t ht hst
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [hφ_0]
      rcases eq_or_lt_of_le ht.2 with rfl | ht2
      · rw [hφ_2pi]; positivity
      · exact (hφ_Ioo t ⟨hst, ht2⟩).1
    · rcases eq_or_lt_of_le ht.2 with rfl | ht2
      · rw [hφ_2pi]; exact (hφ_Ioo s ⟨hs0, hst⟩).2
      · exact hφ_strictMono_Ioo ⟨hs0, hst.trans ht2⟩ ⟨hs0.trans hst, ht2⟩ hst
  -- Surjectivity of `φ` onto `[0, 2π]` via `φInv`
  have hφ_left : ∀ t ∈ Set.Icc 0 (2 * Real.pi), φInv (φ t) = t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | ht2
    · simp [φ, φInv]
    · have hmem : φ t ∈ Set.Ico 0 (2 * Real.pi) := by
        rw [hφ_Ico t ⟨ht.1, ht2⟩]; exact arg_mem_Ico _
      rw [hφInv_Ico _ hmem, hφ_Ico t ⟨ht.1, ht2⟩, γ_arg, Equiv.symm_apply_apply, arg_γ ⟨ht.1, ht2⟩]
  have hφ_right : ∀ y ∈ Set.Icc 0 (2 * Real.pi), φ (φInv y) = y := by
    intro y hy
    rcases eq_or_lt_of_le hy.2 with rfl | hy2
    · simp [φ, φInv]
    · have hmem : φInv y ∈ Set.Ico 0 (2 * Real.pi) := by
        rw [hφInv_Ico y ⟨hy.1, hy2⟩]; exact arg_mem_Ico _
      rw [hφ_Ico _ hmem, hφInv_Ico y ⟨hy.1, hy2⟩, γ_arg, Equiv.apply_symm_apply, arg_γ ⟨hy.1, hy2⟩]
  -- Continuity of `φ` at endpoints `0` and `2π` (from monotonicity + surjectivity!)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (2 * Real.pi)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      let y := min ε Real.pi
      have hy_mem : y ∈ Set.Ioo 0 (2 * Real.pi) := ⟨lt_min hε Real.pi_pos, by linarith [min_le_right ε Real.pi, Real.pi_pos]⟩
      let x := φInv y
      have hx_mem : x ∈ Set.Icc 0 (2 * Real.pi) := by
        have hm := arg_mem_Ico (h.symm (γ y))
        rw [show x = arg (h.symm (γ y)) from hφInv_Ico y ⟨le_of_lt hy_mem.1, hy_mem.2⟩]
        exact ⟨hm.1, le_of_lt hm.2⟩
      have hx_pos : 0 < x := by
        rcases eq_or_lt_of_le hx_mem.1 with h0 | hpos
        · exfalso
          have : φ x = 0 := by rw [← h0, hφ_0]
          have : y = 0 := by rw [← hφ_right y ⟨le_of_lt hy_mem.1, le_of_lt hy_mem.2⟩, this]
          linarith [hy_mem.1]
        · exact hpos
      refine ⟨x, hx_pos, fun s hs hdist => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at hdist
      have hφs_ge : 0 ≤ φ s := hφ_0 ▸ hφ_strictMono.monotoneOn ⟨le_rfl, by positivity⟩ hs hs.1
      have hφs_lt : φ s < y := by
        have := hφ_strictMono hs hx_mem hdist
        rwa [hφ_right y ⟨le_of_lt hy_mem.1, le_of_lt hy_mem.2⟩] at this
      rw [Real.dist_eq, hφ_0, sub_zero, abs_of_nonneg hφs_ge]
      exact lt_of_lt_of_le hφs_lt (min_le_left _ _)
    · rcases eq_or_lt_of_le ht.2 with rfl | ht2
      · rw [Metric.continuousWithinAt_iff]
        intro ε hε
        let y := max (2 * Real.pi - ε) Real.pi
        have hy_mem : y ∈ Set.Ioo 0 (2 * Real.pi) :=
          ⟨by linarith [le_max_right (2 * Real.pi - ε) Real.pi, Real.pi_pos],
           max_lt (by linarith) (by linarith [Real.pi_pos])⟩
        let x := φInv y
        have hx_mem : x ∈ Set.Icc 0 (2 * Real.pi) := by
          have hm := arg_mem_Ico (h.symm (γ y))
          rw [show x = arg (h.symm (γ y)) from hφInv_Ico y ⟨le_of_lt hy_mem.1, hy_mem.2⟩]
          exact ⟨hm.1, le_of_lt hm.2⟩
        have hx_lt : x < 2 * Real.pi := by
          rcases eq_or_lt_of_le hx_mem.2 with h2p | hlt
          · exfalso
            have : φ x = 2 * Real.pi := by rw [h2p, hφ_2pi]
            have : y = 2 * Real.pi := by rw [← hφ_right y ⟨le_of_lt hy_mem.1, le_of_lt hy_mem.2⟩, this]
            linarith [hy_mem.2]
          · exact hlt
        refine ⟨2 * Real.pi - x, by linarith, fun s hs hdist => ?_⟩
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)] at hdist
        have hφs_le : φ s ≤ 2 * Real.pi := hφ_2pi ▸ hφ_strictMono.monotoneOn hs ⟨by positivity, le_rfl⟩ hs.2
        have hφs_gt : y < φ s := by
          have := hφ_strictMono hx_mem hs (by linarith)
          rwa [hφ_right y ⟨le_of_lt hy_mem.1, le_of_lt hy_mem.2⟩] at this
        rw [Real.dist_eq, hφ_2pi, abs_of_nonpos (sub_nonpos.mpr hφs_le)]
        linarith [le_max_left (2 * Real.pi - ε) Real.pi]
      · exact (hφ_cont_Ioo.continuousAt (isOpen_Ioo.mem_nhds ⟨ht0, ht2⟩)).continuousWithinAt
  -- Uniform continuity + telescoping proves `φ` and `φInv` are `(π * K / 2)`-Lipschitz on `[0, 2π]`!
  have hγ_φ : ∀ s ∈ Set.Icc 0 (2 * Real.pi), γ (φ s) = h (γ s) := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hs2
    · rw [hφ_2pi, show γ (2 * Real.pi) = γ 0 from by simpa using γ_add_two_pi 0, hfix0]
    · rw [hφ_Ico s ⟨hs.1, hs2⟩, γ_arg]
  have hφ_lip : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |φ x - φ y| ≤ (Real.pi / 2 * (K : ℝ)) * |x - y| :=
    interval_lip_of_circle_lip hK1 hφ_strictMono.monotoneOn hφ_cont hφ_0 hφ_2pi hγ_φ
  have hφInv_strictMono : StrictMonoOn φInv (Set.Icc 0 (2 * Real.pi)) := by
    intro a ha b hb hab
    by_contra hnot
    have hle : φInv b ≤ φInv a := not_lt.mp hnot
    have hma : φInv a ∈ Set.Icc 0 (2 * Real.pi) := by
      rcases eq_or_lt_of_le ha.2 with rfl | ha2
      · simp [φInv, Real.pi_pos.le]
      · rw [hφInv_Ico a ⟨ha.1, ha2⟩]; have hm := arg_mem_Ico (h.symm (γ a)); exact ⟨hm.1, le_of_lt hm.2⟩
    have hmb : φInv b ∈ Set.Icc 0 (2 * Real.pi) := by
      rcases eq_or_lt_of_le hb.2 with rfl | hb2
      · simp [φInv, Real.pi_pos.le]
      · rw [hφInv_Ico b ⟨hb.1, hb2⟩]; have hm := arg_mem_Ico (h.symm (γ b)); exact ⟨hm.1, le_of_lt hm.2⟩
    have := hφ_strictMono.monotoneOn hmb hma hle
    rw [hφ_right a ha, hφ_right b hb] at this
    linarith
  have hφInv_cont : ContinuousOn φInv (Set.Icc 0 (2 * Real.pi)) := by
    have hbij : Set.BijOn φ (Set.Icc 0 (2 * Real.pi)) (Set.Icc 0 (2 * Real.pi)) := by
      refine ⟨fun t ht => ⟨hφ_0 ▸ hφ_strictMono.monotoneOn ⟨le_rfl, by positivity⟩ ht ht.1,
              hφ_2pi ▸ hφ_strictMono.monotoneOn ht ⟨by positivity, le_rfl⟩ ht.2⟩,
              hφ_strictMono.injOn, fun y hy => ?_⟩
      have hmy : φInv y ∈ Set.Icc 0 (2 * Real.pi) := by
        rcases eq_or_lt_of_le hy.2 with rfl | hy2
        · simp [φInv, Real.pi_pos.le]
        · rw [hφInv_Ico y ⟨hy.1, hy2⟩]; have hm := arg_mem_Ico (h.symm (γ y)); exact ⟨hm.1, le_of_lt hm.2⟩
      exact ⟨φInv y, hmy, hφ_right y hy⟩
    let e : Set.Icc (0 : ℝ) (2 * Real.pi) ≃ₜ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
        (fun x : Set.Icc (0 : ℝ) (2 * Real.pi) => (⟨φ x.1, hbij.mapsTo x.2⟩ : Set.Icc (0 : ℝ) (2 * Real.pi)))
        ⟨fun x y hxy => Subtype.ext (hbij.injOn x.2 y.2 (congr_arg Subtype.val hxy)),
         fun y => by rcases hbij.surjOn y.2 with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩)
        (hφ_cont.domRestrict.subtype_mk _)
    have he_symm : ∀ y : Set.Icc (0 : ℝ) (2 * Real.pi), (e.symm y).1 = φInv y.1 := fun y => by
      have h1 : φ (e.symm y).1 = y.1 := congr_arg Subtype.val (e.apply_symm_apply y)
      rw [← hφ_left (e.symm y).1 (e.symm y).2, h1]
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun y : Set.Icc (0 : ℝ) (2 * Real.pi) => (e.symm y).1) :=
      continuous_subtype_val.comp e.symm.continuous
    exact hc.congr he_symm
  have hφInv_0 : φInv 0 = 0 := by
    conv_lhs => rw [← hφ_0]
    exact hφ_left 0 ⟨le_rfl, by positivity⟩
  have hφInv_2pi : φInv (2 * Real.pi) = 2 * Real.pi := by simp [φInv]
  have hγ_inv : ∀ s ∈ Set.Icc 0 (2 * Real.pi), γ (φInv s) = h.symm (γ s) := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with rfl | hs2
    · rw [hφInv_2pi, show γ (2 * Real.pi) = γ 0 from by simpa using γ_add_two_pi 0, hfix0_symm]
    · rw [hφInv_Ico s ⟨hs.1, hs2⟩, γ_arg]
  have hφInv_lip : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |φInv x - φInv y| ≤ (Real.pi / 2 * (K : ℝ)) * |x - y| :=
    interval_lip_of_circle_lip hK2 hφInv_strictMono.monotoneOn hφInv_cont hφInv_0 hφInv_2pi hγ_inv
  -- Pick `δ ∈ (0, π/2)` with `φ δ < π/2`!
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi / 2 ∧ φ δ < Real.pi / 2 := by
    have hc0 := Metric.continuousWithinAt_iff.mp (hφ_cont 0 ⟨le_rfl, by positivity⟩)
      (Real.pi / 2) (by positivity)
    obtain ⟨r, hr_pos, hr⟩ := hc0
    let δ : ℝ := min (r / 2) (Real.pi / 4)
    have hδ0 : 0 < δ := lt_min (by linarith) (by positivity)
    have hδ1 : δ < Real.pi / 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    have hδ_mem : δ ∈ Set.Icc 0 (2 * Real.pi) := ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩
    have hdist : dist δ 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; linarith [min_le_left (r / 2) (Real.pi / 4)]
    have hφδ := hr hδ_mem hdist
    rw [Real.dist_eq, hφ_0, sub_zero, abs_of_pos (hφ_Ioo δ ⟨hδ0, by linarith [Real.pi_pos]⟩).1] at hφδ
    exact ⟨δ, hδ0, hδ1, hφδ⟩
  obtain ⟨δ, hδ0, hδ1, hφδ1⟩ := hδ_exists
  have hφδ0 : 0 < φ δ := (hφ_Ioo δ ⟨hδ0, by linarith [Real.pi_pos]⟩).1
  let s : ℝ := (Real.pi - φ δ) / (Real.pi - δ)
  have hs_pos : 0 < s := div_pos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  -- Define `ψ` matching `φ` on `[0, δ]`, linear on `[δ, π]`, and `id` on `[π, 2π]`, with explicit inverse `ψInv`!
  let ψ : ℝ → ℝ := fun t =>
    if t ≤ δ then φ t
    else if t ≤ Real.pi then φ δ + s * (t - δ)
    else t
  let ψInv : ℝ → ℝ := fun y =>
    if y ≤ φ δ then φInv y
    else if y ≤ Real.pi then δ + (y - φ δ) / s
    else y
  have hψ_p1 : ∀ t ∈ Set.Icc 0 δ, ψ t = φ t := fun t ht => if_pos ht.2
  have hψ_p2 : ∀ t ∈ Set.Icc δ Real.pi, ψ t = φ δ + s * (t - δ) := by
    intro t ht; dsimp [ψ]; split_ifs with h1 h2
    · have : t = δ := le_antisymm h1 ht.1; subst this; ring
    · rfl
    · exact (h2 ht.2).elim
  have hψ_p3 : ∀ t ∈ Set.Icc Real.pi (2 * Real.pi), ψ t = t := by
    intro t ht; dsimp [ψ]; split_ifs with h1 h2
    · linarith [ht.1]
    · have : t = Real.pi := le_antisymm h2 ht.1; subst this
      dsimp [s]; rw [div_mul_cancel₀ _ (by linarith [Real.pi_pos] : Real.pi - δ ≠ 0)]; ring
    · rfl
  have hψInv_p1 : ∀ y ∈ Set.Icc 0 (φ δ), ψInv y = φInv y := fun y hy => if_pos hy.2
  have hψInv_p2 : ∀ y ∈ Set.Icc (φ δ) Real.pi, ψInv y = δ + (y - φ δ) / s := by
    intro y hy; dsimp [ψInv]; split_ifs with h1 h2
    · have : y = φ δ := le_antisymm h1 hy.1; subst this
      rw [hφ_left δ ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩]; ring
    · rfl
    · exact (h2 hy.2).elim
  have hs_div : (Real.pi - φ δ) / s = Real.pi - δ := by
    dsimp [s]
    have h1 : Real.pi - φ δ ≠ 0 := by linarith [Real.pi_pos]
    have h2 : Real.pi - δ ≠ 0 := by linarith [Real.pi_pos]
    field_simp [h1, h2]
  have hψInv_p3 : ∀ y ∈ Set.Icc Real.pi (2 * Real.pi), ψInv y = y := by
    intro y hy; dsimp [ψInv]; split_ifs with h1 h2
    · linarith [hy.1]
    · have : y = Real.pi := le_antisymm h2 hy.1; subst this
      rw [hs_div]; ring
    · rfl
  have hψ_0 : ψ 0 = 0 := by rw [hψ_p1 0 ⟨le_rfl, le_of_lt hδ0⟩, hφ_0]
  have hψ_2pi : ψ (2 * Real.pi) = 2 * Real.pi := hψ_p3 _ ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hψInv_0 : ψInv 0 = 0 := by
    rw [hψInv_p1 0 ⟨le_rfl, le_of_lt hφδ0⟩]
    conv_lhs => rw [← hφ_0]
    exact hφ_left 0 ⟨le_rfl, by positivity⟩
  have hψInv_2pi : ψInv (2 * Real.pi) = 2 * Real.pi := hψInv_p3 _ ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 (2 * Real.pi)) := by
    apply mono_glue_2 (b := Real.pi)
    · apply mono_glue_2 (b := δ)
      · intro x hx y hy hxy
        rw [hψ_p1 x hx, hψ_p1 y hy]
        exact hφ_strictMono.monotoneOn ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
          ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩ hxy
      · intro x hx y hy hxy; rw [hψ_p2 x hx, hψ_p2 y hy]; nlinarith
    · intro x hx y hy hxy; rw [hψ_p3 x hx, hψ_p3 y hy]; exact hxy
  have hψInv_mono : MonotoneOn ψInv (Set.Icc 0 (2 * Real.pi)) := by
    apply mono_glue_2 (b := Real.pi)
    · apply mono_glue_2 (b := φ δ)
      · intro x hx y hy hxy
        rw [hψInv_p1 x hx, hψInv_p1 y hy]
        exact hφInv_strictMono.monotoneOn ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩
          ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩ hxy
      · intro x hx y hy hxy; rw [hψInv_p2 x hx, hψInv_p2 y hy]
        have := div_le_div_of_nonneg_right (by linarith : x - φ δ ≤ y - φ δ) hs_pos.le
        linarith
    · intro x hx y hy hxy; rw [hψInv_p3 x hx, hψInv_p3 y hy]; exact hxy
  let L0 : ℝ := max (Real.pi / 2 * (K : ℝ)) (max s (max (s⁻¹) 1))
  have hL0_nn : 0 ≤ L0 := le_trans zero_le_one ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hL0_K : Real.pi / 2 * (K : ℝ) ≤ L0 := le_max_left _ _
  have hL0_s : s ≤ L0 := (le_max_left _ _).trans (le_max_right _ _)
  have hL0_sinv : s⁻¹ ≤ L0 := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hL0_1 : 1 ≤ L0 := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hψ_lip : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |ψ x - ψ y| ≤ L0 * |x - y| := by
    apply glue_lip_2 (b := Real.pi) (by positivity) (by linarith [Real.pi_pos])
    · apply glue_lip_2 (b := δ) (le_of_lt hδ0) (by linarith [Real.pi_pos])
      · intro x hx y hy
        rw [hψ_p1 x hx, hψ_p1 y hy]
        exact (hφ_lip x ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩ y ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩).trans
          (mul_le_mul_of_nonneg_right hL0_K (abs_nonneg _))
      · intro x hx y hy
        rw [hψ_p2 x hx, hψ_p2 y hy]
        have : φ δ + s * (x - δ) - (φ δ + s * (y - δ)) = s * (x - y) := by ring
        rw [this, abs_mul, abs_of_pos hs_pos]
        exact mul_le_mul_of_nonneg_right hL0_s (abs_nonneg _)
    · intro x hx y hy
      rw [hψ_p3 x hx, hψ_p3 y hy]
      nlinarith [abs_nonneg (x - y)]
  have hψInv_lip : ∀ x ∈ Set.Icc 0 (2 * Real.pi), ∀ y ∈ Set.Icc 0 (2 * Real.pi),
      |ψInv x - ψInv y| ≤ L0 * |x - y| := by
    apply glue_lip_2 (b := Real.pi) (by positivity) (by linarith [Real.pi_pos])
    · apply glue_lip_2 (b := φ δ) (le_of_lt hφδ0) (by linarith [Real.pi_pos])
      · intro x hx y hy
        rw [hψInv_p1 x hx, hψInv_p1 y hy]
        exact (hφInv_lip x ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩ y ⟨hy.1, by linarith [hy.2, Real.pi_pos]⟩).trans
          (mul_le_mul_of_nonneg_right hL0_K (abs_nonneg _))
      · intro x hx y hy
        rw [hψInv_p2 x hx, hψInv_p2 y hy]
        have : δ + (x - φ δ) / s - (δ + (y - φ δ) / s) = s⁻¹ * (x - y) := by ring
        rw [this, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
        exact mul_le_mul_of_nonneg_right hL0_sinv (abs_nonneg _)
    · intro x hx y hy
      rw [hψInv_p3 x hx, hψInv_p3 y hy]
      nlinarith [abs_nonneg (x - y)]
  -- Bijection on `[0, 2π)`
  have hψ_mem : ∀ t ∈ Set.Ico 0 (2 * Real.pi), ψ t ∈ Set.Ico 0 (2 * Real.pi) := by
    intro t ht
    refine ⟨hψ_0 ▸ hψ_mono ⟨le_rfl, by positivity⟩ ⟨ht.1, le_of_lt ht.2⟩ ht.1, ?_⟩
    by_cases h1 : t ≤ δ
    · rw [hψ_p1 t ⟨ht.1, h1⟩]
      have : φ t ≤ φ δ := hφ_strictMono.monotoneOn ⟨ht.1, by linarith [Real.pi_pos]⟩
        ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩ h1
      linarith [Real.pi_pos]
    · by_cases h2 : t ≤ Real.pi
      · rw [hψ_p2 t ⟨by linarith, h2⟩]
        have hle : φ δ + s * (t - δ) ≤ φ δ + s * (Real.pi - δ) := by nlinarith
        have hval : φ δ + s * (Real.pi - δ) = Real.pi := by
          dsimp [s]; rw [div_mul_cancel₀ _ (by linarith [Real.pi_pos] : Real.pi - δ ≠ 0)]; ring
        linarith [Real.pi_pos]
      · rw [hψ_p3 t ⟨by linarith, le_of_lt ht.2⟩]; exact ht.2
  have hψInv_mem : ∀ y ∈ Set.Ico 0 (2 * Real.pi), ψInv y ∈ Set.Ico 0 (2 * Real.pi) := by
    intro y hy
    refine ⟨hψInv_0 ▸ hψInv_mono ⟨le_rfl, by positivity⟩ ⟨hy.1, le_of_lt hy.2⟩ hy.1, ?_⟩
    by_cases h1 : y ≤ φ δ
    · rw [hψInv_p1 y ⟨hy.1, h1⟩]
      have : φInv y ≤ φInv (φ δ) := hφInv_strictMono.monotoneOn ⟨hy.1, by linarith [Real.pi_pos]⟩
        ⟨le_of_lt hφδ0, by linarith [Real.pi_pos]⟩ h1
      rw [hφ_left δ ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩] at this
      linarith [Real.pi_pos]
    · by_cases h2 : y ≤ Real.pi
      · rw [hψInv_p2 y ⟨by linarith, h2⟩]
        have hle : (y - φ δ) / s ≤ (Real.pi - φ δ) / s :=
          div_le_div_of_nonneg_right (by linarith) hs_pos.le
        have hval : (Real.pi - φ δ) / s = Real.pi - δ := hs_div
        linarith [Real.pi_pos]
      · rw [hψInv_p3 y ⟨by linarith, le_of_lt hy.2⟩]; exact hy.2
  have hψ_left : ∀ t ∈ Set.Ico 0 (2 * Real.pi), ψInv (ψ t) = t := by
    intro t ht
    by_cases h1 : t ≤ δ
    · have hψt := hψ_p1 t ⟨ht.1, h1⟩
      have hlo : 0 ≤ ψ t := hψ_0 ▸ hψ_mono ⟨le_rfl, by positivity⟩ ⟨ht.1, le_of_lt ht.2⟩ ht.1
      have hhi : ψ t ≤ φ δ := by
        rw [hψt]; exact hφ_strictMono.monotoneOn ⟨ht.1, by linarith [Real.pi_pos]⟩
          ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩ h1
      rw [hψInv_p1 _ ⟨hlo, hhi⟩, hψt, hφ_left t ⟨ht.1, le_of_lt ht.2⟩]
    · by_cases h2 : t ≤ Real.pi
      · have hψt := hψ_p2 t ⟨by linarith, h2⟩
        have hlo : φ δ ≤ ψ t := by rw [hψt]; nlinarith
        have hhi : ψ t ≤ Real.pi := by
          rw [hψt]
          have hval : φ δ + s * (Real.pi - δ) = Real.pi := by
            dsimp [s]; rw [div_mul_cancel₀ _ (by linarith [Real.pi_pos] : Real.pi - δ ≠ 0)]; ring
          nlinarith
        rw [hψInv_p2 _ ⟨hlo, hhi⟩, hψt]
        have : φ δ + s * (t - δ) - φ δ = s * (t - δ) := by ring
        rw [this, mul_div_cancel_left₀ _ hs_pos.ne']; ring
      · have hψt := hψ_p3 t ⟨by linarith, le_of_lt ht.2⟩
        rw [hψt, hψInv_p3 t ⟨by linarith, le_of_lt ht.2⟩]
  have hψ_right : ∀ y ∈ Set.Ico 0 (2 * Real.pi), ψ (ψInv y) = y := by
    intro y hy
    by_cases h1 : y ≤ φ δ
    · have hψy := hψInv_p1 y ⟨hy.1, h1⟩
      have hlo : 0 ≤ ψInv y := hψInv_0 ▸ hψInv_mono ⟨le_rfl, by positivity⟩ ⟨hy.1, le_of_lt hy.2⟩ hy.1
      have hhi : ψInv y ≤ δ := by
        rw [hψy]
        have := hφInv_strictMono.monotoneOn ⟨hy.1, by linarith [Real.pi_pos]⟩
          ⟨le_of_lt hφδ0, by linarith [Real.pi_pos]⟩ h1
        rwa [hφ_left δ ⟨le_of_lt hδ0, by linarith [Real.pi_pos]⟩] at this
      rw [hψ_p1 _ ⟨hlo, hhi⟩, hψy, hφ_right y ⟨hy.1, le_of_lt hy.2⟩]
    · by_cases h2 : y ≤ Real.pi
      · have hψy := hψInv_p2 y ⟨by linarith, h2⟩
        have hlo : δ ≤ ψInv y := by rw [hψy]; linarith [div_nonneg (by linarith : 0 ≤ y - φ δ) hs_pos.le]
        have hhi : ψInv y ≤ Real.pi := by
          rw [hψy]
          have hle : (y - φ δ) / s ≤ (Real.pi - φ δ) / s :=
            div_le_div_of_nonneg_right (by linarith) hs_pos.le
          have hval : (Real.pi - φ δ) / s = Real.pi - δ := hs_div
          linarith
        rw [hψ_p2 _ ⟨hlo, hhi⟩, hψy]
        have : δ + (y - φ δ) / s - δ = (y - φ δ) / s := by ring
        rw [this, mul_div_cancel₀ _ hs_pos.ne']; ring
      · have hψy := hψInv_p3 y ⟨by linarith, le_of_lt hy.2⟩
        rw [hψy, hψ_p3 y ⟨by linarith, le_of_lt hy.2⟩]
  -- Assemble `g := permOfInterval ψ ψInv` and factor `h = g * (g⁻¹ * h)`!
  let g := permOfInterval ψ ψInv hψ_mem hψInv_mem hψ_left hψ_right
  have hg_lip : IsBiLipschitz g :=
    ⟨piDiv2 * ⟨L0, hL0_nn⟩,
     lipschitz_of_interval (L := ⟨L0, hL0_nn⟩) hψ_mono hψ_0 hψ_2pi hψ_lip,
     lipschitz_of_interval (L := ⟨L0, hL0_nn⟩) hψInv_mono hψInv_0 hψInv_2pi hψInv_lip⟩
  have hg_fix : FixesOpen g := by
    refine ⟨γ '' Set.Ioo Real.pi (2 * Real.pi), isOpen_γ_Ioo (by positivity) le_rfl,
      ⟨γ (3 * Real.pi / 2), ⟨3 * Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change γ (ψ (arg (γ t))) = γ t
    rw [arg_γ ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩, hψ_p3 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
  have h2_lip : IsBiLipschitz (g⁻¹ * h) :=
    isBiLipschitz_mul (isBiLipschitz_inv hg_lip) ⟨K, hK1, hK2⟩
  have h2_fix : FixesOpen (g⁻¹ * h) := by
    refine ⟨γ '' Set.Ioo 0 δ, isOpen_γ_Ioo le_rfl (by linarith [Real.pi_pos]),
      ⟨γ (δ / 2), ⟨δ / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change g.symm (h (γ t)) = γ t
    rw [Equiv.symm_apply_eq]
    change h (γ t) = γ (ψ (arg (γ t)))
    have ht_ico : t ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_of_lt ht.1, by linarith [ht.2, Real.pi_pos]⟩
    rw [arg_γ ht_ico, hψ_p1 t ⟨le_of_lt ht.1, le_of_lt ht.2⟩, hφ_Ico t ht_ico, γ_arg]
  have hfact : g * (g⁻¹ * h) = h := by group
  rw [← hfact]
  exact lipStable_mul (lipStable_single hg_lip hg_fix) (lipStable_single h2_lip h2_fix)

/-! ### Part 7: Main Theorem (`OMA.R_mo_462318_R1.H1`) -/

private theorem mo_462318_R1_H1 : OMA.R_mo_462318_R1.H1 := by
  intro f hlip htop
  let θ : ℝ := -arg (f (γ 0))
  let R := rot θ
  let h : Equiv.Perm (Sph 1) := R * f
  have hR_lip : LipStable R := rot_lipStable θ
  have hh_lip : IsBiLipschitz h := isBiLipschitz_mul (rot_isBiLipschitz θ) hlip
  have hh_top : TopStable h := topStable_mul (topStable_of_lipStable hR_lip) htop
  have hh_fix0 : h (γ 0) = γ 0 := by
    let a := arg (f (γ 0))
    have hf0 : f (γ 0) = γ a := (γ_arg (f (γ 0))).symm
    change rot (-a) (f (γ 0)) = γ 0
    rw [hf0, rot_γ, add_neg_cancel]
  have hh_stable : LipStable h := fix0_biLip_lipStable hh_lip hh_top hh_fix0
  have hfact : R⁻¹ * h = f := by dsimp [h]; group
  rw [← hfact]
  exact lipStable_mul (lipStable_inv hR_lip) hh_stable

end MO462318H1

theorem OMA.solution : OMA.R_mo_462318_R1.H1 := MO462318H1.mo_462318_R1_H1
