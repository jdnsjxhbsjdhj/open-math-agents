import OMAStatements.S_mo_26988

open OMA.S_mo_26988
open MvPolynomial

namespace OMA.P_mo_26988

lemma const_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t 0

lemma zero_of_const {f : ℝ → ℝ} {v t k : ℝ}
    (h : HasDerivAt f v t) (hk : ∀ x, f x = k) : v = 0 := by
  rw [show f = fun _ => k from funext hk] at h
  exact h.unique (hasDerivAt_const t k)

lemma linear_relation {u v : ℝ → ℝ} (a b A B : ℝ) (hn : a ≠ 0 ∨ b ≠ 0)
    (h : ∀ t, a * (u t - A) + b * (v t - B) = 0) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ t, eval ![u t, v t] P = 0 := by
  refine ⟨C a * (X 0 - C A) + C b * (X 1 - C B), ?_, fun t => by simpa using h t⟩
  intro hz
  rcases hn with ha | hb
  · have he := congrArg (eval (![A + 1, B] : Fin 2 → ℝ)) hz
    simp at he
    exact ha he
  · have he := congrArg (eval (![A, B + 1] : Fin 2 → ℝ)) hz
    simp at he
    exact hb he

lemma circle_relation {u v x y : ℝ → ℝ} (A B a b c d : ℝ)
    (hu : ∀ t, u t = A + a * x t + b * y t)
    (hv : ∀ t, v t = B + c * x t + d * y t)
    (hs : ∀ t, x t ^ 2 + y t ^ 2 = 1) :
    ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ ∀ t, eval ![u t, v t] P = 0 := by
  by_cases h : a * d - b * c = 0
  · by_cases ha : a ≠ 0
    · exact linear_relation (-c) a A B (Or.inr ha) fun t => by
        rw [hu, hv]; linear_combination y t * h
    by_cases hb : b ≠ 0
    · exact linear_relation (-d) b A B (Or.inr hb) fun t => by
        rw [hu, hv]; linear_combination -x t * h
    exact linear_relation 1 0 A B (Or.inl one_ne_zero) fun t => by
      simp [hu, not_ne_iff.mp ha, not_ne_iff.mp hb]
  let U : MvPolynomial (Fin 2) ℝ := X 0 - C A
  let V : MvPolynomial (Fin 2) ℝ := X 1 - C B
  refine ⟨(C d * U - C b * V)^2 + (C a * V - C c * U)^2 - C ((a*d-b*c)^2), ?_, ?_⟩
  · intro hz
    have he := congrArg (eval (![A, B] : Fin 2 → ℝ)) hz
    simpa [U, V, h] using he
  · intro t
    simp [U, V, hu, hv]
    linear_combination (a*d-b*c)^2 * hs t

lemma sphere_diff (c : Vec3) (R : ℝ) (p w : Vec3) :
    fderiv ℝ (sphereFunc c R) p w = 2 * inner ℝ (p-c) w := by
  have h := ((hasFDerivAt_id p).sub (hasFDerivAt_const c p)).norm_sq.sub
    (hasFDerivAt_const (R^2) p)
  change HasFDerivAt (sphereFunc c R) _ p at h
  rw [h.fderiv]
  simp [innerSL_apply_apply, inner_sub_left]

lemma plane (n : Vec3) (d : ℝ) (hn : ‖n‖ = 1) :
    IsRegularSurface (planeFunc n d) ∧ AllGeodesicsAlgebraic (planeFunc n d) := by
  have hd (p w : Vec3) : fderiv ℝ (planeFunc n d) p w = inner ℝ n w := by
    have h := (innerSL ℝ n).hasFDerivAt.sub (hasFDerivAt_const d p)
    change HasFDerivAt (planeFunc n d) _ p at h
    rw [h.fderiv]
    simp [innerSL_apply_apply]
  refine ⟨fun p _ h => ?_, ?_⟩
  · have hh := hd p n
    simp [h, real_inner_self_eq_norm_sq, hn] at hh
  rintro γ ⟨on, v, acc, hv, ha, -, normal⟩ a b
  have tangent (t : ℝ) : inner ℝ n (v t) = 0 :=
    zero_of_const ((innerSL ℝ n).hasFDerivAt.comp_hasDerivAt t (hv t))
      (fun x => sub_eq_zero.mp (on x))
  have az (t : ℝ) : acc t = 0 := by
    apply (@inner_self_eq_zero ℝ _ _ _ _).mp
    apply normal t
    rw [hd]
    exact zero_of_const ((innerSL ℝ n).hasFDerivAt.comp_hasDerivAt t (ha t)) tangent
  have vc (t : ℝ) := const_of_zero (fun s => az s ▸ ha s) t
  have line (t : ℝ) : γ t = γ 0 + t • v 0 := by
    have hh := const_of_zero (f := fun s => γ s - s • v 0) (fun s => by
      have h : HasDerivAt (fun q => γ q - q • v 0) (v s - (1 : ℝ) • v 0) s :=
        (hv s).sub ((hasDerivAt_id s).smul_const (v 0))
      simpa [vc s] using h) t
    simpa [sub_eq_iff_eq_add] using hh
  by_cases hb : inner ℝ a (v 0) = 0
  · exact linear_relation 1 0 (inner ℝ a (γ 0)) 0 (Or.inl one_ne_zero) fun t => by
      simp [line t, inner_add_right, real_inner_smul_right, hb]
  exact linear_relation (-inner ℝ b (v 0)) (inner ℝ a (v 0))
    (inner ℝ a (γ 0)) (inner ℝ b (γ 0)) (Or.inr hb) fun t => by
      simp only [line t, inner_add_right, real_inner_smul_right]
      ring

lemma cos_deriv (k t : ℝ) :
    HasDerivAt (fun s => Real.cos (k*s)) (-Real.sin (k*t)*k) t :=
  (hasDerivAt_const_mul k).cos

lemma sin_deriv (k t : ℝ) :
    HasDerivAt (fun s => Real.sin (k*s)) (Real.cos (k*t)*k) t :=
  (hasDerivAt_const_mul k).sin

lemma oscillator {x v : ℝ → ℝ} {k : ℝ} (hk : k ≠ 0)
    (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-(k^2) * x t) t) (t : ℝ) :
    x t = x 0 * Real.cos (k*t) + (v 0 / k) * Real.sin (k*t) := by
  have hc := const_of_zero (f := fun s => x s * Real.cos (k*s) - v s / k * Real.sin (k*s))
    (fun s => by
      have hd : HasDerivAt (fun q => x q * Real.cos (k*q) - v q / k * Real.sin (k*q)) _ s :=
        ((hx s).mul (cos_deriv k s)).sub (((hv s).div_const k).mul (sin_deriv k s))
      have hz : v s * Real.cos (k*s) + x s * (-Real.sin (k*s)*k) -
          (-(k^2) * x s / k * Real.sin (k*s) + v s / k * (Real.cos (k*s)*k)) = 0 := by
        field_simp <;> ring
      rw [← hz]
      exact hd) t
  have hs := const_of_zero (f := fun s => x s * Real.sin (k*s) + v s / k * Real.cos (k*s))
    (fun s => by
      have hd : HasDerivAt (fun q => x q * Real.sin (k*q) + v q / k * Real.cos (k*q)) _ s :=
        ((hx s).mul (sin_deriv k s)).add (((hv s).div_const k).mul (cos_deriv k s))
      have hz : v s * Real.sin (k*s) + x s * (Real.cos (k*s)*k) +
          (-(k^2) * x s / k * Real.cos (k*s) + v s / k * (-Real.sin (k*s)*k)) = 0 := by
        field_simp <;> ring
      rw [← hz]
      exact hd) t
  simp at hc hs
  linear_combination Real.cos (k*t) * hc + Real.sin (k*t) * hs -
    x t * Real.sin_sq_add_cos_sq (k*t)

lemma sphere (c : Vec3) (R : ℝ) (hr : R > 0) :
    IsRegularSurface (sphereFunc c R) ∧ AllGeodesicsAlgebraic (sphereFunc c R) := by
  refine ⟨fun p hp h => ?_, ?_⟩
  · have hh := sphere_diff c R p (p-c)
    simp [h, real_inner_self_eq_norm_sq] at hh
    unfold sphereFunc at hp
    rw [hh, norm_zero] at hp
    nlinarith
  rintro γ ⟨on, v, acc, hv, ha, speed, normal⟩ a b
  let x : ℝ → Vec3 := fun t => γ t - c
  have hx (t : ℝ) : HasDerivAt x (v t) t := (hv t).sub_const c
  have radius (t : ℝ) : inner ℝ (x t) (x t) = R^2 := by
    exact (real_inner_self_eq_norm_sq _).trans (sub_eq_zero.mp (on t))
  have tangent (t : ℝ) : inner ℝ (x t) (v t) = 0 := by
    have h := zero_of_const ((hx t).inner ℝ (hx t)) radius
    rwa [real_inner_comm (x t) (v t), add_self_eq_zero] at h
  let k := R⁻¹
  have radial (t : ℝ) : acc t = -(k^2) • x t := by
    have hh := zero_of_const ((hx t).inner ℝ (ha t)) tangent
    rw [real_inner_self_eq_norm_sq, speed t, one_pow] at hh
    let w := acc t + k^2 • x t
    have hw : inner ℝ (x t) w = 0 := by
      simp only [w, inner_add_right, real_inner_smul_right, radius]
      have hkR : k^2 * R^2 = 1 := by dsimp [k]; field_simp
      rw [hkR]
      linarith
    have hn := normal t w (by rw [sphere_diff]; change 2 * inner ℝ (x t) w = 0; rw [hw, mul_zero])
    have wz : w = 0 := inner_self_eq_zero.mp (by
      change inner ℝ (acc t + k^2 • x t) w = 0
      rw [inner_add_left, real_inner_smul_left, hw, hn, mul_zero, add_zero])
    simpa [w, eq_neg_iff_add_eq_zero, neg_smul] using wz
  have project (z : Vec3) (t : ℝ) :
      inner ℝ z (γ t) = inner ℝ z c + inner ℝ z (x 0) * Real.cos (k*t) +
        (inner ℝ z (v 0) / k) * Real.sin (k*t) := by
    have h (s : ℝ) : HasDerivAt (fun u => inner ℝ z (x u)) (inner ℝ z (v s)) s :=
      (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt s (hx s)
    have hh (s : ℝ) : HasDerivAt (fun u => inner ℝ z (v u)) (-(k^2) * inner ℝ z (x s)) s := by
      rw [← real_inner_smul_right, ← radial]
      exact (innerSL ℝ z).hasFDerivAt.comp_hasDerivAt s (ha s)
    have h₀ := oscillator (inv_ne_zero hr.ne') h hh t
    have he : γ t = c + x t := by simp [x]
    conv_lhs => rw [he, inner_add_right, h₀]
    ring
  exact circle_relation _ _ _ _ _ _ (project a) (project b) fun t => Real.cos_sq_add_sin_sq _

lemma finite_fibers {γ : ℝ → Vec3} (hγ : IsAlgebraicCurve γ) (a b : Vec3) :
    ¬ Set.Infinite {u : ℝ | Set.Infinite {v : ℝ | ∃ t : ℝ, inner ℝ a (γ t) = u ∧ inner ℝ b (γ t) = v}} := by
  obtain ⟨P, hp, he⟩ := hγ a b
  intro hi
  let Q := finSuccEquiv ℝ 1 (rename (Equiv.swap (0 : Fin 2) 1) P)
  have hq (u : ℝ) (hu : u ∈ {u : ℝ | Set.Infinite {v : ℝ | ∃ t : ℝ,
      inner ℝ a (γ t) = u ∧ inner ℝ b (γ t) = v}}) :
      Polynomial.map (eval (fun _ => u)) Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply hu.mono
    rintro v ⟨t, ht, hs⟩
    change Polynomial.eval v (Polynomial.map (eval (fun _ => u)) Q) = 0
    rw [← eval_eq_eval_mv_eval']
    change eval (Fin.cons v (fun _ : Fin 1 => u)) (rename (Equiv.swap (0 : Fin 2) 1) P) = 0
    rw [eval_rename]
    have harg : (Fin.cons v (fun _ : Fin 1 => u)) ∘ Equiv.swap (0 : Fin 2) 1 =
        ![inner ℝ a (γ t), inner ℝ b (γ t)] := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def, ht, hs]
    rw [harg]
    exact he t
  have hz : Q = 0 := by
    apply Polynomial.ext
    intro i
    rw [Polynomial.coeff_zero]
    apply MvPolynomial.funext_set (fun _ : Fin 1 => {u : ℝ | Set.Infinite {v : ℝ | ∃ t : ℝ,
      inner ℝ a (γ t) = u ∧ inner ℝ b (γ t) = v}}) (fun _ => hi)
    intro s hs
    rw [map_zero]
    have hss : (fun _ : Fin 1 => s 0) = s := funext fun j => by fin_cases j; rfl
    simpa [Polynomial.coeff_map, hss] using congrArg (fun p : Polynomial ℝ => p.coeff i)
      (hq (s 0) (hs 0 (Set.mem_univ _)))
  apply hp
  apply (renameEquiv ℝ (Equiv.swap (0 : Fin 2) 1)).injective
  change rename (Equiv.swap (0 : Fin 2) 1) P = rename (Equiv.swap (0 : Fin 2) 1) 0
  rw [map_zero]
  exact (MvPolynomial.finSuccEquiv ℝ 1).injective (hz.trans (map_zero _).symm)

lemma helix {γ : ℝ → Vec3} (ha : IsAlgebraicCurve γ) : ¬ IsHelix γ := by
  rintro ⟨p, e, j, z, r, ω, c, he, -, hz, hej, hez, hjz, hr, hw, hc, h⟩
  have hx (t : ℝ) : inner ℝ e (γ t) = inner ℝ e p + r * Real.cos (ω*t) := by
    simp [h t, inner_add_right, real_inner_smul_right, hej, hez, real_inner_self_eq_norm_sq, he]
  have hy (t : ℝ) : inner ℝ z (γ t) = inner ℝ z p + c*t := by
    simp [h t, inner_add_right, real_inner_smul_right, show inner ℝ z e = 0 from (real_inner_comm e z).trans hez,
      show inner ℝ z j = 0 from (real_inner_comm j z).trans hjz, real_inner_self_eq_norm_sq, hz]
  apply finite_fibers ha e z
  apply ((Set.Ioo_infinite (show (-1 : ℝ) < 1 by norm_num)).image
    (f := fun s => inner ℝ e p + r*s) (fun _ _ _ _ h => by nlinarith)).mono
  rintro _ ⟨s, hs, rfl⟩
  let τ (n : ℤ) := (Real.arccos s + n * (2 * Real.pi)) / ω
  apply (Set.infinite_range_of_injective (f := fun n : ℤ => inner ℝ z p + c * τ n) ?_).mono
  · rintro _ ⟨n, rfl⟩
    refine ⟨τ n, ?_, hy _⟩
    rw [hx, show ω * τ n = Real.arccos s + n * (2 * Real.pi) by dsimp [τ]; field_simp,
      Real.cos_add_int_mul_two_pi, Real.cos_arccos hs.1.le hs.2.le]
  · intro m n hh
    have ht : τ m = τ n := (mul_right_inj' hc).mp (add_left_cancel hh)
    have hmn := (div_left_inj' hw).mp ht
    have hp : 2 * Real.pi ≠ 0 := by positivity
    exact_mod_cast (mul_left_inj' hp).mp (add_left_cancel hmn)

lemma cyl_diff (R : ℝ) (p w : Vec3) :
    fderiv ℝ (cylinderFunc R) p w = 2 * p 0 * w 0 + 2 * p 1 * w 1 := by
  let L (i : Fin 3) : Vec3 →L[ℝ] ℝ := PiLp.proj _ _ i
  have h := (((L 0).hasFDerivAt.pow 2).add ((L 1).hasFDerivAt.pow 2)).sub
    (hasFDerivAt_const (R^2) p)
  change HasFDerivAt (cylinderFunc R) _ p at h
  rw [h.fderiv]
  simp [L]

lemma cylinder (R : ℝ) (hr : R > 0) :
    IsRegularSurface (cylinderFunc R) ∧ ¬ AllGeodesicsAlgebraic (cylinderFunc R) := by
  refine ⟨fun p hp h => ?_, ?_⟩
  · have hh := cyl_diff R p p
    rw [h, ContinuousLinearMap.zero_apply] at hh
    unfold cylinderFunc at hp
    nlinarith
  intro h
  let e (i : Fin 3) : Vec3 := EuclideanSpace.single i 1
  let k := (3/5 : ℝ) / R
  let c : ℝ := 4/5
  let γ (t : ℝ) := (R * Real.cos (k*t)) • e 0 + (R * Real.sin (k*t)) • e 1 + (c*t) • e 2
  apply helix (γ := γ) (h γ ?_)
  · refine ⟨0, e 0, e 1, e 2, R, k, c, ?_, ?_, ?_, ?_, ?_, ?_, hr, by positivity, by norm_num [c], ?_⟩
    all_goals try simp [e, EuclideanSpace.inner_single_left, PiLp.single_apply]
    intro t
    simp [γ, e]
  let v (t : ℝ) := (R * (-Real.sin (k*t)*k)) • e 0 + (R * (Real.cos (k*t)*k)) • e 1 + c • e 2
  let acc (t : ℝ) := (R * (-(Real.cos (k*t)*k)*k)) • e 0 +
    (R * ((-Real.sin (k*t)*k)*k)) • e 1
  refine ⟨?_, v, acc, ?_, ?_, ?_, ?_⟩
  · intro t
    simp [cylinderFunc, γ, e, PiLp.single_apply]
    linear_combination R^2 * Real.cos_sq_add_sin_sq (k*t)
  · intro t
    exact (((cos_deriv k t).const_mul R).smul_const _).add
      (((sin_deriv k t).const_mul R).smul_const _) |>.add
        ((hasDerivAt_const_mul c).smul_const _)
  · intro t
    have hd : HasDerivAt v (acc t + 0) t :=
      (((((sin_deriv k t).neg.mul_const k).const_mul R).smul_const (e 0)).add
      ((((cos_deriv k t).mul_const k).const_mul R).smul_const (e 1))).add
      (hasDerivAt_const t (c • e 2))
    simpa only [add_zero] using hd
  · intro t
    have hk : R*k = 3/5 := by dsimp [k]; field_simp
    have hsq : ‖v t‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three, v, e, PiLp.single_apply, Real.norm_eq_abs, sq_abs, c]
      linear_combination (3/5 : ℝ)^2 * Real.cos_sq_add_sin_sq (k*t) +
        (R*k+3/5) * (Real.cos (k*t)^2 + Real.sin (k*t)^2) * hk
    nlinarith [norm_nonneg (v t)]
  · intro t w hw
    rw [cyl_diff] at hw
    simp [γ, e, PiLp.single_apply] at hw
    simp [acc, PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply, e, PiLp.single_apply]
    linear_combination -(k^2/2) * hw

end OMA.P_mo_26988

open OMA.P_mo_26988

theorem OMA.solution : type_of% @OMA.S_mo_26988.main := by
  exact ⟨plane, sphere, fun _ hf γ hg => finite_fibers (hf γ hg),
    fun _ hf γ hg => helix (hf γ hg), cylinder⟩
