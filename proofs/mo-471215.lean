import OMAStatements.S_mo_471215

open Filter Topology Matrix

namespace OMA.S_mo_471215

section twist

variable {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

theorem twist_disjoint (w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b : V) (hw : Continuous fun x => w x b)
    (x : ℕ → V) (i C : ℝ) (hi : i ≠ 0)
    (hx : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • x n) atTop (𝓝 (i • a)))
    (hc : ∀ n, w (x n) b = C) : w a b = 0 := by
  have h1 := (hw.tendsto _).comp hx
  have h2 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * C) atTop (𝓝 (0 * C)) :=
    tendsto_inv_atTop_nhds_zero_nat.mul_const C
  have h3 : ((fun x => w x b) ∘ fun n : ℕ => (n : ℝ)⁻¹ • x n) = fun n : ℕ => (n : ℝ)⁻¹ * C := by
    funext n
    simp [hc]
  rw [h3] at h1
  have h4 := tendsto_nhds_unique h1 h2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, zero_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_left hi

theorem twist_cross (w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (a b : V) (hw : Continuous fun x => w x b)
    (x y : ℕ → V) (i : ℝ) (hi : i ≠ 0)
    (hx : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • x n) atTop (𝓝 (i • a)))
    (hy : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • y n) atTop (𝓝 (i • a)))
    (hc : ∀ n, w (x n) b = -w (y n) b) : w a b = 0 := by
  have h1 := (hw.tendsto _).comp hx
  have h2 := ((hw.tendsto _).comp hy).neg
  have h3 : ((fun x => w x b) ∘ fun n : ℕ => (n : ℝ)⁻¹ • x n)
      = fun n => -((fun x => w x b) ∘ fun n : ℕ => (n : ℝ)⁻¹ • y n) n := by
    funext n
    simp [hc]
  rw [h3] at h1
  have h4 := tendsto_nhds_unique h1 h2
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h4
  have h5 : i * w a b = 0 := by linarith
  exact (mul_eq_zero.1 h5).resolve_left hi

end twist

theorem part1 (V G : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [Group G]
    [DistribMulAction G V] (w : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (h2 : ∀ y, Continuous fun x => w x y)
    (ha : ∀ x y, w x y = -w y x) (hG : ∀ (T : G) x y, w (T • x) (T • y) = w x y)
    (T : G) (a b : V)
    (h : (T • b = b ∧ ∃ (c : V) (i : ℝ), i ≠ 0 ∧
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (T ^ n • c)) atTop (𝓝 (i • a))) ∨
          (∃ i : ℝ, i ≠ 0 ∧
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • (T ^ n • b)) atTop (𝓝 (i • a)) ∧
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ((T⁻¹) ^ n • b)) atTop (𝓝 (i • a)))) :
    w a b = 0 := by
  rcases h with ⟨hb, c, i, hi, hc⟩ | ⟨i, hi, hx, hy⟩
  · refine twist_disjoint w a b (h2 b) _ i (w c b) hi hc fun n => ?_
    have hn : T ^ n • b = b := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, mul_smul, hb, ih]
    conv_lhs => rw [← hn]
    exact hG _ _ _
  · refine twist_cross w a b (h2 b) _ _ i hi hx hy fun n => ?_
    rw [← ha, ← hG (T ^ n) b, smul_smul, inv_pow, mul_inv_cancel, one_smul]

theorem geod_apply (v : Fin 2 → ℝ) (f : Hom1) : geod v f = f.1 v := rfl

theorem push_apply (A : SpecialLinearGroup (Fin 2) ℤ) (m : Cur) (f : Hom1) :
    push A m f = m (pull A f) := rfl

theorem pull_apply (A : SpecialLinearGroup (Fin 2) ℤ) (f : Hom1) (v : Fin 2 → ℝ) :
    (pull A f).1 v = f.1 ((A.1.map (Int.cast : ℤ → ℝ)) *ᵥ v) := rfl

theorem push_geod (A : SpecialLinearGroup (Fin 2) ℤ) (v : Fin 2 → ℝ) :
    push A (geod v) = geod ((A.1.map (Int.cast : ℤ → ℝ)) *ᵥ v) := rfl

theorem cur_ext {x y : Cur} (h : ∀ f, x f = y f) : x = y := DFunLike.ext _ _ h

theorem represent (φ : Cur →ₗ[ℝ] ℝ) (hφ : Continuous φ) : ∃ f : Hom1, ∀ x : Cur, φ x = x f := by
  let φ' : WeakBilin (topDualPairing ℝ Hom1) →L[ℝ] ℝ :=
    { toFun := fun x => φ x
      map_add' := fun a b => φ.map_add a b
      map_smul' := fun a b => φ.map_smul a b
      cont := hφ }
  have h := LinearMap.dualEmbedding_surjective (𝕜 := ℝ) (E := Hom1 →L[ℝ] ℝ) (F := Hom1) (topDualPairing ℝ Hom1)
  obtain ⟨f, hf⟩ := h φ'
  refine ⟨f, fun x => ?_⟩
  have := DFunLike.congr_fun hf x
  exact this.symm

/-- The transvection x + n det(v,x) v attached to an integer vector v. -/
def tv (a b n : ℤ) : SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1 - n * a * b, n * a * a; -(n * b * b), 1 + n * a * b], by
    rw [det_fin_two_of]; ring⟩

theorem tv_mulVec (a b n : ℤ) (x : Fin 2 → ℝ) :
    ((tv a b n).1.map (Int.cast : ℤ → ℝ)) *ᵥ x
      = x + ((n : ℝ) * (a * x 1 - b * x 0)) • ![(a : ℝ), (b : ℝ)] := by
  funext j
  fin_cases j <;> simp [tv, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem tendsto_twist (v x : Fin 2 → ℝ) (d : ℝ) (y : ℕ → Fin 2 → ℝ)
    (hy : ∀ n : ℕ, ∃ s : ℝ, |s| = 1 ∧ y n = x + ((n : ℝ) * (s * d)) • v) (hd : d ≠ 0) :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • geod (y n)) atTop (𝓝 (|d| • geod v)) := by
  refine (WeakBilin.tendsto_iff_forall_eval_tendsto (topDualPairing ℝ Hom1)
    ContinuousLinearMap.coe_injective).2 fun f => ?_
  change Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * f.1 (y n)) atTop (𝓝 (|d| * f.1 v))
  choose s hs hy using hy
  have h1 : ∀ n : ℕ, n ≠ 0 → (n : ℝ)⁻¹ * f.1 (y n) = f.1 (((n : ℝ)⁻¹ * s n) • x + d • v) := by
    intro n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hss : s n * s n = 1 := by
      rw [← abs_mul_abs_self, hs, one_mul]
    have h2 := f.2 ((n : ℝ)⁻¹ * s n) (y n)
    rw [abs_mul, hs, mul_one, abs_of_nonneg (by positivity)] at h2
    rw [← h2, hy n]
    congr 1
    rw [smul_add, smul_smul]
    congr 2
    field_simp
    linear_combination hss
  have h3 : Tendsto (fun n : ℕ => ((n : ℝ)⁻¹ * s n) • x + d • v) atTop (𝓝 ((0 : ℝ) • x + d • v)) := by
    refine (Tendsto.smul_const ?_ x).add_const _
    refine squeeze_zero_norm (fun n => ?_) tendsto_inv_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs, abs_mul, hs, mul_one, abs_of_nonneg (by positivity)]
  have h4 := (f.1.continuous.tendsto _).comp h3
  have h5 : f.1 ((0 : ℝ) • x + d • v) = |d| * f.1 v := by
    rw [zero_smul, zero_add]; exact f.2 d v
  rw [h5] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact (h1 n hn).symm

theorem kill (w : Cur →ₗ[ℝ] Cur →ₗ[ℝ] ℝ) (h2 : ∀ y, Continuous fun x => w x y)
    (ha : ∀ x y, w x y = -w y x) (hG : ∀ A x y, w (push A x) (push A y) = w x y)
    (a b : ℤ) (hab : ¬ (a = 0 ∧ b = 0)) (x : Fin 2 → ℝ) :
    w (geod ![(a : ℝ), (b : ℝ)]) (geod x) = 0 := by
  by_cases hd : (a : ℝ) * x 1 - b * x 0 = 0
  · -- x is fixed by the transvections
    let c : Fin 2 → ℝ := ![-(b : ℝ), (a : ℝ)]
    have hc : (a : ℝ) * c 1 - b * c 0 ≠ 0 := by
      intro h
      have h' : a * a + b * b = 0 := by
        have : (a : ℝ) * a + b * b = 0 := by simpa [c] using h
        exact_mod_cast this
      apply hab
      constructor <;> nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    refine twist_disjoint w _ _ (h2 _)
      (fun n : ℕ => geod (((tv a b n).1.map (Int.cast : ℤ → ℝ)) *ᵥ c)) _ (w (geod c) (geod x))
      (abs_ne_zero.2 hc) (tendsto_twist _ c _ _ (fun n => ⟨1, abs_one, ?_⟩) hc) fun n => ?_
    · rw [tv_mulVec]; simp
    · have h1 := hG (tv a b n) (geod c) (geod x)
      rw [push_geod, push_geod, tv_mulVec a b n x, hd, mul_zero, zero_smul, add_zero] at h1
      exact h1
  · refine twist_cross w _ _ (h2 _)
      (fun n : ℕ => geod (((tv a b n).1.map (Int.cast : ℤ → ℝ)) *ᵥ x))
      (fun n : ℕ => geod (((tv a b (-n)).1.map (Int.cast : ℤ → ℝ)) *ᵥ x)) _ (abs_ne_zero.2 hd)
      (tendsto_twist _ x _ _ (fun n => ⟨1, abs_one, ?_⟩) hd)
      (tendsto_twist _ x _ _ (fun n => ⟨-1, by simp, ?_⟩) hd) fun n => ?_
    · rw [tv_mulVec]; simp
    · rw [tv_mulVec]; congr 2; push_cast; ring
    · have h1 := hG (tv a b n) (geod x) (geod (((tv a b (-n)).1.map (Int.cast : ℤ → ℝ)) *ᵥ x))
      rw [push_geod, push_geod] at h1
      have h3 : ((tv a b n).1.map (Int.cast : ℤ → ℝ)) *ᵥ
          (((tv a b (-n)).1.map (Int.cast : ℤ → ℝ)) *ᵥ x) = x := by
        funext j
        fin_cases j <;> simp [tv, mulVec, dotProduct, Fin.sum_univ_two] <;> ring
      rw [h3] at h1
      rw [h1, ha]

theorem part2 (w : Cur →ₗ[ℝ] Cur →ₗ[ℝ] ℝ) (h1 : ∀ x, Continuous (w x))
    (h2 : ∀ y, Continuous fun x => w x y)
    (ha : ∀ x y, w x y = -w y x) (hG : ∀ A x y, w (push A x) (push A y) = w x y) : w = 0 := by
  have s1 : ∀ (a b : ℤ) (y : Cur), w (geod ![(a : ℝ), (b : ℝ)]) y = 0 := by
    intro a b y
    by_cases hab : a = 0 ∧ b = 0
    · have : geod ![(a : ℝ), (b : ℝ)] = 0 := by
        refine cur_ext fun f => ?_
        rw [geod_apply]
        have h0 := f.2 0 ![(a : ℝ), (b : ℝ)]
        have e : (0 : ℝ) • ![(a : ℝ), (b : ℝ)] = ![(a : ℝ), (b : ℝ)] := by
          rw [hab.1, hab.2]; funext j; fin_cases j <;> simp
        rw [e, abs_zero, zero_mul] at h0
        exact h0
      rw [this, map_zero, LinearMap.zero_apply]
    · obtain ⟨f, hf⟩ := represent (w (geod ![(a : ℝ), (b : ℝ)])) (h1 _)
      have hf0 : f = 0 := by
        apply Subtype.ext
        ext x
        have := kill w h2 ha hG a b hab x
        rw [hf, geod_apply] at this
        exact this
      rw [hf, hf0, map_zero]
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  obtain ⟨f, hf⟩ := represent (w.flip y) (h2 y)
  have hz : ∀ a b : ℤ, f.1 ![(a : ℝ), (b : ℝ)] = 0 := by
    intro a b
    have := hf (geod ![(a : ℝ), (b : ℝ)])
    rw [geod_apply, LinearMap.flip_apply, s1] at this
    exact this.symm
  have hq : ∀ r s : ℚ, f.1 ![(r : ℝ), (s : ℝ)] = 0 := by
    intro r s
    have h3 := f.2 ((r.den * s.den : ℕ) : ℝ) ![(r : ℝ), (s : ℝ)]
    have e : (((r.den * s.den : ℕ) : ℝ)) • ![(r : ℝ), (s : ℝ)]
        = ![((r.num * s.den : ℤ) : ℝ), ((s.num * r.den : ℤ) : ℝ)] := by
      have e1 : (r : ℝ) * r.den = r.num := by exact_mod_cast r.mul_den_eq_num
      have e2 : (s : ℝ) * s.den = s.num := by exact_mod_cast s.mul_den_eq_num
      funext j
      fin_cases j
      · simp only [Fin.zero_eta, Pi.smul_apply, cons_val_zero, smul_eq_mul]
        push_cast; rw [← e1]; ring
      · simp only [Fin.mk_one, Pi.smul_apply, cons_val_one, smul_eq_mul]
        push_cast; rw [← e2]; ring
    rw [e, hz] at h3
    have h4 : |((r.den * s.den : ℕ) : ℝ)| ≠ 0 := by
      rw [abs_ne_zero]
      exact_mod_cast Nat.mul_ne_zero r.den_nz s.den_nz
    exact (mul_eq_zero.1 h3.symm).resolve_left h4
  have hf0 : f = 0 := by
    apply Subtype.ext
    ext x
    have hd : DenseRange fun p : ℚ × ℚ => ((p.1 : ℝ), (p.2 : ℝ)) :=
      Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have hc : Continuous fun p : ℝ × ℝ => f.1 ![p.1, p.2] := by
      refine f.1.continuous.comp (continuous_pi fun j => ?_)
      fin_cases j
      · exact continuous_fst
      · exact continuous_snd
    have := hd.equalizer hc (continuous_const (y := (0 : ℝ))) (by
      funext p; exact hq p.1 p.2)
    have h5 := congrFun this (x 0, x 1)
    have e : ![x 0, x 1] = x := by funext j; fin_cases j <;> rfl
    simp only [e] at h5
    exact h5
  have := hf x
  rw [LinearMap.flip_apply, hf0, map_zero] at this
  exact this

/-- The kernel |det(u,v)| as a homogeneous function of v. -/
def ker1 (u : Fin 2 → ℝ) : Hom1 :=
  ⟨⟨fun v => |u 0 * v 1 - u 1 * v 0|, by fun_prop⟩, by
    intro t v
    change |u 0 * (t * v 1) - u 1 * (t * v 0)| = |t| * |u 0 * v 1 - u 1 * v 0|
    rw [← abs_mul]; congr 1; ring⟩

theorem ker1_cont : Continuous ker1 := by
  refine Continuous.subtype_mk ?_ _
  exact ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => |p.1 0 * p.2 1 - p.1 1 * p.2 0|
    fun_prop)

theorem ker1_smul (t : ℝ) (u : Fin 2 → ℝ) : ker1 (t • u) = |t| • ker1 u := by
  apply Subtype.ext
  ext v
  change |t * u 0 * v 1 - t * u 1 * v 0| = |t| * |u 0 * v 1 - u 1 * v 0|
  rw [← abs_mul]; congr 1; ring

noncomputable def pot (y : Cur) : Hom1 :=
  ⟨⟨fun u => y (ker1 u), (show Hom1 →L[ℝ] ℝ from y).continuous.comp ker1_cont⟩, by
    intro t v
    change y (ker1 (t • v)) = |t| * y (ker1 v)
    rw [ker1_smul]
    exact (show Hom1 →L[ℝ] ℝ from y).map_smul _ _⟩

theorem ker1_pull (A : SpecialLinearGroup (Fin 2) ℤ) (u : Fin 2 → ℝ) :
    pull A (ker1 ((A.1.map (Int.cast : ℤ → ℝ)) *ᵥ u)) = ker1 u := by
  apply Subtype.ext
  ext v
  have hdet : (A.1 0 0 : ℝ) * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
    have := A.2
    rw [det_fin_two] at this
    exact_mod_cast this
  change |((A.1.map (Int.cast : ℤ → ℝ)) *ᵥ u) 0 * ((A.1.map (Int.cast : ℤ → ℝ)) *ᵥ v) 1
    - ((A.1.map (Int.cast : ℤ → ℝ)) *ᵥ u) 1 * ((A.1.map (Int.cast : ℤ → ℝ)) *ᵥ v) 0|
    = |u 0 * v 1 - u 1 * v 0|
  congr 1
  simp only [mulVec, dotProduct, Fin.sum_univ_two, map_apply]
  linear_combination (u 0 * v 1 - u 1 * v 0) * hdet

theorem part3 : ∃ w : Cur →ₗ[ℝ] Cur →ₗ[ℝ] ℝ,
      (∀ y, Continuous fun x => w x y) ∧ (∀ A x y, w (push A x) (push A y) = w x y) ∧
      (∀ u v, w (geod u) (geod v) = |u 0 * v 1 - u 1 * v 0|) := by
  refine ⟨LinearMap.mk₂ ℝ (fun x y => x (pot y)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun x y z => ?_) (fun c x y => ?_), fun y => ?_, fun A x y => ?_, fun u v => ?_⟩
  · have : pot (y + z) = pot y + pot z := rfl
    rw [this]; exact (show Hom1 →L[ℝ] ℝ from x).map_add _ _
  · have : pot (c • y) = c • pot y := rfl
    rw [this]; exact (show Hom1 →L[ℝ] ℝ from x).map_smul _ _
  · exact WeakDual.eval_continuous (pot y)
  · change x (pull A (pot (push A y))) = x (pot y)
    congr 1
    apply Subtype.ext
    ext u
    change y (pull A (ker1 ((A.1.map (Int.cast : ℤ → ℝ)) *ᵥ u))) = y (ker1 u)
    rw [ker1_pull]
  · rfl

end OMA.S_mo_471215

open OMA.S_mo_471215 in
theorem OMA.solution : type_of% @OMA.S_mo_471215.main :=
  ⟨fun V G _ _ _ _ _ w _ h2 ha hG T a b _ h => part1 V G w h2 ha hG T a b h,
    push_geod, part2, part3⟩
