import OMAReductions.R_mo_283568_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1

open OMA.S_mo_283568 MeasureTheory Filter Topology
open scoped ContDiff

/-- Finite spherical harmonic decomposition of polynomial restrictions. -/
def H1 : Prop :=
  ∀ P : MvPolynomial (Fin 3) ℝ, ∃ d : ℕ, ∃ u : ℕ → S2 → ℝ,
    (∀ l < d, ((∃ P : MvPolynomial (Fin 3) ℝ, u l = fun x : S2 =>
      MvPolynomial.eval (fun k => (x : E3) k) P) ∧
      ∀ x : S2, sphereLaplacian (u l) x = -((l : ℝ) * ((l : ℝ) + 1)) * u l x)) ∧
    (∀ x : S2, MvPolynomial.eval (fun k => (x : E3) k) P = ∑ l ∈ Finset.range d, u l x)

/-- Uniform growth of the first two derivatives of one spherical harmonic. -/
def H2 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (l : ℕ) (u : S2 → ℝ), ((∃ P : MvPolynomial (Fin 3) ℝ, u = fun x : S2 =>
      MvPolynomial.eval (fun k => (x : E3) k) P) ∧
      ∀ x : S2, sphereLaplacian u x = -((l : ℝ) * ((l : ℝ) + 1)) * u x) →
    ∀ x : S2,
      let g := radialExtend u
      let M := K * ((l : ℝ) + 1)^3 * Real.sqrt (∫ p : S2, (u p)^2 ∂((volume : Measure E3).toSphere))
      ‖g x‖ ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M

/-- Transfer of unit sphere jet bounds to an annulus for homogeneous functions. -/
def H3 : Prop :=
  ∀ (g : E3 → ℝ) (M : ℝ),
    ContDiffOn ℝ 2 g {0}ᶜ →
    (∀ (c : ℝ), 0 < c → ∀ y : E3, g (c • y) = g y) →
    (∀ x : S2, ‖g x‖ ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M) →
    ∀ y : E3, 1 / 4 < ‖y‖ → ‖y‖ < 4 →
      let B := 16 * max M 0
      ‖g y‖ ≤ B ∧ ‖fderiv ℝ g y‖ ≤ B ∧ ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ B

/-- Polynomial eigenfunctions with different eigenvalues are orthogonal. -/
def H4 : Prop :=
  ∀ (i j : ℕ) (u v : S2 → ℝ), i ≠ j →
    (∃ P : MvPolynomial (Fin 3) ℝ, u = fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P) →
    (∃ P : MvPolynomial (Fin 3) ℝ, v = fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P) →
    (∀ x : S2, sphereLaplacian u x = -((i : ℝ) * ((i : ℝ) + 1)) * u x) →
    (∀ x : S2, sphereLaplacian v x = -((j : ℝ) * ((j : ℝ) + 1)) * v x) →
    (∫ x : S2, u x * v x ∂((volume : Measure E3).toSphere)) = 0

section Helpers

private lemma eval_smooth {s : Set E3} {v : Fin 3 → E3 → ℝ}
    (hv : ∀ k, ContDiffOn ℝ 2 (v k) s) (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ 2 (fun y => MvPolynomial.eval (fun k => v k y) P) s := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiffOn_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p n hp => simpa using hp.mul (hv n)

private lemma radial_smooth (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ 2 (radialExtend ((fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P))) {0}ᶜ := by
  have h : ContDiffOn ℝ 2 (fun y : E3 =>
      MvPolynomial.eval (fun k => ‖y‖⁻¹ * y k) P) {0}ᶜ := by
    refine eval_smooth (fun k => ?_) P
    refine ContDiffOn.mul (ContDiffOn.inv ?_ ?_)
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
    · exact fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt
    · exact fun y hy => norm_ne_zero_iff.mpr hy
  refine h.congr fun y hy => ?_
  unfold radialExtend
  rw [dif_neg (show ¬ y = 0 from hy)]
  simp

private lemma radial_homogeneous (u : S2 → ℝ) (c : ℝ) (hc : 0 < c) (y : E3) :
    radialExtend u (c • y) = radialExtend u y := by
  by_cases hy : y = 0
  · rw [hy, smul_zero]
  have hcy : c • y ≠ 0 := smul_ne_zero hc.ne' hy
  unfold radialExtend
  rw [dif_neg hcy, dif_neg hy]
  congr 1
  apply Subtype.ext
  change ‖c • y‖⁻¹ • (c • y) = ‖y‖⁻¹ • y
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  have := norm_ne_zero_iff.mpr hy
  field_simp

private lemma radial_sum {u : ℕ → S2 → ℝ} {d : ℕ} {f : S2 → ℝ}
    (h : ∀ x, f x = ∑ l ∈ Finset.range d, u l x) :
    radialExtend f = fun y => ∑ l ∈ Finset.range d, radialExtend (u l) y := by
  funext y
  by_cases hy : y = 0
  · simp [radialExtend, hy]
  · simp only [radialExtend, dif_neg hy]
    exact h _

private lemma inverse_square_sum (d : ℕ) :
    (∑ l ∈ Finset.range d, (((l : ℝ) + 1)^2)⁻¹) ≤ 2 := by
  have htel : ∀ n : ℕ,
      (∑ l ∈ Finset.range n, (((l : ℝ) + 1)^2)⁻¹) ≤ 2 - 2 * ((n : ℝ) + 1)⁻¹ := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.cast_succ]
      let a : ℝ := (n : ℝ) + 1
      have ha : 0 < a := by dsimp [a]; positivity
      have ha₁ : 0 < a + 1 := by linarith
      have hn : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hstep : (a^2)⁻¹ ≤ 2 * a⁻¹ - 2 * (a + 1)⁻¹ := by
        calc
          (a^2)⁻¹ = 1 / a^2 := (one_div _).symm
          _ ≤ 2 / (a * (a + 1)) := by
            apply (div_le_div_iff₀ (sq_pos_of_pos ha) (mul_pos ha ha₁)).2
            nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hn)]
          _ = 2 * a⁻¹ - 2 * (a + 1)⁻¹ := by
            field_simp [ha.ne', ha₁.ne'] <;> ring
      change _ + (a^2)⁻¹ ≤ 2 - 2 * (a + 1)⁻¹
      dsimp [a] at hstep
      linarith
  exact (htel d).trans (sub_le_self _ (by positivity))

private lemma sphereEnergy_nonneg (u : S2 → ℝ) : 0 ≤ (∫ x : S2, (u x)^2 ∂((volume : Measure E3).toSphere)) :=
  integral_nonneg fun _ => sq_nonneg _

private lemma mode_sum_bound {C K : ℝ} (hK : 0 ≤ K) {d : ℕ} (u : ℕ → S2 → ℝ)
    (hE : (∑ l ∈ Finset.range d, ((l : ℝ) + 1)^8 * (∫ x : S2, (u l x)^2 ∂((volume : Measure E3).toSphere))) ≤ 256 * C) :
    (∑ l ∈ Finset.range d, K * ((l : ℝ) + 1)^3 * Real.sqrt ((∫ x : S2, (u l x)^2 ∂((volume : Measure E3).toSphere)))) ≤
      K * Real.sqrt (512 * max C 0) := by
  let e (l : ℕ) := ((l : ℝ) + 1)^3 * Real.sqrt ((∫ x : S2, (u l x)^2 ∂((volume : Measure E3).toSphere)))
  have he (l : ℕ) : 0 ≤ e l := by dsimp [e]; positivity
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range d)
    (r := e) (f := fun l => (((l : ℝ) + 1)^2)⁻¹)
    (g := fun l => ((l : ℝ) + 1)^8 * (∫ x : S2, (u l x)^2 ∂((volume : Measure E3).toSphere)))
    (fun _ _ => by positivity)
    (fun l _ => mul_nonneg (by positivity) (sphereEnergy_nonneg (u l))) (by
      intro l _
      have hl : (l : ℝ) + 1 ≠ 0 := by positivity
      dsimp [e]
      rw [mul_pow, Real.sq_sqrt (sphereEnergy_nonneg (u l))]
      apply le_of_eq
      field_simp [hl])
  have hsq : (∑ l ∈ Finset.range d, e l)^2 ≤ 512 * max C 0 := by
    refine hcs.trans ?_
    calc
      _ ≤ 2 * (256 * max C 0) :=
        mul_le_mul (inverse_square_sum d)
          (hE.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
          (Finset.sum_nonneg fun l _ => mul_nonneg (by positivity) (sphereEnergy_nonneg (u l)))
          (by norm_num)
      _ = _ := by ring
  have hsum : (∑ l ∈ Finset.range d, e l) ≤ Real.sqrt (512 * max C 0) := by
    exact Real.le_sqrt_of_sq_le hsq
  simpa only [Finset.mul_sum, e, mul_assoc] using mul_le_mul_of_nonneg_left hsum hK

private lemma sum_deriv {d : ℕ} {g : ℕ → E3 → ℝ}
    (hg : ∀ l < d, ContDiffOn ℝ 2 (g l) {0}ᶜ) {x : E3} (hx : x ≠ 0) :
    fderiv ℝ (fun y => ∑ l ∈ Finset.range d, g l y) x =
        ∑ l ∈ Finset.range d, fderiv ℝ (g l) x ∧
    fderiv ℝ (fderiv ℝ (fun y => ∑ l ∈ Finset.range d, g l y)) x =
        ∑ l ∈ Finset.range d, fderiv ℝ (fderiv ℝ (g l)) x := by
  have hopen : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hfirst : ∀ y : E3, y ≠ 0 →
      fderiv ℝ (fun z => ∑ l ∈ Finset.range d, g l z) y =
        ∑ l ∈ Finset.range d, fderiv ℝ (g l) y := by
    intro y hy
    exact fderiv_fun_sum fun l hl =>
      ((hg l (Finset.mem_range.mp hl)).contDiffAt (hopen.mem_nhds hy)).differentiableAt
        (by norm_num)
  refine ⟨hfirst x hx, ?_⟩
  rw [Filter.EventuallyEq.fderiv_eq
    (Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => hfirst y hy)]
  exact fderiv_fun_sum fun l hl =>
    (((hg l (Finset.mem_range.mp hl)).fderiv_of_isOpen (m := 1) hopen
      (by norm_num)).contDiffAt (hopen.mem_nhds hx)).differentiableAt (by norm_num)

private lemma unit_ne_zero (x : S2) : (x : E3) ≠ 0 := by
  have hnorm : ‖(x : E3)‖ = 1 := by simpa using x.property
  intro h
  simp [h] at hnorm

private lemma lap_eq_second {g : E3 → ℝ} {x : E3}
    (hg : DifferentiableAt ℝ (fderiv ℝ g) x) (i : Fin 3) :
    partialDeriv3 (partialDeriv3 g i) i x =
      fderiv ℝ (fderiv ℝ g) x (basisVec3 i) (basisVec3 i) := by
  have h := hg.hasFDerivAt.clm_apply (hasFDerivAt_const (basisVec3 i) x)
  change (fderiv ℝ (fun y => fderiv ℝ g y (basisVec3 i)) x) (basisVec3 i) = _
  simpa using congrArg (fun L : E3 →L[ℝ] ℝ => L (basisVec3 i)) h.fderiv

private lemma lap_of_linear_modes {d : ℕ} (u : ℕ → S2 → ℝ)
    (hu : ∀ l < d, ((∃ P : MvPolynomial (Fin 3) ℝ, (u l) = fun x : S2 =>
      MvPolynomial.eval (fun k => (x : E3) k) P) ∧
      ∀ x : S2, sphereLaplacian (u l) x = -((l : ℝ) * ((l : ℝ) + 1)) * (u l) x)) (c : ℕ → ℝ) :
    sphereLaplacian (fun x => ∑ l ∈ Finset.range d, c l * u l x) =
      fun x => ∑ l ∈ Finset.range d, (c l * (-((l : ℝ) * ((l : ℝ) + 1)))) * u l x := by
  let v : ℕ → S2 → ℝ := fun l y => c l * u l y
  have hv (l : ℕ) : radialExtend (v l) = c l • radialExtend (u l) := by
    funext y
    by_cases hy : y = 0 <;> simp [radialExtend, hy, v]
  have huC : ∀ l < d, ContDiffOn ℝ 2 (radialExtend (u l)) {0}ᶜ := by
    intro l hl
    obtain ⟨P, hP⟩ := (hu l hl).1
    rw [hP]
    exact radial_smooth P
  have hvC : ∀ l < d, ContDiffOn ℝ 2 (radialExtend (v l)) {0}ᶜ := by
    intro l hl
    rw [hv]
    exact (huC l hl).const_smul (c l)
  have hsum : radialExtend (fun x => ∑ l ∈ Finset.range d, v l x) =
      fun y => ∑ l ∈ Finset.range d, radialExtend (v l) y :=
    radial_sum fun _ => rfl
  have hopen : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hd {g : E3 → ℝ} (hg : ContDiffOn ℝ 2 g {0}ᶜ) (x : S2) :
      DifferentiableAt ℝ (fderiv ℝ g) (x : E3) :=
    ((hg.fderiv_of_isOpen (m := 1) hopen (by norm_num)).contDiffAt
      (hopen.mem_nhds (unit_ne_zero x))).differentiableAt (by norm_num)
  funext x
  change sphereLaplacian (fun y => ∑ l ∈ Finset.range d, v l y) x = _
  have hradC : ContDiffOn ℝ 2 (radialExtend (fun y => ∑ l ∈ Finset.range d, v l y)) {0}ᶜ := by
    rw [hsum]
    exact ContDiffOn.sum (fun l hl => hvC l (Finset.mem_range.mp hl))
  unfold sphereLaplacian
  simp_rw [lap_eq_second (hd hradC x)]
  rw [hsum, (sum_deriv hvC (unit_ne_zero x)).2]
  simp only [sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l hl
  have hl' := Finset.mem_range.mp hl
  have hpartial (a : ℝ) (g : E3 → ℝ) (i : Fin 3) :
      partialDeriv3 (a • g) i = a • partialDeriv3 g i := by
    funext y
    change fderiv ℝ (a • g) y (basisVec3 i) = _
    rw [fderiv_const_smul_field (𝕜 := ℝ)]
    rfl
  simp_rw [← lap_eq_second (hd (hvC l hl') x), hv, hpartial, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  rw [← sphereLaplacian, (hu l hl').2 x]
  simp [mul_assoc]

private lemma mode_continuous {l : ℕ} {u : S2 → ℝ} (h : ((∃ P : MvPolynomial (Fin 3) ℝ, u = fun x : S2 =>
      MvPolynomial.eval (fun k => (x : E3) k) P) ∧
      ∀ x : S2, sphereLaplacian u x = -((l : ℝ) * ((l : ℝ) + 1)) * u x)) : Continuous u := by
  obtain ⟨P, rfl⟩ := h.1
  clear h
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    have hi : Continuous (fun x : S2 => (x : E3) i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtype_val
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul hi

private lemma energy_sum {d : ℕ} (u : ℕ → S2 → ℝ)
    (hu : ∀ l < d, ((∃ P : MvPolynomial (Fin 3) ℝ, (u l) = fun x : S2 =>
      MvPolynomial.eval (fun k => (x : E3) k) P) ∧
      ∀ x : S2, sphereLaplacian (u l) x = -((l : ℝ) * ((l : ℝ) + 1)) * (u l) x))
    (horth : ∀ i < d, ∀ j < d, i ≠ j → (∫ x, u i x * u j x ∂((volume : Measure E3).toSphere)) = 0)
    (c : ℕ → ℝ) :
    (∫ x, (∑ l ∈ Finset.range d, c l * u l x)^2 ∂((volume : Measure E3).toSphere)) =
      ∑ l ∈ Finset.range d, (c l)^2 * (∫ x : S2, (u l x)^2 ∂((volume : Measure E3).toSphere)) := by
  let F : ℕ → S2 → ℝ := fun l x => c l * u l x
  have hF (l : ℕ) (hl : l ∈ Finset.range d) : Continuous (F l) :=
    continuous_const.mul (mode_continuous (hu l (Finset.mem_range.mp hl)))
  have hFint (i j : ℕ) (hi : i ∈ Finset.range d) (hj : j ∈ Finset.range d) :
      Integrable (fun x => F i x * F j x) ((volume : Measure E3).toSphere) :=
    ((hF i hi).mul (hF j hj)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, (∑ l ∈ Finset.range d, F l x)^2 ∂((volume : Measure E3).toSphere)) = _
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun i hi => integrable_finsetSum _ fun j hj => hFint j i hj hi)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_finsetSum _ (fun j hj => hFint j i hj hi), Finset.sum_eq_single i]
  · simp only [F, pow_two]
    rw [← integral_const_mul]
    congr 1
    funext x
    ring
  · intro j hj hji
    change (∫ x, (c j * u j x) * (c i * u i x) ∂((volume : Measure E3).toSphere)) = 0
    have hfun : (fun x => (c j * u j x) * (c i * u i x)) =
        fun x => (c i * c j) * (u i x * u j x) := funext fun _ => by ring
    rw [hfun, integral_const_mul,
      horth i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hji.symm, mul_zero]
  · exact fun h => (h hi).elim

private lemma frequency_weight (l : ℕ) :
    ((l : ℝ) + 1)^8 ≤ 256 * (1 + ((-((l : ℝ) * ((l : ℝ) + 1))))^2 + ((-((l : ℝ) * ((l : ℝ) + 1))))^4) := by
  cases l with
  | zero => norm_num
  | succ n =>
    have hn : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    let a : ℝ := ((n + 1 : ℕ) : ℝ)
    change (a + 1)^8 ≤ 256 * (1 + (-(a * (a + 1)))^2 + (-(a * (a + 1)))^4)
    have h : (a + 1)^2 ≤ 2 * (a * (a + 1)) := by
      nlinarith [mul_nonneg (show 0 ≤ a + 1 by linarith) (sub_nonneg.mpr hn)]
    calc
      _ = ((a + 1)^2)^4 := by ring
      _ ≤ (2 * (a * (a + 1)))^4 := by gcongr
      _ = 16 * (-(a * (a + 1)))^4 := by ring
      _ ≤ _ := by nlinarith [sq_nonneg (-(a * (a + 1))), pow_nonneg (show 0 ≤ a * (a + 1) by positivity) 4]

private lemma mode_h4_weight {f : S2 → ℝ} {d : ℕ} (u : ℕ → S2 → ℝ)
    (hu : ∀ l < d, ((∃ P : MvPolynomial (Fin 3) ℝ, (u l) = fun x : S2 =>
      MvPolynomial.eval (fun k => (x : E3) k) P) ∧
      ∀ x : S2, sphereLaplacian (u l) x = -((l : ℝ) * ((l : ℝ) + 1)) * (u l) x))
    (horth : ∀ i < d, ∀ j < d, i ≠ j → (∫ x, u i x * u j x ∂((volume : Measure E3).toSphere)) = 0)
    (hf : ∀ x, f x = ∑ l ∈ Finset.range d, u l x) :
    (∑ l ∈ Finset.range d, ((l : ℝ) + 1)^8 * (∫ x : S2, (u l x)^2 ∂((volume : Measure E3).toSphere))) ≤
      256 * sphereH4NormSq f := by
  have hsum (c : ℕ → ℝ) : Continuous (fun x => ∑ l ∈ Finset.range d, c l * u l x) :=
    continuous_finsetSum _ fun l hl =>
      continuous_const.mul (mode_continuous (hu l (Finset.mem_range.mp hl)))
  have e0 : f = fun x => ∑ l ∈ Finset.range d, (1 : ℝ) * u l x := by
    funext x
    simpa using hf x
  have e1 : sphereLaplacian f = fun x => ∑ l ∈ Finset.range d, (-((l : ℝ) * ((l : ℝ) + 1))) * u l x := by
    conv_lhs => rw [e0]
    simpa only [one_mul] using lap_of_linear_modes u hu (fun _ => 1)
  have e2 : sphereLaplacian (sphereLaplacian f) =
      fun x => ∑ l ∈ Finset.range d, ((-((l : ℝ) * ((l : ℝ) + 1))))^2 * u l x := by
    conv_lhs => rw [e1]
    simpa only [pow_two] using lap_of_linear_modes u hu (fun k : ℕ => -((k : ℝ) * ((k : ℝ) + 1)))
  have h0 : Integrable (fun x => (f x)^2) ((volume : Measure E3).toSphere) := by
    rw [e0]
    exact ((hsum (fun _ => 1)).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun x => (sphereLaplacian f x)^2) ((volume : Measure E3).toSphere) := by
    rw [e1]
    exact ((hsum (fun k : ℕ => -((k : ℝ) * ((k : ℝ) + 1)))).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x => (sphereLaplacian (sphereLaplacian f) x)^2) ((volume : Measure E3).toSphere) := by
    rw [e2]
    exact ((hsum fun l => ((-((l : ℝ) * ((l : ℝ) + 1))))^2).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSplit : sphereH4NormSq f = (∫ x, (f x)^2 ∂((volume : Measure E3).toSphere)) +
      (∫ x, (sphereLaplacian f x)^2 ∂((volume : Measure E3).toSphere)) +
      (∫ x, (sphereLaplacian (sphereLaplacian f) x)^2 ∂((volume : Measure E3).toSphere)) := by
    unfold sphereH4NormSq
    change (∫ x, _ ∂((volume : Measure E3).toSphere)) = _
    calc
      _ = (∫ x, (f x)^2 + (sphereLaplacian f x)^2 ∂((volume : Measure E3).toSphere)) +
          (∫ x, (sphereLaplacian (sphereLaplacian f) x)^2 ∂((volume : Measure E3).toSphere)) := integral_add (h0.add h1) h2
      _ = _ := by rw [integral_add h0 h1]
  have he0 : (∫ x, (f x)^2 ∂((volume : Measure E3).toSphere)) = ∑ l ∈ Finset.range d, (1 : ℝ)^2 * (∫ x : S2, (u l x)^2 ∂((volume : Measure E3).toSphere)) := by
    rw [e0]
    exact energy_sum u hu horth _
  have he1 : (∫ x, (sphereLaplacian f x)^2 ∂((volume : Measure E3).toSphere)) =
      ∑ l ∈ Finset.range d, ((-((l : ℝ) * ((l : ℝ) + 1))))^2 * (∫ x : S2, (u l x)^2 ∂((volume : Measure E3).toSphere)) := by
    rw [e1]
    exact energy_sum u hu horth _
  have he2 : (∫ x, (sphereLaplacian (sphereLaplacian f) x)^2 ∂((volume : Measure E3).toSphere)) =
      ∑ l ∈ Finset.range d, (((-((l : ℝ) * ((l : ℝ) + 1))))^2)^2 * (∫ x : S2, (u l x)^2 ∂((volume : Measure E3).toSphere)) := by
    rw [e2]
    exact energy_sum u hu horth _
  rw [hSplit, he0, he1, he2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  calc
    _ ≤ (256 * (1 + ((-((l : ℝ) * ((l : ℝ) + 1))))^2 + ((-((l : ℝ) * ((l : ℝ) + 1))))^4)) * (∫ x : S2, (u l x)^2 ∂((volume : Measure E3).toSphere)) :=
      mul_le_mul_of_nonneg_right (frequency_weight l) (sphereEnergy_nonneg (u l))
    _ = _ := by ring

private lemma unit_jet_bound (h₁ : H1) (h₂ : H2) (h₄ : H4)
    (C : ℝ) :
    ∃ M : ℝ, ∀ (P : MvPolynomial (Fin 3) ℝ),
      let g := radialExtend (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P)
      sphereH4NormSq (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P) ≤ C →
      ∀ x : S2, ‖g x‖ ≤ M ∧ ‖fderiv ℝ g x‖ ≤ M ∧ ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ M := by
  obtain ⟨K, hK, h₂⟩ := h₂
  refine ⟨K * Real.sqrt (512 * max C 0), ?_⟩
  intro P
  dsimp only
  intro hC x
  dsimp only at *
  obtain ⟨d, u, hu, hsum⟩ := h₁ P
  have hx : (x : E3) ≠ 0 := by
    have hnorm : ‖(x : E3)‖ = 1 := by simpa using x.property
    intro h
    simp [h] at hnorm
  have hs : ∀ l < d, ContDiffOn ℝ 2 (radialExtend (u l)) {0}ᶜ := by
    intro l hl
    obtain ⟨Q, hQ⟩ := (hu l hl).1
    rw [hQ]
    exact radial_smooth Q
  have horth (i : ℕ) (hi : i < d) (j : ℕ) (hj : j < d) (hne : i ≠ j) :=
    h₄ i j (u i) (u j) hne (hu i hi).1 (hu j hj).1 (hu i hi).2 (hu j hj).2
  have hE := mode_h4_weight u hu horth hsum
  have hB := mode_sum_bound hK u (hE.trans (mul_le_mul_of_nonneg_left hC (by norm_num)))
  have hmode (l : ℕ) (hl : l ∈ Finset.range d) := h₂ l (u l) (hu l (Finset.mem_range.mp hl)) x
  obtain ⟨hd₁, hd₂⟩ := sum_deriv hs hx
  rw [radial_sum hsum, hd₁, hd₂]
  exact ⟨(norm_sum_le _ _).trans ((Finset.sum_le_sum fun l hl => (hmode l hl).1).trans hB),
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l hl => (hmode l hl).2.1).trans hB),
    (norm_sum_le _ (fun l : ℕ => (fderiv ℝ (fderiv ℝ (radialExtend (u l))) x :
      E3 →L[ℝ] (E3 →L[ℝ] ℝ)))).trans ((Finset.sum_le_sum fun l hl => (hmode l hl).2.2).trans hB)⟩

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_283568_R1_H4_R1_H2_R1.H1 := by
  intro h₁ h₂ h₃ h₄ C
  obtain ⟨M, hM⟩ := unit_jet_bound h₁ h₂ h₄ C
  refine ⟨16 * max M 0, ?_⟩
  intro P hP
  exact h₃ _ _ (radial_smooth P)
    (radial_homogeneous (fun x : S2 => MvPolynomial.eval (fun k => (x : E3) k) P))
    (hM P hP)

end OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1
