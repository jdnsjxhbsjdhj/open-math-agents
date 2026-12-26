import OMAReductions.R_mo_283568_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H1

open OMA.S_mo_283568 Filter Topology
open scoped ContDiff

abbrev Poly := MvPolynomial (Fin 3) ℝ

noncomputable def restrictSphere (P : Poly) (x : S2) : ℝ :=
  MvPolynomial.eval (fun k => (x : E3) k) P

def IsMode (l : ℕ) (u : S2 → ℝ) : Prop :=
  (∃ P : Poly, u = restrictSphere P) ∧
  ∀ x : S2, sphereLaplacian u x = -((l : ℝ) * (l + 1)) * u x

private lemma eval_smooth {s : Set E3} {v : Fin 3 → E3 → ℝ}
    (hv : ∀ k, ContDiffOn ℝ 2 (v k) s) (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ 2 (fun y => MvPolynomial.eval (fun k => v k y) P) s := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiffOn_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p n hp => simpa using hp.mul (hv n)

private lemma radial_smooth (P : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ 2 (radialExtend (restrictSphere P)) {0}ᶜ := by
  have h : ContDiffOn ℝ 2 (fun y : E3 =>
      MvPolynomial.eval (fun k => ‖y‖⁻¹ * y k) P) {0}ᶜ := by
    refine eval_smooth (fun k => ?_) P
    refine ContDiffOn.mul (ContDiffOn.inv ?_ ?_)
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
    · exact fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt
    · exact fun y hy => norm_ne_zero_iff.mpr hy
  refine h.congr fun y hy => ?_
  unfold radialExtend restrictSphere
  rw [dif_neg (show ¬ y = 0 from hy)]
  simp

private lemma radial_sum {u : ℕ → S2 → ℝ} {d : ℕ} {f : S2 → ℝ}
    (h : ∀ x, f x = ∑ l ∈ Finset.range d, u l x) :
    radialExtend f = fun y => ∑ l ∈ Finset.range d, radialExtend (u l) y := by
  funext y
  by_cases hy : y = 0
  · simp [radialExtend, hy]
  · simp only [radialExtend, dif_neg hy]
    exact h _

private theorem eigen_decompose_filtration {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : V →ₗ[ℝ] V) (F : ℕ → Submodule ℝ V) (μ : ℕ → ℝ) (hμ : Function.Injective μ)
    (hF : F 0 = ⊥) (hL : ∀ n v, v ∈ F (n + 1) → L v - μ n • v ∈ F n) :
    ∀ n v, v ∈ F n → ∃ e : ℕ → V,
      (∀ i < n, L (e i) = μ i • e i) ∧ v = ∑ i ∈ Finset.range n, e i := by
  classical
  intro n
  induction n with
  | zero =>
    intro v hv
    rw [hF, Submodule.mem_bot] at hv
    exact ⟨fun _ => 0, by simp, by simp [hv]⟩
  | succ n ih =>
    intro v hv
    obtain ⟨w, hw, heq⟩ := ih _ (hL n v hv)
    let a (i : ℕ) : V := (μ i - μ n)⁻¹ • w i
    have ha (i : ℕ) (hi : i < n) : L (a i) = μ i • a i := by
      simp only [a, map_smul, hw i hi, smul_smul]
      rw [mul_comm]
    have ha' (i : ℕ) (hi : i < n) : L (a i) - μ n • a i = w i := by
      rw [ha i hi, ← sub_smul]
      dsimp [a]
      rw [smul_smul,
        mul_inv_cancel₀ (sub_ne_zero.mpr (fun h => (ne_of_lt hi) (hμ h))), one_smul]
    let aN := v - ∑ i ∈ Finset.range n, a i
    have haN : L aN = μ n • aN := by
      apply sub_eq_zero.mp
      have hident : L aN - μ n • aN =
          (L v - μ n • v) - ∑ i ∈ Finset.range n, (L (a i) - μ n • a i) := by
        simp only [aN, map_sub, map_sum, smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
        abel
      rw [hident, heq, Finset.sum_congr rfl (fun i hi => ha' i (Finset.mem_range.mp hi)), sub_self]
    refine ⟨fun i => if i = n then aN else a i, ?_, ?_⟩
    · intro i hi
      by_cases h : i = n
      · simpa [h] using haN
      · simpa [h] using ha i (by omega)
    · rw [Finset.sum_range_succ, if_pos rfl]
      have hsum : (∑ i ∈ Finset.range n, if i = n then aN else a i) =
          ∑ i ∈ Finset.range n, a i :=
        Finset.sum_congr rfl fun i hi => if_neg (ne_of_lt (Finset.mem_range.mp hi))
      rw [hsum]
      simp [aN]
private noncomputable def evalAmbient (P : Poly) (y : E3) : ℝ :=
  MvPolynomial.eval (fun i => y i) P

private lemma evalAmbient_smooth (P : Poly) : ContDiff ℝ 2 (evalAmbient P) := by
  rw [← contDiffOn_univ]
  exact eval_smooth (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn) P

private lemma eval_pderiv (P : Poly) (i : Fin 3) :
    partialDeriv3 (evalAmbient P) i = evalAmbient (MvPolynomial.pderiv i P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have he : evalAmbient (MvPolynomial.C a) = fun _ => a := funext fun z => MvPolynomial.eval_C a
    rw [he]
    funext y
    simp [evalAmbient, partialDeriv3]
  | add p q hp hq =>
    funext y
    have hp' := (evalAmbient_smooth p).differentiable (by norm_num) y
    have hq' := (evalAmbient_smooth q).differentiable (by norm_num) y
    have he : evalAmbient (p + q) = fun z => evalAmbient p z + evalAmbient q z :=
      funext fun z => map_add (MvPolynomial.eval (fun k => z k)) p q
    rw [he, partialDeriv3, fderiv_fun_add hp' hq', add_apply]
    change partialDeriv3 (evalAmbient p) i y + partialDeriv3 (evalAmbient q) i y = _
    rw [hp, hq, map_add]
    exact (map_add (MvPolynomial.eval _) _ _).symm
  | mul_X p j ih =>
    funext y
    have hp := (evalAmbient_smooth p).differentiable (by norm_num) y
    let J : E3 →L[ℝ] ℝ := EuclideanSpace.proj j
    have he : evalAmbient (p * MvPolynomial.X j) = fun z => evalAmbient p z * J z := by
      funext z
      simp [evalAmbient, J]
    have hJ : fderiv ℝ (fun z : E3 => J z) y = J := J.fderiv
    have hJi : J (basisVec3 i) = if i = j then 1 else 0 := by
      simp [J, basisVec3, eq_comm]
    rw [he, partialDeriv3, fderiv_fun_mul hp J.differentiableAt, hJ]
    simp only [add_apply, smul_apply, smul_eq_mul]
    change evalAmbient p y * J (basisVec3 i) + J y * partialDeriv3 (evalAmbient p) i y = _
    rw [ih, hJi, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X]
    by_cases hij : i = j
    · simp [evalAmbient, J, hij, mul_comm, add_comm]
    · simp [evalAmbient, J, hij, mul_comm]

private lemma homogeneous_pderiv {P : Poly} {n : ℕ} (h : P.IsHomogeneous n) (i : Fin 3) :
    (MvPolynomial.pderiv i P).IsHomogeneous (n - 1) := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv, mul_ne_zero_iff] at hm
  have hdeg : (m + Finsupp.single i 1).degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact h hm.1
  rw [map_add, Finsupp.degree_single] at hdeg
  have hd : m.degree = n - 1 := by omega
  simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using hd

private noncomputable def polyLap (P : Poly) : Poly :=
  ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)

private lemma homogeneous_polyLap {P : Poly} {n : ℕ} (h : P.IsHomogeneous n) :
    (polyLap P).IsHomogeneous (n - 2) := by
  unfold polyLap
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  have hi := homogeneous_pderiv (homogeneous_pderiv h i) i
  rwa [Nat.sub_sub] at hi

private lemma eval_polyLap (P : Poly) (y : E3) :
    evalAmbient (polyLap P) y = ∑ i : Fin 3, partialDeriv3 (partialDeriv3 (evalAmbient P) i) i y := by
  have heval : evalAmbient (polyLap P) y =
      ∑ i : Fin 3, evalAmbient (MvPolynomial.pderiv i (MvPolynomial.pderiv i P)) y := by
    unfold evalAmbient polyLap
    exact map_sum (MvPolynomial.eval fun k => y k) _ _
  rw [heval]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_pderiv P i, eval_pderiv (MvPolynomial.pderiv i P) i]
private noncomputable def eulerPoly : Poly →ₗ[ℝ] Poly :=
  ∑ i : Fin 3, (LinearMap.mulLeft ℝ (MvPolynomial.X i)).comp (MvPolynomial.pderiv i).toLinearMap

private lemma eulerPoly_apply (P : Poly) :
    eulerPoly P = ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i P := by
  simp [eulerPoly]

private lemma euler_coeff (P : Poly) (m : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff m (eulerPoly P) = (m.degree : ℝ) * MvPolynomial.coeff m P := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add P Q hP hQ => simp [map_add, MvPolynomial.coeff_add, hP, hQ, mul_add]
  | monomial j r =>
    rw [eulerPoly_apply]
    simp_rw [MvPolynomial.X_mul_pderiv_monomial, ← Finset.sum_smul]
    rw [← Finsupp.degree_eq_sum]
    rw [MvPolynomial.coeff_smul]
    by_cases h : j = m
    · subst j
      simp [nsmul_eq_mul]
    · simp [MvPolynomial.coeff_monomial, h]

private noncomputable def polyLapL : Poly →ₗ[ℝ] Poly :=
  ∑ i : Fin 3, (MvPolynomial.pderiv i).toLinearMap.comp (MvPolynomial.pderiv i).toLinearMap

private lemma polyLapL_apply (P : Poly) : polyLapL P = polyLap P := by
  simp [polyLap, polyLapL]

private noncomputable def angularPoly : Poly →ₗ[ℝ] Poly :=
  polyLapL - eulerPoly.comp eulerPoly - eulerPoly

private def polyFiltration (n : ℕ) : Submodule ℝ Poly where
  carrier := {P | ∀ m : Fin 3 →₀ ℕ, n ≤ m.degree → MvPolynomial.coeff m P = 0}
  add_mem' := by intro P Q hP hQ m hm; rw [MvPolynomial.coeff_add, hP m hm, hQ m hm, add_zero]
  zero_mem' := by simp
  smul_mem' := by intro c P hP m hm; simp [MvPolynomial.coeff_smul, hP m hm]

private lemma polyFiltration_zero : polyFiltration 0 = ⊥ := by
  ext P
  change (∀ m : Fin 3 →₀ ℕ, 0 ≤ m.degree → MvPolynomial.coeff m P = 0) ↔ P = 0
  constructor
  · intro h
    ext m
    simpa using h m (Nat.zero_le _)
  · rintro rfl
    simp

private lemma polyFiltration_exhaustive (P : Poly) : P ∈ polyFiltration (P.totalDegree + 1) := by
  intro m hm
  apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
  simpa [Finsupp.degree_apply] using hm

private lemma polyLap_coeff (P : Poly) (m : Fin 3 →₀ ℕ) (n : ℕ)
    (hP : P ∈ polyFiltration (n + 1)) (hm : n ≤ m.degree) : MvPolynomial.coeff m (polyLap P) = 0 := by
  unfold polyLap
  rw [MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    hP (m + Finsupp.single i 1 + Finsupp.single i 1)
      (by simp only [map_add, Finsupp.degree_single]; omega), zero_mul, zero_mul]

private lemma polyFiltration_step (n : ℕ) (P : Poly) (hP : P ∈ polyFiltration (n + 1)) :
    angularPoly P - (-((n : ℝ) * (n + 1))) • P ∈ polyFiltration n := by
  intro m hm
  simp only [angularPoly, LinearMap.sub_apply, LinearMap.comp_apply,
    MvPolynomial.coeff_sub, MvPolynomial.coeff_smul, smul_eq_mul, polyLapL_apply,
    polyLap_coeff P m n hP hm, euler_coeff]
  by_cases h : m.degree = n
  · rw [h]
    ring
  · rw [hP m (by omega)]
    ring

private lemma degree_frequency_injective : Function.Injective (fun n : ℕ => -((n : ℝ) * (n + 1))) := by
  intro i j hij
  by_contra h
  have hne : (i : ℝ) ≠ j := by exact_mod_cast h
  have hp : 0 < (i : ℝ) + (j : ℝ) + 1 := by positivity
  have hprod : ((i : ℝ) - (j : ℝ)) * ((i : ℝ) + (j : ℝ) + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hprod with h₀ | h₁
  · exact hne (sub_eq_zero.mp h₀)
  · exact hp.ne' h₁

private lemma angularPoly_decomposition (P : Poly) :
    ∃ d : ℕ, ∃ e : ℕ → Poly,
      (∀ i < d, angularPoly (e i) = (-((i : ℝ) * (i + 1))) • e i) ∧
      P = ∑ i ∈ Finset.range d, e i := by
  refine ⟨P.totalDegree + 1, ?_⟩
  exact eigen_decompose_filtration angularPoly polyFiltration _ degree_frequency_injective
    polyFiltration_zero polyFiltration_step _ _ (polyFiltration_exhaustive P)
private lemma partial_mul {f g : E3 → ℝ} {y : E3} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (i : Fin 3) :
    partialDeriv3 (fun z => f z * g z) i y =
      partialDeriv3 f i y * g y + f y * partialDeriv3 g i y := by
  simp only [partialDeriv3, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

private lemma partial_add {f g : E3 → ℝ} {y : E3} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (i : Fin 3) :
    partialDeriv3 (fun z => f z + g z) i y = partialDeriv3 f i y + partialDeriv3 g i y := by
  simp [partialDeriv3, fderiv_fun_add hf hg]

private lemma partial_congr {f g : E3 → ℝ} {y : E3} (h : f =ᶠ[nhds y] g) (i : Fin 3) :
    partialDeriv3 f i y = partialDeriv3 g i y := by
  rw [partialDeriv3, partialDeriv3, h.fderiv_eq]

private lemma partial_coord (y : E3) (i : Fin 3) :
    partialDeriv3 (fun z : E3 => z i) i y = 1 := by
  change fderiv ℝ (EuclideanSpace.proj i) y (basisVec3 i) = 1
  rw [ContinuousLinearMap.fderiv]
  simp [basisVec3]

private noncomputable def radSqPow (p : ℝ) (y : E3) : ℝ := (‖y‖^2) ^ p

private lemma radSqPow_diff {p : ℝ} {y : E3} (hy : y ≠ 0) :
    DifferentiableAt ℝ (radSqPow p) y :=
  ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.rpow_const
    (p := p) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)))).differentiableAt

private lemma partial_radSqPow (p : ℝ) {y : E3} (hy : y ≠ 0) (i : Fin 3) :
    partialDeriv3 (radSqPow p) i y = (2 * p) * radSqPow (p - 1) y * y i := by
  unfold partialDeriv3 radSqPow
  rw [((hasStrictFDerivAt_norm_sq y).hasFDerivAt.rpow_const
    (p := p) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)))).fderiv]
  simp [basisVec3, EuclideanSpace.inner_single_right]
  ring

private lemma unit_norm_eq (x : S2) : ‖(x : E3)‖ = 1 := by
  simpa using x.property

private lemma unit_norm_ne (x : S2) : (x : E3) ≠ 0 := by
  exact norm_ne_zero_iff.mp (unit_norm_eq x ▸ one_ne_zero)

private lemma second_partial_radSqPow (p : ℝ) (x : S2) (i : Fin 3) :
    partialDeriv3 (partialDeriv3 (radSqPow p) i) i x =
      (2 * p) * (2 * (p - 1) * ((x : E3) i)^2 + 1) := by
  have ho : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have he : partialDeriv3 (radSqPow p) i =ᶠ[nhds (x : E3)]
      fun y => (2 * p) * (radSqPow (p - 1) y * y i) := by
    filter_upwards [ho.mem_nhds (show (x : E3) ∈ ({0}ᶜ : Set E3) from unit_norm_ne x)] with y hy
    rw [partial_radSqPow p (show y ≠ 0 from hy) i, mul_assoc]
  have hd (a : ℝ) := radSqPow_diff (p := a) (unit_norm_ne x)
  have hi : DifferentiableAt ℝ (fun y : E3 => y i) (x : E3) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  calc
    _ = partialDeriv3 (fun y => (2 * p) * (radSqPow (p - 1) y * y i)) i x := partial_congr he i
    _ = _ := by
      rw [partial_mul (f := fun _ => 2 * p) (g := fun y => radSqPow (p - 1) y * y i)
        (differentiableAt_const _) ((hd _).mul hi) i,
        partial_mul (f := radSqPow (p - 1)) (g := fun y => y i) (hd _) hi i, partial_coord, partial_radSqPow _ (unit_norm_ne x)]
      simp [partialDeriv3, radSqPow, unit_norm_eq x]
      ring_nf <;> simp

private noncomputable def ambLap (f : E3 → ℝ) (y : E3) : ℝ :=
  ∑ i : Fin 3, partialDeriv3 (partialDeriv3 f i) i y

private lemma lap_radSqPow (p : ℝ) (x : S2) : ambLap (radSqPow p) x = (2 * p) * (2 * p + 1) := by
  unfold ambLap
  simp_rw [second_partial_radSqPow]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs : (∑ i : Fin 3, ((x : E3) i)^2) = 1 := by
    rw [← EuclideanSpace.real_norm_sq_eq, unit_norm_eq]
    norm_num
  rw [hs]
  norm_num <;> ring_nf <;> simp

private lemma second_partial_mul {f g : E3 → ℝ} (hf : ContDiffOn ℝ 2 f {0}ᶜ)
    (hg : ContDiffOn ℝ 2 g {0}ᶜ) {x : E3} (hx : x ≠ 0) (i : Fin 3) :
    partialDeriv3 (partialDeriv3 (fun y => f y * g y) i) i x =
      partialDeriv3 (partialDeriv3 f i) i x * g x +
        2 * partialDeriv3 f i x * partialDeriv3 g i x +
        f x * partialDeriv3 (partialDeriv3 g i) i x := by
  have ho : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hfd (y : E3) (hy : y ≠ 0) : DifferentiableAt ℝ f y :=
    (hf.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  have hgd (y : E3) (hy : y ≠ 0) : DifferentiableAt ℝ g y :=
    (hg.contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  have hfd' : DifferentiableAt ℝ (partialDeriv3 f i) x :=
    (((hf.fderiv_of_isOpen (m := 1) ho (by norm_num)).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const _)
  have hgd' : DifferentiableAt ℝ (partialDeriv3 g i) x :=
    (((hg.fderiv_of_isOpen (m := 1) ho (by norm_num)).contDiffAt (ho.mem_nhds hx)).differentiableAt
      (by norm_num)).clm_apply (differentiableAt_const _)
  have he : partialDeriv3 (fun y => f y * g y) i =ᶠ[nhds x]
      fun y => partialDeriv3 f i y * g y + f y * partialDeriv3 g i y := by
    filter_upwards [ho.mem_nhds (show x ∈ ({0}ᶜ : Set E3) from hx)] with y hy
    exact partial_mul (hfd y hy) (hgd y hy) i
  rw [partial_congr he i,
    partial_add (f := fun y => partialDeriv3 f i y * g y) (g := fun y => f y * partialDeriv3 g i y)
      (hfd'.mul (hgd x hx)) ((hfd x hx).mul hgd') i,
    partial_mul hfd' (hgd x hx) i, partial_mul (hfd x hx) hgd' i]
  ring

private lemma ambient_eval_smul (c : ℝ) {P : Poly} {n : ℕ} (hP : P.IsHomogeneous n) (y : E3) :
    evalAmbient P (c • y) = c^n * evalAmbient P y := by
  classical
  unfold evalAmbient
  rw [← P.support_sum_monomial_coeff]
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  simp only [MvPolynomial.eval_monomial, PiLp.smul_apply, smul_eq_mul, Finsupp.prod, mul_pow,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← hP.degree_eq_sum_deg_support hm]
  ring

private lemma radial_eval_homogeneous {P : Poly} {n : ℕ} (hP : P.IsHomogeneous n)
    (y : E3) (hy : y ≠ 0) :
    radialExtend (restrictSphere P) y = radSqPow (-(n : ℝ) / 2) y * evalAmbient P y := by
  unfold radialExtend restrictSphere
  rw [dif_neg hy]
  change evalAmbient P (‖y‖⁻¹ • y) = _
  rw [ambient_eval_smul _ hP]
  congr 1
  unfold radSqPow
  rw [← Real.rpow_natCast, ← Real.rpow_neg_eq_inv_rpow,
    ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)]
  congr 1
  ring

private lemma ambLap_congr {f g : E3 → ℝ} {y : E3} (he : f =ᶠ[nhds y] g) :
    ambLap f y = ambLap g y := by
  unfold ambLap
  apply Finset.sum_congr rfl
  intro i _
  exact partial_congr (he.fderiv.fun_comp fun L : E3 →L[ℝ] ℝ => L (basisVec3 i)) i

private lemma radSqPow_smooth (p : ℝ) : ContDiffOn ℝ 2 (radSqPow p) {0}ᶜ := by
  intro y hy
  have hr : ContDiffAt ℝ 2 (fun y : E3 => ‖y‖^2) y := (contDiffAt_norm ℝ hy).pow 2
  exact (hr.rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy))).contDiffWithinAt

private lemma eval_euler (P : Poly) (x : E3) :
    evalAmbient (eulerPoly P) x = ∑ i : Fin 3, x i * partialDeriv3 (evalAmbient P) i x := by
  rw [eulerPoly_apply]
  simp only [evalAmbient, map_sum, map_mul, MvPolynomial.eval_X]
  simp_rw [eval_pderiv]
  rfl

private lemma eval_nat_smul (P : Poly) (n : ℕ) (x : E3) :
    evalAmbient (n • P) x = (n : ℝ) * evalAmbient P x := by
  simp [evalAmbient, nsmul_eq_mul]

private lemma lap_mul_radSqPow (p : ℝ) (P : Poly) (x : S2) :
    ambLap (fun y => radSqPow p y * evalAmbient P y) x =
      (2 * p) * (2 * p + 1) * evalAmbient P x +
        (4 * p) * evalAmbient (eulerPoly P) x + evalAmbient (polyLap P) x := by
  have hρ : radSqPow p x = 1 := by simp [radSqPow, unit_norm_eq x]
  have hdρ (i : Fin 3) : partialDeriv3 (radSqPow p) i x = (2 * p) * (x : E3) i := by
    rw [partial_radSqPow p (unit_norm_ne x) i]
    simp [radSqPow, unit_norm_eq x]
  have hf := radSqPow_smooth p
  have hg : ContDiffOn ℝ 2 (evalAmbient P) {0}ᶜ := (evalAmbient_smooth P).contDiffOn
  unfold ambLap
  have harr (a b : ℝ) : 2 * ((2 * p) * a) * b = (4 * p) * (a * b) := by ring
  simp_rw [second_partial_mul hf hg (unit_norm_ne x), hρ, one_mul, hdρ, harr]
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← ambLap, lap_radSqPow p x, eval_euler, eval_polyLap P x]

private lemma homogeneous_euler {P : Poly} {n : ℕ} (hP : P.IsHomogeneous n) :
    eulerPoly P = n • P := by
  rw [eulerPoly_apply]
  exact hP.sum_X_mul_pderiv

private lemma lap_restrict_homogeneous {P : Poly} {n : ℕ} (hP : P.IsHomogeneous n) (x : S2) :
    sphereLaplacian (restrictSphere P) x = restrictSphere (angularPoly P) x := by
  have ho : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have he : radialExtend (restrictSphere P) =ᶠ[nhds (x : E3)]
      fun y => radSqPow (-(n : ℝ) / 2) y * evalAmbient P y :=
    Filter.eventually_of_mem (ho.mem_nhds (unit_norm_ne x)) fun y hy => radial_eval_homogeneous hP y hy
  change ambLap (radialExtend (restrictSphere P)) x = evalAmbient (angularPoly P) x
  rw [ambLap_congr he, lap_mul_radSqPow, homogeneous_euler hP, eval_nat_smul]
  simp only [angularPoly, LinearMap.sub_apply, LinearMap.comp_apply, polyLapL_apply,
    homogeneous_euler hP, map_nsmul]
  simp only [evalAmbient, map_sub, map_nsmul, nsmul_eq_mul, map_natCast, map_mul]
  ring

private lemma ambLap_sum {d : ℕ} {g : ℕ → E3 → ℝ}
    (hg : ∀ l < d, ContDiffOn ℝ 2 (g l) {0}ᶜ) {y : E3} (hy : y ≠ 0) :
    ambLap (fun x => ∑ l ∈ Finset.range d, g l x) y =
      ∑ l ∈ Finset.range d, ambLap (g l) y := by
  have ho : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hdiff (l : ℕ) (hl : l ∈ Finset.range d) (x : E3) (hx : x ≠ 0) :
      DifferentiableAt ℝ (g l) x :=
    ((hg l (Finset.mem_range.mp hl)).contDiffAt (ho.mem_nhds hx)).differentiableAt (by norm_num)
  have hone (i : Fin 3) : partialDeriv3 (fun x => ∑ l ∈ Finset.range d, g l x) i =ᶠ[nhds y]
      fun x => ∑ l ∈ Finset.range d, partialDeriv3 (g l) i x := by
    filter_upwards [ho.mem_nhds (show y ∈ ({0}ᶜ : Set E3) from hy)] with x hx
    simp only [partialDeriv3, fderiv_fun_sum (fun l hl => hdiff l hl x hx),
      ContinuousLinearMap.sum_apply]
  have htwo (i : Fin 3) (l : ℕ) (hl : l ∈ Finset.range d) :
      DifferentiableAt ℝ (partialDeriv3 (g l) i) y := by
    exact ((((hg l (Finset.mem_range.mp hl)).fderiv_of_isOpen (m := 1) ho
      (by norm_num)).contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)).clm_apply
        (differentiableAt_const _)
  unfold ambLap
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [partial_congr (hone i) i]
  change (fderiv ℝ (fun x => ∑ l ∈ Finset.range d, partialDeriv3 (g l) i x) y) (basisVec3 i) = _
  rw [fderiv_fun_sum (htwo i), sum_apply]
  rfl

private lemma lap_restrict_poly (P : Poly) (x : S2) :
    sphereLaplacian (restrictSphere P) x = restrictSphere (angularPoly P) x := by
  let d := P.totalDegree + 1
  let f (i : ℕ) := MvPolynomial.homogeneousComponent i P
  have he : (∑ i ∈ Finset.range d, f i) = P := MvPolynomial.sum_homogeneousComponent _
  have hsum (y : S2) : restrictSphere P y = ∑ l ∈ Finset.range d, restrictSphere (f l) y := by
    rw [← he]
    unfold restrictSphere
    exact map_sum _ _ _
  change ambLap (radialExtend (restrictSphere P)) x = _
  rw [radial_sum hsum, ambLap_sum (fun l _ => radial_smooth (f l)) (unit_norm_ne x)]
  calc
    _ = ∑ l ∈ Finset.range d, restrictSphere (angularPoly (f l)) x :=
      Finset.sum_congr rfl fun l _ => lap_restrict_homogeneous (MvPolynomial.homogeneousComponent_isHomogeneous _ _) x
    _ = _ := by
      rw [← he, map_sum]
      unfold restrictSphere
      rw [map_sum]

private lemma polynomial_lap_modes (P : Poly) :
    ∃ d : ℕ, ∃ u : ℕ → S2 → ℝ,
      (∀ l < d, IsMode l (u l)) ∧
      (∀ x : S2, restrictSphere P x = ∑ l ∈ Finset.range d, u l x) := by
  obtain ⟨d, e, he, hP⟩ := angularPoly_decomposition P
  refine ⟨d, fun l => restrictSphere (e l), ?_, ?_⟩
  · intro l hl
    refine ⟨⟨e l, rfl⟩, fun x => ?_⟩
    rw [lap_restrict_poly, he l hl]
    simp [restrictSphere, MvPolynomial.smul_eq_C_mul, map_mul]
  · intro x
    rw [hP]
    unfold restrictSphere
    exact map_sum _ _ _

end OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1_H2_R1_H1_R1.H1 :=
  OMA.P_mo_283568_R1_H4_R1_H2_R1_H1_R1_H1.polynomial_lap_modes
