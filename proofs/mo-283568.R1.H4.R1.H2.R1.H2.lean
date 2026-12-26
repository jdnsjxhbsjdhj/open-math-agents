import OMAReductions.R_mo_283568_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.P_mo_283568_R1_H4_R1_H2_R1_H2

open OMA.S_mo_283568 MeasureTheory
open scoped Topology


-- Credit: @bigdegenenergy

open Finset MvPolynomial

private abbrev Poly := MvPolynomial (Fin 3) ℝ

private noncomputable def polyLap (P : Poly) : Poly :=
  ∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i P)

private def Mode (k : ℕ) (P : Poly) : Prop :=
  P.IsHomogeneous k ∧ polyLap P = 0

private noncomputable def restrictPoly (P : Poly) (x : S2) : ℝ :=
  P.eval (fun j => (x : E3) j)

private noncomputable def energy (P : Poly) : ℝ :=
  ∫ x : S2, (restrictPoly P x)^2 ∂((volume : Measure E3).toSphere)

private noncomputable def weight (k : ℕ) : ℝ :=
  let l : ℝ := (k : ℝ) * ((k : ℝ) + 1)
  1 + l^2 + l^4

private noncomputable def hessian (P : Poly) (x : E3) : E3 →L[ℝ] (E3 →L[ℝ] ℝ) :=
  fderiv ℝ (fderiv ℝ (radialExtend (restrictPoly P))) x

private def InShell (x : E3) : Prop := 1 / 4 < ‖x‖ ∧ ‖x‖ < 4

-- Fischer decomposition, restrictPolyed to the unit sphere.
def H1 : Prop :=
  ∀ P : Poly, ∃ (s : Finset ℕ) (Q : ℕ → Poly),
    (∀ k ∈ s, Mode k (Q k)) ∧
    ∀ x : S2, restrictPoly P x = ∑ k ∈ s, restrictPoly (Q k) x

-- Spectral energy of a finite harmonic expansion.
def H2 : Prop :=
  ∀ (P : Poly) (s : Finset ℕ) (Q : ℕ → Poly),
    (∀ k ∈ s, Mode k (Q k)) →
    (∀ x : S2, restrictPoly P x = ∑ k ∈ s, restrictPoly (Q k) x) →
    (∑ k ∈ s, weight k * energy (Q k)) ≤ sphereH4NormSq (restrictPoly P)

-- Uniform size and Lipschitz estimates for a single degree.
def H3 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) (P : Poly), Mode k P →
    ∀ x : E3, InShell x →
      ‖hessian P x‖ ≤ K * ((k : ℝ) + 1)^2 * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (energy P)

def H4 : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (k : ℕ) (P : Poly), Mode k P →
    ∀ x y : E3, InShell x → InShell y →
      ‖hessian P x - hessian P y‖ ≤
        K * ((k : ℝ) + 1)^3 * Real.sqrt ((k : ℝ) + 1) * Real.sqrt (energy P) * ‖x - y‖

section Estimates

private lemma energy_nonneg (P : Poly) : 0 ≤ energy P :=
  integral_nonneg fun _ => sq_nonneg _

private lemma weight_bound (k : ℕ) : ((k : ℝ) + 1)^8 ≤ 16 * weight k := by
  by_cases hk : k = 0
  · subst k
    norm_num [weight]
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    let t : ℝ := (k : ℝ) + 1
    let l : ℝ := (k : ℝ) * t
    have hl : t^2 ≤ 2*l := by
      dsimp [t, l]
      nlinarith [mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ (k : ℝ) + 1 by positivity)]
    calc
      t^8 = (t^2)^4 := by ring
      _ ≤ (2*l)^4 := pow_le_pow_left₀ (sq_nonneg _) hl 4
      _ ≤ 16 * weight k := by
        change (2*l)^4 ≤ 16*(1+l^2+l^4)
        nlinarith [sq_nonneg l]

private lemma shell_bound {x : E3} (hx : InShell x) : x ≠ 0 := by
  intro h
  have hx' := hx.1
  rw [h, norm_zero] at hx'
  norm_num at hx'

private lemma eval_contDiffOn {s : Set E3} {g : Fin 3 → E3 → ℝ}
    (hg : ∀ k, ContDiffOn ℝ 2 (g k) s) (P : Poly) :
    ContDiffOn ℝ 2 (fun y => P.eval (fun k => g k y)) s := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiffOn_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p k hp => simpa using hp.mul (hg k)

private lemma radial_contDiffOn (P : Poly) :
    ContDiffOn ℝ 2 (radialExtend (restrictPoly P)) ({0}ᶜ : Set E3) := by
  have h : ContDiffOn ℝ 2 (fun y : E3 => P.eval (fun k => ‖y‖⁻¹ * y k))
      ({0}ᶜ : Set E3) := by
    refine eval_contDiffOn (fun k => ?_) P
    refine ContDiffOn.mul (ContDiffOn.inv ?_ ?_)
      (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contDiffOn
    · exact fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt
    · exact fun y hy => norm_ne_zero_iff.mpr hy
  refine h.congr fun y hy => ?_
  unfold radialExtend restrictPoly
  rw [dif_neg (show y ≠ 0 from hy)]
  simp

private lemma hessian_sum (P : Poly) (s : Finset ℕ) (Q : ℕ → Poly)
    (hs : ∀ x : S2, restrictPoly P x = ∑ k ∈ s, restrictPoly (Q k) x)
    (x : E3) (hx : x ≠ 0) :
    hessian P x = ∑ k ∈ s, hessian (Q k) x := by
  let g := fun k : ℕ => radialExtend (restrictPoly (Q k))
  have he : radialExtend (restrictPoly P) = fun y => ∑ k ∈ s, g k y := by
    funext y
    by_cases hy : y = 0
    · subst y
      simp [g, radialExtend]
    · simp only [g, radialExtend, dif_neg hy, hs]
  have ho : IsOpen (({0} : Set E3)ᶜ) := isOpen_compl_singleton
  have hd : ∀ k (y : E3), y ≠ 0 → DifferentiableAt ℝ (g k) y :=
    fun k y hy => ((radial_contDiffOn (Q k)).contDiffAt (ho.mem_nhds hy)).differentiableAt
      (by norm_num)
  have hd' : ∀ k, DifferentiableAt ℝ (fderiv ℝ (g k)) x := by
    intro k
    exact (((radial_contDiffOn (Q k)).fderiv_of_isOpen (m := 1) ho (by norm_num)).contDiffAt
      (ho.mem_nhds hx)).differentiableAt (by norm_num)
  have he' : fderiv ℝ (radialExtend (restrictPoly P)) =ᶠ[nhds x]
      fun y => ∑ k ∈ s, fderiv ℝ (g k) y :=
    Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy => by
      rw [he, fderiv_fun_sum (fun k _ => hd k y hy)]
  unfold hessian
  rw [he'.fderiv_eq, fderiv_fun_sum (fun k _ => hd' k)]

private lemma interpolate {a b c u d e : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h1 : u ≤ 2 * a * b^2 * Real.sqrt b * Real.sqrt e)
    (h2 : u ≤ c * b^3 * Real.sqrt b * Real.sqrt e * d) :
    u ≤ Real.sqrt (2 * a * c) * Real.sqrt d * (b^3 * Real.sqrt e) := by
  have hsq : u * u ≤
      (2 * a * b^2 * Real.sqrt b * Real.sqrt e) *
      (c * b^3 * Real.sqrt b * Real.sqrt e * d) :=
    mul_le_mul h1 h2 hu (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  calc
    u^2 ≤
        (2 * a * b^2 * Real.sqrt b * Real.sqrt e) *
        (c * b^3 * Real.sqrt b * Real.sqrt e * d) := by simpa [pow_two] using hsq
    _ = (2 * a * c) * d * (b^6 * e) := by
      calc
        _ = (2 * a * c) * d * b^5 * (Real.sqrt b)^2 * (Real.sqrt e)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt hb, Real.sq_sqrt he]; ring
    _ = _ := by rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*a*c),
                    Real.sq_sqrt hd, Real.sq_sqrt he]; ring

private lemma inverse_sum_bound :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ s : Finset ℕ, (∑ k ∈ s, (((k : ℝ) + 1)⁻¹)^2) ≤ T := by
  have ht : Summable (fun k : ℕ => (((k : ℝ) + 1)⁻¹)^2) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).2 (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one, inv_pow] using (summable_nat_add_iff 1).2 h
  exact ⟨_, tsum_nonneg (fun _ => sq_nonneg _), fun s => ht.sum_le_tsum s
    (fun _ _ => sq_nonneg _)⟩

private lemma combine (s : Finset ℕ) (Q : ℕ → Poly) (E T : ℝ)
    (ht : (∑ k ∈ s, (((k : ℝ) + 1)⁻¹)^2) ≤ T)
    (hE : (∑ k ∈ s, weight k * energy (Q k)) ≤ E) :
    (∑ k ∈ s, ((k : ℝ) + 1)^3 * Real.sqrt (energy (Q k))) ≤
    Real.sqrt (16 * E) * Real.sqrt T := by
  let f := fun k : ℕ => ((k : ℝ) + 1)^4 * Real.sqrt (energy (Q k))
  let g := fun k : ℕ => ((k : ℝ) + 1)⁻¹
  have hf : (∑ k ∈ s, f k ^ 2) ≤ 16 * E := by
    calc
      _ ≤ ∑ k ∈ s, 16 * (weight k * energy (Q k)) := by
        apply Finset.sum_le_sum
        intro k hk
        dsimp [f]
        rw [mul_pow, Real.sq_sqrt (energy_nonneg _), ← pow_mul]
        convert mul_le_mul_of_nonneg_right (weight_bound k) (energy_nonneg (Q k)) using 1 <;> ring
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hE (by norm_num)
  have hprod : ∀ k : ℕ, f k * g k = ((k : ℝ) + 1)^3 * Real.sqrt (energy (Q k)) := by
    intro k
    dsimp [f, g]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  simp_rw [← hprod]
  exact (Real.sum_mul_le_sqrt_mul_sqrt s f g).trans
    (mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt ht)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

private lemma opNorm_sum (s : Finset ℕ) (F : ℕ → E3 →L[ℝ] E3 →L[ℝ] ℝ) :
    ‖∑ k ∈ s, F k‖ ≤ ∑ k ∈ s, ‖F k‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ContinuousLinearMap.opNorm_zero, le_rfl]
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact (ContinuousLinearMap.opNorm_add_le (F k) (∑ j ∈ s, F j)).trans
      (add_le_add le_rfl ih)

set_option maxHeartbeats 800000 in
theorem spectral_holder : H1 → H2 → H3 → H4 →
    ∀ C : ℝ, ∃ M : ℝ, ∀ P : Poly, sphereH4NormSq (restrictPoly P) ≤ C →
      ∀ x y : E3, InShell x → InShell y →
        ‖hessian P x - hessian P y‖ ≤ M * Real.sqrt ‖x - y‖ := by
  intro h1 h2 h3 h4 C
  obtain ⟨T, hT, ht⟩ := inverse_sum_bound
  obtain ⟨A, hA, hsize⟩ := h3
  obtain ⟨B, hB, hlip⟩ := h4
  refine ⟨Real.sqrt (2 * A * B) * (Real.sqrt (16 * C) * Real.sqrt T), ?_⟩
  intro P hC x y hx hy
  obtain ⟨s, Q, hQ, hP⟩ := h1 P
  rw [hessian_sum P s Q hP x (shell_bound hx), hessian_sum P s Q hP y (shell_bound hy),
    ← Finset.sum_sub_distrib (s := s) (f := fun k => hessian (Q k) x)
      (g := fun k => hessian (Q k) y)]
  have hterm : ∀ k ∈ s, ‖hessian (Q k) x - hessian (Q k) y‖ ≤
      (Real.sqrt (2 * A * B) * Real.sqrt ‖x - y‖) *
        (((k : ℝ) + 1)^3 * Real.sqrt (energy (Q k))) := by
    intro k hk
    have hu := ContinuousLinearMap.opNorm_nonneg (hessian (Q k) x - hessian (Q k) y)
    have htriangle : ‖hessian (Q k) x - hessian (Q k) y‖ ≤
        ‖hessian (Q k) x‖ + ‖hessian (Q k) y‖ := by
      rw [show hessian (Q k) x - hessian (Q k) y =
        hessian (Q k) x + -hessian (Q k) y by
          ext u v
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.neg_apply, sub_eq_add_neg]]
      simpa only [ContinuousLinearMap.opNorm_neg] using
        ContinuousLinearMap.opNorm_add_le (hessian (Q k) x) (-hessian (Q k) y)
    exact interpolate hA (by positivity) hB hu (norm_nonneg (x-y)) (energy_nonneg (Q k))
      (by
        calc
          _ ≤ _ := htriangle
          _ ≤ _ := add_le_add (hsize k (Q k) (hQ k hk) x hx) (hsize k (Q k) (hQ k hk) y hy)
          _ = _ := by ring)
      (hlip k (Q k) (hQ k hk) x y hx hy)
  calc
    _ ≤ ∑ k ∈ s, ‖hessian (Q k) x - hessian (Q k) y‖ := opNorm_sum s (fun k => hessian (Q k) x - hessian (Q k) y)
    _ ≤ ∑ k ∈ s, (Real.sqrt (2 * A * B) * Real.sqrt ‖x - y‖) *
          (((k : ℝ) + 1)^3 * Real.sqrt (energy (Q k))) := Finset.sum_le_sum hterm
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ (Real.sqrt (2 * A * B) * Real.sqrt ‖x - y‖) *
              (Real.sqrt (16 * C) * Real.sqrt T) :=
          mul_le_mul_of_nonneg_left (combine s Q C T (ht s) ((h2 P s Q hQ hP).trans hC))
            (by positivity)
        _ = _ := by ring

end Estimates
open MvPolynomial

private noncomputable def radiusPoly : Poly := ∑ i : Fin 3, X i * X i

private lemma pderiv_pderiv_X (i j : Fin 3) :
    pderiv i (pderiv i (X j : Poly)) = 0 := by
  by_cases h : j = i
  · subst j
    simp
  · simp [pderiv_X_of_ne h]

private lemma pderiv_comm_poly (i j : Fin 3) (P : Poly) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p k hp =>
    have hx (a b : Fin 3) : pderiv a (pderiv b (X k : Poly)) = 0 := by
      by_cases h : k = b
      · subst k
        simp
      · simp [pderiv_X_of_ne h]
    simp only [pderiv_mul, map_add, hp, hx, mul_zero, add_zero]
    ring

private lemma polyLap_pderiv (i : Fin 3) (P : Poly) :
    polyLap (pderiv i P) = pderiv i (polyLap P) := by
  unfold polyLap
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pderiv_comm_poly j i P, pderiv_comm_poly j i (pderiv j P)]

private lemma polyLap_mul (P Q : Poly) :
    polyLap (P * Q) = polyLap P * Q + P * polyLap Q +
      2 * ∑ i : Fin 3, pderiv i P * pderiv i Q := by
  unfold polyLap
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [pderiv_mul, map_add]
  ring

private lemma polyLap_X (j : Fin 3) : polyLap (X j) = 0 := by
  simp only [polyLap, pderiv_pderiv_X, Finset.sum_const_zero]

private lemma polyLap_mul_X (P : Poly) (j : Fin 3) :
    polyLap (P * X j) = polyLap P * X j + 2 * pderiv j P := by
  rw [polyLap_mul, polyLap_X, mul_zero, add_zero]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    simp [pderiv_X_of_ne hij.symm]
  · simp

private lemma pderiv_radius (i : Fin 3) : pderiv i radiusPoly = 2 * X i := by
  unfold radiusPoly
  rw [map_sum, Finset.sum_eq_single i]
  · simp [pderiv_mul, two_mul]
  · intro j hj hji
    simp [pderiv_mul, pderiv_X_of_ne hji]
  · simp

private lemma polyLap_radius : polyLap radiusPoly = 6 := by
  have h (i : Fin 3) : pderiv i (pderiv i radiusPoly) = 2 := by
    rw [pderiv_radius]
    rw [← map_ofNat (C : ℝ →+* Poly) 2, pderiv_C_mul, pderiv_X_self, mul_one]
  simp only [polyLap, h, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private lemma radius_homogeneous : radiusPoly.IsHomogeneous 2 := by
  unfold radiusPoly
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X ℝ i).mul (isHomogeneous_X ℝ i)

private lemma eval_radius (x : S2) : restrictPoly radiusPoly x = 1 := by
  have hx : ‖(x : E3)‖ = 1 := by simp
  have hn := EuclideanSpace.real_norm_sq_eq (x : E3)
  rw [hx, one_pow] at hn
  simpa [restrictPoly, radiusPoly, pow_two] using hn.symm

private lemma polyLap_radius_mul {k : ℕ} {P : Poly} (hP : P.IsHomogeneous k)
    (hL : polyLap P = 0) : polyLap (radiusPoly * P) = C (4 * (k : ℝ) + 6) * P := by
  have he := hP.sum_X_mul_pderiv
  rw [polyLap_mul, polyLap_radius, hL, mul_zero, add_zero]
  simp only [pderiv_radius, mul_assoc, ← Finset.mul_sum, he, nsmul_eq_mul]
  simp only [map_add, map_mul, map_ofNat, map_natCast]
  ring

private lemma mode_mul_X {k : ℕ} {P : Poly} (hP : Mode k P) (j : Fin 3) :
    ∃ U V : Poly, Mode (k + 1) U ∧ Mode (k - 1) V ∧
      ∀ x : S2, restrictPoly (P * X j) x = restrictPoly U x + restrictPoly V x := by
  cases k with
  | zero =>
    have hz : P = C (P.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (p := P)).mpr hP.1)
    have hd : pderiv j P = 0 := by rw [hz, pderiv_C]
    refine ⟨P * X j, 0, ⟨hP.1.mul (isHomogeneous_X ℝ j), ?_⟩,
      ⟨isHomogeneous_zero _ ℝ _, by simp [polyLap]⟩, ?_⟩
    · simp [polyLap_mul_X, hP.2, hd]
    · intro x
      simp [restrictPoly]
  | succ k =>
    let b : ℝ := 4 * (k : ℝ) + 6
    let V := C (2 / b) * pderiv j P
    have hb : b ≠ 0 := by dsimp [b]; positivity
    have hd : (pderiv j P).IsHomogeneous k := by simpa using hP.1.pderiv (i := j)
    have hV : Mode k V := by
      refine ⟨hd.C_mul _, ?_⟩
      simp only [V, polyLap, pderiv_C_mul, ← Finset.mul_sum]
      change C (2 / b) * polyLap (pderiv j P) = 0
      rw [polyLap_pderiv, hP.2, map_zero, mul_zero]
    have hL : polyLap (radiusPoly * V) = 2 * pderiv j P := by
      rw [polyLap_radius_mul hV.1 hV.2]
      change C b * (C (2 / b) * pderiv j P) = _
      rw [← mul_assoc, ← map_mul, show b * (2 / b) = 2 by field_simp, map_ofNat]
    refine ⟨P * X j - radiusPoly * V, V, ⟨?_, ?_⟩, by simpa using hV, ?_⟩
    · have h := radius_homogeneous.mul hV.1
      rw [show 2 + k = k.succ + 1 by omega] at h
      exact (hP.1.mul (isHomogeneous_X ℝ j)).sub h
    · simp only [polyLap, map_sub, Finset.sum_sub_distrib]
      change polyLap (P * X j) - polyLap (radiusPoly * V) = 0
      simp [polyLap_mul_X, hP.2, hL]
    · intro x
      have hr : (MvPolynomial.eval fun i => (x : E3) i) radiusPoly = 1 := eval_radius x
      simp [restrictPoly, hr]

private noncomputable def restriction : Poly →ₗ[ℝ] (S2 → ℝ) where
  toFun := restrictPoly
  map_add' p q := by ext x; exact map_add (MvPolynomial.eval _) p q
  map_smul' a p := by
    ext x
    simp [restrictPoly, smul_eq_C_mul]

private noncomputable def modes (k : ℕ) : Submodule ℝ Poly where
  carrier := {P | Mode k P}
  zero_mem' := ⟨isHomogeneous_zero _ ℝ _, by simp [polyLap]⟩
  add_mem' {P Q} hP hQ := by
    change Mode k P at hP
    change Mode k Q at hQ
    refine ⟨hP.1.add hQ.1, ?_⟩
    simp only [polyLap, map_add, Finset.sum_add_distrib]
    change polyLap P + polyLap Q = 0
    simp [hP.2, hQ.2]
  smul_mem' a P hP := by
    change Mode k P at hP
    change Mode k (a • P)
    rw [smul_eq_C_mul]
    refine ⟨hP.1.C_mul _, ?_⟩
    simp only [polyLap, pderiv_C_mul, ← Finset.mul_sum]
    change C a * polyLap P = 0
    rw [hP.2, mul_zero]

private noncomputable def sphereModes (k : ℕ) : Submodule ℝ (S2 → ℝ) :=
  (modes k).map restriction

private noncomputable def expansions : Submodule ℝ (S2 → ℝ) := ⨆ k, sphereModes k

private lemma in_expansions {k : ℕ} {P : Poly} (h : Mode k P) : restrictPoly P ∈ expansions :=
  Submodule.mem_iSup_of_mem k (Submodule.mem_map.mpr ⟨P, h, rfl⟩ : restrictPoly P ∈ sphereModes k)

private lemma mul_coordinate_mem (i : Fin 3) {f : S2 → ℝ} (hf : f ∈ expansions) :
    (fun x : S2 => f x * (x : E3) i) ∈ expansions := by
  change f ∈ ⨆ k, sphereModes k at hf
  refine Submodule.iSup_induction sphereModes (motive :=
    fun g : S2 → ℝ => (fun x : S2 => g x * (x : E3) i) ∈ expansions) hf ?_ ?_ ?_
  · intro k g hg
    obtain ⟨P, hP, rfl⟩ := Submodule.mem_map.mp hg
    obtain ⟨U, V, hU, hV, hEq⟩ := mode_mul_X (show Mode k P from hP) i
    have he : (fun x : S2 => restriction P x * (x : E3) i) = restrictPoly U + restrictPoly V := by
      funext x
      change restrictPoly P x * (x : E3) i = restrictPoly U x + restrictPoly V x
      simpa [restrictPoly] using hEq x
    rw [he]
    exact expansions.add_mem (in_expansions hU) (in_expansions hV)
  · have he : (fun x : S2 => (0 : S2 → ℝ) x * (x : E3) i) = 0 := by
      funext x
      exact zero_mul _
    rw [he]
    exact expansions.zero_mem
  · intro g h hg hh
    convert expansions.add_mem hg hh using 1
    funext x
    simp [add_mul]

private lemma restrictPoly_mem_expansions (P : Poly) : restrictPoly P ∈ expansions := by
  induction P using MvPolynomial.induction_on with
  | C a => exact in_expansions ⟨isHomogeneous_C _ a, by simp [polyLap, pderiv_C]⟩
  | add p q hp hq =>
    change restriction (p + q) ∈ expansions
    rw [map_add]
    exact expansions.add_mem hp hq
  | mul_X p i hp =>
    convert mul_coordinate_mem i hp using 1
    funext x
    simp [restrictPoly]

theorem fischer : H1 := by
  classical
  intro P
  have hp := restrictPoly_mem_expansions P
  change restrictPoly P ∈ ⨆ k, sphereModes k at hp
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hp
  obtain ⟨f, hf⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
  choose Q hQ hEq using fun k => Submodule.mem_map.mp (f k).property
  refine ⟨s, Q, fun k _ => hQ k, fun x => ?_⟩
  have he := congrFun hf x
  simp only [Finset.sum_apply] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← hEq]
  rfl
private noncomputable def evalAt (P : Poly) (x : E3) : ℝ := P.eval (fun i => x i)

private noncomputable def direction (i : Fin 3) : E3 := EuclideanSpace.single i 1

private lemma directional_def (f : E3 → ℝ) (i : Fin 3) (x : E3) :
    partialDeriv3 f i x = fderiv ℝ f x (direction i) := rfl

private lemma evalAt_const (a : ℝ) : evalAt (C a) = fun _ => a := by
  ext x
  exact eval_C _

private lemma evalAt_add (P Q : Poly) :
    evalAt (P + Q) = fun y => evalAt P y + evalAt Q y := by
  ext x
  exact map_add (MvPolynomial.eval _) P Q

private lemma evalAt_mul_X (P : Poly) (i : Fin 3) :
    evalAt (P * X i) = fun y => evalAt P y * y i := by
  ext x
  simp [evalAt]

private lemma coord_partial (i j : Fin 3) (x : E3) :
    partialDeriv3 (fun y : E3 => y j) i x = if i = j then 1 else 0 := by
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) j) x (direction i) = _
  rw [(EuclideanSpace.proj (𝕜 := ℝ) j).fderiv]
  by_cases h : i = j
  · subst h
    simp [direction]
  · simp [direction, PiLp.single_apply, h, Ne.symm h]

private lemma evalAt_differentiable (P : Poly) : Differentiable ℝ (evalAt P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [evalAt_const]; exact differentiable_const a
  | add P Q hP hQ => rw [evalAt_add]; exact hP.add hQ
  | mul_X P i hP =>
    rw [evalAt_mul_X]
    exact hP.mul (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable

private lemma partial_mul_of_diff {f g : E3 → ℝ} {x : E3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDeriv3 (fun y => f y * g y) i x =
      partialDeriv3 f i x * g x + f x * partialDeriv3 g i x := by
  simp [directional_def, fderiv_fun_mul hf hg, mul_comm, add_comm]

private lemma partial_evalAt (P : Poly) (i : Fin 3) :
    partialDeriv3 (evalAt P) i = evalAt (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    funext x
    rw [evalAt_const]
    simp [evalAt, directional_def]
  | add P Q hP hQ =>
    funext x
    rw [evalAt_add, directional_def,
      fderiv_fun_add (evalAt_differentiable P x) (evalAt_differentiable Q x)]
    simp only [ContinuousLinearMap.add_apply, ← directional_def, hP, hQ, map_add, evalAt]
  | mul_X P j hP =>
    funext x
    rw [evalAt_mul_X]
    have hj : partialDeriv3 (fun y : E3 => y j) i x =
        evalAt (pderiv i (X j)) x := by
      rw [coord_partial]
      by_cases h : i = j
      · subst h
        simp [evalAt]
      · simp [evalAt, pderiv_X_of_ne (Ne.symm h), h]
    have hd : DifferentiableAt ℝ (fun y : E3 => y j) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiable x
    rw [partial_mul_of_diff (evalAt_differentiable P x) hd, hP, hj, pderiv_mul]
    simp [evalAt]

private lemma eval_scaling {P : Poly} {k : ℕ} (hP : IsHomogeneous P k)
    (a : ℝ) (x : Fin 3 → ℝ) : P.eval (fun i => a * x i) = a^k * P.eval x := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin 3, d i = k := by
    have hdeg_eq := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg_eq
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private noncomputable def sNorm (x : E3) : ℝ := ‖x‖^2

private lemma sNorm_diff (x : E3) : DifferentiableAt ℝ sNorm x :=
  (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt

private lemma sNorm_partial (i : Fin 3) (x : E3) :
    partialDeriv3 sNorm i x = 2 * x i := by
  rw [directional_def, show fderiv ℝ sNorm x = 2 • innerSL ℝ x from fderiv_norm_sq_apply x]
  simp [direction, EuclideanSpace.inner_single_right]

private noncomputable def factor (a : ℝ) (x : E3) : ℝ := sNorm x ^ a

private lemma factor_fderiv (a : ℝ) (x : E3) (hx : x ≠ 0) :
    HasFDerivAt (factor a) ((a * (sNorm x)^(a-1)) • (2 • innerSL ℝ x)) x :=
  (hasStrictFDerivAt_norm_sq x).hasFDerivAt.rpow_const
    (Or.inl (pow_ne_zero _ (norm_ne_zero_iff.mpr hx)))

private lemma factor_partial (a : ℝ) (i : Fin 3) (x : E3) (hx : x ≠ 0) :
    partialDeriv3 (factor a) i x = a * factor (a-1) x * (2 * x i) := by
  rw [directional_def, (factor_fderiv a x hx).fderiv]
  simp [factor, direction, EuclideanSpace.inner_single_right]

private lemma factor_partial_twice (a : ℝ) (i : Fin 3) (x : E3) (hx : x ≠ 0) :
    partialDeriv3 (partialDeriv3 (factor a) i) i x =
      a * (a-1) * factor (a-1-1) x * (2*x i)^2 + 2*a*factor (a-1) x := by
  have ho : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have he : partialDeriv3 (factor a) i =ᶠ[nhds x]
      (fun y => a * (factor (a-1) y * (2 * (EuclideanSpace.proj (𝕜 := ℝ) i) y))) :=
    Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy => by
      change _ = a * (factor (a-1) y * (2 * y i))
      rw [factor_partial a i y hy]
      ring
  have hg : DifferentiableAt ℝ (fun y => (2:ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) i) y) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable x).const_mul _
  have hf := (factor_fderiv (a-1) x hx).differentiableAt
  have hi : partialDeriv3 (fun y => 2 * (EuclideanSpace.proj (𝕜 := ℝ) i) y) i x = 2 := by
    rw [directional_def, fderiv_const_mul ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable x)]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    change 2 * partialDeriv3 (fun y : E3 => y i) i x = _
    simp [coord_partial]
  have hf' : DifferentiableAt ℝ (fun y => factor (a-1) y * (2 * (EuclideanSpace.proj (𝕜 := ℝ) i) y)) x :=
    hf.mul hg
  rw [directional_def, he.fderiv_eq, fderiv_const_mul hf']
  rw [ContinuousLinearMap.smul_apply, smul_eq_mul, ← directional_def,
    partial_mul_of_diff hf hg, factor_partial (a-1) i x hx, hi]
  change a * ((a - 1) * factor (a - 1 - 1) x * (2 * x i) * (2 * x i) +
    factor (a - 1) x * 2) = _
  ring

private lemma factor_radial {P : Poly} {k : ℕ} (hP : IsHomogeneous P k)
    (x : E3) (hx : x ≠ 0) :
    radialExtend (restrictPoly P) x = factor (-(k : ℝ)/2) x * evalAt P x := by
  rw [radialExtend, dif_neg hx]
  change P.eval (fun i => (‖x‖⁻¹ • x : E3) i) = _
  change P.eval (fun i => ‖x‖⁻¹ * x i) = _
  rw [eval_scaling hP]
  unfold factor sNorm evalAt
  rw [← Real.rpow_natCast_mul (norm_nonneg _) 2, Nat.cast_ofNat,
    show (2:ℝ) * (-(k : ℝ)/2) = -(k : ℝ) by ring,
    Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]

private lemma partial_twice_radial {P : Poly} {k : ℕ} (hP : IsHomogeneous P k)
    (i : Fin 3) (x : E3) (hx : x ≠ 0) :
    let a : ℝ := -(k : ℝ)/2
    partialDeriv3 (partialDeriv3 (radialExtend (restrictPoly P)) i) i x =
      partialDeriv3 (partialDeriv3 (factor a) i) i x * evalAt P x +
      2 * partialDeriv3 (factor a) i x * evalAt (pderiv i P) x +
      factor a x * evalAt (pderiv i (pderiv i P)) x := by
  let a : ℝ := -(k : ℝ)/2
  let F := radialExtend (restrictPoly P)
  have ho : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hF {y : E3} (hy : y ≠ 0) : F =ᶠ[nhds y] (fun v => factor a v * evalAt P v) :=
    Filter.eventually_of_mem (ho.mem_nhds hy) fun z hz => factor_radial hP z hz
  have he : partialDeriv3 F i =ᶠ[nhds x] (fun v =>
      partialDeriv3 (factor a) i v * evalAt P v +
      factor a v * evalAt (pderiv i P) v) :=
    Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy => by
      rw [directional_def, (hF hy).fderiv_eq, ← directional_def,
        partial_mul_of_diff (factor_fderiv a y hy).differentiableAt (evalAt_differentiable P y),
        partial_evalAt]
  have hF' : DifferentiableAt ℝ (partialDeriv3 (factor a) i) x := by
    have he' : partialDeriv3 (factor a) i =ᶠ[nhds x]
        (fun y => a * factor (a-1) y * (2 * (EuclideanSpace.proj (𝕜 := ℝ) i) y)) :=
      Filter.eventually_of_mem (ho.mem_nhds hx) fun y hy => factor_partial a i y hy
    exact (((factor_fderiv (a-1) x hx).differentiableAt.const_mul a).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable x |>.const_mul 2)).congr_of_eventuallyEq he'
  have hfac := (factor_fderiv a x hx).differentiableAt
  have hp := evalAt_differentiable P x
  have hp' := evalAt_differentiable (pderiv i P) x
  change partialDeriv3 (partialDeriv3 F i) i x = _
  have hp1 : DifferentiableAt ℝ (fun y => partialDeriv3 (factor a) i y * evalAt P y) x :=
    hF'.mul hp
  have hp2 : DifferentiableAt ℝ (fun y => factor a y * evalAt (pderiv i P) y) x :=
    hfac.mul hp'
  rw [directional_def, he.fderiv_eq, fderiv_fun_add hp1 hp2]
  simp only [ContinuousLinearMap.add_apply, ← directional_def,
    partial_mul_of_diff hF' hp i, partial_mul_of_diff hfac hp' i, partial_evalAt]
  ring

theorem eigen_mode {k : ℕ} {P : Poly} (hP : Mode k P) (x : S2) :
    sphereLaplacian (restrictPoly P) x = -((k : ℝ) * ((k : ℝ) + 1)) * restrictPoly P x := by
  let a : ℝ := -(k : ℝ)/2
  have hx : ‖(x : E3)‖ = 1 := by simp
  have hx0 : (x : E3) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hx
    exact zero_ne_one hx
  have ha (b : ℝ) : factor b (x : E3) = 1 := by simp [factor, sNorm, hx]
  have he : ∑ i : Fin 3, (x : E3) i * evalAt (pderiv i P) x =
      (k : ℝ) * evalAt P x := by
    have he := congrArg (MvPolynomial.eval fun i => (x : E3) i) hP.1.sum_X_mul_pderiv
    simpa [evalAt, nsmul_eq_mul] using he
  have hl : ∑ i : Fin 3, evalAt (pderiv i (pderiv i P)) x = 0 := by
    have hh := congrArg (MvPolynomial.eval fun i => (x : E3) i) hP.2
    simpa [evalAt, polyLap] using hh
  have hs : ∑ i : Fin 3, ((x : E3) i)^2 = 1 := by
    simpa [hx] using (EuclideanSpace.real_norm_sq_eq (x : E3)).symm
  unfold sphereLaplacian
  calc
    _ = ∑ i : Fin 3, ((4*a*(a-1)*((x : E3) i)^2 + 2*a)*evalAt P x +
        4*a*((x : E3) i * evalAt (pderiv i P) x) +
        evalAt (pderiv i (pderiv i P)) x) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [partial_twice_radial hP.1 i x hx0]
      change _ = (4*a*(a-1)*((x : E3) i)^2 + 2*a)*evalAt P x + _ + _
      rw [factor_partial_twice _ _ _ hx0, factor_partial _ _ _ hx0]
      simp only [ha]
      change _ = _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hl, he, hs,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num only [Nat.cast_ofNat]
      change (4 * a * (a - 1) * 1 + 6 * a) * evalAt P x +
        4 * a * ((k : ℝ) * evalAt P x) + 0 =
        -((k : ℝ) * ((k : ℝ) + 1)) * evalAt P x
      dsimp [a]
      ring
-- Gaussian orthogonality argument adapted from the local proof of mo-86653.
open WithLp Filter Topology Set
open scoped ENNReal NNReal Pointwise
private noncomputable abbrev σ₀ : Measure S2 := (volume : Measure E3).toSphere

private lemma euler_identity {n : ℕ} {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous n) :
    ∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i p = (n : ℝ) • p := by
  rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin 3, d i = n := by
    have hdeg_eq := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg_eq
  have hterm : ∀ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i (MvPolynomial.monomial d (p.coeff d)) =
      (d i : ℝ) • MvPolynomial.monomial d (p.coeff d) := by
    intro i
    rw [MvPolynomial.pderiv_monomial]
    by_cases hdi : d i = 0
    · simp [hdi]
    · have hadd : d - Finsupp.single i 1 + Finsupp.single i 1 = d := by
        ext j
        by_cases hij : j = i
        · subst hij; simp; omega
        · simp [hij]
      rw [MvPolynomial.X, MvPolynomial.monomial_mul, add_comm (Finsupp.single i 1), hadd, one_mul]
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
  simp_rw [hterm, ← Finset.sum_smul]
  rw [← Nat.cast_sum, hdeg]

private lemma eval_smul_of_isHomogeneous {m : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous m) (r : ℝ) (v : Fin 3 → ℝ) :
    MvPolynomial.eval (r • v) P = r ^ m * MvPolynomial.eval v P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin 3, d i = m := by
    have hdeg_eq := hP (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg_eq
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    hdeg]
  ring

private lemma integrable_pow_mul_exp_neg_half_sq (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * Real.exp (-t ^ 2 / 2)) := by
  have hbase : Integrable (fun t : ℝ => t ^ k * Real.exp (-(1 / 2 : ℝ) * t ^ 2)) := by
    simpa [Real.rpow_natCast] using
      (integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := (k : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  convert hbase using 1
  ext t
  congr 2
  ring

private lemma integrable_poly_mul_exp_neg_half_sq (f : Polynomial ℝ) :
    Integrable (fun t : ℝ => f.eval t * Real.exp (-t ^ 2 / 2)) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
      have : (fun t : ℝ => (p + q).eval t * Real.exp (-t ^ 2 / 2)) =
          (fun t : ℝ => p.eval t * Real.exp (-t ^ 2 / 2)) +
          (fun t : ℝ => q.eval t * Real.exp (-t ^ 2 / 2)) := by
        ext t; simp [Polynomial.eval_add, add_mul]
      rw [this]
      exact hp.add hq
  | monomial n a =>
      have : (fun t : ℝ => (Polynomial.monomial n a).eval t * Real.exp (-t ^ 2 / 2)) =
          fun t : ℝ => a * (t ^ n * Real.exp (-t ^ 2 / 2)) := by
        ext t; simp [Polynomial.eval_monomial]; ring
      rw [this]
      exact (integrable_pow_mul_exp_neg_half_sq n).const_mul a

private lemma gaussian_ibp_1d (f : Polynomial ℝ) :
    ∫ t : ℝ, (Polynomial.derivative f).eval t * Real.exp (-t ^ 2 / 2) =
    ∫ t : ℝ, t * f.eval t * Real.exp (-t ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t => f.eval t * Real.exp (-t ^ 2 / 2)
  let g' : ℝ → ℝ := fun t =>
    (Polynomial.derivative f).eval t * Real.exp (-t ^ 2 / 2) - t * f.eval t * Real.exp (-t ^ 2 / 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s => f.eval s) ((Polynomial.derivative f).eval t) t :=
      f.hasDerivAt t
    have h2 : HasDerivAt (fun s => Real.exp (-s ^ 2 / 2)) (-t * Real.exp (-t ^ 2 / 2)) t := by
      have hpow : HasDerivAt (fun s : ℝ => -s ^ 2 / 2) (-t) t :=
        ((hasDerivAt_pow 2 t).neg.div_const 2).congr_deriv (by ring)
      exact hpow.exp.congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [g']
    ring
  have hint1 : Integrable (fun t : ℝ => (Polynomial.derivative f).eval t * Real.exp (-t ^ 2 / 2)) :=
    integrable_poly_mul_exp_neg_half_sq (Polynomial.derivative f)
  have hint2 : Integrable (fun t : ℝ => t * f.eval t * Real.exp (-t ^ 2 / 2)) := by
    have hxf := integrable_poly_mul_exp_neg_half_sq (Polynomial.X * f)
    convert hxf using 1
    ext t
    simp [Polynomial.eval_mul, Polynomial.eval_X]
  have hzero : ∫ t : ℝ, g' t = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hint1.sub hint2)
      (integrable_poly_mul_exp_neg_half_sq f)
  rw [integral_sub hint1 hint2] at hzero
  linarith

private lemma mvPoly_gaussian_integrable (P : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun x : Fin 3 → ℝ => MvPolynomial.eval x P * Real.exp (-(∑ i : Fin 3, (x i) ^ 2) / 2)) := by
  have hsum : ∀ x : Fin 3 → ℝ,
      Real.exp (-(∑ i : Fin 3, (x i) ^ 2) / 2) = ∏ i : Fin 3, Real.exp (-(x i) ^ 2 / 2) := by
    intro x
    rw [← Real.exp_sum]
    congr 1
    simp [Fin.sum_univ_three]
    ring
  simp_rw [hsum]
  rw [P.as_sum]
  simp only [map_sum, Finset.sum_mul]
  refine integrable_finsetSum _ fun d _ => ?_
  have hmon : (fun x : Fin 3 → ℝ =>
      MvPolynomial.eval x (MvPolynomial.monomial d (P.coeff d)) *
        ∏ i : Fin 3, Real.exp (-(x i) ^ 2 / 2)) =
      fun x : Fin 3 → ℝ =>
        P.coeff d * ∏ i : Fin 3, ((x i) ^ (d i) * Real.exp (-(x i) ^ 2 / 2)) := by
    ext x
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finset.prod_mul_distrib, mul_assoc]
  rw [hmon]
  exact (Integrable.fintype_prod fun i : Fin 3 =>
    integrable_pow_mul_exp_neg_half_sq (d i)).const_mul (P.coeff d)

private lemma gaussian_ibp_3d_pi (P : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    ∫ x : Fin 3 → ℝ, MvPolynomial.eval x (MvPolynomial.pderiv i P) *
      Real.exp (-(∑ j : Fin 3, (x j) ^ 2) / 2) =
    ∫ x : Fin 3 → ℝ, x i * MvPolynomial.eval x P *
      Real.exp (-(∑ j : Fin 3, (x j) ^ 2) / 2) := by
  have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
  rw [← hmp.integral_comp', ← hmp.integral_comp']
  have hsymm : ∀ p : ℝ × (Fin 2 → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm p =
        i.insertNth (α := fun _ => ℝ) p.1 p.2 := fun _ => rfl
  simp_rw [hsymm]
  have hIntL : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      MvPolynomial.eval (i.insertNth (α := fun _ => ℝ) p.1 p.2) (MvPolynomial.pderiv i P) *
        Real.exp (-(∑ j : Fin 3, (i.insertNth (α := fun _ => ℝ) p.1 p.2 j) ^ 2) / 2)) :=
    hmp.integrable_comp_of_integrable (mvPoly_gaussian_integrable (MvPolynomial.pderiv i P))
  have hIntR : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      (i.insertNth (α := fun _ => ℝ) p.1 p.2 i) * MvPolynomial.eval (i.insertNth (α := fun _ => ℝ) p.1 p.2) P *
        Real.exp (-(∑ j : Fin 3, (i.insertNth (α := fun _ => ℝ) p.1 p.2 j) ^ 2) / 2)) := by
    have hXP := hmp.integrable_comp_of_integrable (mvPoly_gaussian_integrable (MvPolynomial.X i * P))
    refine hXP.congr (ae_of_all _ fun p => ?_)
    change (MvPolynomial.eval (i.insertNth (α := fun _ => ℝ) p.1 p.2) (MvPolynomial.X i * P)) *
        Real.exp (-(∑ j : Fin 3, (i.insertNth (α := fun _ => ℝ) p.1 p.2 j) ^ 2) / 2) = _
    rw [map_mul, MvPolynomial.eval_X]
  have hvol : (volume : Measure (ℝ × (Fin 2 → ℝ))) = volume.prod volume := rfl
  rw [hvol, integral_prod_symm _ hIntL, integral_prod_symm _ hIntR]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  let φ : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval (i.insertNth (α := fun _ => Polynomial ℝ) Polynomial.X (fun j => Polynomial.C (y j)))
  have heval : ∀ (Q : MvPolynomial (Fin 3) ℝ) (t : ℝ),
      (φ Q).eval t = MvPolynomial.eval (i.insertNth (α := fun _ => ℝ) t y) Q := by
    intro Q t
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
        simp only [map_mul, Polynomial.eval_mul, hp, φ, MvPolynomial.aeval_X, MvPolynomial.eval_X]
        congr 1
        by_cases hji : j = i
        · subst hji; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp
  have hderiv : ∀ Q : MvPolynomial (Fin 3) ℝ,
      Polynomial.derivative (φ Q) = φ (MvPolynomial.pderiv i Q) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp =>
        simp only [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, MvPolynomial.pderiv_X,
          φ, MvPolynomial.aeval_X, smul_eq_mul]
        by_cases hji : j = i
        · subst hji; simp [add_comm, mul_comm]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp [Fin.succAbove_ne, mul_comm]
  have hexp : ∀ t : ℝ, Real.exp (-(∑ j : Fin 3, (i.insertNth (α := fun _ => ℝ) t y j) ^ 2) / 2) =
      Real.exp (-t ^ 2 / 2) * Real.exp (-(∑ k : Fin 2, (y k) ^ 2) / 2) := by
    intro t
    rw [← Real.exp_add, Fin.sum_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    congr 1
    ring
  simp_rw [hexp, ← heval, ← hderiv P, Fin.insertNth_apply_same, ← mul_assoc]
  rw [integral_mul_const, integral_mul_const]
  congr 1
  exact gaussian_ibp_1d (φ P)

private lemma mvPoly_gaussian_integrable_E3 (P : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun x : E3 => MvPolynomial.eval (ofLp x) P * Real.exp (-‖x‖ ^ 2 / 2)) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hnorm : ∀ x : E3, ‖x‖ ^ 2 = ∑ j : Fin 3, (ofLp x j) ^ 2 := by
    intro x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  exact hmp.integrable_comp_of_integrable (mvPoly_gaussian_integrable P)

private lemma gaussian_ibp_3d (P : MvPolynomial (Fin 3) ℝ) (i : Fin 3) :
    ∫ x : E3, MvPolynomial.eval (ofLp x) (MvPolynomial.pderiv i P) * Real.exp (-‖x‖ ^ 2 / 2) =
    ∫ x : E3, ofLp x i * MvPolynomial.eval (ofLp x) P * Real.exp (-‖x‖ ^ 2 / 2) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hnorm : ∀ x : E3, ‖x‖ ^ 2 = ∑ j : Fin 3, (ofLp x j) ^ 2 := by
    intro x; rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm]
  have h1 := hmp.integral_comp' (g := fun x : Fin 3 → ℝ =>
    MvPolynomial.eval x (MvPolynomial.pderiv i P) * Real.exp (-(∑ j : Fin 3, (x j) ^ 2) / 2))
  have h2 := hmp.integral_comp' (g := fun x : Fin 3 → ℝ =>
    x i * MvPolynomial.eval x P * Real.exp (-(∑ j : Fin 3, (x j) ^ 2) / 2))
  exact h1.trans ((gaussian_ibp_3d_pi P i).trans h2.symm)

private lemma radial_gaussian_pos (m : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ (m + 2) * Real.exp (-r ^ 2 / 2) := by
  have hint : IntegrableOn (fun r : ℝ => r ^ (m + 2) * Real.exp (-r ^ 2 / 2)) (Ioi 0) :=
    (integrable_pow_mul_exp_neg_half_sq (m + 2)).integrableOn
  refine setIntegral_pos_iff_support_of_nonneg_ae ?_ hint |>.mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (pow_nonneg hr.out.le _) (Real.exp_pos _).le
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun r : ℝ => r ^ (m + 2) * Real.exp (-r ^ 2 / 2)) := by
      intro r hr
      exact mul_ne_zero (pow_ne_zero _ hr.out.ne') (Real.exp_pos _).ne'
    rw [Set.inter_eq_right.mpr hsub]
    simp

private lemma integral_homogeneous_gaussian {m : ℕ} {P : MvPolynomial (Fin 3) ℝ}
    (hP : P.IsHomogeneous m) :
    ∫ x : E3, MvPolynomial.eval (ofLp x) P * Real.exp (-‖x‖ ^ 2 / 2) =
      (∫ u : S2, MvPolynomial.eval (ofLp u.1) P ∂σ₀) *
        (∫ r in Ioi (0 : ℝ), r ^ (m + 2) * Real.exp (-r ^ 2 / 2)) := by
  have hEvalHom : ∀ (r : ℝ) (u : E3),
      MvPolynomial.eval (ofLp (r • u)) P = r ^ m * MvPolynomial.eval (ofLp u) P := by
    intro r u
    exact eval_smul_of_isHomogeneous hP r (ofLp u)
  have h1 : ∫ x : E3, MvPolynomial.eval (ofLp x) P * Real.exp (-‖x‖ ^ 2 / 2) =
      ∫ x : ({(0 : E3)}ᶜ : Set E3), MvPolynomial.eval (ofLp x.1) P * Real.exp (-‖x.1‖ ^ 2 / 2)
        ∂((volume : Measure E3).comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl
      (fun x : E3 => MvPolynomial.eval (ofLp x) P * Real.exp (-‖x‖ ^ 2 / 2)),
      restrict_compl_singleton]
  rw [h1]
  have hmp := (volume : Measure E3).measurePreserving_homeomorphUnitSphereProd
  have hdim : Module.finrank ℝ E3 - 1 = 2 := by simp [E3]
  rw [hdim] at hmp
  let F : S2 × Ioi (0 : ℝ) → ℝ := fun p =>
    MvPolynomial.eval (ofLp p.1.1) P * (p.2.1 ^ m * Real.exp (-p.2.1 ^ 2 / 2))
  have hcomp : ∀ x : ({(0 : E3)}ᶜ : Set E3),
      MvPolynomial.eval (ofLp x.1) P * Real.exp (-‖x.1‖ ^ 2 / 2) =
      F (homeomorphUnitSphereProd E3 x) := by
    rintro ⟨x, hx⟩
    have hx0 : x ≠ 0 := hx
    have hnorm : ‖x‖ > 0 := norm_pos_iff.mpr hx0
    have hxs : x = ‖x‖ • (‖x‖⁻¹ • x) := by simp [smul_smul, hnorm.ne']
    have hfst : ((homeomorphUnitSphereProd E3 ⟨x, hx⟩).1 : E3) = ‖x‖⁻¹ • x := by
      simp [homeomorphUnitSphereProd_apply_fst_coe]
    have hsnd : ((homeomorphUnitSphereProd E3 ⟨x, hx⟩).2 : ℝ) = ‖x‖ := by
      simp [homeomorphUnitSphereProd_apply_snd_coe]
    dsimp only [F]
    rw [hfst, hsnd]
    conv_lhs => rw [hxs, hEvalHom]
    rw [← hxs]
    ring
  simp_rw [hcomp]
  rw [hmp.integral_comp (Homeomorph.measurableEmbedding _) F]
  dsimp only [F]
  rw [integral_prod_mul (f := fun u : S2 => MvPolynomial.eval (ofLp u.1) P)
    (g := fun r : Ioi (0 : ℝ) => r.1 ^ m * Real.exp (-r.1 ^ 2 / 2))]
  congr 1
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul (by fun_prop),
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ 2) • (r ^ m * Real.exp (-r ^ 2 / 2)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]
  ring

private lemma harmonic_orthogonal_on_S2 {n k : ℕ} {p q : MvPolynomial (Fin 3) ℝ}
    (hp : Mode n p) (hq : Mode k q) (hne : n ≠ k) :
    ∫ u : S2, MvPolynomial.eval (ofLp u.1) p * MvPolynomial.eval (ofLp u.1) q ∂σ₀ = 0 := by
  have hsum_zero :
      ∑ i : Fin 3, ∫ x : E3,
        MvPolynomial.eval (ofLp x) (MvPolynomial.pderiv i (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p)) *
          Real.exp (-‖x‖ ^ 2 / 2) = 0 := by
    rw [← integral_finsetSum _ (fun i _ => mvPoly_gaussian_integrable_E3 _)]
    have hinner : ∀ x : E3,
        ∑ i : Fin 3, MvPolynomial.eval (ofLp x)
          (MvPolynomial.pderiv i (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p)) *
          Real.exp (-‖x‖ ^ 2 / 2) = 0 := by
      intro x
      rw [← Finset.sum_mul, ← map_sum]
      have hlap : ∑ i : Fin 3, MvPolynomial.pderiv i
          (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p) = 0 := by
        have hstep : ∀ i : Fin 3, MvPolynomial.pderiv i
            (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p) =
            p * MvPolynomial.pderiv i (MvPolynomial.pderiv i q) -
              q * MvPolynomial.pderiv i (MvPolynomial.pderiv i p) := by
          intro i
          simp only [map_sub, Derivation.leibniz, smul_eq_mul]
          ring
        have hqL : (∑ i : Fin 3, pderiv i (pderiv i q)) = 0 := hq.2
        have hpL : (∑ i : Fin 3, pderiv i (pderiv i p)) = 0 := hp.2
        simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum, hqL, hpL, mul_zero, sub_self]
      rw [hlap, map_zero, zero_mul]
    simp_rw [hinner]
    simp
  have hsum_rhs :
      ∑ i : Fin 3, ∫ x : E3,
        MvPolynomial.eval (ofLp x) (MvPolynomial.pderiv i (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p)) *
          Real.exp (-‖x‖ ^ 2 / 2) =
      ((k : ℝ) - n) * ∫ x : E3, MvPolynomial.eval (ofLp x) (p * q) * Real.exp (-‖x‖ ^ 2 / 2) := by
    simp_rw [gaussian_ibp_3d]
    rw [← integral_finsetSum _ (fun i _ => by
      have h := mvPoly_gaussian_integrable_E3 (MvPolynomial.X i * (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p))
      simpa [map_mul, MvPolynomial.eval_X, mul_assoc] using h)]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have halg : ∑ i : Fin 3,
        ofLp x i * MvPolynomial.eval (ofLp x) (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p) =
        ((k : ℝ) - n) * MvPolynomial.eval (ofLp x) (p * q) := by
      have hrewrite : ∑ i : Fin 3,
          ofLp x i * MvPolynomial.eval (ofLp x) (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p) =
          MvPolynomial.eval (ofLp x) (p * (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i q) -
            q * (∑ i : Fin 3, MvPolynomial.X i * MvPolynomial.pderiv i p)) := by
        simp only [map_sub, map_mul, map_sum, MvPolynomial.eval_X, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
      rw [hrewrite, euler_identity hq.1, euler_identity hp.1]
      have hsmul : ∀ (c : ℝ) (Q : MvPolynomial (Fin 3) ℝ),
          MvPolynomial.eval (ofLp x) (c • Q) = c * MvPolynomial.eval (ofLp x) Q := by
        intro c Q
        rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C]
      simp only [map_sub, map_mul, hsmul]
      ring
    show ∑ i : Fin 3, ofLp x i * MvPolynomial.eval (ofLp x) (p * MvPolynomial.pderiv i q - q * MvPolynomial.pderiv i p) *
        Real.exp (-‖x‖ ^ 2 / 2) =
      ((k : ℝ) - n) * (MvPolynomial.eval (ofLp x) (p * q) * Real.exp (-‖x‖ ^ 2 / 2))
    rw [← Finset.sum_mul, halg, mul_assoc]
  rw [hsum_rhs] at hsum_zero
  rw [integral_homogeneous_gaussian (hp.1.mul hq.1)] at hsum_zero
  have hkn : ((k : ℝ) - n) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne.symm)
  have hrad : (∫ r in Ioi (0 : ℝ), r ^ (n + k + 2) * Real.exp (-r ^ 2 / 2)) ≠ 0 :=
    (radial_gaussian_pos (n + k)).ne'
  have hsph0 : ∫ u : S2, MvPolynomial.eval (ofLp u.1) (p * q) ∂σ₀ = 0 := by
    rcases mul_eq_zero.mp hsum_zero with h | h
    · exact absurd h hkn
    · exact (mul_eq_zero.mp h).resolve_right hrad
  simpa only [map_mul] using hsph0
private lemma sphere_point_ne_zero (x : S2) : (x : E3) ≠ 0 := by
  have hx : ‖(x : E3)‖ = 1 := by simp
  intro h
  rw [h, norm_zero] at hx
  exact zero_ne_one hx

private lemma laplacian_as_trace (P : Poly) (x : S2) :
    sphereLaplacian (restrictPoly P) x =
      ∑ i : Fin 3, hessian P x (direction i) (direction i) := by
  have ho : IsOpen ({0}ᶜ : Set E3) := isOpen_compl_singleton
  have hd : DifferentiableAt ℝ (fderiv ℝ (radialExtend (restrictPoly P))) (x : E3) :=
    (((radial_contDiffOn P).fderiv_of_isOpen (m := 1) ho (by norm_num)).contDiffAt
      (ho.mem_nhds (sphere_point_ne_zero x))).differentiableAt (by norm_num)
  unfold sphereLaplacian
  apply Finset.sum_congr rfl
  intro i hi
  change fderiv ℝ (fun y => fderiv ℝ (radialExtend (restrictPoly P)) y (direction i)) (x : E3)
    (direction i) = _
  rw [fderiv_clm_apply hd (differentiableAt_const (direction i))]
  simp [hessian]

private lemma laplacian_sum (P : Poly) (s : Finset ℕ) (Q : ℕ → Poly)
    (hs : ∀ x : S2, restrictPoly P x = ∑ k ∈ s, restrictPoly (Q k) x) (x : S2) :
    sphereLaplacian (restrictPoly P) x = ∑ k ∈ s, sphereLaplacian (restrictPoly (Q k)) x := by
  simp only [laplacian_as_trace, hessian_sum P s Q hs x (sphere_point_ne_zero x),
    ContinuousLinearMap.sum_apply]
  exact Finset.sum_comm

private lemma restrictPoly_continuous (P : Poly) : Continuous (restrictPoly P) :=
  (MvPolynomial.continuous_eval P).comp
    ((continuous_pi fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).comp
      continuous_subtype_val)

private lemma integrable_isContinuous (f : S2 → ℝ) (hf : Continuous f) :
    Integrable f σ₀ := by
  letI : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E3) 1)
  have h := ContinuousOn.integrableOn_compact (μ := σ₀) (K := (Set.univ : Set S2))
    isCompact_univ hf.continuousOn
  simpa only [integrableOn_univ] using h

private lemma orthogonal_sum_sq (s : Finset ℕ) (Q : ℕ → Poly)
    (hQ : ∀ k ∈ s, Mode k (Q k)) (c : ℕ → ℝ) :
    (∫ x : S2, (∑ k ∈ s, c k * restrictPoly (Q k) x)^2 ∂σ₀) =
      ∑ k ∈ s, (c k)^2 * energy (Q k) := by
  classical
  let f (k : ℕ) : S2 → ℝ := fun x => c k * restrictPoly (Q k) x
  have hf : ∀ k, Continuous (f k) := fun k => continuous_const.mul (restrictPoly_continuous _)
  have hint : ∀ i j, Integrable (fun x => f i x * f j x) σ₀ :=
    fun i j => integrable_isContinuous _ ((hf i).mul (hf j))
  calc
    _ = ∫ x : S2, ∑ i ∈ s, ∑ j ∈ s, f i x * f j x ∂σ₀ := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp only [f, pow_two, Finset.sum_mul_sum]
    _ = ∑ i ∈ s, ∑ j ∈ s, ∫ x : S2, f i x * f j x ∂σ₀ := by
      rw [integral_finsetSum s (fun i _ => integrable_finsetSum s (fun j _ => hint i j))]
      exact Finset.sum_congr rfl fun i _ => integral_finsetSum s (fun j _ => hint i j)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single i]
      · unfold energy
        change (∫ x : S2, f i x * f i x ∂σ₀) = _
        rw [show (fun x : S2 => f i x * f i x) =
            (fun x : S2 => (c i)^2 * (restrictPoly (Q i) x)^2) by
          funext x; dsimp [f]; ring, integral_const_mul]
      · intro j hj hji
        rw [show (fun x : S2 => f i x * f j x) =
            (fun x : S2 => (c i * c j) * (restrictPoly (Q i) x * restrictPoly (Q j) x)) by
          funext x; dsimp [f]; ring, integral_const_mul]
        rw [show (∫ x : S2, restrictPoly (Q i) x * restrictPoly (Q j) x ∂σ₀) = 0 from
          harmonic_orthogonal_on_S2 (hQ i hi) (hQ j hj) hji.symm, mul_zero]
      · exact fun h => (h hi).elim

theorem spectral_energy : H2 := by
  intro P s Q hQ hP
  let rate : ℕ → ℝ := fun k => -((k : ℝ) * ((k : ℝ) + 1))
  have he : ∀ k ∈ s, ∀ x : S2,
      sphereLaplacian (restrictPoly (Q k)) x = rate k * restrictPoly (Q k) x :=
    fun k hk => eigen_mode (hQ k hk)
  have h1 (x : S2) : sphereLaplacian (restrictPoly P) x =
      ∑ k ∈ s, rate k * restrictPoly (Q k) x :=
    (laplacian_sum P s Q hP x).trans (Finset.sum_congr rfl fun k hk => he k hk x)
  let R := fun k => C (rate k) * Q k
  have hr (k : ℕ) (hk : k ∈ s) : Mode k (R k) := by
    refine ⟨(hQ k hk).1.C_mul _, ?_⟩
    simp only [polyLap, R, pderiv_C_mul, ← Finset.mul_sum]
    change C (rate k) * polyLap (Q k) = 0
    rw [(hQ k hk).2, mul_zero]
  have hR (k : ℕ) (x : S2) : restrictPoly (R k) x = rate k * restrictPoly (Q k) x := by
    simp [restrictPoly, R]
  let L := ∑ k ∈ s, R k
  have hL (x : S2) : restrictPoly L x = ∑ k ∈ s, restrictPoly (R k) x := by
    simp [restrictPoly, L, map_sum]
  have hEq : sphereLaplacian (restrictPoly P) = restrictPoly L := by
    funext x
    rw [h1, hL]
    simp only [hR]
  have h2 (x : S2) : sphereLaplacian (sphereLaplacian (restrictPoly P)) x =
      ∑ k ∈ s, (rate k)^2 * restrictPoly (Q k) x := by
    rw [hEq, laplacian_sum L s R hL]
    apply Finset.sum_congr rfl
    intro k hk
    rw [eigen_mode (hr k hk), hR]
    change rate k * (rate k * restrictPoly (Q k) x) = _
    ring
  change (∑ k ∈ s, weight k * energy (Q k)) ≤ _
  unfold sphereH4NormSq
  simp_rw [hP, h1, h2]
  have hcont (c : ℕ → ℝ) : Continuous
      (fun x : S2 => (∑ k ∈ s, c k * restrictPoly (Q k) x)^2) :=
    (continuous_finset_sum _ fun k _ => (continuous_const.mul (restrictPoly_continuous _))).pow 2
  have hi (c : ℕ → ℝ) : Integrable (fun x : S2 =>
      (∑ k ∈ s, c k * restrictPoly (Q k) x)^2) σ₀ :=
    integrable_isContinuous _ (hcont c)
  have h0 : (∫ x : S2, (∑ k ∈ s, restrictPoly (Q k) x)^2 ∂σ₀) =
      ∑ k ∈ s, energy (Q k) := by
    simpa using orthogonal_sum_sq s Q hQ (fun _ => 1)
  have hi0 : Integrable (fun x : S2 => (∑ k ∈ s, restrictPoly (Q k) x)^2) σ₀ := by
    simpa using hi (fun _ => 1)
  let f0 : S2 → ℝ := fun x => (∑ k ∈ s, restrictPoly (Q k) x)^2
  let f1 : S2 → ℝ := fun x => (∑ k ∈ s, rate k * restrictPoly (Q k) x)^2
  let f2 : S2 → ℝ := fun x => (∑ k ∈ s, (rate k)^2 * restrictPoly (Q k) x)^2
  change _ ≤ ∫ x : S2, (f0 + f1) x + f2 x ∂σ₀
  have e0 : (∫ x : S2, f0 x ∂σ₀) = _ := h0
  have e1 : (∫ x : S2, f1 x ∂σ₀) = _ := orthogonal_sum_sq s Q hQ rate
  have e2 : (∫ x : S2, f2 x ∂σ₀) = _ := orthogonal_sum_sq s Q hQ (fun k => (rate k)^2)
  rw [integral_add (hi0.add (hi rate)) (hi (fun k => (rate k)^2)),
    integral_add' hi0 (hi rate), e0, e1, e2]
  apply le_of_eq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by dsimp [weight, rate]; ring
private noncomputable def moment (m : ℕ) : ℝ := ∫ r in Ioi (0 : ℝ), r ^ m * Real.exp (-r ^ 2 / 2)

private lemma gaussian_even_half (m : ℕ) :
    (∫ r : ℝ, r ^ (2*m) * Real.exp (-r ^ 2 / 2)) = 2 * moment (2*m) := by
  let f : ℝ → ℝ := fun r => r ^ (2*m) * Real.exp (-r ^ 2 / 2)
  have hint : Integrable f := integrable_pow_mul_exp_neg_half_sq _
  have he : (fun x => f (-x)) = f := by
    funext x
    simp [f, pow_mul]
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint
  rw [compl_Ioi] at hsplit
  have hneg : (∫ r in Iic (0 : ℝ), f r) = (∫ r in Ioi (0 : ℝ), f r) := by
    simpa only [neg_zero, he] using (integral_comp_neg_Ioi 0 f).symm
  rw [hneg] at hsplit
  change (∫ r : ℝ, f r) = _
  rw [← hsplit, two_mul]
  rfl

private lemma moment_recurrence (m : ℕ) :
    moment (2*m + 2) = (2*(m : ℝ) + 1) * moment (2*m) := by
  have h := gaussian_ibp_1d ((Polynomial.X : Polynomial ℝ)^(2*m+1))
  simp only [Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_natCast, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  simp_rw [mul_assoc] at h
  rw [integral_const_mul, gaussian_even_half] at h
  have he (x : ℝ) : x * (x^(2*m+1) * Real.exp (-x^2/2)) =
      x^(2*(m+1)) * Real.exp (-x^2/2) := by
    rw [show 2*(m+1) = 2*m+1+1 by omega, pow_succ]
    ring
  simp_rw [he] at h
  rw [gaussian_even_half, show 2*(m+1) = 2*m+2 by omega] at h
  linarith

private lemma gradient_gaussian {k : ℕ} {P : Poly} (hP : Mode k P) :
    (∫ x : E3, (∑ i : Fin 3, (evalAt (pderiv i P) x)^2) * Real.exp (-‖x‖^2/2)) =
      (k : ℝ) * ∫ x : E3, (evalAt P x)^2 * Real.exp (-‖x‖^2/2) := by
  have h := fun i : Fin 3 => gaussian_ibp_3d (P * pderiv i P) i
  have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 3))) rfl (fun i _ => h i)
  rw [← integral_finsetSum _ (fun i _ => mvPoly_gaussian_integrable_E3 _)] at hsum
  have hIR (i : Fin 3) : Integrable (fun x : E3 =>
      x i * evalAt (P * pderiv i P) x * Real.exp (-‖x‖^2/2)) := by
    convert mvPoly_gaussian_integrable_E3 (X i * (P * pderiv i P)) using 1
    funext x
    change x i * MvPolynomial.eval (ofLp x) (P * pderiv i P) * Real.exp (-‖x‖^2/2) = _
    conv_rhs => rw [MvPolynomial.eval_mul, MvPolynomial.eval_X]
  change (∫ x : E3, ∑ i : Fin 3,
    evalAt (pderiv i (P * pderiv i P)) x * Real.exp (-‖x‖^2/2)) =
      ∑ i : Fin 3, ∫ x : E3, x i * evalAt (P * pderiv i P) x *
        Real.exp (-‖x‖^2/2) at hsum
  rw [← integral_finsetSum _ (fun i _ => hIR i)] at hsum
  rw [← integral_const_mul]
  have hE (x : E3) : ∑ i : Fin 3, x i * evalAt (pderiv i P) x = (k : ℝ) * evalAt P x := by
    have he := congrArg (MvPolynomial.eval x.ofLp) hP.1.sum_X_mul_pderiv
    simpa [evalAt, nsmul_eq_mul] using he
  have hL (x : E3) : ∑ i : Fin 3, evalAt (pderiv i (pderiv i P)) x = 0 := by
    have he := congrArg (MvPolynomial.eval x.ofLp) hP.2
    simpa [evalAt, polyLap] using he
  have hl (x : E3) : (∑ i : Fin 3, evalAt (pderiv i (P * pderiv i P)) x) =
      ∑ i : Fin 3, (evalAt (pderiv i P) x)^2 := by
    simp only [evalAt, pderiv_mul, map_add, map_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [show (∑ i : Fin 3, (MvPolynomial.eval fun j => x j) (pderiv i (pderiv i P))) =
      0 from hL x, mul_zero, add_zero]
    simp [pow_two]
  have hr (x : E3) : (∑ i : Fin 3, x i * evalAt (P * pderiv i P) x) =
      (k : ℝ) * (evalAt P x)^2 := by
    calc
      _ = evalAt P x * (∑ i : Fin 3, x i * evalAt (pderiv i P) x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [evalAt, map_mul]; ring
      _ = _ := by rw [hE]; ring
  simp_rw [← Finset.sum_mul, hl, hr] at hsum
  simpa only [mul_assoc] using hsum

private lemma energy_gradient {k : ℕ} {P : Poly} (hP : Mode k P) :
    (∑ i : Fin 3, energy (pderiv i P)) =
      (k : ℝ) * (2*(k : ℝ)+1) * energy P := by
  cases k with
  | zero =>
    have hz : P = C (P.coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous (p := P)).mpr hP.1)
    rw [hz]
    simp [energy, restrictPoly]
  | succ k =>
    have hh := gradient_gaussian hP
    simp_rw [Finset.sum_mul] at hh
    have hGa (Q : Poly) (n : ℕ) (hn : Q.IsHomogeneous n) :
        (∫ x : E3, (evalAt Q x)^2 * Real.exp (-‖x‖^2/2)) = energy Q * moment (2*n+2) := by
      have he := integral_homogeneous_gaussian (hn.mul hn)
      simpa [evalAt, energy, restrictPoly, moment, pow_two, two_mul] using he
    rw [integral_finsetSum _ (fun i _ => by
        simpa [evalAt, pow_two] using mvPoly_gaussian_integrable_E3 (pderiv i P * pderiv i P)),
      hGa P (k+1) hP.1] at hh
    have hker (i : Fin 3) : (pderiv i P).IsHomogeneous k := by simpa using hP.1.pderiv (i := i)
    simp_rw [hGa _ k (hker _), ← Finset.sum_mul, moment_recurrence (k+1)] at hh
    have hm : moment (2*k+2) ≠ 0 := (radial_gaussian_pos (2*k)).ne'
    apply mul_right_cancel₀ hm
    convert hh using 1 <;> ring
private noncomputable def coefficientIndex (n : ℕ) (i : Fin 2 × Fin (n+1)) : Fin 3 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![i.1.val, i.2.val, n - (i.1.val + i.2.val)]

private noncomputable def modeCoefficients (n : ℕ) : (modes n) →ₗ[ℝ] ((Fin 2 × Fin (n+1)) → ℝ) where
  toFun P i := (P : Poly).coeff (coefficientIndex n i)
  map_add' P Q := by
    funext i
    exact coeff_add _ _ _
  map_smul' c P := by
    funext i
    exact coeff_smul _ _ _

private lemma modeCoefficients_kernel (n : ℕ) (P : modes n)
    (hzero : modeCoefficients n P = 0) : P = 0 := by
  classical
  have hP : Mode n (P : Poly) := P.property
  have ht (i : Fin 2 × Fin (n+1)) : (P : Poly).coeff (coefficientIndex n i) = 0 :=
    congrFun hzero i
  have hz (a : ℕ) : ∀ d : Fin 3 →₀ ℕ, d 0 = a → (P : Poly).coeff d = 0 := by
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro d hd
      by_cases hdeg : d.degree = n
      · by_cases hlow : a < 2
        · have hn : d 0 + d 1 + d 2 = n := by
            have hsum : d.sum (fun _ b => b) = n := hdeg
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at hsum
            exact hsum
          let i : Fin 2 × Fin (n+1) := (⟨d 0, by omega⟩, ⟨d 1, by omega⟩)
          have he : coefficientIndex n i = d := by
            ext j
            fin_cases j <;> simp [coefficientIndex, i]
            omega
          rw [← he]
          exact ht i
        · let m := d - Finsupp.single (0 : Fin 3) 2
          have hL : (∑ j : Fin 3, pderiv j (pderiv j (P : Poly))) = 0 := hP.2
          have he := congrArg (MvPolynomial.coeff m) hL
          simp only [Fin.sum_univ_three, coeff_add, coeff_zero, coeff_pderiv] at he
          have hcancel : m + Finsupp.single 0 1 + Finsupp.single 0 1 = d := by
            ext j
            by_cases hj : j = 0
            · subst j
              simp [m]
              omega
            · simp [m, Finsupp.single_eq_of_ne hj]
          have hl (j : Fin 3) (hj : j ≠ 0) :
              (P : Poly).coeff (m + Finsupp.single j 1 + Finsupp.single j 1) = 0 := by
            let e : Fin 3 →₀ ℕ := m + Finsupp.single j 1 + Finsupp.single j 1
            apply ih (e 0) _ e rfl
            simp [e, m, Finsupp.single_eq_of_ne (Ne.symm hj)]
            omega
          rw [hcancel, hl 1 (by decide), hl 2 (by decide)] at he
          simp only [zero_mul, add_zero] at he
          exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by positivity))).resolve_right
            (by positivity)
      · exact hP.1.coeff_eq_zero hdeg
  apply Subtype.ext
  ext d
  exact (hz (d 0) d rfl).trans (coeff_zero d).symm

private lemma modeCoefficients_injective (n : ℕ) : Function.Injective (modeCoefficients n) := by
  intro P Q h
  apply sub_eq_zero.mp
  apply modeCoefficients_kernel
  rw [map_sub, h, sub_self]

private lemma modes_finite (n : ℕ) : Module.Finite ℝ (modes n) :=
  Module.Finite.of_injective (modeCoefficients n) (modeCoefficients_injective n)

private lemma modes_finrank_le (n : ℕ) : Module.finrank ℝ (modes n) ≤ 2 * (n+1) := by
  have h := LinearMap.finrank_le_finrank_of_injective (modeCoefficients_injective n)
  simpa [Module.finrank_pi] using h
open scoped RealInnerProductSpace
open Matrix

private def rotVec (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ) (u : E3) : E3 :=
  toLp 2 (ϑ.1.mulVec (ofLp u))

private lemma orthogonal_mul_transpose (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ) :
    ϑ.1 * ϑ.1ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp ϑ.2

private lemma orthogonal_transpose_mul (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ) :
    ϑ.1ᵀ * ϑ.1 = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp ϑ.2

private lemma inner_rotVec (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ) (x y : E3) :
    ⟪rotVec ϑ x, rotVec ϑ y⟫ = ⟪x, y⟫ := by
  have hO := orthogonal_transpose_mul ϑ
  simp only [rotVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hO,
    Matrix.one_mulVec]

private lemma norm_rotVec (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ) (x : E3) :
    ‖rotVec ϑ x‖ = ‖x‖ := by
  have h := inner_rotVec ϑ x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

private def rotLinearIsometryEquiv (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ) :
    E3 ≃ₗᵢ[ℝ] E3 where
  toFun := rotVec ϑ
  invFun := rotVec ϑ⁻¹
  map_add' x y := by
    ext i
    simp [rotVec, Matrix.mulVec_add]
  map_smul' c x := by
    ext i
    simp [rotVec, Matrix.mulVec_smul]
  left_inv x := by
    have hO := orthogonal_transpose_mul ϑ
    ext i
    change ((ϑ.1ᵀ).mulVec (ϑ.1.mulVec (ofLp x))) i = (ofLp x) i
    rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  right_inv x := by
    have hO := orthogonal_mul_transpose ϑ
    ext i
    change (ϑ.1.mulVec ((ϑ.1ᵀ).mulVec (ofLp x))) i = (ofLp x) i
    rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  norm_map' := norm_rotVec ϑ

private def rotSphere (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ) : S2 ≃ₜ S2 where
  toFun u := ⟨rotVec ϑ u.1, by simp [norm_rotVec, mem_sphere_zero_iff_norm.mp u.2]⟩
  invFun u := ⟨rotVec ϑ⁻¹ u.1, by simp [norm_rotVec, mem_sphere_zero_iff_norm.mp u.2]⟩
  left_inv u := Subtype.ext ((rotLinearIsometryEquiv ϑ).left_inv u.1)
  right_inv u := Subtype.ext ((rotLinearIsometryEquiv ϑ).right_inv u.1)
  continuous_toFun :=
    ((rotLinearIsometryEquiv ϑ).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((rotLinearIsometryEquiv ϑ).symm.continuous.comp continuous_subtype_val).subtype_mk _

private lemma measurePreserving_rotSphere_σ₀ (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ) :
    MeasurePreserving (rotSphere ϑ).toMeasurableEquiv σ₀ σ₀ := by
  refine ⟨(rotSphere ϑ).toMeasurableEquiv.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (rotSphere ϑ).toMeasurableEquiv.measurable hs]
  have hpre : MeasurableSet ((rotSphere ϑ).toMeasurableEquiv ⁻¹' s) :=
    (rotSphere ϑ).toMeasurableEquiv.measurable hs
  rw [σ₀, Measure.toSphere_apply' _ hpre, Measure.toSphere_apply' _ hs]
  congr 1
  let e := (rotLinearIsometryEquiv ϑ).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (volume : Measure E3) volume :=
    (rotLinearIsometryEquiv ϑ).measurePreserving
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' ((rotSphere ϑ).toMeasurableEquiv ⁻¹' s)) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    constructor
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, rfl⟩
      refine ⟨r, hr, rotVec ϑ u.1, ⟨rotSphere ϑ u, hu, rfl⟩, ?_⟩
      change r • rotVec ϑ u.1 = rotLinearIsometryEquiv ϑ (r • u.1)
      rw [map_smul]; rfl
    · rintro ⟨r, hr, y, ⟨u, hu, rfl⟩, hxy⟩
      refine ⟨r, hr, (rotSphere ϑ).symm u, ⟨(rotSphere ϑ).symm u, by simpa using hu, rfl⟩, ?_⟩
      apply (rotLinearIsometryEquiv ϑ).injective
      change rotLinearIsometryEquiv ϑ (r • (rotSphere ϑ).symm u) = e x
      rw [map_smul, ← hxy]
      change r • rotVec ϑ (rotVec ϑ⁻¹ u.1) = r • u.1
      congr 1
      exact (rotLinearIsometryEquiv ϑ).right_inv u.1
  rw [hset]
  exact hmp.measure_preimage_equiv _

private noncomputable def rotAlgHom (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ) :
    MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval (fun i : Fin 3 => ∑ j : Fin 3, MvPolynomial.C (ϑ.1 i j) * MvPolynomial.X j)

private lemma eval_rotAlgHom (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ)
    (p : MvPolynomial (Fin 3) ℝ) (x : E3) :
    MvPolynomial.eval (ofLp x) (rotAlgHom ϑ p) = MvPolynomial.eval (ofLp (rotVec ϑ x)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rotAlgHom]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, hp, MvPolynomial.eval_X]
      congr 1
      simp [rotAlgHom, rotVec, Matrix.mulVec, dotProduct, map_sum]

private lemma isHomogeneous_rotAlgHom {n : ℕ} (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ)
    {p : MvPolynomial (Fin 3) ℝ} (hp : p.IsHomogeneous n) :
    (rotAlgHom ϑ p).IsHomogeneous n := by
  have hlin : ∀ i : Fin 3,
      (∑ j : Fin 3, MvPolynomial.C (ϑ.1 i j) * MvPolynomial.X j : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 := by
    intro i
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
    simpa using (MvPolynomial.isHomogeneous_C (Fin 3) (ϑ.1 i j)).mul (MvPolynomial.isHomogeneous_X ℝ j)
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hdeg : ∑ i : Fin 3, d i = n := by
    have hdeg_eq := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg_eq
  rw [rotAlgHom, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have hprod : (∏ i : Fin 3, (∑ j : Fin 3, MvPolynomial.C (ϑ.1 i j) * MvPolynomial.X j) ^ d i).IsHomogeneous
      (∑ i : Fin 3, d i) := by
    simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
      (fun i : Fin 3 => (∑ j : Fin 3, MvPolynomial.C (ϑ.1 i j) * MvPolynomial.X j) ^ d i)
      (fun i => d i) (fun i _ => by simpa using (hlin i).pow (d i))
  rw [hdeg] at hprod
  simpa [Algebra.smul_def] using (MvPolynomial.isHomogeneous_C (Fin 3) (p.coeff d)).mul hprod

private lemma pderiv_rotAlgHom (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ)
    (p : MvPolynomial (Fin 3) ℝ) (k : Fin 3) :
    MvPolynomial.pderiv k (rotAlgHom ϑ p) =
      ∑ i : Fin 3, MvPolynomial.C (ϑ.1 i k) * rotAlgHom ϑ (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rotAlgHom]
  | add p q hp hq =>
      simp only [map_add, hp, hq]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
  | mul_X p m hp =>
      have hderiv_lin : MvPolynomial.pderiv k (rotAlgHom ϑ (MvPolynomial.X m)) =
          MvPolynomial.C (ϑ.1 m k) := by
        simp only [rotAlgHom, MvPolynomial.aeval_X, map_sum]
        have : ∀ j : Fin 3, MvPolynomial.pderiv k (MvPolynomial.C (ϑ.1 m j) * MvPolynomial.X j) =
            if j = k then MvPolynomial.C (ϑ.1 m k) else 0 := by
          intro j
          rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk]
        simp_rw [this]
        simp
      rw [map_mul, Derivation.leibniz, hp, hderiv_lin]
      simp only [smul_eq_mul, Derivation.leibniz, MvPolynomial.pderiv_X, map_add, map_mul]
      have hsum : ∑ i : Fin 3, MvPolynomial.C (ϑ.1 i k) *
          (rotAlgHom ϑ p * rotAlgHom ϑ (Pi.single (M := fun _ => MvPolynomial (Fin 3) ℝ) i 1 m) +
           rotAlgHom ϑ (MvPolynomial.X m) * rotAlgHom ϑ (MvPolynomial.pderiv i p)) =
          MvPolynomial.C (ϑ.1 m k) * rotAlgHom ϑ p +
          rotAlgHom ϑ (MvPolynomial.X m) * ∑ i : Fin 3, MvPolynomial.C (ϑ.1 i k) * rotAlgHom ϑ (MvPolynomial.pderiv i p) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_eq_single m]
          · simp
          · intro i _ him; simp [Pi.single_eq_of_ne (Ne.symm him)]
          · intro hm; exact absurd (Finset.mem_univ m) hm
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
      rw [hsum]
      ring

private lemma isHarmonicHomogeneousPoly_rotAlgHom {n : ℕ}
    (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ) {p : MvPolynomial (Fin 3) ℝ}
    (hp : Mode n p) :
    Mode n (rotAlgHom ϑ p) := by
  refine ⟨isHomogeneous_rotAlgHom ϑ hp.1, ?_⟩
  have hO := orthogonal_mul_transpose ϑ
  calc ∑ k : Fin 3, MvPolynomial.pderiv k (MvPolynomial.pderiv k (rotAlgHom ϑ p))
      = ∑ k : Fin 3, ∑ i : Fin 3, MvPolynomial.C (ϑ.1 i k) *
          (∑ j : Fin 3, MvPolynomial.C (ϑ.1 j k) * rotAlgHom ϑ (MvPolynomial.pderiv j (MvPolynomial.pderiv i p))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pderiv_rotAlgHom, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul, pderiv_rotAlgHom]
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
          MvPolynomial.C (∑ k : Fin 3, ϑ.1 i k * ϑ.1 j k) *
            rotAlgHom ϑ (MvPolynomial.pderiv j (MvPolynomial.pderiv i p)) := by
        simp_rw [Finset.mul_sum, ← mul_assoc, ← map_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, map_sum]
    _ = ∑ i : Fin 3, rotAlgHom ϑ (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdot : ∀ j : Fin 3, (∑ k : Fin 3, ϑ.1 i k * ϑ.1 j k) = if i = j then 1 else 0 := by
          intro j
          have hij := congrFun (congrFun hO i) j
          simpa [Matrix.mul_apply, Matrix.one_apply] using hij
        simp_rw [hdot]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = rotAlgHom ϑ (∑ i : Fin 3, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
        rw [map_sum]
    _ = 0 := by rw [show (∑ i : Fin 3, pderiv i (pderiv i p)) = 0 from hp.2, map_zero]

private lemma rotVec_transitive (u v : S2) :
    ∃ ϑ : Matrix.orthogonalGroup (Fin 3) ℝ, rotVec ϑ u = (v : E3) := by
  have h : ‖(u : E3)‖ = ‖(v : E3)‖ := by simp
  let L := (ℝ ∙ ((u : E3) - (v : E3)))ᗮ
  let e : E3 ≃ₗᵢ[ℝ] E3 := L.reflection
  have he : e u = (v : E3) := Submodule.reflection_sub h
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let A : Matrix.orthogonalGroup (Fin 3) ℝ :=
    ⟨b.toBasis.toMatrix (b.map e), b.toMatrix_orthonormalBasis_mem_orthogonal (b.map e)⟩
  refine ⟨A, ?_⟩
  have heA (x : E3) : rotVec A x = e x := by
    have hb := (b.map e).toBasis.toMatrix_mulVec_repr b.toBasis (e x)
    apply WithLp.ofLp_injective
    have h₁ : ((b.map e).toBasis.repr (e x) : Fin 3 → ℝ) = ofLp x := by
      funext j
      simp [b]
    have h₂ : (b.toBasis.repr (e x) : Fin 3 → ℝ) = ofLp (e x) := by
      funext j
      simp [b]
    rw [h₁, h₂] at hb
    exact hb
  rw [heA, he]

private lemma energy_rotAlgHom (ϑ : Matrix.orthogonalGroup (Fin 3) ℝ) (P : Poly) :
    energy (rotAlgHom ϑ P) = energy P := by
  have h := (measurePreserving_rotSphere_σ₀ ϑ).integral_comp'
    (g := fun x => (restrictPoly P x)^2)
  change (∫ x : S2, (P.eval (ofLp (rotVec ϑ x)))^2 ∂σ₀) = energy P at h
  simpa only [energy, restrictPoly, eval_rotAlgHom] using h
private lemma modes_eq_zero_of_restrict_eq_zero {n : ℕ} {P : Poly} (hP : Mode n P)
    (hz : ∀ x : S2, restrictPoly P x = 0) : P = 0 := by
  apply hP.1.eq_zero_of_forall_eval_eq_zero
  intro x
  by_cases hx : x = 0
  · subst x
    let u : E3 := direction 0
    have hu : ‖u‖ = 1 := by simp [u, direction]
    let v : S2 := ⟨u, by simpa using hu⟩
    have he := eval_scaling hP.1 0 (fun i => (v : E3) i)
    rw [show (fun i : Fin 3 => (0 : ℝ) * (v : E3) i) = (0 : Fin 3 → ℝ) by
      funext i; simp, show P.eval (fun i => (v : E3) i) = 0 from hz v, mul_zero] at he
    exact he
  · let y : E3 := toLp 2 x
    have hy : y ≠ 0 := by
      intro h
      exact hx (congrArg ofLp h)
    let u : S2 := ⟨‖y‖⁻¹ • y, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)⟩
    have hys : y = ‖y‖ • (u : E3) := by simp [u, smul_smul, norm_ne_zero_iff.mpr hy]
    have he := eval_scaling hP.1 ‖y‖ (fun i => (u : E3) i)
    have hs : (fun i => ‖y‖ * (u : E3) i) = x := by
      funext i
      exact congrArg (fun v : E3 => v i) hys.symm
    rw [hs, show P.eval (fun i => (u : E3) i) = 0 from hz u, mul_zero] at he
    exact he

private lemma mode_energy_definite {n : ℕ} (P : modes n) (hP : energy P = 0) : P = 0 := by
  apply Subtype.ext
  apply modes_eq_zero_of_restrict_eq_zero (show Mode n (P : Poly) from P.property)
  intro x
  by_contra hx
  let U : Set S2 := {y | 0 < (restrictPoly (P : Poly) y)^2}
  have hU : IsOpen U := isOpen_lt continuous_const ((restrictPoly_continuous _).pow 2)
  have hm : σ₀ U ≠ 0 := hU.measure_ne_zero _ ⟨x, sq_pos_of_ne_zero hx⟩
  have hsub : U ⊆ Function.support (fun y => (restrictPoly (P : Poly) y)^2) :=
    fun _ hy => ne_of_gt hy
  have hs : σ₀ (Function.support (fun y => (restrictPoly (P : Poly) y)^2)) ≠ 0 := by
    intro h
    exact hm (measure_mono_null hsub h)
  have hpos := (integral_pos_iff_support_of_nonneg
    (fun y => sq_nonneg (restrictPoly (P : Poly) y))
    (integrable_isContinuous _ ((restrictPoly_continuous _).pow 2))).mpr (pos_iff_ne_zero.mpr hs)
  exact hpos.ne' hP

private noncomputable def sphereCore (n : ℕ) : InnerProductSpace.Core ℝ (modes n) where
  inner P Q := ∫ x : S2, restrictPoly P x * restrictPoly Q x ∂σ₀
  conj_inner_symm P Q := by
    simp only [RCLike.conj_to_real]
    exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  re_inner_nonneg P := integral_nonneg fun x => mul_self_nonneg _
  add_left P Q R := by
    have h (T : modes n) := integrable_isContinuous _ ((restrictPoly_continuous (T : Poly)).mul
      (restrictPoly_continuous (R : Poly)))
    change (∫ x : S2, restrictPoly ((P : Poly) + (Q : Poly)) x * restrictPoly R x ∂σ₀) = _
    simp only [restrictPoly, map_add, add_mul]
    exact integral_add (h P) (h Q)
  smul_left P Q a := by
    change (∫ x : S2, restrictPoly (a • (P : Poly)) x * restrictPoly Q x ∂σ₀) = _
    simp only [restrictPoly, smul_eq_C_mul, map_mul, eval_C, mul_assoc, integral_const_mul,
      RCLike.conj_to_real]
  definite P hP := mode_energy_definite P (by simpa only [energy, pow_two] using hP)

set_option maxHeartbeats 1200000 in
private lemma evaluated_basis_bound (n : ℕ) :
    ∀ (P : Poly), Mode n P → ∀ x : S2,
      |restrictPoly P x| ≤ Real.sqrt ((2*(n : ℝ)+2) / (σ₀.real Set.univ)) *
        Real.sqrt (energy P) := by
  letI : Module.Finite ℝ (modes n) := modes_finite n
  letI : InnerProductSpace.Core ℝ (modes n) := sphereCore n
  letI : NormedAddCommGroup (modes n) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ (modes n) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ (modes n))
  let b := stdOrthonormalBasis ℝ (modes n)
  let N := Module.finrank ℝ (modes n)
  let S := fun x : S2 => ∑ i : Fin N, (restrictPoly (b i) x)^2
  have hS (x : S2) : 0 ≤ S x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm (P : modes n) : ‖P‖^2 = energy P := by
    have he := (real_inner_self_eq_norm_sq P).symm
    change ‖P‖^2 = ∫ x : S2, restrictPoly P x * restrictPoly P x ∂σ₀ at he
    simpa only [energy, pow_two] using he
  have hsum (P : modes n) (x : S2) :
      restrictPoly P x = ∑ i : Fin N, b.repr P i * restrictPoly (b i) x := by
    have he := congrArg (fun U : modes n => restrictPoly U x) (b.sum_repr P)
    simpa only [Submodule.coe_sum, restrictPoly, map_sum, Submodule.coe_smul,
      smul_eq_C_mul, map_mul, eval_C] using he.symm
  have hbound (P : modes n) (x : S2) : |restrictPoly P x| ≤ Real.sqrt (energy P) * Real.sqrt (S x) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin N))
      (fun i => b.repr P i) (fun i => restrictPoly (b i) x)
    have hn : (∑ i : Fin N, b.repr P i ^ 2) = energy P := by
      rw [← EuclideanSpace.real_norm_sq_eq, b.repr.norm_map, hnorm]
    have hab : |∑ i : Fin N, b.repr P i * restrictPoly (b i) x| ≤
        Real.sqrt (∑ i : Fin N, b.repr P i ^ 2) * Real.sqrt (S x) := by
      rw [abs_le]
      refine ⟨?_, h⟩
      have hn' := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin N))
        (fun i => -(b.repr P i)) (fun i => restrictPoly (b i) x)
      simp only [neg_mul, Finset.sum_neg_distrib, neg_sq] at hn'
      exact neg_le.mp hn'
    rwa [hn, ← hsum] at hab
  have hdiag (x : S2) : ∃ P : modes n, restrictPoly P x = S x ∧ energy P = S x := by
    let v : EuclideanSpace ℝ (Fin N) := toLp 2 (fun i => restrictPoly (b i) x)
    let P := b.repr.symm v
    have he : b.repr P = v := b.repr.apply_symm_apply v
    refine ⟨P, ?_, ?_⟩
    · rw [hsum, he]
      simp only [v, S, pow_two]
    · rw [← hnorm, ← b.repr.norm_map P, he, EuclideanSpace.real_norm_sq_eq]
  have hconst (x y : S2) : S x = S y := by
    suffices hle : ∀ x y : S2, S x ≤ S y from le_antisymm (hle x y) (hle y x)
    intro x y
    obtain ⟨P, hPx, hPe⟩ := hdiag x
    obtain ⟨g, hg⟩ := rotVec_transitive y x
    let Q : modes n := ⟨rotAlgHom g P, isHarmonicHomogeneousPoly_rotAlgHom g P.property⟩
    have hQ : restrictPoly Q y = S x := by
      change restrictPoly (rotAlgHom g P) y = _
      simp only [restrictPoly, eval_rotAlgHom, hg]
      exact hPx
    have hQe : energy Q = S x := (energy_rotAlgHom g P).trans hPe
    have h := hbound Q y
    rw [hQ, abs_of_nonneg (hS x), hQe] at h
    have h' : Real.sqrt (S x) * Real.sqrt (S x) ≤ Real.sqrt (S x) * Real.sqrt (S y) := by
      rw [← pow_two, Real.sq_sqrt (hS x)]
      exact h
    by_cases hz : S x = 0
    · simpa [hz] using hS y
    · have hpos : 0 < Real.sqrt (S x) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hS x) (Ne.symm hz))
      have hle := le_of_mul_le_mul_left h' hpos
      simpa only [Real.sq_sqrt (hS x), Real.sq_sqrt (hS y)] using (pow_le_pow_left₀
        (Real.sqrt_nonneg (S x)) hle 2)
  have hmass : 0 < σ₀.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_eq_zero.not.mpr
      (Measure.toSphere_ne_zero (volume : Measure E3))) (measure_lt_top _ _).ne
  have hInt : (∫ x : S2, S x ∂σ₀) = (N : ℝ) := by
    have hi (i : Fin N) : Integrable (fun x : S2 => (restrictPoly (b i) x)^2) σ₀ :=
      integrable_isContinuous _ ((restrictPoly_continuous _).pow 2)
    unfold S
    rw [integral_finsetSum _ (fun i _ => hi i)]
    change ∑ i : Fin N, energy (b i) = _
    have hE (i : Fin N) : energy (b i) = 1 := by
      rw [← hnorm, b.orthonormal.norm_eq_one i, one_pow]
    simp [hE]
  intro P hP x
  have hmain : S x ≤ (2*(n : ℝ)+2) / (σ₀.real Set.univ) := by
    have he : (∫ y : S2, S y ∂σ₀) = S x * σ₀.real Set.univ := by
      have heq : S = fun _ => S x := funext fun y => hconst y x
      conv_lhs => rw [heq]
      simp [mul_comm]
    rw [hInt] at he
    apply (le_div_iff₀ hmass).2
    rw [← he]
    exact_mod_cast (modes_finrank_le n).trans_eq (by ring : 2*(n+1)=2*n+2)
  calc
    _ ≤ Real.sqrt (energy P) * Real.sqrt (S x) := hbound ⟨P, hP⟩ x
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hmain) (Real.sqrt_nonneg _)
private lemma evalAt_smooth (P : Poly) : ContDiff ℝ ⊤ (evalAt P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [evalAt_const]; exact contDiff_const
  | add P Q hP hQ => rw [evalAt_add]; exact hP.add hQ
  | mul_X P i hP => rw [evalAt_mul_X]; exact hP.mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private noncomputable def coordMap (i : Fin 3) : ℝ →L[ℝ] (E3 →L[ℝ] ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.proj (𝕜 := ℝ) i)

private lemma fderiv_eval_sum (P : Poly) :
    fderiv ℝ (evalAt P) = fun x => ∑ i : Fin 3, coordMap i (evalAt (pderiv i P) x) := by
  funext x
  ext v
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hv : (∑ i : Fin 3, v i • direction i) = v := by
    simpa [direction, b, EuclideanSpace.basisFun_apply] using b.sum_repr v
  conv_lhs => rw [← hv, map_sum]
  simp only [map_smul, smul_eq_mul, ← directional_def, partial_evalAt, _root_.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  simp [coordMap, mul_comm]

private lemma pderiv_is_mode {P : Poly} {k : ℕ} (hP : Mode k P) (i : Fin 3) :
    Mode (k - 1) (pderiv i P) := by
  refine ⟨hP.1.pderiv, ?_⟩
  rw [polyLap_pderiv, hP.2, map_zero]

private lemma energy_pderiv_sqrt {P : Poly} {k : ℕ} (hP : Mode k P) (i : Fin 3) :
    Real.sqrt (energy (pderiv i P)) ≤ 2 * ((k : ℝ) + 1) * Real.sqrt (energy P) := by
  have hle : energy (pderiv i P) ≤ (k : ℝ) * (2*(k : ℝ)+1) * energy P :=
    (Finset.single_le_sum (f := fun j => energy (pderiv j P))
      (fun j _ => energy_nonneg _) (Finset.mem_univ i)).trans_eq (energy_gradient hP)
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hh : (k : ℝ) * (2*(k : ℝ)+1) ≤ (2*((k : ℝ)+1))^2 := by
    nlinarith [sq_nonneg (k : ℝ)]
  have he := hle.trans (mul_le_mul_of_nonneg_right hh (energy_nonneg P))
  exact (Real.sqrt_le_sqrt he).trans_eq (by
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)])

set_option maxHeartbeats 800000 in
private lemma ambient_derivative_bound :
    ∃ A D : ℝ, 0 ≤ A ∧ 1 ≤ D ∧
      ∀ (m k : ℕ) (P : Poly), Mode k P → ∀ x : S2,
        ‖iteratedFDeriv ℝ m (evalAt P) (x : E3)‖ ≤
          A * D^m * ((k : ℝ)+1)^m * Real.sqrt ((k : ℝ)+1) * Real.sqrt (energy P) := by
  let A : ℝ := Real.sqrt (2 / σ₀.real Set.univ)
  let D : ℝ := 1 + 2 * ∑ i : Fin 3, ‖coordMap i‖
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hD : 1 ≤ D := by
    have hnonneg : 0 ≤ ∑ i : Fin 3, ‖coordMap i‖ :=
      Finset.sum_nonneg fun i _ => ContinuousLinearMap.opNorm_nonneg _
    dsimp [D]
    linarith
  refine ⟨A, D, hA, hD, ?_⟩
  intro m
  induction m with
  | zero =>
    intro k P hP x
    have hb := evaluated_basis_bound k P hP x
    rw [show (2*(k : ℝ)+2) / σ₀.real Set.univ =
      (2 / σ₀.real Set.univ) * ((k : ℝ)+1) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ (2 / σ₀.real Set.univ))] at hb
    simpa [A, evalAt, restrictPoly, Real.norm_eq_abs] using hb
  | succ m ih =>
    intro k P hP x
    let F := fun i : Fin 3 => fun y : E3 => coordMap i (evalAt (pderiv i P) y)
    have hF : ∀ i : Fin 3, ContDiff ℝ ⊤ (F i) := fun i => (coordMap i).contDiff.comp (evalAt_smooth _)
    have hB : 1 ≤ (k : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hterm (i : Fin 3) : ‖iteratedFDeriv ℝ m (F i) (x : E3)‖ ≤
        ‖coordMap i‖ * (A * D^m * ((k : ℝ)+1)^m *
          Real.sqrt ((k : ℝ)+1) * (2 * ((k : ℝ)+1) * Real.sqrt (energy P))) := by
      have hcmp : ((k - 1 : ℕ) : ℝ) + 1 ≤ (k : ℝ)+1 := by
        exact add_le_add (by exact_mod_cast Nat.sub_le k 1) le_rfl
      have hm := (coordMap i).norm_iteratedFDeriv_comp_left
        (f := evalAt (pderiv i P)) (x := (x : E3))
        (evalAt_smooth _ |>.contDiffAt) (n := m) (by simp)
      refine hm.trans (mul_le_mul_of_nonneg_left ((ih _ _ (pderiv_is_mode hP i) x).trans ?_)
        (ContinuousLinearMap.opNorm_nonneg _))
      have hEnergy := energy_pderiv_sqrt hP i
      gcongr
    have hFs (i : Fin 3) (_ : i ∈ (Finset.univ : Finset (Fin 3))) :
        ContDiffAt ℝ m (F i) (x : E3) := (hF i).contDiffAt.of_le (by simp)
    rw [← norm_iteratedFDeriv_fderiv, fderiv_eval_sum]
    change ‖iteratedFDeriv ℝ m (fun y => ∑ i : Fin 3, F i y) (x : E3)‖ ≤ _
    rw [iteratedFDeriv_fun_sum_apply hFs]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hterm i).trans ?_)
    rw [← Finset.sum_mul, pow_succ, pow_succ]
    let q : ℝ := A * D^m * ((k : ℝ)+1)^m *
      Real.sqrt ((k : ℝ)+1) * Real.sqrt (energy P) * ((k : ℝ)+1)
    have hD' : 2 * (∑ i : Fin 3, ‖coordMap i‖) ≤ D := by dsimp [D]; linarith
    calc
      _ = (2 * ∑ i : Fin 3, ‖coordMap i‖) * q := by dsimp [q]; ring
      _ ≤ D*q := mul_le_mul_of_nonneg_right hD' (by positivity)
      _ = _ := by dsimp [q]; ring
private noncomputable def unitPoint (y : E3) : E3 := ‖y‖⁻¹ • y
private def wideShell : Set E3 := {y | 1/8 ≤ ‖y‖ ∧ ‖y‖ ≤ 5}
private def punctured : Set E3 := {0}ᶜ

private lemma punctured_open : IsOpen punctured := isOpen_compl_singleton

private lemma wideShell_subset : wideShell ⊆ punctured := by
  intro y hy hz
  have h := hy.1
  change y = 0 at hz
  rw [hz, norm_zero] at h
  norm_num at h

private lemma wideShell_compact : IsCompact wideShell := by
  refine (isCompact_closedBall (0 : E3) 5).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  · intro x hx
    simpa using hx.2

private lemma shell_subset_wide {x : E3} (hx : InShell x) : x ∈ wideShell :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma unitPoint_smooth : ContDiffOn ℝ ⊤ unitPoint punctured := by
  have hn : ContDiffOn ℝ ⊤ (fun x : E3 => ‖x‖⁻¹) punctured := by
    refine ContDiffOn.inv ?_ fun y hy => norm_ne_zero_iff.mpr hy
    exact fun y hy => (contDiffAt_norm ℝ hy).contDiffWithinAt
  exact hn.smul (contDiffOn_id : ContDiffOn ℝ ⊤ (id : E3 → E3) punctured)

private lemma unitPoint_uniform :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ x ∈ wideShell,
      ‖iteratedFDerivWithin ℝ i unitPoint punctured x‖ ≤ M^i := by
  have h (i : Fin 4) : ∃ B : ℝ, ∀ x ∈ wideShell,
      ‖iteratedFDerivWithin ℝ (i : ℕ) unitPoint punctured x‖ ≤ B := by
    have hc := (unitPoint_smooth.continuousOn_iteratedFDerivWithin
      (m := (i : ℕ)) (by simp) punctured_open.uniqueDiffOn).norm
    obtain ⟨B, hB⟩ := wideShell_compact.bddAbove_image (hc.mono wideShell_subset)
    exact ⟨B, fun x hx => hB ⟨x, hx, rfl⟩⟩
  choose B hB using h
  let M : ℝ := 1 + ∑ i : Fin 4, |B i|
  have hM : 1 ≤ M := by
    have hnonneg : 0 ≤ ∑ i : Fin 4, |B i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    dsimp [M]
    linarith
  refine ⟨M, hM, ?_⟩
  intro i hi hi' x hx
  let j : Fin 4 := ⟨i, by omega⟩
  calc
    _ ≤ B j := hB j x hx
    _ ≤ |B j| := le_abs_self _
    _ ≤ ∑ j : Fin 4, |B j| := Finset.single_le_sum (f := fun j => |B j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    _ ≤ M := by dsimp [M]; linarith
    _ ≤ M^i := by simpa using pow_le_pow_right₀ hM hi

private lemma radial_smooth (P : Poly) : ContDiffOn ℝ ⊤ (radialExtend (restrictPoly P)) punctured := by
  apply ((evalAt_smooth P).comp_contDiffOn unitPoint_smooth).congr
  intro y hy
  unfold radialExtend
  rw [dif_neg (show y ≠ 0 from hy)]
  rfl

private lemma radially_extended_bound :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ (j k : ℕ) (P : Poly), j ≤ 3 → Mode k P → ∀ x ∈ wideShell,
        ‖iteratedFDeriv ℝ j (radialExtend (restrictPoly P)) x‖ ≤
          K * ((k : ℝ)+1)^j * Real.sqrt ((k : ℝ)+1) * Real.sqrt (energy P) := by
  obtain ⟨A, D, hA, hD, hAmbient⟩ := ambient_derivative_bound
  obtain ⟨M, hM, hNormalize⟩ := unitPoint_uniform
  refine ⟨6 * A * (D*M)^3, by positivity, ?_⟩
  intro j k P hj hP x hx
  have hx' := wideShell_subset hx
  let u : S2 := ⟨unitPoint x, by
    unfold unitPoint
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (show x ≠ 0 from hx'))⟩
  let B := A * D^j * ((k : ℝ)+1)^j * Real.sqrt ((k : ℝ)+1) * Real.sqrt (energy P)
  have hB (i : ℕ) (hi : i ≤ j) : ‖iteratedFDeriv ℝ i (evalAt P) (unitPoint x)‖ ≤ B := by
    refine (hAmbient i k P hP u).trans ?_
    dsimp [B]
    have hk : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    gcongr
  have hEq : Set.EqOn (radialExtend (restrictPoly P)) (evalAt P ∘ unitPoint) punctured := by
    intro y hy
    unfold radialExtend
    rw [dif_neg (show y ≠ 0 from hy)]
    rfl
  have hrad : ContDiffAt ℝ j (radialExtend (restrictPoly P)) x :=
    ((radial_smooth P).contDiffAt (punctured_open.mem_nhds hx')).of_le (by simp)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv punctured_open.uniqueDiffOn hrad hx']
  have hlocals : ‖iteratedFDerivWithin ℝ j (evalAt P ∘ unitPoint) punctured x‖ ≤ _ :=
    norm_iteratedFDerivWithin_comp_le (evalAt_smooth P).contDiffOn unitPoint_smooth
      (by simp : (j : WithTop ℕ∞) ≤ ⊤) uniqueDiffOn_univ punctured_open.uniqueDiffOn
      (Set.mapsTo_univ _ _) hx'
      (C := B) (D := M)
      (fun i hi => by rw [iteratedFDerivWithin_univ]; exact hB i hi)
      (fun i hi₁ hi₂ => hNormalize i hi₁ (hi₂.trans hj) x hx)
  have hEqDeriv := iteratedFDerivWithin_congr (𝕜 := ℝ) hEq hx' j
  rw [hEqDeriv]
  refine hlocals.trans ?_
  have hfac : (j.factorial : ℝ) ≤ 6 := by
    have hj' : j.factorial ≤ 6 := (Nat.factorial_le hj).trans (by decide)
    exact_mod_cast hj'
  have hDM : 1 ≤ D*M := one_le_mul_of_one_le_of_one_le hD hM
  have hpow := pow_le_pow_right₀ hDM hj
  calc
    _ = (j.factorial : ℝ) * A * (D*M)^j * ((k : ℝ)+1)^j *
        Real.sqrt ((k : ℝ)+1) * Real.sqrt (energy P) := by dsimp [B]; rw [mul_pow]; ring
    _ ≤ _ := by gcongr

private lemma hessian_norm_eq (P : Poly) (x : E3) :
    ‖hessian P x‖ = ‖iteratedFDeriv ℝ 2 (radialExtend (restrictPoly P)) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  rfl

set_option synthInstance.maxSize 1024 in
private lemma fderiv_hessian_norm_eq (P : Poly) (x : E3) :
    ContinuousLinearMap.opNorm (fderiv ℝ (hessian P) x) =
      ‖iteratedFDeriv ℝ 3 (radialExtend (restrictPoly P)) x‖ := by
  let F := radialExtend (restrictPoly P)
  calc
    _ = ‖iteratedFDeriv ℝ 1 (fderiv ℝ (fderiv ℝ F)) x‖ :=
      (norm_iteratedFDeriv_one (fderiv ℝ (fderiv ℝ F)) (x := x)).symm
    _ = ‖iteratedFDeriv ℝ 2 (fderiv ℝ F) x‖ :=
      norm_iteratedFDeriv_fderiv (f := fderiv ℝ F) (n := 1)
    _ = _ := norm_iteratedFDeriv_fderiv (f := F) (n := 2)

theorem hessian_size : H3 := by
  obtain ⟨K, hK, h⟩ := radially_extended_bound
  refine ⟨K, hK, fun k P hP x hx => ?_⟩
  rw [hessian_norm_eq]
  exact h 2 k P (by norm_num) hP x (shell_subset_wide hx)

set_option maxHeartbeats 800000 in
private lemma ball_image_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E3 → F} {x y : E3} {r L : ℝ} (hx : x ∈ Metric.ball x r)
    (hy : y ∈ Metric.ball x r)
    (hd : ∀ z ∈ Metric.ball x r, DifferentiableAt ℝ f z)
    (hb : ∀ z ∈ Metric.ball x r, ‖fderiv ℝ f z‖ ≤ L) :
    ‖f x - f y‖ ≤ L * ‖x - y‖ :=
  (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := f) hd hb hy hx

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1800000 in
theorem hessian_lipschitz : H4 := by
  obtain ⟨K, hK, h⟩ := radially_extended_bound
  refine ⟨16*K, by positivity, ?_⟩
  intro k P hP x y hx hy
  let L := K * ((k : ℝ)+1)^3 * Real.sqrt ((k : ℝ)+1) * Real.sqrt (energy P)
  have hL : 0 ≤ L := by positivity
  have hd (z : E3) (hz : z ∈ punctured) : DifferentiableAt ℝ (hessian P) z := by
    have h₁ := (radial_smooth P).fderiv_of_isOpen (m := 2) punctured_open (by simp)
    have h₂ := h₁.fderiv_of_isOpen (m := 1) punctured_open (by norm_num)
    exact (h₂.contDiffAt (punctured_open.mem_nhds hz)).differentiableAt (by norm_num)
  have hder (z : E3) (hz : z ∈ wideShell) :
      ContinuousLinearMap.opNorm (fderiv ℝ (hessian P) z) ≤ L := by
    rw [fderiv_hessian_norm_eq]
    exact h 3 k P le_rfl hP z hz
  have hsize (z : E3) (hz : z ∈ wideShell) : ‖hessian P z‖ ≤ L := by
    rw [hessian_norm_eq]
    refine (h 2 k P (by norm_num) hP z hz).trans ?_
    dsimp [L]
    have hk : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hp := pow_le_pow_right₀ hk (show (2 : ℕ) ≤ 3 by decide)
    gcongr
  by_cases hn : ‖x-y‖ < 1/8
  · have hnear (z : E3) (hz : z ∈ Metric.ball x (1/8)) : z ∈ wideShell := by
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hu := norm_sub_norm_le z x
      have hl := norm_sub_norm_le x z
      rw [norm_sub_rev x z] at hl
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hxmem : x ∈ Metric.ball x (1/8) := Metric.mem_ball_self (by norm_num)
    have hymem : y ∈ Metric.ball x (1/8) := by rwa [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    have hlocal : ‖hessian P x - hessian P y‖ ≤ L * ‖x - y‖ :=
      ball_image_bound (f := hessian P) (L := L) hxmem hymem
        (fun z hz => hd z (wideShell_subset (hnear z hz))) (fun z hz => by
          change ContinuousLinearMap.opNorm (fderiv ℝ (hessian P) z) ≤ L
          exact hder z (hnear z hz))
    refine hlocal.trans ?_
    change L * ‖x-y‖ ≤ _
    calc
      _ ≤ 16 * (L * ‖x-y‖) := by nlinarith [mul_nonneg hL (norm_nonneg (x-y))]
      _ = _ := by dsimp [L]; ring
  · have htriangle : ‖hessian P x - hessian P y‖ ≤ ‖hessian P x‖ + ‖hessian P y‖ := by
      rw [show hessian P x - hessian P y = hessian P x + -hessian P y by
        ext u v
        simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
          ContinuousLinearMap.neg_apply, sub_eq_add_neg]]
      simpa only [ContinuousLinearMap.opNorm_neg] using
        ContinuousLinearMap.opNorm_add_le (hessian P x) (-hessian P y)
    calc
      _ ≤ L + L := htriangle.trans
        (add_le_add (hsize x (shell_subset_wide hx)) (hsize y (shell_subset_wide hy)))
      _ ≤ 16 * L * ‖x-y‖ := by nlinarith [mul_nonneg hL (sub_nonneg.mpr (le_of_not_gt hn))]
      _ = _ := by dsimp [L]; ring
end OMA.P_mo_283568_R1_H4_R1_H2_R1_H2

open OMA.P_mo_283568_R1_H4_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mo_283568_R1_H4_R1_H2_R1.H2 := by
  intro C
  obtain ⟨M, hM⟩ := spectral_holder fischer spectral_energy hessian_size hessian_lipschitz C
  exact ⟨M, fun P hP x y hx₁ hx₂ hy₁ hy₂ => hM P hP x y ⟨hx₁, hx₂⟩ ⟨hy₁, hy₂⟩⟩
