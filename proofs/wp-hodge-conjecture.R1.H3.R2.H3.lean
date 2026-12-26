import OMAReductions.R_wp_hodge_conjecture_R1_H3_R2
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Geometry of the Segre product `X × ℙ^m` and partial-trace projection

Proves `OMA.R_wp_hodge_conjecture_R1_H3_R2.H3`:
1. **`SmoothProj N (d + m) Z`** for the Segre product `Z = X × ℙ^m ⊆ ℙ^N`:
   - `ProjAlg N Z` via the Segre 2×2 minors `X_{i,a} X_{j,b} - X_{i,b} X_{j,a}` and the
     homogeneous equations of `X` renamed into each slice `i ↦ e (i, a)`.
   - `IsConnected Z` as the continuous image of `X ×ˢ ℙ^m` under the tensor-projector map, where
     `ℙ^m` is path-connected via constant or linear paths in `ℂ^{m+1} \ {0}`.
   - Smooth `(d + m)`-dimensional holomorphic charts `(U_Z, V_Z, g_Z, h_Z)` obtained by combining
     a chart of `X` with a standard affine chart `w_{a₀} = 1` of `ℙ^m`, with `fderiv ℝ`
     injectivity proved directly by chain rule through the two partial traces `F, G`.
2. **`SmallSupport N j Y → SmallSupport n j (F '' Y)`** for every `Y ⊆ Z`:
   - On `Z`, the partial trace `F` is locally given by the degree-1 homogeneous tuples
     `P^{(a₀)}_i(u) = u_{e(i, a₀)}`.
   - Applies the Elimination Theory + algebraic-independence dimension preservation theorem for
     regular images of projective sets (using `power_of_only_zero`, `uniform_killer`, and
     `union_support` from `OMA.R_wp_hodge_conjecture_R1_H3_R2`).
-/

namespace OMA.P_wp_hodge_conjecture_R1_H3_R2_H3

open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1
open OMA.R_wp_hodge_conjecture_R1_H3_R2
open MvPolynomial
open scoped BigOperators

/-! ### Part 0: Basic helpers on `projPt` and homogeneous polynomials -/

private lemma projPt_smul {n : ℕ} {c : ℂ} (hc : c ≠ 0) (z : Fin (n + 1) → ℂ) :
    projPt (c • z) = projPt z := by
  ext ⟨a, b⟩
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hcc : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  have hden : ∑ j, c * z j * (star c * star (z j)) = (c * star c) * ∑ j, z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hden]
  have hnum : c * z a * (star c * star (z b)) = (c * star c) * (z a * star (z b)) := by ring
  rw [hnum, mul_div_mul_left _ _ hcc]

private lemma projPt_eq_iff_exists_smul {n : ℕ} {y w : Fin (n + 1) → ℂ}
    (hy : y ≠ 0) (hw : w ≠ 0) :
    projPt y = projPt w ↔ ∃ c : ℂ, c ≠ 0 ∧ w = c • y := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Function.ne_iff.mp hw
    have hnorm_y : (∑ j, y j * star (y j)) ≠ 0 := sum_mul_star_ne_zero hy
    have hnorm_w : (∑ j, w j * star (w j)) ≠ 0 := sum_mul_star_ne_zero hw
    have hdiag := congrFun h (t, t)
    simp only [projPt] at hdiag
    have hyt : y t ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      have hwt : w t * star (w t) ≠ 0 := mul_ne_zero ht (star_ne_zero.mpr ht)
      exact (div_ne_zero hwt hnorm_w) hdiag.symm
    let c : ℂ := (star (y t) / ∑ j, y j * star (y j)) / (star (w t) / ∑ j, w j * star (w j))
    have hc : c ≠ 0 :=
      div_ne_zero (div_ne_zero (star_ne_zero.mpr hyt) hnorm_y)
        (div_ne_zero (star_ne_zero.mpr ht) hnorm_w)
    refine ⟨c, hc, funext fun a => ?_⟩
    have hat := congrFun h (a, t)
    simp only [projPt] at hat
    simp only [Pi.smul_apply, smul_eq_mul, c]
    have hden : star (w t) / ∑ j, w j * star (w j) ≠ 0 :=
      div_ne_zero (star_ne_zero.mpr ht) hnorm_w
    have hat' : y a * (star (y t) / ∑ j, y j * star (y j)) =
        w a * (star (w t) / ∑ j, w j * star (w j)) := by
      simpa only [mul_div_assoc] using hat
    calc w a = w a * (star (w t) / ∑ j, w j * star (w j)) /
          (star (w t) / ∑ j, w j * star (w j)) := (mul_div_cancel_right₀ _ hden).symm
      _ = y a * (star (y t) / ∑ j, y j * star (y j)) /
          (star (w t) / ∑ j, w j * star (w j)) := by rw [← hat']
      _ = ((star (y t) / ∑ j, y j * star (y j)) /
          (star (w t) / ∑ j, w j * star (w j))) * y a := by ring
  · rintro ⟨c, hc, rfl⟩
    exact (projPt_smul hc y).symm

private lemma projPt_eq_iff_cross_zero {n : ℕ} {y w : Fin (n + 1) → ℂ}
    (hy : y ≠ 0) (hw : w ≠ 0) :
    projPt y = projPt w ↔ ∀ a b : Fin (n + 1), y a * w b - y b * w a = 0 := by
  rw [projPt_eq_iff_exists_smul hy hw]
  constructor
  · rintro ⟨c, _, rfl⟩ a b
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro h
    obtain ⟨b, hwb⟩ := Function.ne_iff.mp hw
    have hyb : y b ≠ 0 := by
      intro h0
      apply hy
      funext a
      have hab := h a b
      rw [h0, zero_mul, sub_zero] at hab
      exact (mul_eq_zero.mp hab).resolve_right hwb
    refine ⟨w b / y b, div_ne_zero hwb hyb, funext fun a => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have hab : y a * w b = y b * w a := sub_eq_zero.mp (h a b)
    field_simp [hyb]
    linear_combination -hab

private lemma isHomogeneous_eval_smul {σ : Type*} [Fintype σ] {d : ℕ} {q : MvPolynomial σ ℂ}
    (hq : q.IsHomogeneous d) (t : ℂ) (y : σ → ℂ) :
    eval (t • y) q = t ^ d * eval y q := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i : σ, m i = d := by
    have := hq (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  have hprod : ∏ i : σ, (t * y i) ^ m i = t ^ d * ∏ i : σ, y i ^ m i := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hprod]
  ring

private lemma eval_smul_eq_sum_homogeneousComponent {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ)
    (t : ℂ) (y : σ → ℂ) :
    eval (t • y) p =
      ∑ d ∈ Finset.range (p.totalDegree + 1), eval y (homogeneousComponent d p) * t ^ d := by
  conv_lhs => rw [← p.sum_homogeneousComponent]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [isHomogeneous_eval_smul (homogeneousComponent_isHomogeneous d p) t y, mul_comm]

private lemma eval_homogeneousComponent_eq_zero_of_eval_smul_eq_zero {σ : Type*} [Fintype σ]
    (p : MvPolynomial σ ℂ) (y : σ → ℂ) (h : ∀ t : ℂ, eval (t • y) p = 0) (d : ℕ) :
    eval y (homogeneousComponent d p) = 0 := by
  by_cases hd : d < p.totalDegree + 1
  · let Q : Polynomial ℂ :=
      ∑ k ∈ Finset.range (p.totalDegree + 1),
        Polynomial.C (eval y (homogeneousComponent k p)) * Polynomial.X ^ k
    have hQ : ∀ t : ℂ, Q.eval t = 0 := by
      intro t
      have := h t
      rw [eval_smul_eq_sum_homogeneousComponent] at this
      simpa only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] using this
    have hQ0 : Q = 0 := Polynomial.funext fun t => by rw [hQ t, Polynomial.eval_zero]
    have hcoeff : Q.coeff d = eval y (homogeneousComponent d p) := by
      simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single d]
      · simp
      · intro k _ hkd
        simp [Ne.symm hkd]
      · intro hmem
        exact absurd (Finset.mem_range.mpr hd) hmem
    rw [← hcoeff, hQ0, Polynomial.coeff_zero]
  · have hcomp : homogeneousComponent d p = 0 := by
      rw [homogeneousComponent_eq_zero]
      omega
    rw [hcomp, map_zero]

private lemma homogeneousComponent_eq_zero_of_isHomogeneous_ne {σ : Type*} {a b : ℕ}
    {q : MvPolynomial σ ℂ} (hq : q.IsHomogeneous a) (hab : a ≠ b) :
    homogeneousComponent b q = 0 := by
  ext m
  rw [coeff_homogeneousComponent, coeff_zero]
  split_ifs with hmb
  · by_contra hne
    have hma := hq hne
    simp only [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum, Pi.one_apply,
      smul_eq_mul, mul_one] at hma hmb
    exact hab (hma.symm.trans hmb)
  · rfl

private lemma homogeneousComponent_mul_homogeneous_one {σ : Type*} (d : ℕ)
    (c m : MvPolynomial σ ℂ) (hm : m.IsHomogeneous 1) :
    homogeneousComponent (d + 1) (c * m) = homogeneousComponent d c * m := by
  conv_lhs => rw [← c.sum_homogeneousComponent, Finset.sum_mul]
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range (c.totalDegree + 1),
      homogeneousComponent (d + 1) (homogeneousComponent k c * m) =
        if k = d then homogeneousComponent d c * m else 0 := by
    intro k _
    have hhom : (homogeneousComponent k c * m).IsHomogeneous (k + 1) :=
      (homogeneousComponent_isHomogeneous k c).mul hm
    split_ifs with hkd
    · subst hkd
      exact homogeneousComponent_eq_self hhom
    · exact homogeneousComponent_eq_zero_of_isHomogeneous_ne hhom (by omega)
  rw [Finset.sum_congr rfl hterm]
  by_cases hd : d ∈ Finset.range (c.totalDegree + 1)
  · rw [Finset.sum_ite_eq' _ d, if_pos hd]
  · rw [Finset.sum_ite_eq' _ d, if_neg hd]
    have h0 : homogeneousComponent d c = 0 := by
      rw [homogeneousComponent_eq_zero]
      simp only [Finset.mem_range] at hd
      omega
    rw [h0, zero_mul]

private lemma aeval_isHomogeneous {σ τ : Type*} [DecidableEq τ] {e d : ℕ}
    (P : τ → MvPolynomial σ ℂ) (hP : ∀ i, (P i).IsHomogeneous e)
    (h : MvPolynomial τ ℂ) (hh : h.IsHomogeneous d) :
    (aeval P h).IsHomogeneous (e * d) := by
  rw [h.as_sum, map_sum]
  apply IsHomogeneous.sum
  intro m hm
  have hdeg : ∑ i ∈ m.support, m i = d := by
    have := hh (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  have hmon : aeval P (monomial m (h.coeff m)) =
      C (h.coeff m) * ∏ i ∈ m.support, P i ^ m i := by
    rw [aeval_monomial, Finsupp.prod]
    rfl
  rw [hmon]
  have hprod : (∏ i ∈ m.support, P i ^ m i).IsHomogeneous (e * d) := by
    have h1 : (∏ i ∈ m.support, P i ^ m i).IsHomogeneous (∑ i ∈ m.support, e * m i) := by
      refine Finset.induction_on m.support ?_ ?_
      · simp [isHomogeneous_one]
      · intro a s ha ih
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpow : (P a ^ m a).IsHomogeneous (e * m a) := by
          simpa [mul_comm] using (hP a).pow (m a)
        exact hpow.mul ih
    rwa [← Finset.mul_sum, hdeg] at h1
  simpa only [zero_add] using (isHomogeneous_C σ (h.coeff m)).mul hprod

/-! ### Part 1: Regular images preserve `SmallSupport` -/

private theorem projAlg_image {m n : ℕ} {A : Set (HSpace m)} {F : HSpace m → HSpace n}
    (hA : ProjAlg m A)
    (hreg : ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ A →
      ∃ (e : ℕ) (P : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ A →
          (fun i => eval w (P i)) ≠ 0 →
          projPt (fun i => eval w (P i)) = F (projPt w)) :
    ProjAlg n (F '' A) := by
  obtain ⟨EA, homEA, hAeq⟩ := hA
  let GoodTuple : (e : ℕ) → (Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ) → Prop :=
    fun e P =>
      (∀ i, (P i).IsHomogeneous e) ∧
      ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ A →
        (fun i => eval w (P i)) ≠ 0 →
        projPt (fun i => eval w (P i)) = F (projPt w)
  let Eqs : Set (MvPolynomial (Fin (n + 1)) ℂ) :=
    {q | (∃ d, q.IsHomogeneous d) ∧
      ∀ y : Fin (n + 1) → ℂ, y ≠ 0 → projPt y ∈ F '' A → eval y q = 0}
  refine ⟨Eqs, fun _ hq => hq.1, fun x => ?_⟩
  constructor
  · rintro ⟨xA, hxA, rfl⟩
    obtain ⟨z, hz, rfl, _⟩ := (hAeq xA).mp hxA
    obtain ⟨e, P, _, hPz, hPeq⟩ := hreg z hz hxA
    refine ⟨fun i => eval z (P i), hPz, hPeq z hz hxA hPz, fun q hq => ?_⟩
    exact hq.2 _ hPz ⟨projPt z, hxA, (hPeq z hz hxA hPz).symm⟩
  · rintro ⟨y₀, hy₀, rfl, hy₀Eqs⟩
    by_contra hnotmem
    let G₀ : Set (MvPolynomial (Fin (m + 1)) ℂ) :=
      EA ∪ {g | ∃ (e : ℕ) (P : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ)
        (a b : Fin (n + 1)), GoodTuple e P ∧
        g = C (y₀ a) * P b - C (y₀ b) * P a}
    have hisol : ∀ z : Fin (m + 1) → ℂ, (∀ g ∈ G₀, eval z g = 0) → z = 0 := by
      intro z hz
      by_contra hzne
      have hzA : projPt z ∈ A := (hAeq _).mpr ⟨z, hzne, rfl, fun f hf => hz f (.inl hf)⟩
      obtain ⟨e, P, hPhom, hPz, hPeq⟩ := hreg z hzne hzA
      have hcross : ∀ a b : Fin (n + 1), y₀ a * eval z (P b) - y₀ b * eval z (P a) = 0 := by
        intro a b
        have hg := hz (C (y₀ a) * P b - C (y₀ b) * P a)
          (.inr ⟨e, P, a, b, ⟨hPhom, hPeq⟩, rfl⟩)
        simpa only [map_sub, map_mul, eval_C] using hg
      have heq := (projPt_eq_iff_cross_zero hy₀ hPz).mpr hcross
      exact hnotmem ⟨projPt z, hzA, (hPeq z hzne hzA hPz).symm.trans heq.symm⟩
    obtain ⟨N, hN⟩ := power_of_only_zero G₀ hisol
    let R := MvPolynomial (Fin (n + 1)) ℂ
    let _ := gradedAlgebra (σ := Fin (m + 1)) (R := R)
    let mapC : MvPolynomial (Fin (m + 1)) ℂ →+* MvPolynomial (Fin (m + 1)) R :=
      MvPolynomial.map C
    let G : Set (MvPolynomial (Fin (m + 1)) R) :=
      mapC '' EA ∪ {g | ∃ (e : ℕ) (P : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ)
        (a b : Fin (n + 1)), GoodTuple e P ∧
        g = C (X a : R) * mapC (P b) - C (X b : R) * mapC (P a)}
    let J : Ideal (MvPolynomial (Fin (m + 1)) R) := Ideal.span G
    let I : Ideal R := RingHom.ker (eval y₀)
    let B : Ideal (MvPolynomial (Fin (m + 1)) R) :=
      I.map (algebraMap R (MvPolynomial (Fin (m + 1)) R))
    have homJ : J.IsHomogeneous (homogeneousSubmodule (Fin (m + 1)) R) := by
      apply Ideal.homogeneous_span
      rintro _ (⟨f, hf, rfl⟩ | ⟨e, P, a, b, hP, rfl⟩)
      · obtain ⟨d, hd⟩ := homEA f hf
        exact ⟨d, hd.map C⟩
      · refine ⟨e, ?_⟩
        have h1 : (C (X a : R) * mapC (P b)).IsHomogeneous e := by
          simpa only [zero_add] using (isHomogeneous_C _ (X a : R)).mul ((hP.1 b).map C)
        have h2 : (C (X b : R) * mapC (P a)).IsHomogeneous e := by
          simpa only [zero_add] using (isHomogeneous_C _ (X b : R)).mul ((hP.1 a).map C)
        exact h1.sub h2
    have hle : Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) R)) ^ N ≤
        J ⊔ B := by
      have hx : Ideal.map mapC
            (Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ)) ^ N) =
          Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) R)) ^ N := by
        rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
        simp only [Function.comp_def, mapC, map_X]
      rw [← hx]
      apply (Ideal.map_mono (f := mapC) hN).trans
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro f (hf | ⟨e, P, a, b, hP, rfl⟩)
      · exact Ideal.mem_sup_left (Ideal.subset_span (.inl ⟨f, hf, rfl⟩))
      change mapC (C (y₀ a) * P b - C (y₀ b) * P a) ∈ J ⊔ B
      let g : MvPolynomial (Fin (m + 1)) R :=
        C (X a : R) * mapC (P b) - C (X b : R) * mapC (P a)
      have hgJ : g ∈ J := Ideal.subset_span (.inr ⟨e, P, a, b, hP, rfl⟩)
      have hdiff : mapC (C (y₀ a) * P b - C (y₀ b) * P a) - g ∈ B := by
        have heq : mapC (C (y₀ a) * P b - C (y₀ b) * P a) - g =
            C (C (y₀ a) - X a : R) * mapC (P b) - C (C (y₀ b) - X b : R) * mapC (P a) := by
          simp only [g, mapC, map_sub, map_mul, map_C]
          ring
        rw [heq]
        refine Ideal.sub_mem _ ?_ ?_
        · apply Ideal.mul_mem_right
          have hker : (C (y₀ a) - X a : R) ∈ I := by
            rw [show I = RingHom.ker (eval y₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X,
              sub_self]
          exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial (Fin (m + 1)) R)) hker
        · apply Ideal.mul_mem_right
          have hker : (C (y₀ b) - X b : R) ∈ I := by
            rw [show I = RingHom.ker (eval y₀) from rfl, RingHom.mem_ker, map_sub, eval_C, eval_X,
              sub_self]
          exact Ideal.mem_map_of_mem (algebraMap R (MvPolynomial (Fin (m + 1)) R)) hker
      have hadd := Ideal.add_mem (J ⊔ B) (Ideal.mem_sup_right hdiff) (Ideal.mem_sup_left hgJ)
      simpa only [sub_add_cancel] using hadd
    obtain ⟨p, hp, hkill⟩ := uniform_killer J homJ I N hle
    change p - 1 ∈ RingHom.ker (eval y₀) at hp
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
    have hcomp_van : ∀ d : ℕ, ∀ y : Fin (n + 1) → ℂ, y ≠ 0 → projPt y ∈ F '' A →
        eval y (homogeneousComponent d p) = 0 := by
      intro d y hy hyFA
      apply eval_homogeneousComponent_eq_zero_of_eval_smul_eq_zero
      intro t
      obtain ⟨xA, hxA, hFx⟩ := hyFA
      obtain ⟨z, hzne, rfl, hzEA⟩ := (hAeq xA).mp hxA
      have hvan : J ≤ RingHom.ker (eval₂Hom (eval (t • y)) z) := by
        rw [show J = Ideal.span G from rfl, Ideal.span_le]
        rintro _ (⟨f, hf, rfl⟩ | ⟨e, P, a, b, hP, rfl⟩)
        · simp only [SetLike.mem_coe, RingHom.mem_ker, mapC, eval₂Hom_map_hom]
          have hcomp : (eval (t • y)).comp (C : ℂ →+* R) = RingHom.id ℂ :=
            RingHom.ext fun r => eval_C r
          rw [hcomp]
          exact hzEA f hf
        · simp only [SetLike.mem_coe, RingHom.mem_ker, mapC, map_sub, map_mul,
            eval₂Hom_C, eval_X, eval₂Hom_map_hom]
          have hcomp : (eval (t • y)).comp (C : ℂ →+* R) = RingHom.id ℂ :=
            RingHom.ext fun r => eval_C r
          rw [hcomp]
          change (t * y a) * eval z (P b) - (t * y b) * eval z (P a) = 0
          by_cases hPz : (fun i => eval z (P i)) = 0
          · have ha0 : eval z (P a) = 0 := congrFun hPz a
            have hb0 : eval z (P b) = 0 := congrFun hPz b
            rw [ha0, hb0]
            ring
          · have hpy : projPt y = projPt (fun i => eval z (P i)) :=
              hFx.symm.trans (hP.2 z hzne hxA hPz).symm
            have hcross := (projPt_eq_iff_cross_zero hy hPz).mp hpy a b
            linear_combination t * hcross
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hzne
      have h := hvan (hkill i)
      rw [RingHom.mem_ker, map_mul, eval₂Hom_C, map_pow, eval₂Hom_X'] at h
      exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero N hi)
    have hex : ∃ d, eval y₀ (homogeneousComponent d p) ≠ 0 := by
      by_contra! hall
      have hsum : eval y₀ p = 0 := by
        conv_lhs => rw [← p.sum_homogeneousComponent]
        rw [map_sum]
        exact Finset.sum_eq_zero fun d _ => hall d
      exact one_ne_zero (hp.symm.trans hsum)
    obtain ⟨d, hd⟩ := hex
    exact hd (hy₀Eqs (homogeneousComponent d p)
      ⟨⟨d, homogeneousComponent_isHomogeneous d p⟩, hcomp_van d⟩)

private def IsHomogIdeal {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : Prop :=
  letI := gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) ℂ)

private def zeroSet {n : ℕ} (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) : Set (HSpace n) :=
  {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ ∀ f ∈ I, eval z f = 0}

private lemma zeroSet_mono {n : ℕ} {I J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)} (h : I ≤ J) :
    zeroSet J ⊆ zeroSet I := by
  rintro x ⟨z, hz, rfl, hJ⟩
  exact ⟨z, hz, rfl, fun f hf => hJ f (h hf)⟩

private lemma zeroSet_top {n : ℕ} :
    zeroSet (⊤ : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨z, _, _, h⟩
  have h1 := h 1 Submodule.mem_top
  simp at h1

private lemma zeroSet_sup_union {n : ℕ} {I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    {f g : MvPolynomial (Fin (n + 1)) ℂ} (hfg : f * g ∈ I) :
    zeroSet I = zeroSet (I ⊔ Ideal.span {f}) ∪ zeroSet (I ⊔ Ideal.span {g}) := by
  apply Set.Subset.antisymm
  · rintro x ⟨z, hz, rfl, hI⟩
    have hmul : eval z f * eval z g = 0 := by
      rw [← map_mul]
      exact hI (f * g) hfg
    rcases mul_eq_zero.mp hmul with hf | hg
    · left
      refine ⟨z, hz, rfl, fun q hq => ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hq
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      rw [map_add, hI a ha, map_mul, hf, zero_mul, add_zero]
    · right
      refine ⟨z, hz, rfl, fun q hq => ?_⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hq
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
      rw [map_add, hI a ha, map_mul, hg, zero_mul, add_zero]
  · exact Set.union_subset (zeroSet_mono le_sup_left) (zeroSet_mono le_sup_left)

private lemma projAlg_zeroSet {n : ℕ} {I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (hI : IsHomogIdeal I) : ProjAlg n (zeroSet I) := by
  let _ := gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  let S : Set (MvPolynomial (Fin (n + 1)) ℂ) := {f | f ∈ I ∧ ∃ e, f.IsHomogeneous e}
  refine ⟨S, fun _ hf => hf.2, fun x => ?_⟩
  constructor
  · rintro ⟨z, hz, rfl, hI'⟩
    exact ⟨z, hz, rfl, fun f hf => hI' f hf.1⟩
  · rintro ⟨z, hz, rfl, hS⟩
    refine ⟨z, hz, rfl, fun f hf => ?_⟩
    conv_lhs => rw [← f.sum_homogeneousComponent]
    rw [map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    exact hS (homogeneousComponent d f)
      ⟨homogeneousComponent_mem_of_mem hI hf d, d, homogeneousComponent_isHomogeneous d f⟩

private lemma isHomogIdeal_sup {n : ℕ} {I J : Ideal (MvPolynomial (Fin (n + 1)) ℂ)}
    (hI : IsHomogIdeal I) (hJ : IsHomogIdeal J) : IsHomogIdeal (I ⊔ J) := by
  let _ := gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  exact Ideal.IsHomogeneous.sup hI hJ

private lemma isHomogIdeal_span {n : ℕ} (S : Set (MvPolynomial (Fin (n + 1)) ℂ))
    (hS : ∀ f ∈ S, ∃ e, f.IsHomogeneous e) : IsHomogIdeal (Ideal.span S) := by
  let _ := gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
  exact Ideal.homogeneous_span _ _ hS

private lemma homog_noetherian_ind {n : ℕ}
    (P : Ideal (MvPolynomial (Fin (n + 1)) ℂ) → Prop)
    (htop : P ⊤)
    (hprime : ∀ p : Ideal (MvPolynomial (Fin (n + 1)) ℂ), IsHomogIdeal p → p.IsPrime → P p)
    (hsplit : ∀ I : Ideal (MvPolynomial (Fin (n + 1)) ℂ), IsHomogIdeal I →
      ∀ f g : MvPolynomial (Fin (n + 1)) ℂ, (∃ e, f.IsHomogeneous e) → (∃ e, g.IsHomogeneous e) →
      f ∉ I → g ∉ I → f * g ∈ I →
      P (I ⊔ Ideal.span {f}) → P (I ⊔ Ideal.span {g}) → P I)
    (I : Ideal (MvPolynomial (Fin (n + 1)) ℂ)) (hI : IsHomogIdeal I) : P I := by
  refine WellFoundedGT.induction (motive := fun J => IsHomogIdeal J → P J) I ?_ hI
  intro J ih hJ
  by_cases hJtop : J = ⊤
  · subst hJtop; exact htop
  by_cases hJp : J.IsPrime
  · exact hprime J hJ hJp
  · let _ := gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
    have hnot : ¬ ∀ {x y : MvPolynomial (Fin (n + 1)) ℂ},
        SetLike.IsHomogeneousElem (homogeneousSubmodule (Fin (n + 1)) ℂ) x →
        SetLike.IsHomogeneousElem (homogeneousSubmodule (Fin (n + 1)) ℂ) y →
        x * y ∈ J → x ∈ J ∨ y ∈ J := fun hall =>
      hJp (Ideal.IsHomogeneous.isPrime_of_homogeneous_mem_or_mem hJ hJtop hall)
    push Not at hnot
    obtain ⟨f, g, hf, hg, hfg, hfn, hgn⟩ := hnot
    have hJf : IsHomogIdeal (J ⊔ Ideal.span {f}) :=
      isHomogIdeal_sup hJ (isHomogIdeal_span {f} (by rintro _ rfl; exact hf))
    have hJg : IsHomogIdeal (J ⊔ Ideal.span {g}) :=
      isHomogIdeal_sup hJ (isHomogIdeal_span {g} (by rintro _ rfl; exact hg))
    have hltf : J < J ⊔ Ideal.span {f} :=
      lt_of_le_of_ne le_sup_left fun heq => hfn (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
    have hltg : J < J ⊔ Ideal.span {g} :=
      lt_of_le_of_ne le_sup_left fun heq => hgn (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
    exact hsplit J hJ f g hf hg hfn hgn hfg (ih _ hltf hJf) (ih _ hltg hJg)

private def NoAlgIndep (k : ℕ) (S : Type*) [CommRing S] [Algebra ℂ S] : Prop :=
  ∀ f : Fin (k + 1) → S, ¬ AlgebraicIndependent ℂ f

private lemma noAlgIndep_of_injective {k : ℕ} {T S : Type*}
    [CommRing T] [Algebra ℂ T] [CommRing S] [Algebra ℂ S]
    (φ : T →ₐ[ℂ] S) (hφ : Function.Injective φ) (hS : NoAlgIndep k S) :
    NoAlgIndep k T := by
  intro f hf
  exact hS (φ ∘ f) (hf.map' hφ)

private lemma noAlgIndep_quotient_of_lt {k : ℕ} {R : Type*}
    [CommRing R] [Algebra ℂ R]
    {q q' : Ideal R} [q.IsPrime] [q'.IsPrime] (hlt : q < q')
    (hq : NoAlgIndep (k + 1) (R ⧸ q)) :
    NoAlgIndep k (R ⧸ q') := by
  intro g hg
  have hlift : ∀ i : Fin (k + 1), ∃ r : R, Ideal.Quotient.mk q' r = g i :=
    fun i => Ideal.Quotient.mk_surjective (g i)
  choose t ht using hlift
  obtain ⟨x, hxq', hxq⟩ : ∃ x ∈ q', x ∉ q := by
    by_contra! h
    exact (ne_of_lt hlt) (le_antisymm (le_of_lt hlt) h)
  let xq : R ⧸ q := Ideal.Quotient.mk q x
  have hxq0 : xq ≠ 0 := fun h0 => hxq (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  let tq : Fin (k + 1) → R ⧸ q := fun i => Ideal.Quotient.mk q (t i)
  let f : Fin (k + 2) → R ⧸ q := Fin.cons xq tq
  apply hq f
  rw [algebraicIndependent_iff]
  intro F hF
  by_contra hFne
  let Q : Polynomial (MvPolynomial (Fin (k + 1)) ℂ) := finSuccEquiv ℂ (k + 1) F
  have hQne : Q ≠ 0 := fun h0 => hFne ((finSuccEquiv ℂ (k + 1)).map_eq_zero_iff.mp h0)
  let r : ℕ := Q.natTrailingDegree
  have hdiv : Polynomial.X ^ r ∣ Q := Polynomial.X_pow_dvd_iff.mpr fun d hd =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  obtain ⟨G, hQG⟩ := hdiv
  have hG0 : G.coeff 0 ≠ 0 := by
    intro h0
    have hcoeff : Q.trailingCoeff = G.coeff 0 := by
      rw [Polynomial.trailingCoeff, show Q.natTrailingDegree = r from rfl, hQG,
        Polynomial.coeff_X_pow_mul']
      simp
    exact Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hQne (hcoeff.trans h0)
  have heval_eq : ∀ H : MvPolynomial (Fin (k + 2)) ℂ,
      aeval f H = Polynomial.eval₂ (aeval tq).toRingHom xq (finSuccEquiv ℂ (k + 1) H) := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C c => simp [finSuccEquiv_apply]
    | add a b ha hb => simp only [map_add, Polynomial.eval₂_add, ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, Polynomial.eval₂_mul, ha]
      congr 1
      refine Fin.cases ?_ ?_ i
      · simp [f, finSuccEquiv_apply]
      · intro j; simp [f, finSuccEquiv_apply]
  have hQeval : Polynomial.eval₂ (aeval tq).toRingHom xq Q = 0 := by
    rw [← heval_eq F, hF]
  rw [hQG, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hQeval
  have hGeval : Polynomial.eval₂ (aeval tq).toRingHom xq G = 0 :=
    (mul_eq_zero.mp hQeval).resolve_left (pow_ne_zero r hxq0)
  let π : R ⧸ q →+* R ⧸ q' := Ideal.Quotient.factor (le_of_lt hlt)
  have hhom : Polynomial.eval₂ (π.comp (aeval tq).toRingHom) (π xq) G = 0 := by
    rw [← Polynomial.hom_eval₂, hGeval, map_zero]
  have hxπ : π xq = 0 := by
    change Ideal.Quotient.mk q' x = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hxq'
  rw [hxπ, Polynomial.eval₂_at_zero] at hhom
  have hcomp : π.comp (aeval (R := ℂ) tq).toRingHom = (aeval (R := ℂ) g).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rfl
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, tq, π,
        Ideal.Quotient.factor_mk]
      exact ht i
  rw [hcomp] at hhom
  exact hG0 (algebraicIndependent_iff.mp hg (G.coeff 0) hhom)

private lemma exists_algebraMap_eq_of_noAlgIndep_zero {S : Type*}
    [CommRing S] [IsDomain S] [Algebra ℂ S] (hS : NoAlgIndep 0 S) (a : S) :
    ∃ c : ℂ, algebraMap ℂ S c = a := by
  have hnot := hS (fun _ : Fin 1 => a)
  rw [algebraicIndependent_iff] at hnot
  push Not at hnot
  obtain ⟨F, hFa, hFne⟩ := hnot
  let e : MvPolynomial (Fin 1) ℂ ≃ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)
  let P : Polynomial ℂ := e F
  have hPne : P ≠ 0 := fun h0 => hFne (e.map_eq_zero_iff.mp h0)
  have hPa : Polynomial.aeval a P = 0 := by
    have halg : (Polynomial.aeval a).comp e.toAlgHom = aeval (fun _ : Fin 1 => a) := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [e]
    have := AlgHom.congr_fun halg F
    simpa [P, hFa] using this
  have hsplit : P.Splits := IsAlgClosed.splits P
  have hprod := hsplit.eq_prod_roots
  have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hPne
  have h0 : Polynomial.aeval a (Polynomial.C P.leadingCoeff *
      (P.roots.map fun r => Polynomial.X - Polynomial.C r).prod) = 0 := by
    rw [← hprod, hPa]
  rw [map_mul, Polynomial.aeval_C] at h0
  have hleadS : algebraMap ℂ S P.leadingCoeff ≠ 0 := by
    intro h
    exact hlead ((RingHom.injective (algebraMap ℂ S)) (h.trans (map_zero _).symm))
  have hprod0 : Polynomial.aeval a
      (P.roots.map fun r => Polynomial.X - Polynomial.C r).prod = 0 :=
    (mul_eq_zero.mp h0).resolve_left hleadS
  rw [map_multiset_prod, Multiset.map_map] at hprod0
  obtain ⟨r, _, hr⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod0)
  simp only [Function.comp_apply, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    sub_eq_zero] at hr
  exact ⟨r, hr.symm⟩

private lemma zeroSet_eq_empty_of_noAlgIndep_zero {n : ℕ}
    {q : Ideal (MvPolynomial (Fin (n + 1)) ℂ)} [q.IsPrime] (hq : IsHomogIdeal q)
    (h0 : NoAlgIndep 0 (MvPolynomial (Fin (n + 1)) ℂ ⧸ q)) :
    zeroSet q = ∅ := by
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨z, hzne, rfl, hzq⟩
  apply hzne
  funext i
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_noAlgIndep_zero h0 (Ideal.Quotient.mk q (X i))
  have hsub : X i - C c ∈ q := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    exact hc.symm
  have hXi : X i ∈ q := by
    let _ := gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
    have hcomp := homogeneousComponent_mem_of_mem hq hsub 1
    have heq : homogeneousComponent 1 (X i - C c : MvPolynomial (Fin (n + 1)) ℂ) = X i := by
      rw [map_sub, homogeneousComponent_eq_self (isHomogeneous_X ℂ i),
        homogeneousComponent_eq_zero_of_isHomogeneous_ne (isHomogeneous_C (Fin (n + 1)) c)
          (by omega), sub_zero]
    rwa [heq] at hcomp
  simpa only [eval_X, Pi.zero_apply] using hzq (X i) hXi

private lemma noAlgIndep_quotient_of_avoiding_forms {m j : ℕ}
    {p : Ideal (MvPolynomial (Fin (m + 1)) ℂ)} [p.IsPrime] (hp : IsHomogIdeal p)
    (M : Fin (j + 1) → Fin (m + 1) → ℂ)
    (hM : ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → (∀ f ∈ p, eval z f = 0) →
      ∃ r : Fin (j + 1), (∑ i, M r i * z i) ≠ 0) :
    NoAlgIndep (j + 1) (MvPolynomial (Fin (m + 1)) ℂ ⧸ p) := by
  let Mpoly : Fin (j + 1) → MvPolynomial (Fin (m + 1)) ℂ :=
    fun r => ∑ i, C (M r i) * X i
  have hMhom : ∀ r, (Mpoly r).IsHomogeneous 1 := fun r =>
    IsHomogeneous.sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
  have hisol : ∀ z : Fin (m + 1) → ℂ,
      (∀ f ∈ (p : Set (MvPolynomial (Fin (m + 1)) ℂ)) ∪ Set.range Mpoly, eval z f = 0) → z = 0 := by
    intro z hz
    by_contra hzne
    obtain ⟨r, hr⟩ := hM z hzne fun f hf => hz f (.inl hf)
    apply hr
    simpa only [Mpoly, map_sum, map_mul, eval_C, eval_X] using hz (Mpoly r) (.inr ⟨r, rfl⟩)
  obtain ⟨N, hN⟩ := power_of_only_zero _ hisol
  have hN' : Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ)) ^ N ≤
      p ⊔ Ideal.span (Set.range Mpoly) := by
    refine hN.trans ?_
    rw [Ideal.span_union, Ideal.span_eq]
  let S := MvPolynomial (Fin (m + 1)) ℂ ⧸ p
  let s : Set S := Set.range (fun r : Fin (j + 1) => Ideal.Quotient.mk p (Mpoly r))
  let B : Subalgebra ℂ S := Algebra.adjoin ℂ s
  let MonSet : Set S :=
    {y | ∃ α : Fin (m + 1) →₀ ℕ, α.sum (fun _ k => k) < N ∧ y = Ideal.Quotient.mk p (monomial α 1)}
  have hMonFin : MonSet.Finite := by
    let idxSet : Set (Fin (m + 1) →₀ ℕ) := {α | α.sum (fun _ k => k) < N}
    have hidxFin : idxSet.Finite := by
      let φ : idxSet → (Fin (m + 1) → Fin N) := fun α i =>
        ⟨α.1 i, by
          have hle : α.1 i ≤ α.1.sum (fun _ k => k) := by
            by_cases hi : i ∈ α.1.support
            · exact Finset.single_le_sum (f := fun j => α.1 j) (fun _ _ => Nat.zero_le _) hi
            · simp [Finsupp.notMem_support_iff.mp hi]
          exact lt_of_le_of_lt hle α.2⟩
      have hinj : Function.Injective φ := by
        intro α β h
        apply Subtype.ext
        ext i
        have := congrFun h i
        simpa [φ] using congrArg Fin.val this
      exact Set.finite_coe_iff.mp (Finite.of_injective φ hinj)
    refine (hidxFin.image (fun α => Ideal.Quotient.mk p (monomial α 1))).subset ?_
    rintro y ⟨α, hα, rfl⟩
    exact ⟨α, hα, rfl⟩
  let W : Submodule B S := Submodule.span B MonSet
  have hW_hom : ∀ d : ℕ, ∀ q : MvPolynomial (Fin (m + 1)) ℂ, q.IsHomogeneous d →
      Ideal.Quotient.mk p q ∈ W := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro q hq
      by_cases hd : d < N
      · rw [q.as_sum, map_sum]
        refine Submodule.sum_mem W fun α hα => ?_
        have hαdeg : α.sum (fun _ k => k) < N := by
          have := hq (mem_support_iff.mp hα)
          have heq : α.sum (fun _ k => k) = d := by
            simpa [Finsupp.weight_apply, Finsupp.sum] using this
          omega
        have hmon : Ideal.Quotient.mk p (monomial α (q.coeff α)) =
            (algebraMap ℂ B (q.coeff α)) • Ideal.Quotient.mk p (monomial α 1) := by
          have hcm : monomial α (q.coeff α) = C (q.coeff α) * monomial α 1 := by
            rw [C_mul_monomial, mul_one]
          rw [hcm, map_mul]
          rfl
        rw [hmon]
        exact Submodule.smul_mem W _ (Submodule.subset_span ⟨α, hαdeg, rfl⟩)
      · push Not at hd
        have hqpow : q ∈ Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ)) ^ N := by
          let I_irrel : Ideal (MvPolynomial (Fin (m + 1)) ℂ) :=
            Ideal.span (Set.range (X : Fin (m + 1) → MvPolynomial (Fin (m + 1)) ℂ))
          have hpow_le : I_irrel ^ d ≤ I_irrel ^ N := Ideal.pow_le_pow_right hd
          exact hpow_le (degree_mem_power d q hq)
        have hqmem : q ∈ p ⊔ Ideal.span (Set.range Mpoly) := hN' hqpow
        obtain ⟨u, hu, v, hv, hquv⟩ := Submodule.mem_sup.mp hqmem
        obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun (R := MvPolynomial (Fin (m + 1)) ℂ)).mp hv
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · have hu0 : homogeneousComponent 0 u ∈ p := by
            let _ := gradedAlgebra (σ := Fin (m + 1)) (R := ℂ)
            exact homogeneousComponent_mem_of_mem hp hu 0
          have hv0 : homogeneousComponent 0 v = 0 := by
            rw [← hc, map_sum]
            refine Finset.sum_eq_zero fun r _ => ?_
            have h0 : homogeneousComponent 0 (c r * Mpoly r) = 0 := by
              conv_lhs => rw [← (c r).sum_homogeneousComponent, Finset.sum_mul]
              rw [map_sum]
              refine Finset.sum_eq_zero fun k _ => ?_
              exact homogeneousComponent_eq_zero_of_isHomogeneous_ne
                ((homogeneousComponent_isHomogeneous k (c r)).mul (hMhom r)) (by omega)
            exact h0
          have hq0 : q = homogeneousComponent 0 u := by
            have := congrArg (homogeneousComponent 0) hquv.symm
            rw [homogeneousComponent_eq_self hq, map_add, hv0, add_zero] at this
            exact this
          have hqp : q ∈ p := hq0 ▸ hu0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr hqp]
          exact Submodule.zero_mem W
        · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdpos)
          have hcomp := congrArg (homogeneousComponent (d' + 1)) hquv.symm
          rw [homogeneousComponent_eq_self hq, map_add, ← hc, map_sum] at hcomp
          have hu' : homogeneousComponent (d' + 1) u ∈ p := by
            let _ := gradedAlgebra (σ := Fin (m + 1)) (R := ℂ)
            exact homogeneousComponent_mem_of_mem hp hu (d' + 1)
          have hmk : Ideal.Quotient.mk p q =
              ∑ r : Fin (j + 1),
                (⟨Ideal.Quotient.mk p (Mpoly r), Algebra.subset_adjoin ⟨r, rfl⟩⟩ : B) •
                  Ideal.Quotient.mk p (homogeneousComponent d' (c r)) := by
            rw [hcomp, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu', zero_add, map_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [homogeneousComponent_mul_homogeneous_one d' (c r) (Mpoly r) (hMhom r), map_mul,
              mul_comm]
            rfl
          rw [hmk]
          refine Submodule.sum_mem W fun r _ => ?_
          exact Submodule.smul_mem W _ (ih d' (Nat.lt_succ_self d') _
            (homogeneousComponent_isHomogeneous d' (c r)))
  have hWtop : W = ⊤ := by
    rw [eq_top_iff]
    intro y _
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk p q ∈ W
    rw [← q.sum_homogeneousComponent, map_sum]
    exact Submodule.sum_mem W fun d _ => hW_hom d _ (homogeneousComponent_isHomogeneous d q)
  have hfin : Module.Finite B S := by
    refine Module.finite_def.mpr ?_
    rw [← hWtop]
    exact ⟨hMonFin.toFinset, by simp [W]⟩
  have hint : Algebra.IsIntegral B S := Algebra.IsIntegral.of_finite B S
  have halg : Algebra.IsAlgebraic B S := hint.isAlgebraic
  have htrdeg : Algebra.trdeg ℂ S ≤ Cardinal.mk s := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ s
  have hsle : Cardinal.mk s ≤ ((j + 1 : ℕ) : Cardinal) := by
    calc Cardinal.mk s ≤ Cardinal.mk (Fin (j + 1)) := Cardinal.mk_range_le
      _ = ((j + 1 : ℕ) : Cardinal) := by simp
  intro f hf
  have hfle : ((j + 2 : ℕ) : Cardinal) ≤ Algebra.trdeg ℂ S := by
    have hcard := hf.cardinalMk_le_trdeg
    rw [Cardinal.mk_fintype, Fintype.card_fin] at hcard
    exact hcard
  have hbad : ((j + 2 : ℕ) : Cardinal) ≤ ((j + 1 : ℕ) : Cardinal) :=
    hfle.trans (htrdeg.trans hsle)
  have hnat : j + 2 ≤ j + 1 := Nat.cast_le.mp hbad
  omega

private lemma smallSupport_zeroSet_of_noAlgIndep {n : ℕ} :
    ∀ d : ℕ, ∀ q : Ideal (MvPolynomial (Fin (n + 1)) ℂ), [q.IsPrime] → IsHomogIdeal q →
      NoAlgIndep (d + 1) (MvPolynomial (Fin (n + 1)) ℂ ⧸ q) →
      SmallSupport n d (zeroSet q) := by
  intro d
  induction d with
  | zero =>
    intro q _ hq hno
    by_cases hemp : zeroSet q = ∅
    · rw [hemp]
      exact ⟨projAlg_empty n, 0, fun _ _ h => h.elim⟩
    · have hex : ∃ i₀ : Fin (n + 1), X i₀ ∉ q := by
        by_contra! hall
        apply hemp
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨z, hzne, rfl, hzq⟩
        exact hzne (funext fun i => by simpa only [eval_X, Pi.zero_apply] using hzq (X i) (hall i))
      obtain ⟨i₀, hi₀⟩ := hex
      let J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := q ⊔ Ideal.span {X i₀}
      have hJhom : IsHomogIdeal J :=
        isHomogIdeal_sup hq (isHomogIdeal_span {X i₀} (by rintro _ rfl; exact ⟨1, isHomogeneous_X ℂ i₀⟩))
      have hqltJ : q < J :=
        lt_of_le_of_ne le_sup_left fun heq => hi₀ (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
      have hJemp : ∀ K : Ideal (MvPolynomial (Fin (n + 1)) ℂ), IsHomogIdeal K → J ≤ K →
          zeroSet K = ∅ := by
        intro K hK
        refine homog_noetherian_ind (fun K => J ≤ K → zeroSet K = ∅)
          (fun _ => zeroSet_top) ?_ ?_ K hK
        · intro q' hq' hq'p hJK
          have hlt : q < q' := lt_of_lt_of_le hqltJ hJK
          have h0 : NoAlgIndep 0 (MvPolynomial (Fin (n + 1)) ℂ ⧸ q') :=
            noAlgIndep_quotient_of_lt hlt hno
          exact zeroSet_eq_empty_of_noAlgIndep_zero hq' h0
        · intro I _ f g _ _ _ _ hfg ihf ihg hJI
          rw [zeroSet_sup_union hfg, ihf (hJI.trans le_sup_left), ihg (hJI.trans le_sup_left),
            Set.union_empty]
      have hJ0 : zeroSet J = ∅ := hJemp J hJhom le_rfl
      refine ⟨projAlg_zeroSet hq, fun _ i => if i = i₀ then 1 else 0, fun z hzne hz => ?_⟩
      refine ⟨0, ?_⟩
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      intro hzi₀
      obtain ⟨w, hwne, hzw, hwq⟩ := hz
      have hwi₀ : w i₀ = 0 := by
        obtain ⟨c, hc, rfl⟩ := (projPt_eq_iff_exists_smul hzne hwne).mp hzw.symm
        simp [hzi₀]
      have hwJ : projPt w ∈ zeroSet J := by
        refine ⟨w, hwne, rfl, fun f hf => ?_⟩
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
        rw [map_add, hwq a ha, map_mul, eval_X, hwi₀, zero_mul, add_zero]
      rw [hJ0] at hwJ
      exact hwJ
  | succ d ih =>
    intro q _ hq hno
    by_cases hemp : zeroSet q = ∅
    · rw [hemp]
      exact ⟨projAlg_empty n, 0, fun _ _ h => h.elim⟩
    · have hex : ∃ i₀ : Fin (n + 1), X i₀ ∉ q := by
        by_contra! hall
        apply hemp
        ext x
        simp only [Set.mem_empty_iff_false, iff_false]
        rintro ⟨z, hzne, rfl, hzq⟩
        exact hzne (funext fun i => by simpa only [eval_X, Pi.zero_apply] using hzq (X i) (hall i))
      obtain ⟨i₀, hi₀⟩ := hex
      let J : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := q ⊔ Ideal.span {X i₀}
      have hJhom : IsHomogIdeal J :=
        isHomogIdeal_sup hq (isHomogIdeal_span {X i₀} (by rintro _ rfl; exact ⟨1, isHomogeneous_X ℂ i₀⟩))
      have hqltJ : q < J :=
        lt_of_le_of_ne le_sup_left fun heq => hi₀ (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
      have hJss : ∀ K : Ideal (MvPolynomial (Fin (n + 1)) ℂ), IsHomogIdeal K → J ≤ K →
          SmallSupport n d (zeroSet K) := by
        intro K hK
        refine homog_noetherian_ind (fun K => J ≤ K → SmallSupport n d (zeroSet K))
          (fun _ => by rw [zeroSet_top]; exact ⟨projAlg_empty n, 0, fun _ _ h => h.elim⟩)
          ?_ ?_ K hK
        · intro q' hq' hq'p hJK
          have hlt : q < q' := lt_of_lt_of_le hqltJ hJK
          have hd' : NoAlgIndep (d + 1) (MvPolynomial (Fin (n + 1)) ℂ ⧸ q') :=
            noAlgIndep_quotient_of_lt hlt hno
          exact ih q' hq' hd'
        · intro I _ f g _ _ _ _ hfg ihf ihg hJI
          rw [zeroSet_sup_union hfg]
          exact union_support (ihf (hJI.trans le_sup_left)) (ihg (hJI.trans le_sup_left))
      obtain ⟨_, L', hL'⟩ := hJss J hJhom le_rfl
      let L : Fin (d + 2) → Fin (n + 1) → ℂ :=
        Fin.cons (fun i => if i = i₀ then 1 else 0) L'
      refine ⟨projAlg_zeroSet hq, L, fun z hzne hz => ?_⟩
      by_cases hzi₀ : z i₀ = 0
      · obtain ⟨w, hwne, hzw, hwq⟩ := hz
        have hwi₀ : w i₀ = 0 := by
          obtain ⟨c, hc, rfl⟩ := (projPt_eq_iff_exists_smul hzne hwne).mp hzw.symm
          simp [hzi₀]
        have hzJ : projPt z ∈ zeroSet J := by
          rw [← hzw]
          refine ⟨w, hwne, rfl, fun f hf => ?_⟩
          obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
          rw [map_add, hwq a ha, map_mul, eval_X, hwi₀, zero_mul, add_zero]
        obtain ⟨r, hr⟩ := hL' z hzne hzJ
        exact ⟨r.succ, hr⟩
      · refine ⟨0, ?_⟩
        simpa [L] using hzi₀

private lemma smallSupport_singleton {n j : ℕ} {c : Fin (n + 1) → ℂ} (hc : c ≠ 0) :
    SmallSupport n j {projPt c} := by
  let Eqs : Set (MvPolynomial (Fin (n + 1)) ℂ) :=
    {g | ∃ a b : Fin (n + 1), g = C (c a) * X b - C (c b) * X a}
  have hAlg : ProjAlg n {projPt c} := by
    refine ⟨Eqs, ?_, fun x => ?_⟩
    · rintro _ ⟨a, b, rfl⟩
      exact ⟨1, (isHomogeneous_C_mul_X (c a) b).sub (isHomogeneous_C_mul_X (c b) a)⟩
    · constructor
      · rintro rfl
        refine ⟨c, hc, rfl, ?_⟩
        rintro _ ⟨a, b, rfl⟩
        simp only [map_sub, map_mul, eval_C, eval_X]
        ring
      · rintro ⟨y, hy, rfl, hyEqs⟩
        rw [Set.mem_singleton_iff]
        symm
        rw [projPt_eq_iff_cross_zero hc hy]
        intro a b
        simpa only [map_sub, map_mul, eval_C, eval_X] using hyEqs _ ⟨a, b, rfl⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc
  refine ⟨hAlg, fun _ i => if i = i₀ then 1 else 0, fun y hy hyc => ?_⟩
  refine ⟨0, ?_⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hyc' : projPt y = projPt c := Set.mem_singleton_iff.mp hyc
  obtain ⟨μ, hμ, hyeq⟩ := (projPt_eq_iff_exists_smul hc hy).mp hyc'.symm
  rw [hyeq]
  exact mul_ne_zero hμ hi₀

private lemma exists_cover_smallSupport {m n j : ℕ} {A : Set (HSpace m)}
    {F : HSpace m → HSpace n}
    (hA : SmallSupport m j A)
    (hreg : ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ A →
      ∃ (e : ℕ) (P : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ A →
          (fun i => eval w (P i)) ≠ 0 →
          projPt (fun i => eval w (P i)) = F (projPt w)) :
    ∃ B : Set (HSpace n), F '' A ⊆ B ∧ SmallSupport n j B := by
  obtain ⟨⟨EA, homEA, hAeq⟩, M, hM⟩ := hA
  let IA : Ideal (MvPolynomial (Fin (m + 1)) ℂ) := Ideal.span EA
  have hIAhom : IsHomogIdeal IA := isHomogIdeal_span EA homEA
  have hIAzero : zeroSet IA = A := by
    ext x
    rw [hAeq x]
    constructor
    · rintro ⟨z, hz, rfl, hI⟩
      exact ⟨z, hz, rfl, fun f hf => hI f (Ideal.subset_span hf)⟩
    · rintro ⟨z, hz, rfl, hEA⟩
      refine ⟨z, hz, rfl, fun f hf => ?_⟩
      have hle : IA ≤ RingHom.ker (eval z) := Ideal.span_le.mpr fun g hg => hEA g hg
      exact hle hf
  have hcover : ∀ I : Ideal (MvPolynomial (Fin (m + 1)) ℂ), IsHomogIdeal I → IA ≤ I →
      ∃ B : Set (HSpace n), F '' zeroSet I ⊆ B ∧ SmallSupport n j B := by
    intro I
    refine WellFoundedGT.induction
      (motive := fun I => IsHomogIdeal I → IA ≤ I →
        ∃ B : Set (HSpace n), F '' zeroSet I ⊆ B ∧ SmallSupport n j B) I ?_
    intro J ih hJ hIAJ
    by_cases hJtop : J = ⊤
    · subst hJtop
      exact ⟨∅, by rw [zeroSet_top, Set.image_empty], ⟨projAlg_empty n, 0, fun _ _ h => h.elim⟩⟩
    by_cases hJp : J.IsPrime
    · by_cases hemp : zeroSet J = ∅
      · exact ⟨∅, by rw [hemp, Set.image_empty], ⟨projAlg_empty n, 0, fun _ _ h => h.elim⟩⟩
      · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        obtain ⟨z₀, hz₀ne, rfl, hz₀p⟩ := hx₀
        have hz₀A : projPt z₀ ∈ A := by
          rw [← hIAzero]
          exact zeroSet_mono hIAJ ⟨z₀, hz₀ne, rfl, hz₀p⟩
        obtain ⟨e, P, hPhom, hPz₀, hPeq⟩ := hreg z₀ hz₀ne hz₀A
        let I' : Ideal (MvPolynomial (Fin (m + 1)) ℂ) := J ⊔ Ideal.span (Set.range P)
        have hI'hom : IsHomogIdeal I' :=
          isHomogIdeal_sup hJ
            (isHomogIdeal_span (Set.range P) (by rintro _ ⟨i, rfl⟩; exact ⟨e, hPhom i⟩))
        have hplt : J < I' := by
          obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hPz₀
          have hPi₀ : P i₀ ∉ J := fun hmem => hi₀ (hz₀p (P i₀) hmem)
          exact lt_of_le_of_ne le_sup_left fun heq =>
            hPi₀ (heq ▸ Ideal.mem_sup_right (Ideal.subset_span ⟨i₀, rfl⟩))
        obtain ⟨B', hB'sub, hB'ss⟩ := ih I' hplt hI'hom (hIAJ.trans le_sup_left)
        rcases Nat.eq_zero_or_pos e with rfl | hepos
        · let c : Fin (n + 1) → ℂ := fun i => eval z₀ (P i)
          have hcne : c ≠ 0 := hPz₀
          have hPconst : ∀ i : Fin (n + 1), P i = C (c i) := by
            intro i
            have h0 := hPhom i
            have htot : (P i).totalDegree = 0 := h0.totalDegree_le.antisymm (Nat.zero_le _)
            have hC : P i = C ((P i).coeff 0) := totalDegree_eq_zero_iff_eq_C.mp htot
            have hval : c i = (P i).coeff 0 := by
              change eval z₀ (P i) = (P i).coeff 0
              conv_lhs => rw [hC]
              rw [eval_C]
            rw [hval, ← hC]
          refine ⟨{projPt c} ∪ B', ?_, union_support (smallSupport_singleton hcne) hB'ss⟩
          rintro y ⟨x, hx, rfl⟩
          obtain ⟨w, hwne, rfl, hwp⟩ := hx
          have hwA : projPt w ∈ A := by
            rw [← hIAzero]
            exact zeroSet_mono hIAJ ⟨w, hwne, rfl, hwp⟩
          have hPw : (fun i => eval w (P i)) = c := by
            funext i
            rw [hPconst i, eval_C]
          left
          rw [Set.mem_singleton_iff, ← hPeq w hwne hwA (hPw.symm ▸ hcne), hPw]
        · let φ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin (m + 1)) ℂ ⧸ J :=
            aeval (fun i => Ideal.Quotient.mk J (P i))
          let q : Ideal (MvPolynomial (Fin (n + 1)) ℂ) := RingHom.ker φ.toRingHom
          have : J.IsPrime := hJp
          have : q.IsPrime := RingHom.ker_isPrime φ.toRingHom
          have hφ_eq : ∀ h : MvPolynomial (Fin (n + 1)) ℂ,
              φ h = Ideal.Quotient.mk J (aeval P h) := by
            intro h
            induction h using MvPolynomial.induction_on with
            | C a =>
              simp only [φ, aeval_C]
              rfl
            | add a b ha hb => simp only [map_add, ha, hb]
            | mul_X a i ha => simp only [map_mul, ha, φ, aeval_X]
          have hqhom : IsHomogIdeal q := by
            let _ := gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)
            intro d h hh
            have hae : aeval P h ∈ J := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, ← hφ_eq]
              exact hh
            have hcomp_eq : homogeneousComponent (e * d) (aeval P h) =
                aeval P (homogeneousComponent d h) := by
              conv_lhs => rw [← h.sum_homogeneousComponent, map_sum, map_sum]
              have hterm : ∀ k ∈ Finset.range (h.totalDegree + 1),
                  homogeneousComponent (e * d) (aeval P (homogeneousComponent k h)) =
                    if k = d then aeval P (homogeneousComponent d h) else 0 := by
                intro k _
                have hhk := aeval_isHomogeneous P hPhom (homogeneousComponent k h)
                  (homogeneousComponent_isHomogeneous k h)
                split_ifs with hkd
                · subst hkd
                  exact homogeneousComponent_eq_self hhk
                · refine homogeneousComponent_eq_zero_of_isHomogeneous_ne hhk ?_
                  intro heq
                  exact hkd (Nat.eq_of_mul_eq_mul_left hepos heq)
              rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
              split_ifs with hdmem
              · rfl
              · have h0 : homogeneousComponent d h = 0 := by
                  rw [homogeneousComponent_eq_zero]
                  simp only [Finset.mem_range] at hdmem
                  omega
                rw [h0, map_zero]
            have hmemJ : aeval P (homogeneousComponent d h) ∈ J := by
              rw [← hcomp_eq]
              let _ := gradedAlgebra (σ := Fin (m + 1)) (R := ℂ)
              exact homogeneousComponent_mem_of_mem hJ hae (e * d)
            have hdec : ((DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) ℂ) h d :
                MvPolynomial (Fin (n + 1)) ℂ)) = homogeneousComponent d h :=
              MvPolynomial.decomposition.decompose'_apply h d
            rw [hdec]
            change φ (homogeneousComponent d h) = 0
            rw [hφ_eq, Ideal.Quotient.eq_zero_iff_mem]
            exact hmemJ
          have hnoJ : NoAlgIndep (j + 1) (MvPolynomial (Fin (m + 1)) ℂ ⧸ J) := by
            refine noAlgIndep_quotient_of_avoiding_forms hJ M fun z hzne hzJ => ?_
            apply hM z hzne
            rw [← hIAzero]
            exact zeroSet_mono hIAJ ⟨z, hzne, rfl, hzJ⟩
          have hnoq : NoAlgIndep (j + 1) (MvPolynomial (Fin (n + 1)) ℂ ⧸ q) := by
            let ψ : MvPolynomial (Fin (n + 1)) ℂ ⧸ q →ₐ[ℂ]
                MvPolynomial (Fin (m + 1)) ℂ ⧸ J :=
              Ideal.Quotient.liftₐ q φ fun a ha => ha
            have hψinj : Function.Injective ψ := by
              rw [injective_iff_map_eq_zero]
              intro a ha
              obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective a
              exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
            exact noAlgIndep_of_injective ψ hψinj hnoJ
          have hqss : SmallSupport n j (zeroSet q) :=
            smallSupport_zeroSet_of_noAlgIndep j q hqhom hnoq
          refine ⟨zeroSet q ∪ B', ?_, union_support hqss hB'ss⟩
          rintro y ⟨x, hx, rfl⟩
          obtain ⟨w, hwne, rfl, hwJ⟩ := hx
          by_cases hPw : (fun i => eval w (P i)) = 0
          · right
            apply hB'sub
            refine ⟨projPt w, ⟨w, hwne, rfl, fun f hf => ?_⟩, rfl⟩
            obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hf
            rw [map_add, hwJ a ha, zero_add]
            have hle : Ideal.span (Set.range P) ≤ RingHom.ker (eval w) := by
              rw [Ideal.span_le]
              rintro _ ⟨i, rfl⟩
              exact congrFun hPw i
            exact hle hb
          · left
            have hwA : projPt w ∈ A := by
              rw [← hIAzero]
              exact zeroSet_mono hIAJ ⟨w, hwne, rfl, hwJ⟩
            refine ⟨fun i => eval w (P i), hPw, hPeq w hwne hwA hPw, fun h hh => ?_⟩
            have hae : aeval P h ∈ J := by
              rw [← Ideal.Quotient.eq_zero_iff_mem, ← hφ_eq]
              exact hh
            have heval : ∀ h' : MvPolynomial (Fin (n + 1)) ℂ,
                eval (fun i => eval w (P i)) h' = eval w (aeval P h') := by
              intro h'
              induction h' using MvPolynomial.induction_on with
              | C c => simp
              | add a b ha hb => simp only [map_add, ha, hb]
              | mul_X a i ha => simp only [map_mul, ha, eval_X, aeval_X]
            rw [heval h]
            exact hwJ (aeval P h) hae
    · let _ := gradedAlgebra (σ := Fin (m + 1)) (R := ℂ)
      have hnot : ¬ ∀ {x y : MvPolynomial (Fin (m + 1)) ℂ},
          SetLike.IsHomogeneousElem (homogeneousSubmodule (Fin (m + 1)) ℂ) x →
          SetLike.IsHomogeneousElem (homogeneousSubmodule (Fin (m + 1)) ℂ) y →
          x * y ∈ J → x ∈ J ∨ y ∈ J := fun hall =>
        hJp (Ideal.IsHomogeneous.isPrime_of_homogeneous_mem_or_mem hJ hJtop hall)
      push Not at hnot
      obtain ⟨f, g, hf, hg, hfg, hfn, hgn⟩ := hnot
      have hJf : IsHomogIdeal (J ⊔ Ideal.span {f}) :=
        isHomogIdeal_sup hJ (isHomogIdeal_span {f} (by rintro _ rfl; exact hf))
      have hJg : IsHomogIdeal (J ⊔ Ideal.span {g}) :=
        isHomogIdeal_sup hJ (isHomogIdeal_span {g} (by rintro _ rfl; exact hg))
      have hltf : J < J ⊔ Ideal.span {f} :=
        lt_of_le_of_ne le_sup_left fun heq => hfn (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
      have hltg : J < J ⊔ Ideal.span {g} :=
        lt_of_le_of_ne le_sup_left fun heq => hgn (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
      obtain ⟨B1, hB1sub, hB1ss⟩ := ih _ hltf hJf (hIAJ.trans le_sup_left)
      obtain ⟨B2, hB2sub, hB2ss⟩ := ih _ hltg hJg (hIAJ.trans le_sup_left)
      refine ⟨B1 ∪ B2, ?_, union_support hB1ss hB2ss⟩
      rw [zeroSet_sup_union hfg, Set.image_union]
      exact Set.union_subset_union hB1sub hB2sub
  simpa [hIAzero] using hcover IA hIAhom le_rfl

private theorem regular_image_smallSupport {m n j : ℕ} {A : Set (HSpace m)}
    {F : HSpace m → HSpace n} (hA : SmallSupport m j A)
    (hreg : ∀ z : Fin (m + 1) → ℂ, z ≠ 0 → projPt z ∈ A →
      ∃ (e : ℕ) (P : Fin (n + 1) → MvPolynomial (Fin (m + 1)) ℂ),
        (∀ i, (P i).IsHomogeneous e) ∧ (fun i => eval z (P i)) ≠ 0 ∧
        ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ A →
          (fun i => eval w (P i)) ≠ 0 →
          projPt (fun i => eval w (P i)) = F (projPt w)) :
    SmallSupport n j (F '' A) := by
  have hAlg : ProjAlg n (F '' A) := projAlg_image hA.1 hreg
  obtain ⟨B, hsub, _, L, hL⟩ := exists_cover_smallSupport hA hreg
  exact ⟨hAlg, L, fun y hy hyFA => hL y hy (hsub hyFA)⟩

/-! ### Part 2: Smooth projective geometry of the Segre product `X × ℙ^m` -/

/-- Second partial trace `HSpace N → HSpace m`, recovering `projPt w` on `z ⊗ w`. -/
private lemma trace_second {n m N : ℕ} (e : Fin (n + 1) × Fin (m + 1) ≃ Fin (N + 1))
    {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) (w : Fin (m + 1) → ℂ) :
    (fun ab : Fin (m + 1) × Fin (m + 1) =>
      ∑ i, projPt (fun p => z (e.symm p).1 * w (e.symm p).2)
        (e (i, ab.1), e (i, ab.2))) = projPt w := by
  have tr : (∑ i, projPt z (i, i)) = 1 := by
    unfold projPt
    rw [← Finset.sum_div, div_self (sum_mul_star_ne_zero hz)]
  funext ab
  simp only [tensor_projector, e.symm_apply_apply, ← Finset.sum_mul, tr, one_mul]

/-- The Segre product `Z = X × ℙ^m` is projective algebraic. -/
private lemma segre_projAlg {n m N : ℕ} (e : Fin (n + 1) × Fin (m + 1) ≃ Fin (N + 1))
    {X : Set (HSpace n)} (hX : ProjAlg n X) :
    ProjAlg N {p | ∃ z : Fin (n + 1) → ℂ, ∃ w : Fin (m + 1) → ℂ,
      z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ X ∧
      projPt (fun j => z (e.symm j).1 * w (e.symm j).2) = p} := by
  obtain ⟨EX, homEX, hXeq⟩ := hX
  let Minors : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {g | ∃ (i j : Fin (n + 1)) (a b : Fin (m + 1)),
      g = MvPolynomial.X (e (i, a)) * MvPolynomial.X (e (j, b)) -
          MvPolynomial.X (e (i, b)) * MvPolynomial.X (e (j, a))}
  let Slices : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {g | ∃ f ∈ EX, ∃ a : Fin (m + 1), g = MvPolynomial.rename (fun i => e (i, a)) f}
  refine ⟨Minors ∪ Slices, ?_, fun x => ?_⟩
  · rintro g (⟨i, j, a, b, rfl⟩ | ⟨f, hf, a, rfl⟩)
    · refine ⟨2, ?_⟩
      have h1 : (MvPolynomial.X (e (i, a)) * MvPolynomial.X (e (j, b)) :
          MvPolynomial (Fin (N + 1)) ℂ).IsHomogeneous 2 :=
        (isHomogeneous_X ℂ (e (i, a))).mul (isHomogeneous_X ℂ (e (j, b)))
      have h2 : (MvPolynomial.X (e (i, b)) * MvPolynomial.X (e (j, a)) :
          MvPolynomial (Fin (N + 1)) ℂ).IsHomogeneous 2 :=
        (isHomogeneous_X ℂ (e (i, b))).mul (isHomogeneous_X ℂ (e (j, a)))
      exact h1.sub h2
    · obtain ⟨k, hk⟩ := homEX f hf
      refine ⟨k, ?_⟩
      simpa only [rename_eq_aeval, Function.comp_def, one_mul] using
        aeval_isHomogeneous (fun i => (MvPolynomial.X (e (i, a)) : MvPolynomial (Fin (N + 1)) ℂ))
          (fun _ => isHomogeneous_X ℂ _) f hk
  · constructor
    · rintro ⟨z, w, hz, hw, hzX, rfl⟩
      refine ⟨fun p => z (e.symm p).1 * w (e.symm p).2, tensor_nonzero e hz hw, rfl, ?_⟩
      rintro g (⟨i, j, a, b, rfl⟩ | ⟨f, hf, a, rfl⟩)
      · simp only [map_sub, map_mul, eval_X, Equiv.symm_apply_apply]
        ring
      · obtain ⟨k, hk⟩ := homEX f hf
        obtain ⟨z', hz', hzz', hz'EX⟩ := (hXeq (projPt z)).mp hzX
        obtain ⟨μ, _, hz_eq⟩ := (projPt_eq_iff_exists_smul hz' hz).mp hzz'
        rw [eval_rename]
        have hcomp : ((fun p => z (e.symm p).1 * w (e.symm p).2) ∘ fun i => e (i, a)) =
            (w a * μ) • z' := by
          funext i
          simp only [Function.comp_apply, Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, hz_eq]
          ring
        rw [hcomp, isHomogeneous_eval_smul hk, hz'EX f hf, mul_zero]
    · rintro ⟨u, hu, rfl, huEqs⟩
      obtain ⟨p₀, hp₀⟩ := Function.ne_iff.mp hu
      let i₀ : Fin (n + 1) := (e.symm p₀).1
      let a₀ : Fin (m + 1) := (e.symm p₀).2
      have hia : u (e (i₀, a₀)) ≠ 0 := by simpa [i₀, a₀] using hp₀
      let z : Fin (n + 1) → ℂ := fun i => u (e (i, a₀))
      let w : Fin (m + 1) → ℂ := fun a => u (e (i₀, a)) / u (e (i₀, a₀))
      have hz : z ≠ 0 := fun h0 => hia (congrFun h0 i₀)
      have hw : w ≠ 0 := by
        intro h0
        have := congrFun h0 a₀
        simp only [w, Pi.zero_apply, div_self hia] at this
        exact one_ne_zero this
      have hzX : projPt z ∈ X := by
        rw [hXeq]
        refine ⟨z, hz, rfl, fun f hf => ?_⟩
        have hslice := huEqs _ (.inr ⟨f, hf, a₀, rfl⟩)
        simpa only [eval_rename, Function.comp_def, z] using hslice
      have hu_eq : (fun p => z (e.symm p).1 * w (e.symm p).2) = u := by
        funext p
        let i := (e.symm p).1
        let a := (e.symm p).2
        have hminor := huEqs _ (.inl ⟨i, i₀, a, a₀, rfl⟩)
        simp only [map_sub, map_mul, eval_X] at hminor
        have heq : u (e (i, a)) * u (e (i₀, a₀)) = u (e (i, a₀)) * u (e (i₀, a)) :=
          sub_eq_zero.mp hminor
        have hp_eq : e (i, a) = p := e.apply_symm_apply p
        rw [hp_eq] at heq
        simp only [z, w]
        field_simp [hia]
        linear_combination -heq
      exact ⟨z, w, hz, hw, hzX, by rw [hu_eq]⟩

/-- `projPt` is continuous on `{w | w ≠ 0}`. -/
private lemma continuousOn_projPt (m : ℕ) :
    ContinuousOn (projPt (n := m)) {w : Fin (m + 1) → ℂ | w ≠ 0} := by
  rw [continuousOn_pi]
  intro ⟨a, b⟩
  refine ContinuousOn.div ?_ ?_ fun w hw => sum_mul_star_ne_zero hw
  · exact ((continuous_apply a).mul (continuous_star.comp (continuous_apply b))).continuousOn
  · exact (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).mul (continuous_star.comp (continuous_apply j))).continuousOn

/-- Complex projective space `ℙ^m` as a subset of `HSpace m` is connected. -/
private lemma isConnected_projSpace (m : ℕ) :
    IsConnected {q : HSpace m | ∃ w : Fin (m + 1) → ℂ, w ≠ 0 ∧ projPt w = q} := by
  let P : Set (HSpace m) := {q | ∃ w : Fin (m + 1) → ℂ, w ≠ 0 ∧ projPt w = q}
  have hne : P.Nonempty := ⟨projPt (fun _ => 1), fun _ => 1,
    fun h => one_ne_zero (congrFun h 0), rfl⟩
  suffices hpc : IsPathConnected P from hpc.isConnected
  obtain ⟨q₀, hq₀⟩ := hne
  refine ⟨q₀, hq₀, ?_⟩
  intro q hq
  obtain ⟨w₀, hw₀, rfl⟩ := hq₀
  obtain ⟨w₁, hw₁, rfl⟩ := hq
  by_cases hdep : ∃ c : ℂ, c ≠ 0 ∧ w₁ = c • w₀
  · obtain ⟨c, hc, rfl⟩ := hdep
    rw [projPt_smul hc w₀]
    exact JoinedIn.refl ⟨w₀, hw₀, rfl⟩
  · let γ : unitInterval → (Fin (m + 1) → ℂ) :=
      fun t => ((1 - (t : ℝ) : ℝ) : ℂ) • w₀ + ((t : ℝ) : ℂ) • w₁
    have hγ_ne : ∀ t : unitInterval, γ t ≠ 0 := by
      intro t h0
      rcases eq_or_ne (t : ℝ) 0 with ht0 | ht0
      · have : w₀ = 0 := by simpa [γ, ht0] using h0
        exact hw₀ this
      · rcases eq_or_ne (t : ℝ) 1 with ht1 | ht1
        · have : w₁ = 0 := by simpa [γ, ht1] using h0
          exact hw₁ this
        · apply hdep
          let c : ℂ := -(((1 - (t : ℝ) : ℝ) : ℂ) / ((t : ℝ) : ℂ))
          have htC : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
          have h1tC : ((1 - (t : ℝ) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ht1))
          refine ⟨c, neg_ne_zero.mpr (div_ne_zero h1tC htC), funext fun a => ?_⟩
          have ha := congrFun h0 a
          simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha
          simp only [Pi.smul_apply, smul_eq_mul, c]
          field_simp [htC]
          linear_combination ha
    have hγ_cont : Continuous γ := by
      refine Continuous.add ?_ ?_
      · exact (Complex.continuous_ofReal.comp
          (continuous_const.sub continuous_subtype_val)).smul continuous_const
      · exact (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const
    refine ⟨{
      toFun := fun t => projPt (γ t)
      continuous_toFun := (continuousOn_projPt m).comp_continuous hγ_cont hγ_ne
      source' := by simp [γ]
      target' := by simp [γ]
    }, fun t => ⟨γ t, hγ_ne t, rfl⟩⟩

/-! ### Real differentiability helpers for charts on `Z` -/

private lemma projPt_differentiableAt {n : ℕ} {u : Fin (n + 1) → ℂ} (hu : u ≠ 0) :
    DifferentiableAt ℝ (projPt (n := n)) u := by
  rw [differentiableAt_pi]
  intro ⟨a, b⟩
  let pr : Fin (n + 1) → ((Fin (n + 1) → ℂ) →L[ℝ] ℂ) :=
    fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) k
  have hnum : DifferentiableAt ℝ (fun v : Fin (n + 1) → ℂ => v a * star (v b)) u :=
    (pr a).differentiableAt.mul (Complex.conjCLE.differentiableAt.comp u (pr b).differentiableAt)
  have hden : DifferentiableAt ℝ (fun v : Fin (n + 1) → ℂ => ∑ j, v j * star (v j)) u := by
    refine DifferentiableAt.fun_sum fun j _ => ?_
    exact (pr j).differentiableAt.mul (Complex.conjCLE.differentiableAt.comp u (pr j).differentiableAt)
  have hinv : DifferentiableAt ℝ (fun v : Fin (n + 1) → ℂ => (∑ j, v j * star (v j))⁻¹) u :=
    ((differentiableAt_inv (𝕜 := ℂ) (sum_mul_star_ne_zero hu)).restrictScalars ℝ).comp u hden
  simpa only [projPt, div_eq_mul_inv] using hnum.fun_mul hinv

/-- Smooth projective structure on the Segre product `Z = X × ℙ^m`. -/
private theorem segre_smoothProj {n m N d : ℕ} (e : Fin (n + 1) × Fin (m + 1) ≃ Fin (N + 1))
    {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmoothProj N (d + m) {p | ∃ z : Fin (n + 1) → ℂ, ∃ w : Fin (m + 1) → ℂ,
      z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ X ∧
      projPt (fun j => z (e.symm j).1 * w (e.symm j).2) = p} := by
  let Z : Set (HSpace N) := {p | ∃ z : Fin (n + 1) → ℂ, ∃ w : Fin (m + 1) → ℂ,
    z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ X ∧
    projPt (fun j => z (e.symm j).1 * w (e.symm j).2) = p}
  have hAlg : ProjAlg N Z := segre_projAlg e hX.1
  have hConn : IsConnected Z := by
    let P : Set (HSpace m) := {q | ∃ w : Fin (m + 1) → ℂ, w ≠ 0 ∧ projPt w = q}
    let segre : HSpace n × HSpace m → HSpace N :=
      fun pq ij => pq.1 ((e.symm ij.1).1, (e.symm ij.2).1) * pq.2 ((e.symm ij.1).2, (e.symm ij.2).2)
    have hcont : Continuous segre := by
      rw [continuous_pi_iff]
      intro ij
      exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)
    have hEq : segre '' (X ×ˢ P) = Z := by
      ext p
      constructor
      · rintro ⟨⟨x, q⟩, ⟨hx, ⟨w, hw, rfl⟩⟩, rfl⟩
        obtain ⟨EX, _, hXeq⟩ := hX.1
        obtain ⟨z, hz, rfl, _⟩ := (hXeq x).mp hx
        refine ⟨z, w, hz, hw, hx, ?_⟩
        funext ij
        exact tensor_projector e z w ij
      · rintro ⟨z, w, hz, hw, hzX, rfl⟩
        refine ⟨(projPt z, projPt w), ⟨hzX, w, hw, rfl⟩, ?_⟩
        funext ij
        exact (tensor_projector e z w ij).symm
    rw [← hEq]
    exact (hX.2.1.prod (isConnected_projSpace m)).image segre hcont.continuousOn
  refine ⟨hAlg, hConn, ?_⟩
  -- Build smooth charts of dimension d + m around every p₀ ∈ Z
  intro p₀ hp₀
  obtain ⟨z₀, w₀, hz₀, hw₀, hz₀X, rfl⟩ := hp₀
  obtain ⟨UX, VX, gX, hX_inv, hgX_hol, hVX_open, hz₀VX, hgX_img, hhX_cont, hhX_left, hgX_inj⟩ :=
    hX.2.2 (projPt z₀) hz₀X
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hw₀
  -- Partial traces F : HSpace N →L[ℝ] HSpace n and G : HSpace N →L[ℝ] HSpace m
  let Fclm : HSpace N →L[ℝ] HSpace n :=
    ContinuousLinearMap.pi fun ij =>
      ∑ a : Fin (m + 1), ContinuousLinearMap.proj (R := ℝ) (e (ij.1, a), e (ij.2, a))
  let Gclm : HSpace N →L[ℝ] HSpace m :=
    ContinuousLinearMap.pi fun ab =>
      ∑ i : Fin (n + 1), ContinuousLinearMap.proj (R := ℝ) (e (i, ab.1), e (i, ab.2))
  have hF_apply : ∀ p ij, Fclm p ij = ∑ a, p (e (ij.1, a), e (ij.2, a)) := by
    intro p ij
    simp [Fclm]
  have hG_apply : ∀ p ab, Gclm p ab = ∑ i, p (e (i, ab.1), e (i, ab.2)) := by
    intro p ab
    simp [Gclm]
  -- Coordinate splitters on HChartSpace (d + m)
  let splitL_C : HChartSpace (d + m) →L[ℂ] HChartSpace d :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℂ) (Fin.castAdd m i)
  let splitR_C : HChartSpace (d + m) →L[ℂ] HChartSpace m :=
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.proj (R := ℂ) (Fin.natAdd d k)
  let splitL_R : HChartSpace (d + m) →L[ℝ] HChartSpace d := splitL_C.restrictScalars ℝ
  let splitR_R : HChartSpace (d + m) →L[ℝ] HChartSpace m := splitR_C.restrictScalars ℝ
  -- Standard affine chart on ℙ^m with a₀-th coordinate = 1
  let wLift : HChartSpace m → (Fin (m + 1) → ℂ) := fun v => a₀.insertNth (1 : ℂ) v
  have hwLift_ne : ∀ v, wLift v ≠ 0 := by
    intro v h0
    have := congrFun h0 a₀
    simp [wLift] at this
  let Wm : Set (HSpace m) := {q | q (a₀, a₀) ≠ 0}
  have hWm_open : IsOpen Wm :=
    isOpen_ne.preimage (continuous_apply (a₀, a₀))
  let hm : HSpace m → HChartSpace m := fun q k => q (a₀.succAbove k, a₀) / q (a₀, a₀)
  have hhm_left : ∀ v : HChartSpace m, hm (projPt (wLift v)) = v := by
    intro v
    funext k
    have hnorm := sum_mul_star_ne_zero (hwLift_ne v)
    simp only [hm, projPt, wLift, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same,
      star_one, mul_one] at hnorm ⊢
    field_simp [hnorm]
  have hwLift_Wm : ∀ v, projPt (wLift v) ∈ Wm := by
    intro v
    change projPt (wLift v) (a₀, a₀) ≠ 0
    simp only [projPt, wLift, Fin.insertNth_apply_same, star_one, mul_one]
    exact div_ne_zero one_ne_zero (sum_mul_star_ne_zero (hwLift_ne v))
  have hw_recover : ∀ w : Fin (m + 1) → ℂ, w ≠ 0 → projPt w ∈ Wm →
      projPt (wLift (hm (projPt w))) = projPt w := by
    intro w hw hwWm
    have hwa₀ : w a₀ ≠ 0 := by
      intro h0
      apply hwWm
      simp [projPt, h0]
    have hnorm : (∑ j, w j * star (w j)) ≠ 0 := sum_mul_star_ne_zero hw
    have hsmul : wLift (hm (projPt w)) = (w a₀)⁻¹ • w := by
      funext b
      by_cases hb : b = a₀
      · subst hb
        simp [wLift, hwa₀]
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hb
        simp only [wLift, Fin.insertNth_apply_succAbove, hm, projPt, Pi.smul_apply, smul_eq_mul]
        have hst : star (w a₀) ≠ 0 := star_ne_zero.mpr hwa₀
        field_simp [hnorm, hwa₀, hst]
    rw [hsmul, projPt_smul (inv_ne_zero hwa₀) w]
  -- Define chart data on Z
  let UZ : Set (HChartSpace (d + m)) := splitL_C ⁻¹' UX
  let VZ : Set (HSpace N) := Fclm ⁻¹' VX ∩ Gclm ⁻¹' Wm
  let gZ : HChartSpace (d + m) → (Fin (N + 1) → ℂ) :=
    fun t p => gX (splitL_C t) (e.symm p).1 * wLift (splitR_C t) (e.symm p).2
  let hZ : HSpace N → HChartSpace (d + m) :=
    fun p => Fin.addCases (hX_inv (Fclm p)) (hm (Gclm p))
  have hUZ_open : IsOpen UZ := hgX_hol.1.preimage splitL_C.continuous
  have hVZ_open : IsOpen VZ :=
    (hVX_open.preimage Fclm.continuous).inter (hWm_open.preimage Gclm.continuous)
  have hFp₀ : Fclm (projPt (fun j => z₀ (e.symm j).1 * w₀ (e.symm j).2)) = projPt z₀ := by
    funext ij
    rw [hF_apply]
    exact congrFun (trace_graph e z₀ hw₀) ij
  have hGp₀ : Gclm (projPt (fun j => z₀ (e.symm j).1 * w₀ (e.symm j).2)) = projPt w₀ := by
    funext ab
    rw [hG_apply]
    exact congrFun (trace_second e hz₀ w₀) ab
  have hp₀_VZ : projPt (fun j => z₀ (e.symm j).1 * w₀ (e.symm j).2) ∈ VZ := by
    refine ⟨?_, ?_⟩
    · change Fclm _ ∈ VX; rw [hFp₀]; exact hz₀VX
    · change Gclm _ ∈ Wm; rw [hGp₀]
      change projPt w₀ (a₀, a₀) ≠ 0
      simp only [projPt]
      exact div_ne_zero (mul_ne_zero ha₀ (star_ne_zero.mpr ha₀)) (sum_mul_star_ne_zero hw₀)
  have hgZ_diff : DifferentiableOn ℂ gZ UZ := by
    rw [differentiableOn_pi]
    intro p
    refine DifferentiableOn.mul ?_ ?_
    · exact ((differentiableOn_pi.mp hgX_hol.2.1 (e.symm p).1).comp
        splitL_C.differentiable.differentiableOn fun _ ht => ht)
    · by_cases ha : (e.symm p).2 = a₀
      · rw [ha]
        simpa only [wLift, Fin.insertNth_apply_same] using differentiableOn_const (1 : ℂ)
      · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq ha
        rw [← hk]
        have heq : (fun t => wLift (splitR_C t) (a₀.succAbove k)) =
            fun t => (ContinuousLinearMap.proj (R := ℂ) k) (splitR_C t) := by
          funext t
          simp [wLift]
        rw [heq]
        exact ((ContinuousLinearMap.proj (R := ℂ) k).comp splitR_C).differentiable.differentiableOn
  have hgZ_hol : HolLiftInto Z UZ gZ := by
    refine ⟨hUZ_open, hgZ_diff, fun t ht => ?_⟩
    have hgt := hgX_hol.2.2 (splitL_C t) ht
    exact ⟨tensor_nonzero e hgt.1 (hwLift_ne _),
      gX (splitL_C t), wLift (splitR_C t), hgt.1, hwLift_ne _, hgt.2, rfl⟩
  have hF_gZ : ∀ t : HChartSpace (d + m), Fclm (projPt (gZ t)) = projPt (gX (splitL_C t)) := by
    intro t
    funext ij
    rw [hF_apply]
    exact congrFun (trace_graph e (gX (splitL_C t)) (hwLift_ne (splitR_C t))) ij
  have hG_gZ : ∀ t ∈ UZ, Gclm (projPt (gZ t)) = projPt (wLift (splitR_C t)) := by
    intro t ht
    funext ab
    rw [hG_apply]
    exact congrFun (trace_second e (hgX_hol.2.2 (splitL_C t) ht).1 (wLift (splitR_C t))) ab
  have hgZ_img : (fun t => projPt (gZ t)) '' UZ = Z ∩ VZ := by
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨(hgZ_hol.2.2 t ht).2, ?_, ?_⟩
      · change Fclm (projPt (gZ t)) ∈ VX
        rw [hF_gZ t]
        have hmem : projPt (gX (splitL_C t)) ∈ X ∩ VX := by
          rw [← hgX_img]
          exact ⟨splitL_C t, ht, rfl⟩
        exact hmem.2
      · change Gclm (projPt (gZ t)) ∈ Wm
        rw [hG_gZ t ht]
        exact hwLift_Wm _
    · rintro ⟨⟨z, w, hz, hw, hzX, rfl⟩, hFV, hGW⟩
      have hFp : Fclm (projPt (fun j => z (e.symm j).1 * w (e.symm j).2)) = projPt z := by
        funext ij; rw [hF_apply]; exact congrFun (trace_graph e z hw) ij
      have hGp : Gclm (projPt (fun j => z (e.symm j).1 * w (e.symm j).2)) = projPt w := by
        funext ab; rw [hG_apply]; exact congrFun (trace_second e hz w) ab
      have hzXV : projPt z ∈ X ∩ VX := ⟨hzX, hFp ▸ hFV⟩
      rw [← hgX_img] at hzXV
      obtain ⟨u, huUX, hgu⟩ := hzXV
      have hwWm : projPt w ∈ Wm := hGp ▸ hGW
      let v : HChartSpace m := hm (projPt w)
      let t : HChartSpace (d + m) := Fin.addCases u v
      have htL : splitL_C t = u := by
        funext i
        simp [splitL_C, t]
      have htR : splitR_C t = v := by
        funext k
        simp [splitR_C, t]
      refine ⟨t, by change splitL_C t ∈ UX; rw [htL]; exact huUX, ?_⟩
      funext ij
      change projPt (gZ t) ij = projPt (fun j => z (e.symm j).1 * w (e.symm j).2) ij
      dsimp only [gZ]
      dsimp only at hgu
      rw [tensor_projector, tensor_projector, htL, htR, hgu, hw_recover w hw hwWm]
  have hhZ_cont : ContinuousOn hZ (Z ∩ VZ) := by
    rw [continuousOn_pi]
    intro idx
    refine Fin.addCases (motive := fun idx => ContinuousOn (fun p => hZ p idx) (Z ∩ VZ)) ?_ ?_ idx
    · intro i
      have heq : (fun p => hZ p (Fin.castAdd m i)) = fun p => hX_inv (Fclm p) i := by
        funext p; simp [hZ]
      rw [heq]
      have hmaps : Set.MapsTo Fclm (Z ∩ VZ) (X ∩ VX) := by
        rintro p ⟨⟨z, w, hz, hw, hzX, rfl⟩, hFV, _⟩
        have hFp : Fclm (projPt (fun j => z (e.symm j).1 * w (e.symm j).2)) = projPt z := by
          funext ij; rw [hF_apply]; exact congrFun (trace_graph e z hw) ij
        exact ⟨hFp.symm ▸ hzX, hFV⟩
      exact ((continuousOn_pi.mp hhX_cont i).comp Fclm.continuous.continuousOn hmaps)
    · intro k
      have heq : (fun p => hZ p (Fin.natAdd d k)) =
          fun p => (Gclm p) (a₀.succAbove k, a₀) / (Gclm p) (a₀, a₀) := by
        funext p; simp [hZ, hm]
      rw [heq]
      refine ContinuousOn.div ?_ ?_ fun p hp => hp.2.2
      · exact ((continuous_apply (a₀.succAbove k, a₀)).comp Gclm.continuous).continuousOn
      · exact ((continuous_apply (a₀, a₀)).comp Gclm.continuous).continuousOn
  have hhZ_left : ∀ t ∈ UZ, hZ (projPt (gZ t)) = t := by
    intro t ht
    funext idx
    refine Fin.addCases (motive := fun idx => hZ (projPt (gZ t)) idx = t idx) ?_ ?_ idx
    · intro i
      simp only [hZ, Fin.addCases_left, hF_gZ t, hhX_left (splitL_C t) ht, splitL_C]
      simp
    · intro k
      simp only [hZ, Fin.addCases_right, hG_gZ t ht, hhm_left (splitR_C t), splitR_C]
      simp
  have hgZ_inj : ∀ t ∈ UZ, Function.Injective (fderiv ℝ (fun s => projPt (gZ s)) t) := by
    intro t ht
    rw [injective_iff_map_eq_zero]
    intro δ hδ
    have hgZ_diffAt : DifferentiableAt ℝ gZ t :=
      (hgZ_diff.differentiableAt (hUZ_open.mem_nhds ht)).restrictScalars ℝ
    have hΦ_diffAt : DifferentiableAt ℝ (fun s => projPt (gZ s)) t :=
      (projPt_differentiableAt (hgZ_hol.2.2 t ht).1).comp t hgZ_diffAt
    -- Component 1: splitL_R δ = 0 via Fclm ∘ Φ = (projPt ∘ gX) ∘ splitL_R
    have hgX_diffAt : DifferentiableAt ℝ gX (splitL_R t) :=
      (hgX_hol.2.1.differentiableAt (hgX_hol.1.mem_nhds ht)).restrictScalars ℝ
    have hΦX_diffAt : DifferentiableAt ℝ (fun u => projPt (gX u)) (splitL_R t) :=
      (projPt_differentiableAt (hgX_hol.2.2 (splitL_C t) ht).1).comp (splitL_R t) hgX_diffAt
    have hF_comp : (Fclm ∘ fun s => projPt (gZ s)) = (fun u => projPt (gX u)) ∘ splitL_R := by
      funext s
      exact hF_gZ s
    have hderiv_F :
        (fderiv ℝ (fun u => projPt (gX u)) (splitL_C t)) (splitL_R δ) = 0 := by
      have h1 : fderiv ℝ (Fclm ∘ fun s => projPt (gZ s)) t =
          Fclm.comp (fderiv ℝ (fun s => projPt (gZ s)) t) := by
        rw [fderiv_comp t Fclm.differentiableAt hΦ_diffAt, Fclm.fderiv]
      have h2 : fderiv ℝ ((fun u => projPt (gX u)) ∘ splitL_R) t =
          (fderiv ℝ (fun u => projPt (gX u)) (splitL_R t)).comp splitL_R := by
        rw [fderiv_comp t hΦX_diffAt splitL_R.differentiableAt, splitL_R.fderiv]
      have h12 := congrArg (fun L => L δ) (h2.symm.trans ((congrArg (fun f => fderiv ℝ f t) hF_comp.symm).trans h1))
      simpa only [ContinuousLinearMap.comp_apply, hδ, map_zero, splitL_R,
        ContinuousLinearMap.coe_restrictScalars'] using h12
    have hδL : splitL_R δ = 0 := by
      have hinj := hgX_inj (splitL_C t) ht
      exact hinj (hderiv_F.trans (map_zero _).symm)
    -- Component 2: splitR_R δ = 0 via hm ∘ Gclm ∘ Φ = splitR_R on UZ
    have hhm_diffAt : DifferentiableAt ℝ hm (Gclm (projPt (gZ t))) := by
      rw [differentiableAt_pi]
      intro k
      have hne0 : Gclm (projPt (gZ t)) (a₀, a₀) ≠ 0 := by
        rw [hG_gZ t ht]
        exact hwLift_Wm _
      let prM : (Fin (m + 1) × Fin (m + 1)) → (HSpace m →L[ℝ] ℂ) :=
        fun ab => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) × Fin (m + 1) => ℂ) ab
      have hinv : DifferentiableAt ℝ (fun q : HSpace m => (q (a₀, a₀))⁻¹) (Gclm (projPt (gZ t))) :=
        ((differentiableAt_inv (𝕜 := ℂ) hne0).restrictScalars ℝ).comp (Gclm (projPt (gZ t)))
          (prM (a₀, a₀)).differentiableAt
      simpa only [hm, div_eq_mul_inv, prM, ContinuousLinearMap.proj_apply] using
        (prM (a₀.succAbove k, a₀)).differentiableAt.fun_mul hinv
    have hGΦ_diffAt : DifferentiableAt ℝ (Gclm ∘ fun s => projPt (gZ s)) t :=
      Gclm.differentiableAt.comp t hΦ_diffAt
    have hloc : (hm ∘ (Gclm ∘ fun s => projPt (gZ s))) =ᶠ[nhds t] splitR_R := by
      filter_upwards [hUZ_open.mem_nhds ht] with s hs
      simp only [Function.comp_apply, hG_gZ s hs, hhm_left]
      rfl
    have hδR : splitR_R δ = 0 := by
      have h1 : fderiv ℝ (hm ∘ (Gclm ∘ fun s => projPt (gZ s))) t = splitR_R := by
        rw [hloc.fderiv_eq, splitR_R.fderiv]
      have h2 : fderiv ℝ (hm ∘ (Gclm ∘ fun s => projPt (gZ s))) t =
          (fderiv ℝ hm (Gclm (projPt (gZ t)))).comp
            (Gclm.comp (fderiv ℝ (fun s => projPt (gZ s)) t)) := by
        rw [fderiv_comp t hhm_diffAt hGΦ_diffAt, fderiv_comp t Gclm.differentiableAt hΦ_diffAt,
          Gclm.fderiv]
        rfl
      have h12 := congrArg (fun L => L δ) (h1.symm.trans h2)
      simpa only [ContinuousLinearMap.comp_apply, hδ, map_zero] using h12
    funext idx
    refine Fin.addCases (motive := fun idx => δ idx = 0) ?_ ?_ idx
    · intro i
      simpa [splitL_R, splitL_C] using congrFun hδL i
    · intro k
      simpa [splitR_R, splitR_C] using congrFun hδR k
  exact ⟨UZ, VZ, gZ, hZ, hgZ_hol, hVZ_open, hp₀_VZ, hgZ_img, hhZ_cont, hhZ_left, hgZ_inj⟩

end OMA.P_wp_hodge_conjecture_R1_H3_R2_H3

open OMA.S_wp_hodge_conjecture
open OMA.R_wp_hodge_conjecture_R1_H3_R2
open OMA.P_wp_hodge_conjecture_R1_H3_R2_H3 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R2.H3 := by
  intro n m N d e X hX
  dsimp only
  refine ⟨segre_smoothProj e hX, ?_⟩
  intro j Y hYZ hYss
  refine regular_image_smallSupport hYss ?_
  intro u hu huY
  obtain ⟨z, w, hz, hw, _, hproj⟩ := hYZ huY
  obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hw
  refine ⟨1, fun i => MvPolynomial.X (e (i, a₀)), fun _ => MvPolynomial.isHomogeneous_X ℂ _, ?_, ?_⟩
  · obtain ⟨μ, hμ, hueq⟩ := (projPt_eq_iff_exists_smul (tensor_nonzero e hz hw) hu).mp hproj
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hz
    intro h0
    have hval := congrFun h0 i₀
    simp only [MvPolynomial.eval_X, hueq, Pi.smul_apply, smul_eq_mul,
      Equiv.symm_apply_apply, Pi.zero_apply] at hval
    exact mul_ne_zero hμ (mul_ne_zero hi₀ ha₀) hval
  · intro v hv hvY hvP
    obtain ⟨z', w', hz', hw', _, hvproj⟩ := hYZ hvY
    obtain ⟨μ, hμ, hveq⟩ := (projPt_eq_iff_exists_smul (tensor_nonzero e hz' hw') hv).mp hvproj
    have hvec : (fun i => MvPolynomial.eval v (MvPolynomial.X (e (i, a₀)))) =
        (μ * w' a₀) • z' := by
      funext i
      simp only [MvPolynomial.eval_X, hveq, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
      ring
    have hsc : μ * w' a₀ ≠ 0 := by
      intro h0
      apply hvP
      rw [hvec, h0, zero_smul]
    rw [hvec, projPt_smul hsc z', ← hvproj]
    exact (trace_graph e z' hw').symm
