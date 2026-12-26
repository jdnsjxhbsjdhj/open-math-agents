import OMAStatements.S_mo_370953
import Mathlib

open OMA.S_mo_370953

namespace Aux370953

noncomputable def polyChart : LogChart (MvPolynomial (Fin 2) ℂ) where
  x := MvPolynomial.X 0
  y := MvPolynomial.X 1
  dx := MvPolynomial.pderiv 0
  dy := MvPolynomial.pderiv 1
  dx_x := by simp
  dx_y := by simp [MvPolynomial.pderiv_X]
  dy_x := by simp [MvPolynomial.pderiv_X]
  dy_y := by simp
  reg_x a h := (mul_eq_zero.1 h).resolve_left (MvPolynomial.X_ne_zero 0)
  reg_y a h := (mul_eq_zero.1 h).resolve_left (MvPolynomial.X_ne_zero 1)
  reg_xy a h := ((MvPolynomial.X_prime (i := 1)).dvd_or_dvd h).resolve_left (by simp [MvPolynomial.X_dvd_X])
  reg_yx a h := ((MvPolynomial.X_prime (i := 0)).dvd_or_dvd h).resolve_left (by simp [MvPolynomial.X_dvd_X])
  proper h := by
    obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.1 h
    have := congrArg (MvPolynomial.eval (fun _ => (0 : ℂ))) h
    simp at this

variable {O : Type} [CommRing O] [Algebra ℂ O] (T : LogChart O)

lemma D_mk (a b : O) : T.D (Submodule.Quotient.mk (a, b)) =
    (Submodule.Quotient.mk (T.x * T.dx b - T.y * T.dy a), Submodule.Quotient.mk (b - a)) := rfl

lemma mk0 {a b : O} : (Submodule.Quotient.mk (a, b) : T.Tot0) = 0 ↔ T.x ∣ a ∧ T.y ∣ b := by
  rw [Submodule.Quotient.mk_eq_zero]
  show a ∈ Ideal.span {T.x} ∧ b ∈ Ideal.span {T.y} ↔ _
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]

lemma no_product (m00 : T.Tot0 →ₗ[O] T.Tot0 →ₗ[O] T.Tot0) (m10 : T.Tot1 →ₗ[O] T.Tot0 →ₗ[O] T.Tot1)
    (m01 : T.Tot0 →ₗ[O] T.Tot1 →ₗ[O] T.Tot1) (hL : ∀ a b, T.D (m00 a b) = m10 (T.D a) b + m01 a (T.D b))
    (h1 : m00 T.muOne T.muOne = T.muOne) : False := by
  let e1 : T.Tot0 := Submodule.Quotient.mk (1, 0)
  let e2 : T.Tot0 := Submodule.Quotient.mk (0, 1)
  have he : T.muOne = e1 + e2 := by
    show _ = Submodule.Quotient.mk ((1, 0) + (0, 1)); simp [LogChart.muOne]
  have xe1 : T.x • e1 = 0 := by
    show Submodule.Quotient.mk (T.x * 1, T.x * 0) = (0 : T.Tot0)
    exact (mk0 T).2 ⟨dvd_mul_right _ _, by simp⟩
  have ye2 : T.y • e2 = 0 := by
    show Submodule.Quotient.mk (T.y * 0, T.y * 1) = (0 : T.Tot0)
    exact (mk0 T).2 ⟨by simp, dvd_mul_right _ _⟩
  have kx : ∀ a b : O, T.x • (Submodule.Quotient.mk (a, b) : T.Tot0) = 0 → T.y ∣ b := by
    intro a b h
    have h' : (Submodule.Quotient.mk (T.x * a, T.x * b) : T.Tot0) = 0 := h
    exact T.reg_xy b ((mk0 T).1 h').2
  have ky : ∀ a b : O, T.y • (Submodule.Quotient.mk (a, b) : T.Tot0) = 0 → T.x ∣ a := by
    intro a b h
    have h' : (Submodule.Quotient.mk (T.y * a, T.y * b) : T.Tot0) = 0 := h
    exact T.reg_yx a ((mk0 T).1 h').1
  have e12 : m00 e1 e2 = 0 := by
    obtain ⟨⟨a, b⟩, hab⟩ := Submodule.Quotient.mk_surjective _ (m00 e1 e2)
    rw [← hab, mk0]
    constructor
    · refine ky a b ?_; rw [hab, ← map_smul, ye2, map_zero]
    · refine kx a b ?_; rw [hab, ← LinearMap.smul_apply, ← map_smul, xe1, map_zero, LinearMap.zero_apply]
  have e21 : m00 e2 e1 = 0 := by
    obtain ⟨⟨a, b⟩, hab⟩ := Submodule.Quotient.mk_surjective _ (m00 e2 e1)
    rw [← hab, mk0]
    constructor
    · refine ky a b ?_; rw [hab, ← LinearMap.smul_apply, ← map_smul, ye2, map_zero, LinearMap.zero_apply]
    · refine kx a b ?_; rw [hab, ← map_smul, xe1, map_zero]
  have e11 : m00 e1 e1 = e1 := by
    obtain ⟨⟨a, b⟩, hab⟩ := Submodule.Quotient.mk_surjective _ (m00 e1 e1)
    obtain ⟨⟨a', b'⟩, hab'⟩ := Submodule.Quotient.mk_surjective _ (m00 e2 e2)
    have h2 : T.y ∣ b := by refine kx a b ?_; rw [hab, ← map_smul, xe1, map_zero]
    have h3 : T.x ∣ a' := by refine ky a' b' ?_; rw [hab', ← map_smul, ye2, map_zero]
    rw [he, map_add, LinearMap.map_add₂, LinearMap.map_add₂, e12, e21, add_zero, zero_add, ← hab, ← hab', ← sub_eq_zero] at h1
    have h4 : (Submodule.Quotient.mk ((a + a') - (1 + 0), (b + b') - (0 + 1)) : T.Tot0) = 0 := h1
    have h5 := ((mk0 T).1 h4).1
    rw [← hab, ← sub_eq_zero]
    show (Submodule.Quotient.mk (a - 1, b - 0) : T.Tot0) = 0
    rw [mk0]
    refine ⟨?_, by simpa using h2⟩
    have := dvd_sub h5 h3
    ring_nf at this ⊢; exact this
  have De : T.D T.muOne = 0 := by
    show T.D (Submodule.Quotient.mk (1, 1)) = 0
    rw [D_mk]; simp
  have hE : m01 T.muOne (T.D e1) = T.D e1 := by
    have := hL T.muOne e1
    rw [De, map_zero, LinearMap.zero_apply, zero_add, he, map_add, LinearMap.add_apply, e11, e21, add_zero] at this
    rw [he]; exact this.symm
  let Om : T.Tot1 := (Submodule.Quotient.mk 1, 0)
  have D1 : T.D (T.y • e1) = -(T.y • Om) := by
    show T.D (Submodule.Quotient.mk (T.y * 1, T.y * 0)) = (Submodule.Quotient.mk (-(T.y * 1)), -(T.y • 0))
    rw [D_mk]
    refine Prod.ext ?_ ?_
    · simp [T.dy_y]
    · show _ = _
      rw [smul_zero, neg_zero, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_pair.2 ⟨0, -1, by ring⟩
  have D2 : T.D (T.x • e2) = T.x • Om := by
    show T.D (Submodule.Quotient.mk (T.x * 0, T.x * 1)) = (Submodule.Quotient.mk (T.x * 1), T.x • 0)
    rw [D_mk]
    refine Prod.ext ?_ ?_
    · simp [T.dx_x]
    · show _ = _
      rw [smul_zero, Submodule.Quotient.mk_eq_zero]
      exact Ideal.mem_span_pair.2 ⟨1, 0, by ring⟩
  have DE : (T.D e1).1 = 0 := by
    show (T.D (Submodule.Quotient.mk (1, 0))).1 = 0
    rw [D_mk]; simp
  have L1 := hL (T.y • e1) e1
  rw [map_smul, LinearMap.smul_apply, e11, D1, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply] at L1
  have L2 := hL (T.x • e2) e1
  rw [map_smul, LinearMap.smul_apply, e21, smul_zero, map_zero, D2, map_smul, LinearMap.smul_apply,
    map_smul, LinearMap.smul_apply] at L2
  rw [he, map_add, LinearMap.add_apply] at hE
  obtain ⟨h, hh⟩ := Submodule.Quotient.mk_surjective _ (m10 Om e1).1
  obtain ⟨f, hf⟩ := Submodule.Quotient.mk_surjective _ (m01 e1 (T.D e1)).1
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective _ (m01 e2 (T.D e1)).1
  have M1 := congrArg Prod.fst L1
  have M2 := congrArg Prod.fst L2
  have M3 := congrArg Prod.fst hE
  simp only [Prod.fst_add, Prod.fst_neg, Prod.smul_fst, Prod.fst_zero, ← hh, ← hf, ← hg, DE] at M1 M2 M3
  have N1 : (Submodule.Quotient.mk (-(T.y * 1) - (-(T.y * h) + T.y * f)) : O ⧸ Ideal.span {T.x * T.y}) = 0 := sub_eq_zero.2 M1
  have N2 : (Submodule.Quotient.mk (T.x * h + T.x * g) : O ⧸ Ideal.span {T.x * T.y}) = 0 := M2.symm
  have N3 : (Submodule.Quotient.mk (f + g) : O ⧸ Ideal.span {T.x * T.y}) = 0 := M3
  rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at N1 N2 N3
  obtain ⟨a, ha⟩ := N1
  obtain ⟨b, hb⟩ := N2
  obtain ⟨c, hc⟩ := N3
  have P1 : h - f - 1 - T.x * a = 0 := T.reg_y _ (by linear_combination ha)
  have P2 : h + g - T.y * b = 0 := T.reg_x _ (by linear_combination hb)
  exact T.proper (Ideal.mem_span_pair.2 ⟨T.y * c * 0 - a - T.y * c, b, by linear_combination P1 - P2 + hc⟩)

end Aux370953

open Aux370953 in
theorem OMA.solution : type_of% @OMA.S_mo_370953.main := by
  refine ⟨⟨polyChart⟩, ?_⟩
  rintro O _ _ T e he ⟨m00, m10, m01, hL, h1⟩
  let r : O := algebraMap ℂ O e
  have hr : ∀ {M : Type} [AddCommGroup M] [Module O M] [Module ℂ M] [IsScalarTower ℂ O M] (m : M), e • m = r • m :=
    fun m => (algebraMap_smul O e m).symm
  refine no_product T (r • m00) (r • m10) (r • m01) (fun a b => ?_) ?_
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, ← hr, map_smul, hL, hr, smul_add]; rfl
  · rw [hr, map_smul, LinearMap.map_smul₂] at h1
    have h2 : IsUnit r := (IsUnit.mk0 e he).map (algebraMap ℂ O)
    exact h2.smul_left_cancel.1 h1
