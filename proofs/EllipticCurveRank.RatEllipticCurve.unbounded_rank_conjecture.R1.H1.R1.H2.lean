import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1_H1_R1
import Mathlib

open Polynomial

private lemma two_torsion_y_eq {E : WeierstrassCurve.Affine ℚ} {x y : ℚ}
    {h : E.Nonsingular x y}
    (h2 : WeierstrassCurve.Affine.Point.some x y h +
      WeierstrassCurve.Affine.Point.some x y h = 0) :
    2 * y + E.a₁ * x + E.a₃ = 0 := by
  have heq : WeierstrassCurve.Affine.Point.some x y h =
      -WeierstrassCurve.Affine.Point.some x y h := eq_neg_of_add_eq_zero_left h2
  rw [WeierstrassCurve.Affine.Point.neg_some] at heq
  injection heq with _ hy
  simp only [WeierstrassCurve.Affine.negY] at hy
  linarith

private lemma two_torsion_poly_ne_zero (E : WeierstrassCurve.Affine ℚ) :
    C (4 : ℚ) * (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆) +
      (C E.a₁ * X + C E.a₃) ^ 2 ≠ 0 := by
  intro h
  have hc := congrArg (fun p : ℚ[X] => p.coeff 3) h
  have hsq : (C E.a₁ * X + C E.a₃) ^ 2 =
      C (E.a₁ ^ 2) * X ^ 2 + C (2 * E.a₁ * E.a₃) * X + C (E.a₃ ^ 2) := by
    simp only [map_pow, map_mul, map_ofNat]
    ring
  rw [hsq] at hc
  simp [← map_pow, coeff_C_mul, coeff_X_pow] at hc

private lemma two_torsion_poly_natDegree_le (E : WeierstrassCurve.Affine ℚ) :
    (C (4 : ℚ) * (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆) +
      (C E.a₁ * X + C E.a₃) ^ 2).natDegree ≤ 3 := by
  compute_degree!

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_unbounded_rank_conjecture_R1_H1_R1.H2 := by
  classical
  intro E _ P h2 hinj
  let f : ℚ[X] :=
    C 4 * (X ^ 3 + C E.a₂ * X ^ 2 + C E.a₄ * X + C E.a₆) + (C E.a₁ * X + C E.a₃) ^ 2
  have hf_ne : f ≠ 0 := two_torsion_poly_ne_zero E
  have hf_deg : f.natDegree ≤ 3 := two_torsion_poly_natDegree_le E
  let S : Finset ℚ := f.roots.toFinset
  have hS_card : S.card ≤ 3 := by
    calc S.card
        ≤ f.roots.card := Multiset.toFinset_card_le f.roots
      _ ≤ f.natDegree := card_roots' f
      _ ≤ 3 := hf_deg
  have hroot : ∀ {x y : ℚ} {h : E.Nonsingular x y},
      WeierstrassCurve.Affine.Point.some x y h +
        WeierstrassCurve.Affine.Point.some x y h = 0 → x ∈ S := by
    intro x y h hp
    have hy : 2 * y + E.a₁ * x + E.a₃ = 0 := two_torsion_y_eq hp
    have heq : E.Equation x y := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    rw [Multiset.mem_toFinset, mem_roots hf_ne, IsRoot.def]
    simp only [f, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    have hsq : (2 * y + E.a₁ * x + E.a₃) ^ 2 = 0 := by rw [hy]; ring
    linarith
  let toOptSub : {Q : E.Point // Q + Q = 0} → Option S := fun ⟨Q, hQ⟩ =>
    match Q, hQ with
    | .zero, _ => none
    | .some x _ _, hp => some ⟨x, hroot hp⟩
  have htoOptSub_inj : Function.Injective toOptSub := by
    rintro ⟨Q1, hQ1⟩ ⟨Q2, hQ2⟩ hij
    cases Q1 with
    | zero =>
      cases Q2 with
      | zero => rfl
      | some xj yj hj => simp [toOptSub] at hij
    | some xi yi hi =>
      cases Q2 with
      | zero => simp [toOptSub] at hij
      | some xj yj hj =>
        simp [toOptSub] at hij
        subst hij
        have hyi : 2 * yi + E.a₁ * xi + E.a₃ = 0 := two_torsion_y_eq hQ1
        have hyj : 2 * yj + E.a₁ * xi + E.a₃ = 0 := two_torsion_y_eq hQ2
        have hy : yi = yj := by linarith
        subst hy
        rfl
  let toOpt : Fin 5 → Option S := fun i => toOptSub ⟨P i, h2 i⟩
  have htoOpt_inj : Function.Injective toOpt := by
    intro i j hij
    exact hinj (congrArg Subtype.val (@htoOptSub_inj ⟨P i, h2 i⟩ ⟨P j, h2 j⟩ hij))
  have hcard : Fintype.card (Fin 5) ≤ Fintype.card (Option S) :=
    Fintype.card_le_of_injective toOpt htoOpt_inj
  simp only [Fintype.card_fin, Fintype.card_option, Fintype.card_coe] at hcard
  omega
