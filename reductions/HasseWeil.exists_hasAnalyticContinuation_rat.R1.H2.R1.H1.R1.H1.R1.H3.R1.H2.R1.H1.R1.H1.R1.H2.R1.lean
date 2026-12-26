import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2`
(finite-field Frobenius trace mod 3 on `E(k)[3]`) to two independent pillars:

1. `H1`: Weil-pairing determinant mod 3: for any prime `p ≠ 3`, smooth `E / ZMod p`, field
   extension `k / ZMod p` containing all 9 three-torsion points of `E`, and Frobenius matrix
   `M ∈ GL₂(ZMod 3)` on `E(k)[3]`, `Matrix.det M.1 = (p : ZMod 3)`.
2. `H2`: Inert non-3-divisible Frobenius trace mod 3: for any prime `p ≡ 2 (mod 3)` and smooth
   `E / ZMod p` with `¬ (3 ∣ Nat.card E.toAffine.Point)`, `Matrix.trace M.1 = p + 1 - |E(ZMod p)|`
   in `ZMod 3`.

Unconditionally in `main`, we prove:
- `det (M - 1) = 0 ↔ 3 ∣ Nat.card E.toAffine.Point` for every prime `p ≠ 3`;
- for `p ≡ 1 (mod 3)` (hence `p ≠ 2, 3`), reduction to short Weierstrass form `E₁`, construction
  of a quadratic twist `E₂` satisfying `|E₁(𝔽_p)| + |E₂(𝔽_p)| = 2p + 2`, the 9-point bound on
  `E₁(AlgebraicClosure k)[3]` via `3 x^4 + 6 A x^2 + 12 B x - A^2 = 0`, and
  `det (M + 1) = 0 ↔ 3 ∣ Nat.card E₂.toAffine.Point`;
- complete closure of ALL `p ≡ 1 (mod 3)` cases and ALL `p ≡ 2 (mod 3)` cases with
  `3 ∣ Nat.card E.toAffine.Point` from `H1` alone.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

open WeierstrassCurve Polynomial

private lemma exists_mulVec_eq_zero_of_det_zero {A : Matrix (Fin 2) (Fin 2) (ZMod 3)}
    (hdet : Matrix.det A = 0) : ∃ v : Fin 2 → ZMod 3, v ≠ 0 ∧ A.mulVec v = 0 := by
  rw [Matrix.det_fin_two] at hdet
  by_cases h0 : A 0 0 ≠ 0 ∨ A 0 1 ≠ 0
  · refine ⟨![-A 0 1, A 0 0], ?_, ?_⟩
    · intro hv
      rcases h0 with h | h
      · exact h (by simpa using congrFun hv 1)
      · exact h (neg_eq_zero.mp (by simpa using congrFun hv 0))
    · ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; linear_combination hdet
  · push_neg at h0
    by_cases h1 : A 1 0 ≠ 0 ∨ A 1 1 ≠ 0
    · refine ⟨![-A 1 1, A 1 0], ?_, ?_⟩
      · intro hv
        rcases h1 with h | h
        · exact h (by simpa using congrFun hv 1)
        · exact h (neg_eq_zero.mp (by simpa using congrFun hv 0))
      · ext i
        fin_cases i
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2]
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    · push_neg at h1
      refine ⟨![(1 : ZMod 3), 0], ?_, ?_⟩
      · intro hv; exact (one_ne_zero : (1 : ZMod 3) ≠ 0) (by simpa using congrFun hv 0)
      · ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0.1, h0.2, h1.1, h1.2]

private lemma det_eq_zero_of_mulVec_eq_zero {A : Matrix (Fin 2) (Fin 2) (ZMod 3)}
    {v : Fin 2 → ZMod 3} (hv : v ≠ 0) (hAv : A.mulVec v = 0) : Matrix.det A = 0 := by
  by_contra hne
  have h0 := congrArg (fun w => A.adjugate.mulVec w) hAv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero, Matrix.smul_mulVec,
    Matrix.one_mulVec] at h0
  have hv0 : v = 0 := by
    ext i
    have hi := congrFun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hne
  exact hv hv0

private lemma exists_eq_map_of_pow_p_eq {p : ℕ} (hp : p.Prime) {k : Type*} [Field k] [DecidableEq k]
    (ι : ZMod p →+* k) {z : k} (hz : z ^ p = z) : ∃ a : ZMod p, ι a = z := by
  haveI : Fact p.Prime := ⟨hp⟩
  let P : k[X] := X ^ p - X
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun f : k[X] => f.coeff p) h0
    simp only [P, coeff_sub, coeff_X_pow, coeff_X, coeff_zero, ↓reduceIte] at hcoeff
    have hp1 : p ≠ 1 := hp.ne_one
    simp only [hp1.symm, ↓reduceIte, sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hP_deg : P.natDegree ≤ p := by
    refine le_trans (natDegree_sub_le _ _) ?_
    simp [natDegree_X_pow, natDegree_X, hp.one_le]
  let S : Finset k := Finset.univ.image ι
  have hS_card : S.card = p := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ, ZMod.card]
  have hS_sub : S.val ⊆ P.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨a, _, rfl⟩ := hx
    rw [mem_roots hP_ne, IsRoot.def]
    simp only [P, eval_sub, eval_pow, eval_X, ← map_pow, ZMod.pow_card, sub_self]
  have hz_mem : z ∈ P.roots := by
    rw [mem_roots hP_ne, IsRoot.def]
    simp only [P, eval_sub, eval_pow, eval_X, hz, sub_self]
  by_contra hnot
  have hz_notS : z ∉ S := by
    intro h
    rw [Finset.mem_image] at h
    obtain ⟨a, _, ha⟩ := h
    exact hnot ⟨a, ha⟩
  have hsub' : (insert z S).val ⊆ P.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_insert] at hx
    rcases hx with rfl | hxS
    · exact hz_mem
    · exact hS_sub hxS
  have hcard_le : (insert z S).card ≤ P.roots.card := by
    have hnodup : (insert z S).val.Nodup := (insert z S).nodup
    exact Multiset.card_le_card (Multiset.le_iff_subset hnodup |>.mpr hsub')
  have hroots_le : P.roots.card ≤ p := le_trans (card_roots' P) hP_deg
  rw [Finset.card_insert_of_notMem hz_notS, hS_card] at hcard_le
  omega

private lemma map_equation_iff {F K : Type*} [Field F] [Field K] (E : WeierstrassCurve F)
    (ι : F →+* K) (x y : F) :
    (E.map ι).toAffine.Equation (ι x) (ι y) ↔ E.toAffine.Equation x y := by
  simp only [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆]
  have h : ι (y ^ 2 + E.a₁ * x * y + E.a₃ * y - (x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)) =
      (ι y) ^ 2 + ι E.a₁ * ι x * ι y + ι E.a₃ * ι y -
        ((ι x) ^ 3 + ι E.a₂ * (ι x) ^ 2 + ι E.a₄ * ι x + ι E.a₆) := by
    simp [map_sub, map_add, map_mul, map_pow]
  rw [← h, map_eq_zero_iff ι ι.injective]

private lemma map_nonsingular_iff {F K : Type*} [Field F] [Field K] (E : WeierstrassCurve F)
    (hΔ : E.Δ ≠ 0) (ι : F →+* K) (x y : F) :
    (E.map ι).toAffine.Nonsingular (ι x) (ι y) ↔ E.toAffine.Nonsingular x y := by
  have hΔ' : (E.map ι).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact fun h0 => hΔ ((map_eq_zero_iff ι ι.injective).mp h0)
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ',
    ← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ]
  exact map_equation_iff E ι x y

private noncomputable def pointMap {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (E : WeierstrassCurve F) (hΔ : E.Δ ≠ 0) (ι : F →+* K) :
    E.toAffine.Point →+ (E.map ι).toAffine.Point :=
  letI : Algebra F K := ι.toAlgebra
  WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (Algebra.ofId F K)

private lemma pointMap_some {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (E : WeierstrassCurve F) (hΔ : E.Δ ≠ 0) (ι : F →+* K) {x y : F}
    (h : E.toAffine.Nonsingular x y) :
    pointMap E hΔ ι (.some x y h) =
      .some (ι x) (ι y) ((map_nonsingular_iff E hΔ ι x y).mpr h) := rfl

private lemma pointMap_injective {F K : Type*} [Field F] [Field K] [DecidableEq F] [DecidableEq K]
    (E : WeierstrassCurve F) (hΔ : E.Δ ≠ 0) (ι : F →+* K) :
    Function.Injective (pointMap E hΔ ι) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [pointMap, WeierstrassCurve.Affine.Point.map] at h
  · simp [pointMap, WeierstrassCurve.Affine.Point.map] at h
  · simp only [pointMap_some, WeierstrassCurve.Affine.Point.some.injEq] at h
    exact WeierstrassCurve.Affine.Point.some.injEq .. |>.mpr ⟨ι.injective h.1, ι.injective h.2⟩

private lemma finite_affine_point_zmod {p : ℕ} (hp : p.Prime) (E : WeierstrassCurve (ZMod p)) :
    Finite E.toAffine.Point := by
  haveI : Fact p.Prime := ⟨hp⟩
  let e : E.toAffine.Point ≃ Option {xy : ZMod p × ZMod p // E.toAffine.Nonsingular xy.1 xy.2} :=
    WeierstrassCurve.Affine.nonsingularPointEquiv E.toAffine
  exact Finite.of_equiv _ e.symm

private lemma det_sub_one_eq_zero_iff_dvd_card {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (E : WeierstrassCurve (ZMod p)) (hΔ : E.Δ ≠ 0)
    (k : Type) [Field k] [DecidableEq k] (ι : ZMod p →+* k)
    (e : (Fin 2 → ZMod 3) → (E.map ι).toAffine.Point)
    (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (he_inj : Function.Injective e)
    (he_add : ∀ u v, e (u + v) = e u + e v)
    (he_tor : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q)
    (he_frob : ∀ v x y h, e v = .some x y h →
      ∃ h', e (M.1.mulVec v) = .some (x ^ p) (y ^ p) h') :
    Matrix.det (M.1 - 1) = 0 ↔ 3 ∣ Nat.card E.toAffine.Point := by
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Finite E.toAffine.Point := finite_affine_point_zmod hp E
  have he0 : e 0 = 0 := by
    have h := he_add 0 0
    rw [add_zero] at h
    have h1 := congrArg (fun x => x - e 0) h
    simp only [sub_self, add_sub_cancel_right] at h1
    exact h1.symm
  constructor
  · intro hdet
    obtain ⟨v, hv_ne, hMv⟩ := exists_mulVec_eq_zero_of_det_zero hdet
    have hMv_eq : M.1.mulVec v = v := by
      have : M.1.mulVec v - v = 0 := by
        simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hMv
      exact sub_eq_zero.mp this
    have hev_ne : e v ≠ 0 := fun h0 => hv_ne (he_inj (h0.trans he0.symm))
    cases hev : e v with
    | zero => exact absurd hev hev_ne
    | some x y hxy =>
      obtain ⟨h', hfrob⟩ := he_frob v x y hxy hev
      rw [hMv_eq, hev] at hfrob
      simp only [WeierstrassCurve.Affine.Point.some.injEq] at hfrob
      obtain ⟨x₀, rfl⟩ := exists_eq_map_of_pow_p_eq hp ι hfrob.1.symm
      obtain ⟨y₀, rfl⟩ := exists_eq_map_of_pow_p_eq hp ι hfrob.2.symm
      have hns₀ : E.toAffine.Nonsingular x₀ y₀ := (map_nonsingular_iff E hΔ ι x₀ y₀).mp hxy
      let Q : E.toAffine.Point := .some x₀ y₀ hns₀
      have hQ_ne : Q ≠ 0 := by simp [Q]
      have hQ_map : pointMap E hΔ ι Q = e v := by
        rw [hev, pointMap_some]
      have h3Q : (3 : ℕ) • Q = 0 := by
        apply pointMap_injective E hΔ ι
        rw [AddMonoidHom.map_nsmul, AddMonoidHom.map_zero, hQ_map]
        exact (he_tor (e v)).mpr ⟨v, rfl⟩
      have hord : addOrderOf Q = 3 := by
        have hdvd : addOrderOf Q ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero h3Q
        rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
        · exfalso; apply hQ_ne
          rw [← one_nsmul Q, ← h1, addOrderOf_nsmul_eq_zero]
        · exact h3
      rw [← hord]
      exact addOrderOf_dvd_natCard Q
  · intro hdvd
    haveI : Fintype E.toAffine.Point := Fintype.ofFinite _
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcard : 3 ∣ Fintype.card E.toAffine.Point := by rwa [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨Q, hQord⟩ := exists_prime_addOrderOf_dvd_card (G := E.toAffine.Point) 3 hcard
    have hQ_ne : Q ≠ 0 := by
      intro h0; rw [h0, addOrderOf_zero] at hQord; omega
    have h3Q : (3 : ℕ) • Q = 0 := by
      rw [← hQord]; exact addOrderOf_nsmul_eq_zero Q
    cases hQ : Q with
    | zero => exact absurd hQ hQ_ne
    | some x₀ y₀ hns₀ =>
      let Q' : (E.map ι).toAffine.Point := pointMap E hΔ ι Q
      have h3Q' : (3 : ℕ) • Q' = 0 := by
        change (3 : ℕ) • pointMap E hΔ ι Q = 0
        rw [← AddMonoidHom.map_nsmul, h3Q, AddMonoidHom.map_zero]
      obtain ⟨v, hv⟩ := (he_tor Q').mp h3Q'
      have hv_ne : v ≠ 0 := by
        intro hv0
        rw [hv0, he0] at hv
        have : Q = 0 := pointMap_injective E hΔ ι (hv.symm.trans (AddMonoidHom.map_zero _).symm)
        exact hQ_ne this
      have hQ'_some : e v = .some (ι x₀) (ι y₀) ((map_nonsingular_iff E hΔ ι x₀ y₀).mpr hns₀) := by
        rw [hv]; dsimp [Q']; rw [hQ, pointMap_some]
      obtain ⟨h', hfrob⟩ := he_frob v (ι x₀) (ι y₀) _ hQ'_some
      have hx_p : (ι x₀) ^ p = ι x₀ := by rw [← map_pow, ZMod.pow_card]
      have hy_p : (ι y₀) ^ p = ι y₀ := by rw [← map_pow, ZMod.pow_card]
      have hMv_eq : M.1.mulVec v = v := by
        apply he_inj
        rw [hfrob, hQ'_some]
        simp only [hx_p, hy_p]
      refine det_eq_zero_of_mulVec_eq_zero hv_ne ?_
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hMv_eq, sub_self]

private lemma varChange_equation_iff {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x y : F) :
    (C • W).toAffine.Equation (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r))
      (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)) ↔ W.toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff', WeierstrassCurve.Affine.equation_iff']
  simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, Units.val_inv_eq_inv_val]
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have hrel :
      ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) ^ 2 +
        (C.u : F)⁻¹ * (W.a₁ + 2 * C.s) * ((C.u : F)⁻¹ ^ 2 * (x - C.r)) *
          ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) +
        (C.u : F)⁻¹ ^ 3 * (W.a₃ + C.r * W.a₁ + 2 * C.t) *
          ((C.u : F)⁻¹ ^ 3 * (y - C.s * (x - C.r) - C.t)) -
        (((C.u : F)⁻¹ ^ 2 * (x - C.r)) ^ 3 +
          (C.u : F)⁻¹ ^ 2 * (W.a₂ - C.s * W.a₁ + 3 * C.r - C.s ^ 2) *
            ((C.u : F)⁻¹ ^ 2 * (x - C.r)) ^ 2 +
          (C.u : F)⁻¹ ^ 4 * (W.a₄ - C.s * W.a₃ + 2 * C.r * W.a₂ -
            (C.t + C.r * C.s) * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t) *
            ((C.u : F)⁻¹ ^ 2 * (x - C.r)) +
          (C.u : F)⁻¹ ^ 6 * (W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
            C.t * W.a₃ - C.t ^ 2 - C.r * C.t * W.a₁)) =
      (C.u : F)⁻¹ ^ 6 * (y ^ 2 + W.a₁ * x * y + W.a₃ * y -
        (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)) := by
    ring
  rw [hrel, mul_eq_zero, or_iff_right (pow_ne_zero 6 (inv_ne_zero hu))]

private lemma varChange_nonsingular_iff {F : Type*} [Field F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (C : VariableChange F) (x y : F) :
    (C • W).toAffine.Nonsingular (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r))
      (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)) ↔ W.toAffine.Nonsingular x y := by
  have hΔ' : (C • W).Δ ≠ 0 := by
    rw [WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ',
    ← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ]
  exact varChange_equation_iff W C x y

private lemma varChange_negY {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x y : F) :
    (C • W).toAffine.negY ((C.u⁻¹ : Fˣ) ^ 2 * (x - C.r))
      ((C.u⁻¹ : Fˣ) ^ 3 * (y - C.s * (x - C.r) - C.t)) =
    (C.u⁻¹ : Fˣ) ^ 3 * (W.toAffine.negY x y - C.s * (x - C.r) - C.t) := by
  simp only [WeierstrassCurve.Affine.negY, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val]
  ring

private lemma varChange_slope {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (C : VariableChange F) {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬ (x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope
      ((C.u⁻¹ : Fˣ) ^ 2 * (x₁ - C.r)) ((C.u⁻¹ : Fˣ) ^ 2 * (x₂ - C.r))
      ((C.u⁻¹ : Fˣ) ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t))
      ((C.u⁻¹ : Fˣ) ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t)) =
    ((C.u⁻¹ : Fˣ) : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have hu : (C.u : F) ≠ 0 := C.u.ne_zero
  have huinv : ((C.u⁻¹ : Fˣ) : F) = (C.u : F)⁻¹ := Units.val_inv_eq_inv_val C.u
  by_cases hx : x₁ = x₂
  · subst hx
    have hy₂ : y₁ ≠ W.toAffine.negY x₁ y₂ := fun h => hxy ⟨rfl, h⟩
    have hy_eq : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne h₁ h₂ rfl hy₂
    subst hy_eq
    have hy : y₁ ≠ W.toAffine.negY x₁ y₁ := hy₂
    have hy' : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) ≠
        (C • W).toAffine.negY (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - C.r))
          (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t)) := by
      rw [varChange_negY]
      intro heq
      have hcancel := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) heq
      apply hy; linear_combination hcancel
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy',
      WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, varChange_negY]
    have hden : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
      WeierstrassCurve.variableChange_a₄, WeierstrassCurve.Affine.negY,
      Units.val_inv_eq_inv_val] at hden ⊢
    have hden' : (C.u : F)⁻¹ ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) -
        (C.u : F)⁻¹ ^ 3 * (-y₁ - W.a₁ * x₁ - W.a₃ - C.s * (x₁ - C.r) - C.t) =
        (C.u : F)⁻¹ ^ 3 * (y₁ - (-y₁ - W.a₁ * x₁ - W.a₃)) := by ring
    rw [hden']
    have hui : (C.u : F)⁻¹ ≠ 0 := inv_ne_zero hu
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero 3 hui) hden)]
    set d : F := y₁ - (-y₁ - W.a₁ * x₁ - W.a₃)
    have hmul_rhs :
        (C.u : F)⁻¹ * ((3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / d - C.s) *
          ((C.u : F)⁻¹ ^ 3 * d) =
        (C.u : F)⁻¹ ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ - C.s * d) := by
      have hdiv : (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) / d * d =
          3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ := div_mul_cancel₀ _ hden
      linear_combination (C.u : F)⁻¹ ^ 4 * hdiv
    rw [hmul_rhs]
    dsimp [d]
    ring
  · have hx' : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - C.r) ≠ ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₂ - C.r) := by
      intro heq
      have hcancel := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) heq
      exact hx (by linear_combination hcancel)
    rw [WeierstrassCurve.Affine.slope_of_X_ne hx', WeierstrassCurve.Affine.slope_of_X_ne hx]
    have hdx : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    simp only [huinv]
    have hdx' : (C.u : F)⁻¹ ^ 2 * (x₁ - C.r) - (C.u : F)⁻¹ ^ 2 * (x₂ - C.r) =
        (C.u : F)⁻¹ ^ 2 * (x₁ - x₂) := by ring
    rw [hdx']
    field_simp [hu, hdx]
    ring

private lemma varChange_addX {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x₁ x₂ ℓ : F) :
    (C • W).toAffine.addX ((C.u⁻¹ : Fˣ) ^ 2 * (x₁ - C.r)) ((C.u⁻¹ : Fˣ) ^ 2 * (x₂ - C.r))
      (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
    (C.u⁻¹ : Fˣ) ^ 2 * (W.toAffine.addX x₁ x₂ ℓ - C.r) := by
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.variableChange_a₁,
    WeierstrassCurve.variableChange_a₂, Units.val_inv_eq_inv_val]
  ring

private lemma varChange_addY {F : Type*} [Field F] (W : WeierstrassCurve F)
    (C : VariableChange F) (x₁ x₂ y₁ ℓ : F) :
    (C • W).toAffine.addY ((C.u⁻¹ : Fˣ) ^ 2 * (x₁ - C.r)) ((C.u⁻¹ : Fˣ) ^ 2 * (x₂ - C.r))
      ((C.u⁻¹ : Fˣ) ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t)) (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
    (C.u⁻¹ : Fˣ) ^ 3 * (W.toAffine.addY x₁ x₂ y₁ ℓ - C.s * (W.toAffine.addX x₁ x₂ ℓ - C.r) - C.t) := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, Units.val_inv_eq_inv_val]
  ring

private noncomputable def pointVarChange {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (C : VariableChange F) :
    W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun P := match P with
    | .zero => .zero
    | .some x y h =>
      .some ((C.u⁻¹ : Fˣ) ^ 2 * (x - C.r)) ((C.u⁻¹ : Fˣ) ^ 3 * (y - C.s * (x - C.r) - C.t))
        ((varChange_nonsingular_iff W hΔ C x y).mpr h)
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    dsimp only
    by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
    · have hx' : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - C.r) = ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₂ - C.r) := by
        rw [hxy.1]
      have hy' : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) =
          (C • W).toAffine.negY (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₂ - C.r))
            (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t)) := by
        rw [varChange_negY, hxy.1, hxy.2]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
        WeierstrassCurve.Affine.Point.add_of_Y_eq hx' hy']
      rfl
    · have hxy' : ¬ (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - C.r) = ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₂ - C.r) ∧
          ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - C.s * (x₁ - C.r) - C.t) =
          (C • W).toAffine.negY (((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₂ - C.r))
            (((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₂ - C.s * (x₂ - C.r) - C.t))) := by
        rintro ⟨hx', hy'⟩
        have hx : x₁ = x₂ := by
          have := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) hx'
          linear_combination this
        subst hx
        rw [varChange_negY] at hy'
        have hy : y₁ = W.toAffine.negY x₁ y₂ := by
          have := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) hy'
          linear_combination this
        exact hxy ⟨rfl, hy⟩
      rw [WeierstrassCurve.Affine.Point.add_some hxy,
        WeierstrassCurve.Affine.Point.add_some hxy']
      simp only [WeierstrassCurve.Affine.Point.some.injEq]
      rw [varChange_slope W C h₁.left h₂.left hxy, varChange_addX, varChange_addY]
      exact ⟨rfl, rfl⟩

private lemma pointVarChange_injective {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (C : VariableChange F) : Function.Injective (pointVarChange W hΔ C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [pointVarChange] at h
  · simp [pointVarChange] at h
  · simp only [pointVarChange, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      WeierstrassCurve.Affine.Point.some.injEq] at h
    have hx : x₁ = x₂ := by
      have := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) h.1
      linear_combination this
    subst hx
    have hy : y₁ = y₂ := by
      have := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) h.2
      linear_combination this
    subst hy
    rfl

private lemma pointVarChange_surjective {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
    (hΔ : W.Δ ≠ 0) (C : VariableChange F) : Function.Surjective (pointVarChange W hΔ C) := by
  rintro (_ | ⟨x', y', h'⟩)
  · exact ⟨0, rfl⟩
  · let x : F := (C.u : F) ^ 2 * x' + C.r
    let y : F := (C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t
    have hx' : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r) = x' := by
      simp only [x, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
      ring
    have hy' : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t) = y' := by
      simp only [x, y, Units.val_inv_eq_inv_val]
      field_simp [C.u.ne_zero]
      ring
    have h : W.toAffine.Nonsingular x y := by
      rw [← varChange_nonsingular_iff W hΔ C x y, hx', hy']
      exact h'
    refine ⟨.some x y h, ?_⟩
    simp only [pointVarChange, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx', hy'⟩

private lemma exists_short_weierstrass_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (E : WeierstrassCurve (ZMod p)) :
    ∃ (C : VariableChange (ZMod p)) (A B : ZMod p),
      C • E = ⟨0, 0, 0, A, B⟩ := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0)
    have hpn : p ∣ 2 := Int.ofNat_dvd.mp hd
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hpn |>.resolve_left hp.ne_one)
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp (by simpa using h0)
    have hpn : p ∣ 3 := Int.ofNat_dvd.mp hd
    exact hp3 ((Nat.dvd_prime Nat.prime_three).mp hpn |>.resolve_left hp.ne_one)
  have h12 : (12 : ZMod p) ≠ 0 := by
    have : (12 : ZMod p) = 2 * 2 * 3 := by ring
    rw [this]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  let r : ZMod p := -E.b₂ / 12
  let s : ZMod p := -E.a₁ / 2
  let t : ZMod p := -(E.a₃ + r * E.a₁) / 2
  let C : VariableChange (ZMod p) := ⟨1, r, s, t⟩
  refine ⟨C, (C • E).a₄, (C • E).a₆, ?_⟩
  ext
  · change (C • E).a₁ = 0
    simp only [WeierstrassCurve.variableChange_a₁, C, s, inv_one, Units.val_one]
    field_simp [h2]; ring
  · change (C • E).a₂ = 0
    simp only [WeierstrassCurve.variableChange_a₂, C, r, s, WeierstrassCurve.b₂, inv_one,
      Units.val_one]
    field_simp [h2, h12]; ring
  · change (C • E).a₃ = 0
    simp only [WeierstrassCurve.variableChange_a₃, C, r, t, inv_one, Units.val_one]
    field_simp [h2]; ring
  · rfl
  · rfl

private lemma exists_nonsquare_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ d : ZMod p, d ≠ 0 ∧ ∀ r : ZMod p, r ^ 2 ≠ d := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0)
    have hpn : p ∣ 2 := Int.ofNat_dvd.mp hd
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp hpn |>.resolve_left hp.ne_one)
  have hnot_inj : ¬ Function.Injective (fun r : ZMod p => r ^ 2) := by
    intro hinj
    have h1 : (1 : ZMod p) = -1 := hinj (by ring)
    exact h2 (by linear_combination h1)
  have hnot_surj : ¬ Function.Surjective (fun r : ZMod p => r ^ 2) := fun hsurj =>
    hnot_inj (Finite.injective_iff_surjective.mpr hsurj)
  simp only [Function.Surjective, not_forall] at hnot_surj
  obtain ⟨d, hd⟩ := hnot_surj
  refine ⟨d, ?_, fun r => by intro h; exact hd ⟨r, h⟩⟩
  rintro rfl
  exact hd ⟨0, by ring⟩

private lemma prod_nonsquare_isSquare_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {d a : ZMod p} (hd0 : d ≠ 0) (ha0 : a ≠ 0)
    (hd : ∀ r : ZMod p, r ^ 2 ≠ d) (ha : ∀ r : ZMod p, r ^ 2 ≠ a) :
    ∃ r : ZMod p, r ^ 2 = d * a := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd' : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd') |>.resolve_left hp.ne_one)
  let sqHom : (ZMod p)ˣ →* (ZMod p)ˣ :=
    { toFun := fun u => u ^ 2, map_one' := by simp, map_mul' := fun x y => mul_pow x y 2 }
  have hcard_range : Nat.card sqHom.range = (p - 1) / 2 := by
    have hker : ∀ u : (ZMod p)ˣ, u ∈ sqHom.ker ↔ u = 1 ∨ u = -1 := by
      intro u
      simp only [MonoidHom.mem_ker, sqHom, MonoidHom.coe_mk, OneHom.coe_mk, Units.ext_iff,
        Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg]
      exact sq_eq_one_iff
    have h1ne : (1 : (ZMod p)ˣ) ≠ -1 := by
      intro h
      have h' : (1 : ZMod p) = -1 := congrArg Units.val h
      exact h2 (by linear_combination h')
    have hker_card : Nat.card sqHom.ker = 2 := by
      rw [Nat.card_eq_fintype_card]
      have : (Finset.univ.filter (fun u : (ZMod p)ˣ => u ∈ sqHom.ker)) = {1, -1} := by
        ext u
        simp [hker]
      rw [Fintype.card_subtype, this, Finset.card_pair h1ne]
    have hlag := Subgroup.card_mul_index sqHom.ker
    have heq_range : Nat.card sqHom.range = sqHom.ker.index := by
      rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv]
      rfl
    have htot : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    rw [hker_card, ← heq_range, htot] at hlag
    omega
  let du : (ZMod p)ˣ := Units.mk0 d hd0
  let au : (ZMod p)ˣ := Units.mk0 a ha0
  have hdu : du ∉ sqHom.range := by
    rintro ⟨u, hu⟩
    exact hd u.1 (by simpa [du, sqHom, Units.ext_iff] using hu)
  have hau : au ∉ sqHom.range := by
    rintro ⟨u, hu⟩
    exact ha u.1 (by simpa [au, sqHom, Units.ext_iff] using hu)
  have hidx : sqHom.range.index = 2 := by
    have hlag := Subgroup.card_mul_index sqHom.range
    have htot : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
    have heven : 2 ∣ p - 1 := by
      obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
      exact ⟨m, by omega⟩
    rw [hcard_range, htot] at hlag
    have hdiv : 2 * ((p - 1) / 2) = p - 1 := Nat.mul_div_cancel' heven
    have hpos : 0 < (p - 1) / 2 := by
      obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
      have hp2lt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
      omega
    nlinarith
  have hmem : du * au ∈ sqHom.range := by
    have hquot_card : Nat.card ((ZMod p)ˣ ⧸ sqHom.range) = 2 := hidx
    let q1 : (ZMod p)ˣ ⧸ sqHom.range := 1
    let qd : (ZMod p)ˣ ⧸ sqHom.range := du
    let qa : (ZMod p)ˣ ⧸ sqHom.range := au
    have hqd_ne : qd ≠ q1 := by
      intro h; exact hdu ((QuotientGroup.eq_one_iff du).mp h)
    have hqa_ne : qa ≠ q1 := by
      intro h; exact hau ((QuotientGroup.eq_one_iff au).mp h)
    haveI : Fintype ((ZMod p)ˣ ⧸ sqHom.range) := Fintype.ofFinite _
    have hpair : (Finset.univ : Finset ((ZMod p)ˣ ⧸ sqHom.range)) = {q1, qd} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hquot_card, Finset.card_pair hqd_ne.symm]
    have hqa_eq : qa = qd := by
      have hmem_univ : qa ∈ ({q1, qd} : Finset _) := by rw [← hpair]; exact Finset.mem_univ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_univ
      exact hmem_univ.resolve_left hqa_ne
    have hsq_mem : du * du ∈ sqHom.range := ⟨du, sq du⟩
    have hinv : du⁻¹ * au ∈ sqHom.range := QuotientGroup.eq.mp hqa_eq.symm
    have hprod : (du * du) * (du⁻¹ * au) ∈ sqHom.range := sqHom.range.mul_mem hsq_mem hinv
    simpa [mul_assoc] using hprod
  obtain ⟨u, hu⟩ := hmem
  exact ⟨u.1, by simpa [du, au, sqHom, Units.ext_iff] using hu⟩

private lemma card_short_plus_twist {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (A B d : ZMod p) (hd0 : d ≠ 0) (hd : ∀ r : ZMod p, r ^ 2 ≠ d)
    (hΔ₁ : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve (ZMod p)).Δ ≠ 0) :
    let E₁ : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, A, B⟩
    let E₂ : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, d ^ 2 * A, d ^ 3 * B⟩
    Nat.card E₁.toAffine.Point + Nat.card E₂.toAffine.Point = 2 * p + 2 := by
  classical
  intro E₁ E₂
  haveI : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd' : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd') |>.resolve_left hp.ne_one)
  have hΔ₂ : E₂.Δ ≠ 0 := by
    have h : E₂.Δ = d ^ 6 * E₁.Δ := by
      simp [E₁, E₂, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [h]; exact mul_ne_zero (pow_ne_zero 6 hd0) hΔ₁
  have hcard_eq : ∀ (E : WeierstrassCurve (ZMod p)) (hΔ : E.Δ ≠ 0),
      Nat.card E.toAffine.Point =
        1 + ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => E.toAffine.Equation x y)).card := by
    intro E hΔ
    let e1 : E.toAffine.Point ≃ Option {xy : ZMod p × ZMod p // E.toAffine.Nonsingular xy.1 xy.2} :=
      WeierstrassCurve.Affine.nonsingularPointEquiv E.toAffine
    rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_option]
    have hns : ∀ xy : ZMod p × ZMod p, E.toAffine.Nonsingular xy.1 xy.2 ↔ E.toAffine.Equation xy.1 xy.2 :=
      fun xy => (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).symm
    have hsub : Fintype.card {xy : ZMod p × ZMod p // E.toAffine.Nonsingular xy.1 xy.2} =
        ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => E.toAffine.Equation x y)).card := by
      rw [Fintype.card_subtype]
      have hfil : (Finset.univ.filter (fun xy : ZMod p × ZMod p => E.toAffine.Nonsingular xy.1 xy.2)) =
          (Finset.univ.sigma fun x : ZMod p => Finset.univ.filter (fun y : ZMod p => E.toAffine.Equation x y)).map
            ⟨fun s => (s.1, s.2), fun a b hab => by
              cases a; cases b; simp only [Prod.mk.injEq] at hab
              rcases hab with ⟨rfl, rfl⟩; rfl⟩ := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_sigma, Function.Embedding.coeFn_mk, hns]
        exact ⟨fun h => ⟨⟨x, y⟩, h, rfl⟩, fun ⟨⟨_, _⟩, h, h'⟩ => by cases h'; exact h⟩
      rw [hfil, Finset.card_map, Finset.card_sigma]
    rw [hsub]; omega
  rw [hcard_eq E₁ hΔ₁, hcard_eq E₂ hΔ₂]
  have hbi : ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => E₂.toAffine.Equation x y)).card =
      ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => E₂.toAffine.Equation (d * x) y)).card := by
    exact (Fintype.sum_equiv (Equiv.mulLeft₀ d hd0) _ _ fun x => rfl).symm
  rw [hbi]
  have hsum : ∑ x : ZMod p,
      ((Finset.univ.filter (fun y : ZMod p => E₁.toAffine.Equation x y)).card +
       (Finset.univ.filter (fun y : ZMod p => E₂.toAffine.Equation (d * x) y)).card) = 2 * p := by
    have hpt : ∀ x : ZMod p,
        (Finset.univ.filter (fun y : ZMod p => E₁.toAffine.Equation x y)).card +
        (Finset.univ.filter (fun y : ZMod p => E₂.toAffine.Equation (d * x) y)).card = 2 := by
      intro x
      set f : ZMod p := x ^ 3 + A * x + B
      have heq1 : ∀ y : ZMod p, E₁.toAffine.Equation x y ↔ y ^ 2 = f := fun y => by
        rw [WeierstrassCurve.Affine.equation_iff']
        simp only [E₁, zero_mul, add_zero, f]
        exact sub_eq_zero
      have heq2 : ∀ y : ZMod p, E₂.toAffine.Equation (d * x) y ↔ y ^ 2 = d ^ 3 * f := fun y => by
        rw [WeierstrassCurve.Affine.equation_iff']
        simp only [E₂, zero_mul, add_zero, f]
        have : (d * x) ^ 3 + d ^ 2 * A * (d * x) + d ^ 3 * B = d ^ 3 * (x ^ 3 + A * x + B) := by ring
        rw [this]
        exact sub_eq_zero
      have hcard_sq : ∀ c : ZMod p,
          (Finset.univ.filter (fun y : ZMod p => y ^ 2 = c)).card =
            if c = 0 then 1 else if ∃ r : ZMod p, r ^ 2 = c then 2 else 0 := by
        intro c
        by_cases hc0 : c = 0
        · subst hc0; rw [if_pos rfl]
          have : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by
            ext y; simp
          rw [this, Finset.card_singleton]
        · rw [if_neg hc0]
          by_cases hsq : ∃ r : ZMod p, r ^ 2 = c
          · rw [if_pos hsq]
            obtain ⟨r, rfl⟩ := hsq
            have hr0 : r ≠ 0 := fun h => hc0 (by simp [h])
            have hrne : r ≠ -r := fun h => hr0 (by
              have : 2 * r = 0 := by linear_combination h
              exact (mul_eq_zero.mp this).resolve_left h2)
            have : Finset.univ.filter (fun y : ZMod p => y ^ 2 = r ^ 2) = {r, -r} := by
              ext y; simp [sq_eq_sq_iff_eq_or_eq_neg]
            rw [this, Finset.card_pair hrne]
          · rw [if_neg hsq]
            have : Finset.univ.filter (fun y : ZMod p => y ^ 2 = c) = ∅ := by
              ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]; intro hy; exact hsq ⟨y, hy⟩
            rw [this, Finset.card_empty]
      simp_rw [heq1, heq2, hcard_sq]
      by_cases hf0 : f = 0
      · simp [hf0]
      · have hdf0 : d ^ 3 * f ≠ 0 := mul_ne_zero (pow_ne_zero 3 hd0) hf0
        rw [if_neg hf0, if_neg hdf0]
        by_cases hfsq : ∃ r : ZMod p, r ^ 2 = f
        · rw [if_pos hfsq, if_neg]
          rintro ⟨s, hs⟩
          obtain ⟨r, hr⟩ := hfsq
          have hr0 : r ≠ 0 := fun h => hf0 (by rw [← hr, h]; ring)
          exact hd (s / (d * r)) (by field_simp [hd0, hr0]; linear_combination hs - d ^ 3 * hr)
        · rw [if_neg hfsq, if_pos]
          obtain ⟨s, hs⟩ := prod_nonsquare_isSquare_zmod hp hp2 hd0 hf0 hd (fun r h => hfsq ⟨r, h⟩)
          exact ⟨d * s, by linear_combination d ^ 2 * hs⟩
    rw [Finset.sum_congr rfl fun x _ => hpt x, Finset.sum_const, Finset.card_univ, ZMod.card]
    ring
  rw [Finset.sum_add_distrib] at hsum
  omega

private lemma short_three_torsion_psi3 {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (A B : K)
    (hΔ : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve K).Δ ≠ 0)
    (x y : K) (hns : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve K).toAffine.Nonsingular x y)
    (h3 : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y hns) = 0) :
    3 * x ^ 4 + 6 * A * x ^ 2 + 12 * B * x - A ^ 2 = 0 := by
  let E : WeierstrassCurve K := ⟨0, 0, 0, A, B⟩
  let P : E.toAffine.Point := .some x y hns
  have hP2 : P + P = -P := by
    have h3' : P + P + P = 0 := by simpa [three_nsmul, add_assoc] using h3
    exact eq_neg_of_add_eq_zero_left h3'
  have heq : y ^ 2 = x ^ 3 + A * x + B := by
    have h := hns.left
    rw [WeierstrassCurve.Affine.equation_iff'] at h
    simp only [E, zero_mul, add_zero] at h
    exact sub_eq_zero.mp h
  have hnegY : E.toAffine.negY x y = -y := by simp [WeierstrassCurve.Affine.negY, E]
  have hy0 : y ≠ 0 := by
    intro hy
    have h20 : P + P = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq (by rw [hnegY, hy, neg_zero])
    rw [h20] at hP2
    have hP0 : P = 0 := neg_eq_zero.mp hP2.symm
    simp [P] at hP0
  have hyne : y ≠ E.toAffine.negY x y := by
    rw [hnegY]
    intro h; exact hy0 ((mul_eq_zero.mp (show 2 * y = 0 by linear_combination h)).resolve_left h2)
  have h2some := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := hns) hyne
  have hnegsome : -P = .some x (E.toAffine.negY x y) ((WeierstrassCurve.Affine.nonsingular_neg x y).mpr hns) :=
    WeierstrassCurve.Affine.Point.neg_some hns
  rw [h2some, hnegsome] at hP2
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hP2
  have hx_eq := hP2.1
  have hslope : E.toAffine.slope x x y y = (3 * x ^ 2 + A) / (2 * y) := by
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne, hnegY]
    simp only [E, zero_mul, add_zero, sub_zero, sub_neg_eq_add]
    congr 1 <;> ring
  rw [WeierstrassCurve.Affine.addX, hslope] at hx_eq
  simp only [E, zero_mul, add_zero, sub_zero] at hx_eq
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy0
  have hmul := congrArg (fun z : K => z * (2 * y) ^ 2) hx_eq
  have hlhs : (((3 * x ^ 2 + A) / (2 * y)) ^ 2 - x - x) * (2 * y) ^ 2 =
      (3 * x ^ 2 + A) ^ 2 - 8 * x * y ^ 2 := by
    field_simp [h2y]; ring
  rw [hlhs] at hmul
  linear_combination -hmul - 12 * x * heq

private lemma short_three_torsion_card_le_nine {K : Type*} [Field K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (A B : K)
    (hΔ : (⟨0, 0, 0, A, B⟩ : WeierstrassCurve K).Δ ≠ 0) :
    let E : WeierstrassCurve K := ⟨0, 0, 0, A, B⟩
    ∃ S : Finset E.toAffine.Point, S.card ≤ 9 ∧ ∀ P : E.toAffine.Point, (3 : ℕ) • P = 0 → P ∈ S := by
  classical
  intro E
  let Ψ : K[X] := C 3 * X ^ 4 + C (6 * A) * X ^ 2 + C (12 * B) * X - C (A ^ 2)
  have hΨ_ne : Ψ ≠ 0 := by
    intro h0
    have hc4 := congrArg (fun f : K[X] => f.coeff 4) h0
    simp only [Ψ, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at hc4
    norm_num at hc4
    exact h3 hc4
  have hΨ_deg : Ψ.natDegree ≤ 4 := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ (by simp))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by
      refine le_trans (natDegree_C_mul_le _ _) (by simp)))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
    · exact le_trans (natDegree_C_mul_le _ _) (by simp)
  let Xset : Finset K := Ψ.roots.toFinset
  have hXcard : Xset.card ≤ 4 :=
    le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' Ψ) hΨ_deg)
  let Yset (x : K) : Finset K :=
    ((X ^ 2 - Polynomial.C (x ^ 3 + A * x + B) : K[X]).roots).toFinset
  have hYcard : ∀ x : K, (Yset x).card ≤ 2 := fun x => by
    have hdeg : (X ^ 2 - Polynomial.C (x ^ 3 + A * x + B) : K[X]).natDegree ≤ 2 :=
      le_trans (natDegree_sub_le _ _) (max_le (natDegree_X_pow_le 2) (by rw [natDegree_C]; exact Nat.zero_le 2))
    exact le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg)
  let pairs : Finset (K × K) := Xset.biUnion fun x => (Yset x).image fun y => (x, y)
  have hpairs_card : pairs.card ≤ 8 := by
    calc pairs.card
        ≤ ∑ x ∈ Xset, ((Yset x).image fun y => (x, y)).card := Finset.card_biUnion_le
      _ ≤ ∑ x ∈ Xset, (Yset x).card := Finset.sum_le_sum fun x _ => Finset.card_image_le
      _ ≤ ∑ _x ∈ Xset, 2 := Finset.sum_le_sum fun x _ => hYcard x
      _ = Xset.card * 2 := by simp
      _ ≤ 4 * 2 := Nat.mul_le_mul_right 2 hXcard
      _ = 8 := rfl
  let toPt : K × K → E.toAffine.Point := fun xy =>
    if h : E.toAffine.Nonsingular xy.1 xy.2 then .some xy.1 xy.2 h else 0
  let S : Finset E.toAffine.Point := insert 0 (pairs.image toPt)
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ 1 + (pairs.image toPt).card := by
          dsimp only [S]
          by_cases h0 : (0 : E.toAffine.Point) ∈ pairs.image toPt
          · rw [Finset.insert_eq_of_mem h0]; omega
          · rw [Finset.card_insert_of_notMem h0]; omega
      _ ≤ 1 + pairs.card := Nat.add_le_add_left Finset.card_image_le 1
      _ ≤ 9 := by omega
  · intro P h3P
    cases P with
    | zero => exact Finset.mem_insert_self 0 _
    | some x y hns =>
      apply Finset.mem_insert_of_mem
      rw [Finset.mem_image]
      refine ⟨(x, y), ?_, by simp [toPt, hns]⟩
      rw [Finset.mem_biUnion]
      refine ⟨x, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, mem_roots hΨ_ne, IsRoot.def]
        have hpsi := short_three_torsion_psi3 h2 A B hΔ x y hns h3P
        simpa [Ψ, eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X] using hpsi
      · rw [Finset.mem_image]
        refine ⟨y, ?_, rfl⟩
        have hne_y : (X ^ 2 - Polynomial.C (x ^ 3 + A * x + B) : K[X]) ≠ 0 := by
          intro h0
          have hc2 := congrArg (fun f : K[X] => f.coeff 2) h0
          simp only [coeff_sub, coeff_X_pow, coeff_C, coeff_zero] at hc2
          norm_num at hc2
        rw [Multiset.mem_toFinset, mem_roots hne_y, IsRoot.def]
        have heq := hns.left
        rw [WeierstrassCurve.Affine.equation_iff'] at heq
        simp only [E, zero_mul, add_zero] at heq
        simpa [eval_sub, eval_pow, eval_X, eval_C] using heq

private def castPoint {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    (h : W₁ = W₂) : W₁.toAffine.Point ≃+ W₂.toAffine.Point :=
  h ▸ AddEquiv.refl _

private lemma castPoint_some {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    (h : W₁ = W₂) {x y : F} (hns : W₁.toAffine.Nonsingular x y) :
    castPoint h (.some x y hns) = .some x y (by rw [← h]; exact hns) := by
  subst h; rfl

private lemma castPoint_nsmul {F : Type*} [Field F] [DecidableEq F] {W₁ W₂ : WeierstrassCurve F}
    (h : W₁ = W₂) (n : ℕ) (P : W₁.toAffine.Point) :
    castPoint h (n • P) = n • castPoint h P := by
  subst h; rfl

private lemma det_add_one_eq_zero_iff_dvd_twist_card {p : ℕ} (hp : p.Prime) (hp1 : p % 3 = 1)
    (E : WeierstrassCurve (ZMod p)) (hΔ : E.Δ ≠ 0)
    (C : VariableChange (ZMod p)) (A B d : ZMod p)
    (hCE : C • E = ⟨0, 0, 0, A, B⟩)
    (hd0 : d ≠ 0) (hd : ∀ r : ZMod p, r ^ 2 ≠ d)
    (k : Type) [Field k] [DecidableEq k] (ι : ZMod p →+* k)
    (e : (Fin 2 → ZMod 3) → (E.map ι).toAffine.Point)
    (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (he_inj : Function.Injective e)
    (he_add : ∀ u v, e (u + v) = e u + e v)
    (he_tor : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q)
    (he_frob : ∀ v x y h, e v = .some x y h →
      ∃ h', e (M.1.mulVec v) = .some (x ^ p) (y ^ p) h') :
    let E₂ : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, d ^ 2 * A, d ^ 3 * B⟩
    Matrix.det (M.1 + 1) = 0 ↔ 3 ∣ Nat.card E₂.toAffine.Point := by
  intro E₂
  haveI : Fact p.Prime := ⟨hp⟩
  letI : DecidableEq (AlgebraicClosure k) := Classical.decEq _
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  let E₁ : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, A, B⟩
  have hΔ₁ : E₁.Δ ≠ 0 := by
    dsimp only [E₁]
    rw [← hCE, WeierstrassCurve.variableChange_Δ]
    exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
  have hΔ₂ : E₂.Δ ≠ 0 := by
    have h : E₂.Δ = d ^ 6 * E₁.Δ := by
      simp [E₁, E₂, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring
    rw [h]; exact mul_ne_zero (pow_ne_zero 6 hd0) hΔ₁
  let K := AlgebraicClosure k
  let ιK : k →+* K := algebraMap k K
  let ιFK : ZMod p →+* K := ιK.comp ι
  have h2K : (2 : K) ≠ 0 := by
    intro h0
    have h2z : (2 : ZMod p) = 0 := ιFK.injective (by rw [map_ofNat, map_zero]; exact h0)
    have hd' : (p : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 p).mp (by simpa using h2z)
    exact hp2 ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hd') |>.resolve_left hp.ne_one)
  have h3K : (3 : K) ≠ 0 := by
    intro h0
    have h3z : (3 : ZMod p) = 0 := ιFK.injective (by rw [map_ofNat, map_zero]; exact h0)
    have hd' : (p : ℤ) ∣ 3 := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp (by simpa using h3z)
    exact hp3 ((Nat.dvd_prime Nat.prime_three).mp (Int.ofNat_dvd.mp hd') |>.resolve_left hp.ne_one)
  have hs_ex : ∃ s : K, s ^ 2 = ιFK d := by
    have hdeg : (X ^ 2 - Polynomial.C (ιFK d) : K[X]).degree ≠ 0 := by
      rw [degree_X_pow_sub_C (by norm_num : 0 < 2)]; decide
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_root (X ^ 2 - Polynomial.C (ιFK d) : K[X]) hdeg
    exact ⟨s, sub_eq_zero.mp (by simpa [IsRoot.def] using hs)⟩
  obtain ⟨s, hs2⟩ := hs_ex
  have hs0 : s ≠ 0 := by
    intro h0; rw [h0, zero_pow (by norm_num)] at hs2
    exact hd0 (ιFK.injective (hs2.symm.trans (map_zero ιFK).symm))
  have hsp : s ^ p = -s := by
    have hsq : (s ^ p) ^ 2 = s ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul, hs2, ← map_pow, ZMod.pow_card]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · exfalso
      obtain ⟨r, hr⟩ := exists_eq_map_of_pow_p_eq hp ιFK hpos
      have hr2 : ιFK (r ^ 2) = ιFK d := by rw [map_pow, hr, hs2]
      exact hd r (ιFK.injective hr2)
    · exact hneg
  let CK : VariableChange K := C.map ιFK
  let EK : WeierstrassCurve K := (E.map ι).map ιK
  have hEK_eq : EK = E.map ιFK := by
    ext <;> simp [EK, ιFK, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
  have hCK_uinv : ((CK.u⁻¹ : Kˣ) : K) = ιFK ((C.u⁻¹ : (ZMod p)ˣ) : ZMod p) := by
    change ((Units.map ιFK.toMonoidHom C.u)⁻¹ : Kˣ).val = _
    rw [← map_inv (Units.map ιFK.toMonoidHom) C.u]
    rfl
  have hCK_E : CK • EK = E₁.map ιFK := by
    rw [hEK_eq, WeierstrassCurve.map_variableChange, hCE]
  have hΔEK : EK.Δ ≠ 0 := by
    rw [hEK_eq, WeierstrassCurve.map_Δ]; exact fun h0 => hΔ ((map_eq_zero_iff ιFK ιFK.injective).mp h0)
  have hΔE₁K : (E₁.map ιFK).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact fun h0 => hΔ₁ ((map_eq_zero_iff ιFK ιFK.injective).mp h0)
  have hΔE₂K : (E₂.map ιFK).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact fun h0 => hΔ₂ ((map_eq_zero_iff ιFK ιFK.injective).mp h0)
  let T : VariableChange K := ⟨Units.mk0 s hs0, 0, 0, 0⟩
  have hT_E₂ : T • (E₂.map ιFK) = E₁.map ιFK := by
    have hTu : ((T.u⁻¹ : Kˣ) : K) = s⁻¹ := by simp [T]
    have hTr : T.r = 0 := rfl
    have hTs : T.s = 0 := rfl
    have hTt : T.t = 0 := rfl
    ext
    · simp only [WeierstrassCurve.variableChange_a₁, WeierstrassCurve.map_a₁, hTs, E₁, E₂,
        map_zero, mul_zero, add_zero]
    · simp only [WeierstrassCurve.variableChange_a₂, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, hTr, hTs, E₁, E₂, map_zero, mul_zero, sub_zero, add_zero,
        zero_pow (by norm_num : 2 ≠ 0)]
    · simp only [WeierstrassCurve.variableChange_a₃, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₃, hTr, hTt, E₁, E₂, map_zero, mul_zero, add_zero]
    · simp only [WeierstrassCurve.variableChange_a₄, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
        hTu, hTr, hTs, hTt, E₁, E₂, map_zero, zero_mul, sub_zero, add_zero, mul_zero,
        zero_pow (by norm_num : 2 ≠ 0), map_mul, map_pow, ← hs2]
      have h4 : (s ^ 2) ^ 2 = s ^ 4 := by ring
      rw [h4, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 4 hs0), one_mul]
    · simp only [WeierstrassCurve.variableChange_a₆, WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
        WeierstrassCurve.map_a₆, hTu, hTr, hTs, hTt, E₁, E₂, map_zero, zero_mul, sub_zero,
        add_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
        map_mul, map_pow, ← hs2]
      have h6 : (s ^ 2) ^ 3 = s ^ 6 := by ring
      rw [h6, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 6 hs0), one_mul]
  have hCK_frob : ∀ (x y : K) (h : EK.toAffine.Nonsingular x y)
      (h' : EK.toAffine.Nonsingular (x ^ p) (y ^ p)),
      let P1 := pointVarChange EK hΔEK CK (.some x y h)
      let P1' := pointVarChange EK hΔEK CK (.some (x ^ p) (y ^ p) h')
      ∀ x₁ y₁ h₁, P1 = .some x₁ y₁ h₁ → ∃ h₁', P1' = .some (x₁ ^ p) (y₁ ^ p) h₁' := by
    intro x y h h' P1 P1' x₁ y₁ h₁ hP1
    haveI : CharP K p := (RingHom.charP_iff_charP ιFK p).mp (ZMod.charP p)
    have hpow : ∀ a b : K, (a + b) ^ p = a ^ p + b ^ p := fun a b => add_pow_char a b p
    have hpow_sub : ∀ a b : K, (a - b) ^ p = a ^ p - b ^ p := fun a b => sub_pow_char a b
    have hu_p : ((CK.u⁻¹ : Kˣ) : K) ^ p = ((CK.u⁻¹ : Kˣ) : K) := by
      rw [hCK_uinv, ← map_pow, ZMod.pow_card]
    have hr_p : CK.r ^ p = CK.r := by
      change (ιFK C.r) ^ p = ιFK C.r; rw [← map_pow, ZMod.pow_card]
    have hs_p : CK.s ^ p = CK.s := by
      change (ιFK C.s) ^ p = ιFK C.s; rw [← map_pow, ZMod.pow_card]
    have ht_p : CK.t ^ p = CK.t := by
      change (ιFK C.t) ^ p = ιFK C.t; rw [← map_pow, ZMod.pow_card]
    simp only [P1, pointVarChange, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      WeierstrassCurve.Affine.Point.some.injEq] at hP1
    rcases hP1 with ⟨rfl, rfl⟩
    have hx₁p : ((CK.u⁻¹ : Kˣ) : K) ^ 2 * (x ^ p - CK.r) =
        (((CK.u⁻¹ : Kˣ) : K) ^ 2 * (x - CK.r)) ^ p := by
      rw [mul_pow, ← pow_mul, mul_comm 2 p, pow_mul, hu_p, hpow_sub, hr_p]
    have hy₁p : ((CK.u⁻¹ : Kˣ) : K) ^ 3 * (y ^ p - CK.s * (x ^ p - CK.r) - CK.t) =
        (((CK.u⁻¹ : Kˣ) : K) ^ 3 * (y - CK.s * (x - CK.r) - CK.t)) ^ p := by
      rw [mul_pow, ← pow_mul, mul_comm 3 p, pow_mul, hu_p, hpow_sub, hpow_sub, mul_pow, hs_p,
        hpow_sub, hr_p, ht_p]
    have hns' : (CK • EK).toAffine.Nonsingular
        ((((CK.u⁻¹ : Kˣ) : K) ^ 2 * (x - CK.r)) ^ p)
        ((((CK.u⁻¹ : Kˣ) : K) ^ 3 * (y - CK.s * (x - CK.r) - CK.t)) ^ p) := by
      rw [← hx₁p, ← hy₁p]
      exact (varChange_nonsingular_iff EK hΔEK CK (x ^ p) (y ^ p)).mpr h'
    refine ⟨hns', ?_⟩
    simp only [P1', pointVarChange, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx₁p, hy₁p⟩
  have he0 : e 0 = 0 := by
    have h := he_add 0 0; rw [add_zero] at h
    have h1 := congrArg (fun x => x - e 0) h
    simp only [sub_self, add_sub_cancel_right] at h1
    exact h1.symm
  have hΔEk : (E.map ι).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]; exact fun h0 => hΔ ((map_eq_zero_iff ι ι.injective).mp h0)
  haveI : Finite E₂.toAffine.Point := finite_affine_point_zmod hp E₂
  constructor
  · intro hdet
    obtain ⟨v, hv_ne, hMv⟩ := exists_mulVec_eq_zero_of_det_zero hdet
    have hMv_eq : M.1.mulVec v = -v := by
      have : M.1.mulVec v + v = 0 := by
        simpa [Matrix.add_mulVec, Matrix.one_mulVec] using hMv
      exact eq_neg_of_add_eq_zero_left this
    have hev_ne : e v ≠ 0 := fun h0 => hv_ne (he_inj (h0.trans he0.symm))
    cases hev : e v with
    | zero => exact absurd hev hev_ne
    | some x y hxy =>
      obtain ⟨h', hfrob⟩ := he_frob v x y hxy hev
      have hneg_ev : e (-v) = -e v := by
        have h := he_add v (-v); rw [add_neg_cancel, he0] at h
        exact eq_neg_of_add_eq_zero_right h.symm
      rw [hMv_eq, hneg_ev, hev, WeierstrassCurve.Affine.Point.neg_some] at hfrob
      simp only [WeierstrassCurve.Affine.Point.some.injEq] at hfrob
      -- Map to K, then apply CK to land on E₁(K)
      let PK : EK.toAffine.Point := pointMap (E.map ι) hΔEk ιK (e v)
      have hPK_some : PK = .some (ιK x) (ιK y) ((map_nonsingular_iff (E.map ι) hΔEk ιK x y).mpr hxy) := by
        dsimp [PK]; rw [hev, pointMap_some]
      have hns_fp : EK.toAffine.Nonsingular ((ιK x) ^ p) ((ιK y) ^ p) := by
        rw [← map_pow, ← map_pow]
        exact (map_nonsingular_iff (E.map ι) hΔEk ιK (x ^ p) (y ^ p)).mpr
          (by rw [← hfrob.1, ← hfrob.2]; exact (WeierstrassCurve.Affine.nonsingular_neg _ _).mpr hxy)
      have hPK_frob : pointMap (E.map ι) hΔEk ιK (-e v) = .some ((ιK x) ^ p) ((ιK y) ^ p) hns_fp := by
        rw [hev, WeierstrassCurve.Affine.Point.neg_some, pointMap_some]
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨by conv_lhs => rw [hfrob.1, map_pow], by conv_lhs => rw [hfrob.2, map_pow]⟩
      let Q1_raw := pointVarChange EK hΔEK CK PK
      have hQ1_ne : Q1_raw ≠ 0 := by
        intro h0
        have hPK0 : PK = 0 := pointVarChange_injective _ hΔEK CK (h0.trans (AddMonoidHom.map_zero _).symm)
        have : e v = 0 := pointMap_injective _ hΔEk ιK (hPK0.trans (AddMonoidHom.map_zero _).symm)
        exact hev_ne this
      cases hQ1 : Q1_raw with
      | zero => exact absurd hQ1 hQ1_ne
      | some x₁ y₁ h₁ =>
        have hQ1_some : pointVarChange EK hΔEK CK
            (.some (ιK x) (ιK y) ((map_nonsingular_iff (E.map ι) hΔEk ιK x y).mpr hxy)) =
            .some x₁ y₁ h₁ := by
          rw [← hPK_some]; exact hQ1
        obtain ⟨h₁', hQ1_frob⟩ := hCK_frob (ιK x) (ιK y) _ hns_fp x₁ y₁ h₁ hQ1_some
        have hQ1_neg : pointVarChange EK hΔEK CK (.some ((ιK x) ^ p) ((ιK y) ^ p) hns_fp) = -Q1_raw := by
          rw [← hPK_frob, AddMonoidHom.map_neg, AddMonoidHom.map_neg]
        rw [hQ1_neg, hQ1, WeierstrassCurve.Affine.Point.neg_some] at hQ1_frob
        simp only [WeierstrassCurve.Affine.Point.some.injEq] at hQ1_frob
        have hnegY1 : (CK • EK).toAffine.negY x₁ y₁ = -y₁ := by
          change -y₁ - (CK • EK).a₁ * x₁ - (CK • EK).a₃ = -y₁
          rw [hCK_E]
          simp [E₁, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
        rw [hnegY1] at hQ1_frob
        obtain ⟨x₀, hx₀⟩ := exists_eq_map_of_pow_p_eq hp ιFK hQ1_frob.1.symm
        have hys_p : (y₁ * s) ^ p = y₁ * s := by
          rw [mul_pow, ← hQ1_frob.2, hsp, neg_mul_neg]
        obtain ⟨y₀, hy₀⟩ := exists_eq_map_of_pow_p_eq hp ιFK hys_p
        let x₂ : ZMod p := d * x₀
        let y₂ : ZMod p := d * y₀
        have heq1 : y₁ ^ 2 = x₁ ^ 3 + ιFK A * x₁ + ιFK B := by
          have h := h₁.left
          rw [hCK_E, WeierstrassCurve.Affine.equation_iff'] at h
          simp only [E₁, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
            WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
            map_zero, zero_mul, add_zero] at h
          exact sub_eq_zero.mp h
        have hns2 : E₂.toAffine.Nonsingular x₂ y₂ := by
          rw [← WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ₂,
            WeierstrassCurve.Affine.equation_iff']
          simp only [E₂, zero_mul, add_zero]
          apply ιFK.injective
          simp only [x₂, y₂, map_zero, map_sub, map_add, map_mul, map_pow, hx₀, hy₀, ← hs2]
          linear_combination s ^ 6 * heq1
        let Q₂ : E₂.toAffine.Point := .some x₂ y₂ hns2
        have hQ₂_ne : Q₂ ≠ 0 := by simp [Q₂]
        have hE_eq : T • E₂.map ιFK = CK • EK := hT_E₂.trans hCK_E.symm
        have h3Q₂ : (3 : ℕ) • Q₂ = 0 := by
          apply pointMap_injective E₂ hΔ₂ ιFK
          apply pointVarChange_injective (E₂.map ιFK) hΔE₂K T
          apply (castPoint hE_eq).injective
          rw [AddMonoidHom.map_zero, AddMonoidHom.map_zero, AddEquiv.map_zero,
            AddMonoidHom.map_nsmul, AddMonoidHom.map_nsmul, castPoint_nsmul]
          have hT_img : castPoint hE_eq (pointVarChange (E₂.map ιFK) hΔE₂K T (pointMap E₂ hΔ₂ ιFK Q₂)) =
              Q1_raw := by
            have hT_some : pointVarChange (E₂.map ιFK) hΔE₂K T (pointMap E₂ hΔ₂ ιFK Q₂) =
                .some (((T.u⁻¹ : Kˣ) : K) ^ 2 * (ιFK x₂ - T.r))
                  (((T.u⁻¹ : Kˣ) : K) ^ 3 * (ιFK y₂ - T.s * (ιFK x₂ - T.r) - T.t))
                  ((varChange_nonsingular_iff (E₂.map ιFK) hΔE₂K T _ _).mpr
                    ((map_nonsingular_iff E₂ hΔ₂ ιFK x₂ y₂).mpr hns2)) := rfl
            have hTu : ((T.u⁻¹ : Kˣ) : K) = s⁻¹ := by simp [T]
            have hx_eq : ((T.u⁻¹ : Kˣ) : K) ^ 2 * (ιFK x₂ - T.r) = x₁ := by
              rw [hTu]; simp only [T, x₂, map_mul, sub_zero, ← hs2, hx₀]
              rw [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hs0)]
            have hy_eq : ((T.u⁻¹ : Kˣ) : K) ^ 3 * (ιFK y₂ - T.s * (ιFK x₂ - T.r) - T.t) = y₁ := by
              rw [hTu]; simp only [T, y₂, map_mul, sub_zero, zero_mul, ← hs2, hy₀]
              rw [inv_pow]
              calc (s ^ 3)⁻¹ * (s ^ 2 * (y₁ * s))
                  = (s ^ 3)⁻¹ * (s ^ 3 * y₁) := by ring
                _ = y₁ := inv_mul_cancel_left₀ (pow_ne_zero 3 hs0) y₁
            rw [hT_some, castPoint_some, hQ1]
            simp only [WeierstrassCurve.Affine.Point.some.injEq]
            exact ⟨hx_eq, hy_eq⟩
          rw [hT_img]
          dsimp [Q1_raw, PK]
          rw [← AddMonoidHom.map_nsmul, ← AddMonoidHom.map_nsmul, (he_tor (e v)).mpr ⟨v, rfl⟩,
            AddMonoidHom.map_zero, AddMonoidHom.map_zero]
        have hord : addOrderOf Q₂ = 3 := by
          rcases (Nat.dvd_prime Nat.prime_three).mp (addOrderOf_dvd_of_nsmul_eq_zero h3Q₂) with h1 | h3
          · exfalso; apply hQ₂_ne
            rw [← one_nsmul Q₂, ← h1, addOrderOf_nsmul_eq_zero]
          · exact h3
        rw [← hord]
        exact addOrderOf_dvd_natCard Q₂
  · intro hdvd
    haveI : Fintype E₂.toAffine.Point := Fintype.ofFinite _
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hcard : 3 ∣ Fintype.card E₂.toAffine.Point := by rwa [Nat.card_eq_fintype_card] at hdvd
    obtain ⟨Q₂, hQ₂ord⟩ := exists_prime_addOrderOf_dvd_card (G := E₂.toAffine.Point) 3 hcard
    have hQ₂_ne : Q₂ ≠ 0 := by
      intro h0; rw [h0, addOrderOf_zero] at hQ₂ord; omega
    have h3Q₂ : (3 : ℕ) • Q₂ = 0 := by
      rw [← hQ₂ord]; exact addOrderOf_nsmul_eq_zero Q₂
    cases hQ₂ : Q₂ with
    | zero => exact absurd hQ₂ hQ₂_ne
    | some x₀ y₀ hns₀ =>
      let Q1_T : (T • E₂.map ιFK).toAffine.Point :=
        pointVarChange (E₂.map ιFK) hΔE₂K T (pointMap E₂ hΔ₂ ιFK Q₂)
      have hQ1_T_some : Q1_T = .some (((T.u⁻¹ : Kˣ) : K) ^ 2 * (ιFK x₀ - T.r))
          (((T.u⁻¹ : Kˣ) : K) ^ 3 * (ιFK y₀ - T.s * (ιFK x₀ - T.r) - T.t))
          ((varChange_nonsingular_iff (E₂.map ιFK) hΔE₂K T _ _).mpr
            ((map_nonsingular_iff E₂ hΔ₂ ιFK x₀ y₀).mpr hns₀)) := by
        dsimp [Q1_T]; rw [hQ₂]; rfl
      have h3Q1_T : (3 : ℕ) • Q1_T = 0 := by
        dsimp [Q1_T]
        rw [← AddMonoidHom.map_nsmul, ← AddMonoidHom.map_nsmul, h3Q₂,
          AddMonoidHom.map_zero, AddMonoidHom.map_zero]
      have hQ1_T_ne : Q1_T ≠ 0 := by
        intro h0
        have := pointVarChange_injective _ hΔE₂K T (h0.trans (AddMonoidHom.map_zero _).symm)
        exact hQ₂_ne (pointMap_injective _ hΔ₂ ιFK (this.trans (AddMonoidHom.map_zero _).symm))
      have hE_eq : T • E₂.map ιFK = CK • EK := hT_E₂.trans hCK_E.symm
      let Q1_CK : (CK • EK).toAffine.Point := castPoint hE_eq Q1_T
      have h3Q1_CK : (3 : ℕ) • Q1_CK = 0 := by
        dsimp [Q1_CK]; rw [← castPoint_nsmul, h3Q1_T, AddEquiv.map_zero]
      have hQ1_CK_ne : Q1_CK ≠ 0 := by
        intro h0; exact hQ1_T_ne ((castPoint hE_eq).injective (h0.trans (AddEquiv.map_zero _).symm))
      obtain ⟨P, hP_eq⟩ := pointVarChange_surjective EK hΔEK CK Q1_CK
      have h3P : (3 : ℕ) • P = 0 := by
        apply pointVarChange_injective EK hΔEK CK
        rw [AddMonoidHom.map_nsmul, AddMonoidHom.map_zero, hP_eq, h3Q1_CK]
      have hP_ne : P ≠ 0 := by
        intro h0; rw [h0, AddMonoidHom.map_zero] at hP_eq; exact hQ1_CK_ne hP_eq.symm
      have hE₁K_short : E₁.map ιFK = ⟨0, 0, 0, ιFK A, ιFK B⟩ := by
        ext <;> simp [E₁, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆]
      have hCK_short : CK • EK = ⟨0, 0, 0, ιFK A, ιFK B⟩ := hCK_E.trans hE₁K_short
      obtain ⟨S1, hS1_card, hS1_mem⟩ :=
        short_three_torsion_card_le_nine h2K h3K (ιFK A) (ιFK B) (by rw [← hE₁K_short]; exact hΔE₁K)
      letI : DecidableEq (⟨0, 0, 0, ιFK A, ιFK B⟩ : WeierstrassCurve K).toAffine.Point := Classical.decEq _
      let emb : (Fin 2 → ZMod 3) → (⟨0, 0, 0, ιFK A, ιFK B⟩ : WeierstrassCurve K).toAffine.Point :=
        fun v => castPoint hCK_short (pointVarChange EK hΔEK CK (pointMap (E.map ι) hΔEk ιK (e v)))
      have hemb_inj : Function.Injective emb := by
        intro u v huv
        exact he_inj (pointMap_injective _ hΔEk ιK (pointVarChange_injective _ hΔEK CK
          ((castPoint hCK_short).injective huv)))
      have hemb_sub : Finset.univ.image emb ⊆ S1 := by
        intro R hR
        rw [Finset.mem_image] at hR
        obtain ⟨v, _, rfl⟩ := hR
        apply hS1_mem
        dsimp [emb]
        rw [← castPoint_nsmul, ← AddMonoidHom.map_nsmul, ← AddMonoidHom.map_nsmul,
          (he_tor (e v)).mpr ⟨v, rfl⟩, AddMonoidHom.map_zero, AddMonoidHom.map_zero, AddEquiv.map_zero]
      have himg_card : (Finset.univ.image emb).card = 9 := by
        rw [Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, Fintype.card_fun,
          ZMod.card, Fintype.card_fin]
        norm_num
      have hS1_eq : Finset.univ.image emb = S1 :=
        Finset.eq_of_subset_of_card_le hemb_sub (by omega)
      have hQ1_in_S1 : castPoint hCK_short Q1_CK ∈ S1 := by
        apply hS1_mem
        rw [← castPoint_nsmul, h3Q1_CK, AddEquiv.map_zero]
      rw [← hS1_eq, Finset.mem_image] at hQ1_in_S1
      obtain ⟨v, _, hv_eq⟩ := hQ1_in_S1
      have hP_is_ev : P = pointMap (E.map ι) hΔEk ιK (e v) := by
        apply pointVarChange_injective EK hΔEK CK
        rw [hP_eq]
        exact ((castPoint hCK_short).injective hv_eq).symm
      have hv_ne : v ≠ 0 := by
        intro hv0; rw [hv0, he0, AddMonoidHom.map_zero] at hP_is_ev; exact hP_ne hP_is_ev
      cases hev : e v with
      | zero => exact absurd hev (fun h0 => hv_ne (he_inj (h0.trans he0.symm)))
      | some x y hxy =>
        obtain ⟨h', hfrob⟩ := he_frob v x y hxy hev
        have hP_some : P = .some (ιK x) (ιK y) ((map_nonsingular_iff (E.map ι) hΔEk ιK x y).mpr hxy) := by
          rw [hP_is_ev, hev, pointMap_some]
        have hns_fp : EK.toAffine.Nonsingular ((ιK x) ^ p) ((ιK y) ^ p) := by
          rw [← map_pow, ← map_pow]
          exact (map_nonsingular_iff (E.map ι) hΔEk ιK (x ^ p) (y ^ p)).mpr h'
        have hP_frob : pointMap (E.map ι) hΔEk ιK (e (M.1.mulVec v)) =
            .some ((ιK x) ^ p) ((ιK y) ^ p) hns_fp := by
          rw [hfrob, pointMap_some]
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨map_pow ιK x p, map_pow ιK y p⟩
        have hQ1_coords : ∃ (x₁ y₁ : K) (h₁ : (CK • EK).toAffine.Nonsingular x₁ y₁),
            Q1_CK = .some x₁ y₁ h₁ ∧ x₁ ^ p = x₁ ∧ y₁ ^ p = -y₁ := by
          have hTu : ((T.u⁻¹ : Kˣ) : K) = s⁻¹ := by simp [T]
          have hTns_ck : (CK • EK).toAffine.Nonsingular
              (((T.u⁻¹ : Kˣ) : K) ^ 2 * (ιFK x₀ - T.r))
              (((T.u⁻¹ : Kˣ) : K) ^ 3 * (ιFK y₀ - T.s * (ιFK x₀ - T.r) - T.t)) := by
            rw [← hE_eq]
            exact (varChange_nonsingular_iff (E₂.map ιFK) hΔE₂K T _ _).mpr
              ((map_nonsingular_iff E₂ hΔ₂ ιFK x₀ y₀).mpr hns₀)
          refine ⟨((T.u⁻¹ : Kˣ) : K) ^ 2 * (ιFK x₀ - T.r),
            ((T.u⁻¹ : Kˣ) : K) ^ 3 * (ιFK y₀ - T.s * (ιFK x₀ - T.r) - T.t),
            hTns_ck, ?_, ?_, ?_⟩
          · dsimp [Q1_CK]
            rw [hQ1_T_some, castPoint_some]
          · have hsp_inv : (s⁻¹) ^ p = -s⁻¹ := by rw [inv_pow, hsp, inv_neg]
            rw [hTu]; simp only [T, sub_zero]
            rw [mul_pow, ← pow_mul, mul_comm 2 p, pow_mul, hsp_inv, neg_sq,
              ← map_pow, ZMod.pow_card]
          · have hsp_inv : (s⁻¹) ^ p = -s⁻¹ := by rw [inv_pow, hsp, inv_neg]
            rw [hTu]; simp only [T, zero_mul, sub_zero]
            rw [mul_pow, ← pow_mul, mul_comm 3 p, pow_mul, hsp_inv, ← map_pow, ZMod.pow_card]
            ring
        obtain ⟨x₁, y₁, h₁, hQ1_some, hx₁_p, hy₁_p⟩ := hQ1_coords
        have hP1_eq : pointVarChange EK hΔEK CK
            (.some (ιK x) (ιK y) ((map_nonsingular_iff (E.map ι) hΔEk ιK x y).mpr hxy)) =
            .some x₁ y₁ h₁ := by
          rw [← hP_some, hP_eq, hQ1_some]
        obtain ⟨h₁', hCK_fp⟩ := hCK_frob (ιK x) (ιK y) _ hns_fp x₁ y₁ h₁ hP1_eq
        have hnegY1 : (CK • EK).toAffine.negY x₁ y₁ = -y₁ := by
          change -y₁ - (CK • EK).a₁ * x₁ - (CK • EK).a₃ = -y₁
          rw [hCK_E]
          simp [E₁, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
        have hCK_neg : pointVarChange EK hΔEK CK
            (pointMap (E.map ι) hΔEk ιK (e (M.1.mulVec v))) = -Q1_CK := by
          rw [hP_frob, hCK_fp, hQ1_some, WeierstrassCurve.Affine.Point.neg_some]
          simp only [WeierstrassCurve.Affine.Point.some.injEq, hx₁_p, hy₁_p, hnegY1, and_self]
        have hMv_neg : M.1.mulVec v = -v := by
          apply he_inj
          apply pointMap_injective (E.map ι) hΔEk ιK
          apply pointVarChange_injective EK hΔEK CK
          rw [hCK_neg, ← hP_eq, hP_is_ev]
          have hneg_ev : e (-v) = -e v := by
            have h := he_add v (-v); rw [add_neg_cancel, he0] at h
            exact eq_neg_of_add_eq_zero_right h.symm
          rw [hneg_ev, AddMonoidHom.map_neg, AddMonoidHom.map_neg]
        refine det_eq_zero_of_mulVec_eq_zero hv_ne ?_
        rw [Matrix.add_mulVec, Matrix.one_mulVec, hMv_neg, neg_add_cancel]

private lemma zmod3_det_sub_one (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    Matrix.det (M - 1) = Matrix.det M - Matrix.trace M + 1 := by
  simp [Matrix.det_fin_two, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

private lemma zmod3_det_add_one (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) :
    Matrix.det (M + 1) = Matrix.det M + Matrix.trace M + 1 := by
  simp [Matrix.det_fin_two, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

private lemma zmod3_eq_of_two_iffs (t a : ZMod 3)
    (h2 : (1 - t + 1 = 0 ↔ 2 - a = 0))
    (h1 : (1 + t + 1 = 0 ↔ 2 + a = 0)) : t = a := by
  revert t a; decide

private lemma zmod3_zero_of_two_sub_add_one (t : ZMod 3) (h : 2 - t + 1 = 0) : t = 0 := by
  revert t; decide

open scoped Classical in
/-- Weil-pairing determinant on 3-torsion: geometric Frobenius on `E(k)[3]` has determinant
`p (mod 3)`. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → p ≠ 3 →
    ∀ (E : WeierstrassCurve (ZMod p)), E.Δ ≠ 0 →
    ∀ (k : Type) [Field k] (ι : ZMod p →+* k)
      (e : (Fin 2 → ZMod 3) → (E.map ι).toAffine.Point)
      (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)),
      Function.Injective e →
      (∀ u v, e (u + v) = e u + e v) →
      (∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q) →
      (∀ v x y h, e v = .some x y h →
        ∃ h', e (M.1.mulVec v) = .some (x ^ p) (y ^ p) h') →
      Matrix.det M.1 = (p : ZMod 3)

open scoped Classical in
/-- Inert non-3-divisible Frobenius trace mod 3 (`p ≡ 2 (mod 3)` and `3 ∤ |E(ZMod p)|`). -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → p % 3 = 2 →
    ∀ (E : WeierstrassCurve (ZMod p)), E.Δ ≠ 0 →
    ¬ (3 ∣ Nat.card E.toAffine.Point) →
    ∀ (k : Type) [Field k] (ι : ZMod p →+* k)
      (e : (Fin 2 → ZMod 3) → (E.map ι).toAffine.Point)
      (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)),
      Function.Injective e →
      (∀ u v, e (u + v) = e u + e v) →
      (∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q) →
      (∀ v x y h, e v = .some x y h →
        ∃ h', e (M.1.mulVec v) = .some (x ^ p) (y ^ p) h') →
      Matrix.trace M.1 = (((p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)) : ZMod 3)

theorem main : H1 → H2 →
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hweil hinert p hp hp3 E hΔ k _ ι e M he_inj he_add he_tor he_frob
  letI : DecidableEq k := Classical.decEq k
  haveI : Fact p.Prime := ⟨hp⟩
  have hdet : Matrix.det M.1 = (p : ZMod 3) :=
    hweil p hp hp3 E hΔ k ι e M he_inj he_add he_tor he_frob
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hndvd : ¬ 3 ∣ p := fun h => hp3 ((Nat.dvd_prime hp).mp h |>.resolve_left (by decide)).symm
    omega
  rcases hmod with hp1 | hp2_mod
  · -- Case p ≡ 1 (mod 3): completely unconditional from H1 via quadratic twist!
    have hp2 : p ≠ 2 := by omega
    have hpz : (p : ZMod 3) = 1 := by
      have : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
        rw [← Nat.div_add_mod p 3]; push_cast; simp [show (3 : ZMod 3) = 0 by decide]
      rw [this, hp1]; rfl
    obtain ⟨C, A, B, hCE⟩ := exists_short_weierstrass_zmod hp hp2 hp3 E
    obtain ⟨d, hd0, hd⟩ := exists_nonsquare_zmod hp hp2
    let E₁ : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, A, B⟩
    let E₂ : WeierstrassCurve (ZMod p) := ⟨0, 0, 0, d ^ 2 * A, d ^ 3 * B⟩
    have hΔ₁ : E₁.Δ ≠ 0 := by
      dsimp only [E₁]
      rw [← hCE, WeierstrassCurve.variableChange_Δ]
      exact mul_ne_zero (pow_ne_zero 12 (Units.ne_zero _)) hΔ
    have hcard_E_E1 : Nat.card E.toAffine.Point = Nat.card E₁.toAffine.Point := by
      have hbij : Function.Bijective (pointVarChange E hΔ C) :=
        ⟨pointVarChange_injective E hΔ C, pointVarChange_surjective E hΔ C⟩
      have heq : Nat.card E.toAffine.Point = Nat.card (C • E).toAffine.Point :=
        Nat.card_congr (Equiv.ofBijective _ hbij)
      rwa [hCE] at heq
    have hsum_card : Nat.card E.toAffine.Point + Nat.card E₂.toAffine.Point = 2 * p + 2 := by
      rw [hcard_E_E1]
      exact card_short_plus_twist hp hp2 A B d hd0 hd hΔ₁
    have hiff1 := det_sub_one_eq_zero_iff_dvd_card hp hp3 E hΔ k ι e M he_inj he_add he_tor he_frob
    have hiff2 := det_add_one_eq_zero_iff_dvd_twist_card hp hp1 E hΔ C A B d hCE hd0 hd
      k ι e M he_inj he_add he_tor he_frob
    dsimp only at hiff2
    set t : ZMod 3 := Matrix.trace M.1
    set N : ℕ := Nat.card E.toAffine.Point
    set N₂ : ℕ := Nat.card E₂.toAffine.Point
    set a : ZMod 3 := (((p : ℤ) + 1 - (N : ℤ)) : ZMod 3)
    have hN_cast : (N : ZMod 3) = 2 - a := by
      simp only [a, Int.cast_natCast, hpz]
      ring
    have hN2_cast : (N₂ : ZMod 3) = 2 + a := by
      have hcast : ((N + N₂ : ℕ) : ZMod 3) = ((2 * p + 2 : ℕ) : ZMod 3) := by rw [hsum_card]
      push_cast at hcast
      rw [hpz, hN_cast] at hcast
      linear_combination hcast
    have hiff_sub : (1 - t + 1 : ZMod 3) = 0 ↔ (2 - a : ZMod 3) = 0 := by
      rw [← hN_cast, ZMod.natCast_eq_zero_iff, ← hiff1, zmod3_det_sub_one, hdet, hpz]
    have hiff_add : (1 + t + 1 : ZMod 3) = 0 ↔ (2 + a : ZMod 3) = 0 := by
      rw [← hN2_cast, ZMod.natCast_eq_zero_iff, ← hiff2, zmod3_det_add_one, hdet, hpz]
    exact zmod3_eq_of_two_iffs t a hiff_sub hiff_add
  · -- Case p ≡ 2 (mod 3): 3 ∣ |E(𝔽_p)| closes unconditionally from H1; otherwise H2!
    by_cases hdvd : 3 ∣ Nat.card E.toAffine.Point
    · have hiff1 := det_sub_one_eq_zero_iff_dvd_card hp hp3 E hΔ k ι e M he_inj he_add he_tor he_frob
      have hdet1 : Matrix.det (M.1 - 1) = 0 := hiff1.mpr hdvd
      have hpz : (p : ZMod 3) = 2 := by
        have : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
          rw [← Nat.div_add_mod p 3]; push_cast; simp [show (3 : ZMod 3) = 0 by decide]
        rw [this, hp2_mod]; rfl
      have hNz : ((Nat.card E.toAffine.Point : ℕ) : ZMod 3) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [zmod3_det_sub_one, hdet, hpz] at hdet1
      have ht0 : Matrix.trace M.1 = 0 := zmod3_zero_of_two_sub_add_one _ hdet1
      rw [ht0]
      simp only [Int.cast_natCast, hpz, hNz]
      decide
    · exact hinert p hp hp2_mod E hΔ hdvd k ι e M he_inj he_add he_tor he_frob

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
