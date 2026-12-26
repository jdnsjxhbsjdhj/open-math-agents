import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# Three-torsion over a general integral Weierstrass model

The cubic resolvent of the three-division polynomial shows that the
field of the torsion coordinates contains a cube root of the discriminant.
A non-cube discriminant makes its degree divisible by three. Irreducibility
and the determinant of complex conjugation now force the full linear group.
The reduction argument at good primes uses the given model throughout,
including in residue characteristic two.
-/

namespace ResidueFieldTrace

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8c6f74b8a410d3ae9548e15f7340504daec7f6e9/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1127ab9246c01b8b0f212b0c3f3f4ae55de677ba/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6a5f175b13a1e610bceb8fe634032a985e41605/reductions/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H2.R1.lean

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
def DeterminantLaw : Prop :=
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
def InertLaw : Prop :=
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

open scoped Classical in
def TraceLaw : Prop :=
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
      Matrix.trace M.1 = (((p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)) : ZMod 3)

private theorem trace : DeterminantLaw → InertLaw → TraceLaw := by
  intro hweil hinert p hp hp3 E hΔ k _ ι e M he_inj he_add he_tor he_frob
  letI : DecidableEq k := Classical.decEq k
  haveI : Fact p.Prime := ⟨hp⟩
  have hdet : Matrix.det M.1 = (p : ZMod 3) :=
    hweil p hp hp3 E hΔ k ι e M he_inj he_add he_tor he_frob
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have hndvd : ¬ 3 ∣ p := fun h => hp3 ((Nat.dvd_prime hp).mp h |>.resolve_left (by decide)).symm
    omega
  rcases hmod with hp1 | hp2_mod
  · -- Case p ≡ 1 (mod 3): completely unconditional from DeterminantLaw via quadratic twist!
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
  · -- Case p ≡ 2 (mod 3): 3 ∣ |E(𝔽_p)| closes unconditionally from DeterminantLaw; otherwise InertLaw!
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

open WeierstrassCurve Polynomial
open scoped Classical
noncomputable section
namespace HWDet



open scoped Classical in
/-- The tangent at a nonzero point killed by three meets the curve there
three times. Clearing its slope denominator also works in characteristic two. -/
private lemma torsion_quartic {k : Type} [Field k] {E : WeierstrassCurve k}
    (x y : k) (h : E.toAffine.Nonsingular x y)
    (ht : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h : E.toAffine.Point) = 0) :
    3 * x ^ 4 + E.b₂ * x ^ 3 + 3 * E.b₄ * x ^ 2 + 3 * E.b₆ * x + E.b₈ = 0 := by
  let P : E.toAffine.Point := .some x y h
  have hPP : P + P = -P := by
    apply eq_neg_of_add_eq_zero_left
    simpa [three_nsmul, add_assoc] using ht
  have hy : y ≠ E.toAffine.negY x y := by
    intro he
    have hzero : P + P = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq he
    exact WeierstrassCurve.Affine.Point.some_ne_zero h (neg_eq_zero.mp (hPP.symm.trans hzero))
  dsimp only [P] at hPP
  rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := h) hy,
    WeierstrassCurve.Affine.Point.neg_some h] at hPP
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at hPP
  let ℓ := E.toAffine.slope x x y y
  let d := y - E.toAffine.negY x y
  let n := 3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y
  have hx : ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x - x = x := hPP.1
  have hs : ℓ * d = n := by
    dsimp only [ℓ, d, n]
    rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
  have htan : n ^ 2 + E.a₁ * n * d - (E.a₂ + 3 * x) * d ^ 2 = 0 := by
    linear_combination d ^ 2 * hx - (ℓ * d + n + E.a₁ * d) * hs
  have heq := h.left
  rw [WeierstrassCurve.Affine.equation_iff'] at heq
  dsimp only [d, n, WeierstrassCurve.Affine.negY] at htan
  unfold WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
  linear_combination -htan - (E.a₁ ^ 2 + 4 * E.a₂ + 12 * x) * heq


-- Divided differences give the four coefficients without dividing by two.
set_option maxHeartbeats 1200000 in
private lemma cross_relation {k : Type} [Field k] (E : WeierstrassCurve k)
    (h3 : (3 : k) ≠ 0) (x : Fin 4 → k) (hi : Function.Injective x)
    (hr : ∀ i, 3 * (x i) ^ 4 + E.b₂ * (x i) ^ 3 + 3 * E.b₄ * (x i) ^ 2 +
      3 * E.b₆ * x i + E.b₈ = 0) :
    ((x 0 - x 1) * (x 2 - x 3)) ^ 2 +
      ((x 0 - x 1) * (x 2 - x 3)) * ((x 0 - x 2) * (x 3 - x 1)) +
      ((x 0 - x 2) * (x 3 - x 1)) ^ 2 = 0 := by
  have d₁ (i : Fin 4) (hi0 : i ≠ 0) :
      3 * ((x i) ^ 3 + (x i) ^ 2 * x 0 + x i * (x 0) ^ 2 + (x 0) ^ 3) +
        E.b₂ * ((x i) ^ 2 + x i * x 0 + (x 0) ^ 2) +
        3 * E.b₄ * (x i + x 0) + 3 * E.b₆ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hi0))
    linear_combination hr i - hr 0
  have d₂ (i : Fin 4) (hi0 : i ≠ 0) (hi1 : i ≠ 1) :
      3 * ((x i) ^ 2 + (x 1) ^ 2 + (x 0) ^ 2 + x i * x 1 + x i * x 0 + x 1 * x 0) +
        E.b₂ * (x i + x 1 + x 0) + 3 * E.b₄ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hi1))
    linear_combination d₁ i hi0 - d₁ 1 (by decide)
  have hb₂ : E.b₂ = -3 * (x 0 + x 1 + x 2 + x 3) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne (show (3 : Fin 4) ≠ 2 by decide)))
    linear_combination d₂ 3 (by decide) (by decide) - d₂ 2 (by decide) (by decide)
  have hb₄ : E.b₄ = x 0 * x 1 + x 0 * x 2 + x 0 * x 3 +
      x 1 * x 2 + x 1 * x 3 + x 2 * x 3 := by
    have h := d₂ 2 (by decide) (by decide)
    rw [hb₂] at h
    apply mul_left_cancel₀ h3
    linear_combination h
  have hb₆ : E.b₆ = -(x 0 * x 1 * x 2 + x 0 * x 1 * x 3 +
      x 0 * x 2 * x 3 + x 1 * x 2 * x 3) := by
    have h := d₁ 1 (by decide)
    rw [hb₂, hb₄] at h
    apply mul_left_cancel₀ h3
    linear_combination h
  have hb₈ : E.b₈ = 3 * x 0 * x 1 * x 2 * x 3 := by
    have h := hr 0
    rw [hb₂, hb₄, hb₆] at h
    linear_combination h
  have h := E.b_relation
  rw [hb₂, hb₄, hb₆, hb₈] at h
  linear_combination h


private abbrev V := Fin 2 → ZMod 3

private def vec : Fin 4 → V :=
  ![![1, 0], ![0, 1], ![1, 1], ![1, -1]]

private def idx (a b : ZMod 3) : Fin 4 :=
  if a = 0 then 1 else if b = 0 then 0 else if a = b then 2 else 3

private lemma representative : ∀ a b : ZMod 3, a ≠ 0 ∨ b ≠ 0 →
    ![a,b] = vec (idx a b) ∨ ![a,b] = -vec (idx a b) := by decide

private lemma distinct : ∀ i j : Fin 4, vec i = vec j ∨ vec i = -vec j → i = j := by
  decide

private def images (a b c d : ZMod 3) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  (idx a c, idx b d, idx (a+b) (c+d), idx (a-b) (c-d))

-- The action of GL₂(𝔽₃) on the four lines has sign equal to its determinant.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 8192 in
private lemma image_sign : ∀ a b c d : ZMod 3, a*d - b*c ≠ 0 →
    let q := images a b c d
    (a*d - b*c = 1 ∧
      (q = (0, 1, 2, 3) ∨
       q = (0, 2, 3, 1) ∨
       q = (0, 3, 1, 2) ∨
       q = (1, 0, 3, 2) ∨
       q = (1, 2, 0, 3) ∨
       q = (1, 3, 2, 0) ∨
       q = (2, 0, 1, 3) ∨
       q = (2, 1, 3, 0) ∨
       q = (2, 3, 0, 1) ∨
       q = (3, 0, 2, 1) ∨
       q = (3, 1, 0, 2) ∨
       q = (3, 2, 1, 0))) ∨
    (a*d - b*c = -1 ∧
      (q = (0, 1, 3, 2) ∨
       q = (0, 2, 1, 3) ∨
       q = (0, 3, 2, 1) ∨
       q = (1, 0, 2, 3) ∨
       q = (1, 2, 3, 0) ∨
       q = (1, 3, 0, 2) ∨
       q = (2, 0, 3, 1) ∨
       q = (2, 1, 0, 3) ∨
       q = (2, 3, 1, 0) ∨
       q = (3, 0, 1, 2) ∨
       q = (3, 1, 2, 0) ∨
       q = (3, 2, 0, 1))) := by
  dsimp only
  decide

private def A {k : Type} [Field k] (x : Fin 4 → k) := (x 0 - x 1) * (x 2 - x 3)
private def B {k : Type} [Field k] (x : Fin 4 → k) := (x 0 - x 2) * (x 3 - x 1)

set_option maxHeartbeats 2200000 in
private lemma image_products {k : Type} [Field k] (x y : Fin 4 → k)
    (a b c d : ZMod 3) (h : a*d - b*c ≠ 0)
    (hy : y 0 = x (idx a c) ∧ y 1 = x (idx b d) ∧
      y 2 = x (idx (a+b) (c+d)) ∧ y 3 = x (idx (a-b) (c-d)))
    (hr : A x ^ 2 + A x * B x + B x ^ 2 = 0) :
    (a*d - b*c = 1 ∧ A y * B x = B y * A x) ∨
    (a*d - b*c = -1 ∧ A y * A x = B y * B x) := by
  have him := image_sign a b c d h
  dsimp only [images] at him
  rcases hy with ⟨h0,h1,h2,h3⟩
  unfold A B at *
  rw [h0, h1, h2, h3]
  rcases him with ⟨hd, hp⟩ | ⟨hd, hp⟩
  · left
    refine ⟨hd, ?_⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩
    all_goals rw [u,v,w,z]
    all_goals first | ring1 | linear_combination hr | linear_combination -hr
  · right
    refine ⟨hd, ?_⟩
    simp only [Prod.mk.injEq] at hp
    rcases hp with ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩ | ⟨u,v,w,z⟩
    all_goals rw [u,v,w,z]
    all_goals first | ring1 | linear_combination hr | linear_combination -hr


private lemma cubic_action {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hp3 : p ≠ 3) (h3 : (3 : k) ≠ 0) (x : Fin 4 → k) (hi : Function.Injective x)
    (hr : A x ^ 2 + A x * B x + B x ^ 2 = 0)
    (q : ZMod 3)
    (hs : (q = 1 ∧ A (fun i => x i ^ p) * B x = B (fun i => x i ^ p) * A x) ∨
          (q = -1 ∧ A (fun i => x i ^ p) * A x = B (fun i => x i ^ p) * B x)) :
    q = (p : ZMod 3) := by
  have hb : B x ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hi.ne (by decide : (0 : Fin 4) ≠ 2)))
      (sub_ne_zero.mpr (hi.ne (by decide : (3 : Fin 4) ≠ 1)))
  let z := A x / B x
  have hz : z ^ 2 + z + 1 = 0 := by
    dsimp [z]
    field_simp
    linear_combination hr
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hz
    exact h3 (by linear_combination hz)
  have hp0 : p % 3 ≠ 0 := by
    intro h
    exact hp3 (((Nat.dvd_prime (Fact.out : p.Prime)).mp (Nat.dvd_of_mod_eq_zero h)).resolve_left (by decide)).symm
  have hmod : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
    conv_lhs => rw [← Nat.mod_add_div p 3]
    push_cast
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero]
  have hpow : z ^ p = z ^ (p % 3) := by
    conv_lhs => rw [← Nat.mod_add_div p 3, pow_add, pow_mul, hz3, one_pow, mul_one]
  have ha : A (fun i => x i ^ p) = A x ^ p := by
    simp only [A, mul_pow, sub_pow_char]
  have hb' : B (fun i => x i ^ p) = B x ^ p := by
    simp only [B, mul_pow, sub_pow_char]
  rw [ha, hb'] at hs
  have hrp : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rw [hmod]
  rcases hs with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · have hfix : z ^ p = z := by
      dsimp [z]
      rw [div_pow, div_eq_div_iff (pow_ne_zero _ hb) hb, mul_comm (A x)]
      exact h
    rw [hpow] at hfix
    rcases hrp with u | u
    · rw [u]; norm_num
    · rw [u] at hfix
      exact False.elim (hz1 (by linear_combination hz3 - (z+1) * hfix))
  · have hinv : z ^ p * z = 1 := by
      dsimp [z]
      rw [div_pow, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (pow_ne_zero _ hb) hb)]
      exact h
    rw [hpow] at hinv
    rcases hrp with u | u
    · rw [u, pow_one] at hinv
      exact False.elim (hz1 (by linear_combination hz3 - z * hinv))
    · rw [u]; decide


private lemma vec_ne : ∀ i : Fin 4, vec i ≠ 0 := by decide

open scoped Classical in
private lemma det_frob (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3)
    (k : Type) [Field k] [CharP k p] (W : WeierstrassCurve k)
    (e : V → W.toAffine.Point) (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (he : Function.Injective e)
    (he_add : ∀ u v, e (u + v) = e u + e v)
    (he_tor : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q)
    (hf : ∀ v x y h, e v = .some x y h →
      ∃ h', e (M.1.mulVec v) = .some (x ^ p) (y ^ p) h') :
    Matrix.det M.1 = (p : ZMod 3) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : k) ≠ 0 := by
    have hd : ¬ p ∣ 3 := fun h =>
      hp3 (((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one)
    simpa using (show (↑(3 : ℕ) : k) ≠ 0 from mt (CharP.cast_eq_zero_iff k p 3).mp hd)
  have he0 : e 0 = 0 := by
    have h := he_add 0 0
    rw [add_zero] at h
    have h1 := congrArg (fun z => z - e 0) h
    simpa using h1.symm
  have hen (v) : e (-v) = -e v := by
    have h := he_add v (-v)
    rw [add_neg_cancel, he0] at h
    exact eq_neg_of_add_eq_zero_right h.symm
  have hex (i : Fin 4) : ∃ x y h, e (vec i) = .some x y h := by
    cases hv : e (vec i) with
    | zero => exact False.elim (vec_ne i (he (hv.trans he0.symm)))
    | some x y h => exact ⟨x,y,h,rfl⟩
  choose x y ns hxy using hex
  have hi : Function.Injective x := by
    intro i j hij
    have h := (Affine.Point.X_eq_iff (h₁ := ns i) (h₂ := ns j)).mp hij
    rw [← hxy i, ← hxy j, ← hen] at h
    exact distinct i j (h.imp (fun h => he h) (fun h => he h))
  have hr : A x ^ 2 + A x * B x + B x ^ 2 = 0 :=
    cross_relation W h3 x hi fun i =>
      torsion_quartic (x i) (y i) (ns i) ((he_tor _).mpr ⟨vec i,hxy i⟩)
  have hxp (i : Fin 4) (u v : ZMod 3) (hm : M.1.mulVec (vec i) = ![u,v]) :
      x i ^ p = x (idx u v) := by
    have hne : u ≠ 0 ∨ v ≠ 0 := by
      by_contra! h
      rw [h.1, h.2, show (![0,0] : V) = 0 by decide] at hm
      apply vec_ne i
      have h' := congrArg (fun z => (M⁻¹).1.mulVec z) hm
      have hm1 : (M⁻¹).1 * M.1 = 1 := M.inv_val
      simpa only [Matrix.mulVec_mulVec, hm1, Matrix.one_mulVec, Matrix.mulVec_zero] using h'
    obtain ⟨h', hf'⟩ := hf _ _ _ _ (hxy i)
    apply (Affine.Point.X_eq_iff (h₁ := h') (h₂ := ns (idx u v))).mpr
    rw [← hf', ← hxy, hm, ← hen]
    exact (representative u v hne).imp (congrArg e) (congrArg e)
  have hd := Matrix.GeneralLinearGroup.det_ne_zero M
  rw [Matrix.det_fin_two] at hd ⊢
  apply cubic_action hp3 h3 x hi hr
  refine image_products x _ _ _ _ _ hd ?_ hr
  refine ⟨hxp 0 _ _ ?_, hxp 1 _ _ ?_, hxp 2 _ _ ?_, hxp 3 _ _ ?_⟩
  all_goals
    ext i
    fin_cases i <;> simp [vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

end HWDet

namespace HWTrace

def absc {k : Type} [Field k] {W : WeierstrassCurve k} : W.toAffine.Point → k
  | .zero => 0
  | .some x _ _ => x

@[simp] lemma absc_some {k : Type} [Field k] {W : WeierstrassCurve k}
    {x y : k} (h : W.toAffine.Nonsingular x y) :
    absc (W := W) (.some x y h) = x := rfl

@[simp] lemma absc_neg {k : Type} [Field k] {W : WeierstrassCurve k} (P : W.toAffine.Point) :
    absc (W := W) (-P) = absc (W := W) P := by cases P <;> rfl

def fibres {p : ℕ} (E : WeierstrassCurve (ZMod p)) (a : ZMod p) : ℕ :=
  Nat.card {b : ZMod p // E.toAffine.Equation a b}

def tailPoly {k : Type} [Field k] (p : ℕ) : k[X] := (X ^ p - X)^2

def quart {k : Type} [Field k] (W : WeierstrassCurve k) : k[X] :=
  4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆

def oddNum {k : Type} [Field k] (W : WeierstrassCurve k) (p : ℕ) : k[X] :=
  C (4⁻¹ : k) * (quart W * (1 + quart W ^ ((p-1)/2)) ^ 2 -
    (4 * (X^p + X) + C W.b₂) * tailPoly p)

def numTwo {k : Type} [Field k] (W : WeierstrassCurve k) : k[X] :=
  let h := C W.a₁ * X + C W.a₃
  let f := X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
  let u := 1 + h
  let v := f + h
  u^2 * f + u * v * h - v^2 - (X^2 + X + C W.a₂) * tailPoly 2

def numerator {k : Type} [Field k] (W : WeierstrassCurve k) (p : ℕ) : k[X] :=
  if p = 2 then numTwo W else oddNum W p

open HWDet
private lemma cubic_degree {k : Type} [Field k] (h3 : (3 : k) ≠ 0)
    (x y : Fin 4 → k) (hi : Function.Injective x) (hj : Function.Injective y)
    (hr : A x ^ 2 + A x * B x + B x ^ 2 = 0)
    (N : ℕ) (hn : ¬ 3 ∣ N)
    (hpow : (A y / B y) ^ 2 = ((A x / B x) ^ 2) ^ N)
    (q : ZMod 3)
    (hs : (q = 1 ∧ A y * B x = B y * A x) ∨ (q = -1 ∧ A y * A x = B y * B x)) :
    q = (N : ZMod 3) := by
  have hbx : B x ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hi.ne (by decide : (0 : Fin 4) ≠ 2)))
      (sub_ne_zero.mpr (hi.ne (by decide : (3 : Fin 4) ≠ 1)))
  have hby : B y ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hj.ne (by decide : (0 : Fin 4) ≠ 2)))
      (sub_ne_zero.mpr (hj.ne (by decide : (3 : Fin 4) ≠ 1)))
  let z := A x / B x
  have hz : z ^ 2 + z + 1 = 0 := by
    dsimp [z]
    field_simp
    linear_combination hr
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have hz1 : z ≠ 1 := by
    intro h
    rw [h] at hz
    exact h3 (by linear_combination hz)
  let t := z ^ 2
  have ht3 : t ^ 3 = 1 := by
    change (z ^ 2) ^ 3 = 1
    rw [← pow_mul, show (2 : ℕ) * 3 = 3 * 2 by decide, pow_mul, hz3, one_pow]
  have ht1 : t ≠ 1 := by
    intro h
    change z ^ 2 = 1 at h
    exact hz1 (by linear_combination hz3 - z * h)
  have hn0 : N % 3 ≠ 0 := fun h => hn (Nat.dvd_of_mod_eq_zero h)
  have hmod : (N : ZMod 3) = ((N % 3 : ℕ) : ZMod 3) := by
    conv_lhs => rw [← Nat.mod_add_div N 3]
    push_cast
    rw [show (3 : ZMod 3) = 0 by decide, zero_mul, add_zero]
  have htN : t ^ N = t ^ (N % 3) := by
    conv_lhs => rw [← Nat.mod_add_div N 3, pow_add, pow_mul, ht3, one_pow, mul_one]
  have hrN : N % 3 = 1 ∨ N % 3 = 2 := by omega
  change (A y / B y) ^ 2 = t ^ N at hpow
  rw [hmod]
  rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · have hxy : A y / B y = A x / B x := by
      rw [div_eq_div_iff hby hbx, mul_comm (A x)]
      exact h
    have hfix : t ^ N = t := hpow.symm.trans (congrArg (fun r : k => r ^ 2) hxy)
    rw [htN] at hfix
    rcases hrN with u | u
    · rw [u]; norm_num
    · rw [u] at hfix
      exact False.elim (ht1 (by linear_combination ht3 - (t + 1) * hfix))
  · have hxy : A y / B y * (A x / B x) = 1 := by
      rw [div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero hby hbx)]
      exact h
    have hinv : t ^ N * t = 1 := by
      rw [← hpow]
      change (A y / B y) ^ 2 * (A x / B x) ^ 2 = 1
      rw [← mul_pow, hxy, one_pow]
    rw [htN] at hinv
    rcases hrN with u | u
    · rw [u, pow_one] at hinv
      exact False.elim (ht1 (by linear_combination ht3 - t * hinv))
    · rw [u]; decide

lemma fibres_card {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve (ZMod p)) (hd : E.Δ ≠ 0) :
    (∀ a : ZMod p, fibres E a ≤ 2) ∧
      Nat.card E.toAffine.Point = (∑ a : ZMod p, fibres E a) + 1 := by
  classical
  constructor
  · intro a
    rw [fibres, Nat.card_eq_fintype_card, Fintype.card_subtype]
    by_cases h : ∃ b, E.toAffine.Equation a b
    · obtain ⟨b,hb⟩ := h
      have hsub : (Finset.univ.filter fun y : ZMod p => E.toAffine.Equation a y) ⊆
          {b, E.toAffine.negY a b} := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton]
        exact WeierstrassCurve.Affine.Y_eq_of_X_eq (Finset.mem_filter.mp hy).2 hb rfl
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    · have hempty : (Finset.univ.filter fun y : ZMod p => E.toAffine.Equation a y) = ∅ := by
        ext y
        have hy : ¬ E.toAffine.Equation a y := fun h' => h ⟨y,h'⟩
        simp [hy]
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  · let e : {xy : ZMod p × ZMod p // E.toAffine.Nonsingular xy.1 xy.2} ≃
        (Σ a : ZMod p, {b : ZMod p // E.toAffine.Equation a b}) :=
      { toFun := fun xy => ⟨xy.1.1, xy.1.2, xy.2.1⟩
        invFun := fun ab => ⟨(ab.1, ab.2.1),
          (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero hd).mp ab.2.2⟩
        left_inv := by rintro ⟨⟨a,b⟩,h⟩; rfl
        right_inv := by rintro ⟨a,⟨b,h⟩⟩; rfl }
    let e₀ : E.toAffine.Point ≃ Option {xy : ZMod p × ZMod p //
        E.toAffine.Nonsingular xy.1 xy.2} :=
      WeierstrassCurve.Affine.nonsingularPointEquiv E.toAffine
    rw [Nat.card_congr e₀,
      Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_congr e,
      Fintype.card_sigma]
    simp only [fibres, Nat.card_eq_fintype_card]

lemma matrices {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (E : WeierstrassCurve (ZMod p)) (W : WeierstrassCurve k)
    (j : E.toAffine.Point →+ W.toAffine.Point) (F : W.toAffine.Point →+ W.toAffine.Point)
    (hj : Function.Injective j) (hfix : ∀ Q, F Q = Q → ∃ T, j T = Q)
    (hn : ¬ 3 ∣ Nat.card E.toAffine.Point)
    (e : (Fin 2 → ZMod 3) →+ W.toAffine.Point) (he : Function.Injective e)
    (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hM : M.det = -1)
    (hf : ∀ v, F (e v) = e (M.mulVec v)) :
    Function.Injective (M - 1).mulVec ∧ Function.Injective (M + 1).mulVec ∧
      (M - 1).det = -M.trace := by
  have hinj : Function.Injective (M - 1).mulVec := by
    intro v w hvw
    let u := v - w
    have hu : M.mulVec u = u := by
      have hu₀ : (M - 1).mulVec u = 0 := by
        unfold u
        rw [Matrix.mulVec_sub, hvw, sub_self]
      rwa [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hu₀
    obtain ⟨T, hT⟩ := hfix (e u) (by rw [hf, hu])
    have h3u : (3 : ℕ) • u = 0 := by
      funext i
      change (3 : ℕ) • (u i) = (0 : ZMod 3)
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    have h3T : (3 : ℕ) • T = 0 := by
      apply hj
      rw [j.map_nsmul, hT, ← e.map_nsmul, h3u, e.map_zero, j.map_zero]
    have hzero : T = 0 := by
      have hd : addOrderOf T ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero h3T
      rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h3
      · exact AddMonoid.addOrderOf_eq_one_iff.mp h1
      · exact (hn (h3 ▸ addOrderOf_dvd_natCard T)).elim
    apply sub_eq_zero.mp
    change u = 0
    apply he
    rw [← hT, hzero, j.map_zero, e.map_zero]
  rw [Matrix.det_fin_two] at hM
  have hminus : (M - 1).det = -M.trace := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.one_apply]
    linear_combination hM
  have hplus : (M + 1).det = -(M - 1).det := by
    rw [hminus, neg_neg]
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.one_apply]
    linear_combination hM
  refine ⟨hinj, ?_, hminus⟩
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hinj ⊢
  rwa [hplus, IsUnit.neg_iff]

lemma rational_frob {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) :
    ∃ (j : E.toAffine.Point →+ (E.map ι).toAffine.Point)
      (F : (E.map ι).toAffine.Point →+ (E.map ι).toAffine.Point),
      Function.Injective j ∧
      (∀ (x y : k) (h : (E.map ι).toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h') ∧
      (∀ T, F (j T) = j T) ∧
      (∀ (Q : (E.map ι).toAffine.Point), F Q = Q → ∃ T, j T = Q) := by
  letI : Algebra (ZMod p) k := ι.toAlgebra
  let φ : k →ₐ[ZMod p] k := FiniteField.frobeniusAlgHom (ZMod p) k
  have hφ (z : k) : φ z = z ^ p := by
    change z ^ Fintype.card (ZMod p) = z ^ p
    rw [ZMod.card]
  let j : E.toAffine.Point →+ (E.map ι).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (Algebra.ofId (ZMod p) k)
  let F : (E.map ι).toAffine.Point →+ (E.map ι).toAffine.Point :=
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) φ
  have hF (x y : k) (h : (E.map ι).toAffine.Nonsingular x y) :
      ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h' := by
    rw [← hφ x, ← hφ y]
    exact ⟨(E.toAffine.baseChange_nonsingular (f := φ) φ.injective x y).mpr h, rfl⟩
  refine ⟨j, F, WeierstrassCurve.Affine.Point.map_injective
    (W' := E.toAffine) (Algebra.ofId (ZMod p) k), hF, ?_, ?_⟩
  · intro T
    exact WeierstrassCurve.Affine.Point.map_baseChange (W' := E.toAffine) φ T
  · have descend (z : k) (hz : z ^ p = z) : ∃ a : ZMod p, ι a = z := by
      have hb : z ∈ (⊥ : Subfield k) := (Subfield.mem_bot_iff_pow_eq_self k p).mpr hz
      have hi : z ∈ ι.fieldRange := (show (⊥ : Subfield k) ≤ ι.fieldRange from bot_le) hb
      exact hi
    intro Q hQ
    cases Q with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      obtain ⟨h', hFxy⟩ := hF x y h
      rw [hFxy] at hQ
      simp only [WeierstrassCurve.Affine.Point.some.injEq] at hQ
      obtain ⟨x₀, rfl⟩ := descend x hQ.1
      obtain ⟨y₀, rfl⟩ := descend y hQ.2
      have h₀ : E.toAffine.Nonsingular x₀ y₀ :=
        (E.toAffine.map_nonsingular (f := ι) ι.injective x₀ y₀).mp h
      exact ⟨.some x₀ y₀ h₀, rfl⟩

private lemma num_degree_of_top {k : Type} [Field k] {f : k[X]} {n : ℕ}
    (r : k[X]) (he : f = X ^ n + r) (hr : r.natDegree < n) :
    f.Monic ∧ f.natDegree = n := by
  rw [he]
  refine ⟨monic_X_pow_add (lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr hr)), ?_⟩
  have h : r.natDegree < (X ^ n : k[X]).natDegree := by simpa only [natDegree_X_pow] using hr
  rw [natDegree_add_eq_left_of_natDegree_lt h, natDegree_X_pow]

private lemma quart_frob {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) :
    quart (E.map ι) ^ p =
      4 * (X ^ p) ^ 3 + C (E.map ι).b₂ * (X ^ p) ^ 2 +
        C (2 * (E.map ι).b₄) * X ^ p + C (E.map ι).b₆ := by
  have hfix (z : ZMod p) : frobenius k[X] p (C (ι z)) = C (ι z) := by
    rw [frobenius_def, ← map_pow, ← map_pow, ZMod.pow_card]
  have hx : frobenius k[X] p X = X ^ p := rfl
  rw [← frobenius_def p (quart (E.map ι))]
  simp only [quart, map_b₂, map_b₄, map_b₆, map_add, map_mul, map_pow, map_ofNat, hfix, hx]

private lemma num_square_expand {k : Type} [Field k] (q : k[X]) (m p : ℕ)
    (hm : m * 2 + 1 = p) :
    q * (1 + q ^ m) ^ 2 = q + 2 * q ^ (m + 1) + q ^ p := by
  rw [← hm, pow_succ q m, pow_succ q (m * 2), pow_mul q m 2]
  ring

set_option maxHeartbeats 1400000 in
lemma numerator_degree {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (b : k) :
    (numerator (E.map ι) p - C b * tailPoly p).Monic ∧
      (numerator (E.map ι) p - C b * tailPoly p).natDegree = 2 * p + 1 := by
  by_cases hp2 : p = 2
  · subst p
    let W := E.map ι
    let h := C W.a₁ * X + C W.a₃
    let g := C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆
    let r := (X ^ 3 + g) + (X ^ 3 + g) * h + h ^ 3 - g ^ 2 -
      (X ^ 2 + X + C W.a₂) * X ^ 2 - C W.a₂ * X ^ 4 - C b * tailPoly 2
    refine num_degree_of_top r ?_ ?_
    · change numerator W 2 - C b * tailPoly 2 = X ^ 5 + r
      rw [numerator, if_pos rfl]
      dsimp only [numTwo, r, h, g, tailPoly]
      linear_combination
        ((X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) *
          ((C W.a₁ * X + C W.a₃) ^ 2 - X ^ 3) + X ^ 4 + C W.a₂ * X ^ 3) *
          CharP.cast_eq_zero k[X] 2
    · dsimp only [r, h, g, tailPoly]
      compute_degree <;> omega
  · have hp := (Fact.out : p.Prime)
    have hpmin := hp.two_le
    have hm : (p - 1) / 2 * 2 + 1 = p := by
      obtain ⟨j, hj⟩ := hp.odd_of_ne_two hp2
      omega
    have ht : (2 : k) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using CharP.cast_ne_zero_of_ne_of_prime k Nat.prime_two hp2
    have h4 : (4 : k) ≠ 0 := by
      rw [show (4 : k) = 2 * 2 by ring]
      exact mul_ne_zero ht ht
    have hinv : C (4⁻¹ : k) * (4 : k[X]) = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg (C : k →+* k[X]) (inv_mul_cancel₀ h4)
    have htop : (X : k[X]) ^ (2 * p + 1) = (X ^ p) ^ 2 * X := by
      rw [pow_succ, Nat.mul_comm 2 p, pow_mul]
    let W := E.map ι
    let r := C (4⁻¹ : k) *
      (2 * quart W ^ ((p - 1) / 2 + 1) + 4 * X ^ p * X ^ 2 +
        2 * C W.b₂ * X ^ p * X + C (2 * W.b₄) * (X + X ^ p) + 2 * C W.b₆) -
      C b * tailPoly p
    refine num_degree_of_top r ?_ ?_
    · rw [numerator, if_neg hp2, oddNum, num_square_expand _ _ _ hm, quart_frob E ι, htop]
      dsimp only [r, W, quart, tailPoly]
      linear_combination (X ^ p) ^ 2 * X * hinv
    · dsimp only [r, quart, tailPoly]
      compute_degree <;> omega

private lemma two_in_fibre {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve (ZMod p))
    (a : ZMod p) {y z : ZMod p} (hy : E.toAffine.Equation a y)
    (hz : E.toAffine.Equation a z) (hne : y ≠ z) : 2 ≤ fibres E a := by
  change 1 < Nat.card {b : ZMod p // E.toAffine.Equation a b}
  apply Finite.one_lt_card_iff_nontrivial.mpr
  exact ⟨⟨⟨y, hy⟩, ⟨z, hz⟩, fun e => hne (congrArg Subtype.val e)⟩⟩

private lemma one_in_fibre {p : ℕ} [Fact p.Prime] (E : WeierstrassCurve (ZMod p))
    (a : ZMod p) {y : ZMod p} (hy : E.toAffine.Equation a y) : 1 ≤ fibres E a := by
  change 0 < Nat.card {b : ZMod p // E.toAffine.Equation a b}
  exact Finite.card_pos_iff.mpr ⟨⟨y, hy⟩⟩

private lemma fibre_tail {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (a : ZMod p) :
    (X - C (ι a)) ^ (2 - fibres E a) ∣ tailPoly p := by
  have hd : X - C (ι a) ∣ X ^ p - X := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X,
      ← map_pow, ZMod.pow_card, sub_self]
  exact pow_dvd_pow_of_dvd_of_le hd (Nat.sub_le _ _)

-- In characteristic two the linear coefficient determines which fibres split.
set_option maxHeartbeats 600000 in
private lemma numerator_fibre_two {k : Type} [Field k] [CharP k 2]
    (E : WeierstrassCurve (ZMod 2)) (ι : ZMod 2 →+* k) (a : ZMod 2) :
    (X - C (ι a)) ^ (2 - fibres E a) ∣ numTwo (E.map ι) := by
  let h := E.a₁ * a + E.a₃
  let f := a ^ 3 + E.a₂ * a ^ 2 + E.a₄ * a + E.a₆
  let H : k[X] := C (ι E.a₁) * X + C (ι E.a₃)
  let F : k[X] := X ^ 3 + C (ι E.a₂) * X ^ 2 + C (ι E.a₄) * X + C (ι E.a₆)
  let U : k[X] := 1 + H
  let V : k[X] := F + H
  have hH : H.eval (ι a) = ι h := by simp [H, h]
  have hF : F.eval (ι a) = ι f := by
    simp only [F, f, eval_add, eval_mul, eval_pow, eval_X, eval_C, map_add, map_mul, map_pow]
  have hU : U.eval (ι a) = 1 + ι h := by simp only [U, eval_add, eval_one, hH]
  have hV : V.eval (ι a) = ι f + ι h := by simp only [V, eval_add, hF, hH]
  have hy (y : ZMod 2) (he : y ^ 2 + h * y = f) : E.toAffine.Equation a y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    dsimp only [h, f] at he
    linear_combination he
  change (X - C (ι a)) ^ (2 - fibres E a) ∣
    U ^ 2 * F + U * V * H - V ^ 2 - (X ^ 2 + X + C (ι E.a₂)) * tailPoly 2
  refine dvd_sub ?_ (dvd_mul_of_dvd_right (fibre_tail E ι a) _)
  have hcases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hcases h with h0 | h1
  · have hpos := one_in_fibre E a (hy f (by rw [h0, zero_mul, add_zero, ZMod.pow_card]))
    have hd : X - C (ι a) ∣ U ^ 2 * F + U * V * H - V ^ 2 := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
      simp only [eval_sub, eval_add, eval_mul, eval_pow, hU, hF, hV, hH, h0, map_zero,
        add_zero, mul_zero, one_pow, one_mul, ← map_pow, ZMod.pow_card, sub_self]
    exact dvd_trans (pow_dvd_pow (X - C (ι a)) (show 2 - fibres E a ≤ 1 by omega))
      (by simpa only [pow_one] using hd)
  · rcases hcases f with f0 | f1
    · have hy0 := hy 0 (by simp [f0])
      have hy1 := hy 1 (by rw [h1, f0, one_pow, one_mul, CharTwo.add_self_eq_zero])
      have htwo := two_in_fibre E a hy0 hy1 zero_ne_one
      rw [Nat.sub_eq_zero_of_le htwo, pow_zero]
      exact one_dvd _
    · have hu : X - C (ι a) ∣ U := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hU, h1, map_one,
          CharTwo.add_self_eq_zero]
      have hv : X - C (ι a) ∣ V := by
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hV, h1, f1, map_one,
          CharTwo.add_self_eq_zero]
      refine dvd_trans (pow_dvd_pow (X - C (ι a)) (Nat.sub_le 2 (fibres E a))) ?_
      refine dvd_sub (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hu 2) _) ?_)
        (pow_dvd_pow_of_dvd hv 2)
      rw [sq]
      exact dvd_mul_of_dvd_left (mul_dvd_mul hu hv) _

-- For odd p, completing the square identifies the fibre with the square roots of q.
set_option maxHeartbeats 900000 in
private lemma numerator_fibre_odd {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (a : ZMod p) (hp2 : p ≠ 2) :
    (X - C (ι a)) ^ (2 - fibres E a) ∣ oddNum (E.map ι) p := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hdiv) hp.two_le)
  have h4 : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  let h := E.a₁ * a + E.a₃
  let f := a ^ 3 + E.a₂ * a ^ 2 + E.a₄ * a + E.a₆
  let q := h ^ 2 + 4 * f
  have hq : (quart (E.map ι)).eval (ι a) = ι q := by
    simp only [quart, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat,
      WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
      WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, q, h, f,
      map_add, map_mul, map_pow, map_ofNat]
    ring
  let y := fun r : ZMod p => (r - h) / 2
  have hy (r : ZMod p) (hr : r ^ 2 = q) : E.toAffine.Equation a (y r) := by
    have hlin : 2 * y r + h = r := by
      dsimp only [y]
      rw [mul_div_cancel₀ _ h2, sub_add_cancel]
    have hs : (2 * y r + h) ^ 2 = h ^ 2 + 4 * f := by rw [hlin]; exact hr
    rw [WeierstrassCurve.Affine.equation_iff]
    apply mul_left_cancel₀ h4
    dsimp only [h, f] at hs
    linear_combination hs
  unfold oddNum
  refine dvd_mul_of_dvd_right (dvd_sub ?_ (dvd_mul_of_dvd_right (fibre_tail E ι a) _)) _
  by_cases hzero : q = 0
  · have hpos := one_in_fibre E a (hy 0 (by simp [hzero]))
    have hd : X - C (ι a) ∣ quart (E.map ι) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, hq, hzero, map_zero]
    refine dvd_mul_of_dvd_left ?_ _
    exact dvd_trans (pow_dvd_pow (X - C (ι a)) (show 2 - fibres E a ≤ 1 by omega))
      (by simpa only [pow_one] using hd)
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hzero with hplus | hminus
  · obtain ⟨r, hr⟩ := (ZMod.euler_criterion p hzero).mpr hplus
    have hrs : r ^ 2 = q := by rw [sq]; exact hr.symm
    have hrr : y r ≠ y (-r) := by
      intro he
      have he' : r - h = -r - h := (div_left_inj' h2).mp he
      have hr0 : r = 0 :=
        (mul_eq_zero.mp (show (2 : ZMod p) * r = 0 by linear_combination he')).resolve_left h2
      exact hzero (by simp [← hrs, hr0])
    have htwo := two_in_fibre E a (hy r hrs) (hy (-r) (by rw [neg_sq, hrs])) hrr
    rw [Nat.sub_eq_zero_of_le htwo, pow_zero]
    exact one_dvd _
  · have hmod := hp.odd_of_ne_two hp2
    have hhalf : (p - 1) / 2 = p / 2 := by
      have := Nat.odd_iff.mp hmod
      omega
    have hd : X - C (ι a) ∣ 1 + quart (E.map ι) ^ ((p - 1) / 2) := by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_add, eval_one, eval_pow,
        hq, hhalf, ← map_pow, hminus, map_neg, map_one, add_neg_cancel]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd_of_le hd (Nat.sub_le _ _)) _

lemma numerator_fibre {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (a : ZMod p) :
    (X - C (ι a)) ^ (2 - fibres E a) ∣ numerator (E.map ι) p := by
  by_cases h : p = 2
  · subst p
    rw [numerator, if_pos rfl]
    exact numerator_fibre_two E ι a
  · rw [numerator, if_neg h]
    exact numerator_fibre_odd E ι a h


private lemma sub_absc_cleared {k : Type} [Field k] (W : WeierstrassCurve k)
    {x y z t : k} (h : W.toAffine.Nonsingular x y)
    (h' : W.toAffine.Nonsingular z t) (hx : z ≠ x) :
    absc (W := W) (.some z t h' - .some x y h) * (z - x)^2 =
      (t + y + W.a₁*x + W.a₃)^2 + W.a₁*(z - x)*(t + y + W.a₁*x + W.a₃) -
        (z + x + W.a₂)*(z - x)^2 := by
  rw [sub_eq_add_neg, Affine.Point.neg_some, Affine.Point.add_of_X_ne hx,
    absc_some, Affine.addX, Affine.slope_of_X_ne hx, Affine.negY]
  have hd : z - x ≠ 0 := sub_ne_zero.mpr hx
  field_simp
  ring

private lemma eval_quart_square {k : Type} [Field k] (W : WeierstrassCurve k)
    {x y : k} (h : W.toAffine.Nonsingular x y) :
    (quart W).eval x = (2*y + W.a₁*x + W.a₃)^2 := by
  have he : y^2 + W.a₁*x*y + W.a₃*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ :=
    (Affine.equation_iff x y).mp h.1
  simp only [quart, eval_add, eval_mul, eval_ofNat, eval_C, eval_pow, eval_X,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination -4 * he

private lemma odd_frob_square {p : ℕ} (hp : p % 2 = 1)
    {k : Type} [Field k] (z : k) :
    z^2 * (1 + (z^2)^((p-1)/2))^2 = (z^p + z)^2 := by
  have hn : 2*((p-1)/2) + 1 = p := by omega
  rw [← mul_pow, mul_add, mul_one, ← pow_mul, ← pow_succ', hn, add_comm z]

private lemma eval_odd_numerator {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (W : WeierstrassCurve k) {x y : k} (h : W.toAffine.Nonsingular x y)
    (h₁ : W.a₁^p = W.a₁) (h₃ : W.a₃^p = W.a₃) (hp : p ≠ 2) :
    (oddNum W p).eval x =
      (y^p + y + W.a₁*x + W.a₃)^2 + W.a₁*(x^p - x)*(y^p + y + W.a₁*x + W.a₃) -
        (x^p + x + W.a₂)*(x^p - x)^2 := by
  have hprime : p.Prime := Fact.out
  have htwo : (2 : k) ≠ 0 := by
    intro hz
    apply hp
    apply (Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp
    exact (CharP.cast_eq_zero_iff k p 2).mp (by simpa only [Nat.cast_two] using hz)
  have hfour : (4 : k) ≠ 0 := by
    rw [show (4 : k) = 2*2 by ring]
    exact mul_ne_zero htwo htwo
  have ht : (2 : k)^p = 2 := by
    simpa only [one_add_one_eq_two, one_pow] using add_pow_char (1 : k) 1 p
  have hf : (2*y + W.a₁*x + W.a₃)^p = 2*y^p + W.a₁*x^p + W.a₃ := by
    rw [add_pow_char _ _ p, add_pow_char _ _ p, mul_pow, mul_pow, ht, h₁, h₃]
  simp only [oddNum, tailPoly, eval_mul, eval_sub, eval_add, eval_C, eval_one,
    eval_pow, eval_ofNat, eval_X]
  rw [eval_quart_square W h, odd_frob_square (hprime.eq_two_or_odd.resolve_left hp), hf,
    WeierstrassCurve.b₂]
  apply mul_left_cancel₀ hfour
  rw [← mul_assoc, mul_inv_cancel₀ hfour, one_mul]
  ring

private lemma char_two_norm {k : Type} [Field k] [CharP k 2] (y b f : k)
    (he : y^2 + b*y = f) :
    (1+b)^2*f + (1+b)*(f+b)*b - (f+b)^2 =
      (y^2+y+b)^2 + (1+b)*b*(y^2+y+b) := by
  have ht : (2 : k) = 0 := CharTwo.two_eq_zero
  have hn : y^2+y+b = (1+b)*y + (f+b) := by
    rw [← he]
    linear_combination -(b*y) * ht
  rw [hn, ← he]
  linear_combination -((y^2 + b*y + b) * ((1+b)*y + (y^2 + b*y + b))) * ht

private lemma eval_two_numerator {k : Type} [Field k] [CharP k 2]
    (W : WeierstrassCurve k) {x y : k} (h : W.toAffine.Nonsingular x y)
    (h₁ : W.a₁^2 = W.a₁) (h₃ : W.a₃^2 = W.a₃) :
    (numTwo W).eval x =
      (y^2 + y + W.a₁*x + W.a₃)^2 + W.a₁*(x^2 - x)*(y^2 + y + W.a₁*x + W.a₃) -
        (x^2 + x + W.a₂)*(x^2 - x)^2 := by
  have he : y^2 + (W.a₁*x + W.a₃)*y = x^3 + W.a₂*x^2 + W.a₄*x + W.a₆ := by
    rw [add_mul, ← add_assoc]
    exact (Affine.equation_iff x y).mp h.1
  have hu : (1 + (W.a₁*x + W.a₃)) * (W.a₁*x + W.a₃) = W.a₁*(x^2 - x) := by
    rw [add_mul, one_mul, ← sq (W.a₁*x + W.a₃), add_pow_char _ _ 2, mul_pow,
      h₁, h₃, CharTwo.sub_eq_add]
    have ht : (2 : k) = 0 := CharTwo.two_eq_zero
    linear_combination W.a₃ * ht
  simp only [numTwo, tailPoly, eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X, eval_one]
  rw [char_two_norm _ _ _ he, hu]
  ring

lemma numerator_eval {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) {x y : k}
    (h : (E.map ι).toAffine.Nonsingular x y)
    (h' : (E.map ι).toAffine.Nonsingular (x^p) (y^p)) (hx : x^p ≠ x) :
    (numerator (E.map ι) p).eval x =
      absc (W := E.map ι) (.some (x^p) (y^p) h' - .some x y h) * (x^p - x)^2 := by
  have ha (a : ZMod p) : (ι a)^p = ι a := by rw [← map_pow, ZMod.pow_card]
  rw [sub_absc_cleared _ h h' hx, numerator]
  by_cases hp : p = 2
  · subst p
    rw [if_pos rfl]
    exact eval_two_numerator (E.map ι) h (ha E.a₁) (ha E.a₃)
  · rw [if_neg hp]
    exact eval_odd_numerator (E.map ι) h (ha E.a₁) (ha E.a₃) hp

def missingPoly {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) : k[X] :=
  ∏ a : ZMod p, (X - C (ι a)) ^ (2 - fibres E a)

lemma count_factor {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k)
    (hd : E.Δ ≠ 0) (b : k) [Fintype E.toAffine.Point]
    (u : E.toAffine.Point → k) (hu : Function.Injective u)
    (hn : ∀ T, (u T) ^ p ≠ u T)
    (hr : ∀ T, (numerator (E.map ι) p).eval (u T) = b * ((u T)^p - u T)^2) :
    numerator (E.map ι) p - C b * tailPoly p =
      missingPoly E ι * ∏ T, (X - C (u T)) := by
  classical
  have hdeg := numerator_degree E ι b
  let P := numerator (E.map ι) p - C b * tailPoly p
  let L := ∏ T, (X - C (u T))
  have hfix (a : ZMod p) : (ι a)^p = ι a := by rw [← map_pow, ZMod.pow_card]
  have hmiss : missingPoly E ι ∣ P := by
    unfold missingPoly
    refine Fintype.prod_dvd_of_coprime (fun _ _ h => (pairwise_coprime_X_sub_C ι.injective h).pow) ?_
    intro a
    have ha : (X - C (ι a)) ∣ (X^p-X) :=
      dvd_iff_isRoot.mpr (by simp [IsRoot, hfix])
    have ha' : (X - C (ι a)) ^ (2 - fibres E a) ∣ tailPoly p :=
      pow_dvd_pow_of_dvd_of_le ha (Nat.sub_le _ _)
    exact dvd_sub (numerator_fibre E ι a) (dvd_mul_of_dvd_right ha' _)
  have hL : L ∣ P := by
    apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hu)
    intro T
    exact dvd_iff_isRoot.mpr (by simp [IsRoot, P, tailPoly, hr])
  have hc : IsCoprime (missingPoly E ι) L := by
    apply IsCoprime.prod_left
    intro a _
    apply IsCoprime.prod_right
    intro T _
    have h : ι a ≠ u T := fun he => hn T (by rw [← he, hfix])
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr h).isUnit).pow_left
  have hmo (a : ZMod p) : ((X - C (ι a)) ^ (2 - fibres E a)).Monic :=
    (monic_X_sub_C _).pow _
  have hm : (missingPoly E ι).Monic := monic_prod_of_monic _ _ (fun a _ => hmo a)
  have hl : L.Monic := monic_prod_X_sub_C u _
  refine eq_of_monic_of_dvd_of_natDegree_le (hm.mul hl) hdeg.1 (hc.mul_dvd hmiss hL) ?_
  rw [hdeg.2, natDegree_mul hm.ne_zero hl.ne_zero]
  obtain ⟨hbound,hsize⟩ := fibres_card E hd
  have hsum : (∑ a : ZMod p, (2 - fibres E a)) + (∑ a : ZMod p, fibres E a) = 2*p := by
    rw [← Finset.sum_add_distrib]
    simp [Nat.sub_add_cancel (hbound _), ZMod.card, mul_comm]
  have hdm : (missingPoly E ι).natDegree = ∑ a : ZMod p, (2 - fibres E a) := by
    unfold missingPoly
    rw [natDegree_prod_of_monic _ _ (fun a _ => hmo a)]
    simp [natDegree_pow]
  have hdl : L.natDegree = Nat.card E.toAffine.Point := by
    unfold L
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C (u a))]
    simp [Nat.card_eq_fintype_card]
  change 2*p+1 ≤ _ + L.natDegree
  rw [hdm, hdl, hsize]
  omega

lemma absc_eq {k : Type} [Field k] {W : WeierstrassCurve k} {P Q : W.toAffine.Point}
    (hp : P ≠ 0) (hq : Q ≠ 0) : absc P = absc Q ↔ P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some a b h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some c d h' => exact Affine.Point.X_eq_iff

lemma absc_nofix {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {W : WeierstrassCurve k} (F : W.toAffine.Point →+ W.toAffine.Point)
    (hf : ∀ (x y : k) (h : W.toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h')
    (Q : W.toAffine.Point) (hne : F (F Q) ≠ Q) :
    Q ≠ 0 ∧ (absc Q)^p ≠ absc Q := by
  have hn : Q ≠ 0 := fun h => hne (by rw [h, map_zero, map_zero])
  have hfn : F Q ≠ 0 := by
    intro h
    cases Q with
    | zero => exact hn rfl
    | some x y hq =>
      obtain ⟨_,h'⟩ := hf _ _ hq
      rw [h'] at h
      contradiction
  have hx : absc (F Q) = (absc Q)^p := by
    cases Q with
    | zero => exact (hn rfl).elim
    | some x y hq =>
      obtain ⟨_,h'⟩ := hf _ _ hq
      rw [h']; rfl
  refine ⟨hn, fun h => hne ?_⟩
  rcases (absc_eq hfn hn).mp (hx.trans h) with he|he
  · rw [he, he]
  · rw [he, map_neg, he, neg_neg]

lemma translated {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (hd : E.Δ ≠ 0)
    [Fintype E.toAffine.Point]
    (j : E.toAffine.Point →+ (E.map ι).toAffine.Point)
    (F : (E.map ι).toAffine.Point →+ (E.map ι).toAffine.Point)
    (hj : Function.Injective j)
    (hf : ∀ (x y : k) (h : (E.map ι).toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h')
    (hfj : ∀ T, F (j T) = j T)
    (Q : (E.map ι).toAffine.Point) (hne : F (F Q) ≠ Q)
    (hopp : F Q - Q ≠ -(F Q - Q)) :
    numerator (E.map ι) p - C (absc (F Q - Q)) * tailPoly p =
      missingPoly E ι * ∏ T, (X - C (absc (Q + j T))) := by
  have hprop (T : E.toAffine.Point) :
      Q + j T ≠ 0 ∧ (absc (Q + j T))^p ≠ absc (Q + j T) :=
    absc_nofix F hf _ (by rw [map_add, hfj, map_add, hfj]; exact fun h => hne (add_right_cancel h))
  apply count_factor E ι hd _ (fun T => absc (Q + j T)) _ (fun T => (hprop T).2)
  · intro T
    have he : F (Q+j T) - (Q+j T) = F Q - Q := by rw [map_add, hfj]; abel
    rw [← he]
    have ht := hprop T
    generalize Q+j T = R at ht ⊢
    cases R with
    | zero => exact (ht.1 rfl).elim
    | some x y h =>
      obtain ⟨h', hh⟩ := hf x y h
      rw [hh]
      exact numerator_eval E ι h h' ht.2
  · intro T S h
    rcases (absc_eq (hprop T).1 (hprop S).1).mp h with he|he
    · exact hj (add_left_cancel he)
    · exfalso
      apply hopp
      have eq (U : E.toAffine.Point) : F (Q+j U) - (Q+j U) = F Q - Q := by rw [map_add, hfj]; abel
      calc
        _ = F (Q+j T) - (Q+j T) := (eq T).symm
        _ = -(F (Q+j S) - (Q+j S)) := by rw [he, map_neg]; abel
        _ = _ := by rw [eq S]

lemma absc_rational_ne {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {W : WeierstrassCurve k} (F : W.toAffine.Point →+ W.toAffine.Point)
    (hf : ∀ (x y : k) (h : W.toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h')
    {P Q : W.toAffine.Point} (hp : P ≠ 0) (hfp : F P = P)
    (hne : F (F Q) ≠ Q) : absc P ≠ absc Q := by
  have hn := absc_nofix F hf Q hne
  intro heq
  rcases (absc_eq hp hn.1).mp heq with h|h
  · rw [h] at hfp
    exact hne (by rw [hfp, hfp])
  · rw [h,map_neg,neg_inj] at hfp
    exact hne (by rw [hfp, hfp])

private def secantPairPoly {k : Type} [Field k] (W : WeierstrassCurve k) (x t z : k) : k :=
  z ^ 2 * (x - t) ^ 2 -
    z * (2 * (x + t) * x * t + W.b₂ * x * t + W.b₄ * (x + t) + W.b₆) +
    (x * t) ^ 2 - W.b₄ * x * t - W.b₆ * (x + t) - W.b₈

private lemma secantPair_expand {k : Type} [Field k] (x t z a b l m s p : k)
    (hs : (l + m) * (x - t) = s) (hp : l * m * (x - t) = p) :
    (z - (l ^ 2 + a * l - b - x - t)) * (z - (m ^ 2 + a * m - b - x - t)) *
      (t - x) ^ 2 =
    (z + b + x + t) ^ 2 * (x - t) ^ 2 -
      (z + b + x + t) * (s ^ 2 - 2 * p * (x - t) + a * s * (x - t)) +
      p ^ 2 + a * s * p + a ^ 2 * (x - t) * p := by
  rw [← hs, ← hp]
  ring

set_option maxHeartbeats 600000 in
private lemma secantPair_eval {k : Type} [Field k] {W : WeierstrassCurve k}
    (Q T : W.toAffine.Point) (z : k) (hQ : Q ≠ 0) (hT : T ≠ 0)
    (hTQ : absc T ≠ absc Q) :
    (z - absc (Q + T)) * (z - absc (Q - T)) * (absc T - absc Q) ^ 2 =
      secantPairPoly W (absc Q) (absc T) z := by
  cases Q with
  | zero => exact (hQ rfl).elim
  | some x y h =>
    cases T with
    | zero => exact (hT rfl).elim
    | some t u j =>
      have hxt : x ≠ t := Ne.symm hTQ
      have hd : x - t ≠ 0 := sub_ne_zero.mpr hxt
      have he := h.left
      have hf := j.left
      rw [WeierstrassCurve.Affine.equation_iff'] at he hf
      let l := W.toAffine.slope x t y u
      let m := W.toAffine.slope x t y (W.toAffine.negY t u)
      have hl : l * (x - t) = y - u := by
        dsimp only [l]
        rw [WeierstrassCurve.Affine.slope_of_X_ne hxt, div_mul_cancel₀ _ hd]
      have hm : m * (x - t) = y - (-u - W.a₁ * t - W.a₃) := by
        dsimp only [m]
        rw [WeierstrassCurve.Affine.slope_of_X_ne hxt]
        exact div_mul_cancel₀ (y - W.toAffine.negY t u) hd
      have hs : (l + m) * (x - t) = 2 * y + W.a₁ * t + W.a₃ := by
        rw [add_mul, hl, hm]
        ring
      have hp : l * m * (x - t) =
          x ^ 2 + x * t + t ^ 2 + W.a₂ * (x + t) + W.a₄ - W.a₁ * y := by
        apply mul_right_cancel₀ hd
        rw [show l * m * (x - t) * (x - t) = l * (x - t) * (m * (x - t)) by ring, hl, hm]
        linear_combination he - hf
      rw [sub_eq_add_neg (WeierstrassCurve.Affine.Point.some x y h)
        (WeierstrassCurve.Affine.Point.some t u j), WeierstrassCurve.Affine.Point.neg_some j]
      simp only [WeierstrassCurve.Affine.Point.add_of_X_ne hxt, absc_some]
      change (z - (l ^ 2 + W.a₁ * l - W.a₂ - x - t)) *
        (z - (m ^ 2 + W.a₁ * m - W.a₂ - x - t)) * (t - x) ^ 2 =
          secantPairPoly W x t z
      rw [secantPair_expand x t z W.a₁ W.a₂ l m _ _ hs hp]
      unfold secantPairPoly WeierstrassCurve.b₂ WeierstrassCurve.b₄
        WeierstrassCurve.b₆ WeierstrassCurve.b₈
      linear_combination -(4 * (z + W.a₂ + x + t) + W.a₁ ^ 2) * he

/-- Symmetry of the two secant factors after clearing the squared differences. -/
lemma biquadratic {k : Type} [Field k] {W : WeierstrassCurve k}
    (P Q T : W.toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0) (hT : T ≠ 0)
    (hPQ : absc P ≠ absc Q) (hTQ : absc T ≠ absc Q) :
    (absc P - absc (Q + T)) * (absc P - absc (Q - T)) * (absc T - absc Q) ^ 2 =
      (absc P - absc Q) ^ 2 * (absc T - absc (Q + P)) * (absc T - absc (Q - P)) := by
  rw [secantPair_eval Q T (absc P) hQ hT hTQ]
  calc
    _ = secantPairPoly W (absc Q) (absc P) (absc T) := by unfold secantPairPoly; ring
    _ = _ := by
      rw [← secantPair_eval Q P (absc T) hQ hP hPQ]
      ring

def gap {k H : Type} [Field k] [AddCommGroup H] [Fintype H] {W : WeierstrassCurve k}
    (j : H →+ W.toAffine.Point) (x : k) : k :=
  ∏ T : H, if T = 0 then 1 else (absc (j T) - x)

lemma gap_ne {k H : Type} [Field k] [AddCommGroup H] [Fintype H] {W : WeierstrassCurve k}
    (j : H →+ W.toAffine.Point) (x : k) (h : ∀ T, T ≠ 0 → absc (j T) ≠ x) :
    gap j x ≠ 0 := by
  unfold gap
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro T _
  by_cases hT : T = 0
  · rw [if_pos hT]
    exact one_ne_zero
  · rw [if_neg hT]
    exact sub_ne_zero.mpr (h T hT)

lemma paired {k H : Type} [Field k] [AddCommGroup H] [Fintype H] {W : WeierstrassCurve k}
    (j : H →+ W.toAffine.Point) (hj : Function.Injective j) (P Q : W.toAffine.Point)
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hPQ : absc P ≠ absc Q)
    (hTQ : ∀ T, T ≠ 0 → absc (j T) ≠ absc Q) :
    (∏ T, (absc P - absc (Q + j T))) ^ 2 * gap j (absc Q) ^ 2 =
      ((absc P - absc Q) ^ 2) ^ (Nat.card H) *
        gap j (absc (Q + P)) * gap j (absc (Q - P)) := by
  have hneg : (∏ T : H, (absc P - absc (Q - j T))) =
      ∏ T : H, (absc P - absc (Q + j T)) := by
    refine Fintype.prod_equiv (Equiv.neg H) _ _ ?_
    intro T
    rw [Equiv.neg_apply, map_neg, sub_eq_add_neg Q (j T)]
  let g (x : k) (T : H) := if T = 0 then 1 else (absc (j T) - x)
  have hprod :
      (∏ T : H, (absc P - absc (Q + j T)) * (absc P - absc (Q - j T)) *
        (g (absc Q) T * g (absc Q) T)) =
      ∏ T : H, (absc P - absc Q) ^ 2 * g (absc (Q + P)) T * g (absc (Q - P)) T := by
    refine Finset.prod_congr rfl ?_
    intro T _
    by_cases hT : T = 0
    · subst T
      simp [g, pow_two]
    · have hjT : j T ≠ 0 := fun he => hT (hj (he.trans (map_zero j).symm))
      simpa only [g, if_neg hT, pow_two] using
        biquadratic P Q (j T) hP hQ hjT hPQ (hTQ T hT)
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hneg] at hprod
  simpa only [gap, g, pow_two, Nat.card_eq_fintype_card] using hprod

/-- Evaluate the factorisation at another three-torsion point and multiply the
contributions of opposite translates. -/
lemma transform_pair {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (hd : E.Δ ≠ 0)
    [Fintype E.toAffine.Point]
    (j : E.toAffine.Point →+ (E.map ι).toAffine.Point)
    (F : (E.map ι).toAffine.Point →+ (E.map ι).toAffine.Point)
    (hj : Function.Injective j)
    (hf : ∀ (x y : k) (h : (E.map ι).toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h')
    (hfj : ∀ T, F (j T) = j T)
    (P Q : (E.map ι).toAffine.Point) (hP : F (F P) ≠ P) (hQ : F (F Q) ≠ Q)
    (hopp : F Q - Q ≠ -(F Q - Q)) (hpq : absc P ≠ absc Q) :
    (absc (F P-P)-absc (F Q-Q))^2 * gap j (absc Q)^2 =
      ((missingPoly E ι).eval (absc P) / ((absc P)^p - absc P)^2)^2 *
        ((absc P-absc Q)^2)^(Nat.card E.toAffine.Point) *
        gap j (absc (Q+P)) * gap j (absc (Q-P)) := by
  have hp := absc_nofix F hf P hP
  have hq := absc_nofix F hf Q hQ
  have evalP : (numerator (E.map ι) p).eval (absc P) =
      absc (F P-P) * ((absc P)^p - absc P)^2 := by
    cases P with
    | zero => exact (hp.1 rfl).elim
    | some x y h =>
      obtain ⟨h',he⟩ := hf x y h
      rw [he]; exact numerator_eval E ι h h' hp.2
  have he := congrArg (Polynomial.eval (absc P)) (translated E ι hd j F hj hf hfj Q hQ hopp)
  simp only [eval_sub, eval_mul, eval_C, tailPoly, eval_pow, eval_X, evalP, eval_prod] at he
  have hdiff : absc (F P-P) - absc (F Q-Q) =
      ((missingPoly E ι).eval (absc P) / ((absc P)^p - absc P)^2) *
        ∏ T, (absc P - absc (Q + j T)) := by
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hp.2)), sub_mul]
    exact he
  have hg (T : E.toAffine.Point) (hT : T ≠ 0) : absc (j T) ≠ absc Q :=
    absc_rational_ne F hf (fun h => hT (hj (h.trans (map_zero j).symm))) (hfj T) hQ
  rw [hdiff, mul_pow, mul_assoc, paired j hj P Q hp.1 hq.1 hpq hg]
  ring

private lemma line_injective {k : Type} [Field k] {W : WeierstrassCurve k}
    (e : V →+ W.toAffine.Point) (he : Function.Injective e) :
    Function.Injective (fun i => absc (e (vec i))) := by
  have hn (i) : e (vec i) ≠ 0 := fun h => vec_ne i (he (h.trans e.map_zero.symm))
  intro i j h
  rcases (absc_eq (hn i) (hn j)).mp h with h|h
  · exact distinct i j (Or.inl (he h))
  · rw [← map_neg] at h
    exact distinct i j (Or.inr (he h))

private lemma matrix_degree {k : Type} [Field k] {W : WeierstrassCurve k}
    (h3 : (3 : k) ≠ 0) (e : V →+ W.toAffine.Point) (he : Function.Injective e)
    (ht : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q)
    (L : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hinj : Function.Injective L.mulVec)
    (e' : V →+ W.toAffine.Point) (he' : ∀ v, e' v = e (L.mulVec v))
    (N : ℕ) (hn : ¬ 3 ∣ N)
    (hpow : let x := fun i => absc (e (vec i))
            let y := fun i => absc (e' (vec i))
            (A y / B y)^2 = ((A x / B x)^2)^N) :
    L.det = (N : ZMod 3) := by
  let x := fun i => absc (e (vec i))
  let y := fun i => absc (e' (vec i))
  have hx : Function.Injective x := line_injective e he
  have hy : Function.Injective y :=
    line_injective e' (fun v w h => hinj (he (by rw [← he', ← he', h])))
  have hr : A x ^ 2 + A x * B x + B x ^ 2 = 0 := by
    apply cross_relation W h3 x hx
    intro i
    have ht' := (ht (e (vec i))).mpr ⟨vec i, rfl⟩
    have hn' : e (vec i) ≠ 0 := fun h => vec_ne i (he (h.trans e.map_zero.symm))
    dsimp only [x]
    generalize e (vec i) = Q at ht' hn' ⊢
    cases Q with
    | zero => exact (hn' rfl).elim
    | some a b h => exact torsion_quartic a b h ht'
  have him (i : Fin 4) (a b : ZMod 3) (hm : L.mulVec (vec i) = ![a,b]) :
      y i = x (idx a b) := by
    have hne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      rw [h.1, h.2, show (![0,0] : V) = 0 by decide] at hm
      exact vec_ne i (hinj (hm.trans (Matrix.mulVec_zero _).symm))
    dsimp only [y, x]
    rw [he', hm]
    rcases representative a b hne with hv|hv
    · rw [hv]
    · rw [hv, map_neg, absc_neg]
  have hd : L.det ≠ 0 := by
    rwa [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hinj
  rw [Matrix.det_fin_two] at hd ⊢
  apply cubic_degree h3 x y hx hy hr N hn hpow
  refine image_products x y _ _ _ _ hd ?_ hr
  refine ⟨him 0 _ _ ?_, him 1 _ _ ?_, him 2 _ _ ?_, him 3 _ _ ?_⟩
  all_goals
    ext i
    fin_cases i <;> simp [vec, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- The two products of differences acquire exactly the same auxiliary factors. -/
lemma cancel_aux {k : Type} [Field k] (x y g b : Fin 4 → k)
    (hx : Function.Injective x) (hy : Function.Injective y) (hg : ∀ i, g i ≠ 0)
    (n : ℕ)
    (h01 : (y 0-y 1)^2 * (g 1)^2 = b 0 * ((x 0-x 1)^2)^n * g 2 * g 3)
    (h32 : (y 3-y 2)^2 * (g 2)^2 = b 3 * ((x 3-x 2)^2)^n * g 0 * g 1)
    (h02 : (y 0-y 2)^2 * (g 2)^2 = b 0 * ((x 0-x 2)^2)^n * g 3 * g 1)
    (h31 : (y 3-y 1)^2 * (g 1)^2 = b 3 * ((x 3-x 1)^2)^n * g 0 * g 2) :
    (A y / B y)^2 = ((A x / B x)^2)^n := by
  have hbx : B x ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hx.ne (by decide : (0 : Fin 4) ≠ 2)))
      (sub_ne_zero.mpr (hx.ne (by decide : (3 : Fin 4) ≠ 1)))
  have hby : B y ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (hy.ne (by decide : (0 : Fin 4) ≠ 2)))
      (sub_ne_zero.mpr (hy.ne (by decide : (3 : Fin 4) ≠ 1)))
  rw [div_pow, div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ hby) (pow_ne_zero _ (pow_ne_zero _ hbx))]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (hg 1)) (pow_ne_zero 2 (hg 2)))
  unfold A B
  simp only [mul_pow]
  rw [show (y 2-y 3)^2 = (y 3-y 2)^2 by ring,
      show (x 2-x 3)^2 = (x 3-x 2)^2 by ring]
  have hA := congrArg₂ (· * ·) h01 h32
  have hB := congrArg₂ (· * ·) h02 h31
  linear_combination ((x 0-x 2)^2)^n * ((x 3-x 1)^2)^n * hA -
    ((x 0-x 1)^2)^n * ((x 3-x 2)^2)^n * hB

set_option maxHeartbeats 1200000 in
/-- The cross-ratio changes by a power equal to the number of rational points. -/
private lemma norm_action {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (E : WeierstrassCurve (ZMod p)) (ι : ZMod p →+* k) (hd : E.Δ ≠ 0)
    [Fintype E.toAffine.Point]
    (j : E.toAffine.Point →+ (E.map ι).toAffine.Point)
    (F : (E.map ι).toAffine.Point →+ (E.map ι).toAffine.Point)
    (hj : Function.Injective j)
    (hf : ∀ (x y : k) (h : (E.map ι).toAffine.Nonsingular x y),
        ∃ h', F (.some x y h) = .some (x ^ p) (y ^ p) h')
    (hfj : ∀ T, F (j T) = j T)
    (e : V →+ (E.map ι).toAffine.Point) (he : Function.Injective e)
    (e' : V →+ (E.map ι).toAffine.Point) (he' : Function.Injective e')
    (hdiff : ∀ v, F (e v) - e v = e' v)
    (hfree : ∀ i, F (F (e (vec i))) ≠ e (vec i)) :
    let x := fun i => absc (e (vec i))
    let y := fun i => absc (e' (vec i))
    (A y / B y)^2 = ((A x / B x)^2)^(Nat.card E.toAffine.Point) := by
  let x := fun i => absc (e (vec i))
  let y := fun i => absc (e' (vec i))
  let g := fun i => gap j (x i)
  let b := fun i => ((missingPoly E ι).eval (x i) / ((x i)^p - x i)^2)^2
  have hx : Function.Injective x := line_injective e he
  have hy : Function.Injective y := line_injective e' he'
  have hg (i) : g i ≠ 0 := by
    refine gap_ne j (x i) (fun T hT => ?_)
    exact absc_rational_ne F hf (fun h => hT (hj (h.trans (map_zero j).symm))) (hfj T) (hfree i)
  have hpair (a c : Fin 4) (hne : a ≠ c) :
      (y a-y c)^2 * (g c)^2 = b a * ((x a-x c)^2)^(Nat.card E.toAffine.Point) *
          gap j (absc (e (vec c + vec a))) * gap j (absc (e (vec c - vec a))) := by
    have hop : F (e (vec c)) - e (vec c) ≠ -(F (e (vec c)) - e (vec c)) := by
      rw [hdiff, ← e'.map_neg]
      exact fun h => (by decide : ∀ i, vec i ≠ -vec i) c (he' h)
    have h := transform_pair E ι hd j F hj hf hfj _ _ (hfree a) (hfree c) hop (hx.ne hne)
    rw [hdiff, hdiff, ← e.map_add, ← e.map_sub] at h
    exact h
  apply cancel_aux x y g b hx hy hg
  · have h := hpair 0 1 (by decide)
    rw [show vec 1 + vec 0 = vec 2 by decide, show vec 1 - vec 0 = -vec 3 by decide,
      map_neg, absc_neg] at h
    exact h
  · have h := hpair 3 2 (by decide)
    rw [show vec 2 + vec 3 = -vec 0 by decide, show vec 2 - vec 3 = -vec 1 by decide,
      map_neg, map_neg, absc_neg, absc_neg] at h
    exact h
  · have h := hpair 0 2 (by decide)
    rw [show vec 2 + vec 0 = -vec 3 by decide, show vec 2 - vec 0 = vec 1 by decide,
      map_neg, absc_neg] at h
    exact h
  · have h := hpair 3 1 (by decide)
    rw [show vec 1 + vec 3 = vec 0 by decide, show vec 1 - vec 3 = -vec 2 by decide,
      map_neg, absc_neg] at h
    exact h

set_option maxHeartbeats 1600000 in
private lemma inert_trace {p : ℕ} [Fact p.Prime] (hp2 : p % 3 = 2)
    (E : WeierstrassCurve (ZMod p)) (hd : E.Δ ≠ 0) (hn : ¬ 3 ∣ Nat.card E.toAffine.Point)
    (k : Type) [Field k] [CharP k p] (ι : ZMod p →+* k)
    (e : V →+ (E.map ι).toAffine.Point)
    (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (he : Function.Injective e)
    (ht : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q)
    (hf : ∀ v x y h, e v = .some x y h →
      ∃ h', e (M.1.mulVec v) = .some (x ^ p) (y ^ p) h') :
    M.1.trace = (((p : ℤ) + 1 - (Nat.card E.toAffine.Point : ℤ)) : ZMod 3) := by
  have hp : p.Prime := Fact.out
  have hp3 : p ≠ 3 := by omega
  have h3 : (3 : k) ≠ 0 := by
    have h : ¬ p ∣ 3 := fun hd' =>
      hp3 (((Nat.dvd_prime Nat.prime_three).mp hd').resolve_left hp.ne_one)
    simpa using (show (↑(3 : ℕ) : k) ≠ 0 from mt (CharP.cast_eq_zero_iff k p 3).mp h)
  have hpz : (p : ZMod 3) = -1 := by
    have heq : (p : ZMod 3) = ((p % 3 : ℕ) : ZMod 3) := by
      rw [← Nat.div_add_mod p 3]; push_cast; simp [show (3 : ZMod 3) = 0 by decide]
    rw [heq, hp2]
    decide
  have hM := det_frob p hp hp3 k (E.map ι) e M he (map_add e) ht hf
  rw [hpz] at hM
  obtain ⟨j,F,hj,hφ,hfj,hfix⟩ := rational_frob E ι
  have hFp (v : V) : F (e v) = e (M.1.mulVec v) := by
    cases hv : e v with
    | zero =>
      have hv0 : v = 0 := he (hv.trans e.map_zero.symm)
      rw [hv0, Matrix.mulVec_zero, e.map_zero]
      exact F.map_zero
    | some x y h =>
      obtain ⟨_, h1⟩ := hf _ _ _ _ hv
      obtain ⟨_, h2⟩ := hφ _ _ h
      exact h2.trans h1.symm
  obtain ⟨hm,hplus,htr⟩ := matrices E (E.map ι) j F hj hfix hn e he M.1 hM hFp
  let e' : V →+ (E.map ι).toAffine.Point := F.comp e - e
  have heq (v) : e' v = e ((M.1 - 1).mulVec v) := by
    change F (e v) - e v = _
    rw [hFp, Matrix.sub_mulVec, Matrix.one_mulVec, map_sub]
  have hinj : Function.Injective e' := fun v w h => hm (he (by rw [← heq, ← heq, h]))
  have hfree (i : Fin 4) : F (F (e (vec i))) ≠ e (vec i) := by
    intro h
    rw [hFp, hFp] at h
    have hh := he h
    apply vec_ne i
    apply hm
    apply hplus
    simp only [Matrix.mulVec_zero, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec,
      Matrix.mulVec_sub, hh]
    abel
  letI : Finite E.toAffine.Point := Nat.finite_of_card_ne_zero (fun h => hn (h.symm ▸ dvd_zero 3))
  letI : Fintype E.toAffine.Point := Fintype.ofFinite _
  have hpow := norm_action E ι hd j F hj hφ hfj e he e' hinj (fun _ => rfl) hfree
  have hdg := matrix_degree h3 e he ht (M.1-1) hm e' heq _ hn hpow
  rw [htr] at hdg
  push_cast
  rw [hpz, neg_add_cancel, zero_sub, ← hdg, neg_neg]

end HWTrace
end

lemma determinant : DeterminantLaw := by
  intro p hp hp3 E _ k _ ι e M he ha ht hf
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP k p := (RingHom.charP_iff_charP ι p).mp (ZMod.charP p)
  exact HWDet.det_frob p hp hp3 k (E.map ι) e M he ha ht hf

private lemma inert : InertLaw := by
  intro p hp hp2 E hd hn k _ ι e M he ha ht hf
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP k p := (RingHom.charP_iff_charP ι p).mp (ZMod.charP p)
  let e₀ : (Fin 2 → ZMod 3) →+ (E.map ι).toAffine.Point :=
    { toFun := e
      map_zero' := by
        have h := ha 0 0
        rw [add_zero] at h
        exact (add_left_cancel (show e 0 + e 0 = e 0 + 0 by rw [← h, add_zero]))
      map_add' := ha }
  exact HWTrace.inert_trace hp2 E hd hn k ι e₀ M he ht hf

theorem point_count : TraceLaw := trace determinant inert

end ResidueFieldTrace


namespace Residual
open Polynomial
open scoped Classical

-- Recover the symmetric coefficients by evaluating at four rational arguments.
-- The pairing of the first two roots with the last two gives a root of the resolvent.
set_option maxHeartbeats 1600000 in
private lemma rs_cubic_resolvent {K : Type} [Field K] [CharZero K] (B₂ B₄ B₆ B₈ a b c d : K)
    (hb : 4 * B₈ = B₂ * B₆ - B₄ ^ 2)
    (he : ∀ z : K, 3 * ((z - a) * (z - b) * (z - c) * (z - d)) =
      3 * z ^ 4 + B₂ * z ^ 3 + 3 * B₄ * z ^ 2 + 3 * B₆ * z + B₈) :
    (B₄ - 3 * (a * b + c * d)) ^ 3 = -B₂ ^ 2 * B₈ - 8 * B₄ ^ 3 - 27 * B₆ ^ 2 + 9 * B₂ * B₄ * B₆ := by
  have h₁ : a + b + c + d = -B₂ / 3 := by
    linear_combination (3 * he 1 + he (-1) - he 2 - 3 * he 0) / 18
  have h₂ : a * b + a * c + a * d + b * c + b * d + c * d = B₄ := by
    linear_combination (he 1 + he (-1) - 2 * he 0) / 6
  have h₃ : a * b * c + a * b * d + a * c * d + b * c * d = -B₆ := by
    linear_combination (he (-1) - he 1) / 6 - h₁
  have h₄ : a * b * c * d = B₈ / 3 := by
    linear_combination he 0 / 3
  let y := a * b + c * d
  let s₁ := a + b + c + d
  let s₂ := a * b + a * c + a * d + b * c + b * d + c * d
  let s₃ := a * b * c + a * b * d + a * c * d + b * c * d
  let s₄ := a * b * c * d
  have hf : y ^ 3 - s₂ * y ^ 2 + (s₁ * s₃ - 4 * s₄) * y +
      4 * s₂ * s₄ - s₁ ^ 2 * s₄ - s₃ ^ 2 = 0 := by
    dsimp only [y, s₁, s₂, s₃, s₄]
    ring
  dsimp only [y, s₁, s₂, s₃, s₄] at hf
  rw [h₂, h₃, h₄, h₁] at hf
  linear_combination -27 * hf + 9 * (B₄ - (a*b+c*d)) * hb

private lemma int_root (q : ℚ) (z : ℤ) (n : ℕ) (hn : 0 < n) (h : q^n = (z : ℚ)) :
    ∃ m : ℤ, (m : ℚ) = q := by
  have hi : IsIntegral ℤ (q^n) := by
    rw [h]
    exact isIntegral_intCast z
  obtain ⟨m,hm⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hn hi
  exact ⟨m, by simpa using hm⟩

open Polynomial

private lemma rs_cubic (W : WeierstrassCurve ℤ) (hn : ¬ ∃ d : ℤ, W.Δ = d ^ 3)
    (L : Subfield ℂ) [FiniteDimensional ℚ L] (r : Fin 4 → L)
    (h : (W.baseChange L).Ψ₃ = C 3 * ∏ i : Fin 4, (X - C (r i))) :
    3 ∣ Module.finrank ℚ L := by
  rw [Fin.prod_univ_four] at h
  let E := W.baseChange L
  let t : L := E.b₄ - 3 * (r 0 * r 1 + r 2 * r 3)
  let q := (W.Δ : ℚ)
  have hΔ : E.Δ = algebraMap ℚ L q := by
    simp only [E, q, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, map_intCast,
      eq_intCast]
  have ht : t ^ 3 = algebraMap ℚ L q := by
    rw [← hΔ, WeierstrassCurve.Δ]
    refine rs_cubic_resolvent E.b₂ E.b₄ E.b₆ E.b₈ (r 0) (r 1) (r 2) (r 3)
      E.b_relation (fun z => ?_)
    have hz := congrArg (Polynomial.eval z) h.symm
    simp only [WeierstrassCurve.Ψ₃, eval_mul, eval_ofNat, eval_add, eval_sub,
      eval_pow, eval_X, eval_C] at hz
    dsimp only [E]
    linear_combination hz
  have hi : Irreducible (X ^ 3 - C q) := by
    apply X_pow_sub_C_irreducible_of_prime (by decide : Nat.Prime 3)
    intro u hu
    obtain ⟨m,hm⟩ := int_root u W.Δ 3 (by decide) hu
    apply hn
    refine ⟨m, ?_⟩
    rw [← hm] at hu
    unfold q at hu
    exact_mod_cast hu.symm
  have hm : (X ^ 3 - C q).Monic := monic_X_pow_sub_C q (by decide)
  have hz : aeval t (X ^ 3 - C q) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, ht, sub_self]
  have hd := minpoly.degree_dvd (IsIntegral.of_finite ℚ t)
  rw [← minpoly.eq_of_irreducible_of_monic hi hz hm, natDegree_X_pow_sub_C] at hd
  exact hd

private lemma rs_noroot (W : WeierstrassCurve ℤ)
    (hn : ¬ ∃ x : ℚ, 3 * x ^ 4 + (W.b₂ : ℚ) * x ^ 3 + 3 * (W.b₄ : ℚ) * x ^ 2 +
      3 * (W.b₆ : ℚ) * x + (W.b₈ : ℚ) = 0) :
    ∀ x : ℚ, ((W.baseChange ℚ).Ψ₃).eval x ≠ 0 := by
  intro x hx
  refine hn ⟨x, ?_⟩
  simp only [WeierstrassCurve.Ψ₃, WeierstrassCurve.baseChange,
    WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
    WeierstrassCurve.map_b₈, eq_intCast, eval_add, eval_pow, eval_X, eval_mul,
    eval_ofNat, eval_C] at hx
  linear_combination hx

private lemma rs_sign (x : ZMod 3) (hx : x ≠ 0) :
    (if x = 1 then (1 : ℂ) else -1) =
      (((if (x.val : ℤ) % 3 = 1 then 1 else if (x.val : ℤ) % 3 = 2 then -1 else 0) : ℤ) : ℂ) := by
  have ht : ∀ y : ZMod 3, y ≠ 0 → y = 1 ∨ y = 2 := by decide
  rcases ht x hx with rfl | rfl
  · rw [if_pos rfl, if_pos (by decide : ((1 : ZMod 3).val : ℤ) % 3 = 1), Int.cast_one]
  · rw [if_neg (by decide : (2 : ZMod 3) ≠ 1),
      if_neg (by decide : ¬ ((2 : ZMod 3).val : ℤ) % 3 = 1),
      if_pos (by decide : ((2 : ZMod 3).val : ℤ) % 3 = 2), Int.cast_neg, Int.cast_one]

private lemma rs_bad (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0)
    (p : ℕ) (hp : p.Prime) (hd : (p : ℤ) ∣ W.Δ) :
    p ∣ ∏ t ∈ W.Δ.natAbs.primeFactors, t := by
  have h : p ∣ W.Δ.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,h,Int.natAbs_ne_zero.mpr hΔ⟩)

private lemma rs_order (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (hi : Function.Injective ρ) (h : 3 ∣ Module.finrank ℚ L) :
    3 ∣ Nat.card (MonoidHom.range ρ) := by
  have he := Nat.card_congr (Equiv.ofInjective ρ hi)
  change Nat.card (L ≃ₐ[ℚ] L) = Nat.card (MonoidHom.range ρ) at he
  rwa [← he, IsGalois.card_aut_eq_finrank]

private lemma rs_odd (L : Subfield ℂ) (c : L ≃ₐ[ℚ] L)
    (ρ : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (hc : ∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ))
    (hs : Complex.I * (Real.sqrt 3 : ℂ) ∈ L)
    (hact : ∀ σ : L ≃ₐ[ℚ] L, (σ ⟨Complex.I * (Real.sqrt 3 : ℂ),hs⟩ : ℂ) =
      (if Matrix.det (ρ σ).1 = 1 then (1 : ℂ) else -1) * (Complex.I * (Real.sqrt 3 : ℂ))) :
    ∃ g ∈ MonoidHom.range ρ, Matrix.det g.1 ≠ 1 := by
  refine ⟨ρ c, ⟨c,rfl⟩, ?_⟩
  intro he
  have ht := hact c
  rw [hc, if_pos he, one_mul] at ht
  change starRingEnd ℂ (Complex.I * (Real.sqrt 3 : ℂ)) = _ at ht
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul] at ht
  have hn := mul_ne_zero Complex.I_ne_zero (show (Real.sqrt 3 : ℂ) ≠ 0 by norm_num)
  apply hn
  linear_combination -ht / 2

private abbrev rsMat := Matrix (Fin 2) (Fin 2) (ZMod 3)
private abbrev rsGL := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)

-- An orbit of size three would leave its sole complementary point fixed.
private lemma rs_stab {H X : Type} [Group H] [Finite H] [Finite X] [MulAction H X]
    (h3 : 3 ∣ Nat.card H) (h4 : Nat.card X = 4) (hm : ∀ x : X, ∃ g : H, g • x ≠ x)
    (x : X) : ∃ g : H, g ≠ 1 ∧ g ^ 3 = 1 ∧ g • x = x := by
  have hd : 3 ∣ Nat.card (MulAction.stabilizer H x) := by
    rw [← (MulAction.stabilizer H x).index_mul_card, MulAction.index_stabilizer] at h3
    rcases Nat.prime_three.dvd_mul.mp h3 with ho | hs
    · have hp : 0 < (MulAction.orbit H x).ncard :=
        (Set.ncard_pos (Set.toFinite _)).mpr (MulAction.nonempty_orbit x)
      have hc := Set.ncard_add_ncard_compl (MulAction.orbit H x)
      have hc' : (MulAction.orbit H x)ᶜ.ncard = 1 := by omega
      obtain ⟨y, hy⟩ := Set.ncard_eq_one.mp hc'
      obtain ⟨g, hg⟩ := hm y
      have hn : y ∉ MulAction.orbit H x := by
        change y ∈ (MulAction.orbit H x)ᶜ
        rw [hy]
        exact Set.mem_singleton y
      have hn' : g • y ∈ (MulAction.orbit H x)ᶜ := by
        intro h
        exact hn (by simpa using MulAction.mem_orbit_of_mem_orbit g⁻¹ h)
      rw [hy, Set.mem_singleton_iff] at hn'
      exact (hg hn').elim
    · exact hs
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 3 hd
  refine ⟨z.val, ?_, ?_, MulAction.mem_stabilizer_iff.mp z.property⟩
  · intro h
    have he : z = 1 := Subtype.ext h
    rw [he, orderOf_one] at hz
    omega
  · have hp := pow_orderOf_eq_one z
    rw [hz] at hp
    rw [← Subgroup.coe_pow, hp, Subgroup.coe_one]

private def rsImage (G : Subgroup rsGL) : Submonoid rsMat where
  carrier := {M | ∃ g ∈ G, g.val = M}
  one_mem' := ⟨1, G.one_mem, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
    exact ⟨g * h, G.mul_mem hg hh, rfl⟩

private lemma rs_line (G : Subgroup rsGL) (h3 : 3 ∣ Nat.card G)
    (hirr : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ a : ZMod 3, g.1.mulVec v ≠ a • v)
    (v : Fin 2 → ZMod 3) (hv : v ≠ 0) :
    ∃ M ∈ rsImage G, M ≠ 1 ∧ M ^ 3 = 1 ∧ ∃ a : ZMod 3, a • v = M.mulVec v := by
  have hc : Nat.card (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) = 4 := by
    rw [Projectivization.card'', Nat.card_fun]
    norm_num [Nat.card_eq_fintype_card, ZMod.card]
  have hm (x : Projectivization (ZMod 3) (Fin 2 → ZMod 3)) : ∃ g : G, g • x ≠ x := by
    induction x using Projectivization.ind with
    | h w hw =>
      obtain ⟨g, hg, hmove⟩ := hirr w hw
      refine ⟨⟨g, hg⟩, ?_⟩
      intro he
      change g • Projectivization.mk (ZMod 3) w hw = Projectivization.mk (ZMod 3) w hw at he
      rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at he
      obtain ⟨a, ha⟩ := he
      exact hmove a ha.symm
  obtain ⟨g, hg, hp, he⟩ := rs_stab h3 hc hm (Projectivization.mk (ZMod 3) v hv)
  refine ⟨g.val.val, ⟨g.val, g.property, rfl⟩, ?_, ?_, ?_⟩
  · exact fun h => hg (Subtype.ext (Units.ext h))
  · rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, hp] <;> rfl
  · change g.val • Projectivization.mk (ZMod 3) v hv = Projectivization.mk (ZMod 3) v hv at he
    rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at he
    exact he

private def rsU (t : ZMod 3) : rsMat := !![1, t; 0, 1]
private def rsL (t : ZMod 3) : rsMat := !![1, 0; t, 1]

private lemma rs_diag (M : rsMat) (hp : M ^ 3 = 1)
    (h : M 1 0 = 0 ∨ M 0 1 = 0) : M 0 0 = 1 ∧ M 1 1 = 1 := by
  have hc : ∀ t : ZMod 3, t * t * t = 1 → t = 1 := by decide
  rw [pow_succ, sq] at hp
  have h₀ := congrArg (fun N : rsMat => N 0 0) hp
  have h₁ := congrArg (fun N : rsMat => N 1 1) hp
  rcases h with h | h <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h] at h₀ h₁ <;>
    exact ⟨hc _ h₀, hc _ h₁⟩

private lemma rs_family (H : Submonoid rsMat) (T : ZMod 3 → rsMat)
    (hzero : T 0 = 1) (hadd : ∀ x y, T x * T y = T (x + y))
    {M : rsMat} (hM : M ∈ H) (hne : M ≠ 1) {t : ZMod 3} (ht : M = T t) :
    ∀ r, T r ∈ H := by
  have hn : t ≠ 0 := by
    intro h
    rw [h, hzero] at ht
    exact hne ht
  rw [ht] at hM
  have hall : ∀ x y : ZMod 3, x ≠ 0 → y = 0 ∨ y = x ∨ y = x + x := by decide
  intro r
  rcases hall t r hn with rfl | rfl | rfl
  · rw [hzero]
    exact H.one_mem
  · exact hM
  · rw [← hadd]
    exact H.mul_mem hM hM

private lemma rs_U_add (x y : ZMod 3) : rsU x * rsU y = rsU (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rsU, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

private lemma rs_L_add (x y : ZMod 3) : rsL x * rsL y = rsL (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rsL, Matrix.mul_apply, Fin.sum_univ_two]

private lemma rs_U_zero : rsU 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rsU, Matrix.one_apply]

private lemma rs_L_zero : rsL 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rsL, Matrix.one_apply]

-- Gaussian elimination in two dimensions, first with a nonzero lower-left entry.
private lemma rs_cell (H : Submonoid rsMat) (hU : ∀ r, rsU r ∈ H) (hL : ∀ r, rsL r ∈ H)
    (M : rsMat) (hd : M.det = 1) (hc : M 1 0 ≠ 0) : M ∈ H := by
  let x := (M 0 0 - 1) / M 1 0
  let y := (M 1 1 - 1) / M 1 0
  have ha : 1 + x * M 1 0 = M 0 0 := by
    unfold x
    rw [div_mul_cancel₀ _ hc]
    ring
  have hd' : M 1 0 * y + 1 = M 1 1 := by
    unfold y
    rw [mul_div_cancel₀ _ hc, sub_add_cancel]
  have hb : M 0 0 * y + x = M 0 1 := by
    unfold x y
    rw [Matrix.det_fin_two] at hd
    field_simp
    linear_combination hd
  have he : M = rsU x * rsL (M 1 0) * rsU y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rsU, rsL, Matrix.mul_apply, Fin.sum_univ_two, ha, hb, hd']
  exact he.symm ▸ H.mul_mem (H.mul_mem (hU x) (hL (M 1 0))) (hU y)

private lemma rs_sl (H : Submonoid rsMat) (hU : ∀ r, rsU r ∈ H) (hL : ∀ r, rsL r ∈ H)
    (M : rsMat) (hd : M.det = 1) : M ∈ H := by
  by_cases hc : M 1 0 = 0
  · have hn : M 1 1 ≠ 0 := by
      intro h
      simp [Matrix.det_fin_two, hc, h] at hd
    have he : M * rsL 1 ∈ H := by
      apply rs_cell H hU hL
      · rw [Matrix.det_mul, hd, one_mul]
        simp [rsL, Matrix.det_fin_two]
      · simp [rsL, Matrix.mul_apply, Fin.sum_univ_two, hc, hn]
    have ht := H.mul_mem he (hL (-1))
    rwa [mul_assoc, rs_L_add, add_neg_cancel, rs_L_zero, mul_one] at ht
  · exact rs_cell H hU hL M hd hc

lemma rs_full (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)))
    (h3 : 3 ∣ Nat.card G)
    (hirr : ∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ a : ZMod 3, g.1.mulVec v ≠ a • v)
    (hodd : ∃ g ∈ G, Matrix.det g.1 ≠ 1) : G = ⊤ := by
  have hU : ∀ r, rsU r ∈ rsImage G := by
    obtain ⟨M, hM, hn, hp, a, ha⟩ := rs_line G h3 hirr ![1, 0] (by simp)
    have hz : M 1 0 = 0 := by
      simpa [Matrix.mulVec_fin_two] using (congrFun ha 1).symm
    obtain ⟨h₀, h₁⟩ := rs_diag M hp (Or.inl hz)
    refine rs_family (rsImage G) rsU rs_U_zero rs_U_add hM hn (t := M 0 1) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rsU, hz, h₀, h₁]
  have hL : ∀ r, rsL r ∈ rsImage G := by
    obtain ⟨M, hM, hn, hp, a, ha⟩ := rs_line G h3 hirr ![0, 1] (by simp)
    have hz : M 0 1 = 0 := by
      simpa [Matrix.mulVec_fin_two] using (congrFun ha 0).symm
    obtain ⟨h₀, h₁⟩ := rs_diag M hp (Or.inr hz)
    refine rs_family (rsImage G) rsL rs_L_zero rs_L_add hM hn (t := M 1 0) ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rsL, hz, h₀, h₁]
  have hSL (g : rsGL) (hd : g.val.det = 1) : g ∈ G := by
    obtain ⟨u, hu, he⟩ := rs_sl (rsImage G) hU hL g.val hd
    have he' : u = g := Units.ext he
    exact he' ▸ hu
  obtain ⟨t, ht, hdet⟩ := hodd
  apply top_unique
  intro g _
  by_cases h : g.val.det = 1
  · exact hSL g h
  · have hpair : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a ≠ 1 → b ≠ 1 → a * b = 1 := by decide
    have hp : (g * t).val.det = 1 := by
      rw [Units.val_mul, Matrix.det_mul]
      exact hpair _ _ g.det_ne_zero t.det_ne_zero h hdet
    simpa using G.mul_mem (hSL (g * t) hp) (G.inv_mem ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1388d5600e8dc186aa9f3466e3d49528b9d03f2b/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1.lean
open Polynomial
open scoped Classical

section FieldThreeTorsion

variable {K : Type*} [Field K]

private lemma derivative_Ψ₃ (E : WeierstrassCurve K) :
    Polynomial.derivative E.Ψ₃ = C (3 : K) * E.Ψ₂Sq := by
  rw [WeierstrassCurve.Ψ₃, WeierstrassCurve.Ψ₂Sq]
  simp only [derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X,
    derivative_ofNat, zero_mul, mul_zero, add_zero, zero_add, mul_one,
    Nat.cast_ofNat, map_ofNat, map_mul]
  ring

private lemma bezout_Ψ₃_Ψ₂Sq (E : WeierstrassCurve K) :
    (C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)) * E.Ψ₃ +
      (C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 + C (E.b₂ ^ 2 - 42 * E.b₄) * X +
        C (E.b₂ * E.b₄ - 27 * E.b₆)) * E.Ψ₂Sq = C E.Δ := by
  rw [WeierstrassCurve.Ψ₃, WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.Δ]
  simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
    map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]
  ring

private lemma separable_Ψ₃ (E : WeierstrassCurve K) (h3 : (3 : K) ≠ 0) (hΔ : E.Δ ≠ 0) :
    E.Ψ₃.Separable := by
  refine ⟨C (E.Δ⁻¹) * (C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)),
    C (E.Δ⁻¹ * (3 : K)⁻¹) * (C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 +
      C (E.b₂ ^ 2 - 42 * E.b₄) * X + C (E.b₂ * E.b₄ - 27 * E.b₆)), ?_⟩
  rw [derivative_Ψ₃]
  have hbez := bezout_Ψ₃_Ψ₂Sq E
  have hmul : C E.Δ⁻¹ *
      ((C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)) * E.Ψ₃ +
        (C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 + C (E.b₂ ^ 2 - 42 * E.b₄) * X +
          C (E.b₂ * E.b₄ - 27 * E.b₆)) * E.Ψ₂Sq) = 1 := by
    rw [hbez, ← map_mul, inv_mul_cancel₀ hΔ, map_one]
  have h3inv : C ((3 : K)⁻¹) * C (3 : K) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ h3, map_one]
  have hsplit : C (E.Δ⁻¹ * (3 : K)⁻¹) = C E.Δ⁻¹ * C ((3 : K)⁻¹) := map_mul C _ _
  calc
    C E.Δ⁻¹ * (C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)) * E.Ψ₃ +
        C (E.Δ⁻¹ * (3 : K)⁻¹) *
          (C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 + C (E.b₂ ^ 2 - 42 * E.b₄) * X +
            C (E.b₂ * E.b₄ - 27 * E.b₆)) * (C 3 * E.Ψ₂Sq)
      = C E.Δ⁻¹ * ((C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)) * E.Ψ₃) +
          C E.Δ⁻¹ * ((C (3 : K)⁻¹ * C (3 : K)) *
            ((C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 + C (E.b₂ ^ 2 - 42 * E.b₄) * X +
              C (E.b₂ * E.b₄ - 27 * E.b₆)) * E.Ψ₂Sq)) := by
        rw [hsplit]; ring
    _ = C E.Δ⁻¹ *
        ((C 48 * X ^ 2 + C (8 * E.b₂) * X - C (E.b₂ ^ 2 - 32 * E.b₄)) * E.Ψ₃ +
          (C (-36) * X ^ 3 + C (-9 * E.b₂) * X ^ 2 + C (E.b₂ ^ 2 - 42 * E.b₄) * X +
            C (E.b₂ * E.b₄ - 27 * E.b₆)) * E.Ψ₂Sq) := by
        rw [h3inv, one_mul]; ring
    _ = 1 := hmul

private lemma Ψ₂Sq_eval_ne_zero_of_Ψ₃_eval_eq_zero (E : WeierstrassCurve K) (hΔ : E.Δ ≠ 0)
    {x : K} (hx : E.Ψ₃.eval x = 0) : E.Ψ₂Sq.eval x ≠ 0 := by
  intro h0
  have h := congrArg (Polynomial.eval x) (bezout_Ψ₃_Ψ₂Sq E)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, hx, h0, mul_zero,
    add_zero] at h
  exact hΔ h.symm

private lemma psi2_sq_eq_Ψ₂Sq_eval (E : WeierstrassCurve K) {x y : K}
    (heq : E.toAffine.Equation x y) :
    (2 * y + E.a₁ * x + E.a₃) ^ 2 = E.Ψ₂Sq.eval x := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  rw [WeierstrassCurve.Ψ₂Sq]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
  linear_combination 4 * heq

private lemma Ψ₃_eq_three_mul_prod (E : WeierstrassCurve K) (h3 : (3 : K) ≠ 0)
    (xs : Fin 4 → K) (hinj : Function.Injective xs) (hroots : ∀ i, E.Ψ₃.eval (xs i) = 0) :
    E.Ψ₃ = C (3 : K) * ∏ i : Fin 4, (X - C (xs i)) := by
  have hdeg : E.Ψ₃.natDegree = 4 := E.natDegree_Ψ₃ h3
  have hlc : E.Ψ₃.leadingCoeff = 3 := E.leadingCoeff_Ψ₃ h3
  have hne : E.Ψ₃ ≠ 0 := E.Ψ₃_ne_zero h3
  have hprod_dvd : (∏ i : Fin 4, (X - C (xs i))) ∣ E.Ψ₃ := by
    refine Finset.prod_dvd_of_coprime ?_ fun i _ => Polynomial.dvd_iff_isRoot.mpr (hroots i)
    intro i _ j _ hij
    exact Polynomial.pairwise_coprime_X_sub_C hinj hij
  obtain ⟨q, hq⟩ := hprod_dvd
  have hprod_monic : (∏ i : Fin 4, (X - C (xs i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (xs i)
  have hprod_deg : (∏ i : Fin 4, (X - C (xs i))).natDegree = 4 := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C (xs i)]
    simp
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq
    exact hne hq
  have hq_deg : q.natDegree = 0 := by
    have := congrArg Polynomial.natDegree hq
    rw [hdeg, Polynomial.natDegree_mul hprod_monic.ne_zero hq_ne, hprod_deg] at this
    omega
  rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg] at hq
  have hlc_eq := congrArg Polynomial.leadingCoeff hq
  rw [hlc, Polynomial.leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul,
    Polynomial.leadingCoeff_C] at hlc_eq
  rw [hq, ← hlc_eq, mul_comm]

private lemma three_smul_some_eq_zero_iff [DecidableEq K] (E : WeierstrassCurve K) (hΔ : E.Δ ≠ 0)
    {x y : K} (h : E.toAffine.Nonsingular x y) :
    (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x y h) = 0 ↔ E.Ψ₃.eval x = 0 := by
  set P : E.toAffine.Point := .some x y h
  have h3P : (3 : ℕ) • P = 0 ↔ P + P = -P := by
    have : (3 : ℕ) • P = P + P + P := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
    rw [this, add_eq_zero_iff_eq_neg]
  rw [h3P]
  by_cases hy : y = E.toAffine.negY x y
  · have hPP : P + P = 0 := WeierstrassCurve.Affine.Point.add_self_of_Y_eq hy
    have hPne : P ≠ 0 := by simp [P]
    have h2 : E.Ψ₂Sq.eval x = 0 := by
      rw [← psi2_sq_eq_Ψ₂Sq_eval E h.1]
      rw [WeierstrassCurve.Affine.negY] at hy
      have h0 : 2 * y + E.a₁ * x + E.a₃ = 0 := by linear_combination hy
      rw [h0, zero_pow two_ne_zero]
    constructor
    · intro hneg
      rw [hPP] at hneg
      exact absurd (neg_eq_zero.mp hneg.symm) hPne
    · intro hpsi
      exact absurd h2 (Ψ₂Sq_eval_ne_zero_of_Ψ₃_eval_eq_zero E hΔ hpsi)
  · have hden : 2 * y + E.a₁ * x + E.a₃ ≠ 0 := by
      intro h0
      apply hy
      rw [WeierstrassCurve.Affine.negY]
      linear_combination h0
    have hPP := WeierstrassCurve.Affine.Point.add_self_of_Y_ne (h₁ := h) hy
    set x' : K := E.toAffine.addX x x (E.toAffine.slope x x y y)
    have hx'_eq : x' = x ↔ E.Ψ₃.eval x = 0 := by
      have hslope : E.toAffine.slope x x y y =
          (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (2 * y + E.a₁ * x + E.a₃) := by
        rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hy]
        have : y - E.toAffine.negY x y = 2 * y + E.a₁ * x + E.a₃ := by
          rw [WeierstrassCurve.Affine.negY]; ring
        rw [this]
      have haddX : x' = (E.toAffine.slope x x y y) ^ 2 + E.a₁ * (E.toAffine.slope x x y y) -
          E.a₂ - x - x := rfl
      have heq := (WeierstrassCurve.Affine.equation_iff x y).mp h.1
      have hident : (2 * y + E.a₁ * x + E.a₃) ^ 2 * (x' - x) = -E.Ψ₃.eval x := by
        rw [haddX, hslope]
        field_simp [hden]
        rw [WeierstrassCurve.Ψ₃]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        linear_combination (-E.a₁ ^ 2 - 4 * E.a₂ - 12 * x) * heq
      constructor
      · intro hx'
        have h0 : (2 * y + E.a₁ * x + E.a₃) ^ 2 * (x' - x) = 0 := by rw [hx', sub_self, mul_zero]
        rw [hident] at h0
        exact neg_eq_zero.mp h0
      · intro hpsi
        rw [hpsi, neg_zero] at hident
        have hsub : x' - x = 0 := (mul_eq_zero.mp hident).resolve_left (pow_ne_zero 2 hden)
        exact sub_eq_zero.mp hsub
    constructor
    · intro hneg
      rw [hPP, WeierstrassCurve.Affine.Point.neg_some] at hneg
      have hx' : x' = x := (WeierstrassCurve.Affine.Point.some.inj hneg).1
      exact hx'_eq.mp hx'
    · intro hpsi
      have hx' : x' = x := hx'_eq.mpr hpsi
      have hXiff := (WeierstrassCurve.Affine.Point.X_eq_iff
        (h₁ := WeierstrassCurve.Affine.nonsingular_add h h fun hxy => hy hxy.2)
        (h₂ := h)).mp hx'
      rw [← hPP] at hXiff
      rcases hXiff with hsame | hneg
      · have hP0 : P = 0 := add_left_cancel (a := P) (by rw [add_zero]; exact hsame)
        exact absurd hP0 (by simp [P])
      · exact hneg

private lemma exists_three_torsion_basis [DecidableEq K] (E : WeierstrassCurve K)
    (h3 : (3 : K) ≠ 0) (hΔ : E.Δ ≠ 0)
    (xs : Fin 4 → K) (ys : Fin 4 → K)
    (hinj : Function.Injective xs)
    (hroots : ∀ i, E.Ψ₃.eval (xs i) = 0)
    (heq : ∀ i, E.toAffine.Equation (xs i) (ys i)) :
    ∃ e : (Fin 2 → ZMod 3) → E.toAffine.Point,
      Function.Injective e ∧
      (∀ u v, e (u + v) = e u + e v) ∧
      (∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q) := by
  have hns : ∀ i, E.toAffine.Nonsingular (xs i) (ys i) := fun i =>
    (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp (heq i)
  let P₁ : E.toAffine.Point := .some (xs 0) (ys 0) (hns 0)
  let P₂ : E.toAffine.Point := .some (xs 1) (ys 1) (hns 1)
  have h3P₁ : (3 : ℕ) • P₁ = 0 :=
    (three_smul_some_eq_zero_iff E hΔ (hns 0)).mpr (hroots 0)
  have h3P₂ : (3 : ℕ) • P₂ = 0 :=
    (three_smul_some_eq_zero_iff E hΔ (hns 1)).mpr (hroots 1)
  have hsmul_add : ∀ (P : E.toAffine.Point), (3 : ℕ) • P = 0 →
      ∀ a b : ZMod 3, (a + b).val • P = a.val • P + b.val • P := by
    intro P h3P a b
    have hmod : ∀ n : ℕ, (n % 3) • P = n • P := by
      intro n
      have hdiv : 3 * (n / 3) + n % 3 = n := Nat.div_add_mod n 3
      have hmul0 : (3 * (n / 3)) • P = 0 := by
        rw [mul_nsmul, h3P, smul_zero]
      calc (n % 3) • P = (3 * (n / 3)) • P + (n % 3) • P := by rw [hmul0, zero_add]
        _ = (3 * (n / 3) + n % 3) • P := (add_nsmul _ _ _).symm
        _ = n • P := by rw [hdiv]
    rw [ZMod.val_add, hmod, add_nsmul]
  let e : (Fin 2 → ZMod 3) → E.toAffine.Point :=
    fun v => (v 0).val • P₁ + (v 1).val • P₂
  have he_add : ∀ u v, e (u + v) = e u + e v := by
    intro u v
    simp only [e, Pi.add_apply, hsmul_add P₁ h3P₁, hsmul_add P₂ h3P₂]
    abel
  have he_3 : ∀ v, (3 : ℕ) • e v = 0 := by
    intro v
    dsimp only [e]
    have h1 : (3 : ℕ) • (v 0).val • P₁ = 0 := by
      rw [← mul_nsmul, mul_comm, mul_nsmul, h3P₁, smul_zero]
    have h2 : (3 : ℕ) • (v 1).val • P₂ = 0 := by
      rw [← mul_nsmul, mul_comm, mul_nsmul, h3P₂, smul_zero]
    rw [smul_add, h1, h2, add_zero]
  have hP₁_ne : P₁ ≠ 0 := by simp [P₁]
  have hP₂_ne : P₂ ≠ 0 := by simp [P₂]
  have h2P₁ : (2 : ℕ) • P₁ = -P₁ := by
    have : (2 : ℕ) • P₁ + P₁ = 0 := by
      rw [show (2 : ℕ) • P₁ + P₁ = (2 + 1) • P₁ by rw [add_nsmul, one_nsmul]]
      exact h3P₁
    exact eq_neg_of_add_eq_zero_left this
  have h2P₂ : (2 : ℕ) • P₂ = -P₂ := by
    have : (2 : ℕ) • P₂ + P₂ = 0 := by
      rw [show (2 : ℕ) • P₂ + P₂ = (2 + 1) • P₂ by rw [add_nsmul, one_nsmul]]
      exact h3P₂
    exact eq_neg_of_add_eq_zero_left this
  have hP₁_ne_P₂ : P₁ ≠ P₂ := by
    intro h
    exact absurd (hinj (WeierstrassCurve.Affine.Point.some.inj h).1) (by decide)
  have hP₁_ne_negP₂ : P₁ ≠ -P₂ := by
    intro h
    rw [WeierstrassCurve.Affine.Point.neg_some] at h
    exact absurd (hinj (WeierstrassCurve.Affine.Point.some.inj h).1) (by decide)
  have hval0 : (0 : ZMod 3).val = 0 := rfl
  have hval1 : (1 : ZMod 3).val = 1 := rfl
  have hval2 : (2 : ZMod 3).val = 2 := by decide
  have he_inj : Function.Injective e := by
    have hker : ∀ v, e v = 0 → v = 0 := by
      intro v hv
      have hz3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
      rcases hz3 (v 0) with h0 | h0 | h0 <;> rcases hz3 (v 1) with h1 | h1 | h1
      · ext i; fin_cases i <;> assumption
      · simp [e, h0, h1, hval0, hval1, hP₂_ne] at hv
      · simp [e, h0, h1, hval0, hval2, h2P₂, hP₂_ne] at hv
      · simp [e, h0, h1, hval1, hval0, hP₁_ne] at hv
      · simp [e, h0, h1, hval1] at hv
        exact absurd (eq_neg_of_add_eq_zero_left hv) hP₁_ne_negP₂
      · simp [e, h0, h1, hval1, hval2, h2P₂] at hv
        exact absurd (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hv)) hP₁_ne_P₂
      · simp [e, h0, h1, hval2, hval0, h2P₁, hP₁_ne] at hv
      · simp [e, h0, h1, hval2, hval1, h2P₁] at hv
        have : P₁ = P₂ := neg_inj.mp (eq_neg_of_add_eq_zero_left hv)
        exact absurd this hP₁_ne_P₂
      · simp [e, h0, h1, hval2, h2P₁, h2P₂] at hv
        have : P₁ = -P₂ := by simpa using neg_inj.mp (eq_neg_of_add_eq_zero_left hv)
        exact absurd this hP₁_ne_negP₂
    intro u v huv
    have hsub : e (u - v) = 0 := by
      have : e (u - v) + e v = e u := by rw [← he_add, sub_add_cancel]
      rw [huv] at this
      exact add_right_cancel (b := e v) (by rw [zero_add]; exact this)
    exact sub_eq_zero.mp (hker (u - v) hsub)
  have hΨ₃_prod := Ψ₃_eq_three_mul_prod E h3 xs hinj hroots
  let S_all : Finset E.toAffine.Point :=
    insert 0 ((Finset.univ.image fun i : Fin 4 =>
        WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i)) ∪
      (Finset.univ.image fun i : Fin 4 =>
        -(WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i))))
  have hS_card : S_all.card ≤ 9 := by
    calc S_all.card ≤ ((Finset.univ.image fun i : Fin 4 =>
            WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i)) ∪
          (Finset.univ.image fun i : Fin 4 =>
            -(WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i)))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ((Finset.univ.image fun i : Fin 4 =>
            WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i)).card +
          (Finset.univ.image fun i : Fin 4 =>
            -(WeierstrassCurve.Affine.Point.some (xs i) (ys i) (hns i))).card) + 1 := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ (4 + 4) + 1 := by
          gcongr <;> exact (Finset.card_image_le.trans (by simp))
      _ = 9 := by norm_num
  have hmem_S : ∀ Q : E.toAffine.Point, (3 : ℕ) • Q = 0 → Q ∈ S_all := by
    intro Q hQ
    rcases Q with _ | ⟨x, y, hQns⟩
    · exact Finset.mem_insert_self 0 _
    · have hpsi : E.Ψ₃.eval x = 0 := (three_smul_some_eq_zero_iff E hΔ hQns).mp hQ
      rw [hΨ₃_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hpsi
      have hprod0 : ∏ i : Fin 4, (x - xs i) = 0 := by
        have := (mul_eq_zero.mp hpsi).resolve_left h3
        simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] using this
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have hxi : x = xs i := sub_eq_zero.mp hi
      have hX := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hQns) (h₂ := hns i)).mp hxi
      refine Finset.mem_insert_of_mem ?_
      rcases hX with hpos | hneg
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hpos.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hneg.symm⟩)
  have himg_sub : Finset.univ.image e ⊆ S_all := by
    intro Q hQ
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hQ
    exact hmem_S (e v) (he_3 v)
  have himg_card : (Finset.univ.image e).card = 9 := by
    rw [Finset.card_image_of_injective _ he_inj]
    decide
  have himg_eq : Finset.univ.image e = S_all :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  refine ⟨e, he_inj, he_add, fun Q => ?_⟩
  constructor
  · intro hQ
    have hmem : Q ∈ Finset.univ.image e := himg_eq.symm ▸ hmem_S Q hQ
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨v, rfl⟩
  · rintro ⟨v, rfl⟩
    exact he_3 v

end FieldThreeTorsion

section GL2LinePerm

private def lineRep : Fin 4 → (Fin 2 → ZMod 3)
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]
  | 3 => ![1, 2]

private def linePerm4 (a b c d : ZMod 3) (i : Fin 4) : Fin 4 :=
  let x := a * lineRep i 0 + b * lineRep i 1
  let y := c * lineRep i 0 + d * lineRep i 1
  if x = 0 then 1
  else if y = 0 then 0
  else if x = y then 2
  else 3

private def linePerm (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (i : Fin 4) : Fin 4 :=
  linePerm4 (M 0 0) (M 0 1) (M 1 0) (M 1 1) i

private def vand4 {R : Type*} [CommRing R] (f : Fin 4 → R) : R :=
  (f 1 - f 0) * (f 2 - f 0) * (f 3 - f 0) * (f 2 - f 1) * (f 3 - f 1) * (f 3 - f 2)

private lemma lineRep_ne_zero (i : Fin 4) : lineRep i ≠ 0 := by
  revert i
  decide +kernel

private lemma lineRep_independent (i j : Fin 4) (hij : i ≠ j) :
    lineRep i ≠ lineRep j ∧ lineRep i ≠ -(lineRep j) := by
  revert i j hij
  decide +kernel

private lemma linePerm4_spec :
    ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 → ∀ i : Fin 4,
      let x := a * lineRep i 0 + b * lineRep i 1
      let y := c * lineRep i 0 + d * lineRep i 1
      let j := linePerm4 a b c d i
      (x = lineRep j 0 ∧ y = lineRep j 1) ∨ (x = -(lineRep j 0) ∧ y = -(lineRep j 1)) := by
  decide +kernel

private lemma linePerm_spec (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hdet : M.det ≠ 0) (i : Fin 4) :
    M.mulVec (lineRep i) = lineRep (linePerm M i) ∨
      M.mulVec (lineRep i) = -(lineRep (linePerm M i)) := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  rcases linePerm4_spec (M 0 0) (M 0 1) (M 1 0) (M 1 1) hd i with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left; ext k; fin_cases k
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linePerm] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linePerm] using h1
  · right; ext k; fin_cases k
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linePerm] using h0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linePerm] using h1

private lemma linePerm4_injective :
    ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 → ∀ i j : Fin 4,
      linePerm4 a b c d i = linePerm4 a b c d j → i = j := by
  decide +kernel

private lemma linePerm_injective (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hdet : M.det ≠ 0) :
    Function.Injective (linePerm M) := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  exact linePerm4_injective (M 0 0) (M 0 1) (M 1 0) (M 1 1) hd

private lemma vand4_linePerm4_int :
    ∀ a b c d : ZMod 3, a * d - b * c ≠ 0 →
      vand4 (fun i : Fin 4 => ((linePerm4 a b c d i : Fin 4).val : ℤ)) =
        if a * d - b * c = 1 then 12 else -12 := by
  decide +kernel

private lemma vand4_linePerm_int (M : Matrix (Fin 2) (Fin 2) (ZMod 3)) (hdet : M.det ≠ 0) :
    vand4 (fun i : Fin 4 => ((linePerm M i : Fin 4).val : ℤ)) =
      if M.det = 1 then 12 else -12 := by
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using hdet
  simpa [Matrix.det_fin_two, linePerm] using vand4_linePerm4_int (M 0 0) (M 0 1) (M 1 0) (M 1 1) hd

private lemma det_vandermonde_fin4 {R : Type*} [CommRing R] (f : Fin 4 → R) :
    Matrix.det (Matrix.vandermonde f) = vand4 f := by
  rw [Matrix.det_vandermonde]
  simp only [vand4, Fin.prod_univ_four]
  have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
  have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
  have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [h0, h1, h2, h3]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Finset.prod_empty, mul_one, Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma vand4_comp_perm {R : Type*} [CommRing R] (f : Fin 4 → R) (π : Equiv.Perm (Fin 4)) :
    vand4 (f ∘ π) = ((Equiv.Perm.sign π : ℤ) : R) * vand4 f := by
  rw [← det_vandermonde_fin4, ← det_vandermonde_fin4]
  have hsub : Matrix.vandermonde (f ∘ π) = (Matrix.vandermonde f).submatrix π id := by
    ext i j
    simp [Matrix.vandermonde]
  rw [hsub, Matrix.det_permute]

private lemma sign_linePerm (g : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) :
    let hdet : g.1.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.1).mp g.isUnit).ne_zero
    let π : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (linePerm g.1)
        ⟨linePerm_injective g.1 hdet, Finite.injective_iff_surjective.mp (linePerm_injective g.1 hdet)⟩
    (Equiv.Perm.sign π : ℤ) = if g.1.det = 1 then 1 else -1 := by
  intro hdet π
  have h := vand4_comp_perm (R := ℤ) (fun i : Fin 4 => (i.val : ℤ)) π
  have hv12 : vand4 (fun i : Fin 4 => (i.val : ℤ)) = 12 := by decide
  have hπval : (fun i : Fin 4 => (i.val : ℤ)) ∘ π =
      fun i : Fin 4 => ((linePerm g.1 i : Fin 4).val : ℤ) := rfl
  rw [hπval, hv12, vand4_linePerm_int g.1 hdet, Int.cast_id] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h1 | h1
  · rw [h1] at h ⊢
    simp only [Units.val_one] at h ⊢
    split_ifs at h ⊢ <;> omega
  · rw [h1] at h ⊢
    simp only [Units.val_neg, Units.val_one] at h ⊢
    split_ifs at h ⊢ <;> omega

private lemma vand4_sq_eq_neg_three_mul_Δ_sq {K : Type*} [Field K] (E : WeierstrassCurve K)
    (h3 : (3 : K) ≠ 0) (xs : Fin 4 → K)
    (hprod : E.Ψ₃ = C (3 : K) * ∏ i : Fin 4, (X - C (xs i))) :
    27 * (vand4 xs) ^ 2 + E.Δ ^ 2 = 0 := by
  set x0 := xs 0
  set x1 := xs 1
  set x2 := xs 2
  set x3 := xs 3
  set e1 := x0 + x1 + x2 + x3
  set e2 := x0 * x1 + x0 * x2 + x0 * x3 + x1 * x2 + x1 * x3 + x2 * x3
  set e3 := x0 * x1 * x2 + x0 * x1 * x3 + x0 * x2 * x3 + x1 * x2 * x3
  set e4 := x0 * x1 * x2 * x3
  have hpoly : C (3 : K) * X ^ 4 + C E.b₂ * X ^ 3 + C (3 * E.b₄) * X ^ 2 +
      C (3 * E.b₆) * X + C E.b₈ =
      C (3 : K) * X ^ 4 + C (-3 * e1) * X ^ 3 + C (3 * e2) * X ^ 2 +
      C (-3 * e3) * X + C (3 * e4) := by
    have h1 : E.Ψ₃ = C (3 : K) * X ^ 4 + C E.b₂ * X ^ 3 + C (3 * E.b₄) * X ^ 2 +
        C (3 * E.b₆) * X + C E.b₈ := by
      rw [WeierstrassCurve.Ψ₃]
      simp only [map_mul, map_ofNat]
    rw [← h1, hprod, Fin.prod_univ_four]
    simp only [x0, x1, x2, x3, e1, e2, e3, e4, map_add, map_sub, map_mul, map_neg, map_ofNat]
    ring
  have hc3 : E.b₂ = -3 * e1 := by
    have h := congrArg (fun p => Polynomial.coeff p 3) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hc2 : 3 * E.b₄ = 3 * e2 := by
    have h := congrArg (fun p => Polynomial.coeff p 2) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hc1 : 3 * E.b₆ = -3 * e3 := by
    have h := congrArg (fun p => Polynomial.coeff p 1) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hc0 : E.b₈ = 3 * e4 := by
    have h := congrArg (fun p => Polynomial.coeff p 0) hpoly
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, mul_zero, mul_one, zero_add, add_zero] at h
    exact h
  have hb4 : E.b₄ = e2 := mul_left_cancel₀ h3 hc2
  have hb6 : E.b₆ = -e3 := mul_left_cancel₀ h3 (by linear_combination hc1)
  have hrel : E.b₂ * E.b₆ - E.b₄ ^ 2 - 4 * E.b₈ = 0 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [hc3, hb4, hb6, hc0] at hrel
  rw [WeierstrassCurve.Δ, hc3, hb4, hb6, hc0]
  set u : K := (x0 - x1) * (x2 - x3)
  set v : K := (x0 - x2) * (x3 - x1)
  set w : K := (x0 - x3) * (x1 - x2)
  have hsum : u + v + w = 0 := by dsimp [u, v, w]; ring
  have hprod_uvw : u * v * w = -vand4 xs := by dsimp [u, v, w, vand4, x0, x1, x2, x3]; ring
  have hI : u ^ 2 + u * v + v ^ 2 = 0 := by
    have h1 : u ^ 2 + u * v + v ^ 2 = -((-3 * e1) * (-e3) - e2 ^ 2 - 4 * (3 * e4)) := by
      dsimp [u, v, e1, e2, e3, e4]; ring
    rw [h1, hrel, neg_zero]
  have hJ : (u - v) * (v - w) * (w - u) =
      -(-3 * e1) ^ 2 * (3 * e4) - 8 * e2 ^ 3 - 27 * (-e3) ^ 2 +
        9 * (-3 * e1) * e2 * (-e3) := by
    have h1 : (u - v) * (v - w) * (w - u) -
        (-(-3 * e1) ^ 2 * (3 * e4) - 8 * e2 ^ 3 - 27 * (-e3) ^ 2 +
          9 * (-3 * e1) * e2 * (-e3)) =
        -6 * ((-3 * e1) * (-e3) - e2 ^ 2 - 4 * (3 * e4)) * e2 := by
      dsimp [u, v, w, e1, e2, e3, e4]; ring
    rw [hrel] at h1
    linear_combination h1
  rw [← hJ]
  have hw_eq : w = -(u + v) := by linear_combination hsum
  have hD_eq : vand4 xs = -u * v * w := by linear_combination -hprod_uvw.symm
  rw [hD_eq, hw_eq]
  have hfinal : 27 * (-u * v * -(u + v)) ^ 2 +
      ((u - v) * (v - -(u + v)) * (-(u + v) - u)) ^ 2 =
      4 * (u ^ 2 + u * v + v ^ 2) ^ 3 := by ring
  rw [hfinal, hI]
  ring

end GL2LinePerm

section IntegralityAndReduction

private lemma prime_dvd_rad_iff {Δ : ℤ} (hΔ : Δ ≠ 0) {p : ℕ} (hp : p.Prime) :
    p ∣ (∏ q ∈ Δ.natAbs.primeFactors, q) ↔ (p : ℤ) ∣ Δ := by
  have hne : Δ.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔ
  rw [Int.natCast_dvd]
  constructor
  · intro h
    rw [hp.prime.dvd_finsetProd_iff] at h
    obtain ⟨q, hq, hpq⟩ := h
    have hq' : q.Prime := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq').mp hpq
    subst heq
    exact Nat.dvd_of_mem_primeFactors hq
  · intro h
    exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, h, hne⟩)

private lemma isIntegral_three_mul_root_Ψ₃ {L : Type*} [Field L] [CharZero L]
    (W : WeierstrassCurve ℤ) {x : L} (hx : (W.baseChange L).Ψ₃.eval x = 0) :
    IsIntegral ℤ (3 * x) := by
  refine ⟨X ^ 4 + (C W.b₂ * X ^ 3 + (C (9 * W.b₄) * X ^ 2 + (C (27 * W.b₆) * X + C (27 * W.b₈)))),
    ?_, ?_⟩
  · exact (Polynomial.monic_X_pow 4).add_of_left (by compute_degree!)
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
    simp only [eq_intCast]
    rw [WeierstrassCurve.Ψ₃] at hx
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
      WeierstrassCurve.map_b₈, eq_intCast] at hx
    push_cast
    linear_combination 27 * hx

private lemma isIntegral_nine_mul_y {L : Type*} [Field L] [CharZero L]
    (W : WeierstrassCurve ℤ) {x y : L} (hx : (W.baseChange L).Ψ₃.eval x = 0)
    (heq : (W.baseChange L).toAffine.Equation x y) :
    IsIntegral ℤ (9 * y) := by
  have hx_int : IsIntegral ℤ (3 * x) := isIntegral_three_mul_root_Ψ₃ W hx
  let O := integralClosure ℤ L
  let x' : O := ⟨3 * x, hx_int⟩
  have hy_O : IsIntegral O (9 * y) := by
    let c1 : O := ((3 * W.a₁ : ℤ) : O) * x' + ((9 * W.a₃ : ℤ) : O)
    let c0 : O := -(((3 : ℤ) : O) * x' ^ 3 + ((9 * W.a₂ : ℤ) : O) * x' ^ 2 +
      ((27 * W.a₄ : ℤ) : O) * x' + ((81 * W.a₆ : ℤ) : O))
    refine ⟨X ^ 2 + (C c1 * X + C c0), ?_, ?_⟩
    · exact (Polynomial.monic_X_pow 2).add_of_left (by compute_degree!)
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_X_pow, Polynomial.eval₂_X]
      change (9 * y) ^ 2 + ((c1 : L) * (9 * y) + (c0 : L)) = 0
      have hc1 : (c1 : L) = ((3 * W.a₁ : ℤ) : L) * (3 * x) + ((9 * W.a₃ : ℤ) : L) := by
        change O.val c1 = _
        simp [c1, x']
        push_cast; rfl
      have hc0 : (c0 : L) = -(((3 : ℤ) : L) * (3 * x) ^ 3 + ((9 * W.a₂ : ℤ) : L) * (3 * x) ^ 2 +
          ((27 * W.a₄ : ℤ) : L) * (3 * x) + ((81 * W.a₆ : ℤ) : L)) := by
        change O.val c0 = _
        simp [c0, x']
        push_cast; rfl
      rw [hc1, hc0]
      rw [WeierstrassCurve.Affine.equation_iff] at heq
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
        WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast] at heq
      push_cast
      linear_combination 81 * heq
  exact isIntegral_trans (R := ℤ) (A := O) (9 * y) hy_O

private lemma exists_frobenius_lift (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (p : ℕ) (hp : p.Prime) :
    let O := integralClosure ℤ L
    let pI : Ideal ℤ := Ideal.span {(p : ℤ)}
    ∃ (P : Ideal O), P.IsMaximal ∧ P.LiesOver pI ∧ ((p : ℤ) : O) ∈ P ∧
      ∃ σ : L ≃ₐ[ℚ] L, ∀ x : O, ∃ y : O, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P := by
  intro O pI
  have : Fact p.Prime := ⟨hp⟩
  have hpI_max : pI.IsMaximal := by
    apply PrincipalIdealRing.isMaximal_of_irreducible
    exact (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible
  have : pI.IsMaximal := hpI_max
  have hinj : Function.Injective (algebraMap ℤ O) := by
    intro a b h
    have hL : ((algebraMap ℤ O a : O) : L) = ((algebraMap ℤ O b : O) : L) := congrArg Subtype.val h
    simpa using hL
  have hker : RingHom.ker (algebraMap ℤ O) ≤ pI := by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    exact bot_le
  obtain ⟨P, hP_max, hP_comap⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := O) pI hker
  have hP_over : P.LiesOver pI := ⟨hP_comap.symm⟩
  have : P.IsMaximal := hP_max
  have : P.LiesOver pI := hP_over
  have : IsFractionRing O L := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ L O
  have : IsGaloisGroup (L ≃ₐ[ℚ] L) ℤ O := IsGaloisGroup.of_isFractionRing (L ≃ₐ[ℚ] L) ℤ O ℚ L
  have : Module.Finite ℤ O := IsIntegralClosure.finite ℤ ℚ L O
  letI : Field (O ⧸ P) := Ideal.Quotient.field P
  have hp_mem : ((p : ℤ) : O) ∈ P := by
    rw [Ideal.liesOver_iff] at hP_over
    have : (p : ℤ) ∈ pI := Ideal.subset_span rfl
    rw [hP_over] at this
    exact this
  have hchar : CharP (O ⧸ P) p := by
    refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
    change Ideal.Quotient.mk P ((p : ℕ) : O) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simpa using hp_mem
  have : CharP (O ⧸ P) p := hchar
  have : Finite (ℤ ⧸ pI) := by
    have e : (ℤ ⧸ pI) ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
    exact Finite.of_equiv (ZMod p) e.symm.toEquiv
  have : Module.Finite ℤ (O ⧸ P) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ P).toLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (ℤ ⧸ pI) (O ⧸ P) :=
    Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ pI) (O ⧸ P)
  have : Finite (O ⧸ P) := Module.finite_of_finite (ℤ ⧸ pI)
  have hfrob_bij : Function.Bijective (frobenius (O ⧸ P) p) :=
    ⟨(frobenius (O ⧸ P) p).injective,
      Finite.injective_iff_surjective.mp (frobenius (O ⧸ P) p).injective⟩
  let frobRing : (O ⧸ P) ≃+* (O ⧸ P) := RingEquiv.ofBijective (frobenius (O ⧸ P) p) hfrob_bij
  let frobAlg : (O ⧸ P) ≃ₐ[ℤ ⧸ pI] (O ⧸ P) :=
    { frobRing with
      commutes' := fun r => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
        change (algebraMap (ℤ ⧸ pI) (O ⧸ P) (Ideal.Quotient.mk pI z)) ^ p = _
        have heq : algebraMap (ℤ ⧸ pI) (O ⧸ P) (Ideal.Quotient.mk pI z) = (z : O ⧸ P) := by
          rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
          simp
        rw [heq]
        have hz : ZMod.castHom dvd_rfl (O ⧸ P) (z : ZMod p) = (z : O ⧸ P) := by simp
        rw [← hz, ← map_pow, ZMod.pow_card] }
  obtain ⟨σ, hσ⟩ := Ideal.Quotient.stabilizerHom_surjective (G := L ≃ₐ[ℚ] L) pI P frobAlg
  refine ⟨P, hP_max, hP_over, hp_mem, σ.val, fun x => ?_⟩
  refine ⟨σ.val • x, rfl, ?_⟩
  have hmk : Ideal.Quotient.mk P (σ.val • x) = (Ideal.Quotient.mk P x) ^ p :=
    AlgEquiv.congr_fun hσ (Ideal.Quotient.mk P x)
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, hmk, sub_self]

private lemma red_Ψ₃_prod_and_inj
    (W : WeierstrassCurve ℤ)
    (L : Subfield ℂ)
    (rxL : Fin 4 → L)
    (hrxL_root : ∀ i : Fin 4, (W.baseChange L).Ψ₃.eval (rxL i) = 0)
    (hΨ₃L_prod : (W.baseChange L).Ψ₃ = C (3 : L) * ∏ i : Fin 4, (X - C (rxL i)))
    (k : Type) [Field k]
    (mkP : integralClosure ℤ L →+* k)
    (h3k : (3 : k) ≠ 0)
    (hΔk : (W.map (Int.castRingHom k)).Δ ≠ 0) :
    let rxK : Fin 4 → k := fun i =>
      (3 : k)⁻¹ * mkP ⟨3 * rxL i, isIntegral_three_mul_root_Ψ₃ W (hrxL_root i)⟩
    (W.map (Int.castRingHom k)).Ψ₃ = C (3 : k) * ∏ i : Fin 4, (X - C (rxK i)) ∧
      Function.Injective rxK := by
  intro rxK
  let O := integralClosure ℤ L
  have h3L : (3 : L) ≠ 0 := by norm_num
  have h27k : (27 : k) ≠ 0 := by
    have : (27 : k) = (3 : k) ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h3k
  have hmk_int : ∀ z : ℤ, mkP (z : O) = (z : k) := fun z => map_intCast mkP z
  have hO_poly : (∏ i : Fin 4, (X - C (⟨3 * rxL i, isIntegral_three_mul_root_Ψ₃ W (hrxL_root i)⟩ : O))) =
      X ^ 4 + C (W.b₂ : O) * X ^ 3 + C ((9 * W.b₄ : ℤ) : O) * X ^ 2 +
        C ((27 * W.b₆ : ℤ) : O) * X + C ((27 * W.b₈ : ℤ) : O) := by
    apply Polynomial.map_injective (algebraMap O L) Subtype.val_injective
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    have h1 := congrArg (fun f : L[X] => C (27 : L) * f.comp (C (3 : L)⁻¹ * X)) hΨ₃L_prod
    rw [WeierstrassCurve.Ψ₃] at h1
    simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      Polynomial.pow_comp, Polynomial.ofNat_comp, Polynomial.sub_comp, Fin.prod_univ_four] at h1
    have hC3 : C (3 : L) * C (3 : L)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h3L, map_one]
    have hC27 : C (27 : L) = C (3 : L) ^ 3 := by rw [← map_pow]; norm_num
    have hC9 : C (9 : L) = C (3 : L) ^ 2 := by rw [← map_pow]; norm_num
    have h3C : (3 : L[X]) = C (3 : L) := (map_ofNat C 3).symm
    have hfac : ∀ r : L, C (3 : L) * (C (3 : L)⁻¹ * X - C r) = X - C (3 * r) := fun r => by
      rw [mul_sub, ← mul_assoc, hC3, one_mul, ← map_mul]
    have hrhs : C (27 : L) * (C (3 : L) *
        ((C (3 : L)⁻¹ * X - C (rxL 0)) * (C (3 : L)⁻¹ * X - C (rxL 1)) *
          (C (3 : L)⁻¹ * X - C (rxL 2)) * (C (3 : L)⁻¹ * X - C (rxL 3)))) =
        (X - C (3 * rxL 0)) * (X - C (3 * rxL 1)) *
          (X - C (3 * rxL 2)) * (X - C (3 * rxL 3)) := by
      rw [hC27]
      calc C (3 : L) ^ 3 * (C (3 : L) *
            ((C (3 : L)⁻¹ * X - C (rxL 0)) * (C (3 : L)⁻¹ * X - C (rxL 1)) *
              (C (3 : L)⁻¹ * X - C (rxL 2)) * (C (3 : L)⁻¹ * X - C (rxL 3))))
          = (C (3 : L) * (C (3 : L)⁻¹ * X - C (rxL 0))) *
              (C (3 : L) * (C (3 : L)⁻¹ * X - C (rxL 1))) *
              (C (3 : L) * (C (3 : L)⁻¹ * X - C (rxL 2))) *
              (C (3 : L) * (C (3 : L)⁻¹ * X - C (rxL 3))) := by ring
        _ = _ := by simp only [hfac]
    have hlhs : C (27 : L) * (3 * (C (3 : L)⁻¹ * X) ^ 4 +
        C (W.baseChange L).b₂ * (C (3 : L)⁻¹ * X) ^ 3 +
        3 * C (W.baseChange L).b₄ * (C (3 : L)⁻¹ * X) ^ 2 +
        3 * C (W.baseChange L).b₆ * (C (3 : L)⁻¹ * X) +
        C (W.baseChange L).b₈) =
        X ^ 4 + C (W.baseChange L).b₂ * X ^ 3 + C (9 : L) * C (W.baseChange L).b₄ * X ^ 2 +
          C (27 : L) * C (W.baseChange L).b₆ * X + C (27 : L) * C (W.baseChange L).b₈ := by
      rw [hC27, hC9, h3C]
      calc C (3 : L) ^ 3 * (C (3 : L) * (C (3 : L)⁻¹ * X) ^ 4 +
            C (W.baseChange L).b₂ * (C (3 : L)⁻¹ * X) ^ 3 +
            C (3 : L) * C (W.baseChange L).b₄ * (C (3 : L)⁻¹ * X) ^ 2 +
            C (3 : L) * C (W.baseChange L).b₆ * (C (3 : L)⁻¹ * X) +
            C (W.baseChange L).b₈)
          = (C (3 : L) * C (3 : L)⁻¹) ^ 4 * X ^ 4 +
            (C (3 : L) * C (3 : L)⁻¹) ^ 3 * C (W.baseChange L).b₂ * X ^ 3 +
            (C (3 : L) * C (3 : L)⁻¹) ^ 2 * C (3 : L) ^ 2 * C (W.baseChange L).b₄ * X ^ 2 +
            (C (3 : L) * C (3 : L)⁻¹) * C (3 : L) ^ 3 * C (W.baseChange L).b₆ * X +
            C (3 : L) ^ 3 * C (W.baseChange L).b₈ := by ring
        _ = _ := by rw [hC3]; ring
    have hres : (X - C (3 * rxL 0)) * (X - C (3 * rxL 1)) *
        (X - C (3 * rxL 2)) * (X - C (3 * rxL 3)) =
        X ^ 4 + C (W.baseChange L).b₂ * X ^ 3 + C (9 : L) * C (W.baseChange L).b₄ * X ^ 2 +
          C (27 : L) * C (W.baseChange L).b₆ * X + C (27 : L) * C (W.baseChange L).b₈ := by
      rw [← hrhs]
      trans (C (27 : L) * (3 * (C (3 : L)⁻¹ * X) ^ 4 +
        C (W.baseChange L).b₂ * (C (3 : L)⁻¹ * X) ^ 3 +
        3 * C (W.baseChange L).b₄ * (C (3 : L)⁻¹ * X) ^ 2 +
        3 * C (W.baseChange L).b₆ * (C (3 : L)⁻¹ * X) +
        C (W.baseChange L).b₈))
      · exact h1.symm
      · exact hlhs
    rw [Fin.prod_univ_four]
    have halg_int : ∀ z : ℤ, algebraMap O L (z : O) = (z : L) := fun z =>
      map_intCast (algebraMap O L) z
    have halg_rx : ∀ i : Fin 4,
        algebraMap O L (⟨3 * rxL i, isIntegral_three_mul_root_Ψ₃ W (hrxL_root i)⟩ : O) =
          3 * rxL i := fun _ => rfl
    simp only [halg_int, halg_rx, Int.cast_mul, Int.cast_ofNat]
    simp only [← map_mul, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂,
      WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast] at hres
    exact hres
  have hk_poly := congrArg (Polynomial.map mkP) hO_poly
  simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, hmk_int] at hk_poly
  have hk_comp := congrArg (fun f : k[X] => C ((27 : k)⁻¹) * f.comp (C (3 : k) * X)) hk_poly
  simp only [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_comp, Fin.prod_univ_four] at hk_comp
  have h27eq : (27 : k) = (3 : k) ^ 3 := by norm_num
  have hC27k : C (27 : k)⁻¹ * C (3 : k) ^ 3 = 1 := by
    rw [← map_pow, ← h27eq, ← map_mul, inv_mul_cancel₀ h27k, map_one]
  have hC9k : C (9 : k) = C (3 : k) ^ 2 := by rw [← map_pow]; norm_num
  have hC27k' : C (27 : k) = C (3 : k) ^ 3 := by rw [← map_pow]; norm_num
  have h3Ck : (3 : k[X]) = C (3 : k) := (map_ofNat C 3).symm
  have hlhs : C (27 : k)⁻¹ *
      ((C (3 : k) * X - C (mkP ⟨3 * rxL 0, isIntegral_three_mul_root_Ψ₃ W (hrxL_root 0)⟩)) *
       (C (3 : k) * X - C (mkP ⟨3 * rxL 1, isIntegral_three_mul_root_Ψ₃ W (hrxL_root 1)⟩)) *
       (C (3 : k) * X - C (mkP ⟨3 * rxL 2, isIntegral_three_mul_root_Ψ₃ W (hrxL_root 2)⟩)) *
       (C (3 : k) * X - C (mkP ⟨3 * rxL 3, isIntegral_three_mul_root_Ψ₃ W (hrxL_root 3)⟩))) =
      C (3 : k) * ((X - C (rxK 0)) * (X - C (rxK 1)) * (X - C (rxK 2)) * (X - C (rxK 3))) := by
    have hfac : ∀ i : Fin 4,
        C (3 : k) * X - C (mkP ⟨3 * rxL i, isIntegral_three_mul_root_Ψ₃ W (hrxL_root i)⟩) =
          C (3 : k) * (X - C (rxK i)) := fun i => by
      simp only [rxK, mul_sub, ← map_mul, mul_inv_cancel_left₀ h3k]
    simp only [hfac]
    calc C (27 : k)⁻¹ * ((C (3 : k) * (X - C (rxK 0))) * (C (3 : k) * (X - C (rxK 1))) *
          (C (3 : k) * (X - C (rxK 2))) * (C (3 : k) * (X - C (rxK 3))))
        = (C (27 : k)⁻¹ * C (3 : k) ^ 3) * (C (3 : k) *
            ((X - C (rxK 0)) * (X - C (rxK 1)) * (X - C (rxK 2)) * (X - C (rxK 3)))) := by ring
      _ = _ := by rw [hC27k, one_mul]
  have hrhs : C (27 : k)⁻¹ *
      ((C (3 : k) * X) ^ 4 + C (W.b₂ : k) * (C (3 : k) * X) ^ 3 +
        C ((9 * W.b₄ : ℤ) : k) * (C (3 : k) * X) ^ 2 +
        C ((27 * W.b₆ : ℤ) : k) * (C (3 : k) * X) +
        C ((27 * W.b₈ : ℤ) : k)) = (W.map (Int.castRingHom k)).Ψ₃ := by
    rw [WeierstrassCurve.Ψ₃]
    simp only [WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
      WeierstrassCurve.map_b₈, eq_intCast, Int.cast_mul, Int.cast_ofNat, map_mul]
    rw [hC9k, hC27k', h3Ck]
    calc C (27 : k)⁻¹ * ((C (3 : k) * X) ^ 4 + C (W.b₂ : k) * (C (3 : k) * X) ^ 3 +
          C (3 : k) ^ 2 * C (W.b₄ : k) * (C (3 : k) * X) ^ 2 +
          C (3 : k) ^ 3 * C (W.b₆ : k) * (C (3 : k) * X) +
          C (3 : k) ^ 3 * C (W.b₈ : k))
        = (C (27 : k)⁻¹ * C (3 : k) ^ 3) *
            (C (3 : k) * X ^ 4 + C (W.b₂ : k) * X ^ 3 + C (3 : k) * C (W.b₄ : k) * X ^ 2 +
              C (3 : k) * C (W.b₆ : k) * X + C (W.b₈ : k)) := by ring
      _ = _ := by rw [hC27k, one_mul]
  have hprod : (W.map (Int.castRingHom k)).Ψ₃ = C (3 : k) * ∏ i : Fin 4, (X - C (rxK i)) := by
    rw [Fin.prod_univ_four, ← hlhs, hk_comp, hrhs]
  refine ⟨hprod, ?_⟩
  have hsepK := separable_Ψ₃ (W.map (Int.castRingHom k)) h3k hΔk
  rw [hprod] at hsepK
  have hnodup : (C (3 : k) * ∏ i : Fin 4, (X - C (rxK i))).roots.Nodup :=
    Polynomial.nodup_roots hsepK
  have hroots_eq : (C (3 : k) * ∏ i : Fin 4, (X - C (rxK i))).roots =
      (Finset.univ : Finset (Fin 4)).val.map rxK := by
    rw [Polynomial.roots_C_mul _ h3k, Polynomial.roots_prod]
    · simp [Polynomial.roots_X_sub_C]
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero (rxK i)
  rw [hroots_eq] at hnodup
  intro i j hij
  have hpair := (Multiset.nodup_map_iff_inj_on (Finset.univ : Finset (Fin 4)).nodup).mp hnodup
  exact hpair i (Finset.mem_univ i) j (Finset.mem_univ j) hij

private lemma red_add_coords_of_X_ne
    (W : WeierstrassCurve ℤ)
    (L : Subfield ℂ)
    (k : Type) [Field k]
    (mkP : integralClosure ℤ L →+* k)
    (h3k : (3 : k) ≠ 0)
    (x₁ y₁ x₂ y₂ : L)
    (h₁ : (W.baseChange L).toAffine.Nonsingular x₁ y₁)
    (h₂ : (W.baseChange L).toAffine.Nonsingular x₂ y₂)
    (hx₁ : (W.baseChange L).Ψ₃.eval x₁ = 0)
    (hx₂ : (W.baseChange L).Ψ₃.eval x₂ = 0)
    (hx_ne : x₁ ≠ x₂)
    (hsum_tor : (3 : ℕ) • (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) = 0)
    (hΔL : (W.baseChange L).Δ ≠ 0)
    (hrx_ne : (3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩ ≠
      (3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩) :
    let ℓL := (W.baseChange L).toAffine.slope x₁ x₂ y₁ y₂
    let x₃ := (W.baseChange L).toAffine.addX x₁ x₂ ℓL
    let y₃ := (W.baseChange L).toAffine.addY x₁ x₂ y₁ ℓL
    let h₃ := WeierstrassCurve.Affine.nonsingular_add h₁ h₂ (fun hxy => hx_ne hxy.1)
    let hx₃ := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₃).mp
      (by rw [← WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hx_ne]; exact hsum_tor)
    let rx₁ : k := (3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩
    let rx₂ : k := (3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩
    let rx₃ : k := (3 : k)⁻¹ * mkP ⟨3 * x₃, isIntegral_three_mul_root_Ψ₃ W hx₃⟩
    let ry₁ : k := (9 : k)⁻¹ * mkP ⟨9 * y₁, isIntegral_nine_mul_y W hx₁ h₁.1⟩
    let ry₂ : k := (9 : k)⁻¹ * mkP ⟨9 * y₂, isIntegral_nine_mul_y W hx₂ h₂.1⟩
    let ry₃ : k := (9 : k)⁻¹ * mkP ⟨9 * y₃, isIntegral_nine_mul_y W hx₃ h₃.1⟩
    let Ek := W.map (Int.castRingHom k)
    rx₃ = Ek.toAffine.addX rx₁ rx₂ (Ek.toAffine.slope rx₁ rx₂ ry₁ ry₂) ∧
      ry₃ = Ek.toAffine.addY rx₁ rx₂ ry₁ (Ek.toAffine.slope rx₁ rx₂ ry₁ ry₂) := by
  intro ℓL x₃ y₃ h₃ hx₃ rx₁ rx₂ rx₃ ry₁ ry₂ ry₃ Ek
  let O := integralClosure ℤ L
  have h9k : (9 : k) ≠ 0 := by
    have : (9 : k) = (3 : k) ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h3k
  have h27k : (27 : k) ≠ 0 := by
    have : (27 : k) = (3 : k) ^ 3 := by norm_num
    rw [this]; exact pow_ne_zero 3 h3k
  have h81k : (81 : k) ≠ 0 := by
    have : (81 : k) = (3 : k) ^ 4 := by norm_num
    rw [this]; exact pow_ne_zero 4 h3k
  have hmk_int : ∀ z : ℤ, mkP (z : O) = (z : k) := fun z => map_intCast mkP z
  have hℓL : ℓL = (y₁ - y₂) / (x₁ - x₂) := by
    simp only [ℓL, WeierstrassCurve.Affine.slope, if_neg hx_ne]
  have hx₃_def : x₃ = ℓL ^ 2 + (W.a₁ : L) * ℓL - (W.a₂ : L) - x₁ - x₂ := by
    simp [x₃, WeierstrassCurve.Affine.addX, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂]
  have hy₃_def : y₃ = -(ℓL * (x₃ - x₁) + y₁) - (W.a₁ : L) * x₃ - (W.a₃ : L) := by
    simp [y₃, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.baseChange,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃]
    rw [hx₃_def]
  set A₁ : O := ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩
  set A₂ : O := ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩
  set A₃ : O := ⟨3 * x₃, isIntegral_three_mul_root_Ψ₃ W hx₃⟩
  set B₁ : O := ⟨9 * y₁, isIntegral_nine_mul_y W hx₁ h₁.1⟩
  set B₂ : O := ⟨9 * y₂, isIntegral_nine_mul_y W hx₂ h₂.1⟩
  set B₃ : O := ⟨9 * y₃, isIntegral_nine_mul_y W hx₃ h₃.1⟩
  have hsub_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx_ne
  have hO_x₃ : ((3 : ℤ) : O) * (A₁ - A₂) ^ 2 * A₃ =
      (B₁ - B₂) ^ 2 + ((3 * W.a₁ : ℤ) : O) * (B₁ - B₂) * (A₁ - A₂) -
        ((9 * W.a₂ : ℤ) : O) * (A₁ - A₂) ^ 2 - ((3 : ℤ) : O) * (A₁ - A₂) ^ 2 * (A₁ + A₂) := by
    apply Subtype.ext
    change ((3 : ℤ) : L) * (3 * x₁ - 3 * x₂) ^ 2 * (3 * x₃) =
      (9 * y₁ - 9 * y₂) ^ 2 + ((3 * W.a₁ : ℤ) : L) * (9 * y₁ - 9 * y₂) * (3 * x₁ - 3 * x₂) -
        ((9 * W.a₂ : ℤ) : L) * (3 * x₁ - 3 * x₂) ^ 2 -
        ((3 : ℤ) : L) * (3 * x₁ - 3 * x₂) ^ 2 * (3 * x₁ + 3 * x₂)
    rw [hx₃_def, hℓL]
    push_cast
    field_simp [hsub_ne]
    ring
  have hO_y₃ : (A₁ - A₂) * B₃ =
      -(A₁ - A₂) * B₁ - (B₁ - B₂) * (A₃ - A₁) -
        ((3 * W.a₁ : ℤ) : O) * (A₁ - A₂) * A₃ - ((9 * W.a₃ : ℤ) : O) * (A₁ - A₂) := by
    apply Subtype.ext
    change (3 * x₁ - 3 * x₂) * (9 * y₃) =
      -(3 * x₁ - 3 * x₂) * (9 * y₁) - (9 * y₁ - 9 * y₂) * (3 * x₃ - 3 * x₁) -
        ((3 * W.a₁ : ℤ) : L) * (3 * x₁ - 3 * x₂) * (3 * x₃) -
        ((9 * W.a₃ : ℤ) : L) * (3 * x₁ - 3 * x₂)
    rw [hy₃_def, hℓL]
    push_cast
    field_simp [hsub_ne]
    ring
  have hA₁ : mkP A₁ = 3 * rx₁ := by simp [rx₁, A₁, mul_inv_cancel_left₀ h3k]
  have hA₂ : mkP A₂ = 3 * rx₂ := by simp [rx₂, A₂, mul_inv_cancel_left₀ h3k]
  have hA₃ : mkP A₃ = 3 * rx₃ := by simp [rx₃, A₃, mul_inv_cancel_left₀ h3k]
  have hB₁ : mkP B₁ = 9 * ry₁ := by simp [ry₁, B₁, mul_inv_cancel_left₀ h9k]
  have hB₂ : mkP B₂ = 9 * ry₂ := by simp [ry₂, B₂, mul_inv_cancel_left₀ h9k]
  have hB₃ : mkP B₃ = 9 * ry₃ := by simp [ry₃, B₃, mul_inv_cancel_left₀ h9k]
  have hsub_k_ne : rx₁ - rx₂ ≠ 0 := sub_ne_zero.mpr hrx_ne
  have hkx₃ : rx₃ = Ek.toAffine.addX rx₁ rx₂ (Ek.toAffine.slope rx₁ rx₂ ry₁ ry₂) := by
    have hk := congrArg mkP hO_x₃
    simp only [map_sub, map_add, map_mul, map_pow, hmk_int,
      hA₁, hA₂, hA₃, hB₁, hB₂] at hk
    push_cast at hk
    rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope, if_neg hrx_ne]
    simp only [Ek, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, eq_intCast]
    field_simp [hsub_k_ne]
    apply mul_left_cancel₀ h81k
    linear_combination hk
  have hky₃ : ry₃ = Ek.toAffine.addY rx₁ rx₂ ry₁ (Ek.toAffine.slope rx₁ rx₂ ry₁ ry₂) := by
    have hk := congrArg mkP hO_y₃
    simp only [map_sub, map_add, map_mul, map_neg, hmk_int,
      hA₁, hA₂, hA₃, hB₁, hB₂, hB₃] at hk
    push_cast at hk
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
      WeierstrassCurve.Affine.negAddY, ← hkx₃, WeierstrassCurve.Affine.slope, if_neg hrx_ne]
    simp only [Ek, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, eq_intCast]
    field_simp [hsub_k_ne]
    apply mul_left_cancel₀ h27k
    linear_combination hk
  exact ⟨hkx₃, hky₃⟩

private lemma good_reduction_core
    (W : WeierstrassCurve ℤ)
    (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρbar : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (eL : (Fin 2 → ZMod 3) → (W.baseChange L).toAffine.Point)
    (heL_inj : Function.Injective eL)
    (heL_add : ∀ u v, eL (u + v) = eL u + eL v)
    (heL_tor : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, eL v = Q)
    (hact : ∀ (σ : L ≃ₐ[ℚ] L) (v : Fin 2 → ZMod 3),
      eL ((ρbar σ).1.mulVec v) = WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v))
    (hfix_gen : ∀ τ : L ≃ₐ[ℚ] L,
      (∀ v : Fin 2 → ZMod 3, WeierstrassCurve.Affine.Point.map τ.toAlgHom (eL v) = eL v) → τ = 1)
    (rxL : Fin 4 → L)
    (hrxL_eq : ∀ i : Fin 4, ∃ y h, eL (lineRep i) = .some (rxL i) y h)
    (hrxL_root : ∀ i : Fin 4, (W.baseChange L).Ψ₃.eval (rxL i) = 0)
    (hΨ₃L_prod : (W.baseChange L).Ψ₃ = C (3 : L) * ∏ i : Fin 4, (X - C (rxL i)))
    (hΔL : (W.baseChange L).Δ ≠ 0)
    (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hpΔ : ¬ ((p : ℤ) ∣ W.Δ))
    (P : Ideal (integralClosure ℤ L))
    (σ : L ≃ₐ[ℚ] L)
    (hσ_frob : ∀ x : integralClosure ℤ L,
      ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P)
    (k : Type) [Field k] [CharP k p]
    (mkP : integralClosure ℤ L →+* k)
    (hmk_zero : ∀ x : integralClosure ℤ L, x ∈ P → mkP x = 0) :
    (∀ τ : L ≃ₐ[ℚ] L,
      (∀ x : integralClosure ℤ L,
        ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
    ∃ (ι : ZMod p →+* k)
      (e : (Fin 2 → ZMod 3) → ((W.map (Int.castRingHom (ZMod p))).map ι).toAffine.Point),
      Function.Injective e ∧
      (∀ u v, e (u + v) = e u + e v) ∧
      (∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q) ∧
      (∀ v x y h, e v = .some x y h →
        ∃ h', e ((ρbar σ).1.mulVec v) = .some (x ^ p) (y ^ p) h') := by
  let O := integralClosure ℤ L
  have : Fact p.Prime := ⟨hp⟩
  let ι : ZMod p →+* k := ZMod.castHom dvd_rfl k
  let Ek : WeierstrassCurve k := (W.map (Int.castRingHom (ZMod p))).map ι
  have hEk_eq : Ek = W.map (Int.castRingHom k) := by
    dsimp [Ek]
    rw [WeierstrassCurve.map_map]
    congr 1
    exact RingHom.eq_intCast' _
  have h3L : (3 : L) ≠ 0 := by norm_num
  have h3k : (3 : k) ≠ 0 := by
    intro h0
    have hdiv : p ∣ 3 := (CharP.cast_eq_zero_iff k p 3).mp (by exact_mod_cast h0)
    have : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdiv
    exact hp3 this
  have h9k : (9 : k) ≠ 0 := by
    have : (9 : k) = (3 : k) * (3 : k) := by norm_num
    rw [this]
    exact mul_ne_zero h3k h3k
  have h27k : (27 : k) ≠ 0 := by
    have : (27 : k) = (3 : k) * (9 : k) := by norm_num
    rw [this]
    exact mul_ne_zero h3k h9k
  have h81k : (81 : k) ≠ 0 := by
    have : (81 : k) = (9 : k) * (9 : k) := by norm_num
    rw [this]
    exact mul_ne_zero h9k h9k
  have hΔk : Ek.Δ ≠ 0 := by
    rw [hEk_eq, WeierstrassCurve.map_Δ]
    intro h0
    have h0' : (W.Δ : k) = 0 := h0
    have hdiv : (p : ℤ) ∣ W.Δ := (CharP.intCast_eq_zero_iff k p W.Δ).mp h0'
    exact hpΔ hdiv
  have hmk_int : ∀ z : ℤ, mkP (z : O) = (z : k) := fun z => map_intCast mkP z
  have hmk_eq_of_sub : ∀ a b : O, a - b ∈ P → mkP a = mkP b := by
    intro a b hab
    have h0 : mkP (a - b) = 0 := hmk_zero (a - b) hab
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hred_pt : ∀ (x y : L) (hns : (W.baseChange L).toAffine.Nonsingular x y)
      (hx : (W.baseChange L).Ψ₃.eval x = 0),
      let rx : k := (3 : k)⁻¹ * mkP ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩
      let ry : k := (9 : k)⁻¹ * mkP ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩
      Ek.toAffine.Nonsingular rx ry ∧ Ek.Ψ₃.eval rx = 0 := by
    intro x y hns hx rx ry
    have hrx_mul : (3 : k) * rx = mkP ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ := by
      simp [rx, mul_inv_cancel_left₀ h3k]
    have hry_mul : (9 : k) * ry = mkP ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ := by
      simp [ry, mul_inv_cancel_left₀ h9k]
    have hpsi_k : Ek.Ψ₃.eval rx = 0 := by
      have hO : (⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ : O) ^ 4 +
          (W.b₂ : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ ^ 3 +
          ((9 * W.b₄ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ ^ 2 +
          ((27 * W.b₆ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ +
          ((27 * W.b₈ : ℤ) : O) = 0 := by
        apply Subtype.ext
        rw [WeierstrassCurve.Ψ₃] at hx
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
          WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast] at hx
        change (3 * x) ^ 4 + (W.b₂ : L) * (3 * x) ^ 3 + ((9 * W.b₄ : ℤ) : L) * (3 * x) ^ 2 +
            ((27 * W.b₆ : ℤ) : L) * (3 * x) + ((27 * W.b₈ : ℤ) : L) = 0
        push_cast
        linear_combination 27 * hx
      have hk0 := congrArg mkP hO
      simp only [map_add, map_mul, map_pow, map_zero, hmk_int, ← hrx_mul] at hk0
      push_cast at hk0
      have h27 : (27 : k) * Ek.Ψ₃.eval rx = 0 := by
        rw [hEk_eq, WeierstrassCurve.Ψ₃]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄, WeierstrassCurve.map_b₆,
          WeierstrassCurve.map_b₈, eq_intCast]
        linear_combination hk0
      exact (mul_eq_zero.mp h27).resolve_left h27k
    have heq_k : Ek.toAffine.Equation rx ry := by
      have hO : (⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ : O) ^ 2 +
          ((3 * W.a₁ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ *
            ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ +
          ((9 * W.a₃ : ℤ) : O) * ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ -
          (((3 : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ ^ 3 +
            ((9 * W.a₂ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ ^ 2 +
            ((27 * W.a₄ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ +
            ((81 * W.a₆ : ℤ) : O)) = 0 := by
        apply Subtype.ext
        have heqL := (WeierstrassCurve.Affine.equation_iff x y).mp hns.1
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
          eq_intCast] at heqL
        change (9 * y) ^ 2 + ((3 * W.a₁ : ℤ) : L) * (3 * x) * (9 * y) +
            ((9 * W.a₃ : ℤ) : L) * (9 * y) -
            (((3 : ℤ) : L) * (3 * x) ^ 3 + ((9 * W.a₂ : ℤ) : L) * (3 * x) ^ 2 +
              ((27 * W.a₄ : ℤ) : L) * (3 * x) + ((81 * W.a₆ : ℤ) : L)) = 0
        push_cast
        linear_combination 81 * heqL
      have hk0 := congrArg mkP hO
      simp only [map_sub, map_add, map_mul, map_pow, map_zero, hmk_int,
        ← hrx_mul, ← hry_mul] at hk0
      push_cast at hk0
      rw [hEk_eq, WeierstrassCurve.Affine.equation_iff]
      simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
        WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, eq_intCast]
      have hsub : (81 : k) * (ry ^ 2 + (W.a₁ : k) * rx * ry + (W.a₃ : k) * ry -
          (rx ^ 3 + (W.a₂ : k) * rx ^ 2 + (W.a₄ : k) * rx + (W.a₆ : k))) = 0 := by
        linear_combination hk0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left h81k)
    exact ⟨(Ek.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔk).mp heq_k, hpsi_k⟩
  let redPt (Q : (W.baseChange L).toAffine.Point) (hQ : (3 : ℕ) • Q = 0) : Ek.toAffine.Point :=
    match Q, hQ with
    | 0, _ => 0
    | .some x y hns, hQ =>
      let hx := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns).mp hQ
      .some ((3 : k)⁻¹ * mkP ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩)
        ((9 : k)⁻¹ * mkP ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩)
        (hred_pt x y hns hx).1
  have hred_zero : ∀ h, redPt 0 h = 0 := fun _ => rfl
  have hred_congr : ∀ {Q₁ Q₂ : (W.baseChange L).toAffine.Point} (h₁ : (3 : ℕ) • Q₁ = 0)
      (h₂ : (3 : ℕ) • Q₂ = 0), Q₁ = Q₂ → redPt Q₁ h₁ = redPt Q₂ h₂ := by
    rintro Q _ h₁ h₂ rfl; rfl
  have hred_3 : ∀ Q hQ, (3 : ℕ) • redPt Q hQ = 0 := by
    intro Q hQ
    rcases Q with _ | ⟨x, y, hns⟩
    · exact (congrArg ((3 : ℕ) • ·) (hred_zero hQ)).trans (smul_zero _)
    · exact (three_smul_some_eq_zero_iff Ek hΔk _).mpr
        (hred_pt x y hns ((three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns).mp hQ)).2
  have hred_neg : ∀ Q hQ, redPt (-Q) (by rw [smul_neg, hQ, neg_zero]) = -(redPt Q hQ) := by
    intro Q hQ
    rcases Q with _ | ⟨x, y, hns⟩
    · have h0 : -(WeierstrassCurve.Affine.Point.zero : (W.baseChange L).toAffine.Point) = 0 := neg_zero
      exact (hred_congr (by rw [smul_neg, hQ, neg_zero]) hQ h0).trans (by rw [hred_zero hQ, neg_zero])
    · simp only [WeierstrassCurve.Affine.Point.neg_some, redPt,
        WeierstrassCurve.Affine.Point.some.injEq, true_and]
      have hx := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns).mp hQ
      have hnegO : (⟨9 * (W.baseChange L).toAffine.negY x y,
            isIntegral_nine_mul_y W hx ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr hns).1⟩ : O) =
          -⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ -
            ((3 * W.a₁ : ℤ) : O) * ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ -
            ((9 * W.a₃ : ℤ) : O) := by
        apply Subtype.ext
        change 9 * (W.baseChange L).toAffine.negY x y =
          -(9 * y) - ((3 * W.a₁ : ℤ) : L) * (3 * x) - ((9 * W.a₃ : ℤ) : L)
        rw [WeierstrassCurve.Affine.negY]
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃,
          eq_intCast]
        push_cast
        ring
      have hk := congrArg mkP hnegO
      simp only [map_sub, map_neg, map_mul, hmk_int] at hk
      push_cast at hk
      rw [hk, hEk_eq, WeierstrassCurve.Affine.negY]
      simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, eq_intCast]
      field_simp [h3k, h9k]
      ring
  let rxK : Fin 4 → k := fun i =>
    (3 : k)⁻¹ * mkP ⟨3 * rxL i, isIntegral_three_mul_root_Ψ₃ W (hrxL_root i)⟩
  have hEk_Ψ₃_and_inj := red_Ψ₃_prod_and_inj W L rxL hrxL_root hΨ₃L_prod k mkP h3k (hEk_eq ▸ hΔk)
  have hEk_Ψ₃_prod : Ek.Ψ₃ = C (3 : k) * ∏ i : Fin 4, (X - C (rxK i)) := by
    rw [hEk_eq]; exact hEk_Ψ₃_and_inj.1
  have hrxK_inj : Function.Injective rxK := hEk_Ψ₃_and_inj.2
  have hred_x_ne : ∀ {x₁ y₁ x₂ y₂ : L}
      (h₁ : (W.baseChange L).toAffine.Nonsingular x₁ y₁)
      (h₂ : (W.baseChange L).toAffine.Nonsingular x₂ y₂)
      (hx₁ : (W.baseChange L).Ψ₃.eval x₁ = 0)
      (hx₂ : (W.baseChange L).Ψ₃.eval x₂ = 0),
      x₁ ≠ x₂ →
      (3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩ ≠
        (3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩ := by
    intro x₁ y₁ x₂ y₂ _ _ hx₁ hx₂ hne
    have hmem_rx : ∀ x : L, (W.baseChange L).Ψ₃.eval x = 0 → ∃ i : Fin 4, x = rxL i := by
      intro x hx
      rw [hΨ₃L_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hx
      have h0 := (mul_eq_zero.mp hx).resolve_left h3L
      obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp h0
      exact ⟨i, sub_eq_zero.mp (by simpa using hi)⟩
    obtain ⟨i, rfl⟩ := hmem_rx x₁ hx₁
    obtain ⟨j, rfl⟩ := hmem_rx x₂ hx₂
    have hij : i ≠ j := fun h => hne (congrArg rxL h)
    exact fun h => hij (hrxK_inj h)
  have hred_inj : ∀ Q₁ hQ₁ Q₂ hQ₂, redPt Q₁ hQ₁ = redPt Q₂ hQ₂ → Q₁ = Q₂ := by
    intro Q₁ hQ₁ Q₂ hQ₂ hEq
    rcases Q₁ with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q₂ with _ | ⟨x₂, y₂, h₂⟩
    · rfl
    · simp [redPt] at hEq
    · simp [redPt] at hEq
    · have hx₁ := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₁).mp hQ₁
      have hx₂ := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₂).mp hQ₂
      have hrx_eq : (3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩ =
          (3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩ :=
        (WeierstrassCurve.Affine.Point.some.inj hEq).1
      have hx_eq : x₁ = x₂ := by
        by_contra hne
        exact hred_x_ne h₁ h₂ hx₁ hx₂ hne hrx_eq
      rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h₁) (h₂ := h₂)).mp hx_eq with hsame | hneg
      · exact hsame
      · exfalso
        have hred_eq_neg : redPt (.some x₁ y₁ h₁) hQ₁ = -(redPt (.some x₁ y₁ h₁) hQ₁) := by
          calc redPt (.some x₁ y₁ h₁) hQ₁
              = redPt (-(.some x₂ y₂ h₂)) (by rw [smul_neg, hQ₂, neg_zero]) :=
                hred_congr hQ₁ (by rw [smul_neg, hQ₂, neg_zero]) hneg
            _ = -(redPt (.some x₂ y₂ h₂) hQ₂) := hred_neg (.some x₂ y₂ h₂) hQ₂
            _ = -(redPt (.some x₁ y₁ h₁) hQ₁) := by rw [hEq]
        have h2zero : redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₁ y₁ h₁) hQ₁ = 0 :=
          add_eq_zero_iff_eq_neg.mpr hred_eq_neg
        have h3zero := hred_3 (.some x₁ y₁ h₁) hQ₁
        have hzero : redPt (.some x₁ y₁ h₁) hQ₁ = 0 := by
          have : (3 : ℕ) • redPt (.some x₁ y₁ h₁) hQ₁ =
              (redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₁ y₁ h₁) hQ₁) +
                redPt (.some x₁ y₁ h₁) hQ₁ := by
            rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
          rw [this, h2zero, zero_add] at h3zero
          exact h3zero
        simp [redPt] at hzero
  have hred_add : ∀ Q₁ hQ₁ Q₂ hQ₂,
      redPt (Q₁ + Q₂) (by rw [smul_add, hQ₁, hQ₂, add_zero]) = redPt Q₁ hQ₁ + redPt Q₂ hQ₂ := by
    intro Q₁ hQ₁ Q₂ hQ₂
    rcases Q₁ with _ | ⟨x₁, y₁, h₁⟩
    · exact (hred_congr (by rw [smul_add, smul_zero, hQ₂, add_zero]) hQ₂ (zero_add Q₂)).trans
        (by rw [hred_zero hQ₁, zero_add])
    rcases Q₂ with _ | ⟨x₂, y₂, h₂⟩
    · exact (hred_congr (by rw [smul_add, hQ₁, smul_zero, add_zero]) hQ₁ (add_zero _)).trans
        (by rw [hred_zero hQ₂, add_zero])
    by_cases hneg : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
        -(WeierstrassCurve.Affine.Point.some x₂ y₂ h₂)
    · have hsum0 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ = 0 := by
        rw [hneg, neg_add_cancel]
      have hlhs : redPt (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) (by rw [smul_add, hQ₁, hQ₂, add_zero]) = 0 :=
        (hred_congr (by rw [smul_add, hQ₁, hQ₂, add_zero]) (smul_zero 3) hsum0).trans
          (hred_zero (smul_zero 3))
      rw [hlhs]
      have hr : redPt (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) hQ₁ =
          -(redPt (WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) hQ₂) :=
        (hred_congr hQ₁ (by rw [smul_neg, hQ₂, neg_zero]) hneg).trans
          (hred_neg (.some x₂ y₂ h₂) hQ₂)
      rw [hr, neg_add_cancel]
    by_cases hsame : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂
    · have hP2 : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
          -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) := by
        have : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ =
            (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) +
              WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
        rw [this] at hQ₁
        exact eq_neg_of_add_eq_zero_left hQ₁
      have hR2 : redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₁ y₁ h₁) hQ₁ =
          -(redPt (.some x₁ y₁ h₁) hQ₁) := by
        have h3R := hred_3 (.some x₁ y₁ h₁) hQ₁
        have : (3 : ℕ) • redPt (.some x₁ y₁ h₁) hQ₁ =
            (redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₁ y₁ h₁) hQ₁) +
              redPt (.some x₁ y₁ h₁) hQ₁ := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, add_nsmul, two_nsmul, one_nsmul]
        rw [this] at h3R
        exact eq_neg_of_add_eq_zero_left h3R
      have hsum : WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
          WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
          -(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁) := by
        rw [← hsame]; exact hP2
      calc redPt (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
              WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) (by rw [smul_add, hQ₁, hQ₂, add_zero])
          = redPt (-(WeierstrassCurve.Affine.Point.some x₁ y₁ h₁))
              (by rw [smul_neg, hQ₁, neg_zero]) :=
            hred_congr (by rw [smul_add, hQ₁, hQ₂, add_zero]) (by rw [smul_neg, hQ₁, neg_zero]) hsum
        _ = -(redPt (.some x₁ y₁ h₁) hQ₁) := hred_neg (.some x₁ y₁ h₁) hQ₁
        _ = redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₁ y₁ h₁) hQ₁ := hR2.symm
        _ = redPt (.some x₁ y₁ h₁) hQ₁ + redPt (.some x₂ y₂ h₂) hQ₂ := by
            rw [hred_congr hQ₁ hQ₂ hsame]
    have hx_ne : x₁ ≠ x₂ := by
      intro hxeq
      rcases (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := h₁) (h₂ := h₂)).mp hxeq with h | h
      · exact hsame h
      · exact hneg h
    have hx₁ := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₁).mp hQ₁
    have hx₂ := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₂).mp hQ₂
    have hrx_ne := hred_x_ne h₁ h₂ hx₁ hx₂ hx_ne
    have hsumL := WeierstrassCurve.Affine.Point.add_of_X_ne (h₁ := h₁) (h₂ := h₂) hx_ne
    set ℓL : L := (W.baseChange L).toAffine.slope x₁ x₂ y₁ y₂
    set x₃ : L := (W.baseChange L).toAffine.addX x₁ x₂ ℓL
    set y₃ : L := (W.baseChange L).toAffine.addY x₁ x₂ y₁ ℓL
    set h₃ : (W.baseChange L).toAffine.Nonsingular x₃ y₃ :=
      WeierstrassCurve.Affine.nonsingular_add h₁ h₂ fun hxy => hx_ne hxy.1
    have hQ₃ : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ = 0 := by
      rw [← hsumL, smul_add, hQ₁, hQ₂, add_zero]
    have hcoords := red_add_coords_of_X_ne W L k mkP h3k x₁ y₁ x₂ y₂ h₁ h₂ hx₁ hx₂ hx_ne
      (by rw [smul_add, hQ₁, hQ₂, add_zero]) hΔL hrx_ne
    have hkx₃ : (3 : k)⁻¹ * mkP ⟨3 * x₃, isIntegral_three_mul_root_Ψ₃ W
          ((three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₃).mp hQ₃)⟩ =
        Ek.toAffine.addX ((3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩)
          ((3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩)
          (Ek.toAffine.slope ((3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩)
            ((3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩)
            ((9 : k)⁻¹ * mkP ⟨9 * y₁, isIntegral_nine_mul_y W hx₁ h₁.1⟩)
            ((9 : k)⁻¹ * mkP ⟨9 * y₂, isIntegral_nine_mul_y W hx₂ h₂.1⟩)) := by
      rw [hEk_eq]; exact hcoords.1
    have hky₃ : (9 : k)⁻¹ * mkP ⟨9 * y₃, isIntegral_nine_mul_y W
          ((three_smul_some_eq_zero_iff (W.baseChange L) hΔL h₃).mp hQ₃) h₃.1⟩ =
        Ek.toAffine.addY ((3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩)
          ((3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩)
          ((9 : k)⁻¹ * mkP ⟨9 * y₁, isIntegral_nine_mul_y W hx₁ h₁.1⟩)
          (Ek.toAffine.slope ((3 : k)⁻¹ * mkP ⟨3 * x₁, isIntegral_three_mul_root_Ψ₃ W hx₁⟩)
            ((3 : k)⁻¹ * mkP ⟨3 * x₂, isIntegral_three_mul_root_Ψ₃ W hx₂⟩)
            ((9 : k)⁻¹ * mkP ⟨9 * y₁, isIntegral_nine_mul_y W hx₁ h₁.1⟩)
            ((9 : k)⁻¹ * mkP ⟨9 * y₂, isIntegral_nine_mul_y W hx₂ h₂.1⟩)) := by
      rw [hEk_eq]; exact hcoords.2
    have hlhs : redPt (WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ h₂) (by rw [smul_add, hQ₁, hQ₂, add_zero]) =
        redPt (WeierstrassCurve.Affine.Point.some x₃ y₃ h₃) hQ₃ :=
      hred_congr (by rw [smul_add, hQ₁, hQ₂, add_zero]) hQ₃ hsumL
    rw [hlhs]
    have hrhs := WeierstrassCurve.Affine.Point.add_of_X_ne
      (h₁ := (hred_pt x₁ y₁ h₁ hx₁).1) (h₂ := (hred_pt x₂ y₂ h₂ hx₂).1) hrx_ne
    simp only [redPt] at hrhs ⊢
    rw [hrhs, WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hkx₃, hky₃⟩
  have hinertia : ∀ τ : L ≃ₐ[ℚ] L,
      (∀ x : O, ∃ y : O, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1 := by
    intro τ hτ
    apply hfix_gen τ
    intro v
    have hQ₁ : (3 : ℕ) • WeierstrassCurve.Affine.Point.map τ.toAlgHom (eL v) = 0 := by
      rw [← map_nsmul, (heL_tor (eL v)).mpr ⟨v, rfl⟩, map_zero]
    have hQ₂ : (3 : ℕ) • eL v = 0 := (heL_tor (eL v)).mpr ⟨v, rfl⟩
    apply hred_inj _ hQ₁ _ hQ₂
    revert hQ₁ hQ₂
    generalize hP : eL v = P₀
    rcases P₀ with _ | ⟨x, y, hns⟩ <;> intro hQ₁ hQ₂
    · exact hred_congr hQ₁ hQ₂ (WeierstrassCurve.Affine.Point.map_zero _)
    · have hns' : (W.baseChange L).toAffine.Nonsingular (τ x) (τ y) :=
        (W.toAffine.baseChange_nonsingular τ.toAlgHom.injective ..).mpr hns
      have hmap_some : WeierstrassCurve.Affine.Point.map τ.toAlgHom
          (WeierstrassCurve.Affine.Point.some x y hns) =
          WeierstrassCurve.Affine.Point.some (τ x) (τ y) hns' := rfl
      have hQ₁' : (3 : ℕ) • WeierstrassCurve.Affine.Point.some (τ x) (τ y) hns' = 0 := by
        rw [← hmap_some]; exact hQ₁
      rw [hred_congr hQ₁ hQ₁' hmap_some]
      simp only [redPt, WeierstrassCurve.Affine.Point.some.injEq]
      have hx := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns).mp hQ₂
      have hx' := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns').mp hQ₁'
      have hτx_eq : mkP ⟨3 * τ x, isIntegral_three_mul_root_Ψ₃ W hx'⟩ =
          mkP ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩ := by
        obtain ⟨y', hy'_val, hy'_mem⟩ := hτ ⟨3 * x, isIntegral_three_mul_root_Ψ₃ W hx⟩
        have hy'_eq : y' = ⟨3 * τ x, isIntegral_three_mul_root_Ψ₃ W hx'⟩ := by
          apply Subtype.ext
          rw [hy'_val, map_mul, map_ofNat]
        rw [← hy'_eq]
        exact hmk_eq_of_sub _ _ hy'_mem
      have hτy_eq : mkP ⟨9 * τ y, isIntegral_nine_mul_y W hx' hns'.1⟩ =
          mkP ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩ := by
        obtain ⟨y', hy'_val, hy'_mem⟩ := hτ ⟨9 * y, isIntegral_nine_mul_y W hx hns.1⟩
        have hy'_eq : y' = ⟨9 * τ y, isIntegral_nine_mul_y W hx' hns'.1⟩ := by
          apply Subtype.ext
          rw [hy'_val, map_mul, map_ofNat]
        rw [← hy'_eq]
        exact hmk_eq_of_sub _ _ hy'_mem
      exact ⟨congrArg ((3 : k)⁻¹ * ·) hτx_eq, congrArg ((9 : k)⁻¹ * ·) hτy_eq⟩
  let e : (Fin 2 → ZMod 3) → Ek.toAffine.Point :=
    fun v => redPt (eL v) ((heL_tor (eL v)).mpr ⟨v, rfl⟩)
  have he_inj : Function.Injective e := fun u v h => heL_inj (hred_inj _ _ _ _ h)
  have he_add : ∀ u v, e (u + v) = e u + e v := by
    intro u v
    dsimp [e]
    rw [← hred_add]
    congr 1
    exact heL_add u v
  have he_tor : ∀ Q : Ek.toAffine.Point, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q := by
    have hysK_ex : ∀ i : Fin 4, ∃ y : k, Ek.toAffine.Equation (rxK i) y := by
      intro i
      obtain ⟨yi, hi, _hpi⟩ := hrxL_eq i
      exact ⟨(9 : k)⁻¹ * mkP ⟨9 * yi, isIntegral_nine_mul_y W (hrxL_root i) hi.1⟩,
        (hred_pt (rxL i) yi hi (hrxL_root i)).1.1⟩
    let ysK : Fin 4 → k := fun i => (hysK_ex i).choose
    have hysK_eq : ∀ i : Fin 4, Ek.toAffine.Equation (rxK i) (ysK i) :=
      fun i => (hysK_ex i).choose_spec
    have hrxK_root : ∀ i : Fin 4, Ek.Ψ₃.eval (rxK i) = 0 := by
      intro i
      rw [hEk_Ψ₃_prod, Polynomial.eval_mul, Polynomial.eval_prod]
      have : ∏ j : Fin 4, (X - C (rxK j)).eval (rxK i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      rw [this, mul_zero]
    obtain ⟨e', he'_inj, _, he'_tor⟩ :=
      exists_three_torsion_basis Ek h3k hΔk rxK ysK hrxK_inj hrxK_root hysK_eq
    have he_maps_to : ∀ v, ∃ w, e' w = e v := fun v => (he'_tor (e v)).mp (hred_3 _ _)
    let f : (Fin 2 → ZMod 3) → (Fin 2 → ZMod 3) := fun v => (he_maps_to v).choose
    have hf_spec : ∀ v, e' (f v) = e v := fun v => (he_maps_to v).choose_spec
    have hf_inj : Function.Injective f := fun u v huv =>
      he_inj (by rw [← hf_spec u, ← hf_spec v, huv])
    have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
    intro Q
    rw [he'_tor Q]
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨v, rfl⟩ := hf_surj w
      exact ⟨v, (hf_spec v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨f v, hf_spec v⟩
  have he_frob : ∀ v x y h, e v = .some x y h →
      ∃ h', e ((ρbar σ).1.mulVec v) = .some (x ^ p) (y ^ p) h' := by
    intro v rx ry h hev
    rcases hP : eL v with _ | ⟨xL, yL, hnsL⟩
    · have h0 : e v = 0 :=
        (hred_congr ((heL_tor (eL v)).mpr ⟨v, rfl⟩) (smul_zero 3) hP).trans (hred_zero (smul_zero 3))
      rw [h0] at hev
      cases hev
    · have hQ : (3 : ℕ) • eL v = 0 := (heL_tor (eL v)).mpr ⟨v, rfl⟩
      have hxL := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hnsL).mp (hP ▸ hQ)
      rcases hP' : eL ((ρbar σ).1.mulVec v) with _ | ⟨xL', yL', hnsL'⟩
      · have hmap : eL ((ρbar σ).1.mulVec v) =
            WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v) := hact σ v
        rw [hP, hP', WeierstrassCurve.Affine.Point.map_some] at hmap
        cases hmap
      · have hmap : eL ((ρbar σ).1.mulVec v) =
            WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v) := hact σ v
        rw [hP, hP', WeierstrassCurve.Affine.Point.map_some] at hmap
        rcases WeierstrassCurve.Affine.Point.some.inj hmap with ⟨rfl, rfl⟩
        have hQ' : (3 : ℕ) • eL ((ρbar σ).1.mulVec v) = 0 :=
          (heL_tor _).mpr ⟨(ρbar σ).1.mulVec v, rfl⟩
        have hxL' := (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hnsL').mp (hP' ▸ hQ')
        have hrx_val : rx = (3 : k)⁻¹ * mkP ⟨3 * xL, isIntegral_three_mul_root_Ψ₃ W hxL⟩ := by
          have h1 : redPt (.some xL yL hnsL) (hP ▸ hQ) = .some rx ry h := by
            simpa [e, hP] using hev
          exact (WeierstrassCurve.Affine.Point.some.inj h1).1.symm
        have hry_val : ry = (9 : k)⁻¹ * mkP ⟨9 * yL, isIntegral_nine_mul_y W hxL hnsL.1⟩ := by
          have h1 : redPt (.some xL yL hnsL) (hP ▸ hQ) = .some rx ry h := by
            simpa [e, hP] using hev
          exact (WeierstrassCurve.Affine.Point.some.inj h1).2.symm
        have h3p : (3 : k) ^ p = (3 : k) := by
          have hz : ZMod.castHom dvd_rfl k (3 : ZMod p) = (3 : k) := map_ofNat _ 3
          rw [← hz, ← map_pow, ZMod.pow_card]
        have h9p : (9 : k) ^ p = (9 : k) := by
          have hz : ZMod.castHom dvd_rfl k (9 : ZMod p) = (9 : k) := map_ofNat _ 9
          rw [← hz, ← map_pow, ZMod.pow_card]
        have hmk_x : mkP ⟨3 * σ xL, isIntegral_three_mul_root_Ψ₃ W hxL'⟩ =
            (mkP ⟨3 * xL, isIntegral_three_mul_root_Ψ₃ W hxL⟩) ^ p := by
          obtain ⟨y', hy'_val, hy'_mem⟩ := hσ_frob ⟨3 * xL, isIntegral_three_mul_root_Ψ₃ W hxL⟩
          have hy'_eq : y' = ⟨3 * σ xL, isIntegral_three_mul_root_Ψ₃ W hxL'⟩ := by
            apply Subtype.ext
            rw [hy'_val, map_mul, map_ofNat]
          rw [← hy'_eq, ← map_pow]
          exact hmk_eq_of_sub _ _ hy'_mem
        have hmk_y : mkP ⟨9 * σ yL, isIntegral_nine_mul_y W hxL' hnsL'.1⟩ =
            (mkP ⟨9 * yL, isIntegral_nine_mul_y W hxL hnsL.1⟩) ^ p := by
          obtain ⟨y', hy'_val, hy'_mem⟩ := hσ_frob ⟨9 * yL, isIntegral_nine_mul_y W hxL hnsL.1⟩
          have hy'_eq : y' = ⟨9 * σ yL, isIntegral_nine_mul_y W hxL' hnsL'.1⟩ := by
            apply Subtype.ext
            rw [hy'_val, map_mul, map_ofNat]
          rw [← hy'_eq, ← map_pow]
          exact hmk_eq_of_sub _ _ hy'_mem
        have hrx_pow : (3 : k)⁻¹ * mkP ⟨3 * σ xL, isIntegral_three_mul_root_Ψ₃ W hxL'⟩ = rx ^ p := by
          rw [hmk_x, hrx_val, mul_pow, inv_pow, h3p]
        have hry_pow : (9 : k)⁻¹ * mkP ⟨9 * σ yL, isIntegral_nine_mul_y W hxL' hnsL'.1⟩ = ry ^ p := by
          rw [hmk_y, hry_val, mul_pow, inv_pow, h9p]
        have hev' : e ((ρbar σ).1.mulVec v) =
            .some ((3 : k)⁻¹ * mkP ⟨3 * σ xL, isIntegral_three_mul_root_Ψ₃ W hxL'⟩)
              ((9 : k)⁻¹ * mkP ⟨9 * σ yL, isIntegral_nine_mul_y W hxL' hnsL'.1⟩)
              (hred_pt (σ xL) (σ yL) hnsL' hxL').1 := by
          dsimp [e]
          exact (hred_congr hQ' (hP' ▸ hQ') hP').trans rfl
        refine ⟨by rw [← hrx_pow, ← hry_pow]; exact (hred_pt (σ xL) (σ yL) hnsL' hxL').1, ?_⟩
        rw [hev']
        simp only [WeierstrassCurve.Affine.Point.some.injEq]
        exact ⟨hrx_pow, hry_pow⟩
  exact ⟨hinertia, ι, e, he_inj, he_add, he_tor, he_frob⟩

private lemma good_reduction_at_prime
    (W : WeierstrassCurve ℤ)
    (L : Subfield ℂ) [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (ρbar : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
    (eL : (Fin 2 → ZMod 3) → (W.baseChange L).toAffine.Point)
    (heL_inj : Function.Injective eL)
    (heL_add : ∀ u v, eL (u + v) = eL u + eL v)
    (heL_tor : ∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, eL v = Q)
    (hact : ∀ (σ : L ≃ₐ[ℚ] L) (v : Fin 2 → ZMod 3),
      eL ((ρbar σ).1.mulVec v) = WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v))
    (hfix_gen : ∀ τ : L ≃ₐ[ℚ] L,
      (∀ v : Fin 2 → ZMod 3, WeierstrassCurve.Affine.Point.map τ.toAlgHom (eL v) = eL v) → τ = 1)
    (rxL : Fin 4 → L)
    (hrxL_eq : ∀ i : Fin 4, ∃ y h, eL (lineRep i) = .some (rxL i) y h)
    (hrxL_root : ∀ i : Fin 4, (W.baseChange L).Ψ₃.eval (rxL i) = 0)
    (hΨ₃L_prod : (W.baseChange L).Ψ₃ = C (3 : L) * ∏ i : Fin 4, (X - C (rxL i)))
    (hΔL : (W.baseChange L).Δ ≠ 0)
    (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hpΔ : ¬ ((p : ℤ) ∣ W.Δ)) :
    ∃ (P : Ideal (integralClosure ℤ L)), P.IsMaximal ∧
      ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
      (∀ τ : L ≃ₐ[ℚ] L,
        (∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
      ∃ σ : L ≃ₐ[ℚ] L,
        (∀ x : integralClosure ℤ L,
          ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) ∧
        ∃ (k : Type) (_ : Field k) (ι : ZMod p →+* k)
          (e : (Fin 2 → ZMod 3) → ((W.map (Int.castRingHom (ZMod p))).map ι).toAffine.Point),
          Function.Injective e ∧
          (∀ u v, e (u + v) = e u + e v) ∧
          (∀ Q, (3 : ℕ) • Q = 0 ↔ ∃ v, e v = Q) ∧
          (∀ v x y h, e v = .some x y h →
            ∃ h', e ((ρbar σ).1.mulVec v) = .some (x ^ p) (y ^ p) h') := by
  let O := integralClosure ℤ L
  obtain ⟨P, hP_max, _hP_over, hp_mem, σ, hσ_frob⟩ := exists_frobenius_lift L p hp
  have : P.IsMaximal := hP_max
  letI : Field (O ⧸ P) := Ideal.Quotient.field P
  have hchar : CharP (O ⧸ P) p := by
    refine (CharP.charP_iff_prime_eq_zero hp).mpr ?_
    change Ideal.Quotient.mk P ((p : ℕ) : O) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    simpa using hp_mem
  have : CharP (O ⧸ P) p := hchar
  obtain ⟨hinertia, ι, e, he_inj, he_add, he_tor, he_frob⟩ :=
    good_reduction_core W L ρbar eL heL_inj heL_add heL_tor hact hfix_gen
      rxL hrxL_eq hrxL_root hΨ₃L_prod hΔL p hp hp3 hpΔ P σ hσ_frob
      (O ⧸ P) (Ideal.Quotient.mk P) (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  exact ⟨P, hP_max, hp_mem, hinertia, σ, hσ_frob, O ⧸ P, inferInstance, ι, e,
    he_inj, he_add, he_tor, he_frob⟩

end IntegralityAndReduction

def Claim : Prop :=
  let chi3 (d : ℤ) : ℤ := if d % 3 = 1 then 1 else if d % 3 = 2 then -1 else 0
  ∀ (W : WeierstrassCurve ℤ), W.Δ ≠ 0 → IsCoprime W.c₄ W.Δ →
    (¬ ∃ x : ℚ, 3 * x ^ 4 + (W.b₂ : ℚ) * x ^ 3 + 3 * (W.b₄ : ℚ) * x ^ 2 +
      3 * (W.b₆ : ℚ) * x + (W.b₈ : ℚ) = 0) →
    (¬ ∃ d : ℤ, W.Δ = d ^ 3) →
    let N : ℕ := ∏ p ∈ W.Δ.natAbs.primeFactors, p
    ∃ (L : Subfield ℂ) (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (c : L ≃ₐ[ℚ] L) (ρbar : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)),
      (∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ)) ∧
      (∃ hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L,
        ∀ σ : L ≃ₐ[ℚ] L,
          (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
            (chi3 (ZMod.val (ρbar σ).1.det : ℤ) : ℂ) *
              (Complex.I * (Real.sqrt 3 : ℂ))) ∧
      Function.Surjective ρbar ∧
      (∀ p : ℕ, p.Prime → ¬ (p ∣ 3 * N) →
        ∃ (P : Ideal (integralClosure ℤ L)), P.IsMaximal ∧
          ((p : ℤ) : integralClosure ℤ L) ∈ P ∧
          (∀ τ : L ≃ₐ[ℚ] L,
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = τ (x : L) ∧ y - x ∈ P) → τ = 1) ∧
          ∃ σ : L ≃ₐ[ℚ] L,
            (∀ x : integralClosure ℤ L,
              ∃ y : integralClosure ℤ L, (y : L) = σ (x : L) ∧ y - x ^ p ∈ P) ∧
            (ρbar σ).1.det = (p : ZMod 3) ∧
            Matrix.trace (ρbar σ).1 =
              (((p : ℤ) + 1 - (Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point : ℤ)) : ZMod 3))

def FullCriterion : Prop :=
  ∀ (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))),
    3 ∣ Nat.card G →
    (∀ v : Fin 2 → ZMod 3, v ≠ 0 → ∃ g ∈ G, ∀ a : ZMod 3, g.1.mulVec v ≠ a • v) →
    (∃ g ∈ G, Matrix.det g.1 ≠ 1) → G = ⊤

set_option maxHeartbeats 1200000 in
theorem construct (hfull : FullCriterion) : Claim := by
  intro W hΔ _ hno hn N
  have hpsi := rs_noroot W hno
  have hΔC : (W.baseChange ℂ).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have h3C : (3 : ℂ) ≠ 0 := by norm_num
  have hsepC : (W.baseChange ℂ).Ψ₃.Separable := separable_Ψ₃ (W.baseChange ℂ) h3C hΔC
  have hdegC : (W.baseChange ℂ).Ψ₃.natDegree = 4 := (W.baseChange ℂ).natDegree_Ψ₃ h3C
  have hsplitsC : ((W.baseChange ℂ).Ψ₃).Splits := IsAlgClosed.splits _
  have hcard_rootsC : (W.baseChange ℂ).Ψ₃.roots.card = 4 := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hsplitsC] at hdegC
    exact hdegC
  have hnodupC : (W.baseChange ℂ).Ψ₃.roots.Nodup := Polynomial.nodup_roots hsepC
  let rootsFinsetC : Finset ℂ := (W.baseChange ℂ).Ψ₃.roots.toFinset
  have hrootsFinset_card : rootsFinsetC.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup hnodupC, hcard_rootsC]
  let equiv4 : Fin 4 ≃ rootsFinsetC :=
    (Fintype.equivFinOfCardEq (by simp [hrootsFinset_card])).symm
  let xsC : Fin 4 → ℂ := fun i => (equiv4 i).1
  have hxsC_inj : Function.Injective xsC := fun i j h =>
    equiv4.injective (Subtype.ext h)
  have hxsC_root : ∀ i : Fin 4, (W.baseChange ℂ).Ψ₃.eval (xsC i) = 0 := by
    intro i
    have hmem : xsC i ∈ (W.baseChange ℂ).Ψ₃.roots :=
      Multiset.mem_toFinset.mp (equiv4 i).2
    exact (Polynomial.mem_roots ((W.baseChange ℂ).Ψ₃_ne_zero h3C)).mp hmem
  have hysC_ex : ∀ i : Fin 4, ∃ y : ℂ, (W.baseChange ℂ).toAffine.Equation (xsC i) y := by
    intro i
    let q : ℂ[X] := X ^ 2 + C ((W.baseChange ℂ).a₁ * xsC i + (W.baseChange ℂ).a₃) * X -
      C (xsC i ^ 3 + (W.baseChange ℂ).a₂ * xsC i ^ 2 + (W.baseChange ℂ).a₄ * xsC i +
        (W.baseChange ℂ).a₆)
    have hq_deg : q.degree ≠ 0 := by
      have hqd : q.natDegree = 2 := by
        rw [show q = X ^ 2 + (C ((W.baseChange ℂ).a₁ * xsC i + (W.baseChange ℂ).a₃) * X -
            C (xsC i ^ 3 + (W.baseChange ℂ).a₂ * xsC i ^ 2 + (W.baseChange ℂ).a₄ * xsC i +
              (W.baseChange ℂ).a₆)) by ring]
        have hlt : (C ((W.baseChange ℂ).a₁ * xsC i + (W.baseChange ℂ).a₃) * X -
            C (xsC i ^ 3 + (W.baseChange ℂ).a₂ * xsC i ^ 2 + (W.baseChange ℂ).a₄ * xsC i +
              (W.baseChange ℂ).a₆)).natDegree < (X ^ 2 : ℂ[X]).natDegree := by
          compute_degree!
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
      rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hqd; norm_num at hqd), hqd]
      decide
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root q hq_deg
    refine ⟨y, ?_⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [q, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hy
    linear_combination hy
  let ysC : Fin 4 → ℂ := fun i => (hysC_ex i).choose
  have hysC_eq : ∀ i : Fin 4, (W.baseChange ℂ).toAffine.Equation (xsC i) (ysC i) :=
    fun i => (hysC_ex i).choose_spec
  let S : Finset ℂ := (Finset.univ.image xsC) ∪ (Finset.univ.image ysC)
  let K_int : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (S : Set ℂ)
  have hS_int : ∀ z ∈ (S : Set ℂ), IsIntegral ℚ z := by
    intro z hz
    simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_union, Set.mem_range] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hi : IsIntegral ℤ (3 * xsC i) := isIntegral_three_mul_root_Ψ₃ W (hxsC_root i)
      have hq : IsIntegral ℚ (3 * xsC i) := IsIntegral.tower_top (R := ℤ) hi
      have h3inv : IsIntegral ℚ ((3 : ℂ)⁻¹) := by
        simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (3⁻¹ : ℚ)))
      simpa using h3inv.mul hq
    · have hi : IsIntegral ℤ (9 * ysC i) := isIntegral_nine_mul_y W (hxsC_root i) (hysC_eq i)
      have hq : IsIntegral ℚ (9 * ysC i) := IsIntegral.tower_top (R := ℤ) hi
      have h9inv : IsIntegral ℚ ((9 : ℂ)⁻¹) := by
        simpa using (isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := (9⁻¹ : ℚ)))
      simpa using h9inv.mul hq
  have : Finite (S : Set ℂ) := Set.toFinite (S : Set ℂ)
  have hfin_K : FiniteDimensional ℚ K_int :=
    IntermediateField.finiteDimensional_adjoin hS_int
  have hxsC_mem : ∀ i : Fin 4, xsC i ∈ K_int := fun i =>
    IntermediateField.subset_adjoin ℚ (S : Set ℂ)
      (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem xsC (Finset.mem_univ i))))
  have hysC_mem : ∀ i : Fin 4, ysC i ∈ K_int := fun i =>
    IntermediateField.subset_adjoin ℚ (S : Set ℂ)
      (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem ysC (Finset.mem_univ i))))
  have hΨ₃C_prod := Ψ₃_eq_three_mul_prod (W.baseChange ℂ) h3C xsC hxsC_inj hxsC_root
  have hring_preserves_K : ∀ (φ : K_int →ₐ[ℚ] ℂ), ∀ z : K_int, φ z ∈ K_int := by
    intro φ
    have hphi_xs : ∀ i : Fin 4, ∃ j : Fin 4, φ ⟨xsC i, hxsC_mem i⟩ = xsC j := by
      intro i
      have h0K : (3 : K_int) * ⟨xsC i, hxsC_mem i⟩ ^ 4 +
          (W.b₂ : K_int) * ⟨xsC i, hxsC_mem i⟩ ^ 3 +
          (3 : K_int) * (W.b₄ : K_int) * ⟨xsC i, hxsC_mem i⟩ ^ 2 +
          (3 : K_int) * (W.b₆ : K_int) * ⟨xsC i, hxsC_mem i⟩ + (W.b₈ : K_int) = 0 := by
        apply Subtype.ext
        have h1 := hxsC_root i
        rw [WeierstrassCurve.Ψ₃] at h1
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
          WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast] at h1
        change 3 * xsC i ^ 4 + (W.b₂ : ℂ) * xsC i ^ 3 + 3 * (W.b₄ : ℂ) * xsC i ^ 2 +
          3 * (W.b₆ : ℂ) * xsC i + (W.b₈ : ℂ) = 0
        exact h1
      have hroot_φ : (W.baseChange ℂ).Ψ₃.eval (φ ⟨xsC i, hxsC_mem i⟩) = 0 := by
        have h2 := congrArg φ h0K
        simp only [map_add, map_mul, map_pow, map_ofNat, map_intCast, map_zero] at h2
        rw [WeierstrassCurve.Ψ₃]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
          WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast]
        exact h2
      rw [hΨ₃C_prod, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hroot_φ
      have hprod0 := (mul_eq_zero.mp hroot_φ).resolve_left h3C
      obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod0
      exact ⟨j, by simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] using hj⟩
    have hgen : ∀ z ∈ (S : Set ℂ), ∃ hz : z ∈ K_int, φ ⟨z, hz⟩ ∈ K_int := by
      intro z hz
      simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_union, Set.mem_range] at hz
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨hxsC_mem i, ?_⟩
        obtain ⟨j, hj⟩ := hphi_xs i
        rw [hj]; exact hxsC_mem j
      · refine ⟨hysC_mem i, ?_⟩
        obtain ⟨j, heq_j⟩ := hphi_xs i
        have hweq_K : (⟨ysC i, hysC_mem i⟩ : K_int) ^ 2 +
            (W.a₁ : K_int) * ⟨xsC i, hxsC_mem i⟩ * ⟨ysC i, hysC_mem i⟩ +
            (W.a₃ : K_int) * ⟨ysC i, hysC_mem i⟩ =
            ⟨xsC i, hxsC_mem i⟩ ^ 3 + (W.a₂ : K_int) * ⟨xsC i, hxsC_mem i⟩ ^ 2 +
            (W.a₄ : K_int) * ⟨xsC i, hxsC_mem i⟩ + (W.a₆ : K_int) := by
          apply Subtype.ext
          have h1 := (WeierstrassCurve.Affine.equation_iff (xsC i) (ysC i)).mp (hysC_eq i)
          simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
            WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
            eq_intCast] at h1
          change ysC i ^ 2 + (W.a₁ : ℂ) * xsC i * ysC i + (W.a₃ : ℂ) * ysC i =
            xsC i ^ 3 + (W.a₂ : ℂ) * xsC i ^ 2 + (W.a₄ : ℂ) * xsC i + (W.a₆ : ℂ)
          exact h1
        have hweq_φ := congrArg φ hweq_K
        simp only [map_add, map_mul, map_pow, map_intCast, heq_j] at hweq_φ
        have hweq_j := (WeierstrassCurve.Affine.equation_iff (xsC j) (ysC j)).mp (hysC_eq j)
        simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
          WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
          eq_intCast] at hweq_j
        have hfac : (φ ⟨ysC i, hysC_mem i⟩ - ysC j) *
            (φ ⟨ysC i, hysC_mem i⟩ + ysC j + (W.a₁ : ℂ) * xsC j + (W.a₃ : ℂ)) = 0 := by
          linear_combination hweq_φ - hweq_j
        rcases mul_eq_zero.mp hfac with hy1 | hy2
        · rw [sub_eq_zero.mp hy1]
          exact hysC_mem j
        · have hy_neg : φ ⟨ysC i, hysC_mem i⟩ = -(ysC j) - (W.a₁ : ℂ) * xsC j - (W.a₃ : ℂ) := by
            linear_combination hy2
          rw [hy_neg]
          exact K_int.sub_mem (K_int.sub_mem (K_int.neg_mem (hysC_mem j))
            (K_int.mul_mem (K_int.intCast_mem W.a₁) (hxsC_mem j))) (K_int.intCast_mem W.a₃)
    let M : IntermediateField ℚ ℂ :=
      { carrier := {x : ℂ | ∃ hx : x ∈ K_int, φ ⟨x, hx⟩ ∈ K_int}
        mul_mem' := by
          rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
          exact ⟨K_int.mul_mem ha hb, by
            change φ (⟨a, ha⟩ * ⟨b, hb⟩) ∈ K_int
            rw [map_mul]; exact K_int.mul_mem hfa hfb⟩
        one_mem' := ⟨K_int.one_mem, by change φ 1 ∈ K_int; rw [map_one]; exact K_int.one_mem⟩
        add_mem' := by
          rintro a b ⟨ha, hfa⟩ ⟨hb, hfb⟩
          exact ⟨K_int.add_mem ha hb, by
            change φ (⟨a, ha⟩ + ⟨b, hb⟩) ∈ K_int
            rw [map_add]; exact K_int.add_mem hfa hfb⟩
        zero_mem' := ⟨K_int.zero_mem, by change φ 0 ∈ K_int; rw [map_zero]; exact K_int.zero_mem⟩
        inv_mem' := by
          rintro a ⟨ha, hfa⟩
          exact ⟨K_int.inv_mem ha, by
            change φ (⟨a, ha⟩⁻¹) ∈ K_int
            rw [map_inv₀]; exact K_int.inv_mem hfa⟩
        algebraMap_mem' := fun q => ⟨K_int.algebraMap_mem q, by
          change φ (algebraMap ℚ K_int q) ∈ K_int
          rw [φ.commutes q]; exact K_int.algebraMap_mem q⟩ }
    have hK_le : K_int ≤ M := IntermediateField.adjoin_le_iff.mpr hgen
    intro z
    exact (hK_le z.2).2
  have hnorm_K : Normal ℚ K_int := by
    have : FiniteDimensional ℚ K_int := hfin_K
    have : Algebra.IsAlgebraic ℚ K_int := Algebra.IsAlgebraic.of_finite ℚ K_int
    have hnc_norm : Normal ℚ (IntermediateField.normalClosure ℚ K_int ℂ) :=
      (Algebra.IsAlgebraic.isNormalClosure_normalClosure (F := ℚ) (K := K_int) (L := ℂ)
        fun x => IsAlgClosed.splits _).normal
    have hnc_eq : IntermediateField.normalClosure ℚ K_int ℂ = K_int := by
      apply le_antisymm
      · change (⨆ φ : K_int →ₐ[ℚ] ℂ, φ.fieldRange) ≤ K_int
        rw [iSup_le_iff]
        intro φ x hx
        obtain ⟨z, rfl⟩ := hx
        exact hring_preserves_K φ z
      · exact IntermediateField.le_normalClosure K_int
    exact hnc_eq ▸ hnc_norm
  let L : Subfield ℂ := K_int.toSubfield
  have hfin_L : FiniteDimensional ℚ L := hfin_K
  have hnorm_L : Normal ℚ L := hnorm_K
  have hgal_L : IsGalois ℚ L := ⟨⟩
  have : FiniteDimensional ℚ L := hfin_L
  have : Normal ℚ L := hnorm_L
  have : IsGalois ℚ L := hgal_L
  let conjAlg : L →ₐ[ℚ] ℂ :=
    { toFun := fun x => starRingEnd ℂ (x : ℂ)
      map_one' := map_one _
      map_mul' := fun x y => map_mul _ _ _
      map_zero' := map_zero _
      map_add' := fun x y => map_add _ _ _
      commutes' := fun q => by
        change starRingEnd ℂ (q : ℂ) = (q : ℂ)
        simp }
  have hconj_mem : ∀ x : L, starRingEnd ℂ (x : ℂ) ∈ L := fun x =>
    hring_preserves_K conjAlg x
  let c : L ≃ₐ[ℚ] L :=
    { toFun := fun x => ⟨starRingEnd ℂ (x : ℂ), hconj_mem x⟩
      invFun := fun x => ⟨starRingEnd ℂ (x : ℂ), hconj_mem x⟩
      left_inv := fun x => Subtype.ext (Complex.conj_conj (x : ℂ))
      right_inv := fun x => Subtype.ext (Complex.conj_conj (x : ℂ))
      map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      commutes' := fun q => Subtype.ext (by change starRingEnd ℂ (q : ℂ) = (q : ℂ); simp) }
  have hc_conj : ∀ x : L, (c x : ℂ) = starRingEnd ℂ (x : ℂ) := fun _ => rfl
  let xsL : Fin 4 → L := fun i => ⟨xsC i, hxsC_mem i⟩
  let ysL : Fin 4 → L := fun i => ⟨ysC i, hysC_mem i⟩
  have hΔL : (W.baseChange L).Δ ≠ 0 := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, eq_intCast]
    exact_mod_cast hΔ
  have h3L : (3 : L) ≠ 0 := by norm_num
  have hxsL_inj : Function.Injective xsL := fun i j h =>
    hxsC_inj (congrArg (Subtype.val : L → ℂ) h)
  have hxsL_root : ∀ i : Fin 4, (W.baseChange L).Ψ₃.eval (xsL i) = 0 := by
    intro i
    apply Subtype.ext
    have h1 := hxsC_root i
    rw [WeierstrassCurve.Ψ₃] at h1 ⊢
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
      WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast] at h1 ⊢
    change 3 * xsC i ^ 4 + (W.b₂ : ℂ) * xsC i ^ 3 + 3 * (W.b₄ : ℂ) * xsC i ^ 2 +
      3 * (W.b₆ : ℂ) * xsC i + (W.b₈ : ℂ) = 0
    exact h1
  have hysL_eq : ∀ i : Fin 4, (W.baseChange L).toAffine.Equation (xsL i) (ysL i) := by
    intro i
    rw [WeierstrassCurve.Affine.equation_iff]
    apply Subtype.ext
    have h1 := (WeierstrassCurve.Affine.equation_iff (xsC i) (ysC i)).mp (hysC_eq i)
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆,
      eq_intCast] at h1 ⊢
    change ysC i ^ 2 + (W.a₁ : ℂ) * xsC i * ysC i + (W.a₃ : ℂ) * ysC i =
      xsC i ^ 3 + (W.a₂ : ℂ) * xsC i ^ 2 + (W.a₄ : ℂ) * xsC i + (W.a₆ : ℂ)
    exact h1
  obtain ⟨eL, heL_inj, heL_add, heL_tor⟩ :=
    exists_three_torsion_basis (W.baseChange L) h3L hΔL xsL ysL hxsL_inj hxsL_root hysL_eq
  have heL_zero : eL 0 = 0 := by
    have := heL_add 0 0
    rw [add_zero] at this
    exact add_left_cancel (a := eL 0) (by rw [add_zero]; exact this.symm)
  have heL_neg : ∀ v, eL (-v) = -(eL v) := by
    intro v
    have h0 : eL (-v) + eL v = 0 := by rw [← heL_add, neg_add_cancel, heL_zero]
    exact eq_neg_of_add_eq_zero_left h0
  have hval1 : (1 : ZMod 3).val = 1 := rfl
  have hval2 : (2 : ZMod 3).val = 2 := by decide
  have heL_smul : ∀ (a : ZMod 3) (v : Fin 2 → ZMod 3), eL (a • v) = a.val • eL v := by
    intro a v
    have hz3 : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    rcases hz3 with rfl | rfl | rfl
    · simp [heL_zero]
    · simp [hval1]
    · change eL ((1 + 1 : ZMod 3) • v) = (2 : ZMod 3).val • eL v
      rw [hval2, add_smul, one_smul, heL_add, two_nsmul]
  have hact_tor : ∀ (σ : L ≃ₐ[ℚ] L) (v : Fin 2 → ZMod 3),
      ∃ w : Fin 2 → ZMod 3, eL w = WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v) := by
    intro σ v
    rw [← heL_tor]
    rw [← map_nsmul, (heL_tor (eL v)).mpr ⟨v, rfl⟩, map_zero]
  let actMat (σ : L ≃ₐ[ℚ] L) : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
    Matrix.of fun i j =>
      if j = 0 then (hact_tor σ ![1, 0]).choose i else (hact_tor σ ![0, 1]).choose i
  have hactMat_spec : ∀ (σ : L ≃ₐ[ℚ] L) (v : Fin 2 → ZMod 3),
      eL ((actMat σ).mulVec v) = WeierstrassCurve.Affine.Point.map σ.toAlgHom (eL v) := by
    intro σ v
    have hv_decomp : v = (v 0) • ![1, 0] + (v 1) • ![0, 1] := by
      ext i; fin_cases i <;> simp
    have hmul_decomp : (actMat σ).mulVec v =
        (v 0) • (hact_tor σ ![1, 0]).choose + (v 1) • (hact_tor σ ![0, 1]).choose := by
      ext i
      simp [actMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    rw [hmul_decomp, heL_add, heL_smul, heL_smul,
      (hact_tor σ ![1, 0]).choose_spec, (hact_tor σ ![0, 1]).choose_spec]
    conv_rhs => rw [hv_decomp, heL_add, heL_smul, heL_smul, map_add, map_nsmul, map_nsmul]
  have hactMat_one : actMat 1 = 1 := by
    apply Matrix.ext
    intro i j
    have hv : ∀ v : Fin 2 → ZMod 3, (actMat 1).mulVec v = v := by
      intro v
      apply heL_inj
      rw [hactMat_spec 1 v]
      exact WeierstrassCurve.Affine.Point.map_id (eL v)
    fin_cases j <;> fin_cases i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![1, 0]) 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![1, 0]) 1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![0, 1]) 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![0, 1]) 1
  have hactMat_mul : ∀ σ τ : L ≃ₐ[ℚ] L, actMat (σ * τ) = actMat σ * actMat τ := by
    intro σ τ
    have hv : ∀ v : Fin 2 → ZMod 3, (actMat (σ * τ)).mulVec v = (actMat σ * actMat τ).mulVec v := by
      intro v
      apply heL_inj
      rw [hactMat_spec (σ * τ) v, ← Matrix.mulVec_mulVec, hactMat_spec σ, hactMat_spec τ]
      exact (WeierstrassCurve.Affine.Point.map_map τ.toAlgHom σ.toAlgHom (eL v)).symm
    apply Matrix.ext
    intro i j
    fin_cases j
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![1, 0]) i
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hv ![0, 1]) i
  let ρbar : (L ≃ₐ[ℚ] L) →* Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) :=
    { toFun := fun σ =>
        { val := actMat σ
          inv := actMat σ⁻¹
          val_inv := by rw [← hactMat_mul, mul_inv_cancel, hactMat_one]
          inv_val := by rw [← hactMat_mul, inv_mul_cancel, hactMat_one] }
      map_one' := Units.ext hactMat_one
      map_mul' := fun σ τ => Units.ext (hactMat_mul σ τ) }
  have hline_some : ∀ i : Fin 4, ∃ x y h, eL (lineRep i) = .some x y h := by
    intro i
    rcases hq : eL (lineRep i) with _ | ⟨x, y, h⟩
    · exact absurd (heL_inj (hq.trans heL_zero.symm)) (lineRep_ne_zero i)
    · exact ⟨x, y, h, rfl⟩
  let rxL : Fin 4 → L := fun i => (hline_some i).choose
  have hrxL_eq : ∀ i : Fin 4, ∃ y h, eL (lineRep i) = .some (rxL i) y h :=
    fun i => (hline_some i).choose_spec
  have hrxL_inj : Function.Injective rxL := by
    intro i j hij
    by_contra hne
    obtain ⟨yi, hi, hpi⟩ := hrxL_eq i
    obtain ⟨yj, hj, hpj⟩ := hrxL_eq j
    have hX := (WeierstrassCurve.Affine.Point.X_eq_iff (h₁ := hi) (h₂ := hj)).mp hij
    rw [← hpi, ← hpj] at hX
    rcases hX with hsame | hneg
    · exact (lineRep_independent i j hne).1 (heL_inj hsame)
    · rw [← heL_neg] at hneg
      exact (lineRep_independent i j hne).2 (heL_inj hneg)
  have hrxL_root : ∀ i : Fin 4, (W.baseChange L).Ψ₃.eval (rxL i) = 0 := by
    intro i
    obtain ⟨yi, hi, hpi⟩ := hrxL_eq i
    have h3i : (3 : ℕ) • WeierstrassCurve.Affine.Point.some (rxL i) yi hi = 0 := by
      rw [← hpi]
      exact (heL_tor (eL (lineRep i))).mpr ⟨lineRep i, rfl⟩
    exact (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hi).mp h3i
  have hΨ₃L_prod := Ψ₃_eq_three_mul_prod (W.baseChange L) h3L rxL hrxL_inj hrxL_root
  have hvand_sq := vand4_sq_eq_neg_three_mul_Δ_sq (W.baseChange L) h3L rxL hΨ₃L_prod
  let δL : L := (9 * vand4 rxL) / (W.baseChange L).Δ
  have hδL_sq : δL ^ 2 = -3 := by
    simp only [δL]
    field_simp [hΔL]
    linear_combination 3 * hvand_sq
  have hδC_sq : ((δL : ℂ) - Complex.I * (Real.sqrt 3 : ℂ)) *
      ((δL : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) = 0 := by
    have h1 : (δL : ℂ) ^ 2 = -3 := by
      have hsub := congrArg (Subtype.val : L → ℂ) hδL_sq
      push_cast at hsub
      exact hsub
    have h2 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
      rw [mul_pow, Complex.I_sq]
      have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
        exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      rw [hsq]
      ring
    linear_combination h1 - h2
  have hs3 : Complex.I * (Real.sqrt 3 : ℂ) ∈ L := by
    rcases mul_eq_zero.mp hδC_sq with hpos | hneg
    · have : Complex.I * (Real.sqrt 3 : ℂ) = (δL : ℂ) := (sub_eq_zero.mp hpos).symm
      rw [this]; exact δL.2
    · have : Complex.I * (Real.sqrt 3 : ℂ) = (-δL : L) := by
        push_cast; linear_combination hneg
      rw [this]; exact (-δL).2
  have hδL_act : ∀ σ : L ≃ₐ[ℚ] L,
      σ δL = (if Matrix.det (ρbar σ).1 = 1 then (1 : L) else -1) * δL := by
    intro σ
    have hdet : (ρbar σ).1.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (ρbar σ).1).mp (ρbar σ).isUnit).ne_zero
    let π : Equiv.Perm (Fin 4) :=
      Equiv.ofBijective (linePerm (ρbar σ).1)
        ⟨linePerm_injective (ρbar σ).1 hdet,
          Finite.injective_iff_surjective.mp (linePerm_injective (ρbar σ).1 hdet)⟩
    have hrx_perm : ∀ i : Fin 4, σ (rxL i) = rxL (π i) := by
      intro i
      obtain ⟨yi, hi, hpi⟩ := hrxL_eq i
      obtain ⟨yj, hj, hpj⟩ := hrxL_eq (π i)
      have hmap := hactMat_spec σ (lineRep i)
      rw [hpi, WeierstrassCurve.Affine.Point.map_some] at hmap
      rcases linePerm_spec (ρbar σ).1 hdet i with hpos | hneg
      · change eL ((ρbar σ).1.mulVec (lineRep i)) = _ at hmap
        rw [hpos, show linePerm (ρbar σ).1 i = π i from rfl, hpj] at hmap
        exact (WeierstrassCurve.Affine.Point.some.inj hmap.symm).1
      · change eL ((ρbar σ).1.mulVec (lineRep i)) = _ at hmap
        rw [hneg, show linePerm (ρbar σ).1 i = π i from rfl, heL_neg, hpj,
          WeierstrassCurve.Affine.Point.neg_some] at hmap
        exact (WeierstrassCurve.Affine.Point.some.inj hmap.symm).1
    have hvand_map : σ (vand4 rxL) = vand4 (rxL ∘ π) := by
      simp only [vand4, map_mul, map_sub, Function.comp_apply, hrx_perm]
    have hΔ_fix : σ (W.baseChange L).Δ = (W.baseChange L).Δ := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
      simp
    have hsign := sign_linePerm (ρbar σ)
    have hvand_sign : vand4 (rxL ∘ π) =
        (if Matrix.det (ρbar σ).1 = 1 then (1 : L) else -1) * vand4 rxL := by
      rw [vand4_comp_perm, hsign]
      split_ifs <;> simp
    simp only [δL, map_div₀, map_mul, map_ofNat, hvand_map, hΔ_fix, hvand_sign]
    ring
  have hs3_act : ∀ σ : L ≃ₐ[ℚ] L,
      (σ ⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : ℂ) =
        (if Matrix.det (ρbar σ).1 = 1 then (1 : ℂ) else -1) *
          (Complex.I * (Real.sqrt 3 : ℂ)) := by
    intro σ
    rcases mul_eq_zero.mp hδC_sq with hpos | hneg
    · have heq : (⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : L) = δL :=
        Subtype.ext (sub_eq_zero.mp hpos).symm
      rw [heq, hδL_act σ]
      have hval : (δL : ℂ) = Complex.I * (Real.sqrt 3 : ℂ) := sub_eq_zero.mp hpos
      split_ifs <;> simp [hval]
    · have heq : (⟨Complex.I * (Real.sqrt 3 : ℂ), hs3⟩ : L) = -δL :=
        Subtype.ext (by push_cast; linear_combination hneg)
      rw [heq, map_neg, hδL_act σ]
      have hval : -(δL : ℂ) = Complex.I * (Real.sqrt 3 : ℂ) := by linear_combination -hneg
      split_ifs
      · simp [hval]
      · simp [← hval]
  have hirred : ∀ v : Fin 2 → ZMod 3, v ≠ 0 →
      ∃ σ : L ≃ₐ[ℚ] L, ∀ a : ZMod 3, (ρbar σ).1.mulVec v ≠ a • v := by
    intro v hv0
    by_contra hred
    push_neg at hred
    rcases hP : eL v with _ | ⟨x, y, hns⟩
    · exact hv0 (heL_inj (hP.trans heL_zero.symm))
    · have hfix : ∀ σ : L ≃ₐ[ℚ] L, σ x = x := by
        intro σ
        obtain ⟨a, ha⟩ := hred σ
        have hmap := hactMat_spec σ v
        change eL ((ρbar σ).1.mulVec v) = _ at hmap
        rw [ha, heL_smul, hP, WeierstrassCurve.Affine.Point.map_some] at hmap
        have ha0 : a ≠ 0 := by
          intro h0
          rw [h0] at hmap
          simp at hmap
        have ha12 : a = 1 ∨ a = 2 := by
          have hz3 : ∀ b : ZMod 3, b ≠ 0 → b = 1 ∨ b = 2 := by decide
          exact hz3 a ha0
        rcases ha12 with rfl | rfl
        · simp only [ZMod.val_one, one_nsmul] at hmap
          exact (WeierstrassCurve.Affine.Point.some.inj hmap.symm).1
        · have h2P : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns =
              -(WeierstrassCurve.Affine.Point.some x y hns) := by
            have h3P : (3 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns = 0 := by
              rw [← hP]; exact (heL_tor (eL v)).mpr ⟨v, rfl⟩
            have : (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns +
                WeierstrassCurve.Affine.Point.some x y hns = 0 := by
              rw [show (2 : ℕ) • WeierstrassCurve.Affine.Point.some x y hns +
                  WeierstrassCurve.Affine.Point.some x y hns =
                  (2 + 1) • WeierstrassCurve.Affine.Point.some x y hns by
                rw [add_nsmul, one_nsmul]]
              exact h3P
            exact eq_neg_of_add_eq_zero_left this
          simp only [hval2, h2P, WeierstrassCurve.Affine.Point.neg_some] at hmap
          exact (WeierstrassCurve.Affine.Point.some.inj hmap.symm).1
      have hx_mem : x ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[ℚ] L)) :=
        fun σ => hfix σ.1
      rw [IsGalois.fixedField_top] at hx_mem
      obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx_mem
      have hrootL : (W.baseChange L).Ψ₃.eval x = 0 :=
        (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hns).mp
          (by rw [← hP]; exact (heL_tor (eL v)).mpr ⟨v, rfl⟩)
      have hrootQ : ((W.baseChange ℚ).Ψ₃).eval q = 0 := by
        apply (algebraMap ℚ L).injective
        rw [map_zero]
        rw [← hq] at hrootL
        rw [WeierstrassCurve.Ψ₃] at hrootL ⊢
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat,
          WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
          WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈, eq_intCast] at hrootL ⊢
        simpa [map_add, map_mul, map_pow, map_ofNat, map_intCast] using hrootL
      exact hpsi q hrootQ
  have hfix_gen : ∀ τ : L ≃ₐ[ℚ] L,
      (∀ v : Fin 2 → ZMod 3, WeierstrassCurve.Affine.Point.map τ.toAlgHom (eL v) = eL v) → τ = 1 := by
    intro τ hfix_pt
    have hfix_S : ∀ z ∈ (S : Set ℂ), ∀ hz : z ∈ L, τ ⟨z, hz⟩ = ⟨z, hz⟩ := by
      intro z hz hzL
      simp only [S, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.mem_union, Set.mem_range] at hz
      rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · have hnsi := ((W.baseChange L).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔL).mp (hysL_eq i)
        have h3i : (3 : ℕ) • WeierstrassCurve.Affine.Point.some (xsL i) (ysL i) hnsi = 0 :=
          (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hnsi).mpr (hxsL_root i)
        obtain ⟨v, hv⟩ := (heL_tor _).mp h3i
        have hf := hfix_pt v
        rw [hv, WeierstrassCurve.Affine.Point.map_some] at hf
        exact (WeierstrassCurve.Affine.Point.some.inj hf).1
      · have hnsi := ((W.baseChange L).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔL).mp (hysL_eq i)
        have h3i : (3 : ℕ) • WeierstrassCurve.Affine.Point.some (xsL i) (ysL i) hnsi = 0 :=
          (three_smul_some_eq_zero_iff (W.baseChange L) hΔL hnsi).mpr (hxsL_root i)
        obtain ⟨v, hv⟩ := (heL_tor _).mp h3i
        have hf := hfix_pt v
        rw [hv, WeierstrassCurve.Affine.Point.map_some] at hf
        exact (WeierstrassCurve.Affine.Point.some.inj hf).2
    let eqSub : IntermediateField ℚ ℂ :=
      { carrier := {z : ℂ | ∃ hz : z ∈ L, τ ⟨z, hz⟩ = ⟨z, hz⟩}
        mul_mem' := by
          rintro a b ⟨ha, hta⟩ ⟨hb, htb⟩
          exact ⟨L.mul_mem ha hb, by
            have : (⟨a * b, L.mul_mem ha hb⟩ : L) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
            rw [this, map_mul, hta, htb]⟩
        one_mem' := ⟨L.one_mem, map_one τ⟩
        add_mem' := by
          rintro a b ⟨ha, hta⟩ ⟨hb, htb⟩
          exact ⟨L.add_mem ha hb, by
            have : (⟨a + b, L.add_mem ha hb⟩ : L) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
            rw [this, map_add, hta, htb]⟩
        zero_mem' := ⟨L.zero_mem, map_zero τ⟩
        inv_mem' := by
          rintro a ⟨ha, hta⟩
          exact ⟨L.inv_mem ha, by
            have : (⟨a⁻¹, L.inv_mem ha⟩ : L) = ⟨a, ha⟩⁻¹ := rfl
            rw [this, map_inv₀, hta]⟩
        algebraMap_mem' := fun q => ⟨K_int.algebraMap_mem q, τ.commutes q⟩ }
    have hK_le : K_int ≤ eqSub :=
      IntermediateField.adjoin_le_iff.mpr fun z hz =>
        ⟨IntermediateField.subset_adjoin ℚ (S : Set ℂ) hz, hfix_S z hz _⟩
    ext x
    exact congrArg (Subtype.val : L → ℂ) (hK_le x.2).2
  have hi : Function.Injective ρbar := by
    refine (injective_iff_map_eq_one ρbar).mpr fun τ hτ => hfix_gen τ (fun v => ?_)
    rw [← hactMat_spec]
    have he : actMat τ = 1 := congrArg Units.val hτ
    rw [he, Matrix.one_mulVec]
  have h3 : 3 ∣ Module.finrank ℚ L := rs_cubic W hn L rxL hΨ₃L_prod
  have htop : MonoidHom.range ρbar = ⊤ := by
    refine hfull _ (rs_order L ρbar hi h3) ?_ (rs_odd L c ρbar hc_conj hs3 hs3_act)
    intro v hv
    obtain ⟨σ,hσ⟩ := hirred v hv
    exact ⟨ρbar σ, ⟨σ,rfl⟩, hσ⟩
  refine ⟨L, hfin_L, hgal_L, c, ρbar, hc_conj, ⟨hs3, ?_⟩,
    MonoidHom.range_eq_top.mp htop, ?_⟩
  · intro τ
    exact (hs3_act τ).trans (congrArg (fun z : ℂ => z * (Complex.I * (Real.sqrt 3 : ℂ)))
      (rs_sign _ (ρbar τ).det_ne_zero))
  intro p hp hpN
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact hpN (dvd_mul_right 3 _)
  have hpΔ : ¬ ((p : ℤ) ∣ W.Δ) := by
    intro hv
    exact hpN (dvd_mul_of_dvd_right (rs_bad W hΔ p hp hv) _)
  obtain ⟨P, hP, hpP, hinert, σ, hf, k, hk, ι, e, he, ha, ht, hF⟩ :=
    good_reduction_at_prime W L ρbar eL heL_inj heL_add heL_tor hactMat_spec hfix_gen
      rxL hrxL_eq hrxL_root hΨ₃L_prod hΔL p hp hp3 hpΔ
  have hgood : (W.map (Int.castRingHom (ZMod p))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    change (W.Δ : ZMod p) ≠ 0
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hpΔ
  exact ⟨P, hP, hpP, hinert, σ, hf,
    ResidueFieldTrace.determinant p hp hp3 _ hgood k ι e (ρbar σ) he ha ht hF,
    ResidueFieldTrace.point_count p hp hp3 _ hgood k ι e (ρbar σ) he ha ht hF⟩

end Residual

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  Residual.construct Residual.rs_full
