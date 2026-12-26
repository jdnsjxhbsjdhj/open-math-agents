import OMAStatements.S_mo_478297
import Mathlib

/-!
Reduction of MathOverflow 478297 (kernels of inner derivations and hyperreflexivity)
from an arbitrary complex Hilbert space in any universe `u` to two universe-0 hypotheses on `Type`:

- `H1`: Kaplansky derivation-norm preservation on `Type`. For every Hilbert space `K : Type`,
  every unital star-subalgebra `M` of `B(K)`, every `T : K →L[ℂ] K`, and every unit-vector pair
  `ξ, η` annihilating `M'`, `‖⟪T ξ, η⟫_ℂ‖` is bounded by the supremum of `‖T * Y - Y * T‖` over
  contractions `Y ∈ M`. This follows from Kaplansky's density theorem.
- `H2`: Arveson's uniform hyperreflexivity conjecture on `Type`. There exists a universal constant
  `k > 0` such that every concrete von Neumann algebra `B = B''` on every Hilbert space `K : Type`
  is hyperreflexive with constant `k`.

Given `H1` and `H2`, the reduction `main` proves for any Hilbert space `H : Type u`, any von
Neumann algebra `A = A''`, and any star projection `P` that `S = {X ∈ A | X * P - P * X = 0}` is
hyperreflexive with constant `8 * k`:
1. `S` is a concrete von Neumann algebra (`S'' = S`).
2. Spectral projection approximation via continuous functional calculus gives
   `‖T * Y - Y * T‖ ≤ 4 * r_S(T)` for every contraction `Y ∈ S'`.
3. WOT-closedness of `S`, WOT-compactness of closed norm balls, geometric Hahn-Banach separation,
   and finite-rank singular value decomposition yield finite-rank annihilators `u, v : Fin n → H`
   witnessing any `r' < d(T, S)`.
4. Orthogonal projection on `PiLp 2 (Fin n → H)` produces a contractive block matrix `Q` with
   entries in `S'`, separable isometric descent transfers `C*(1, Q_ij)` and `T` to a Hilbert space
   `K₀ : Type`, and `H1` + `H2` yield `r' ≤ 8 * k * r_S(T)`.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_478297_R1

open OMA.S_mo_478297
open scoped InnerProductSpace ComplexOrder
open Complex ContinuousLinearMap

/-- Kaplansky derivation-norm preservation on `Type`: for any unital star-subalgebra `M` on a
complex Hilbert space `K : Type`, any `T : K →L[ℂ] K`, and any unit vectors `ξ, η` annihilating
the commutant `M'`, `‖⟪T ξ, η⟫_ℂ‖` is bounded by the supremum of `‖T * Y - Y * T‖` over
contractions `Y ∈ M`. -/
def H1 : Prop :=
  ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (M : StarSubalgebra ℂ (K →L[ℂ] K)) (T : K →L[ℂ] K) (ξ η : K),
    ‖ξ‖ = 1 → ‖η‖ = 1 →
    (∀ X ∈ Set.centralizer (M : Set (K →L[ℂ] K)), ⟪X ξ, η⟫_ℂ = 0) →
    ‖⟪T ξ, η⟫_ℂ‖ ≤ sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}

/-- Arveson's uniform hyperreflexivity conjecture on `Type`: there exists a universal constant
`k > 0` such that every concrete von Neumann algebra `B = B''` on every complex Hilbert space
`K : Type` is hyperreflexive with constant `k`. -/
def H2 : Prop :=
  ∃ k : ℝ, 0 < k ∧
    ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (B : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (B : Set (K →L[ℂ] K))) = B →
      ∀ T : K →L[ℂ] K,
        sInf ((fun X => ‖T - X‖) '' (B : Set (K →L[ℂ] K))) ≤
          k * sSup {r : ℝ | ∃ ξ η : K,
            ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧ (∀ X ∈ B, ⟪X ξ, η⟫_ℂ = 0) ∧ r = ‖⟪T ξ, η⟫_ℂ‖}

noncomputable section

universe u

section Sec12

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def rankOneDefect (S : Set (H →L[ℂ] H)) (T : H →L[ℂ] H) : ℝ :=
  sSup {r : ℝ | ∃ ξ η : H, ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧ (∀ X ∈ S, ⟪X ξ, η⟫_ℂ = 0) ∧ r = ‖⟪T ξ, η⟫_ℂ‖}

omit [CompleteSpace H] in
private lemma rankOneDefect_nonneg (S : Set (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    0 ≤ rankOneDefect S T := by
  apply Real.sSup_nonneg
  rintro r ⟨ξ, η, -, -, -, rfl⟩
  exact norm_nonneg _

omit [CompleteSpace H] in
private lemma rankOneDefect_bddAbove (S : Set (H →L[ℂ] H)) (T : H →L[ℂ] H) :
    BddAbove {r : ℝ | ∃ ξ η : H, ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧
      (∀ X ∈ S, ⟪X ξ, η⟫_ℂ = 0) ∧ r = ‖⟪T ξ, η⟫_ℂ‖} := by
  refine ⟨‖T‖, ?_⟩
  rintro r ⟨ξ, η, hξ, hη, -, rfl⟩
  calc ‖⟪T ξ, η⟫_ℂ‖ ≤ ‖T ξ‖ * ‖η‖ := norm_inner_le_norm _ _
    _ ≤ (‖T‖ * ‖ξ‖) * ‖η‖ := mul_le_mul_of_nonneg_right (T.le_opNorm ξ) (norm_nonneg _)
    _ = ‖T‖ := by rw [hξ, hη]; ring

private lemma isStarProjection_one_sub {E : H →L[ℂ] H} (hE : IsStarProjection E) :
    IsStarProjection (1 - E) := by
  refine ⟨?_, IsSelfAdjoint.sub (IsSelfAdjoint.one _) hE.isSelfAdjoint⟩
  change (1 - E) * (1 - E) = 1 - E
  have hidem : E * E = E := hE.isIdempotentElem
  rw [sub_mul, one_mul, mul_sub, mul_one, hidem, sub_self, sub_zero]

omit [CompleteSpace H] in
private lemma one_sub_mem_centralizer {S : Set (H →L[ℂ] H)} {E : H →L[ℂ] H}
    (hE : E ∈ Set.centralizer S) : (1 - E) ∈ Set.centralizer S := by
  intro X hX
  have hEX : X * E = E * X := hE X hX
  rw [mul_sub, sub_mul, mul_one, one_mul, hEX]

private lemma isSelfAdjoint_starProjection_sub (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    IsSelfAdjoint K.starProjection := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right K x y

private lemma isStarProjection_sub (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    IsStarProjection K.starProjection :=
  ⟨Submodule.isIdempotentElem_starProjection K, isSelfAdjoint_starProjection_sub K⟩

private lemma starProjection_norm_apply_le {E : H →L[ℂ] H} (hE : IsStarProjection E) (x : H) :
    ‖E x‖ ≤ ‖x‖ := by
  have hsa : ContinuousLinearMap.adjoint E = E := hE.isSelfAdjoint
  have hsq : ‖E x‖ ^ 2 ≤ ‖E x‖ * ‖x‖ := by
    have h1 : (‖E x‖ : ℝ) ^ 2 = RCLike.re ⟪E x, E x⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖E x‖ ^ 2 = (((‖E x‖ : ℝ) : ℂ) ^ 2).re
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have h2 : ⟪E x, E x⟫_ℂ = ⟪E x, x⟫_ℂ := by
      calc ⟪E x, E x⟫_ℂ = ⟪ContinuousLinearMap.adjoint E (E x), x⟫_ℂ := by
            rw [← adjoint_inner_left]
        _ = ⟪(E * E) x, x⟫_ℂ := by rw [hsa]; rfl
        _ = ⟪E x, x⟫_ℂ := by rw [hE.isIdempotentElem.eq]
    rw [h1, h2]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hx : ‖E x‖ = 0
  · rw [hx]; exact norm_nonneg x
  · have hpos : 0 < ‖E x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    nlinarith

private lemma norm_one_sub_proj_mul_le_rankOneDefect (S : Set (H →L[ℂ] H)) (T E : H →L[ℂ] H)
    (hE : IsStarProjection E) (hEc : E ∈ Set.centralizer S) :
    ‖(1 - E) * T * E‖ ≤ rankOneDefect S T := by
  apply ContinuousLinearMap.opNorm_le_bound _ (rankOneDefect_nonneg S T)
  intro x
  set w : H := ((1 - E) * T * E) x
  by_cases hw : w = 0
  · simp only [hw, norm_zero]
    exact mul_nonneg (rankOneDefect_nonneg S T) (norm_nonneg x)
  have hEx : E x ≠ 0 := by
    intro h0
    apply hw
    simp [w, h0]
  have hEx_pos : 0 < ‖E x‖ := norm_pos_iff.mpr hEx
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  set ξ : H := ((‖E x‖ : ℂ)⁻¹) • (E x)
  set η : H := ((‖w‖ : ℂ)⁻¹) • w
  have hξ : ‖ξ‖ = 1 := by
    simp [ξ, norm_smul, inv_mul_cancel₀ hEx_pos.ne']
  have hη : ‖η‖ = 1 := by
    simp [η, norm_smul, inv_mul_cancel₀ hw_pos.ne']
  have hE1E : E * (1 - E) = 0 := by
    have hidem : E * E = E := hE.isIdempotentElem
    rw [mul_sub, mul_one, hidem, sub_self]
  have h1Ew : (1 - E) w = w := by
    have h1E : (1 - E) * (1 - E) = 1 - E := (isStarProjection_one_sub hE).isIdempotentElem
    change ((1 - E) * ((1 - E) * T * E)) x = ((1 - E) * T * E) x
    rw [← mul_assoc, ← mul_assoc, h1E]
  have hann : ∀ X ∈ S, ⟪X ξ, η⟫_ℂ = 0 := by
    intro X hX
    have hXE : X * E = E * X := hEc X hX
    have hinner : ⟪X (E x), w⟫_ℂ = 0 := by
      calc ⟪X (E x), w⟫_ℂ = ⟪(X * E) x, (1 - E) w⟫_ℂ := by rw [h1Ew]; rfl
        _ = ⟪(E * X) x, (1 - E) w⟫_ℂ := by rw [hXE]
        _ = ⟪E (X x), (1 - E) w⟫_ℂ := rfl
        _ = ⟪X x, ContinuousLinearMap.adjoint E ((1 - E) w)⟫_ℂ := by rw [← adjoint_inner_right]
        _ = ⟪X x, (E * (1 - E)) w⟫_ℂ := by
            have hsa : ContinuousLinearMap.adjoint E = E := hE.isSelfAdjoint
            rw [hsa]; rfl
        _ = 0 := by rw [hE1E]; simp
    simp only [ξ, η, map_smul, inner_smul_left, inner_smul_right, hinner, mul_zero]
  have hTξ : ⟪T ξ, η⟫_ℂ = ((‖E x‖ : ℂ)⁻¹ * (‖w‖ : ℂ)⁻¹) * (‖w‖ : ℂ) ^ 2 := by
    have h1Esa : ContinuousLinearMap.adjoint (1 - E) = 1 - E :=
      (isStarProjection_one_sub hE).isSelfAdjoint
    have hTw : ⟪T (E x), w⟫_ℂ = (‖w‖ : ℂ) ^ 2 := by
      calc ⟪T (E x), w⟫_ℂ = ⟪T (E x), (1 - E) w⟫_ℂ := by rw [h1Ew]
        _ = ⟪ContinuousLinearMap.adjoint (1 - E) (T (E x)), w⟫_ℂ := by rw [← adjoint_inner_left]
        _ = ⟪w, w⟫_ℂ := by rw [h1Esa]; rfl
        _ = (‖w‖ : ℂ) ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    simp only [ξ, η, map_smul, inner_smul_left, inner_smul_right, hTw]
    simp only [map_inv₀, Complex.conj_ofReal]
    ring
  have hmem : ‖⟪T ξ, η⟫_ℂ‖ ∈ {r : ℝ | ∃ ξ η : H, ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧
      (∀ X ∈ S, ⟪X ξ, η⟫_ℂ = 0) ∧ r = ‖⟪T ξ, η⟫_ℂ‖} :=
    ⟨ξ, η, hξ, hη, hann, rfl⟩
  have hle : ‖⟪T ξ, η⟫_ℂ‖ ≤ rankOneDefect S T :=
    le_csSup (rankOneDefect_bddAbove S T) hmem
  have hval : ‖⟪T ξ, η⟫_ℂ‖ = ‖w‖ / ‖E x‖ := by
    rw [hTξ]
    simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hEx_pos.le,
      Real.norm_of_nonneg hw_pos.le]
    field_simp
  rw [hval, div_le_iff₀ hEx_pos] at hle
  calc ‖w‖ ≤ rankOneDefect S T * ‖E x‖ := hle
    _ ≤ rankOneDefect S T * ‖x‖ :=
      mul_le_mul_of_nonneg_left (starProjection_norm_apply_le hE x) (rankOneDefect_nonneg S T)

private lemma norm_commutator_proj_le_rankOneDefect (S : Set (H →L[ℂ] H)) (T E : H →L[ℂ] H)
    (hE : IsStarProjection E) (hEc : E ∈ Set.centralizer S) :
    ‖T * E - E * T‖ ≤ rankOneDefect S T := by
  have h1E : IsStarProjection (1 - E) := isStarProjection_one_sub hE
  have h1Ec : (1 - E) ∈ Set.centralizer S := one_sub_mem_centralizer hEc
  have hA : ‖(1 - E) * T * E‖ ≤ rankOneDefect S T :=
    norm_one_sub_proj_mul_le_rankOneDefect S T E hE hEc
  have hB : ‖E * T * (1 - E)‖ ≤ rankOneDefect S T := by
    have h := norm_one_sub_proj_mul_le_rankOneDefect S T (1 - E) h1E h1Ec
    simpa [sub_sub_cancel] using h
  apply ContinuousLinearMap.opNorm_le_bound _ (rankOneDefect_nonneg S T)
  intro x
  have hdecomp : T * E - E * T = (1 - E) * T * E - E * T * (1 - E) := by noncomm_ring
  rw [hdecomp]
  set a : H := ((1 - E) * T * E) x
  set b : H := (E * T * (1 - E)) x
  have hE1E : E * (1 - E) = 0 := by
    have hidem : E * E = E := hE.isIdempotentElem
    rw [mul_sub, mul_one, hidem, sub_self]
  have hsa : ContinuousLinearMap.adjoint E = E := hE.isSelfAdjoint
  have hab : ⟪a, b⟫_ℂ = 0 := by
    calc ⟪((1 - E) * T * E) x, (E * T * (1 - E)) x⟫_ℂ
        = ⟪(1 - E) ((T * E) x), E ((T * (1 - E)) x)⟫_ℂ := rfl
      _ = ⟪ContinuousLinearMap.adjoint E ((1 - E) ((T * E) x)), (T * (1 - E)) x⟫_ℂ := by
          rw [← adjoint_inner_left]
      _ = ⟪(E * (1 - E)) ((T * E) x), (T * (1 - E)) x⟫_ℂ := by rw [hsa]; rfl
      _ = 0 := by rw [hE1E]; simp
  have hEx1Ex : ⟪E x, (1 - E) x⟫_ℂ = 0 := by
    calc ⟪E x, (1 - E) x⟫_ℂ = ⟪x, ContinuousLinearMap.adjoint E ((1 - E) x)⟫_ℂ := by
          rw [← adjoint_inner_right]
      _ = ⟪x, (E * (1 - E)) x⟫_ℂ := by rw [hsa]; rfl
      _ = 0 := by rw [hE1E]; simp
  have hpyth_ab : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hab]; simp
  have hpyth_x : ‖E x‖ ^ 2 + ‖(1 - E) x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hx : E x + (1 - E) x = x := by simp
    calc ‖E x‖ ^ 2 + ‖(1 - E) x‖ ^ 2 = ‖E x + (1 - E) x‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := ℂ), hEx1Ex]; simp
      _ = ‖x‖ ^ 2 := by rw [hx]
  have ha_le : ‖a‖ ≤ rankOneDefect S T * ‖E x‖ := by
    have ha_eq : a = ((1 - E) * T * E) (E x) := by
      have hidem : E * E = E := hE.isIdempotentElem
      change ((1 - E) * T * E) x = (((1 - E) * T * E) * E) x
      rw [mul_assoc ((1 - E) * T) E E, hidem]
    rw [ha_eq]
    exact (((1 - E) * T * E).le_opNorm (E x)).trans
      (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hb_le : ‖b‖ ≤ rankOneDefect S T * ‖(1 - E) x‖ := by
    have hb_eq : b = (E * T * (1 - E)) ((1 - E) x) := by
      have hidem : (1 - E) * (1 - E) = 1 - E := h1E.isIdempotentElem
      change (E * T * (1 - E)) x = ((E * T * (1 - E)) * (1 - E)) x
      rw [mul_assoc (E * T) (1 - E) (1 - E), hidem]
    rw [hb_eq]
    exact ((E * T * (1 - E)).le_opNorm ((1 - E) x)).trans
      (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
  have hsq : ‖((1 - E) * T * E - E * T * (1 - E)) x‖ ^ 2 ≤ (rankOneDefect S T * ‖x‖) ^ 2 := by
    change ‖a - b‖ ^ 2 ≤ (rankOneDefect S T * ‖x‖) ^ 2
    rw [hpyth_ab]
    have ha2 : ‖a‖ ^ 2 ≤ (rankOneDefect S T * ‖E x‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg a, mul_nonneg (rankOneDefect_nonneg S T) (norm_nonneg (E x))]) ha_le
    have hb2 : ‖b‖ ^ 2 ≤ (rankOneDefect S T * ‖(1 - E) x‖) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg b, mul_nonneg (rankOneDefect_nonneg S T) (norm_nonneg ((1 - E) x))]) hb_le
    have hmul_sq : (rankOneDefect S T * ‖E x‖) ^ 2 + (rankOneDefect S T * ‖(1 - E) x‖) ^ 2 =
        (rankOneDefect S T * ‖x‖) ^ 2 := by
      calc (rankOneDefect S T * ‖E x‖) ^ 2 + (rankOneDefect S T * ‖(1 - E) x‖) ^ 2
          = (rankOneDefect S T) ^ 2 * (‖E x‖ ^ 2 + ‖(1 - E) x‖ ^ 2) := by ring
        _ = (rankOneDefect S T) ^ 2 * ‖x‖ ^ 2 := by rw [hpyth_x]
        _ = (rankOneDefect S T * ‖x‖) ^ 2 := by ring
    linarith
  have hnn1 : 0 ≤ ‖((1 - E) * T * E - E * T * (1 - E)) x‖ := norm_nonneg _
  have hnn2 : 0 ≤ rankOneDefect S T * ‖x‖ := mul_nonneg (rankOneDefect_nonneg S T) (norm_nonneg x)
  nlinarith

private lemma norm_le_of_selfAdjoint_abs_re_inner_le {D : H →L[ℂ] H} (hD : IsSelfAdjoint D)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ x : H, |RCLike.re ⟪D x, x⟫_ℂ| ≤ c * ‖x‖ ^ 2) :
    ‖D‖ ≤ c := by
  have hsym : ∀ x y : H, ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ := fun x y => by
    have hsa : ContinuousLinearMap.adjoint D = D := hD
    rw [← adjoint_inner_right, hsa]
  have hre : ∀ x y : H, RCLike.re ⟪D x, y⟫_ℂ ≤ c / 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    intro x y
    have hpol : 4 * RCLike.re ⟪D x, y⟫_ℂ =
        RCLike.re ⟪D (x + y), x + y⟫_ℂ - RCLike.re ⟪D (x - y), x - y⟫_ℂ := by
      have h1 : ⟪D (x + y), x + y⟫_ℂ = ⟪D x, x⟫_ℂ + ⟪D x, y⟫_ℂ + ⟪D y, x⟫_ℂ + ⟪D y, y⟫_ℂ := by
        simp [map_add, inner_add_left, inner_add_right]; ring
      have h2 : ⟪D (x - y), x - y⟫_ℂ = ⟪D x, x⟫_ℂ - ⟪D x, y⟫_ℂ - ⟪D y, x⟫_ℂ + ⟪D y, y⟫_ℂ := by
        simp [map_sub, inner_sub_left, inner_sub_right]; ring
      have h3 : RCLike.re ⟪D y, x⟫_ℂ = RCLike.re ⟪D x, y⟫_ℂ := by
        rw [hsym y x, ← inner_conj_symm]
        exact Complex.conj_re _
      rw [h1, h2]
      simp only [map_add, map_sub, h3]
      ring
    have hb1 := (le_abs_self _).trans (h (x + y))
    have hb2 := (neg_le_abs _).trans (h (x - y))
    have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm ℂ x y
      nlinarith
    nlinarith
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  by_cases hDx : D x = 0
  · simp [hDx, mul_nonneg hc (norm_nonneg x)]
  by_cases hx : x = 0
  · simp [hx]
  have hDx_pos : 0 < ‖D x‖ := norm_pos_iff.mpr hDx
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set y : H := ((‖x‖ / ‖D x‖ : ℝ) : ℂ) • D x
  have hy_norm : ‖y‖ = ‖x‖ := by
    simp [y, norm_smul, abs_of_nonneg (div_nonneg hx_pos.le hDx_pos.le)]
    field_simp
  have hinner : RCLike.re ⟪D x, y⟫_ℂ = ‖x‖ * ‖D x‖ := by
    simp only [y, inner_smul_right, inner_self_eq_norm_sq_to_K]
    change ((((‖x‖ / ‖D x‖ : ℝ) : ℂ) * ((‖D x‖ : ℂ) ^ 2)).re) = ‖x‖ * ‖D x‖
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    field_simp
  have hbound := hre x y
  rw [hinner, hy_norm] at hbound
  nlinarith

private lemma spectral_telescoping_bound {Y : H →L[ℂ] H} (hYsa : IsSelfAdjoint Y)
    {N : ℕ} (hN : 0 < N) (E : ℝ → (H →L[ℂ] H))
    (hE_proj : ∀ s, IsStarProjection (E s))
    (hE_commY : ∀ s, Commute (E s) Y)
    (hE_mul : ∀ {s t : ℝ}, s ≤ t → E s * E t = E t ∧ E t * E s = E t)
    (hE1 : E 1 = 0)
    (hP0_Y : ∀ x : H, Y ((1 - E 0) x) = 0)
    (hPk_lo : ∀ (k : Fin N) (x : H),
      ((k.val : ℝ) / (N : ℝ)) * ‖(E ((k.val : ℝ) / (N : ℝ)) - E (((k.val + 1 : ℕ) : ℝ) / (N : ℝ))) x‖ ^ 2 ≤
        RCLike.re ⟪Y ((E ((k.val : ℝ) / (N : ℝ)) - E (((k.val + 1 : ℕ) : ℝ) / (N : ℝ))) x),
          (E ((k.val : ℝ) / (N : ℝ)) - E (((k.val + 1 : ℕ) : ℝ) / (N : ℝ))) x⟫_ℂ)
    (hPk_hi : ∀ (k : Fin N) (x : H),
      RCLike.re ⟪Y ((E ((k.val : ℝ) / (N : ℝ)) - E (((k.val + 1 : ℕ) : ℝ) / (N : ℝ))) x),
          (E ((k.val : ℝ) / (N : ℝ)) - E (((k.val + 1 : ℕ) : ℝ) / (N : ℝ))) x⟫_ℂ ≤
        (((k.val + 1 : ℕ) : ℝ) / (N : ℝ)) * ‖(E ((k.val : ℝ) / (N : ℝ)) - E (((k.val + 1 : ℕ) : ℝ) / (N : ℝ))) x‖ ^ 2) :
    ‖Y - ((N : ℝ)⁻¹ : ℂ) • ∑ k : Fin N, E ((k.val : ℝ) / (N : ℝ))‖ ≤ (N : ℝ)⁻¹ := by
  let t : ℕ → ℝ := fun k => (k : ℝ) / (N : ℝ)
  let P : Fin N → (H →L[ℂ] H) := fun k => E (t k.val) - E (t (k.val + 1))
  let P0 : H →L[ℂ] H := 1 - E 0
  let D : H →L[ℂ] H := Y - ((N : ℝ)⁻¹ : ℂ) • ∑ k : Fin N, E (t k.val)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hD_sa : IsSelfAdjoint D := by
    refine IsSelfAdjoint.sub hYsa ?_
    change star (((N : ℝ)⁻¹ : ℂ) • ∑ k : Fin N, E (t k.val)) =
      ((N : ℝ)⁻¹ : ℂ) • ∑ k : Fin N, E (t k.val)
    rw [star_smul, star_sum]
    congr 1
    · simp
    · apply Finset.sum_congr rfl; intro k _; exact (hE_proj _).isSelfAdjoint.star_eq
  have hD_commE : ∀ s, Commute D (E s) := by
    intro s
    have h1 : Commute Y (E s) := (hE_commY s).symm
    have h2 : Commute (∑ k : Fin N, E (t k.val)) (E s) := by
      rw [Commute, SemiconjBy, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rcases le_total (t k.val) s with hle | hle
      · rw [(hE_mul hle).1, (hE_mul hle).2]
      · rw [(hE_mul hle).1, (hE_mul hle).2]
    exact h1.sub_left (h2.smul_left _)
  have hP0_proj : IsStarProjection P0 := isStarProjection_one_sub (hE_proj 0)
  have hP_proj : ∀ k : Fin N, IsStarProjection (P k) := by
    intro k
    have hle : t k.val ≤ t (k.val + 1) := div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
    refine ⟨?_, IsSelfAdjoint.sub (hE_proj _).isSelfAdjoint (hE_proj _).isSelfAdjoint⟩
    change (E (t k.val) - E (t (k.val + 1))) * (E (t k.val) - E (t (k.val + 1))) =
      E (t k.val) - E (t (k.val + 1))
    rw [sub_mul, mul_sub, mul_sub, (hE_proj _).isIdempotentElem.eq, (hE_proj _).isIdempotentElem.eq,
      (hE_mul hle).1, (hE_mul hle).2]
    abel
  have hP0_orth : ∀ k : Fin N, P0 * P k = 0 := by
    intro k
    have h0k : 0 ≤ t k.val := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    have h0k1 : 0 ≤ t (k.val + 1) := div_nonneg (Nat.cast_nonneg _) hN_pos.le
    change (1 - E 0) * (E (t k.val) - E (t (k.val + 1))) = 0
    rw [sub_mul, one_mul, mul_sub, (hE_mul h0k).1, (hE_mul h0k1).1, sub_self]
  have hP_orth : ∀ i j : Fin N, i ≠ j → P i * P j = 0 := by
    intro i j hij
    wlog hlt : i.val < j.val generalizing i j
    · have hgt : j.val < i.val := by omega
      have hs := congrArg star (this j i hij.symm hgt)
      simpa [star_mul, (hP_proj _).isSelfAdjoint.star_eq] using hs
    have h1 : t (i.val + 1) ≤ t j.val := div_le_div_of_nonneg_right (by exact_mod_cast hlt) hN_pos.le
    have h2 : t i.val ≤ t j.val := div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
    have h3 : t (i.val + 1) ≤ t (j.val + 1) := div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
    have h4 : t i.val ≤ t (j.val + 1) := div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
    change (E (t i.val) - E (t (i.val + 1))) * (E (t j.val) - E (t (j.val + 1))) = 0
    simp only [sub_mul, mul_sub, (hE_mul h2).1, (hE_mul h4).1, (hE_mul h1).1, (hE_mul h3).1, sub_self]
  have hsum_P : P0 + ∑ k : Fin N, P k = 1 := by
    have htel : ∑ k : Fin N, (E (t k.val) - E (t (k.val + 1))) = E (t 0) - E (t N) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => E (t k) - E (t (k + 1)))]
      exact Finset.sum_range_sub' (fun k => E (t k)) N
    have ht0 : t 0 = 0 := by simp [t]
    have htN : t N = 1 := by simp [t, div_self hN_pos.ne']
    simp only [P0, P, htel, ht0, htN, hE1, sub_zero, sub_add_cancel]
  apply norm_le_of_selfAdjoint_abs_re_inner_le hD_sa (inv_nonneg.mpr hN_pos.le)
  intro x
  have hD_commP0 : Commute D P0 := (Commute.one_right D).sub_right (hD_commE 0)
  have hD_commP : ∀ k : Fin N, Commute D (P k) := fun k => (hD_commE _).sub_right (hD_commE _)
  have hcross : ∀ (Q1 Q2 : H →L[ℂ] H), IsSelfAdjoint Q1 → IsSelfAdjoint Q2 →
      Commute D Q1 → Q1 * Q2 = 0 → ⟪D (Q1 x), Q2 x⟫_ℂ = 0 := by
    intro Q1 Q2 hQ1 hQ2 hDQ1 h0
    have hQ2Q1 : Q2 * Q1 = 0 := by
      have := congrArg star h0
      simpa [star_mul, hQ1.star_eq, hQ2.star_eq] using this
    have hQ2a : ContinuousLinearMap.adjoint Q2 = Q2 := hQ2
    calc ⟪D (Q1 x), Q2 x⟫_ℂ = ⟪ContinuousLinearMap.adjoint Q2 (D (Q1 x)), x⟫_ℂ := by
          rw [← adjoint_inner_left]
      _ = ⟪(Q2 * (D * Q1)) x, x⟫_ℂ := by rw [hQ2a]; rfl
      _ = ⟪(Q2 * (Q1 * D)) x, x⟫_ℂ := by rw [hDQ1.eq]
      _ = ⟪((Q2 * Q1) * D) x, x⟫_ℂ := by rw [mul_assoc]
      _ = 0 := by rw [hQ2Q1]; simp
  have hcross_id : ∀ (Q1 Q2 : H →L[ℂ] H), IsSelfAdjoint Q1 → IsSelfAdjoint Q2 →
      Q1 * Q2 = 0 → ⟪Q1 x, Q2 x⟫_ℂ = 0 := by
    intro Q1 Q2 hQ1 hQ2 h0
    have hQ2Q1 : Q2 * Q1 = 0 := by
      have := congrArg star h0
      simpa [star_mul, hQ1.star_eq, hQ2.star_eq] using this
    have hQ2a : ContinuousLinearMap.adjoint Q2 = Q2 := hQ2
    calc ⟪Q1 x, Q2 x⟫_ℂ = ⟪ContinuousLinearMap.adjoint Q2 (Q1 x), x⟫_ℂ := by
          rw [← adjoint_inner_left]
      _ = ⟪(Q2 * Q1) x, x⟫_ℂ := by rw [hQ2a]; rfl
      _ = 0 := by rw [hQ2Q1]; simp
  have hx_eq : x = P0 x + ∑ k : Fin N, P k x := by
    have := congrArg (fun f : H →L[ℂ] H => f x) hsum_P
    simpa using this.symm
  have hDx_inner : ⟪D x, x⟫_ℂ = ⟪D (P0 x), P0 x⟫_ℂ + ∑ k : Fin N, ⟪D (P k x), P k x⟫_ℂ := by
    conv_lhs => rw [hx_eq]
    rw [map_add, map_sum, inner_add_left, inner_add_right, inner_add_right,
      sum_inner, inner_sum, inner_sum]
    have h1 : ∑ k : Fin N, ⟪D (P0 x), P k x⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun k _ => hcross P0 (P k) hP0_proj.isSelfAdjoint (hP_proj k).isSelfAdjoint hD_commP0 (hP0_orth k)
    have h2 : ∑ k : Fin N, ⟪D (P k x), P0 x⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun k _ => hcross (P k) P0 (hP_proj k).isSelfAdjoint hP0_proj.isSelfAdjoint (hD_commP k) (by
        have := congrArg star (hP0_orth k)
        simpa [star_mul, hP0_proj.isSelfAdjoint.star_eq, (hP_proj k).isSelfAdjoint.star_eq] using this)
    have h3 : ∑ j : Fin N, ⟪∑ i : Fin N, D (P i x), P j x⟫_ℂ = ∑ i : Fin N, ⟪D (P i x), P i x⟫_ℂ := by
      apply Finset.sum_congr rfl; intro j _
      rw [sum_inner, Finset.sum_eq_single j]
      · intro i _ hij
        exact hcross (P i) (P j) (hP_proj i).isSelfAdjoint (hP_proj j).isSelfAdjoint (hD_commP i) (hP_orth i j hij)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h1, h2, h3]; ring
  have hx_norm_sq : ‖x‖ ^ 2 = ‖P0 x‖ ^ 2 + ∑ k : Fin N, ‖P k x‖ ^ 2 := by
    have hxx : ⟪x, x⟫_ℂ = ⟪P0 x, P0 x⟫_ℂ + ∑ k : Fin N, ⟪P k x, P k x⟫_ℂ := by
      conv_lhs => rw [hx_eq]
      rw [inner_add_left, inner_add_right, inner_add_right, sum_inner, inner_sum, inner_sum]
      have h1 : ∑ k : Fin N, ⟪P0 x, P k x⟫_ℂ = 0 :=
        Finset.sum_eq_zero fun k _ => hcross_id P0 (P k) hP0_proj.isSelfAdjoint (hP_proj k).isSelfAdjoint (hP0_orth k)
      have h2 : ∑ k : Fin N, ⟪P k x, P0 x⟫_ℂ = 0 :=
        Finset.sum_eq_zero fun k _ => hcross_id (P k) P0 (hP_proj k).isSelfAdjoint hP0_proj.isSelfAdjoint (by
          have := congrArg star (hP0_orth k)
          simpa [star_mul, hP0_proj.isSelfAdjoint.star_eq, (hP_proj k).isSelfAdjoint.star_eq] using this)
      have h3 : ∑ j : Fin N, ⟪∑ i : Fin N, P i x, P j x⟫_ℂ = ∑ i : Fin N, ⟪P i x, P i x⟫_ℂ := by
        apply Finset.sum_congr rfl; intro j _
        rw [sum_inner, Finset.sum_eq_single j]
        · intro i _ hij
          exact hcross_id (P i) (P j) (hP_proj i).isSelfAdjoint (hP_proj j).isSelfAdjoint (hP_orth i j hij)
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [h1, h2, h3]; ring
    have hre_xx := congrArg Complex.re hxx
    simp only [Complex.add_re, Complex.re_sum] at hre_xx
    have hnorm_re : ∀ y : H, (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := fun y => by
      rw [inner_self_eq_norm_sq_to_K]
      change (((‖y‖ : ℝ) : ℂ) ^ 2).re = ‖y‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp_rw [hnorm_re] at hre_xx
    exact hre_xx
  have hDP0 : D (P0 x) = 0 := by
    have hEP0 : ∀ k : Fin N, E (t k.val) (P0 x) = 0 := by
      intro k
      have h0k : 0 ≤ t k.val := div_nonneg (Nat.cast_nonneg _) hN_pos.le
      change (E (t k.val) * (1 - E 0)) x = 0
      rw [mul_sub, mul_one, (hE_mul h0k).2, sub_self]; simp
    have hY0 : Y (P0 x) = 0 := hP0_Y x
    simp only [D, sub_apply, smul_apply, ContinuousLinearMap.sum_apply, hY0, hEP0,
      Finset.sum_const_zero, smul_zero, sub_self]
  have hDPk : ∀ k : Fin N, |RCLike.re ⟪D (P k x), P k x⟫_ℂ| ≤ (N : ℝ)⁻¹ * ‖P k x‖ ^ 2 := by
    intro k
    set v : H := P k x
    have hsumE_v : (∑ j : Fin N, E (t j.val)) v = ((k.val + 1 : ℕ) : ℂ) • v := by
      have hEj : ∀ j : Fin N, E (t j.val) v = if j.val ≤ k.val then v else 0 := by
        intro j
        split_ifs with hjk
        · have hle : t j.val ≤ t k.val := div_le_div_of_nonneg_right (by norm_cast) hN_pos.le
          have hle2 : t j.val ≤ t (k.val + 1) := div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
          change (E (t j.val) * (E (t k.val) - E (t (k.val + 1)))) x = (E (t k.val) - E (t (k.val + 1))) x
          rw [mul_sub, (hE_mul hle).1, (hE_mul hle2).1]
        · have hle : t (k.val + 1) ≤ t j.val := div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
          have hle2 : t k.val ≤ t j.val := div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
          change (E (t j.val) * (E (t k.val) - E (t (k.val + 1)))) x = 0
          rw [mul_sub, (hE_mul hle2).2, (hE_mul hle).2, sub_self]; simp
      rw [ContinuousLinearMap.sum_apply]
      simp_rw [hEj]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, Nat.cast_smul_eq_nsmul]
      congr 1
      have hcard : (Finset.univ.filter (fun j : Fin N => j.val ≤ k.val)).card = k.val + 1 := by
        have heq : Finset.univ.filter (fun j : Fin N => j.val ≤ k.val) = Finset.Iic k := by
          ext j
          exact Finset.mem_filter.trans
            ⟨fun h => Finset.mem_Iic.mpr (Fin.le_iff_val_le_val.mpr h.2),
             fun h => ⟨Finset.mem_univ j, Fin.le_iff_val_le_val.mp (Finset.mem_Iic.mp h)⟩⟩
        rw [heq, Fin.card_Iic]
      rw [hcard]
    have hre_vv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change (((‖v‖ : ℝ) : ℂ) ^ 2).re = ‖v‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hDv : RCLike.re ⟪D v, v⟫_ℂ = RCLike.re ⟪Y v, v⟫_ℂ - t (k.val + 1) * ‖v‖ ^ 2 := by
      have h1 : D v = Y v - ((t (k.val + 1) : ℂ)) • v := by
        simp only [D, sub_apply, smul_apply, hsumE_v, smul_smul, t]
        congr 2; push_cast; ring
      rw [h1, inner_sub_left, inner_smul_left, map_sub, Complex.conj_ofReal]
      change (⟪Y v, v⟫_ℂ).re - (((t (k.val + 1) : ℝ) : ℂ) * ⟪v, v⟫_ℂ).re =
        (⟪Y v, v⟫_ℂ).re - t (k.val + 1) * ‖v‖ ^ 2
      rw [Complex.re_ofReal_mul, hre_vv]
    have ht_diff : t (k.val + 1) - t k.val = (N : ℝ)⁻¹ := by
      dsimp [t]; push_cast; field_simp; ring
    have hlo := hPk_lo k x
    have hhi := hPk_hi k x
    rw [hDv, abs_le]
    constructor <;> nlinarith [ht_diff, hlo, hhi]
  have hre_Dx : RCLike.re ⟪D x, x⟫_ℂ = ∑ k : Fin N, RCLike.re ⟪D (P k x), P k x⟫_ℂ := by
    have h1 := congrArg Complex.re hDx_inner
    simp only [Complex.add_re, Complex.re_sum, hDP0, inner_zero_left, Complex.zero_re, zero_add] at h1
    exact h1
  rw [hre_Dx]
  calc |∑ k : Fin N, RCLike.re ⟪D (P k x), P k x⟫_ℂ|
      ≤ ∑ k : Fin N, |RCLike.re ⟪D (P k x), P k x⟫_ℂ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin N, (N : ℝ)⁻¹ * ‖P k x‖ ^ 2 := Finset.sum_le_sum fun k _ => hDPk k
    _ = (N : ℝ)⁻¹ * ∑ k : Fin N, ‖P k x‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ)⁻¹ * ‖x‖ ^ 2 := by
        rw [hx_norm_sq]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (inv_nonneg.mpr hN_pos.le)

private lemma spectral_proj_approx {S : StarSubalgebra ℂ (H →L[ℂ] H)} {Y : H →L[ℂ] H}
    (hY : Y ∈ Set.centralizer (S : Set (H →L[ℂ] H))) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    {N : ℕ} (hN : 0 < N) :
    ∃ E : Fin N → (H →L[ℂ] H),
      (∀ k, IsStarProjection (E k) ∧ E k ∈ Set.centralizer (S : Set (H →L[ℂ] H))) ∧
      ‖Y - ((N : ℝ)⁻¹ : ℂ) • ∑ k : Fin N, E k‖ ≤ (N : ℝ)⁻¹ := by
  have hYsa : IsSelfAdjoint Y := IsSelfAdjoint.of_nonneg hY0
  have hspec : ∀ s ∈ spectrum ℝ Y, 0 ≤ s ∧ s ≤ 1 := by
    intro s hs
    refine ⟨(StarOrderedRing.nonneg_iff_spectrum_nonneg Y).mp hY0 s hs, ?_⟩
    have hle : cfc (id : ℝ → ℝ) Y ≤ cfc (fun _ : ℝ => (1 : ℝ)) Y := by
      rw [cfc_id ℝ Y, cfc_const (1 : ℝ) Y]; simpa using hY1
    exact (cfc_le_iff id (fun _ => (1 : ℝ)) Y continuousOn_id continuousOn_const).mp hle s hs
  let g : ℝ → ℝ → ℝ := fun t s => max 0 (s - t)
  let hfun : ℝ → ℝ → ℝ := fun t s => max 0 (t - s)
  let A : ℝ → (H →L[ℂ] H) := fun t => cfc (g t) Y
  let B : ℝ → (H →L[ℂ] H) := fun t => cfc (hfun t) Y
  have hA_cont : ∀ t, Continuous (g t) := fun t =>
    continuous_const.max (continuous_id.sub continuous_const)
  have hB_cont : ∀ t, Continuous (hfun t) := fun t =>
    continuous_const.max (continuous_const.sub continuous_id)
  have hA_nonneg : ∀ t, 0 ≤ A t := fun t => cfc_nonneg (fun s _ => le_max_left 0 (s - t))
  have hB_nonneg : ∀ t, 0 ≤ B t := fun t => cfc_nonneg (fun s _ => le_max_left 0 (t - s))
  have hAB_zero : ∀ t, A t * B t = 0 := by
    intro t
    have hmul : A t * B t = cfc (fun s => g t s * hfun t s) Y := by
      rw [← cfc_mul (f := g t) (g := hfun t) (a := Y) ((hA_cont t).continuousOn)
        ((hB_cont t).continuousOn)]
    rw [hmul]
    have hzero : ∀ s ∈ spectrum ℝ Y, g t s * hfun t s = 0 := by
      intro s _
      simp only [g, hfun]
      rcases le_total s t with hst | hts
      · rw [max_eq_left (by linarith : s - t ≤ 0)]; simp
      · rw [max_eq_left (by linarith : t - s ≤ 0)]; simp
    rw [cfc_congr hzero, cfc_const (0 : ℝ) Y, map_zero]
  have hY_sub : ∀ t : ℝ, Y - (t : ℂ) • (1 : H →L[ℂ] H) = A t - B t := by
    intro t
    have h1 : A t - B t = cfc (fun s => g t s - hfun t s) Y := by
      rw [← cfc_sub (f := g t) (g := hfun t) (a := Y) ((hA_cont t).continuousOn)
        ((hB_cont t).continuousOn)]
    rw [h1]
    have heq : ∀ s ∈ spectrum ℝ Y, g t s - hfun t s = s - t := by
      intro s _
      simp only [g, hfun]
      rcases le_total s t with hst | hts
      · rw [max_eq_left (by linarith : s - t ≤ 0), max_eq_right (by linarith : 0 ≤ t - s)]; ring
      · rw [max_eq_right (by linarith : 0 ≤ s - t), max_eq_left (by linarith : t - s ≤ 0)]; ring
    have hsub_eq : cfc (fun s : ℝ => s - t) Y = cfc (fun s : ℝ => s) Y - cfc (fun _ : ℝ => t) Y :=
      cfc_sub (f := fun s : ℝ => s) (g := fun _ : ℝ => t) (a := Y)
        continuousOn_id continuousOn_const
    rw [cfc_congr heq, hsub_eq, cfc_id' ℝ Y, cfc_const t Y]
    ext x
    simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]
  have hA_comm : ∀ t, A t ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
    intro t X hX
    exact ((Commute.cfc_real (a := Y) (b := X) (hY X hX).symm (g t)).symm)
  have hA_commY : ∀ t, Commute (A t) Y := fun t =>
    Commute.cfc_real (a := Y) (b := Y) (Commute.refl Y) (g t)
  let L : ℝ → Submodule ℂ H := fun t => LinearMap.ker (A t).toLinearMap
  have hL_closed : ∀ t, IsClosed (L t : Set H) := fun t =>
    isClosed_singleton.preimage (A t).continuous
  haveI : ∀ t, CompleteSpace (L t) := fun t => (hL_closed t).completeSpace_coe
  haveI : ∀ t, (L t).HasOrthogonalProjection := fun _ => inferInstance
  let E : ℝ → (H →L[ℂ] H) := fun t => 1 - (L t).starProjection
  have hL_starProj : ∀ t, IsStarProjection (L t).starProjection := fun t =>
    isStarProjection_sub (L t)
  have hE_proj : ∀ t, IsStarProjection (E t) := fun t =>
    isStarProjection_one_sub (hL_starProj t)
  have hL_comm : ∀ (t : ℝ) (Z : H →L[ℂ] H), Commute (A t) Z → Commute (A t) (star Z) →
      Commute (E t) Z := by
    intro t Z hZ hZs
    have hL_inv : ∀ z ∈ L t, Z z ∈ L t := by
      intro z hz
      have h1 : (A t * Z) z = (Z * A t) z := congrArg (fun f : H →L[ℂ] H => f z) hZ.eq
      change (A t * Z) z = 0
      rw [h1]
      change Z ((A t) z) = 0
      have hz0 : (A t) z = 0 := hz
      rw [hz0, map_zero]
    have hL_orth_inv : ∀ z ∈ (L t)ᗮ, Z z ∈ (L t)ᗮ := by
      intro z hz w hw
      have hZw : ContinuousLinearMap.adjoint Z w ∈ L t := by
        have h1 : (A t * star Z) w = (star Z * A t) w := congrArg (fun f : H →L[ℂ] H => f w) hZs.eq
        change (A t * star Z) w = 0
        rw [h1]
        change (star Z) ((A t) w) = 0
        have hw0 : (A t) w = 0 := hw
        rw [hw0, map_zero]
      calc ⟪w, Z z⟫_ℂ = ⟪ContinuousLinearMap.adjoint Z w, z⟫_ℂ := (adjoint_inner_left Z z w).symm
        _ = 0 := hz _ hZw
    have hP_comm : Commute (L t).starProjection Z := by
      ext x
      set p := (L t).starProjection x
      set q := x - p
      have hp : p ∈ L t := Submodule.starProjection_apply_mem (L t) x
      have hq : q ∈ (L t)ᗮ := Submodule.sub_starProjection_mem_orthogonal x
      have hx : x = p + q := (add_sub_cancel p x).symm
      have hZq0 : (L t).starProjection (Z q) = 0 :=
        (L t).starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
      have h1 : (L t).starProjection (Z x) = Z p := by
        rw [hx, map_add, map_add,
          Submodule.starProjection_eq_self_iff.mpr (hL_inv p hp), hZq0, add_zero]
      exact h1
    change (1 - (L t).starProjection) * Z = Z * (1 - (L t).starProjection)
    have hPc : (L t).starProjection * Z = Z * (L t).starProjection := hP_comm.eq
    rw [sub_mul, mul_sub, one_mul, mul_one, hPc]
  have hE_commY : ∀ t, Commute (E t) Y := fun t =>
    hL_comm t Y (hA_commY t) (by rw [hYsa.star_eq]; exact hA_commY t)
  have hL_mono : ∀ {s t : ℝ}, s ≤ t → L s ≤ L t := by
    intro s t hst x hx
    have hle : A t ≤ A s := cfc_mono (fun r _ => by simp only [g]; exact max_le_max_left 0 (by linarith))
    have h0le : 0 ≤ RCLike.re ⟪(A t) x, x⟫_ℂ :=
      ((ContinuousLinearMap.nonneg_iff_isPositive (A t)).mp (hA_nonneg t)).re_inner_nonneg_left x
    have hle0 : RCLike.re ⟪(A t) x, x⟫_ℂ ≤ RCLike.re ⟪(A s) x, x⟫_ℂ := by
      have hsub : 0 ≤ A s - A t := sub_nonneg.mpr hle
      have hpos := ((ContinuousLinearMap.nonneg_iff_isPositive (A s - A t)).mp hsub).re_inner_nonneg_left x
      simp only [sub_apply, inner_sub_left, map_sub] at hpos
      linarith
    have hAsx : (A s) x = 0 := hx
    have hre0 : RCLike.re ⟪(A t) x, x⟫_ℂ = 0 := by
      rw [hAsx, inner_zero_left, map_zero] at hle0
      linarith
    set R := CFC.sqrt (A t)
    have hRsa : IsSelfAdjoint R := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (A t))
    have hRR : R * R = A t := CFC.sqrt_mul_sqrt_self (A t) (hA_nonneg t)
    have hRx0 : R x = 0 := by
      have hsq : ‖R x‖ ^ 2 = 0 := by
        have h1 : ‖R x‖ ^ 2 = RCLike.re ⟪R x, R x⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]
          change ‖R x‖ ^ 2 = (((‖R x‖ : ℝ) : ℂ) ^ 2).re
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
        calc ‖R x‖ ^ 2 = RCLike.re ⟪R x, R x⟫_ℂ := h1
          _ = RCLike.re ⟪ContinuousLinearMap.adjoint R (R x), x⟫_ℂ := by rw [← adjoint_inner_left]
          _ = RCLike.re ⟪(R * R) x, x⟫_ℂ := by
              have hR' : ContinuousLinearMap.adjoint R = R := hRsa
              rw [hR']; rfl
          _ = RCLike.re ⟪(A t) x, x⟫_ℂ := by rw [hRR]
          _ = 0 := hre0
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    change (A t) x = 0
    rw [← hRR]
    change R (R x) = 0
    rw [hRx0, map_zero]
  have hE_mul_of_le : ∀ {s t : ℝ}, s ≤ t → E s * E t = E t ∧ E t * E s = E t := by
    intro s t hst
    have hsub : L s ≤ L t := hL_mono hst
    have hP2 : (L t).starProjection * (L s).starProjection = (L s).starProjection := by
      ext y
      exact Submodule.starProjection_eq_self_iff.mpr (hsub (Submodule.starProjection_apply_mem (L s) y))
    have hP1 : (L s).starProjection * (L t).starProjection = (L s).starProjection := by
      have hstar := congrArg star hP2
      simpa [star_mul, (hL_starProj _).isSelfAdjoint.star_eq] using hstar
    constructor
    · change (1 - (L s).starProjection) * (1 - (L t).starProjection) = 1 - (L t).starProjection
      rw [sub_mul, one_mul, mul_sub, mul_one, hP1]
      abel
    · change (1 - (L t).starProjection) * (1 - (L s).starProjection) = 1 - (L t).starProjection
      rw [sub_mul, one_mul, mul_sub, mul_one, hP2]
      abel
  have hE1_zero : E 1 = 0 := by
    have hA1 : A 1 = 0 := by
      have hzero : ∀ s ∈ spectrum ℝ Y, g 1 s = 0 := fun s hs => by
        simp only [g]; exact max_eq_left (by linarith [(hspec s hs).2])
      rw [show A 1 = cfc (g 1) Y from rfl, cfc_congr hzero, cfc_const (0 : ℝ) Y, map_zero]
    have hL1 : L 1 = ⊤ := by ext x; simp [L, hA1]
    ext x
    change x - (L 1).starProjection x = 0
    have hx : x ∈ L 1 := by rw [hL1]; trivial
    rw [Submodule.starProjection_eq_self_iff.mpr hx, sub_self]
  have hB0_zero : B 0 = 0 := by
    have hzero : ∀ s ∈ spectrum ℝ Y, hfun 0 s = 0 := fun s hs => by
      simp only [hfun]; exact max_eq_left (by linarith [(hspec s hs).1])
    rw [show B 0 = cfc (hfun 0) Y from rfl, cfc_congr hzero, cfc_const (0 : ℝ) Y, map_zero]
  have hY_eq_A0 : Y = A 0 := by
    have := hY_sub 0
    simpa [hB0_zero] using this
  have hE_commS : ∀ t, E t ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
    intro t X hX
    exact (hL_comm t X (hA_comm t X hX).symm (hA_comm t (star X) (star_mem hX)).symm).symm
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨fun k => E ((k.val : ℝ) / (N : ℝ)), fun k => ⟨hE_proj _, hE_commS _⟩, ?_⟩
  apply spectral_telescoping_bound hYsa hN E hE_proj hE_commY hE_mul_of_le hE1_zero
  · intro x
    have hP0_mem : (1 - E 0) x ∈ L 0 := by
      change (1 - (1 - (L 0).starProjection)) x ∈ L 0
      simp [Submodule.starProjection_apply_mem]
    rw [hY_eq_A0]; exact hP0_mem
  · intro k x
    set t1 : ℝ := (k.val : ℝ) / (N : ℝ)
    set t2 : ℝ := ((k.val + 1 : ℕ) : ℝ) / (N : ℝ)
    set v : H := (E t1 - E t2) x
    have hle : t1 ≤ t2 := div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
    have hv_orth : v ∈ (L t1)ᗮ := by
      have hEv : E t1 v = v := by
        have hm := (hE_mul_of_le hle).1
        have hid := (hE_proj t1).isIdempotentElem.eq
        change (E t1 * (E t1 - E t2)) x = (E t1 - E t2) x
        rw [mul_sub, hid, hm]
      have hpv : (L t1).starProjection v = 0 := by
        have : v - (L t1).starProjection v = v := hEv
        exact sub_eq_self.mp this
      exact (L t1).starProjection_apply_eq_zero_iff.mp hpv
    have hBv : B t1 v = 0 := by
      have hBsa : ContinuousLinearMap.adjoint (B t1) = B t1 := IsSelfAdjoint.of_nonneg (hB_nonneg _)
      apply ext_inner_right ℂ
      intro y
      have hBy_mem : B t1 y ∈ L t1 := by
        change (A t1 * B t1) y = 0; rw [hAB_zero]; simp
      have h0 : ⟪v, B t1 y⟫_ℂ = 0 := by
        rw [← inner_conj_symm, hv_orth _ hBy_mem, map_zero]
      rw [inner_zero_left, ← adjoint_inner_right, hBsa, h0]
    have hre_vv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change (((‖v‖ : ℝ) : ℂ) ^ 2).re = ‖v‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hsub := congrArg (fun f : H →L[ℂ] H => (⟪f v, v⟫_ℂ).re) (hY_sub t1)
    have hsub' : (⟪Y v, v⟫_ℂ).re - t1 * ‖v‖ ^ 2 = (⟪A t1 v, v⟫_ℂ).re := by
      have hl : (⟪(Y - (t1 : ℂ) • (1 : H →L[ℂ] H)) v, v⟫_ℂ).re = (⟪Y v, v⟫_ℂ).re - t1 * ‖v‖ ^ 2 := by
        simp [Complex.re_ofReal_mul, ← Complex.ofReal_pow]
      have hr : (⟪(A t1 - B t1) v, v⟫_ℂ).re = (⟪A t1 v, v⟫_ℂ).re := by
        simp only [sub_apply, hBv, sub_zero]
      linarith
    have hApos : 0 ≤ (⟪A t1 v, v⟫_ℂ).re :=
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hA_nonneg _)).re_inner_nonneg_left v
    change t1 * ‖v‖ ^ 2 ≤ (⟪Y v, v⟫_ℂ).re
    linarith
  · intro k x
    set t1 : ℝ := (k.val : ℝ) / (N : ℝ)
    set t2 : ℝ := ((k.val + 1 : ℕ) : ℝ) / (N : ℝ)
    set v : H := (E t1 - E t2) x
    have hle : t1 ≤ t2 := div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
    have hv_L2 : v ∈ L t2 := by
      have hEv : E t2 v = 0 := by
        have hm := (hE_mul_of_le hle).2
        have hid := (hE_proj t2).isIdempotentElem.eq
        change (E t2 * (E t1 - E t2)) x = 0
        rw [mul_sub, hm, hid, sub_self]; simp
      have hsub : (L t2).starProjection v = v := by
        have : v - (L t2).starProjection v = 0 := hEv
        exact (sub_eq_zero.mp this).symm
      exact Submodule.starProjection_eq_self_iff.mp hsub
    have hAv : A t2 v = 0 := hv_L2
    have hre_vv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      change (((‖v‖ : ℝ) : ℂ) ^ 2).re = ‖v‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hsub := congrArg (fun f : H →L[ℂ] H => (⟪f v, v⟫_ℂ).re) (hY_sub t2)
    have hsub' : (⟪Y v, v⟫_ℂ).re - t2 * ‖v‖ ^ 2 = -(⟪B t2 v, v⟫_ℂ).re := by
      have hl : (⟪(Y - (t2 : ℂ) • (1 : H →L[ℂ] H)) v, v⟫_ℂ).re = (⟪Y v, v⟫_ℂ).re - t2 * ‖v‖ ^ 2 := by
        simp [Complex.re_ofReal_mul, ← Complex.ofReal_pow]
      have hr : (⟪(A t2 - B t2) v, v⟫_ℂ).re = -(⟪B t2 v, v⟫_ℂ).re := by
        simp only [sub_apply, hAv, zero_sub, inner_neg_left, Complex.neg_re]
      linarith
    have hBpos : 0 ≤ (⟪B t2 v, v⟫_ℂ).re :=
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mp (hB_nonneg _)).re_inner_nonneg_left v
    change (⟪Y v, v⟫_ℂ).re ≤ t2 * ‖v‖ ^ 2
    linarith

private lemma norm_commutator_le_four_mul_rankOneDefect {S : StarSubalgebra ℂ (H →L[ℂ] H)}
    (T Y : H →L[ℂ] H) (hY : Y ∈ Set.centralizer (S : Set (H →L[ℂ] H))) (hYn : ‖Y‖ ≤ 1) :
    ‖T * Y - Y * T‖ ≤ 4 * rankOneDefect (S : Set (H →L[ℂ] H)) T := by
  have hYstar : star Y ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
    intro X hX
    have h := congrArg star (hY (star X) (star_mem hX))
    simpa [star_mul] using h.symm
  have h_pos_bound : ∀ Z : H →L[ℂ] H, Z ∈ Set.centralizer (S : Set (H →L[ℂ] H)) →
      0 ≤ Z → Z ≤ 1 → ‖T * Z - Z * T‖ ≤ rankOneDefect (S : Set (H →L[ℂ] H)) T := by
    intro Z hZc hZ0 hZ1
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ‖T‖ / ε)
    have hNpos : 0 < N := by
      by_contra h0
      have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
      rw [hN0, Nat.cast_zero] at hN
      have : 0 ≤ 2 * ‖T‖ / ε := div_nonneg (mul_nonneg (by norm_num) (norm_nonneg T)) hε.le
      linarith
    obtain ⟨E, hE, happrox⟩ := spectral_proj_approx hZc hZ0 hZ1 hNpos
    set A_N : H →L[ℂ] H := ((N : ℝ)⁻¹ : ℂ) • ∑ k : Fin N, E k
    have hcomm_A : ‖T * A_N - A_N * T‖ ≤ rankOneDefect (S : Set (H →L[ℂ] H)) T := by
      have hrewrite : T * A_N - A_N * T = ((N : ℝ)⁻¹ : ℂ) • ∑ k : Fin N, (T * E k - E k * T) := by
        simp only [A_N, mul_smul_comm, smul_mul_assoc, ← smul_sub, Finset.mul_sum, Finset.sum_mul,
          ← Finset.sum_sub_distrib]
      rw [hrewrite, norm_smul]
      have hN_norm : ‖((N : ℝ)⁻¹ : ℂ)‖ = (N : ℝ)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_natCast]
      rw [hN_norm]
      have hsum : ‖∑ k : Fin N, (T * E k - E k * T)‖ ≤ (N : ℝ) * rankOneDefect (S : Set (H →L[ℂ] H)) T := by
        calc ‖∑ k : Fin N, (T * E k - E k * T)‖
            ≤ ∑ k : Fin N, ‖T * E k - E k * T‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin N, rankOneDefect (S : Set (H →L[ℂ] H)) T :=
              Finset.sum_le_sum fun k _ => norm_commutator_proj_le_rankOneDefect _ T (E k) (hE k).1 (hE k).2
          _ = (N : ℝ) * rankOneDefect (S : Set (H →L[ℂ] H)) T := by simp
      have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
      calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, (T * E k - E k * T)‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * rankOneDefect (S : Set (H →L[ℂ] H)) T) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN_pos_r.le)
        _ = rankOneDefect (S : Set (H →L[ℂ] H)) T := by field_simp
    have hdiff : T * Z - Z * T = (T * A_N - A_N * T) + (T * (Z - A_N) - (Z - A_N) * T) := by
      noncomm_ring
    rw [hdiff]
    have herr : ‖T * (Z - A_N) - (Z - A_N) * T‖ ≤ ε := by
      calc ‖T * (Z - A_N) - (Z - A_N) * T‖
          ≤ ‖T * (Z - A_N)‖ + ‖(Z - A_N) * T‖ := norm_sub_le _ _
        _ ≤ ‖T‖ * ‖Z - A_N‖ + ‖Z - A_N‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖T‖ * ‖Z - A_N‖ := by ring
        _ ≤ 2 * ‖T‖ * (N : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_left happrox (mul_nonneg (by norm_num) (norm_nonneg T))
        _ ≤ ε := by
            have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
            rw [div_lt_iff₀ hε] at hN
            rw [mul_inv_le_iff₀ hN_pos_r]
            linarith
    exact (norm_add_le _ _).trans (add_le_add hcomm_A herr)
  have h_sa_bound : ∀ H_op : H →L[ℂ] H, H_op ∈ Set.centralizer (S : Set (H →L[ℂ] H)) →
      IsSelfAdjoint H_op → ‖H_op‖ ≤ 1 →
      ‖T * H_op - H_op * T‖ ≤ 2 * rankOneDefect (S : Set (H →L[ℂ] H)) T := by
    intro H_op hHc hHsa hHn
    set Z : H →L[ℂ] H := ((2 : ℝ)⁻¹ : ℂ) • (H_op + 1)
    have hZc : Z ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
      intro X hX
      have hXH := hHc X hX
      simp only [Z, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, hXH]
    have halg_le : algebraMap ℝ (H →L[ℂ] H) ‖H_op‖ ≤ 1 := by
      rw [← sub_nonneg]
      have h1 : (1 : H →L[ℂ] H) - algebraMap ℝ (H →L[ℂ] H) ‖H_op‖ =
          (1 - ‖H_op‖) • (1 : H →L[ℂ] H) := by
        rw [Algebra.algebraMap_eq_smul_one, sub_smul, one_smul]
      rw [h1]
      exact smul_nonneg (sub_nonneg.mpr hHn) zero_le_one
    have hZ0 : 0 ≤ Z := by
      have h1 : -(algebraMap ℝ (H →L[ℂ] H) ‖H_op‖) ≤ H_op := hHsa.neg_algebraMap_norm_le_self
      have h2 : -(1 : H →L[ℂ] H) ≤ -(algebraMap ℝ (H →L[ℂ] H) ‖H_op‖) := neg_le_neg halg_le
      have h3 : 0 ≤ H_op + 1 := by
        have := le_trans h2 h1
        rw [add_comm]
        rwa [neg_le_iff_add_nonneg'] at this
      have hZ_eq : Z = (2 : ℝ)⁻¹ • (H_op + 1) := by
        ext x
        change (((2 : ℝ)⁻¹ : ℂ) • (H_op x + x)) = (2 : ℝ)⁻¹ • (H_op x + x)
        rw [← algebraMap_smul ℂ ((2 : ℝ)⁻¹) (H_op x + x), Complex.coe_algebraMap]
        push_cast
        rfl
      rw [hZ_eq]
      exact smul_nonneg (by positivity) h3
    have hZ1 : Z ≤ 1 := by
      have h3 : H_op ≤ 1 := le_trans hHsa.le_algebraMap_norm_self halg_le
      have h4 : 0 ≤ 1 - H_op := sub_nonneg.mpr h3
      have h5 : 1 - Z = (2 : ℝ)⁻¹ • (1 - H_op) := by
        ext x
        simp only [Z, sub_apply, smul_apply, add_apply, Complex.real_smul, Complex.ofReal_inv,
          Complex.ofReal_ofNat]
        module
      rw [← sub_nonneg, h5]
      exact smul_nonneg (by positivity) h4
    have hcomm : T * H_op - H_op * T = (2 : ℂ) • (T * Z - Z * T) := by
      have hH_eq : H_op = (2 : ℂ) • Z - 1 := by
        ext x; simp only [Z, sub_apply, smul_apply, add_apply, smul_smul]; norm_num
      rw [hH_eq]
      simp only [mul_sub, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, sub_sub_sub_cancel_right]
      rw [← smul_sub]
    rw [hcomm, norm_smul]
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2n]
    exact mul_le_mul_of_nonneg_left (h_pos_bound Z hZc hZ0 hZ1) (by norm_num)
  set Y1 : H →L[ℂ] H := ((2 : ℝ)⁻¹ : ℂ) • (Y + star Y)
  set Y2 : H →L[ℂ] H := (-Complex.I * ((2 : ℝ)⁻¹ : ℂ)) • (Y - star Y)
  have hY_eq : Y = Y1 + Complex.I • Y2 := by
    ext x
    simp only [Y1, Y2, add_apply, smul_apply, sub_apply, smul_smul]
    have : (Complex.I * (-Complex.I * ((2 : ℝ)⁻¹ : ℂ))) = ((2 : ℝ)⁻¹ : ℂ) := by
      ring_nf; simp [Complex.I_sq]
    rw [this]
    module
  have hY1c : Y1 ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
    intro X hX; simp only [Y1, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, hY X hX, hYstar X hX]
  have hY2c : Y2 ∈ Set.centralizer (S : Set (H →L[ℂ] H)) := by
    intro X hX; simp only [Y2, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, hY X hX, hYstar X hX]
  have hY1sa : IsSelfAdjoint Y1 := by
    change star Y1 = Y1
    simp only [Y1, star_smul, star_add, star_star, add_comm]
    congr 1; simp
  have hY2sa : IsSelfAdjoint Y2 := by
    change star Y2 = Y2
    simp only [Y2, star_smul, star_sub, star_star]
    have hs : star (-Complex.I * ((2 : ℝ)⁻¹ : ℂ)) = -(-Complex.I * ((2 : ℝ)⁻¹ : ℂ)) := by simp
    rw [hs, neg_smul, ← smul_neg, neg_sub]
  have hY1n : ‖Y1‖ ≤ 1 := by
    rw [norm_smul]
    have h1 : ‖((2 : ℝ)⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by norm_num
    rw [h1]
    have h2 : ‖Y + star Y‖ ≤ 2 := by
      calc ‖Y + star Y‖ ≤ ‖Y‖ + ‖star Y‖ := norm_add_le _ _
        _ = ‖Y‖ + ‖Y‖ := by rw [norm_star]
        _ ≤ 2 := by linarith
    linarith
  have hY2n : ‖Y2‖ ≤ 1 := by
    rw [norm_smul]
    have h1 : ‖-Complex.I * ((2 : ℝ)⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ := by simp
    rw [h1]
    have h2 : ‖Y - star Y‖ ≤ 2 := by
      calc ‖Y - star Y‖ ≤ ‖Y‖ + ‖star Y‖ := norm_sub_le _ _
        _ = ‖Y‖ + ‖Y‖ := by rw [norm_star]
        _ ≤ 2 := by linarith
    linarith
  have hsplit : T * Y - Y * T = (T * Y1 - Y1 * T) + Complex.I • (T * Y2 - Y2 * T) := by
    conv_lhs => rw [hY_eq]
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
    abel
  rw [hsplit]
  calc ‖(T * Y1 - Y1 * T) + Complex.I • (T * Y2 - Y2 * T)‖
      ≤ ‖T * Y1 - Y1 * T‖ + ‖Complex.I • (T * Y2 - Y2 * T)‖ := norm_add_le _ _
    _ = ‖T * Y1 - Y1 * T‖ + ‖T * Y2 - Y2 * T‖ := by simp [norm_smul]
    _ ≤ 2 * rankOneDefect (S : Set (H →L[ℂ] H)) T + 2 * rankOneDefect (S : Set (H →L[ℂ] H)) T :=
        add_le_add (h_sa_bound Y1 hY1c hY1sa hY1n) (h_sa_bound Y2 hY2c hY2sa hY2n)
    _ = 4 * rankOneDefect (S : Set (H →L[ℂ] H)) T := by ring

end Sec12

section Sec3

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma isClosed_centralizer_wot (M : Set (H →L[ℂ] H)) :
    IsClosed (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) := by
  have heq : (ContinuousLinearMapWOT.ofCLM '' Set.centralizer M : Set (H →WOT[ℂ] H)) =
      ⋂ Y ∈ M, ⋂ a : H, ⋂ b : H,
        {A : H →WOT[ℂ] H | (innerSL ℂ b) (A (Y a)) = (innerSL ℂ (ContinuousLinearMap.adjoint Y b)) (A a)} := by
    ext A
    simp only [Set.mem_image, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro ⟨X, hX, rfl⟩ Y hY a b
      have hYX : Y * X = X * Y := hX Y hY
      change ⟪b, X (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, X a⟫_ℂ
      rw [adjoint_inner_left]
      exact congrArg (fun f : H →L[ℂ] H => ⟪b, f a⟫_ℂ) hYX.symm
    · intro h
      refine ⟨A.toCLM, ?_, rfl⟩
      intro Y hY
      ext a
      apply ext_inner_left ℂ
      intro b
      have hab := h Y hY a b
      change ⟪b, A.toCLM (Y a)⟫_ℂ = ⟪ContinuousLinearMap.adjoint Y b, A.toCLM a⟫_ℂ at hab
      rw [adjoint_inner_left] at hab
      exact hab.symm
  rw [heq]
  apply isClosed_biInter
  intro Y _
  apply isClosed_iInter
  intro a
  apply isClosed_iInter
  intro b
  exact isClosed_eq
    (ContinuousLinearMapWOT.continuous_dual_apply (Y a) (innerSL ℂ b))
    (ContinuousLinearMapWOT.continuous_dual_apply a (innerSL ℂ (ContinuousLinearMap.adjoint Y b)))

private lemma isCompact_closedBall_wot (T : H →L[ℂ] H) {r : ℝ} (hr : 0 ≤ r) :
    IsCompact (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) := by
  have hshift : (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r : Set (H →WOT[ℂ] H)) =
      (fun A : H →WOT[ℂ] H => ContinuousLinearMapWOT.ofCLM T + A) ''
        (ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r) := by
    ext A
    simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, sub_zero]
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨ContinuousLinearMapWOT.ofCLM (X - T), ⟨X - T, hX, rfl⟩, ?_⟩
      apply ContinuousLinearMapWOT.toCLM_injective
      change T + (X - T) = X
      abel
    · rintro ⟨_, ⟨Z, hZ, rfl⟩, rfl⟩
      refine ⟨T + Z, ?_, ?_⟩
      · simpa using hZ
      · rfl
  rw [hshift]
  apply IsCompact.image _ (continuous_const.add continuous_id)
  set K : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall (0 : H →L[ℂ] H) r
  set ind := ContinuousLinearMapWOT.inducingFn (RingHom.id ℂ) H H
  rw [(ContinuousLinearMapWOT.isInducing_inducingFn (σ := RingHom.id ℂ) (E := H) (F := H)).isCompact_iff]
  set B : Set ((H × StrongDual ℂ H) → ℂ) :=
    Set.univ.pi (fun p => Metric.closedBall (0 : ℂ) (r * ‖p.1‖ * ‖p.2‖))
  have hB_cpct : IsCompact B := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hsub : ind '' K ⊆ B := by
    rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ p _
    simp only [Metric.mem_closedBall, dist_zero_right] at hA ⊢
    change ‖p.2 (A p.1)‖ ≤ r * ‖p.1‖ * ‖p.2‖
    calc ‖p.2 (A p.1)‖ ≤ ‖p.2‖ * ‖A p.1‖ := p.2.le_opNorm _
      _ ≤ ‖p.2‖ * (‖A‖ * ‖p.1‖) := mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖p.2‖ * (r * ‖p.1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA (norm_nonneg _)) (norm_nonneg _)
      _ = r * ‖p.1‖ * ‖p.2‖ := by ring
  have hclosed : IsClosed (ind '' K) := by
    rw [← closure_subset_iff_isClosed]
    intro φ hφ
    have hpt : ∀ (F : ((H × StrongDual ℂ H) → ℂ) → ℂ), Continuous F →
        (∀ A : H →L[ℂ] H, ‖A‖ ≤ r → F (ind (ContinuousLinearMapWOT.ofCLM A)) = 0) →
        F φ = 0 := by
      intro F hF hzero
      have hmem : φ ∈ closure (F ⁻¹' {0}) := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        simp only [Metric.mem_closedBall, dist_zero_right] at hA
        exact hzero A hA
      have hcl : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hbound : ∀ x y, ‖φ (x, y)‖ ≤ r * ‖x‖ * ‖y‖ := by
      intro x y
      have hcl : IsClosed {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} :=
        isClosed_le (continuous_norm.comp (continuous_apply (x, y))) continuous_const
      have hmem : φ ∈ closure {ψ : (H × StrongDual ℂ H) → ℂ | ‖ψ (x, y)‖ ≤ r * ‖x‖ * ‖y‖} := by
        apply closure_mono _ hφ
        rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
        have hb := hsub ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, hA, rfl⟩, rfl⟩ (x, y) trivial
        simpa [Metric.mem_closedBall, dist_zero_right] using hb
      rw [hcl.closure_eq] at hmem
      exact hmem
    have hadd_x : ∀ x₁ x₂ y, φ (x₁ + x₂, y) = φ (x₁, y) + φ (x₂, y) := fun x₁ x₂ y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x₁ + x₂, y) - (ψ (x₁, y) + ψ (x₂, y)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_add])
    have hsmul_x : ∀ (c : ℂ) x y, φ (c • x, y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (c • x, y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn, map_smul])
    have hadd_y : ∀ x y₁ y₂, φ (x, y₁ + y₂) = φ (x, y₁) + φ (x, y₂) := fun x y₁ y₂ =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, y₁ + y₂) - (ψ (x, y₁) + ψ (x, y₂)))
        ((continuous_apply _).sub ((continuous_apply _).add (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    have hsmul_y : ∀ (c : ℂ) x y, φ (x, c • y) = c * φ (x, y) := fun c x y =>
      sub_eq_zero.mp <| hpt (fun ψ => ψ (x, c • y) - c * ψ (x, y))
        ((continuous_apply _).sub (continuous_const.mul (continuous_apply _)))
        (fun A _ => by simp [ind, ContinuousLinearMapWOT.inducingFn])
    let lfun : H → StrongDual ℂ H := fun x =>
      LinearMap.mkContinuous
        { toFun := fun z => star (φ (x, innerSL ℂ z))
          map_add' := fun z₁ z₂ => by simp [map_add, hadd_y]
          map_smul' := fun c z => by
            simp only [map_smulₛₗ, RingHom.id_apply, starRingEnd_apply, hsmul_y, star_mul',
              star_star, smul_eq_mul] }
        (r * ‖x‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, norm_star]
          have := hbound x (innerSL ℂ z)
          rwa [innerSL_apply_norm] at this)
    let Af : H → H := fun x => (InnerProductSpace.toDual ℂ H).symm (lfun x)
    have hAf_inner : ∀ x z : H, ⟪z, Af x⟫_ℂ = φ (x, innerSL ℂ z) := by
      intro x z
      have h1 : ⟪Af x, z⟫_ℂ = lfun x z := InnerProductSpace.toDual_symm_apply
      have h2 : ⟪z, Af x⟫_ℂ = star (⟪Af x, z⟫_ℂ) := (inner_conj_symm z (Af x)).symm
      rw [h2, h1]
      change star (star (φ (x, innerSL ℂ z))) = φ (x, innerSL ℂ z)
      exact star_star _
    let A : H →L[ℂ] H := LinearMap.mkContinuous
      { toFun := Af
        map_add' := fun x₁ x₂ => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_add_right, hAf_inner, hAf_inner, hAf_inner, hadd_x]
        map_smul' := fun c x => by
          apply ext_inner_left ℂ
          intro z
          rw [inner_smul_right, hAf_inner, hAf_inner, hsmul_x]; rfl }
      r
      (fun x => by
        change ‖Af x‖ ≤ r * ‖x‖
        have h1 : ‖Af x‖ = ‖lfun x‖ := (InnerProductSpace.toDual ℂ H).symm.norm_map _
        rw [h1]
        exact LinearMap.mkContinuous_norm_le _ (mul_nonneg hr (norm_nonneg x)) _)
    have hAn : ‖A‖ ≤ r := LinearMap.mkContinuous_norm_le _ hr _
    refine ⟨ContinuousLinearMapWOT.ofCLM A, ⟨A, by simpa [Metric.mem_closedBall] using hAn, rfl⟩, ?_⟩
    funext ⟨x, y⟩
    set z : H := (InnerProductSpace.toDual ℂ H).symm y
    have hy_eq : y = innerSL ℂ z := by
      ext w
      change y w = ⟪z, w⟫_ℂ
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hy_eq]
    exact hAf_inner x z
  exact hB_cpct.of_isClosed_subset hclosed hsub

private lemma wot_functional_eq_fin_sum (f : StrongDual ℂ (H →WOT[ℂ] H)) :
    ∃ (m : ℕ) (x y : Fin m → H), ∀ A : H →L[ℂ] H,
      f (ContinuousLinearMapWOT.ofCLM A) = ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ := by
  classical
  have hmem : f ⁻¹' Metric.ball (0 : ℂ) 1 ∈ nhds (0 : H →WOT[ℂ] H) :=
    f.continuous.continuousAt.preimage_mem_nhds (by simp [Metric.ball_mem_nhds])
  rw [(ContinuousLinearMapWOT.hasBasis_seminorms (σ := RingHom.id ℂ) (E := H) (F := H)).mem_iff] at hmem
  rcases hmem with ⟨U, hU, hsub⟩
  rw [SeminormFamily.basisSets_iff] at hU
  rcases hU with ⟨s, r, hr, rfl⟩
  let Φ : (H →WOT[ℂ] H) →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun A p => p.1.2 (A p.1.1)
      map_add' := fun A B => by ext p; simp
      map_smul' := fun c A => by ext p; simp }
  have hker : LinearMap.ker Φ ≤ LinearMap.ker f.toLinearMap := by
    intro A hA
    rw [LinearMap.mem_ker] at hA ⊢
    by_contra hfA
    have hfpos : 0 < ‖f A‖ := norm_pos_iff.mpr hfA
    set c : ℂ := ((‖f A‖⁻¹ * 2 : ℝ) : ℂ)
    have hcA : c • A ∈ (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)).ball 0 r := by
      rw [Seminorm.mem_ball_zero]
      have hsup0 : (s.sup (ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H)) (c • A) = 0 := by
        apply le_antisymm _ (apply_nonneg _ _)
        rw [Seminorm.finset_sup_apply]
        have hle_nn : (s.sup (fun p => (⟨ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A),
            apply_nonneg _ _⟩ : NNReal))) ≤ (0 : NNReal) := by
          apply Finset.sup_le
          intro p hp
          change ContinuousLinearMapWOT.seminormFamily (RingHom.id ℂ) H H p (c • A) ≤ 0
          have hp0 : p.2 (A p.1) = 0 := congrFun hA ⟨p, hp⟩
          change ‖p.2 ((c • A) p.1)‖ ≤ 0
          have : p.2 ((c • A) p.1) = c * p.2 (A p.1) := by simp
          rw [this, hp0, mul_zero, norm_zero]
        exact_mod_cast hle_nn
      rw [hsup0]
      exact hr
    have hball := hsub hcA
    simp only [Set.mem_preimage, Metric.mem_ball, dist_zero_right, map_smul, norm_smul] at hball
    have hc_norm : ‖c‖ = ‖f A‖⁻¹ * 2 := by
      simp [c, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hfpos.le) (by norm_num : (0 : ℝ) ≤ 2))]
    rw [hc_norm, mul_assoc, mul_comm 2, ← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul] at hball
    linarith
  let fQ : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) →ₗ[ℂ] ℂ :=
    Submodule.liftQ (LinearMap.ker Φ) f.toLinearMap hker
  let eRange : ((H →WOT[ℂ] H) ⧸ LinearMap.ker Φ) ≃ₗ[ℂ] LinearMap.range Φ := Φ.quotKerEquivRange
  let fR : LinearMap.range Φ →ₗ[ℂ] ℂ := fQ.comp eRange.symm.toLinearMap
  obtain ⟨g, hg⟩ := LinearMap.exists_extend fR
  let eFin : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  refine ⟨Fintype.card s, fun i => (eFin.symm i).1.1,
    fun i => star (g (Pi.single (M := fun _ : s => ℂ) (eFin.symm i) (1 : ℂ))) •
      (InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, ?_⟩
  intro A
  have hf_eq : f (ContinuousLinearMapWOT.ofCLM A) = g (Φ (ContinuousLinearMapWOT.ofCLM A)) := by
    have h1 : f (ContinuousLinearMapWOT.ofCLM A) =
        fR (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) := by
      change f.toLinearMap (ContinuousLinearMapWOT.ofCLM A) =
        fQ (eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)))
      have h2 : eRange.symm (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A)) =
          Submodule.Quotient.mk (ContinuousLinearMapWOT.ofCLM A) := by
        apply eRange.injective
        rw [LinearEquiv.apply_symm_apply]
        rfl
      rw [h2]
      rfl
    rw [h1]
    exact (LinearMap.congr_fun hg (LinearMap.rangeRestrict Φ (ContinuousLinearMapWOT.ofCLM A))).symm
  rw [hf_eq]
  have hpi : Φ (ContinuousLinearMapWOT.ofCLM A) =
      ∑ p : s, (Φ (ContinuousLinearMapWOT.ofCLM A) p) • Pi.single (M := fun _ : s => ℂ) p (1 : ℂ) := by
    ext q
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hpi, map_sum]
  rw [← eFin.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul, smul_eq_mul, inner_smul_left, star_star, Φ, LinearMap.coe_mk, AddHom.coe_mk]
  have hdual : ⟪(InnerProductSpace.toDual ℂ H).symm (eFin.symm i).1.2, A (eFin.symm i).1.1⟫_ℂ =
      (eFin.symm i).1.2 (A (eFin.symm i).1.1) := InnerProductSpace.toDual_symm_apply
  rw [hdual, mul_comm, ← Complex.star_def, star_star]
  rfl

private lemma finite_rank_svd_normalize {m : ℕ} (x y : Fin m → H) (T : H →L[ℂ] H)
    {S : Set (H →L[ℂ] H)} {r' δ : ℝ} (hr'0 : 0 < r') (hδ : 0 < δ)
    (hann : ∀ X ∈ S, ∑ i : Fin m, ⟪y i, X (x i)⟫_ℂ = 0)
    (hsep : ∀ Z : H →L[ℂ] H, ‖Z‖ ≤ 1 →
      r' * ‖∑ i : Fin m, ⟪y i, Z (x i)⟫_ℂ‖ ≤ ‖∑ i : Fin m, ⟪y i, T (x i)⟫_ℂ‖ - δ) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ j, ‖u j‖ ^ 2 ≤ 1) ∧ (∑ j, ‖v j‖ ^ 2 ≤ 1) ∧
      (∀ X ∈ S, ∑ j, ⟪X (u j), v j⟫_ℂ = 0) ∧
      r' < ‖∑ j, ⟪T (u j), v j⟫_ℂ‖ := by
  let φ : (H →L[ℂ] H) → ℂ := fun A => ∑ i : Fin m, ⟪y i, A (x i)⟫_ℂ
  let F : H →L[ℂ] H := ∑ i : Fin m, (innerSL ℂ (y i)).smulRight (x i)
  have hF_apply : ∀ w : H, F w = ∑ i : Fin m, ⟪y i, w⟫_ℂ • x i := by
    intro w; simp [F]
  let W : Submodule ℂ H := Submodule.span ℂ (Set.range y)
  haveI : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range y)
  have hFadj_mem : ∀ z : H, ContinuousLinearMap.adjoint F z ∈ W := by
    intro z
    have hFadj : ContinuousLinearMap.adjoint F z = ∑ i : Fin m, ⟪x i, z⟫_ℂ • y i := by
      apply ext_inner_right ℂ
      intro w
      rw [adjoint_inner_left, hF_apply, inner_sum, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      simp only [inner_smul_right, inner_smul_left, inner_conj_symm]
      ring
    rw [hFadj]
    exact Submodule.sum_mem W fun i _ => Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
  let G : W →ₗ[ℂ] W :=
    { toFun := fun w => ⟨ContinuousLinearMap.adjoint F (F w.1), hFadj_mem _⟩
      map_add' := fun w₁ w₂ => by ext; simp [map_add]
      map_smul' := fun c w => by ext; simp [map_smul] }
  have hG_sym : G.IsSymmetric := by
    intro w₁ w₂
    change ⟪ContinuousLinearMap.adjoint F (F w₁.1), w₂.1⟫_ℂ =
      ⟪w₁.1, ContinuousLinearMap.adjoint F (F w₂.1)⟫_ℂ
    rw [adjoint_inner_left, adjoint_inner_right]
  set d : ℕ := Module.finrank ℂ W
  let b : OrthonormalBasis (Fin d) ℂ W := hG_sym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hG_sym.eigenvalues rfl
  have hGb : ∀ j : Fin d, G (b j) = (ev j : ℂ) • b j := fun j => by
    apply b.repr.injective
    ext k
    rw [hG_sym.eigenvectorBasis_apply_self_apply rfl (b j) k, map_smul, PiLp.smul_apply]
    simp only [smul_eq_mul]
    rw [b.repr_self]
    by_cases hkj : k = j
    · subst hkj; simp [ev]
    · simp [EuclideanSpace.single_apply, hkj]
  have hFF : ∀ j k : Fin d, ⟪F (b j).1, F (b k).1⟫_ℂ = if j = k then (ev j : ℂ) else 0 := by
    intro j k
    have h1 : ⟪F (b j).1, F (b k).1⟫_ℂ = ⟪(G (b j)).1, (b k).1⟫_ℂ := by
      rw [← adjoint_inner_left]; rfl
    rw [h1, hGb j]
    change ⟪(ev j : ℂ) • (b j), b k⟫_ℂ = _
    rw [inner_smul_left, Complex.conj_ofReal, orthonormal_iff_ite.mp b.orthonormal j k]
    split_ifs <;> simp
  have hev_nn : ∀ j : Fin d, 0 ≤ ev j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hre]
    exact sq_nonneg _
  let σ : Fin d → ℝ := fun j => Real.sqrt (ev j)
  have hσ_sq : ∀ j : Fin d, σ j ^ 2 = ev j := fun j => Real.sq_sqrt (hev_nn j)
  have hσ_nn : ∀ j : Fin d, 0 ≤ σ j := fun j => Real.sqrt_nonneg _
  have hF_norm : ∀ j : Fin d, ‖F (b j).1‖ = σ j := by
    intro j
    have h1 := hFF j j
    simp only [↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    change (((‖F (b j).1‖ : ℝ) : ℂ) ^ 2).re = ev j at hre
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hre
    rw [← hσ_sq j] at hre
    nlinarith [norm_nonneg (F (b j).1), hσ_nn j]
  let gvec : Fin d → H := fun j => if σ j = 0 then 0 else ((σ j : ℂ)⁻¹) • F (b j).1
  have hg_inner : ∀ j k : Fin d, ⟪gvec j, gvec k⟫_ℂ = if j = k ∧ σ j ≠ 0 then 1 else 0 := by
    intro j k
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    by_cases hk : σ k = 0
    · by_cases hjk : j = k
      · subst hjk; exact absurd hk hj
      · simp [gvec, hj, hk, hjk]
    simp only [gvec, hj, hk, ↓reduceIte, inner_smul_left, inner_smul_right, hFF j k]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, hj, ne_eq, not_false_eq_true, and_self, map_inv₀, Complex.conj_ofReal]
      rw [← hσ_sq j]
      have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
      push_cast
      field_simp [hσc]
    · simp [hjk]
  have hg_norm_le : ∀ j : Fin d, ‖gvec j‖ ≤ 1 := by
    intro j
    by_cases hj : σ j = 0
    · simp [gvec, hj]
    · simp only [gvec, hj, ↓reduceIte, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (hσ_nn j), hF_norm j, inv_mul_cancel₀ hj, le_refl]
  have hφ_svd : ∀ A : H →L[ℂ] H, φ A = ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by
    intro A
    have hstep1 : ∑ j : Fin d, (σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ =
        ∑ j : Fin d, ⟪(b j).1, A (F (b j).1)⟫_ℂ := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : σ j = 0
      · have hFj0 : F (b j).1 = 0 := norm_eq_zero.mp (by rw [hF_norm j, hj])
        simp [gvec, hj, hFj0]
      · simp only [gvec, hj, ↓reduceIte, map_smul, inner_smul_right]
        have hσc : (σ j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj
        rw [← mul_assoc, mul_inv_cancel₀ hσc, one_mul]
    rw [hstep1]
    simp_rw [hF_apply, map_sum, map_smul, inner_sum, inner_smul_right]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    have hyi_mem : y i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    have hyi_rep : (⟨y i, hyi_mem⟩ : W) = ∑ j : Fin d, ⟪b j, ⟨y i, hyi_mem⟩⟫_ℂ • b j :=
      (b.sum_repr' ⟨y i, hyi_mem⟩).symm
    have hyi_eq : y i = ∑ j : Fin d, ⟪(b j).1, y i⟫_ℂ • (b j).1 := by
      have := congrArg Subtype.val hyi_rep
      simpa using this
    conv_lhs => rw [hyi_eq]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j _
    rw [inner_smul_left, inner_conj_symm]
  let Z : H →L[ℂ] H := ∑ j : Fin d, (innerSL ℂ (gvec j)).smulRight (b j).1
  have hZ_norm : ‖Z‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w
    rw [one_mul]
    have hZw : Z w = ∑ j : Fin d, ⟪gvec j, w⟫_ℂ • (b j).1 := by simp [Z]
    have hZw_sq : ‖Z w‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
      have h1 : ‖(∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j : W)‖ ^ 2 = ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 := by
        have h2 := b.repr.norm_map (∑ j : Fin d, ⟪gvec j, w⟫_ℂ • b j)
        rw [← h2, PiLp.norm_sq_eq_of_L2]
        apply Finset.sum_congr rfl
        intro j _
        rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply]
        have hsum : ∑ k : Fin d, (b.repr (⟪gvec k, w⟫_ℂ • b k)) j = ⟪gvec j, w⟫_ℂ := by
          rw [Finset.sum_eq_single j]
          · simp [b.repr_self]
          · intro k _ hkj
            simp [map_smul, b.repr_self, EuclideanSpace.single_apply, Ne.symm hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        exact congrArg (fun z => ‖z‖ ^ 2) hsum
      simpa [hZw] using h1
    have hbessel : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      let J : Set (Fin d) := {j | σ j ≠ 0}
      have horth : Orthonormal ℂ (fun j : J => gvec j.1) := by
        rw [orthonormal_iff_ite]
        intro j k
        rw [hg_inner j.1 k.1]
        by_cases hjk : j = k
        · subst hjk
          have hj2 : σ j.1 ≠ 0 := j.2
          simp [hj2]
        · have hne : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
          simp [hjk, hne]
      have hsum_eq : ∑ j : Fin d, ‖⟪gvec j, w⟫_ℂ‖ ^ 2 =
          ∑ j : J, ‖⟪gvec j.1, w⟫_ℂ‖ ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin d => σ j ≠ 0)]
        have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin d => ¬ σ j ≠ 0), ‖⟪gvec j, w⟫_ℂ‖ ^ 2 = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hσ0 : σ j = 0 := by simpa using (Finset.mem_filter.mp hj).2
          simp [gvec, hσ0]
        rw [hzero, add_zero]
        refine Finset.sum_bij (fun (j : Fin d) (hj : j ∈ Finset.univ.filter (fun j => σ j ≠ 0)) =>
            (⟨j, (Finset.mem_filter.mp hj).2⟩ : J)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro j _; exact ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      exact horth.sum_inner_products_le w
    have hle_sq : ‖Z w‖ ^ 2 ≤ ‖w‖ ^ 2 := hZw_sq.le.trans hbessel
    nlinarith [norm_nonneg (Z w), norm_nonneg w]
  set C : ℝ := ∑ j : Fin d, σ j
  have hφZ : φ Z = (C : ℂ) := by
    rw [hφ_svd Z]
    simp only [C, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : σ j = 0
    · simp [hj]
    · have hZg : Z (gvec j) = (b j).1 := by
        simp only [Z, ContinuousLinearMap.sum_apply, smulRight_apply, innerSL_apply_apply]
        rw [Finset.sum_eq_single j]
        · rw [hg_inner j j]; simp [hj]
        · intro k _ hkj
          rw [hg_inner k j]; simp [hkj]
        · intro hmj; exact absurd (Finset.mem_univ j) hmj
      rw [hZg]
      have hb1 : ⟪(b j).1, (b j).1⟫_ℂ = 1 := by
        have h1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
        rw [inner_self_eq_norm_sq_to_K, h1]
        simp
      rw [hb1, mul_one]
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun j _ => hσ_nn j
  have hsepZ := hsep Z hZ_norm
  have hφZ_norm : ‖φ Z‖ = C := by
    rw [hφZ, Complex.norm_real, Real.norm_of_nonneg hC_nn]
  rw [hφZ_norm] at hsepZ
  have hφT_pos : 0 < ‖φ T‖ := by
    have : 0 ≤ r' * C := mul_nonneg hr'0.le hC_nn
    linarith
  have hC_pos : 0 < C := by
    by_contra hC0
    have hCeq0 : C = 0 := le_antisymm (not_lt.mp hC0) hC_nn
    have hσ0 : ∀ j : Fin d, σ j = 0 := fun j =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hσ_nn k)).mp hCeq0 j (Finset.mem_univ j)
    have hφT0 : φ T = 0 := by rw [hφ_svd T]; simp [hσ0]
    rw [hφT0, norm_zero] at hφT_pos
    exact lt_irrefl 0 hφT_pos
  let u : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • gvec j
  let v : Fin d → H := fun j => ((Real.sqrt (σ j / C) : ℝ) : ℂ) • (b j).1
  refine ⟨d, u, v, ?_, ?_, ?_, ?_⟩
  · calc ∑ j : Fin d, ‖u j‖ ^ 2
        = ∑ j : Fin d, (Real.sqrt (σ j / C) * ‖gvec j‖) ^ 2 := by
            apply Finset.sum_congr rfl; intro j _
            simp [u, norm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_le_sum; intro j _
            rw [mul_pow, Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
            have hg2 : ‖gvec j‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (gvec j), hg_norm_le j]
            nlinarith [div_nonneg (hσ_nn j) hC_pos.le]
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · apply le_of_eq
    calc ∑ j : Fin d, ‖v j‖ ^ 2
        = ∑ j : Fin d, (σ j / C) := by
            apply Finset.sum_congr rfl; intro j _
            have hb1 : ‖(b j).1‖ = 1 := b.orthonormal.1 j
            have hvj : ‖v j‖ = Real.sqrt (σ j / C) := by
              dsimp only [v]
              rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hb1, mul_one]
            rw [hvj]
            exact Real.sq_sqrt (div_nonneg (hσ_nn j) hC_pos.le)
      _ = 1 := by rw [← Finset.sum_div, div_self hC_pos.ne']
  · have hsum_uv : ∀ A : H →L[ℂ] H, ∑ j : Fin d, ⟪v j, A (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ A := by
      intro A
      rw [hφ_svd A, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, A (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, A (gvec j)⟫_ℂ) := by push_cast; ring
    intro X hX
    have h1 : ∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ = 0 := by
      rw [hsum_uv X]
      have hφX : φ X = 0 := hann X hX
      rw [hφX, mul_zero]
    have h2 : ∑ j : Fin d, ⟪X (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, X (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, h1, star_zero]
  · have hsum_uv : ∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ = ((C⁻¹ : ℝ) : ℂ) * φ T := by
      rw [hφ_svd T, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [u, v, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have hsq : ((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ) =
          ((σ j / C : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg (hσ_nn j) hC_pos.le)]
      calc ((Real.sqrt (σ j / C) : ℝ) : ℂ) * (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ)
          = (((Real.sqrt (σ j / C) : ℝ) : ℂ) * ((Real.sqrt (σ j / C) : ℝ) : ℂ)) * ⟪(b j).1, T (gvec j)⟫_ℂ := by ring
        _ = ((σ j / C : ℝ) : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ := by rw [hsq]
        _ = ((C⁻¹ : ℝ) : ℂ) * ((σ j : ℂ) * ⟪(b j).1, T (gvec j)⟫_ℂ) := by push_cast; ring
    have h2 : ∑ j : Fin d, ⟪T (u j), v j⟫_ℂ = star (∑ j : Fin d, ⟪v j, T (u j)⟫_ℂ) := by
      rw [star_sum]; apply Finset.sum_congr rfl; intro j _; exact (inner_conj_symm _ _).symm
    rw [h2, norm_star, hsum_uv, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hC_pos.le)]
    rw [lt_inv_mul_iff₀' hC_pos]
    linarith

private lemma exists_finite_rank_annihilator
    {S : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hS_bicomm : Set.centralizer (Set.centralizer (S : Set (H →L[ℂ] H))) = S)
    (T : H →L[ℂ] H) {r' : ℝ} (hr'0 : 0 < r')
    (hr' : r' < sInf ((fun X => ‖T - X‖) '' (S : Set (H →L[ℂ] H)))) :
    ∃ (n : ℕ) (u v : Fin n → H),
      (∑ i, ‖u i‖ ^ 2 ≤ 1) ∧ (∑ i, ‖v i‖ ^ 2 ≤ 1) ∧
      (∀ X ∈ S, ∑ i, ⟪X (u i), v i⟫_ℂ = 0) ∧
      r' < ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ := by
  set sW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' (S : Set (H →L[ℂ] H))
  set tW : Set (H →WOT[ℂ] H) := ContinuousLinearMapWOT.ofCLM '' Metric.closedBall T r'
  have hs_conv : Convex ℝ sW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨(u : ℂ) • X + (v : ℂ) • Y, S.add_mem (S.smul_mem hX _) (S.smul_mem hY _), ?_⟩
    apply ContinuousLinearMapWOT.toCLM_injective
    ext z; simp [Complex.real_smul]
  have hs_closed : IsClosed sW := by
    have hcl := isClosed_centralizer_wot (Set.centralizer (S : Set (H →L[ℂ] H)))
    rwa [hS_bicomm] at hcl
  have ht_conv : Convex ℝ tW := by
    intro a ha b hb u v hu hv huv
    rcases ha with ⟨X, hX, rfl⟩
    rcases hb with ⟨Y, hY, rfl⟩
    refine ⟨u • X + v • Y, (convex_closedBall T r') hX hY hu hv huv, ?_⟩
    rfl
  have ht_cpct : IsCompact tW := isCompact_closedBall_wot T hr'0.le
  have hdisj : Disjoint sW tW := by
    rw [Set.disjoint_left]
    rintro _ ⟨X, hX, rfl⟩ ⟨Y, hY, hXY⟩
    have heq : X = Y := ContinuousLinearMapWOT.ofCLM_injective hXY.symm
    subst heq
    have hdist : ‖T - X‖ ≤ r' := by
      rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hY
      exact hY
    have hinf_le : sInf ((fun X => ‖T - X‖) '' (S : Set (H →L[ℂ] H))) ≤ ‖T - X‖ :=
      csInf_le ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩ ⟨X, hX, rfl⟩
    linarith
  obtain ⟨f, a, b, hfa, hab, hfb⟩ :=
    RCLike.geometric_hahn_banach_closed_compact (𝕜 := ℂ) hs_conv hs_closed ht_conv ht_cpct hdisj
  have hfS : ∀ X ∈ S, f (ContinuousLinearMapWOT.ofCLM X) = 0 := by
    intro X hX
    by_contra hne
    set c : ℂ := ((a + 1 : ℝ) : ℂ) * (f (ContinuousLinearMapWOT.ofCLM X))⁻¹
    have hcX : c • X ∈ S := S.smul_mem hX c
    have h1 := hfa (ContinuousLinearMapWOT.ofCLM (c • X)) ⟨c • X, hcX, rfl⟩
    have h2 : f (ContinuousLinearMapWOT.ofCLM (c • X)) = ((a + 1 : ℝ) : ℂ) := by
      change f (c • ContinuousLinearMapWOT.ofCLM X) = _
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hne, mul_one]
    rw [h2, RCLike.re_to_complex, Complex.ofReal_re] at h1
    linarith
  have ha_pos : 0 < a := by
    have h0 := hfa (ContinuousLinearMapWOT.ofCLM 0) ⟨0, S.zero_mem, rfl⟩
    rw [hfS 0 S.zero_mem, map_zero] at h0
    exact h0
  have hb_pos : 0 < b := lt_trans ha_pos hab
  obtain ⟨m, x, y, hf_rep⟩ := wot_functional_eq_fin_sum f
  apply finite_rank_svd_normalize x y T hr'0 hb_pos
  · intro X hX
    rw [← hf_rep X, hfS X hX]
  · intro Z hZ
    rw [← hf_rep Z, ← hf_rep T]
    by_cases hfZ : f (ContinuousLinearMapWOT.ofCLM Z) = 0
    · rw [hfZ, norm_zero, mul_zero]
      have hT := hfb (ContinuousLinearMapWOT.ofCLM T) ⟨T, Metric.mem_closedBall_self hr'0.le, rfl⟩
      have hle : RCLike.re (f (ContinuousLinearMapWOT.ofCLM T)) ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
        Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
      linarith
    have hfZ_pos : 0 < ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ := norm_pos_iff.mpr hfZ
    set phase : ℂ := star (f (ContinuousLinearMapWOT.ofCLM Z)) / (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ)
    have hphase_norm : ‖phase‖ = 1 := by
      simp [phase, norm_div, norm_star, Real.norm_of_nonneg hfZ_pos.le, div_self hfZ_pos.ne']
    set W_op : H →L[ℂ] H := T - ((r' : ℂ) * phase) • Z
    have hW_ball : W_op ∈ Metric.closedBall T r' := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : W_op - T = -(((r' : ℂ) * phase) • Z) := by simp [W_op]
      rw [this, norm_neg, norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr'0.le,
        hphase_norm, mul_one]
      calc r' * ‖Z‖ ≤ r' * 1 := mul_le_mul_of_nonneg_left hZ hr'0.le
        _ = r' := mul_one r'
    have hW_gt := hfb (ContinuousLinearMapWOT.ofCLM W_op) ⟨W_op, hW_ball, rfl⟩
    have hfW : f (ContinuousLinearMapWOT.ofCLM W_op) =
        f (ContinuousLinearMapWOT.ofCLM T) - ((r' * ‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℝ) : ℂ) := by
      have hW_eq : ContinuousLinearMapWOT.ofCLM W_op =
          ContinuousLinearMapWOT.ofCLM T - ((r' : ℂ) * phase) • ContinuousLinearMapWOT.ofCLM Z := rfl
      rw [hW_eq, map_sub, map_smul, smul_eq_mul]
      congr 1
      have hmul : phase * f (ContinuousLinearMapWOT.ofCLM Z) = (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) := by
        simp only [phase]
        have h1 : star (f (ContinuousLinearMapWOT.ofCLM Z)) * f (ContinuousLinearMapWOT.ofCLM Z) =
            ((‖f (ContinuousLinearMapWOT.ofCLM Z)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [div_mul_eq_mul_div, h1]
        have hne : (‖f (ContinuousLinearMapWOT.ofCLM Z)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfZ_pos.ne'
        push_cast
        field_simp [hne]
      rw [mul_assoc, hmul, Complex.ofReal_mul]
    rw [hfW, map_sub] at hW_gt
    simp only [RCLike.re_to_complex, Complex.ofReal_re] at hW_gt
    have hle : (f (ContinuousLinearMapWOT.ofCLM T)).re ≤ ‖f (ContinuousLinearMapWOT.ofCLM T)‖ :=
      Complex.re_le_norm (f (ContinuousLinearMapWOT.ofCLM T))
    linarith

end Sec3

section Sec4

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def diagOp (n : ℕ) (X : H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  LinearMap.mkContinuous
    { toFun := fun w => WithLp.toLp 2 (fun i => X (w i))
      map_add' := fun w₁ w₂ => by ext i; simp
      map_smul' := fun c w => by ext i; simp }
    ‖X‖
    (fun w => by
      have hsq : ‖WithLp.toLp 2 (fun i : Fin n => X (w i))‖ ^ 2 ≤ (‖X‖ * ‖w‖) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have hle := X.le_opNorm (w i)
        rw [← mul_pow]
        exact sq_le_sq' (by linarith [norm_nonneg (X (w i)), mul_nonneg (norm_nonneg X) (norm_nonneg (w i))]) hle
      have hnn1 : 0 ≤ ‖WithLp.toLp 2 (fun i : Fin n => X (w i))‖ := norm_nonneg _
      have hnn2 : 0 ≤ ‖X‖ * ‖w‖ := mul_nonneg (norm_nonneg X) (norm_nonneg w)
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith)

private lemma diagOp_apply (n : ℕ) (X : H →L[ℂ] H) (w : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    diagOp n X w i = X (w i) := rfl

private lemma diagOp_norm_le (n : ℕ) (X : H →L[ℂ] H) : ‖diagOp n X‖ ≤ ‖X‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg X) _

private lemma diagOp_adjoint (n : ℕ) (X : H →L[ℂ] H) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

private lemma diagOp_mul (n : ℕ) (X Y : H →L[ℂ] H) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

private lemma diagOp_one (n : ℕ) : diagOp n (1 : H →L[ℂ] H) = 1 := by
  ext w i; rfl

private lemma exists_block_commutant_proj
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (n : ℕ) (u v : Fin n → H)
    (hu : ∑ i, ‖u i‖ ^ 2 ≤ 1) (hv : ∑ i, ‖v i‖ ^ 2 ≤ 1)
    (hann : ∀ X ∈ S, ∑ i, ⟪X (u i), v i⟫_ℂ = 0) :
    ∃ (Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
      (Q : Fin n → Fin n → (H →L[ℂ] H)),
      ‖Q_big‖ ≤ 1 ∧
      (∀ i j, Q i j ∈ Set.centralizer (S : Set (H →L[ℂ] H))) ∧
      (∀ w i, Q_big w i = ∑ j : Fin n, Q i j (w j)) ∧
      (∀ T : H →L[ℂ] H, ∑ i, ⟪T (u i), v i⟫_ℂ =
        ⟪(diagOp n T * Q_big - Q_big * diagOp n T) (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ) := by
  set u_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 u
  set v_vec : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 v
  let L_gen : Set (PiLp 2 (fun _ : Fin n => H)) := {w | ∃ X ∈ S, w = diagOp n X u_vec}
  let L_sub : Submodule ℂ (PiLp 2 (fun _ : Fin n => H)) := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) := L_sub.starProjection
  have hQ_proj : IsStarProjection Q_big := isStarProjection_sub L_sub
  have hQ_norm : ‖Q_big‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro w; rw [one_mul]; exact starProjection_norm_apply_le hQ_proj w
  have hu_mem : u_vec ∈ L_sub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, S.one_mem, by simp [diagOp_one]⟩)
  have hQu : Q_big u_vec = u_vec := Submodule.starProjection_eq_self_iff.mpr hu_mem
  have hv_orth : v_vec ∈ L_subᗮ := by
    intro w hw
    have hcl : IsClosed {z : PiLp 2 (fun _ : Fin n => H) | ⟪z, v_vec⟫_ℂ = 0} :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    have hspan : (Submodule.span ℂ L_gen : Set (PiLp 2 (fun _ : Fin n => H))) ⊆
        {z | ⟪z, v_vec⟫_ℂ = 0} := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha; change ⟪b, v_vec⟫_ℂ = 0 at hb
          change ⟪a + b, v_vec⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by
          change ⟪a, v_vec⟫_ℂ = 0 at ha
          change ⟪c • a, v_vec⟫_ℂ = 0; rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨X, hX, rfl⟩
      show ⟪diagOp n X u_vec, v_vec⟫_ℂ = 0
      rw [PiLp.inner_apply]
      exact hann X hX
    have := closure_mono hspan hw
    rwa [hcl.closure_eq] at this
  have hQv : Q_big v_vec = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hv_orth
  have hL_inv : ∀ X ∈ S, ∀ z ∈ L_sub, diagOp n X z ∈ L_sub := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set _) ⊆ (diagOp n X) ⁻¹' (L_sub : Set _) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show diagOp n X (diagOp n Y u_vec) ∈ L_sub
      have hmul : diagOp n X (diagOp n Y u_vec) = diagOp n (X * Y) u_vec := by
        rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨X * Y, S.mul_mem hX hY, rfl⟩)
    have hcl : IsClosed ((diagOp n X) ⁻¹' (L_sub : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp n X).continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hQ_comm : ∀ X ∈ S, Commute Q_big (diagOp n X) := by
    intro X hX
    have hL_orth_inv : ∀ z ∈ L_subᗮ, diagOp n X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : diagOp n (star X) w ∈ L_sub := hL_inv (star X) (star_mem hX) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp n X) w = diagOp n (star X) w := by
        rw [diagOp_adjoint]; rfl
      calc ⟪w, diagOp n X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp n X) w, z⟫_ℂ :=
            (adjoint_inner_left _ _ _).symm
        _ = ⟪diagOp n (star X) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := Q_big w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : Q_big (diagOp n X q) = 0 :=
      L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hQq0 : Q_big q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hQp : Q_big p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hQXp : Q_big (diagOp n X p) = diagOp n X p :=
      Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change Q_big (diagOp n X w) = diagOp n X (Q_big w)
    rw [hw, map_add, map_add, map_add, hQXp, hXq0, add_zero, hQp, hQq0, add_zero]
  let incl : Fin n → (H →L[ℂ] PiLp 2 (fun _ : Fin n => H)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hnn1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => H) j x)‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin n → (PiLp 2 (fun _ : Fin n => H) →L[ℂ] H) := fun i =>
    LinearMap.mkContinuous
      { toFun := fun w => w i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      1
      (fun w => by
        rw [one_mul]
        have hsq : ‖w i‖ ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          exact Finset.single_le_sum (f := fun k => ‖w k‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
        have hnn1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have hnn2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let Q : Fin n → Fin n → (H →L[ℂ] H) := fun i j => (proj i).comp (Q_big.comp (incl j))
  refine ⟨Q_big, Q, hQ_norm, ?_, ?_, ?_⟩
  · intro i j X hX
    ext x
    have h1 : diagOp n X (incl j x) = incl j (X x) := by
      ext k; simp only [diagOp_apply, incl, LinearMap.mkContinuous_apply, LinearMap.coe_mk,
        AddHom.coe_mk, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
    have h2 : proj i (diagOp n X (Q_big (incl j x))) = X (proj i (Q_big (incl j x))) := rfl
    have hcomm := congrArg (fun f : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) =>
      f (incl j x)) (hQ_comm X hX).eq
    change X (proj i (Q_big (incl j x))) = proj i (Q_big (incl j (X x)))
    rw [← h2, ← h1]
    exact congrArg (proj i) hcomm.symm
  · intro w i
    have hw_sum : w = ∑ j : Fin n, incl j (w j) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl]
      · intro j _ hjk
        change (WithLp.toLp 2 (Pi.single (M := fun _ => H) j (w j))).ofLp k = 0
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hw_sum, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  · intro T
    have h1 : ⟪(diagOp n T * Q_big - Q_big * diagOp n T) u_vec, v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ := by
      change ⟪diagOp n T (Q_big u_vec) - Q_big (diagOp n T u_vec), v_vec⟫_ℂ =
        ⟪diagOp n T u_vec, v_vec⟫_ℂ
      rw [hQu, inner_sub_left]
      have h2 : ⟪Q_big (diagOp n T u_vec), v_vec⟫_ℂ = 0 := by
        have hsa : ContinuousLinearMap.adjoint Q_big = Q_big := hQ_proj.isSelfAdjoint
        rw [← adjoint_inner_right, hsa, hQv, inner_zero_right]
      rw [h2, sub_zero]
    rw [h1, PiLp.inner_apply]
    rfl

private def lpReindexEquiv {ι₁ : Type u} {ι₂ : Type} (e : ι₁ ≃ ι₂) :
    lp (fun _ : ι₁ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι₂ => ℂ) 2 :=
  let h2pos : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  { toFun := fun f => ⟨fun j => f.1 (e.symm j), by
      have hf : Summable (fun i => ‖f.1 i‖ ^ (2 : ENNReal).toReal) := (memℓp_gen_iff h2pos).mp f.2
      exact (memℓp_gen_iff h2pos).mpr ((e.symm.summable_iff).mpr hf)⟩
    invFun := fun f => ⟨fun i => f.1 (e i), by
      have hf : Summable (fun j => ‖f.1 j‖ ^ (2 : ENNReal).toReal) := (memℓp_gen_iff h2pos).mp f.2
      exact (memℓp_gen_iff h2pos).mpr ((e.summable_iff).mpr hf)⟩
    left_inv := fun f => by ext i; exact congrArg (fun k => f.1 k) (e.symm_apply_apply i)
    right_inv := fun f => by ext j; exact congrArg (fun k => f.1 k) (e.apply_symm_apply j)
    map_add' := fun _ _ => by ext j; rfl
    map_smul' := fun _ _ => by ext j; rfl
    norm_map' := fun f => by
      rw [lp.norm_eq_tsum_rpow h2pos, lp.norm_eq_tsum_rpow h2pos]
      congr 1
      exact e.symm.tsum_eq (fun i => ‖f.1 i‖ ^ (2 : ENNReal).toReal) }

private lemma exists_separable_isometric_type0 (K : Submodule ℂ H) [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] :
    ∃ (K₀ : Type) (_ : NormedAddCommGroup K₀) (_ : InnerProductSpace ℂ K₀) (_ : CompleteSpace K₀),
      Nonempty (K ≃ₗᵢ[ℂ] K₀) := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ K
  have hw_cnt : Countable w := by
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense K
    have hchoose : ∀ x : w, ∃ d ∈ D, dist (b x) d < (1 : ℝ) / 2 := by
      intro x
      have hne : (Metric.ball (b x) (1 / 2) ∩ D).Nonempty :=
        hD_dense.inter_open_nonempty _ Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
      obtain ⟨d, hdb, hdD⟩ := hne
      exact ⟨d, hdD, by simpa [Metric.mem_ball, dist_comm] using hdb⟩
    choose f hfD hfd using hchoose
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_contra hne
      have hdist : dist (b x) (b y) = Real.sqrt 2 := by
        rw [dist_eq_norm]
        have hsq : ‖b x - b y‖ ^ 2 = 2 := by
          rw [norm_sub_sq (𝕜 := ℂ), b.orthonormal.1 x, b.orthonormal.1 y,
            b.orthonormal.2 hne, map_zero]
          norm_num
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have htri : dist (b x) (b y) ≤ dist (b x) (f x) + dist (b y) (f y) := by
        calc dist (b x) (b y) ≤ dist (b x) (f x) + dist (f x) (b y) := dist_triangle _ _ _
          _ = dist (b x) (f x) + dist (b y) (f y) := by
              rw [hxy, dist_comm (f y) (b y)]
      have hlt : dist (b x) (b y) < 1 := by linarith [hfd x, hfd y, htri]
      have hgt : (1 : ℝ) < Real.sqrt 2 := by
        rw [show (1 : ℝ) = Real.sqrt 1 by simp]
        exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    haveI : Countable D := hD_cnt.to_subtype
    exact Function.Injective.countable (f := fun x : w => (⟨f x, hfD x⟩ : D))
      (fun x y h => hf_inj (congrArg Subtype.val h))
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat w
  let ι₀ : Type := Set.range g
  let e_ι : w ≃ ι₀ := Equiv.ofInjective g hg
  let K₀ : Type := lp (fun _ : ι₀ => ℂ) 2
  exact ⟨K₀, inferInstance, inferInstance, inferInstance, ⟨b.repr.trans (lpReindexEquiv e_ι)⟩⟩

private def centralizerStarSubalgebra {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (M : StarSubalgebra ℂ (E →L[ℂ] E)) : StarSubalgebra ℂ (E →L[ℂ] E) where
  carrier := Set.centralizer (M : Set (E →L[ℂ] E))
  mul_mem' := fun {a b} ha hb X hX => by
    rw [← mul_assoc, ha X hX, mul_assoc, hb X hX, ← mul_assoc]
  one_mem' := fun X _ => by simp
  add_mem' := fun {a b} ha hb X hX => by rw [mul_add, add_mul, ha X hX, hb X hX]
  zero_mem' := fun X _ => by simp
  algebraMap_mem' := fun c X _ => by
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
  star_mem' := fun {a} ha X hX => by
    have h := congrArg star (ha (star X) (star_mem hX))
    simpa [star_mul] using h.symm

private lemma centralizer_centralizer_centralizer {E : Type*} [Monoid E] (s : Set E) :
    Set.centralizer (Set.centralizer (Set.centralizer s)) = Set.centralizer s := by
  ext x
  constructor
  · intro hx y hy
    apply hx
    intro z hz
    exact (hz y hy).symm
  · intro hx y hy
    exact (hy x hx).symm

private def restrictK {K : Submodule ℂ H} (Y : H →L[ℂ] H) (hY : ∀ x ∈ K, Y x ∈ K) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨Y x.1, hY x.1 x.2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
    ‖Y‖
    (fun x => Y.le_opNorm x.1)

private lemma restrictK_norm_le {K : Submodule ℂ H} (Y : H →L[ℂ] H) (hY : ∀ x ∈ K, Y x ∈ K) :
    ‖restrictK Y hY‖ ≤ ‖Y‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg Y) _

private lemma exists_isometric_separable_subspace
    (T : H →L[ℂ] H) {n : ℕ} (u v : Fin n → H) (Q : Fin n → Fin n → (H →L[ℂ] H)) :
    let M0 : StarSubalgebra ℂ (H →L[ℂ] H) :=
      StarAlgebra.adjoin ℂ (Set.range (fun p : Fin n × Fin n => Q p.1 p.2))
    ∃ (K : Submodule ℂ H) (_ : CompleteSpace K) (_ : TopologicalSpace.SeparableSpace K),
      (∀ i, u i ∈ K) ∧ (∀ i, v i ∈ K) ∧ (∀ x ∈ K, T x ∈ K) ∧
      (∀ i j, ∀ x ∈ K, Q i j x ∈ K) ∧
      (∀ Y ∈ M0, ∀ x ∈ K, Y x ∈ K) ∧
      (∀ Y (hY : Y ∈ M0) (hK : ∀ x ∈ K, Y x ∈ K), ‖restrictK Y hK‖ = ‖Y‖) := by
  intro M0
  let evalAtom : Fin n × Fin n × Bool → (H →L[ℂ] H) :=
    fun p => if p.2.2 then star (Q p.1 p.2.1) else Q p.1 p.2.1
  let evalWord : List (Fin n × Fin n × Bool) → (H →L[ℂ] H) :=
    fun w => (w.map evalAtom).prod
  let qToC : ℚ × ℚ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let evalQComb : List ((ℚ × ℚ) × List (Fin n × Fin n × Bool)) → (H →L[ℂ] H) :=
    fun l => (l.map (fun p => qToC p.1 • evalWord p.2)).sum
  have hevalWord_mem : ∀ w, evalWord w ∈ M0 := by
    intro w
    induction w with
    | nil => exact M0.one_mem
    | cons a ws ih =>
      simp only [evalWord, List.map_cons, List.prod_cons]
      apply M0.mul_mem _ ih
      dsimp only [evalAtom]
      split_ifs
      · exact M0.star_mem' (StarAlgebra.subset_adjoin (R := ℂ)
          (s := Set.range (fun p : Fin n × Fin n => Q p.1 p.2)) ⟨(a.1, a.2.1), rfl⟩)
      · exact StarAlgebra.subset_adjoin (R := ℂ)
          (s := Set.range (fun p : Fin n × Fin n => Q p.1 p.2)) ⟨(a.1, a.2.1), rfl⟩
  have hevalQComb_mem : ∀ l, evalQComb l ∈ M0 := by
    intro l
    induction l with
    | nil => exact M0.zero_mem
    | cons p ls ih =>
      simp only [evalQComb, List.map_cons, List.sum_cons]
      exact M0.add_mem (M0.smul_mem (hevalWord_mem p.2) _) ih
  have hqToC_dense : DenseRange qToC := by
    intro z
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hre : ∃ q₁ : ℚ, |(q₁ : ℝ) - z.re| < ε / 2 := by
      have h1 := Rat.denseRange_cast z.re
      rw [Metric.mem_closure_iff] at h1
      obtain ⟨_, ⟨q₁, rfl⟩, hdist⟩ := h1 (ε / 2) (half_pos hε)
      exact ⟨q₁, by simpa [Real.dist_eq, abs_sub_comm] using hdist⟩
    have him : ∃ q₂ : ℚ, |(q₂ : ℝ) - z.im| < ε / 2 := by
      have h1 := Rat.denseRange_cast z.im
      rw [Metric.mem_closure_iff] at h1
      obtain ⟨_, ⟨q₂, rfl⟩, hdist⟩ := h1 (ε / 2) (half_pos hε)
      exact ⟨q₂, by simpa [Real.dist_eq, abs_sub_comm] using hdist⟩
    obtain ⟨q₁, hq₁⟩ := hre
    obtain ⟨q₂, hq₂⟩ := him
    refine ⟨qToC (q₁, q₂), ⟨(q₁, q₂), rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hdiff : z - qToC (q₁, q₂) = (((z.re - q₁ : ℝ) : ℂ) + ((z.im - q₂ : ℝ) : ℂ) * Complex.I) := by
      apply Complex.ext <;> simp [qToC]
    rw [hdiff]
    calc ‖(((z.re - q₁ : ℝ) : ℂ) + ((z.im - q₂ : ℝ) : ℂ) * Complex.I)‖
        ≤ ‖((z.re - q₁ : ℝ) : ℂ)‖ + ‖((z.im - q₂ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |z.re - q₁| + |z.im - q₂| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
      _ = ε := add_halves ε
  have hQComb_add : ∀ l₁ l₂, evalQComb (l₁ ++ l₂) = evalQComb l₁ + evalQComb l₂ := by
    intro l₁ l₂; simp [evalQComb]
  have hQComb_mul : ∀ l₁ l₂, ∃ l₃, evalQComb l₃ = evalQComb l₁ * evalQComb l₂ := by
    intro l₁
    induction l₁ with
    | nil => intro l₂; exact ⟨[], by simp [evalQComb]⟩
    | cons p ls ih =>
      intro l₂
      obtain ⟨l_rest, hl_rest⟩ := ih l₂
      let mkHead : List ((ℚ × ℚ) × List (Fin n × Fin n × Bool)) →
          List ((ℚ × ℚ) × List (Fin n × Fin n × Bool)) :=
        fun l => l.map (fun q =>
          ((p.1.1 * q.1.1 - p.1.2 * q.1.2, p.1.1 * q.1.2 + p.1.2 * q.1.1), p.2 ++ q.2))
      have hl_head : ∀ l, evalQComb (mkHead l) = (qToC p.1 • evalWord p.2) * evalQComb l := by
        intro l
        induction l with
        | nil => simp [mkHead, evalQComb]
        | cons q qs ihq =>
          simp only [mkHead, evalQComb, List.map_cons, List.sum_cons, mul_add] at ihq ⊢
          rw [ihq]
          congr 1
          have hqmul : qToC (p.1.1 * q.1.1 - p.1.2 * q.1.2, p.1.1 * q.1.2 + p.1.2 * q.1.1) =
              qToC p.1 * qToC q.1 := by
            simp only [qToC]; push_cast; ring_nf; rw [Complex.I_sq]; ring
          have hwmul : evalWord (p.2 ++ q.2) = evalWord p.2 * evalWord q.2 := by
            simp [evalWord]
          rw [hqmul, hwmul, smul_mul_smul_comm]
      refine ⟨mkHead l₂ ++ l_rest, ?_⟩
      rw [hQComb_add, hl_head l₂, hl_rest]
      change (qToC p.1 • evalWord p.2) * evalQComb l₂ + evalQComb ls * evalQComb l₂ =
        (qToC p.1 • evalWord p.2 + evalQComb ls) * evalQComb l₂
      rw [add_mul]
  have hQComb_star : ∀ l, ∃ l', evalQComb l' = star (evalQComb l) := by
    intro l
    induction l with
    | nil => exact ⟨[], by simp [evalQComb]⟩
    | cons p ls ih =>
      obtain ⟨ls', hls'⟩ := ih
      let flipWord : List (Fin n × Fin n × Bool) → List (Fin n × Fin n × Bool) :=
        fun w => (w.reverse.map fun a => (a.1, a.2.1, !a.2.2))
      have hflip : ∀ w, evalWord (flipWord w) = star (evalWord w) := by
        intro w
        induction w with
        | nil => simp [flipWord, evalWord]
        | cons a ws ihw =>
          simp only [flipWord, List.reverse_cons, List.map_append, List.map_singleton, evalWord,
            List.prod_append, List.prod_singleton, List.map_cons, List.prod_cons, star_mul]
          rw [← ihw]
          congr 1
          dsimp only [evalAtom]
          cases a.2.2 <;> simp
      let p' := ((p.1.1, -p.1.2), flipWord p.2)
      refine ⟨p' :: ls', ?_⟩
      change qToC p'.1 • evalWord p'.2 + evalQComb ls' = star (qToC p.1 • evalWord p.2 + evalQComb ls)
      rw [hls', star_add, star_smul, hflip p.2]
      congr 2
      simp only [p', qToC, Rat.cast_neg, star_add, star_mul', Complex.star_def, Complex.conj_I,
        map_ratCast]
      ring
  let clM0 : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := closure (Set.range evalQComb)
      mul_mem' := fun {a b} ha hb => by
        have hmem : (a, b) ∈ closure (Set.range evalQComb ×ˢ Set.range evalQComb) := by
          rw [closure_prod_eq]; exact ⟨ha, hb⟩
        have himg := image_closure_subset_closure_image continuous_mul ⟨(a, b), hmem, rfl⟩
        apply closure_mono _ himg
        rintro _ ⟨⟨_, _⟩, ⟨⟨l₁, rfl⟩, ⟨l₂, rfl⟩⟩, rfl⟩
        exact hQComb_mul l₁ l₂
      one_mem' := subset_closure ⟨[((1, 0), [])], by simp [evalQComb, evalWord, qToC]⟩
      add_mem' := fun {a b} ha hb => by
        have hmem : (a, b) ∈ closure (Set.range evalQComb ×ˢ Set.range evalQComb) := by
          rw [closure_prod_eq]; exact ⟨ha, hb⟩
        have himg := image_closure_subset_closure_image continuous_add ⟨(a, b), hmem, rfl⟩
        apply closure_mono _ himg
        rintro _ ⟨⟨_, _⟩, ⟨⟨l₁, rfl⟩, ⟨l₂, rfl⟩⟩, rfl⟩
        exact ⟨l₁ ++ l₂, hQComb_add l₁ l₂⟩
      zero_mem' := subset_closure ⟨[], by simp [evalQComb]⟩
      algebraMap_mem' := fun c => by
        have h1 : algebraMap ℂ (H →L[ℂ] H) c = c • (1 : H →L[ℂ] H) := Algebra.algebraMap_eq_smul_one c
        rw [h1]
        have hmem := image_closure_subset_closure_image
          (f := fun z : ℂ => z • (1 : H →L[ℂ] H)) (continuous_id.smul continuous_const)
          ⟨c, hqToC_dense c, rfl⟩
        apply closure_mono _ hmem
        rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
        exact ⟨[(q, [])], by simp [evalQComb, evalWord]⟩
      star_mem' := fun {a} ha => by
        have himg := image_closure_subset_closure_image continuous_star ⟨a, ha, rfl⟩
        apply closure_mono _ himg
        rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
        exact hQComb_star l }
  have hM0_dense : (M0 : Set (H →L[ℂ] H)) ⊆ closure (Set.range evalQComb) := by
    change M0 ≤ clM0
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact subset_closure ⟨[((1, 0), [(i, j, false)])], by simp [evalQComb, evalWord, evalAtom, qToC]⟩
  have hw_ex : ∀ (l : List ((ℚ × ℚ) × List (Fin n × Fin n × Bool))) (m : ℕ),
      ∃ x : H, ‖x‖ ≤ 1 ∧ (1 - ((m + 1 : ℝ)⁻¹)) * ‖evalQComb l‖ ≤ ‖evalQComb l x‖ := by
    intro l m
    by_cases h0 : evalQComb l = 0
    · exact ⟨0, by simp, by simp [h0]⟩
    have hpos : 0 < ‖evalQComb l‖ := norm_pos_iff.mpr h0
    set c : ℝ := (1 - ((m + 1 : ℝ)⁻¹)) * ‖evalQComb l‖
    have hlt : c < ‖evalQComb l‖ := by
      have hm : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      nlinarith
    by_contra hno
    push Not at hno
    have hle : ‖evalQComb l‖ ≤ max 0 c := by
      apply ContinuousLinearMap.opNorm_le_bound _ (le_max_left 0 c)
      intro x
      by_cases hx : x = 0
      · simp [hx]
      have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      set y : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hy : ‖y‖ ≤ 1 := by
        simp [y, norm_smul, abs_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne']
      have hylt := (hno y hy).le.trans (le_max_right 0 c)
      have heq : ‖evalQComb l y‖ = ‖x‖⁻¹ * ‖evalQComb l x‖ := by
        simp [y, map_smul, norm_smul, abs_of_nonneg (inv_nonneg.mpr hx_pos.le)]
      rw [heq, inv_mul_le_iff₀ hx_pos] at hylt
      linarith
    have hmax : max 0 c < ‖evalQComb l‖ := max_lt hpos hlt
    linarith
  choose wvec hw_norm hw_val using hw_ex
  let Ops := Option (Fin n × Fin n) × Bool
  let evalOp : Ops → (H →L[ℂ] H) := fun op =>
    match op.1 with
    | none => if op.2 then star T else T
    | some (i, j) => if op.2 then star (Q i j) else Q i j
  let Seeds := Fin n ⊕ Fin n ⊕ (List ((ℚ × ℚ) × List (Fin n × Fin n × Bool)) × ℕ)
  let seedVec : Seeds → H := fun s =>
    match s with
    | Sum.inl i => u i
    | Sum.inr (Sum.inl i) => v i
    | Sum.inr (Sum.inr (l, m)) => wvec l m
  let genVec : List Ops × Seeds → H := fun p => (p.1.map evalOp).prod (seedVec p.2)
  let K : Submodule ℂ H := (Submodule.span ℂ (Set.range genVec)).topologicalClosure
  haveI : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : TopologicalSpace.SeparableSpace K := by
    let qCombK : List ((ℚ × ℚ) × (List Ops × Seeds)) → H :=
      fun l => (l.map (fun p => qToC p.1 • genVec p.2)).sum
    have hqCombK_mem : ∀ l, qCombK l ∈ K := by
      intro l
      apply Submodule.le_topologicalClosure
      induction l with
      | nil => exact Submodule.zero_mem _
      | cons p ls ih =>
        simp only [qCombK, List.map_cons, List.sum_cons]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨p.2, rfl⟩)) ih
    let D_K : Set K := Set.range (fun l => (⟨qCombK l, hqCombK_mem l⟩ : K))
    have hD_cnt : D_K.Countable := Set.countable_range _
    have hD_dense : Dense D_K := by
      have hspan_sub : (Submodule.span ℂ (Set.range genVec) : Set H) ⊆ closure (Set.range qCombK) := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨p, rfl⟩
          exact subset_closure ⟨[((1, 0), p)], by simp [qCombK, qToC]⟩
        · exact subset_closure ⟨[], by simp [qCombK]⟩
        · intro a b _ _ ha hb
          have hmem : (a, b) ∈ closure (Set.range qCombK ×ˢ Set.range qCombK) := by
            rw [closure_prod_eq]; exact ⟨ha, hb⟩
          have himg := image_closure_subset_closure_image continuous_add ⟨(a, b), hmem, rfl⟩
          apply closure_mono _ himg
          rintro _ ⟨⟨_, _⟩, ⟨⟨l₁, rfl⟩, ⟨l₂, rfl⟩⟩, rfl⟩
          exact ⟨l₁ ++ l₂, by simp [qCombK]⟩
        · intro c a _ ha
          have hmem : (c, a) ∈ closure (Set.range qToC ×ˢ Set.range qCombK) := by
            rw [closure_prod_eq]; exact ⟨hqToC_dense c, ha⟩
          have himg := image_closure_subset_closure_image continuous_smul ⟨(c, a), hmem, rfl⟩
          apply closure_mono _ himg
          rintro _ ⟨⟨_, _⟩, ⟨⟨q, rfl⟩, ⟨l, rfl⟩⟩, rfl⟩
          refine ⟨l.map (fun p => ((q.1 * p.1.1 - q.2 * p.1.2, q.1 * p.1.2 + q.2 * p.1.1), p.2)), ?_⟩
          induction l with
          | nil => simp [qCombK]
          | cons p ps ih =>
            simp only [qCombK, List.map_cons, List.sum_cons, smul_add] at ih ⊢
            rw [ih]
            congr 1
            have hqm : qToC (q.1 * p.1.1 - q.2 * p.1.2, q.1 * p.1.2 + q.2 * p.1.1) = qToC q * qToC p.1 := by
              simp only [qToC]; push_cast; ring_nf; rw [Complex.I_sq]; ring
            rw [hqm, mul_smul]
      intro ⟨x, hx⟩
      have hx_cl : x ∈ closure (Set.range qCombK) := by
        have := closure_mono hspan_sub hx
        rwa [closure_closure] at this
      rw [Metric.mem_closure_iff] at hx_cl ⊢
      intro ε hε
      obtain ⟨_, ⟨l, rfl⟩, hdist⟩ := hx_cl ε hε
      exact ⟨⟨qCombK l, hqCombK_mem l⟩, ⟨l, rfl⟩, hdist⟩
    exact ⟨⟨D_K, hD_cnt, hD_dense⟩⟩
  have hK_op_inv : ∀ (op : Ops) (x : H), x ∈ K → evalOp op x ∈ K := by
    intro op x hx
    have hpre : (Submodule.span ℂ (Set.range genVec) : Set H) ⊆ (evalOp op) ⁻¹' (K : Set H) := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact K.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact K.smul_mem c ha) hz
      rintro _ ⟨⟨l, s⟩, rfl⟩
      show evalOp op (genVec (l, s)) ∈ K
      have heq : evalOp op (genVec (l, s)) = genVec (op :: l, s) := by simp [genVec]
      rw [heq]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(op :: l, s), rfl⟩)
    have hcl : IsClosed ((evalOp op) ⁻¹' (K : Set H)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (evalOp op).continuous
    have := closure_mono hpre hx
    rwa [hcl.closure_eq] at this
  have hK_T : ∀ x ∈ K, T x ∈ K := fun x hx => hK_op_inv (none, false) x hx
  have hK_Q : ∀ i j, ∀ x ∈ K, Q i j x ∈ K := fun i j x hx => hK_op_inv (some (i, j), false) x hx
  have hK_M0 : ∀ Y ∈ M0, ∀ x ∈ K, Y x ∈ K := by
    let invAlg : StarSubalgebra ℂ (H →L[ℂ] H) :=
      { carrier := {Y | (∀ x ∈ K, Y x ∈ K) ∧ (∀ x ∈ K, star Y x ∈ K)}
        mul_mem' := fun {a b} ha hb =>
          ⟨fun x hx => ha.1 _ (hb.1 x hx), fun x hx => by rw [star_mul]; exact hb.2 _ (ha.2 x hx)⟩
        one_mem' := ⟨fun _ hx => hx, fun _ hx => by simpa using hx⟩
        add_mem' := fun {a b} ha hb =>
          ⟨fun x hx => K.add_mem (ha.1 x hx) (hb.1 x hx),
           fun x hx => by rw [star_add]; exact K.add_mem (ha.2 x hx) (hb.2 x hx)⟩
        zero_mem' := ⟨fun _ _ => K.zero_mem, fun _ _ => by simp⟩
        algebraMap_mem' := fun c =>
          ⟨fun x hx => by rw [Algebra.algebraMap_eq_smul_one]; exact K.smul_mem c hx,
           fun x hx => by rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]; exact K.smul_mem _ hx⟩
        star_mem' := fun {a} ha => ⟨ha.2, by simpa using ha.1⟩ }
    have hle : M0 ≤ invAlg := by
      rw [StarAlgebra.adjoin_le_iff]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact ⟨hK_op_inv (some (i, j), false), hK_op_inv (some (i, j), true)⟩
    intro Y hY
    exact (hle hY).1
  have hu_K : ∀ i : Fin n, u i ∈ K := fun i =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨([], Sum.inl i), by simp [genVec, seedVec]⟩)
  have hv_K : ∀ i : Fin n, v i ∈ K := fun i =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨([], Sum.inr (Sum.inl i)), by simp [genVec, seedVec]⟩)
  have hw_K : ∀ l m, wvec l m ∈ K := fun l m =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨([], Sum.inr (Sum.inr (l, m))), by simp [genVec, seedVec]⟩)
  refine ⟨K, inferInstance, inferInstance, hu_K, hv_K, hK_T, hK_Q, hK_M0, ?_⟩
  intro Y hY hK_Y
  apply le_antisymm (restrictK_norm_le Y hK_Y)
  have hq_eq : ∀ l, ‖evalQComb l‖ ≤ ‖restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l))‖ := by
    intro l
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (‖evalQComb l‖ / ε)
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have h1 := hw_val l m
    have h2 : ‖evalQComb l (wvec l m)‖ ≤
        ‖restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l))‖ := by
      have h3 := (restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l))).le_opNorm ⟨wvec l m, hw_K l m⟩
      have h4 : ‖(⟨wvec l m, hw_K l m⟩ : K)‖ ≤ 1 := hw_norm l m
      calc ‖evalQComb l (wvec l m)‖
          = ‖restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l)) ⟨wvec l m, hw_K l m⟩‖ := rfl
        _ ≤ ‖restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l))‖ * ‖(⟨wvec l m, hw_K l m⟩ : K)‖ := h3
        _ ≤ ‖restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l))‖ * 1 :=
            mul_le_mul_of_nonneg_left h4 (ContinuousLinearMap.opNorm_nonneg _)
        _ = ‖restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l))‖ := mul_one _
    have herr : (m + 1 : ℝ)⁻¹ * ‖evalQComb l‖ ≤ ε := by
      rw [div_lt_iff₀ hε] at hm
      rw [inv_mul_le_iff₀ hm1]
      linarith
    linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  have hcl := hM0_dense hY
  rw [Metric.mem_closure_iff] at hcl
  obtain ⟨_, ⟨l, rfl⟩, hdist⟩ := hcl (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hdist
  have hdiff_K : restrictK Y hK_Y - restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l)) =
      restrictK (Y - evalQComb l) (fun x hx => K.sub_mem (hK_Y x hx) (hK_M0 _ (hevalQComb_mem l) x hx)) := by
    ext x; rfl
  have hnorm_diff : ‖restrictK Y hK_Y - restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l))‖ ≤
      ‖Y - evalQComb l‖ := by
    rw [hdiff_K]; exact restrictK_norm_le _ _
  have h1 : ‖Y‖ ≤ ‖evalQComb l‖ + ‖Y - evalQComb l‖ := by
    have := norm_add_le (evalQComb l) (Y - evalQComb l)
    simpa [add_sub_cancel] using this
  have h2 : ‖restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l))‖ ≤
      ‖restrictK Y hK_Y‖ + ‖restrictK Y hK_Y - restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l))‖ := by
    have := norm_sub_le (restrictK Y hK_Y)
      (restrictK Y hK_Y - restrictK (evalQComb l) (hK_M0 _ (hevalQComb_mem l)))
    simpa [sub_sub_cancel] using this
  linarith [hq_eq l]

private lemma separable_descent_bound
    (h1 : H1) {k : ℝ} (hk : 0 < k)
    (h2 : ∀ (K : Type) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (B : StarSubalgebra ℂ (K →L[ℂ] K)),
      Set.centralizer (Set.centralizer (B : Set (K →L[ℂ] K))) = B →
      ∀ T : K →L[ℂ] K,
        sInf ((fun X => ‖T - X‖) '' (B : Set (K →L[ℂ] K))) ≤
          k * sSup {r : ℝ | ∃ ξ η : K,
            ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧ (∀ X ∈ B, ⟪X ξ, η⟫_ℂ = 0) ∧ r = ‖⟪T ξ, η⟫_ℂ‖})
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) (T : H →L[ℂ] H)
    {n : ℕ} (u v : Fin n → H) (hu : ∑ i, ‖u i‖ ^ 2 ≤ 1) (hv : ∑ i, ‖v i‖ ^ 2 ≤ 1)
    (Q_big : PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H))
    (Q : Fin n → Fin n → (H →L[ℂ] H))
    (hQ_norm : ‖Q_big‖ ≤ 1)
    (hQ_cent : ∀ i j, Q i j ∈ Set.centralizer (S : Set (H →L[ℂ] H)))
    (hQ_entry : ∀ w i, Q_big w i = ∑ j : Fin n, Q i j (w j))
    (hT_comm : ∑ i, ⟪T (u i), v i⟫_ℂ =
      ⟪(diagOp n T * Q_big - Q_big * diagOp n T) (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ) :
    ‖∑ i, ⟪T (u i), v i⟫_ℂ‖ ≤ 8 * k * rankOneDefect (S : Set (H →L[ℂ] H)) T := by
  let S_cent : StarSubalgebra ℂ (H →L[ℂ] H) := centralizerStarSubalgebra S
  let M0 : StarSubalgebra ℂ (H →L[ℂ] H) :=
    StarAlgebra.adjoin ℂ (Set.range (fun p : Fin n × Fin n => Q p.1 p.2))
  have hM0_le : M0 ≤ S_cent := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact hQ_cent i j
  obtain ⟨K, _, _, hu_K, hv_K, hK_T, hK_Q, hK_M0, hrestrict_norm_eq⟩ :=
    exists_isometric_separable_subspace T u v Q
  have hrestrict_norm_le : ∀ Y hY, ‖restrictK (K := K) Y hY‖ ≤ ‖Y‖ := fun Y hY =>
    restrictK_norm_le Y hY
  -- Transfer K to K₀ : Type
  obtain ⟨K₀, _, _, _, ⟨e⟩⟩ := exists_separable_isometric_type0 K
  let conj : (K →L[ℂ] K) → (K₀ →L[ℂ] K₀) := fun A =>
    e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (A.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  let unconj : (K₀ →L[ℂ] K₀) → (K →L[ℂ] K) := fun A =>
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (A.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  have hconj_norm : ∀ A : K →L[ℂ] K, ‖conj A‖ = ‖A‖ := by
    intro A
    apply le_antisymm
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
      intro x
      change ‖e (A (e.symm x))‖ ≤ ‖A‖ * ‖x‖
      rw [e.norm_map]
      simpa [e.symm.norm_map] using A.le_opNorm (e.symm x)
    · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (conj A))
      intro x
      have h1 : ‖A x‖ = ‖conj A (e x)‖ := by
        change ‖A x‖ = ‖e (A (e.symm (e x)))‖
        simp [e.norm_map]
      rw [h1]
      simpa [e.norm_map] using (conj A).le_opNorm (e x)
  have hconj_mul : ∀ A B : K →L[ℂ] K, conj (A * B) = conj A * conj B := by
    intro A B; ext x; simp [conj]
  have hconj_add : ∀ A B : K →L[ℂ] K, conj (A + B) = conj A + conj B := by
    intro A B; ext x; simp [conj]
  have hconj_sub : ∀ A B : K →L[ℂ] K, conj (A - B) = conj A - conj B := by
    intro A B; ext x; simp [conj]
  have hconj_smul : ∀ (c : ℂ) (A : K →L[ℂ] K), conj (c • A) = c • conj A := by
    intro c A; ext x; simp [conj]
  have hconj_one : conj 1 = 1 := by ext x; simp [conj]
  have hconj_star : ∀ A : K →L[ℂ] K, conj (star A) = star (conj A) := by
    intro A
    ext x
    apply ext_inner_right ℂ
    intro y
    change ⟪e (ContinuousLinearMap.adjoint A (e.symm x)), y⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint (conj A) x, y⟫_ℂ
    rw [adjoint_inner_left]
    change ⟪e (ContinuousLinearMap.adjoint A (e.symm x)), y⟫_ℂ = ⟪x, e (A (e.symm y))⟫_ℂ
    calc ⟪e (ContinuousLinearMap.adjoint A (e.symm x)), y⟫_ℂ
        = ⟪e (ContinuousLinearMap.adjoint A (e.symm x)), e (e.symm y)⟫_ℂ := by simp
      _ = ⟪ContinuousLinearMap.adjoint A (e.symm x), e.symm y⟫_ℂ := e.inner_map_map _ _
      _ = ⟪e.symm x, A (e.symm y)⟫_ℂ := adjoint_inner_left _ _ _
      _ = ⟪e (e.symm x), e (A (e.symm y))⟫_ℂ := (e.inner_map_map _ _).symm
      _ = ⟪x, e (A (e.symm y))⟫_ℂ := by simp
  have hconj_unconj : ∀ A : K₀ →L[ℂ] K₀, conj (unconj A) = A := by
    intro A; ext x; simp [conj, unconj]
  have hunconj_conj : ∀ A : K →L[ℂ] K, unconj (conj A) = A := by
    intro A; ext x; simp [conj, unconj]
  have hrestrict_star : ∀ (Y : H →L[ℂ] H) (hY : ∀ x ∈ K, Y x ∈ K) (hYs : ∀ x ∈ K, star Y x ∈ K),
      restrictK (star Y) hYs = star (restrictK Y hY) := by
    intro Y hY hYs
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    change ⟪(star Y) x.1, y.1⟫_ℂ = ⟪ContinuousLinearMap.adjoint (restrictK Y hY) x, y⟫_ℂ
    rw [adjoint_inner_left]
    exact adjoint_inner_left Y y.1 x.1
  let M0_K₀ : StarSubalgebra ℂ (K₀ →L[ℂ] K₀) :=
    { carrier := {A | ∃ (Y : H →L[ℂ] H) (hY : Y ∈ M0), A = conj (restrictK Y (hK_M0 Y hY))}
      mul_mem' := by
        rintro _ _ ⟨Y₁, hY₁, rfl⟩ ⟨Y₂, hY₂, rfl⟩
        refine ⟨Y₁ * Y₂, M0.mul_mem hY₁ hY₂, ?_⟩
        rw [← hconj_mul]; congr 1
      one_mem' := ⟨1, M0.one_mem, by rw [← hconj_one]; congr 1⟩
      add_mem' := by
        rintro _ _ ⟨Y₁, hY₁, rfl⟩ ⟨Y₂, hY₂, rfl⟩
        refine ⟨Y₁ + Y₂, M0.add_mem hY₁ hY₂, ?_⟩
        rw [← hconj_add]; congr 1
      zero_mem' := ⟨0, M0.zero_mem, by
        apply ContinuousLinearMap.ext; intro x
        simp only [conj, restrictK, ContinuousLinearMap.zero_apply, ContinuousLinearMap.comp_apply,
          LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
        exact (map_zero e).symm⟩
      algebraMap_mem' := fun c =>
        ⟨algebraMap ℂ (H →L[ℂ] H) c, M0.algebraMap_mem c, by
          apply ContinuousLinearMap.ext; intro x
          simp only [conj, restrictK, Algebra.algebraMap_eq_smul_one, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.one_apply, ContinuousLinearMap.comp_apply,
            LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
          change c • x = e (c • e.symm x)
          rw [map_smul, e.apply_symm_apply]⟩
      star_mem' := by
        rintro _ ⟨Y, hY, rfl⟩
        refine ⟨star Y, star_mem hY, ?_⟩
        rw [← hconj_star, hrestrict_star Y (hK_M0 Y hY) (hK_M0 (star Y) (star_mem hY))] }
  let B₀ : StarSubalgebra ℂ (K₀ →L[ℂ] K₀) := centralizerStarSubalgebra M0_K₀
  have hB₀_bicomm : Set.centralizer (Set.centralizer (B₀ : Set (K₀ →L[ℂ] K₀))) = B₀ :=
    centralizer_centralizer_centralizer (M0_K₀ : Set (K₀ →L[ℂ] K₀))
  let T_K : K →L[ℂ] K := restrictK T hK_T
  let T₀ : K₀ →L[ℂ] K₀ := conj T_K
  -- Bound the commutator norm on M0_K₀ by 4 * rankOneDefect S T
  have hcomm_M0 : ∀ Y₀ ∈ M0_K₀, ‖Y₀‖ ≤ 1 →
      ‖T₀ * Y₀ - Y₀ * T₀‖ ≤ 4 * rankOneDefect (S : Set (H →L[ℂ] H)) T := by
    rintro _ ⟨Y, hY, rfl⟩ hYn
    have hY_norm : ‖Y‖ ≤ 1 := by
      rw [← hrestrict_norm_eq Y hY (hK_M0 Y hY), ← hconj_norm]
      exact hYn
    have hcomm_eq : T₀ * conj (restrictK Y (hK_M0 Y hY)) - conj (restrictK Y (hK_M0 Y hY)) * T₀ =
        conj (restrictK (T * Y - Y * T) (fun x hx => K.sub_mem (hK_T _ (hK_M0 Y hY x hx))
          (hK_M0 Y hY _ (hK_T x hx)))) := by
      simp only [T₀, ← hconj_mul, ← hconj_sub]
      congr 1
    rw [hcomm_eq, hconj_norm]
    exact (hrestrict_norm_le _ _).trans (norm_commutator_le_four_mul_rankOneDefect T Y (hM0_le hY) hY_norm)
  have hsup_M0 : sSup {r : ℝ | ∃ Y₀ ∈ M0_K₀, ‖Y₀‖ ≤ 1 ∧ r = ‖T₀ * Y₀ - Y₀ * T₀‖} ≤
      4 * rankOneDefect (S : Set (H →L[ℂ] H)) T := by
    apply Real.sSup_le _ (mul_nonneg (by norm_num) (rankOneDefect_nonneg _ _))
    rintro r ⟨Y₀, hY₀, hY₀n, rfl⟩
    exact hcomm_M0 Y₀ hY₀ hY₀n
  have hrB₀_le : sSup {r : ℝ | ∃ ξ η : K₀, ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧
      (∀ X ∈ B₀, ⟪X ξ, η⟫_ℂ = 0) ∧ r = ‖⟪T₀ ξ, η⟫_ℂ‖} ≤
      4 * rankOneDefect (S : Set (H →L[ℂ] H)) T := by
    apply Real.sSup_le _ (mul_nonneg (by norm_num) (rankOneDefect_nonneg _ _))
    rintro r ⟨ξ, η, hξ, hη, hannB₀, rfl⟩
    exact (h1 K₀ M0_K₀ T₀ ξ η hξ hη hannB₀).trans hsup_M0
  have hdist_T₀ : sInf ((fun X => ‖T₀ - X‖) '' (B₀ : Set (K₀ →L[ℂ] K₀))) ≤
      4 * k * rankOneDefect (S : Set (H →L[ℂ] H)) T := by
    have h2' := h2 K₀ B₀ hB₀_bicomm T₀
    calc sInf ((fun X => ‖T₀ - X‖) '' (B₀ : Set (K₀ →L[ℂ] K₀)))
        ≤ k * sSup {r : ℝ | ∃ ξ η : K₀, ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧
            (∀ X ∈ B₀, ⟪X ξ, η⟫_ℂ = 0) ∧ r = ‖⟪T₀ ξ, η⟫_ℂ‖} := h2'
      _ ≤ k * (4 * rankOneDefect (S : Set (H →L[ℂ] H)) T) :=
          mul_le_mul_of_nonneg_left hrB₀_le hk.le
      _ = 4 * k * rankOneDefect (S : Set (H →L[ℂ] H)) T := by ring
  -- Approximate T₀ by Z₀ ∈ B₀ and bound the finite-rank pairing
  apply le_of_forall_pos_le_add
  intro ε hε
  have hlt : sInf ((fun X => ‖T₀ - X‖) '' (B₀ : Set (K₀ →L[ℂ] K₀))) <
      4 * k * rankOneDefect (S : Set (H →L[ℂ] H)) T + ε / 2 := by
    linarith [half_pos hε]
  have hne : ((fun X => ‖T₀ - X‖) '' (B₀ : Set (K₀ →L[ℂ] K₀))).Nonempty :=
    ⟨‖T₀ - 0‖, 0, B₀.zero_mem, rfl⟩
  obtain ⟨_, ⟨Z₀, hZ₀, rfl⟩, hZ₀_lt⟩ := exists_lt_of_csInf_lt hne hlt
  let Z_K : K →L[ℂ] K := unconj Z₀
  have hTZ_norm : ‖T_K - Z_K‖ < 4 * k * rankOneDefect (S : Set (H →L[ℂ] H)) T + ε / 2 := by
    have h1 : ‖T_K - Z_K‖ = ‖T₀ - Z₀‖ := by
      rw [← hconj_norm, hconj_sub, hconj_unconj]
    rwa [h1]
  have hZ_comm_Q : ∀ i j : Fin n, Z_K * restrictK (Q i j) (hK_Q i j) =
      restrictK (Q i j) (hK_Q i j) * Z_K := by
    intro i j
    have hQij_mem : Q i j ∈ M0 := StarAlgebra.subset_adjoin (R := ℂ)
      (s := Set.range (fun p : Fin n × Fin n => Q p.1 p.2)) ⟨(i, j), rfl⟩
    have hQ₀_mem : conj (restrictK (Q i j) (hK_M0 _ hQij_mem)) ∈ M0_K₀ :=
      ⟨Q i j, hQij_mem, rfl⟩
    have hcomm₀ : conj (restrictK (Q i j) (hK_M0 _ hQij_mem)) * Z₀ =
        Z₀ * conj (restrictK (Q i j) (hK_M0 _ hQij_mem)) := hZ₀ _ hQ₀_mem
    have h1 : conj (restrictK (Q i j) (hK_Q i j) * Z_K) = conj (Z_K * restrictK (Q i j) (hK_Q i j)) := by
      rw [hconj_mul, hconj_mul, hconj_unconj]
      exact hcomm₀
    have h2 := congrArg unconj h1
    rw [hunconj_conj, hunconj_conj] at h2
    exact h2.symm
  -- Rewrite the pairing using T_K - Z_K
  let u_K : Fin n → K := fun i => ⟨u i, hu_K i⟩
  let v_K : Fin n → K := fun i => ⟨v i, hv_K i⟩
  let D_K : K →L[ℂ] K := T_K - Z_K
  have hQu_K : ∀ i : Fin n, Q_big (WithLp.toLp 2 u) i ∈ K := by
    intro i
    rw [hQ_entry (WithLp.toLp 2 u) i]
    exact K.sum_mem fun j _ => hK_Q i j (u j) (hu_K j)
  let q_u_K : PiLp 2 (fun _ : Fin n => K) := WithLp.toLp 2 (fun i => ⟨Q_big (WithLp.toLp 2 u) i, hQu_K i⟩)
  let Du_H : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 (fun j => (D_K (u_K j)).1)
  have hpair_eq : ∑ i, ⟪T (u i), v i⟫_ℂ =
      ⟪diagOp n D_K q_u_K, WithLp.toLp 2 v_K⟫_ℂ - ⟪Q_big Du_H, WithLp.toLp 2 v⟫_ℂ := by
    rw [hT_comm]
    have hL : ⟪(diagOp n T * Q_big - Q_big * diagOp n T) (WithLp.toLp 2 u), WithLp.toLp 2 v⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n, ⟪(T_K * restrictK (Q i j) (hK_Q i j) -
          restrictK (Q i j) (hK_Q i j) * T_K) (u_K j), v_K i⟫_ℂ := by
      rw [sub_apply, inner_sub_left, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have h1 : (diagOp n T * Q_big) (WithLp.toLp 2 u) i = ∑ j : Fin n, T (Q i j (u j)) := by
        change T (Q_big (WithLp.toLp 2 u) i) = _
        rw [hQ_entry, map_sum]
      have h2 : (Q_big * diagOp n T) (WithLp.toLp 2 u) i = ∑ j : Fin n, Q i j (T (u j)) := by
        change Q_big (diagOp n T (WithLp.toLp 2 u)) i = _
        rw [hQ_entry]; rfl
      rw [h1, h2, sum_inner, sum_inner, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change ⟪T (Q i j (u j)), v i⟫_ℂ - ⟪Q i j (T (u j)), v i⟫_ℂ =
        ⟪T (Q i j (u j)) - Q i j (T (u j)), v i⟫_ℂ
      rw [← inner_sub_left]
    have hR : ⟪diagOp n D_K q_u_K, WithLp.toLp 2 v_K⟫_ℂ - ⟪Q_big Du_H, WithLp.toLp 2 v⟫_ℂ =
        ∑ i : Fin n, ∑ j : Fin n, ⟪(D_K * restrictK (Q i j) (hK_Q i j) -
          restrictK (Q i j) (hK_Q i j) * D_K) (u_K j), v_K i⟫_ℂ := by
      rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have h1 : diagOp n D_K q_u_K i = ∑ j : Fin n, D_K (restrictK (Q i j) (hK_Q i j) (u_K j)) := by
        change D_K ⟨Q_big (WithLp.toLp 2 u) i, hQu_K i⟩ = _
        have hqeq : (⟨Q_big (WithLp.toLp 2 u) i, hQu_K i⟩ : K) =
            ∑ j : Fin n, restrictK (Q i j) (hK_Q i j) (u_K j) := by
          ext; simp only [hQ_entry, Submodule.coe_sum]
          apply Finset.sum_congr rfl; intro j _; rfl
        rw [hqeq, map_sum]
      have h2 : Q_big Du_H i = ∑ j : Fin n, (restrictK (Q i j) (hK_Q i j) (D_K (u_K j))).1 := by
        rw [hQ_entry]; rfl
      rw [h1, h2, sum_inner, sum_inner, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change ⟪D_K (restrictK (Q i j) (hK_Q i j) (u_K j)), v_K i⟫_ℂ -
          ⟪restrictK (Q i j) (hK_Q i j) (D_K (u_K j)), v_K i⟫_ℂ =
        ⟪D_K (restrictK (Q i j) (hK_Q i j) (u_K j)) -
          restrictK (Q i j) (hK_Q i j) (D_K (u_K j)), v_K i⟫_ℂ
      rw [← inner_sub_left]
    rw [hL, hR]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    have hcomm : T_K * restrictK (Q i j) (hK_Q i j) - restrictK (Q i j) (hK_Q i j) * T_K =
        D_K * restrictK (Q i j) (hK_Q i j) - restrictK (Q i j) (hK_Q i j) * D_K := by
      dsimp only [D_K]
      rw [sub_mul, mul_sub, hZ_comm_Q i j]
      abel
    rw [hcomm]
  have hu_vec_norm : ‖WithLp.toLp 2 u‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 u‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hu
    nlinarith [norm_nonneg (WithLp.toLp 2 u)]
  have hv_vec_norm : ‖WithLp.toLp 2 v‖ ≤ 1 := by
    have hsq : ‖WithLp.toLp 2 v‖ ^ 2 ≤ 1 := by rw [PiLp.norm_sq_eq_of_L2]; exact hv
    nlinarith [norm_nonneg (WithLp.toLp 2 v)]
  have hqu_norm : ‖q_u_K‖ ≤ 1 := by
    have h1 : ‖q_u_K‖ = ‖Q_big (WithLp.toLp 2 u)‖ := by
      have hsq : ‖q_u_K‖ ^ 2 = ‖Q_big (WithLp.toLp 2 u)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; rfl
      nlinarith [norm_nonneg q_u_K, norm_nonneg (Q_big (WithLp.toLp 2 u))]
    rw [h1]
    exact (Q_big.le_opNorm _).trans (by nlinarith [norm_nonneg (WithLp.toLp 2 u)])
  have hvK_norm : ‖WithLp.toLp 2 v_K‖ ≤ 1 := by
    have h1 : ‖WithLp.toLp 2 v_K‖ = ‖WithLp.toLp 2 v‖ := by
      have hsq : ‖WithLp.toLp 2 v_K‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; rfl
      nlinarith [norm_nonneg (WithLp.toLp 2 v_K), norm_nonneg (WithLp.toLp 2 v)]
    rw [h1]; exact hv_vec_norm
  have hDu_norm : ‖Du_H‖ ≤ ‖D_K‖ := by
    have h1 : ‖Du_H‖ = ‖diagOp n D_K (WithLp.toLp 2 u_K)‖ := by
      have hsq : ‖Du_H‖ ^ 2 = ‖diagOp n D_K (WithLp.toLp 2 u_K)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; rfl
      nlinarith [norm_nonneg Du_H, norm_nonneg (diagOp n D_K (WithLp.toLp 2 u_K))]
    have huK_norm : ‖WithLp.toLp 2 u_K‖ ≤ 1 := by
      have hsq : ‖WithLp.toLp 2 u_K‖ ^ 2 = ‖WithLp.toLp 2 u‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; rfl
      have : ‖WithLp.toLp 2 u_K‖ = ‖WithLp.toLp 2 u‖ := by
        nlinarith [norm_nonneg (WithLp.toLp 2 u_K), norm_nonneg (WithLp.toLp 2 u)]
      rw [this]; exact hu_vec_norm
    rw [h1]
    calc ‖diagOp n D_K (WithLp.toLp 2 u_K)‖
        ≤ ‖diagOp n D_K‖ * ‖WithLp.toLp 2 u_K‖ := (diagOp n D_K).le_opNorm _
      _ ≤ ‖D_K‖ * 1 := mul_le_mul (diagOp_norm_le n D_K) huK_norm (norm_nonneg _)
          (ContinuousLinearMap.opNorm_nonneg D_K)
      _ = ‖D_K‖ := mul_one _
  have hterm1 : ‖⟪diagOp n D_K q_u_K, WithLp.toLp 2 v_K⟫_ℂ‖ ≤ ‖D_K‖ := by
    calc ‖⟪diagOp n D_K q_u_K, WithLp.toLp 2 v_K⟫_ℂ‖
        ≤ ‖diagOp n D_K q_u_K‖ * ‖WithLp.toLp 2 v_K‖ := norm_inner_le_norm _ _
      _ ≤ (‖diagOp n D_K‖ * ‖q_u_K‖) * ‖WithLp.toLp 2 v_K‖ :=
          mul_le_mul_of_nonneg_right ((diagOp n D_K).le_opNorm _) (norm_nonneg _)
      _ ≤ (‖D_K‖ * 1) * 1 :=
          mul_le_mul (mul_le_mul (diagOp_norm_le n D_K) hqu_norm (norm_nonneg _)
            (ContinuousLinearMap.opNorm_nonneg D_K))
            hvK_norm (norm_nonneg _) (mul_nonneg (ContinuousLinearMap.opNorm_nonneg D_K) zero_le_one)
      _ = ‖D_K‖ := by ring
  have hterm2 : ‖⟪Q_big Du_H, WithLp.toLp 2 v⟫_ℂ‖ ≤ ‖D_K‖ := by
    calc ‖⟪Q_big Du_H, WithLp.toLp 2 v⟫_ℂ‖
        ≤ ‖Q_big Du_H‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
      _ ≤ (‖Q_big‖ * ‖Du_H‖) * ‖WithLp.toLp 2 v‖ :=
          mul_le_mul_of_nonneg_right (Q_big.le_opNorm _) (norm_nonneg _)
      _ ≤ (1 * ‖D_K‖) * 1 :=
          mul_le_mul (mul_le_mul hQ_norm hDu_norm (norm_nonneg _) zero_le_one)
            hv_vec_norm (norm_nonneg _) (mul_nonneg zero_le_one (ContinuousLinearMap.opNorm_nonneg D_K))
      _ = ‖D_K‖ := by ring
  rw [hpair_eq]
  have hle2 : ‖⟪diagOp n D_K q_u_K, WithLp.toLp 2 v_K⟫_ℂ - ⟪Q_big Du_H, WithLp.toLp 2 v⟫_ℂ‖ ≤
      2 * ‖D_K‖ := by
    calc ‖⟪diagOp n D_K q_u_K, WithLp.toLp 2 v_K⟫_ℂ - ⟪Q_big Du_H, WithLp.toLp 2 v⟫_ℂ‖
        ≤ ‖⟪diagOp n D_K q_u_K, WithLp.toLp 2 v_K⟫_ℂ‖ + ‖⟪Q_big Du_H, WithLp.toLp 2 v⟫_ℂ‖ :=
          norm_sub_le _ _
      _ ≤ ‖D_K‖ + ‖D_K‖ := add_le_add hterm1 hterm2
      _ = 2 * ‖D_K‖ := by ring
  linarith [hTZ_norm]

end Sec4

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_478297.main := by
  intro h1 h2 H _ _ _ A hA_bicomm _hA_hyp P hP
  rcases h2 with ⟨k, hk, h2⟩
  let S_alg : StarSubalgebra ℂ (H →L[ℂ] H) :=
    { carrier := {X : H →L[ℂ] H | X ∈ A ∧ X * P - P * X = 0}
      mul_mem' := fun {X Y} ⟨hXA, hXP⟩ ⟨hYA, hYP⟩ => by
        refine ⟨A.mul_mem hXA hYA, ?_⟩
        have h1 : X * P = P * X := sub_eq_zero.mp hXP
        have h2 : Y * P = P * Y := sub_eq_zero.mp hYP
        rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc, sub_self]
      one_mem' := ⟨A.one_mem, by simp⟩
      add_mem' := fun {X Y} ⟨hXA, hXP⟩ ⟨hYA, hYP⟩ => by
        refine ⟨A.add_mem hXA hYA, ?_⟩
        have h1 : X * P = P * X := sub_eq_zero.mp hXP
        have h2 : Y * P = P * Y := sub_eq_zero.mp hYP
        rw [add_mul, mul_add, h1, h2, sub_self]
      zero_mem' := ⟨A.zero_mem, by simp⟩
      algebraMap_mem' := fun c => ⟨A.algebraMap_mem c, by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]⟩
      star_mem' := fun {X} ⟨hXA, hXP⟩ => by
        refine ⟨star_mem hXA, ?_⟩
        have h1 : X * P = P * X := sub_eq_zero.mp hXP
        have h2 := congrArg star h1
        simp only [star_mul, hP.isSelfAdjoint.star_eq] at h2
        exact sub_eq_zero.mpr h2.symm }
  have hS_bicomm : Set.centralizer (Set.centralizer (S_alg : Set (H →L[ℂ] H))) = S_alg := by
    ext X
    constructor
    · intro hX
      have hXA : X ∈ (A : Set (H →L[ℂ] H)) := by
        rw [← hA_bicomm]
        intro Y hY
        apply hX
        intro Z hZ
        exact hY Z hZ.1
      have hXP : X * P - P * X = 0 := by
        have hPcent : P ∈ Set.centralizer (S_alg : Set (H →L[ℂ] H)) := by
          intro Z hZ
          exact sub_eq_zero.mp hZ.2
        exact sub_eq_zero.mpr (hX P hPcent).symm
      exact ⟨hXA, hXP⟩
    · intro hX Y hY
      exact (hY X hX).symm
  refine ⟨8 * k, by positivity, ?_⟩
  intro T
  by_contra hlt
  push Not at hlt
  set d := sInf ((fun X => ‖T - X‖) '' (S_alg : Set (H →L[ℂ] H)))
  set r := rankOneDefect (S_alg : Set (H →L[ℂ] H)) T
  have hlt' : 8 * k * r < d := hlt
  have hr_nn : 0 ≤ r := rankOneDefect_nonneg _ _
  set r' := (8 * k * r + d) / 2
  have hr'_pos : 0 < r' := by
    have : 0 ≤ 8 * k * r := mul_nonneg (by positivity) hr_nn
    dsimp only [r']; linarith [hlt']
  have hr'_gt : 8 * k * r < r' := by dsimp only [r']; linarith [hlt']
  have hr'_lt : r' < d := by dsimp only [r']; linarith [hlt']
  obtain ⟨n, u, v, hu, hv, hann, hT_gt⟩ :=
    exists_finite_rank_annihilator hS_bicomm T hr'_pos hr'_lt
  obtain ⟨Q_big, Q, hQ_norm, hQ_cent, hQ_entry, hT_comm⟩ :=
    exists_block_commutant_proj S_alg n u v hu hv hann
  have hbound := separable_descent_bound h1 hk h2 S_alg T u v hu hv Q_big Q
    hQ_norm hQ_cent hQ_entry (hT_comm T)
  linarith

end OMA.R_mo_478297_R1
