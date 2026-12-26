-- Credit: @GusEllerm
import OMAReductions.R_mo_396196_R1
import Mathlib

namespace OMA.P_mo_396196_R1_H3

open OMA.S_mo_396196 OMA.R_mo_396196_R1
open Filter Topology
open scoped BigOperators Matrix

/-- Inductive characterization of iterated Lie bracket words of length `d` in `X`. -/
private inductive IsBracketWord {n m : ℕ} (X : Fin m → (Fin n → ℝ) → Fin n → ℝ) :
    ℕ → ((Fin n → ℝ) → Fin n → ℝ) → Prop
  | gen (j : Fin m) : IsBracketWord X 1 (X j)
  | br {p q : ℕ} {U V : (Fin n → ℝ) → Fin n → ℝ} :
      IsBracketWord X p U → IsBracketWord X q V → IsBracketWord X (p + q) (bracket U V)

private lemma IsBracketWord.pos {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {d : ℕ} {Y : (Fin n → ℝ) → Fin n → ℝ} (h : IsBracketWord X d Y) : 0 < d := by
  induction h <;> omega

private lemma IsBracketWord.mem_closed {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {d : ℕ} {Y : (Fin n → ℝ) → Fin n → ℝ} (h : IsBracketWord X d Y)
    (S : ℕ → Set ((Fin n → ℝ) → Fin n → ℝ))
    (hgen : ∀ j, X j ∈ S 1)
    (hbr : ∀ p q U V, U ∈ S p → V ∈ S q → bracket U V ∈ S (p + q)) :
    Y ∈ S d := by
  induction h
  exacts [hgen _, hbr _ _ _ _ ‹_› ‹_›]

private lemma IsBracketWord.mem_lie {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {d : ℕ} {Y : (Fin n → ℝ) → Fin n → ℝ} (h : IsBracketWord X d Y) :
    Y ∈ lieAlgebra X :=
  Submodule.mem_sInf.2 fun L hL => h.mem_closed (fun _ => L) hL.1 fun _ _ U V hU hV => hL.2 U hU V hV

private lemma IsBracketWord.contDiff {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hX : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j))
    {d : ℕ} {Y : (Fin n → ℝ) → Fin n → ℝ} (h : IsBracketWord X d Y) :
    ContDiff ℝ (⊤ : ℕ∞) Y := by
  induction h with
  | gen j => exact hX j
  | br _ _ hU hV =>
    exact ((hV.fderiv_right (by simp)).clm_apply hU).sub ((hU.fderiv_right (by simp)).clm_apply hV)

private def dilationLM {n : ℕ} (α : Fin n → ℕ) (t : ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i => t ^ α i • ContinuousLinearMap.proj i

private lemma dilationLM_apply {n : ℕ} (α : Fin n → ℕ) (t : ℝ) :
    ⇑(dilationLM α t) = dilation α t := by
  ext x i
  simp [dilationLM, dilation]

private lemma homogeneous_gen {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ} {α : Fin n → ℕ}
    (hHom : Homogeneous X α) (j : Fin m) {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    t ^ 1 • X j (dilation α t x) = dilation α t (X j x) := by
  ext i
  have hcoord := hHom.2.2 t (fun y : Fin n → ℝ => y i) ht (contDiff_apply ℝ ℝ i) j x
  have hcomp : (fun y : Fin n → ℝ => y i) ∘ dilation α t =
      ⇑(t ^ α i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) := by
    ext y
    simp [dilation]
  rw [hcomp, ContinuousLinearMap.fderiv] at hcoord
  have hproj : fderiv ℝ (fun y : Fin n → ℝ => y i) (dilation α t x) =
      ContinuousLinearMap.proj (R := ℝ) i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).fderiv
  rw [hproj] at hcoord
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, pow_one, dilation] at hcoord ⊢
  exact hcoord.symm

private lemma homogeneous_bracket {n : ℕ} {α : Fin n → ℕ} {p q : ℕ}
    {U V : (Fin n → ℝ) → Fin n → ℝ}
    (hUdiff : Differentiable ℝ U) (hVdiff : Differentiable ℝ V)
    (hU : ∀ t : ℝ, 0 < t → ∀ x, t ^ p • U (dilation α t x) = dilation α t (U x))
    (hV : ∀ t : ℝ, 0 < t → ∀ x, t ^ q • V (dilation α t x) = dilation α t (V x)) :
    ∀ t : ℝ, 0 < t → ∀ x, t ^ (p + q) • bracket U V (dilation α t x) = dilation α t (bracket U V x) := by
  intro t ht x
  let D : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := dilationLM α t
  have hD : dilation α t = D := (dilationLM_apply α t).symm
  have hU := hU t ht
  have hV := hV t ht
  rw [hD] at hU hV ⊢
  have hUV : ∀ (p' q' : ℕ) (A B : (Fin n → ℝ) → Fin n → ℝ),
      Differentiable ℝ B →
      (∀ y, t ^ p' • A (D y) = D (A y)) →
      (∀ y, t ^ q' • B (D y) = D (B y)) →
      t ^ (p' + q') • fderiv ℝ B (D x) (A (D x)) = D (fderiv ℝ B x (A x)) := by
    intro p' q' A B hBdiff hA hB
    have hEq : (fun y => t ^ q' • B (D y)) = (fun y => D (B y)) := funext hB
    have h1 : HasFDerivAt (fun y => t ^ q' • B (D y))
        (t ^ q' • ((fderiv ℝ B (D x)).comp D)) x :=
      ((hBdiff (D x)).hasFDerivAt.comp x D.hasFDerivAt).const_smul (t ^ q')
    have h2 : HasFDerivAt (fun y => D (B y)) (D.comp (fderiv ℝ B x)) x :=
      D.hasFDerivAt.comp x (hBdiff x).hasFDerivAt
    rw [hEq] at h1
    have hfd := h1.unique h2
    have happ := congrArg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => L (A x)) hfd
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply] at happ
    rw [← hA x, map_smul, smul_smul, mul_comm (t ^ q') (t ^ p'), ← pow_add] at happ
    exact happ
  have h1 := hUV p q U V hVdiff hU hV
  have h2 := hUV q p V U hUdiff hV hU
  rw [add_comm q p] at h2
  simp only [bracket, smul_sub, D.map_sub, h1, h2]

private lemma IsBracketWord.homogeneous {n m : ℕ} {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    {α : Fin n → ℕ} (hX : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) (hHom : Homogeneous X α)
    {d : ℕ} {Y : (Fin n → ℝ) → Fin n → ℝ} (h : IsBracketWord X d Y) :
    ∀ t : ℝ, 0 < t → ∀ x, t ^ d • Y (dilation α t x) = dilation α t (Y x) := by
  induction h with
  | gen j => exact fun t ht x => homogeneous_gen hHom j ht x
  | br hU hV ihU ihV =>
    exact homogeneous_bracket ((hU.contDiff hX).differentiable (by simp))
      ((hV.contDiff hX).differentiable (by simp)) ihU ihV

private lemma bracket_zero_left {n : ℕ} (Z : (Fin n → ℝ) → Fin n → ℝ) :
    bracket (0 : (Fin n → ℝ) → Fin n → ℝ) Z = 0 := by
  ext x i
  simp [bracket]

private lemma bracket_add_left {n : ℕ} {Y₁ Y₂ Z : (Fin n → ℝ) → Fin n → ℝ}
    (h₁ : Differentiable ℝ Y₁) (h₂ : Differentiable ℝ Y₂) :
    bracket (Y₁ + Y₂) Z = bracket Y₁ Z + bracket Y₂ Z := by
  ext x i
  simp only [bracket, Pi.add_apply, map_add, fderiv_add (h₁ x) (h₂ x), Pi.sub_apply, add_apply]
  ring

private lemma bracket_smul_left {n : ℕ} (a : ℝ) {Y Z : (Fin n → ℝ) → Fin n → ℝ}
    (hY : Differentiable ℝ Y) :
    bracket (a • Y) Z = a • bracket Y Z := by
  ext x i
  simp only [bracket, Pi.smul_apply, map_smul, fderiv_const_smul (hY x),
    FunLike.coe_smul, Pi.sub_apply, smul_eq_mul]
  ring

private lemma lieAlgebra_le_span {n m : ℕ}
    {X : Fin m → (Fin n → ℝ) → Fin n → ℝ}
    (hX : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (X j)) :
    lieAlgebra X ≤ Submodule.span ℝ {W | ∃ d, IsBracketWord X d W} := by
  set L := Submodule.span ℝ {W | ∃ d, IsBracketWord X d W}
  have hDiff : ∀ Y ∈ L, Differentiable ℝ Y := fun Y hY =>
    Submodule.span_induction (fun W ⟨_, hW⟩ => (hW.contDiff hX).differentiable (by simp))
      (differentiable_const 0) (fun _ _ _ _ hU hV => hU.add hV) (fun a _ _ hU => hU.const_smul a) hY
  -- left linearity of the bracket on `L`
  have hA : ∀ Z, (∀ W ∈ {W | ∃ d, IsBracketWord X d W}, bracket W Z ∈ L) →
      ∀ Y ∈ L, bracket Y Z ∈ L := by
    intro Z hZ Y hY
    refine Submodule.span_induction (p := fun Y _ => bracket Y Z ∈ L) hZ ?_ ?_ ?_ hY
    · rw [bracket_zero_left]; exact L.zero_mem
    · intro Y₁ Y₂ hY₁ hY₂ ih₁ ih₂
      rw [bracket_add_left (hDiff Y₁ hY₁) (hDiff Y₂ hY₂)]
      exact L.add_mem ih₁ ih₂
    · intro a Y' hY' ih
      rw [bracket_smul_left a (hDiff Y' hY')]
      exact L.smul_mem a ih
  rw [lieAlgebra]
  refine sInf_le ⟨fun j => Submodule.subset_span ⟨1, .gen j⟩, fun Y hY Z hZ => hA Z ?_ Y hY⟩
  -- right linearity through antisymmetry
  rintro W ⟨_, hW⟩
  rw [show bracket W Z = -bracket Z W by ext; simp [bracket]]
  exact L.neg_mem (hA W (fun U ⟨_, hU⟩ => Submodule.subset_span ⟨_, hU.br hW⟩) Z hZ)

private def frameMat {n : ℕ} (Y : Fin n → (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i r => Y r x i

private lemma det_frameMat_dilation {n : ℕ} {α : Fin n → ℕ}
    {Y : Fin n → (Fin n → ℝ) → Fin n → ℝ} {d : Fin n → ℕ}
    (hHom : ∀ r (t : ℝ), 0 < t → ∀ x, t ^ (d r) • Y r (dilation α t x) = dilation α t (Y r x))
    {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    t ^ (∑ r, d r) * (frameMat Y (dilation α t x)).det =
      t ^ (∑ i, α i) * (frameMat Y x).det := by
  have hMat : frameMat Y (dilation α t x) * Matrix.diagonal (fun r => t ^ d r) =
      Matrix.diagonal (fun i => t ^ α i) * frameMat Y x := by
    ext i r
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, frameMat, Matrix.of_apply]
    have h := congrFun (hHom r t ht x) i
    simp only [Pi.smul_apply, smul_eq_mul, dilation] at h
    linarith
  have hDet := congrArg Matrix.det hMat
  rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, mul_comm (frameMat Y _).det] at hDet


private lemma tendsto_dilation_zero {n : ℕ} {α : Fin n → ℕ} (hα : ∀ i, 1 ≤ α i) (x : Fin n → ℝ) :
    Tendsto (fun t : ℝ => dilation α t x) (𝓝[>] 0) (𝓝 0) :=
  tendsto_pi_nhds.2 fun i => tendsto_nhdsWithin_of_tendsto_nhds (by
    simpa [dilation, zero_pow (Nat.one_le_iff_ne_zero.1 (hα i))] using
      ((continuous_pow (α i)).tendsto (0 : ℝ)).mul_const (x i))

private lemma continuous_det_frameMat {n : ℕ} {Y : Fin n → (Fin n → ℝ) → Fin n → ℝ}
    (hY : ∀ r, Continuous (Y r)) : Continuous (fun x => (frameMat Y x).det) :=
  Continuous.matrix_det (continuous_pi fun i => continuous_pi fun r => (continuous_apply i).comp (hY r))

private lemma det_frameMat_ne_zero_iff {n : ℕ} {Y : Fin n → (Fin n → ℝ) → Fin n → ℝ}
    (x : Fin n → ℝ) :
    (frameMat Y x).det ≠ 0 ↔ LinearIndependent ℝ (fun r => Y r x) := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_cols_iff_isUnit]
  rfl

private theorem h3_proof : OMA.R_mo_396196_R1.H3 := by
  intro n m X α hn _ hX hHom hRank hDim
  by_contra hContra
  have hα_pos : ∀ i, 1 ≤ α i := fun i =>
    (hHom.2.1 ⟨0, hn⟩ rfl).ge.trans (hHom.1 (Fin.mk_le_mk.2 (Nat.zero_le _)))
  let ev0 : ((Fin n → ℝ) → Fin n → ℝ) →ₗ[ℝ] _ := LinearMap.proj 0
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
    exists_linearIndependent ℝ (ev0 '' {W | ∃ d, IsBracketWord X d W})
  let e := ((Module.Basis.mk hs_li (by
    rw [Subtype.range_coe, hs_span, ← Submodule.map_span]
    exact hRank.ge.trans (Submodule.span_le.2 (Set.image_mono
      (SetLike.coe_subset_coe.2 (lieAlgebra_le_span hX)))))).indexEquiv (Pi.basisFun ℝ (Fin n))).symm
  choose Z hZw hZ0 using fun r => hs_sub (e r).2
  choose dZ hZword using hZw
  have hZli0 : LinearIndependent ℝ (fun r => Z r 0) := by
    rw [show (fun r => Z r 0) = _ from funext hZ0]
    exact hs_li.comp e e.injective
  -- A bracket-word frame has constant determinant: if its degrees sum below `∑ α` it vanishes
  -- by `hContra`, otherwise scaling `t → 0⁺` along the dilations makes it constant.
  have hFrame : ∀ (Y : Fin n → (Fin n → ℝ) → Fin n → ℝ) (dY : Fin n → ℕ),
      (∀ k, IsBracketWord X (dY k) (Y k)) → ∀ x, (frameMat Y x).det = (frameMat Y 0).det := by
    intro Y dY hY x
    rcases Nat.lt_or_ge (∑ k, dY k) (∑ i, α i) with h | h
    · have h0 : ∀ y, (frameMat Y y).det = 0 := fun y => by
        by_contra hne
        exact hContra ⟨y, Y, dY, fun k => (hY k).pos, fun S h1 h2 k => (hY k).mem_closed S h1 h2,
          (det_frameMat_ne_zero_iff y).1 hne, h⟩
      rw [h0, h0]
    obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le h
    have hlim : ∀ y, 0 ^ q * (frameMat Y 0).det = (frameMat Y y).det := fun y =>
      tendsto_nhds_unique ((((continuous_pow q).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).mul
        ((continuous_det_frameMat fun k => ((hY k).contDiff hX).continuous).continuousAt.tendsto.comp
          (tendsto_dilation_zero hα_pos y)))
        (tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => by
          have h := det_frameMat_dilation (fun k => (hY k).homogeneous hX hHom) ht y
          rw [hq, pow_add, mul_assoc] at h
          exact (mul_left_cancel₀ (pow_pos ht _).ne' h).symm))
    exact (hlim x).symm.trans (hlim 0)
  -- Cramer's rule with the constant determinants: every bracket word lies in `span Z`
  have hWordInSpan : ∀ d W, IsBracketWord X d W → W ∈ Submodule.span ℝ (Set.range Z) := by
    intro d W hW
    refine (Submodule.smul_mem_iff _ ((det_frameMat_ne_zero_iff 0).2 hZli0)).1
      ((Submodule.mem_span_range_iff_exists_fun ℝ).2
        ⟨fun r => (frameMat (Function.update Z r W) 0).det, funext fun x => funext fun i => ?_⟩)
    have h := Matrix.mulVec_cramer (frameMat Z x) (W x)
    have hc : (frameMat Z x).cramer (W x) = fun r => (frameMat (Function.update Z r W) 0).det := by
      ext r
      rw [Matrix.cramer_apply, ← hFrame (Function.update Z r W) (Function.update dZ r d)
        (fun k => by by_cases h : k = r <;> simp [h, hW, hZword]) x]
      congr 1
      ext j k
      by_cases h : k = r <;> simp [frameMat, h]
    rw [hc, hFrame Z dZ hZword x] at h
    simpa [Matrix.mulVec, dotProduct, frameMat, Finset.sum_apply, mul_comm] using congrFun h i
  have hLieEq : lieAlgebra X = Submodule.span ℝ (Set.range Z) :=
    le_antisymm ((lieAlgebra_le_span hX).trans (Submodule.span_le.2 fun W ⟨d, hW⟩ => hWordInSpan d W hW))
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun r => (hZword r).mem_lie))
  exact hDim (by
    rw [hLieEq, finrank_span_eq_card (LinearIndependent.of_comp (v := Z) ev0 hZli0), Fintype.card_fin])

end OMA.P_mo_396196_R1_H3

theorem OMA.solution : OMA.R_mo_396196_R1.H3 :=
  OMA.P_mo_396196_R1_H3.h3_proof
