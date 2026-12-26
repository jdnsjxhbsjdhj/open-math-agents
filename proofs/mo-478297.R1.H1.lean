import OMAReductions.R_mo_478297_R1
import Mathlib

/-!
Proof of `OMA.R_mo_478297_R1.H1` (Kaplansky derivation-norm preservation on `Type`):
for every complex Hilbert space `K : Type`, every unital star-subalgebra `M` of bounded
operators on `K`, every `T : K →L[ℂ] K`, and every pair of unit vectors `ξ, η` annihilating
the commutant `M'`, we prove

  `‖⟪T ξ, η⟫_ℂ‖ ≤ sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖}`.

Method:
1. Let `Q` be the orthogonal projection onto `closure (M' ξ)`. Then `Q ∈ M''`, `Q ξ = ξ`,
   `Q η = 0`, and `⟪(T * Q - Q * T) ξ, η⟫_ℂ = ⟪T ξ, η⟫_ℂ`.
2. By the von Neumann bicommutant theorem (orthogonal projection on `PiLp 2 (Fin m → K)`),
   `M` is strongly dense in `M''`.
3. By real Hahn-Banach separation applied to the `2m`-tuple `(v, w)`, the self-adjoint part
   `M_sa` is strongly dense at `Q`.
4. Using Kaplansky's rational Cayley function `f(t) = 2t / (1 + t^2)` via continuous functional
   calculus (`cfc_mem` into `M.topologicalClosure`), every self-adjoint `X ∈ M` produces a
   contraction `Y = cfc f X ∈ closure M` satisfying the exact projection identity
   `Y - Q = 2 * R * (X - Q) * (1 - (1/2) * Q) - Y * (X - Q) * ((1/2) * Q)` with `‖R‖ ≤ 1`,
   giving strong approximation of `Q` by contractions `Y₀ ∈ M`.
-/

-- Credit: @bigdegenenergy

open OMA.R_mo_478297_R1
open scoped InnerProductSpace ComplexOrder
open Complex ContinuousLinearMap

namespace OMA.P_mo_478297_R1_H1

noncomputable section

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private def diagOp (n : ℕ) (X : K →L[ℂ] K) :
    PiLp 2 (fun _ : Fin n => K) →L[ℂ] PiLp 2 (fun _ : Fin n => K) :=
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

private lemma diagOp_mul (n : ℕ) (X Y : K →L[ℂ] K) :
    diagOp n (X * Y) = diagOp n X * diagOp n Y := by
  ext w i; rfl

private lemma diagOp_one (n : ℕ) : diagOp n (1 : K →L[ℂ] K) = 1 := by
  ext w i; rfl

private lemma diagOp_adjoint (n : ℕ) (X : K →L[ℂ] K) :
    ContinuousLinearMap.adjoint (diagOp n X) = diagOp n (ContinuousLinearMap.adjoint X) := by
  apply ContinuousLinearMap.ext
  intro w₁
  apply ext_inner_right ℂ
  intro w₂
  rw [adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  exact (adjoint_inner_left X (w₂ i) (w₁ i)).symm

private lemma isSelfAdjoint_starProjection_sub {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (L : Submodule ℂ E) [L.HasOrthogonalProjection] :
    IsSelfAdjoint L.starProjection := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  exact Submodule.inner_starProjection_left_eq_right L x y

private lemma von_neumann_sot_dense
    (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {Q : K →L[ℂ] K} (hQ : Q ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))))
    {m : ℕ} (v : Fin m → K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Z ∈ M, ∀ i : Fin m, ‖Z (v i) - Q (v i)‖ < δ := by
  set v_vec : PiLp 2 (fun _ : Fin m => K) := WithLp.toLp 2 v
  let L_gen : Set (PiLp 2 (fun _ : Fin m => K)) := {w | ∃ X ∈ M, w = diagOp m X v_vec}
  let L_sub : Submodule ℂ (PiLp 2 (fun _ : Fin m => K)) := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let P_L : PiLp 2 (fun _ : Fin m => K) →L[ℂ] PiLp 2 (fun _ : Fin m => K) := L_sub.starProjection
  have hL_inv : ∀ X ∈ M, ∀ z ∈ L_sub, diagOp m X z ∈ L_sub := by
    intro X hX z hz
    have hpre : (Submodule.span ℂ L_gen : Set _) ⊆ (diagOp m X) ⁻¹' (L_sub : Set _) := by
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
        (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
      rintro _ ⟨Y, hY, rfl⟩
      show diagOp m X (diagOp m Y v_vec) ∈ L_sub
      have hmul : diagOp m X (diagOp m Y v_vec) = diagOp m (X * Y) v_vec := by
        rw [diagOp_mul]; rfl
      rw [hmul]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨X * Y, M.mul_mem hX hY, rfl⟩)
    have hcl : IsClosed ((diagOp m X) ⁻¹' (L_sub : Set _)) :=
      (Submodule.isClosed_topologicalClosure _).preimage (diagOp m X).continuous
    have := closure_mono hpre hz
    rwa [hcl.closure_eq] at this
  have hP_comm : ∀ X ∈ M, Commute P_L (diagOp m X) := by
    intro X hX
    have hL_orth_inv : ∀ z ∈ L_subᗮ, diagOp m X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : diagOp m (star X) w ∈ L_sub := hL_inv (star X) (star_mem hX) w hw
      have hadj : ContinuousLinearMap.adjoint (diagOp m X) w = diagOp m (star X) w := by
        rw [diagOp_adjoint]; rfl
      calc ⟪w, diagOp m X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint (diagOp m X) w, z⟫_ℂ :=
            (adjoint_inner_left _ _ _).symm
        _ = ⟪diagOp m (star X) w, z⟫_ℂ := by rw [hadj]
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := P_L w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : P_L (diagOp m X q) = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hPq0 : P_L q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hPp : P_L p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hPXp : P_L (diagOp m X p) = diagOp m X p := Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change P_L (diagOp m X w) = diagOp m X (P_L w)
    rw [hw, map_add, map_add, map_add, hPXp, hXq0, add_zero, hPp, hPq0, add_zero]
  let incl : Fin m → (K →L[ℂ] PiLp 2 (fun _ : Fin m => K)) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)
        map_add' := fun x y => by
          ext i; simp only [PiLp.add_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
        map_smul' := fun c x => by
          ext i; simp only [PiLp.smul_apply, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp }
      1
      (fun x => by
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have h1 : 0 ≤ ‖WithLp.toLp 2 (Pi.single (M := fun _ => K) j x)‖ := norm_nonneg _
        have h2 : 0 ≤ ‖x‖ := norm_nonneg x
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        nlinarith)
  let proj : Fin m → (PiLp 2 (fun _ : Fin m => K) →L[ℂ] K) := fun i =>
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
        have h1 : 0 ≤ ‖w i‖ := norm_nonneg _
        have h2 : 0 ≤ ‖w‖ := norm_nonneg w
        change ‖w i‖ ≤ ‖w‖
        nlinarith)
  let P_ij : Fin m → Fin m → (K →L[ℂ] K) := fun i j => (proj i).comp (P_L.comp (incl j))
  have hP_ij_cent : ∀ i j, P_ij i j ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
    intro i j X hX
    ext x
    have h1 : diagOp m X (incl j x) = incl j (X x) := by
      ext k; simp only [diagOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
        incl, PiLp.toLp_apply, Pi.single_apply]; split_ifs <;> simp
    have h2 : proj i (diagOp m X (P_L (incl j x))) = X (proj i (P_L (incl j x))) := rfl
    have hcomm := congrArg (fun f : PiLp 2 (fun _ : Fin m => K) →L[ℂ] PiLp 2 (fun _ : Fin m => K) =>
      f (incl j x)) (hP_comm X hX).eq
    change X (proj i (P_L (incl j x))) = proj i (P_L (incl j (X x)))
    rw [← h2, ← h1]
    exact congrArg (proj i) hcomm.symm
  have hP_entry : ∀ w i, P_L w i = ∑ j : Fin m, P_ij i j (w j) := by
    intro w i
    have hw_sum : w = ∑ j : Fin m, incl j (w j) := by
      ext k
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
      · simp [incl]
      · intro j _ hjk
        change (WithLp.toLp 2 (Pi.single (M := fun _ => K) j (w j))).ofLp k = 0
        simp [Pi.single_eq_of_ne (Ne.symm hjk)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    conv_lhs => rw [hw_sum, map_sum]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have hPQ_comm : P_L (diagOp m Q v_vec) = diagOp m Q (P_L v_vec) := by
    ext i
    rw [hP_entry (diagOp m Q v_vec) i]
    change ∑ j : Fin m, P_ij i j (Q (v j)) = Q (P_L v_vec i)
    rw [hP_entry v_vec i, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hcomm := hQ (P_ij i j) (hP_ij_cent i j)
    exact congrArg (fun f : K →L[ℂ] K => f (v j)) hcomm
  have hv_mem : v_vec ∈ L_sub :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, M.one_mem, by simp [diagOp_one]⟩)
  have hQv_mem : diagOp m Q v_vec ∈ L_sub := by
    rw [← Submodule.starProjection_eq_self_iff]
    rw [hPQ_comm, Submodule.starProjection_eq_self_iff.mpr hv_mem]
  -- Since diagOp m Q v_vec ∈ closure (span L_gen) and span L_gen = L_gen
  have hspan_eq : (Submodule.span ℂ L_gen : Set (PiLp 2 (fun _ : Fin m => K))) = L_gen := by
    apply le_antisymm
    · intro w hw
      refine Submodule.span_induction (fun z hz => hz) ⟨0, M.zero_mem, by ext i; simp [diagOp]⟩ ?_ ?_ hw
      · rintro _ _ _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩
        exact ⟨X + Y, M.add_mem hX hY, by ext i; simp [diagOp]⟩
      · rintro c _ _ ⟨X, hX, rfl⟩
        exact ⟨c • X, M.smul_mem hX c, by ext i; simp [diagOp]⟩
    · exact Submodule.subset_span
  have hQv_cl : diagOp m Q v_vec ∈ closure L_gen := by
    change diagOp m Q v_vec ∈ closure (Submodule.span ℂ L_gen : Set _) at hQv_mem
    rwa [hspan_eq] at hQv_mem
  rw [Metric.mem_closure_iff] at hQv_cl
  obtain ⟨_, ⟨Z, hZ, rfl⟩, hdist⟩ := hQv_cl δ hδ
  refine ⟨Z, hZ, fun i => ?_⟩
  have hle : ‖Z (v i) - Q (v i)‖ ≤ dist (diagOp m Q v_vec) (diagOp m Z v_vec) := by
    rw [dist_comm, dist_eq_norm]
    have hsq : ‖Z (v i) - Q (v i)‖ ^ 2 ≤ ‖diagOp m Z v_vec - diagOp m Q v_vec‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun k => ‖(diagOp m Z v_vec - diagOp m Q v_vec) k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : 0 ≤ ‖Z (v i) - Q (v i)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖diagOp m Z v_vec - diagOp m Q v_vec‖ := norm_nonneg _
    nlinarith
  exact lt_of_le_of_lt hle hdist

private lemma selfAdjoint_sot_dense
    (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {Q : K →L[ℂ] K} (hQ : Q ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))))
    (hQsa : IsSelfAdjoint Q)
    {m : ℕ} (v : Fin m → K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X ∈ M, IsSelfAdjoint X ∧ ∀ i : Fin m, ‖X (v i) - Q (v i)‖ < δ := by
  set v_vec : PiLp 2 (fun _ : Fin m => K) := WithLp.toLp 2 v
  let L_sa : Set (PiLp 2 (fun _ : Fin m => K)) :=
    {w | ∃ X ∈ M, IsSelfAdjoint X ∧ w = diagOp m X v_vec}
  have hL_conv : Convex ℝ (closure L_sa) := by
    have hc : Convex ℝ L_sa := by
      rintro _ ⟨X, hX, hXsa, rfl⟩ _ ⟨Y, hY, hYsa, rfl⟩ a b _ _ _
      refine ⟨(a : ℂ) • X + (b : ℂ) • Y, M.add_mem (M.smul_mem hX _) (M.smul_mem hY _), ?_, ?_⟩
      · change star ((a : ℂ) • X + (b : ℂ) • Y) = (a : ℂ) • X + (b : ℂ) • Y
        rw [star_add, star_smul, star_smul, hXsa.star_eq, hYsa.star_eq]; simp
      · ext i; simp [diagOp, Complex.real_smul]
    exact hc.closure
  have hQv_mem : diagOp m Q v_vec ∈ closure L_sa := by
    by_contra hnot
    obtain ⟨f, u, hfu, hfQ⟩ :=
      geometric_hahn_banach_closed_point hL_conv isClosed_closure hnot
    have hf0 : ∀ z ∈ L_sa, f z = 0 := by
      intro z hz
      by_contra hfz
      have hscale : ∀ t : ℝ, t • z ∈ L_sa := by
        intro t
        rcases hz with ⟨X, hX, hXsa, rfl⟩
        refine ⟨(t : ℂ) • X, M.smul_mem hX _, ?_, by ext i; simp [diagOp, Complex.real_smul]⟩
        change star ((t : ℂ) • X) = (t : ℂ) • X
        rw [star_smul, hXsa.star_eq]; simp
      set t : ℝ := (u + 1) / f z
      have h1 := hfu (t • z) (subset_closure (hscale t))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hfz] at h1
      linarith
    have h0_mem : (0 : PiLp 2 (fun _ : Fin m => K)) ∈ L_sa :=
      ⟨0, M.zero_mem, IsSelfAdjoint.zero _, by ext i; simp [diagOp]⟩
    have hu_pos : 0 < u := by have := hfu 0 (subset_closure h0_mem); rwa [map_zero] at this
    have hfQ_pos : 0 < f (diagOp m Q v_vec) := lt_trans hu_pos hfQ
    -- Represent real functional f as z ↦ re ⟪w, z⟫_ℂ
    let fC : StrongDual ℂ (PiLp 2 (fun _ : Fin m => K)) :=
      LinearMap.mkContinuous
        { toFun := fun z => ((f z : ℝ) : ℂ) - Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)
          map_add' := fun z₁ z₂ => by simp [map_add]; ring
          map_smul' := fun c z => by
            have hI : Complex.I • (Complex.I • z) = -z := by
              rw [smul_smul, Complex.I_mul_I, neg_one_smul]
            have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := (Complex.re_add_im c).symm
            have hreal : ∀ (r : ℝ) (x : PiLp 2 (fun _ : Fin m => K)), (r : ℂ) • x = r • x :=
              fun r x => by rw [← Complex.coe_algebraMap, algebraMap_smul]
            have hcz : c • z = c.re • z + c.im • (Complex.I • z) := by
              conv_lhs => rw [hc]
              rw [add_smul, mul_smul, hreal, hreal]
            have hIcz : Complex.I • (c • z) = c.re • (Complex.I • z) - c.im • z := by
              rw [hcz, smul_add, smul_comm Complex.I c.re, smul_comm Complex.I c.im, hI, smul_neg,
                sub_eq_add_neg]
            change ((f (c • z) : ℝ) : ℂ) - Complex.I * ((f (Complex.I • (c • z)) : ℝ) : ℂ) =
              c * (((f z : ℝ) : ℂ) - Complex.I * ((f (Complex.I • z) : ℝ) : ℂ))
            rw [hIcz, hcz, map_add, map_sub,
              f.map_smul c.re z, f.map_smul c.im (Complex.I • z),
              f.map_smul c.re (Complex.I • z), f.map_smul c.im z]
            simp only [smul_eq_mul]
            apply Complex.ext <;> simp <;> ring }
        (2 * ‖f‖)
        (fun z => by
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          have h1 : ‖((f z : ℝ) : ℂ)‖ ≤ ‖f‖ * ‖z‖ := by
            simpa using f.le_opNorm z
          have h2 : ‖Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)‖ ≤ ‖f‖ * ‖z‖ := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
            have := f.le_opNorm (Complex.I • z)
            simpa [norm_smul] using this
          calc ‖((f z : ℝ) : ℂ) - Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)‖
              ≤ ‖((f z : ℝ) : ℂ)‖ + ‖Complex.I * ((f (Complex.I • z) : ℝ) : ℂ)‖ := norm_sub_le _ _
            _ ≤ ‖f‖ * ‖z‖ + ‖f‖ * ‖z‖ := add_le_add h1 h2
            _ = 2 * ‖f‖ * ‖z‖ := by ring)
    set w : PiLp 2 (fun _ : Fin m => K) := (InnerProductSpace.toDual ℂ _).symm fC
    have hf_re : ∀ z, f z = (⟪w, z⟫_ℂ).re := by
      intro z
      have h1 : ⟪w, z⟫_ℂ = fC z := InnerProductSpace.toDual_symm_apply
      rw [h1]
      simp [fC]
    -- For every Z ∈ M, re ∑ i, (⟪w i, Z (v i)⟫ + ⟪Z (w i), v i⟫) = 0
    have hZ_zero : ∀ Z ∈ M,
        (∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ)).re = 0 := by
      intro Z hZ
      have hZsa : IsSelfAdjoint (Z + star Z) := by
        change star (Z + star Z) = Z + star Z
        rw [star_add, star_star, add_comm]
      have hZstar : star Z ∈ M := star_mem (s := M) hZ
      have h0 := hf0 (diagOp m (Z + star Z) v_vec) ⟨Z + star Z, M.add_mem hZ hZstar, hZsa, rfl⟩
      rw [hf_re, PiLp.inner_apply] at h0
      have hsum : ∑ i : Fin m, ⟪w i, (Z + star Z) (v i)⟫_ℂ =
          ∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ) := by
        apply Finset.sum_congr rfl; intro i _
        rw [add_apply, inner_add_right]
        congr 1
        exact adjoint_inner_right Z (w i) (v i)
      rw [← hsum]; exact h0
    -- Apply von_neumann_sot_dense to the 2m-tuple (v, w)
    let vw : Fin (m + m) → K := fun j =>
      if hj : j.val < m then v ⟨j.val, hj⟩ else w ⟨j.val - m, by omega⟩
    have hQ_zero : (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re = 0 := by
      by_contra hne
      set ε : ℝ := |(∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re|
      have hε : 0 < ε := abs_pos.mpr hne
      set M_norm : ℝ := 1 + ∑ i : Fin m, (‖w i‖ + ‖v i‖)
      have hMn : 0 < M_norm := by
        have : 0 ≤ ∑ i : Fin m, (‖w i‖ + ‖v i‖) :=
          Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith
      obtain ⟨Z, hZ, hZapprox⟩ := von_neumann_sot_dense M hQ vw (div_pos hε hMn)
      have hZv : ∀ i : Fin m, ‖Z (v i) - Q (v i)‖ < ε / M_norm := fun i => by
        have := hZapprox ⟨i.val, by omega⟩
        simpa [vw, i.isLt] using this
      have hZw : ∀ i : Fin m, ‖Z (w i) - Q (w i)‖ < ε / M_norm := fun i => by
        have := hZapprox ⟨m + i.val, by omega⟩
        have hnotlt : ¬ (m + i.val < m) := by omega
        simpa [vw, hnotlt] using this
      have hdiff : |(∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ)).re -
          (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re| < ε := by
        have hsub : (∑ i : Fin m, (⟪w i, Z (v i)⟫_ℂ + ⟪Z (w i), v i⟫_ℂ)) -
            (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)) =
            ∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro i _
          rw [inner_sub_right, inner_sub_left]; ring
        rw [← Complex.sub_re, hsub]
        have hle1 : |(∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ)).re| ≤
            ‖∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ)‖ :=
          Complex.abs_re_le_norm _
        have hle2 : ‖∑ i : Fin m, (⟪w i, Z (v i) - Q (v i)⟫_ℂ + ⟪Z (w i) - Q (w i), v i⟫_ℂ)‖ ≤
            (∑ i : Fin m, (‖w i‖ + ‖v i‖)) * (ε / M_norm) := by
          rw [Finset.sum_mul]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          have ha : ‖⟪w i, Z (v i) - Q (v i)⟫_ℂ‖ ≤ ‖w i‖ * (ε / M_norm) :=
            (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hZv i).le (norm_nonneg _))
          have hb : ‖⟪Z (w i) - Q (w i), v i⟫_ℂ‖ ≤ ‖v i‖ * (ε / M_norm) := by
            have := (norm_inner_le_norm (𝕜 := ℂ) (Z (w i) - Q (w i)) (v i)).trans
              (mul_le_mul_of_nonneg_right (hZw i).le (norm_nonneg _))
            linarith
          exact (norm_add_le _ _).trans (by linarith)
        have hlt3 : (∑ i : Fin m, (‖w i‖ + ‖v i‖)) * (ε / M_norm) < ε := by
          rw [mul_div_assoc', div_lt_iff₀ hMn]
          have : ∑ i : Fin m, (‖w i‖ + ‖v i‖) < M_norm := by dsimp only [M_norm]; linarith
          nlinarith
        linarith
      rw [hZ_zero Z hZ, zero_sub, abs_neg] at hdiff
      exact lt_irrefl ε hdiff
    have hQ_double : (∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ)).re =
        2 * f (diagOp m Q v_vec) := by
      rw [hf_re, PiLp.inner_apply]
      have hsum : ∑ i : Fin m, (⟪w i, Q (v i)⟫_ℂ + ⟪Q (w i), v i⟫_ℂ) =
          (2 : ℂ) * ∑ i : Fin m, ⟪w i, Q (v i)⟫_ℂ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        have hsym : ⟪Q (w i), v i⟫_ℂ = ⟪w i, Q (v i)⟫_ℂ := by
          have hsa : ContinuousLinearMap.adjoint Q = Q := hQsa
          rw [← adjoint_inner_right, hsa]
        rw [hsym]; ring
      rw [hsum]
      change (((2 : ℝ) : ℂ) * ∑ i : Fin m, ⟪w i, Q (v i)⟫_ℂ).re = _
      rw [Complex.re_ofReal_mul]
      rfl
    linarith
  rw [Metric.mem_closure_iff] at hQv_mem
  obtain ⟨_, ⟨X, hX, hXsa, rfl⟩, hdist⟩ := hQv_mem δ hδ
  refine ⟨X, hX, hXsa, fun i => ?_⟩
  have hle : ‖X (v i) - Q (v i)‖ ≤ dist (diagOp m Q v_vec) (diagOp m X v_vec) := by
    rw [dist_comm, dist_eq_norm]
    have hsq : ‖X (v i) - Q (v i)‖ ^ 2 ≤ ‖diagOp m X v_vec - diagOp m Q v_vec‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (f := fun k => ‖(diagOp m X v_vec - diagOp m Q v_vec) k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have h1 : 0 ≤ ‖X (v i) - Q (v i)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖diagOp m X v_vec - diagOp m Q v_vec‖ := norm_nonneg _
    nlinarith
  exact lt_of_le_of_lt hle hdist

private lemma kaplansky_proj_approx
    (M : StarSubalgebra ℂ (K →L[ℂ] K))
    {Q : K →L[ℂ] K} (hQ : Q ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))))
    (hQproj : IsStarProjection Q)
    (v₁ v₂ : K) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ ‖(Y - Q) v₁‖ < ε ∧ ‖(Y - Q) v₂‖ < ε := by
  set M_vec : ℝ := 1 + ‖v₁‖ + ‖v₂‖
  have hMv : 0 < M_vec := by linarith [norm_nonneg v₁, norm_nonneg v₂]
  set δ : ℝ := ε / 8
  have hδ : 0 < δ := by positivity
  -- Vectors to approximate: v₁ - (1/2) Q v₁, (1/2) Q v₁, v₂ - (1/2) Q v₂, (1/2) Q v₂
  let vecs : Fin 4 → K := ![v₁ - ((2 : ℝ)⁻¹ : ℂ) • Q v₁, ((2 : ℝ)⁻¹ : ℂ) • Q v₁,
    v₂ - ((2 : ℝ)⁻¹ : ℂ) • Q v₂, ((2 : ℝ)⁻¹ : ℂ) • Q v₂]
  obtain ⟨X, hXM, hXsa, hXapprox⟩ := selfAdjoint_sot_dense M hQ hQproj.isSelfAdjoint vecs hδ
  -- Kaplansky rational Cayley transform Y = cfc (2t / (1 + t^2)) X ∈ M.topologicalClosure
  let fY : ℝ → ℝ := fun t => 2 * t / (1 + t ^ 2)
  let fR : ℝ → ℝ := fun t => 1 / (1 + t ^ 2)
  have hfY_cont : Continuous fY :=
    (continuous_const.mul continuous_id).div (continuous_const.add (continuous_pow 2))
      (fun t => by positivity)
  have hfR_cont : Continuous fR :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
  let Y : K →L[ℂ] K := cfc fY X
  let R : K →L[ℂ] K := cfc fR X
  have hY_norm : ‖Y‖ ≤ 1 := by
    apply norm_cfc_le zero_le_one
    intro t _
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 1 + t ^ 2), div_le_one (by positivity)]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsq : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
    nlinarith [sq_abs t]
  have hR_norm : ‖R‖ ≤ 1 := by
    apply norm_cfc_le zero_le_one
    intro t _
    rw [Real.norm_eq_abs, abs_div, abs_one, abs_of_pos (by positivity : 0 < 1 + t ^ 2),
      div_le_one (by positivity)]
    nlinarith [sq_nonneg t]
  have hR_inv : R * (1 + X * X) = 1 := by
    have h1 : 1 + X * X = cfc (fun t : ℝ => 1 + t ^ 2) X := by
      have hcont : Continuous (fun t : ℝ => t ^ 2) := continuous_pow 2
      rw [cfc_add (f := fun _ => (1 : ℝ)) (g := fun t => t ^ 2) (a := X)
        continuousOn_const hcont.continuousOn, cfc_const (1 : ℝ) X, map_one]
      congr 1
      have : (fun t : ℝ => t ^ 2) = fun t => t * t := by ext t; ring
      rw [this, cfc_mul (f := fun t => t) (g := fun t => t) (a := X)
        continuousOn_id continuousOn_id, cfc_id' ℝ X]
    rw [h1, show R = cfc fR X from rfl,
      ← cfc_mul (f := fR) (g := fun t => 1 + t ^ 2) (a := X)
        hfR_cont.continuousOn (continuous_const.add (continuous_pow 2)).continuousOn]
    have hone : ∀ t ∈ spectrum ℝ X, fR t * (1 + t ^ 2) = 1 := fun t _ => by
      dsimp only [fR]; field_simp
    rw [cfc_congr hone, cfc_const (1 : ℝ) X, map_one]
  have hY_eq : Y = (2 : ℂ) • (R * X) := by
    have h1 : R * X = cfc (fun t : ℝ => t / (1 + t ^ 2)) X := by
      have : X = cfc (fun t : ℝ => t) X := (cfc_id' ℝ X).symm
      conv_lhs => rw [this]
      rw [show R = cfc fR X from rfl, ← cfc_mul (f := fR) (g := fun t => t) (a := X)
        hfR_cont.continuousOn continuousOn_id]
      apply cfc_congr; intro t _; dsimp only [fR]; ring
    have h2 : Y = (2 : ℝ) • (R * X) := by
      have hcont : Continuous (fun t : ℝ => t / (1 + t ^ 2)) :=
        continuous_id.div (continuous_const.add (continuous_pow 2)) (fun t => by positivity)
      rw [h1, show Y = cfc fY X from rfl,
        ← cfc_smul (2 : ℝ) (fun t : ℝ => t / (1 + t ^ 2)) X hcont.continuousOn]
      apply cfc_congr; intro t _; dsimp only [fY]; ring
    rw [h2]; ext x; change ((2 : ℝ) : ℂ) • (R * X) x = (2 : ℂ) • (R * X) x; norm_num
  -- Exact Kaplansky projection identity: Y - Q = 2 R (X - Q) (1 - 1/2 Q) - Y (X - Q) (1/2 Q)
  have hident : Y - Q =
      (2 : ℂ) • (R * (X - Q) * (1 - ((2 : ℝ)⁻¹ : ℂ) • Q)) -
        Y * (X - Q) * (((2 : ℝ)⁻¹ : ℂ) • Q) := by
    have hQQ : Q * Q = Q := hQproj.isIdempotentElem
    have hRX : (1 + X * X) * R = 1 := by
      have hcomm : Commute R (1 + X * X) := by
        have h1X : 1 + X * X = cfc (fun t : ℝ => 1 + t ^ 2) X := by
          have hcont : Continuous (fun t : ℝ => t ^ 2) := continuous_pow 2
          rw [cfc_add (f := fun _ => (1 : ℝ)) (g := fun t => t ^ 2) (a := X)
            continuousOn_const hcont.continuousOn, cfc_const (1 : ℝ) X, map_one]
          congr 1
          have : (fun t : ℝ => t ^ 2) = fun t => t * t := by ext t; ring
          rw [this, cfc_mul (f := fun t => t) (g := fun t => t) (a := X)
            continuousOn_id continuousOn_id, cfc_id' ℝ X]
        rw [h1X]; exact cfc_commute_cfc fR (fun t => 1 + t ^ 2) X
      rw [← hcomm.eq, hR_inv]
    have h1 : (1 + X * X) * (Y - Q) = (2 : ℂ) • X - (1 + X * X) * Q := by
      rw [mul_sub, hY_eq, mul_smul_comm, ← mul_assoc, hRX, one_mul]
    have h2 : ((2 : ℂ) • X - (1 + X * X) * Q) * (1 + Q) =
        (2 : ℂ) • (X - Q) - (2 : ℂ) • (X * (X - Q) * Q) := by
      ext x
      have hQ : ∀ y, Q (Q y) = Q y := fun y => congrArg (fun f : K →L[ℂ] K => f y) hQQ
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, map_add, map_sub, map_smul, hQ]
      module
    have h3 : (1 + Q) * (1 - ((2 : ℝ)⁻¹ : ℂ) • Q) = 1 := by
      ext x
      have hQ : ∀ y, Q (Q y) = Q y := fun y => congrArg (fun f : K →L[ℂ] K => f y) hQQ
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.one_apply, map_sub, map_smul, hQ,
        Complex.ofReal_inv, Complex.ofReal_ofNat]
      module
    have h5 : Y - Q = R * (((2 : ℂ) • X - (1 + X * X) * Q) * (1 + Q)) * (1 - ((2 : ℝ)⁻¹ : ℂ) • Q) := by
      calc Y - Q = (R * (1 + X * X)) * (Y - Q) * ((1 + Q) * (1 - ((2 : ℝ)⁻¹ : ℂ) • Q)) := by
            rw [hR_inv, h3, one_mul, mul_one]
        _ = R * (((1 + X * X) * (Y - Q)) * (1 + Q)) * (1 - ((2 : ℝ)⁻¹ : ℂ) • Q) := by
            simp only [mul_assoc]
        _ = R * (((2 : ℂ) • X - (1 + X * X) * Q) * (1 + Q)) * (1 - ((2 : ℝ)⁻¹ : ℂ) • Q) := by
            rw [h1]
    have hQhalf : Q * (1 - ((2 : ℝ)⁻¹ : ℂ) • Q) = ((2 : ℝ)⁻¹ : ℂ) • Q := by
      ext x
      have hQ : ∀ y, Q (Q y) = Q y := fun y => congrArg (fun f : K →L[ℂ] K => f y) hQQ
      simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_sub, map_smul, hQ,
        Complex.ofReal_inv, Complex.ofReal_ofNat]
      module
    rw [h5, h2, mul_sub R, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [hY_eq]
    calc (2 : ℂ) • (R * (X * (X - Q) * Q) * (1 - ((2 : ℝ)⁻¹ : ℂ) • Q))
        = (2 : ℂ) • ((R * X) * (X - Q) * (Q * (1 - ((2 : ℝ)⁻¹ : ℂ) • Q))) := by
            simp only [mul_assoc]
      _ = (2 : ℂ) • (R * X) * (X - Q) * (((2 : ℝ)⁻¹ : ℂ) • Q) := by
            rw [hQhalf]; simp only [smul_mul_assoc]
  have hYQ_bound : ∀ w : K, ‖(Y - Q) w‖ ≤
      2 * ‖(X - Q) (w - ((2 : ℝ)⁻¹ : ℂ) • Q w)‖ + ‖(X - Q) (((2 : ℝ)⁻¹ : ℂ) • Q w)‖ := by
    intro w
    have h1 := congrArg (fun f : K →L[ℂ] K => f w) hident
    rw [h1]
    simp only [sub_apply, smul_apply, mul_apply, one_apply]
    have ha : ‖(2 : ℂ) • R ((X - Q) (w - ((2 : ℝ)⁻¹ : ℂ) • Q w))‖ ≤
        2 * ‖(X - Q) (w - ((2 : ℝ)⁻¹ : ℂ) • Q w)‖ := by
      rw [norm_smul, show ‖(2 : ℂ)‖ = 2 by norm_num]
      exact mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans (by
        have := mul_le_mul_of_nonneg_right hR_norm (norm_nonneg ((X - Q) (w - ((2 : ℝ)⁻¹ : ℂ) • Q w)))
        simpa using this)) (by norm_num)
    have hb : ‖Y ((X - Q) (((2 : ℝ)⁻¹ : ℂ) • Q w))‖ ≤ ‖(X - Q) (((2 : ℝ)⁻¹ : ℂ) • Q w)‖ := by
      exact (Y.le_opNorm _).trans (by
        have := mul_le_mul_of_nonneg_right hY_norm (norm_nonneg ((X - Q) (((2 : ℝ)⁻¹ : ℂ) • Q w)))
        simpa using this)
    exact (norm_sub_le _ _).trans (add_le_add ha hb)
  have hY_v1 : ‖(Y - Q) v₁‖ < ε / 2 := by
    have ha := hXapprox 0
    have hb := hXapprox 1
    have hbd := hYQ_bound v₁
    simp only [vecs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at ha hb
    change ‖(X - Q) (v₁ - ((2 : ℝ)⁻¹ : ℂ) • Q v₁)‖ < δ at ha
    change ‖(X - Q) (((2 : ℝ)⁻¹ : ℂ) • Q v₁)‖ < δ at hb
    dsimp only [δ] at ha hb
    linarith
  have hY_v2 : ‖(Y - Q) v₂‖ < ε / 2 := by
    have ha := hXapprox 2
    have hb := hXapprox 3
    have hbd := hYQ_bound v₂
    simp only [vecs, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_three] at ha hb
    change ‖(X - Q) (v₂ - ((2 : ℝ)⁻¹ : ℂ) • Q v₂)‖ < δ at ha
    change ‖(X - Q) (((2 : ℝ)⁻¹ : ℂ) • Q v₂)‖ < δ at hb
    dsimp only [δ] at ha hb
    linarith
  -- Now Y ∈ M.topologicalClosure; approximate Y in norm by contraction Y₀ ∈ M
  have hY_cl : Y ∈ closure (M : Set (K →L[ℂ] K)) := by
    rw [← StarSubalgebra.topologicalClosure_coe]
    haveI : IsClosed (M.topologicalClosure : Set (K →L[ℂ] K)) := M.isClosed_topologicalClosure
    exact cfc_mem (s := M.topologicalClosure) fY (M.le_topologicalClosure hXM)
  set η_tol : ℝ := ε / (4 * M_vec)
  have hη_pos : 0 < η_tol := by positivity
  rw [Metric.mem_closure_iff] at hY_cl
  obtain ⟨Z₀, hZ₀M, hZ₀_dist⟩ := hY_cl η_tol hη_pos
  rw [dist_comm, dist_eq_norm] at hZ₀_dist
  set s : ℝ := max 1 ‖Z₀‖
  have hs1 : 1 ≤ s := le_max_left 1 ‖Z₀‖
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  let Y₀ : K →L[ℂ] K := ((s⁻¹ : ℝ) : ℂ) • Z₀
  have hY₀M : Y₀ ∈ M := M.smul_mem hZ₀M _
  have hY₀_norm : ‖Y₀‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
      inv_mul_le_iff₀ hs_pos, mul_one]
    exact le_max_right 1 ‖Z₀‖
  have hY₀_dist : ‖Y₀ - Y‖ ≤ 2 * η_tol := by
    have hs_sub : s - 1 ≤ η_tol := by
      have hZ_le : ‖Z₀‖ ≤ 1 + η_tol := by
        have htri : ‖Z₀‖ ≤ ‖Y‖ + ‖Z₀ - Y‖ := by
          have := norm_add_le Y (Z₀ - Y); simpa [add_sub_cancel] using this
        linarith
      exact sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith))
    have hY₀_Z₀ : ‖Y₀ - Z₀‖ ≤ η_tol := by
      have h1 : Y₀ - Z₀ = (((s⁻¹ - 1 : ℝ) : ℂ)) • Z₀ := by
        ext x; simp only [Y₀, sub_apply, smul_apply, Complex.ofReal_sub, Complex.ofReal_one,
          sub_smul, one_smul]
      rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have habs : |s⁻¹ - 1| = (s - 1) / s := by
        have hle : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        field_simp
        ring
      rw [habs]
      have hZ_le_s : ‖Z₀‖ ≤ s := le_max_right 1 ‖Z₀‖
      have hdiv_le : ‖Z₀‖ / s ≤ 1 := (div_le_one hs_pos).mpr hZ_le_s
      have hsm1_nn : 0 ≤ s - 1 := sub_nonneg.mpr hs1
      calc (s - 1) / s * ‖Z₀‖ = (s - 1) * (‖Z₀‖ / s) := by ring
        _ ≤ (s - 1) * 1 := mul_le_mul_of_nonneg_left hdiv_le hsm1_nn
        _ = s - 1 := mul_one _
        _ ≤ η_tol := hs_sub
    have htri := norm_add_le (Y₀ - Z₀) (Z₀ - Y)
    have heq : (Y₀ - Z₀) + (Z₀ - Y) = Y₀ - Y := by abel
    rw [heq] at htri
    linarith
  refine ⟨Y₀, hY₀M, hY₀_norm, ?_, ?_⟩
  · have h1 : (Y₀ - Q) v₁ = (Y₀ - Y) v₁ + (Y - Q) v₁ := by
      simp only [sub_apply]; abel
    rw [h1]
    have h2 : ‖(Y₀ - Y) v₁‖ ≤ 2 * η_tol * ‖v₁‖ :=
      ((Y₀ - Y).le_opNorm v₁).trans (mul_le_mul_of_nonneg_right hY₀_dist (norm_nonneg v₁))
    have h3 : 2 * η_tol * ‖v₁‖ ≤ ε / 2 := by
      have hle : ‖v₁‖ ≤ M_vec := by dsimp only [M_vec]; linarith [norm_nonneg v₂]
      have hdiv : ‖v₁‖ / M_vec ≤ 1 := (div_le_one hMv).mpr hle
      have hrew : 2 * η_tol * ‖v₁‖ = (ε / 2) * (‖v₁‖ / M_vec) := by
        dsimp only [η_tol]; ring
      rw [hrew]
      have := mul_le_mul_of_nonneg_left hdiv (by linarith : (0 : ℝ) ≤ ε / 2)
      simpa using this
    exact (norm_add_le _ _).trans_lt (by linarith)
  · have h1 : (Y₀ - Q) v₂ = (Y₀ - Y) v₂ + (Y - Q) v₂ := by
      simp only [sub_apply]; abel
    rw [h1]
    have h2 : ‖(Y₀ - Y) v₂‖ ≤ 2 * η_tol * ‖v₂‖ :=
      ((Y₀ - Y).le_opNorm v₂).trans (mul_le_mul_of_nonneg_right hY₀_dist (norm_nonneg v₂))
    have h3 : 2 * η_tol * ‖v₂‖ ≤ ε / 2 := by
      have hle : ‖v₂‖ ≤ M_vec := by dsimp only [M_vec]; linarith [norm_nonneg v₁]
      have hdiv : ‖v₂‖ / M_vec ≤ 1 := (div_le_one hMv).mpr hle
      have hrew : 2 * η_tol * ‖v₂‖ = (ε / 2) * (‖v₂‖ / M_vec) := by
        dsimp only [η_tol]; ring
      rw [hrew]
      have := mul_le_mul_of_nonneg_left hdiv (by linarith : (0 : ℝ) ≤ ε / 2)
      simpa using this
    exact (norm_add_le _ _).trans_lt (by linarith)

end

end OMA.P_mo_478297_R1_H1

theorem OMA.solution : OMA.R_mo_478297_R1.H1 := by
  intro K _ _ _ M T ξ η hξ hη hann
  let L_gen : Set K := {w | ∃ X ∈ Set.centralizer (M : Set (K →L[ℂ] K)), w = X ξ}
  let L_sub : Submodule ℂ K := (Submodule.span ℂ L_gen).topologicalClosure
  haveI : CompleteSpace L_sub := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  haveI : L_sub.HasOrthogonalProjection := inferInstance
  let Q : K →L[ℂ] K := L_sub.starProjection
  have hQproj : IsStarProjection Q :=
    ⟨Submodule.isIdempotentElem_starProjection L_sub,
     OMA.P_mo_478297_R1_H1.isSelfAdjoint_starProjection_sub L_sub⟩
  have hQξ : Q ξ = ξ := by
    apply Submodule.starProjection_eq_self_iff.mpr
    apply Submodule.le_topologicalClosure
    exact Submodule.subset_span ⟨1, fun _ _ => by simp, by simp⟩
  have hQη : Q η = 0 := by
    apply L_sub.starProjection_apply_eq_zero_iff.mpr
    intro w hw
    have hcl : IsClosed {z : K | ⟪z, η⟫_ℂ = 0} :=
      isClosed_singleton.preimage (continuous_id.inner continuous_const)
    have hspan : (Submodule.span ℂ L_gen : Set K) ⊆ {z : K | ⟪z, η⟫_ℂ = 0} := by
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by
          change ⟪a, η⟫_ℂ = 0 at ha; change ⟪b, η⟫_ℂ = 0 at hb
          change ⟪a + b, η⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by
          change ⟪a, η⟫_ℂ = 0 at ha
          change ⟪c • a, η⟫_ℂ = 0; rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨X, hX, rfl⟩
      exact hann X hX
    have := closure_mono hspan hw
    rwa [hcl.closure_eq] at this
  have hQ_bicomm : Q ∈ Set.centralizer (Set.centralizer (M : Set (K →L[ℂ] K))) := by
    intro X hX
    have hXstar : star X ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := by
      intro Y hY
      have h := congrArg star (hX (star Y) (star_mem hY))
      simpa [star_mul] using h.symm
    have hL_inv : ∀ Z ∈ Set.centralizer (M : Set (K →L[ℂ] K)), ∀ z ∈ L_sub, Z z ∈ L_sub := by
      intro Z hZ z hz
      have hpre : (Submodule.span ℂ L_gen : Set K) ⊆ Z ⁻¹' (L_sub : Set K) := by
        intro w hw
        refine Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb => by simp only [Set.mem_preimage, map_add]; exact L_sub.add_mem ha hb)
          (fun c a _ ha => by simp only [Set.mem_preimage, map_smul]; exact L_sub.smul_mem c ha) hw
        rintro _ ⟨W, hW, rfl⟩
        show Z (W ξ) ∈ L_sub
        have hZW : Z * W ∈ Set.centralizer (M : Set (K →L[ℂ] K)) := fun A hA => by
          rw [← mul_assoc, hZ A hA, mul_assoc, hW A hA, ← mul_assoc]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨Z * W, hZW, rfl⟩)
      have hcl : IsClosed (Z ⁻¹' (L_sub : Set K)) :=
        (Submodule.isClosed_topologicalClosure _).preimage Z.continuous
      have := closure_mono hpre hz
      rwa [hcl.closure_eq] at this
    have hL_orth_inv : ∀ z ∈ L_subᗮ, X z ∈ L_subᗮ := by
      intro z hz w hw
      have hXw : star X w ∈ L_sub := hL_inv (star X) hXstar w hw
      calc ⟪w, X z⟫_ℂ = ⟪ContinuousLinearMap.adjoint X w, z⟫_ℂ := (adjoint_inner_left X z w).symm
        _ = 0 := hz _ hXw
    apply ContinuousLinearMap.ext
    intro w
    set p := Q w
    set q := w - p
    have hp : p ∈ L_sub := Submodule.starProjection_apply_mem L_sub w
    have hq : q ∈ L_subᗮ := Submodule.sub_starProjection_mem_orthogonal w
    have hw : w = p + q := (add_sub_cancel p w).symm
    have hXq0 : Q (X q) = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr (hL_orth_inv q hq)
    have hQq0 : Q q = 0 := L_sub.starProjection_apply_eq_zero_iff.mpr hq
    have hQp : Q p = p := Submodule.starProjection_eq_self_iff.mpr hp
    have hQXp : Q (X p) = X p := Submodule.starProjection_eq_self_iff.mpr (hL_inv X hX p hp)
    change X (Q w) = Q (X w)
    rw [hw, map_add, map_add, map_add, map_add, hQp, hQq0, map_zero, add_zero, hQXp, hXq0, add_zero]
  have hTQ_eq : ⟪(T * Q - Q * T) ξ, η⟫_ℂ = ⟪T ξ, η⟫_ℂ := by
    change ⟪T (Q ξ) - Q (T ξ), η⟫_ℂ = ⟪T ξ, η⟫_ℂ
    rw [hQξ, inner_sub_left]
    have h0 : ⟪Q (T ξ), η⟫_ℂ = 0 := by
      have hsa : ContinuousLinearMap.adjoint Q = Q := hQproj.isSelfAdjoint
      rw [← adjoint_inner_right, hsa, hQη, inner_zero_right]
    rw [h0, sub_zero]
  have hbdd : BddAbove {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
    refine ⟨2 * ‖T‖, ?_⟩
    rintro _ ⟨Y, -, hYn, rfl⟩
    calc ‖T * Y - Y * T‖ ≤ ‖T * Y‖ + ‖Y * T‖ := norm_sub_le _ _
      _ ≤ ‖T‖ * ‖Y‖ + ‖Y‖ * ‖T‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ ‖T‖ * 1 + 1 * ‖T‖ := add_le_add (mul_le_mul_of_nonneg_left hYn (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hYn (norm_nonneg _))
      _ = 2 * ‖T‖ := by ring
  apply le_of_forall_pos_le_add
  intro ε hε
  set δ : ℝ := ε / (2 * (‖T‖ + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨Y, hYM, hYn, hYv1, hYv2⟩ :=
    OMA.P_mo_478297_R1_H1.kaplansky_proj_approx M hQ_bicomm hQproj ξ (T ξ) hδ
  have hdiff : ⟪T ξ, η⟫_ℂ - ⟪(T * Y - Y * T) ξ, η⟫_ℂ =
      ⟪T ((Q - Y) ξ), η⟫_ℂ - ⟪(Q - Y) (T ξ), η⟫_ℂ := by
    rw [← hTQ_eq]
    change ⟪T (Q ξ) - Q (T ξ), η⟫_ℂ - ⟪T (Y ξ) - Y (T ξ), η⟫_ℂ = _
    simp only [sub_apply, map_sub, inner_sub_left]
    ring
  have hnorm_diff : ‖⟪T ξ, η⟫_ℂ - ⟪(T * Y - Y * T) ξ, η⟫_ℂ‖ ≤ ε := by
    rw [hdiff]
    have ha : ‖⟪T ((Q - Y) ξ), η⟫_ℂ‖ ≤ ‖T‖ * δ := by
      have h1 : ‖(Q - Y) ξ‖ = ‖(Y - Q) ξ‖ := by
        rw [← norm_neg]; congr 1; simp [sub_apply]
      calc ‖⟪T ((Q - Y) ξ), η⟫_ℂ‖ ≤ ‖T ((Q - Y) ξ)‖ * ‖η‖ := norm_inner_le_norm _ _
        _ = ‖T ((Q - Y) ξ)‖ := by rw [hη, mul_one]
        _ ≤ ‖T‖ * ‖(Q - Y) ξ‖ := T.le_opNorm _
        _ = ‖T‖ * ‖(Y - Q) ξ‖ := by rw [h1]
        _ ≤ ‖T‖ * δ := mul_le_mul_of_nonneg_left hYv1.le (norm_nonneg T)
    have hb : ‖⟪(Q - Y) (T ξ), η⟫_ℂ‖ ≤ δ := by
      have h1 : ‖(Q - Y) (T ξ)‖ = ‖(Y - Q) (T ξ)‖ := by
        rw [← norm_neg]; congr 1; simp [sub_apply]
      calc ‖⟪(Q - Y) (T ξ), η⟫_ℂ‖ ≤ ‖(Q - Y) (T ξ)‖ * ‖η‖ := norm_inner_le_norm _ _
        _ = ‖(Y - Q) (T ξ)‖ := by rw [hη, mul_one, h1]
        _ ≤ δ := hYv2.le
    calc ‖⟪T ((Q - Y) ξ), η⟫_ℂ - ⟪(Q - Y) (T ξ), η⟫_ℂ‖
        ≤ ‖⟪T ((Q - Y) ξ), η⟫_ℂ‖ + ‖⟪(Q - Y) (T ξ), η⟫_ℂ‖ := norm_sub_le _ _
      _ ≤ ‖T‖ * δ + δ := add_le_add ha hb
      _ = (‖T‖ + 1) * δ := by ring
      _ ≤ ε := by
          dsimp only [δ]
          have hpos : 0 < ‖T‖ + 1 := by positivity
          field_simp [hpos.ne']
          linarith
  have hY_le : ‖⟪(T * Y - Y * T) ξ, η⟫_ℂ‖ ≤ sSup {r : ℝ | ∃ Y ∈ M, ‖Y‖ ≤ 1 ∧ r = ‖T * Y - Y * T‖} := by
    have h1 : ‖⟪(T * Y - Y * T) ξ, η⟫_ℂ‖ ≤ ‖T * Y - Y * T‖ := by
      calc ‖⟪(T * Y - Y * T) ξ, η⟫_ℂ‖
          ≤ ‖(T * Y - Y * T) ξ‖ * ‖η‖ := norm_inner_le_norm _ _
        _ ≤ (‖T * Y - Y * T‖ * ‖ξ‖) * ‖η‖ := mul_le_mul_of_nonneg_right ((T * Y - Y * T).le_opNorm ξ) (norm_nonneg _)
        _ = ‖T * Y - Y * T‖ := by rw [hξ, hη]; ring
    exact h1.trans (le_csSup hbdd ⟨Y, hYM, hYn, rfl⟩)
  have htri : ‖⟪T ξ, η⟫_ℂ‖ ≤ ‖⟪(T * Y - Y * T) ξ, η⟫_ℂ‖ + ‖⟪T ξ, η⟫_ℂ - ⟪(T * Y - Y * T) ξ, η⟫_ℂ‖ := by
    have := norm_add_le (⟪(T * Y - Y * T) ξ, η⟫_ℂ) (⟪T ξ, η⟫_ℂ - ⟪(T * Y - Y * T) ξ, η⟫_ℂ)
    simpa [add_sub_cancel] using this
  linarith
