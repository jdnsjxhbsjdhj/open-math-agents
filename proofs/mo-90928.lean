import OMAStatements.S_mo_90928
import Mathlib

namespace OMA.S_mo_90928_Proof

open Matrix Module.End

variable {r : ℕ}

private def cdot (x y : Fin r → ℂ) : ℂ := star x ⬝ᵥ y

private lemma cdot_smul_left (c : ℂ) (x y : Fin r → ℂ) : cdot (c • x) y = star c * cdot x y := by
  simp [cdot]

private lemma cdot_smul_right (c : ℂ) (x y : Fin r → ℂ) : cdot x (c • y) = c * cdot x y := by
  simp [cdot]

private lemma cdot_mulVec_right (M : Matrix (Fin r) (Fin r) ℂ) (x y : Fin r → ℂ) :
    cdot x (M *ᵥ y) = cdot (Mᴴ *ᵥ x) y := by
  simp only [cdot, dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]

private lemma nrm {a : ℂ} (h : star a * a = 1) : ‖a‖ = 1 := by
  have := congrArg norm h
  rw [norm_mul, norm_star, norm_one] at this
  nlinarith [norm_nonneg a]

private lemma eigenvalue_unit (U : unitaryGroup (Fin r) ℂ) (v : Fin r → ℂ) (a : ℂ)
    (hv : cdot v v = 1) (heig : U.1 *ᵥ v = a • v) : star a * a = 1 := by
  have h : cdot (U.1 *ᵥ v) (U.1 *ᵥ v) = 1 := by
    rw [cdot_mulVec_right, mulVec_mulVec, ← star_eq_conjTranspose, U.2.1, one_mulVec, hv]
  rwa [heig, cdot_smul_left, cdot_smul_right, hv, mul_one] at h

private lemma conjTranspose_eigenvector (U : unitaryGroup (Fin r) ℂ) (v : Fin r → ℂ) (a : ℂ)
    (ha : star a * a = 1) (heig : U.1 *ᵥ v = a • v) : U.1ᴴ *ᵥ v = star a • v := by
  rw [← one_smul ℂ (U.1ᴴ *ᵥ v), ← ha, mul_smul, ← mulVec_smul, ← heig, mulVec_mulVec,
    ← star_eq_conjTranspose, U.2.1, one_mulVec]

private lemma zeig (M : unitaryGroup (Fin r) ℂ) {v : Fin r → ℂ} {c : ℂ} (hc : star c * c = 1)
    (h : M.1 *ᵥ v = c • v) (m : ℤ) : (M ^ m).1 *ᵥ v = c ^ m • v := by
  have h' : (M⁻¹).1 *ᵥ v = c⁻¹ • v := by
    rw [inv_eq_of_mul_eq_one_left hc]
    exact conjTranspose_eigenvector M v c hc h
  induction m with
  | zero => simp
  | succ n ih =>
    rw [_root_.zpow_add_one, Submonoid.coe_mul, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul,
      zpow_add_one₀ (right_ne_zero_of_mul_eq_one hc), mul_comm]
  | pred n ih =>
    rw [_root_.zpow_sub_one, Submonoid.coe_mul, ← mulVec_mulVec, h', mulVec_smul, ih, smul_smul,
      zpow_sub_one₀ (right_ne_zero_of_mul_eq_one hc), mul_comm]

private lemma exists_unit_vec (u : Fin r → ℂ) (hu : u ≠ 0) :
    ∃ c : ℂ, cdot (c • u) (c • u) = 1 := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hu
  obtain ⟨s, hs, h⟩ : ∃ s : ℝ, 0 < s ∧ cdot u u = s := ⟨_, Finset.sum_pos'
    (fun i _ => Complex.normSq_nonneg (u i)) ⟨k, Finset.mem_univ k, Complex.normSq_pos.2 hk⟩, by
    simp only [cdot, dotProduct, Pi.star_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]⟩
  refine ⟨((√s)⁻¹ : ℝ), ?_⟩
  rw [cdot_smul_left, cdot_smul_right, h, Complex.star_def, Complex.conj_ofReal]
  norm_cast
  rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hs.le, inv_mul_cancel₀ hs.ne']

private lemma joint (A B : unitaryGroup (Fin r) ℂ) (hc : A.1 * B.1 = B.1 * A.1) (k : ℕ)
    (hk : k ≤ r) : ∃ (v : Fin k → Fin r → ℂ) (a b : Fin k → ℂ),
      (∀ i, star (a i) * a i = 1 ∧ star (b i) * b i = 1) ∧
      (∀ i j, cdot (v i) (v j) = if i = j then 1 else 0) ∧
      (∀ i, A.1 *ᵥ v i = a i • v i) ∧ ∀ i, B.1 *ᵥ v i = b i • v i := by
  induction k with
  | zero => exact ⟨0, 0, 0, by simp⟩
  | succ k ih =>
  obtain ⟨v, a, b, hn, ho, hA, hB⟩ := ih (by omega)
  let W := LinearMap.ker (of fun i => star (v i)).mulVecLin
  have hW (M : unitaryGroup (Fin r) ℂ) (d : Fin k → ℂ) (hd : ∀ i, star (d i) * d i = 1)
      (hM : ∀ i, M.1 *ᵥ v i = d i • v i) (w) (hw : w ∈ W) : M.1 *ᵥ w ∈ W := funext fun i => by
    change cdot (v i) (M.1 *ᵥ w) = 0
    rw [cdot_mulVec_right, conjTranspose_eigenvector M _ _ (hd i) (hM i), cdot_smul_left]
    exact mul_eq_zero_of_right _ (congrFun hw i)
  have : Nontrivial W :=
    Submodule.nontrivial_iff_ne_bot.2 (LinearMap.ker_ne_bot_of_finrank_lt (by simp; omega))
  obtain ⟨μ, hμ⟩ := exists_eigenvalue (A.1.mulVecLin.restrict (hW A a (fun i => (hn i).1) hA))
  obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
  let E := W ⊓ eigenspace A.1.mulVecLin μ
  have hBE : ∀ y ∈ E, B.1 *ᵥ y ∈ E := fun y ⟨h1, h2⟩ => ⟨hW B b (fun i => (hn i).2) hB y h1, by
    rw [SetLike.mem_coe, mem_eigenspace_iff, mulVecLin_apply] at h2 ⊢
    rw [mulVec_mulVec, hc, ← mulVec_mulVec, h2, mulVec_smul]⟩
  have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.2 <| (Submodule.ne_bot_iff _).2
    ⟨x, ⟨x.2, mem_eigenspace_iff.2 (congrArg Subtype.val (mem_eigenspace_iff.1 hx))⟩,
      fun h => hx0 (Subtype.ext h)⟩
  obtain ⟨ν, hν⟩ := exists_eigenvalue (B.1.mulVecLin.restrict hBE)
  obtain ⟨⟨u, huW, huE⟩, hu, hu0⟩ := hν.exists_hasEigenvector
  obtain ⟨c, hc1⟩ := exists_unit_vec u fun h => hu0 (Subtype.ext h)
  have hAu : A.1 *ᵥ u = μ • u := mem_eigenspace_iff.1 huE
  have hBu : B.1 *ᵥ u = ν • u := congrArg Subtype.val (mem_eigenspace_iff.1 hu)
  obtain ⟨w, hw1, hwA, hwB, hwW⟩ :
      ∃ w, cdot w w = 1 ∧ A.1 *ᵥ w = μ • w ∧ B.1 *ᵥ w = ν • w ∧ w ∈ W :=
    ⟨c • u, hc1, by rw [mulVec_smul, hAu, smul_comm], by rw [mulVec_smul, hBu, smul_comm],
      W.smul_mem c huW⟩
  have h0 (i) : cdot (v i) w = 0 := congrFun hwW i
  refine ⟨Fin.cons w v, Fin.cons μ a, Fin.cons ν b,
    Fin.cons ⟨eigenvalue_unit A w μ hw1 hwA, eigenvalue_unit B w ν hw1 hwB⟩ hn,
    Fin.cons (Fin.cons (hw1.trans (if_pos rfl).symm) fun j =>
      ((star_dotProduct w (v j)).trans ((congrArg star (h0 j)).trans (star_zero _))).trans
        (if_neg (Fin.succ_ne_zero j).symm).symm) fun i =>
      Fin.cons ((h0 i).trans (if_neg (Fin.succ_ne_zero i)).symm) fun j =>
        (ho i j).trans (if_congr Fin.succ_inj.symm rfl rfl),
    Fin.cons hwA hA, Fin.cons hwB hB⟩

private lemma sim (A B : unitaryGroup (Fin r) ℂ) (hc : A * B = B * A) :
    ∃ (U : unitaryGroup (Fin r) ℂ) (a b : Fin r → ℂ), (∀ i, ‖a i‖ = 1 ∧ ‖b i‖ = 1) ∧
      ∀ m n : ℤ, U.1ᴴ * (A ^ m * B ^ n).1 * U.1 = diagonal fun i => a i ^ m * b i ^ n := by
  obtain ⟨v, a, b, hn, ho, hA, hB⟩ := joint A B (congrArg Subtype.val hc) r le_rfl
  have hU : star (of fun i j => v j i) * of (fun i j => v j i) = 1 := Matrix.ext ho
  refine ⟨⟨_, mem_unitaryGroup_iff'.2 hU⟩, a, b, fun i => ⟨nrm (hn i).1, nrm (hn i).2⟩,
    fun m n => ?_⟩
  have hd (M : Matrix (Fin r) (Fin r) ℂ) (d : Fin r → ℂ) (h : ∀ j, M *ᵥ v j = d j • v j) :
      (of fun i j => v j i)ᴴ * M * of (fun i j => v j i) = diagonal d := by
    rw [Matrix.mul_assoc, (show M * of (fun i j => v j i) = of (fun i j => v j i) * diagonal d by
      ext i j; rw [mul_diagonal, mul_comm]; exact congrFun (h j) i), ← Matrix.mul_assoc,
      ← star_eq_conjTranspose, hU, Matrix.one_mul]
  refine hd _ _ fun j => ?_
  rw [Submonoid.coe_mul, ← mulVec_mulVec, zeig B (hn j).2 (hB j), mulVec_smul,
    zeig A (hn j).1 (hA j), smul_smul, mul_comm]

private lemma irrep : ∀ (G : Type) [CommGroup G] (r : ℕ) (ρ : G →* unitaryGroup (Fin r) ℂ),
    OMA.S_mo_90928.IsIrrep r G ρ → r = 1 := by
  intro G _ r ρ ⟨hr, hirr⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hs (g : G) : ∃ μ : ℂ, ∀ v, (ρ g).1 *ᵥ v = μ • v := by
    obtain ⟨μ, hμ⟩ := exists_eigenvalue (ρ g).1.mulVecLin
    refine ⟨μ, fun v => mem_eigenspace_iff.1 (Submodule.eq_top_iff'.1
      ((hirr (eigenspace (ρ g).1.mulVecLin μ) fun h v hv => ?_).resolve_left hμ) v)⟩
    rw [mem_eigenspace_iff, mulVecLin_apply] at hv ⊢
    rw [mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, mul_comm, map_mul, Submonoid.coe_mul,
      ← mulVec_mulVec, hv, mulVec_smul]
  simpa using isSimpleModule_iff_finrank_eq_one.1 ((isSimpleModule_iff ..).2
    ⟨fun W => hirr W fun g v hv => by
      obtain ⟨μ, h⟩ := hs g
      rw [h]
      exact W.smul_mem μ hv⟩)

end OMA.S_mo_90928_Proof

theorem OMA.solution : type_of% @OMA.S_mo_90928.main := by
  refine ⟨OMA.S_mo_90928_Proof.irrep, fun r hr =>
    ⟨fun ρ h => hr.ne' (OMA.S_mo_90928_Proof.irrep _ _ ρ h),
      fun ρ h => hr.ne' (OMA.S_mo_90928_Proof.irrep _ _ ρ h)⟩, fun r A B h => ?_, fun r ρ => ?_⟩
  · obtain ⟨U, a, b, hn, H⟩ := OMA.S_mo_90928_Proof.sim A B h
    exact ⟨U, a, b, hn, by simpa using H 1 0, by simpa using H 0 1⟩
  · obtain ⟨U, a, b, hn, H⟩ := OMA.S_mo_90928_Proof.sim (ρ (.ofAdd (1, 0))) (ρ (.ofAdd (0, 1)))
      (by rw [← map_mul, mul_comm, map_mul])
    exact ⟨U, a, b, hn, fun m n => by
      rw [← H, ← map_zpow ρ, ← map_zpow ρ, ← map_mul, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
      simp⟩
