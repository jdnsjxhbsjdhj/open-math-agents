import OMAStatements.S_mo_467983
import Mathlib

open OMA.S_mo_467983

theorem OMA.solution : type_of% @OMA.S_mo_467983.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g B ⟨_, hpos⟩
    have hinj : Function.Injective B.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      by_contra hne
      have hp := hpos v hne
      change 0 < dotProduct v (B.mulVecLin v) at hp
      rw [hv, dotProduct_zero] at hp
      omega
    exact ⟨hinj, (Submodule.ker_mkQ _).symm, Submodule.mkQ_surjective _⟩
  · intro g B P ⟨hsym, hpos⟩
    have hsym' : (P.val.transpose * B * P.val).transpose = P.val.transpose * B * P.val := by
      simp [Matrix.transpose_mul, Matrix.mul_assoc, hsym]
    have hpos' : ∀ v : Fin g → ℤ, v ≠ 0 →
        0 < dotProduct v ((P.val.transpose * B * P.val).mulVec v) := by
      intro v hv
      have hPv_ne : P.val.mulVec v ≠ 0 := by
        intro h0
        apply hv
        have := congrArg P.inv.mulVec h0
        simpa [Matrix.mulVec_mulVec, P.inv_val] using this
      have heq : dotProduct v ((P.val.transpose * B * P.val).mulVec v) =
          dotProduct (P.val.mulVec v) (B.mulVec (P.val.mulVec v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [heq]
      exact hpos _ hPv_ne
    have hdet' : (P.val.transpose * B * P.val).det = B.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have h1 : P.val.det * P.inv.det = 1 := by rw [← Matrix.det_mul, P.val_inv, Matrix.det_one]
      have hd2 : P.val.det * P.val.det = 1 := by
        rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h1 with ⟨h, _⟩ | ⟨h, _⟩ <;>
          simp [h]
      calc P.val.det * B.det * P.val.det = B.det * (P.val.det * P.val.det) := by ring
        _ = B.det := by rw [hd2, mul_one]
    exact ⟨⟨hsym', hpos'⟩, hdet'⟩
  · intro n hn
    have hmono : IsMonodromyMat (tateMat n) := by
      refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun v hv => ?_⟩
      have h0 : v 0 ≠ 0 := fun h => hv (by funext i; fin_cases i; exact h)
      have hdp : dotProduct v ((tateMat n).mulVec v) = (n : ℤ) * (v 0 * v 0) := by
        simp [tateMat, dotProduct, Matrix.mulVec]; ring
      rw [hdp]
      have hsq : 0 < v 0 * v 0 := mul_self_pos.mpr h0
      nlinarith
    have hdet : (tateMat n).det = (n : ℤ) := by
      simp [tateMat]
    let toZn : (Fin 1 → ℤ) →ₗ[ℤ] ZMod n :=
      { toFun := fun v => (v 0 : ZMod n)
        map_add' := fun u v => by simp only [Pi.add_apply]; push_cast; rfl
        map_smul' := fun c v => by simp }
    have hker : ∀ v : Fin 1 → ℤ, v ∈ LinearMap.range (tateMat n).mulVecLin ↔ toZn v = 0 := by
      intro v
      constructor
      · rintro ⟨w, rfl⟩
        change (((tateMat n).mulVec w) 0 : ZMod n) = 0
        have h : ((tateMat n).mulVec w) 0 = (n : ℤ) * w 0 := by simp [tateMat, Matrix.mulVec, dotProduct]
        rw [h]; push_cast; simp
      · intro h0
        change (v 0 : ZMod n) = 0 at h0
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 0) n).mp h0
        refine ⟨fun _ => k, ?_⟩
        funext i; fin_cases i
        change (tateMat n).mulVec (fun _ => k) 0 = v 0
        simp [tateMat, Matrix.mulVec, dotProduct, hk]
    let φ : ((Fin 1 → ℤ) ⧸ LinearMap.range (tateMat n).mulVecLin) →ₗ[ℤ] ZMod n :=
      Submodule.liftQ _ toZn (fun v hv => (hker v).mp hv)
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        apply (Submodule.Quotient.eq _).mpr
        apply (hker (u - v)).mpr
        have : toZn u = toZn v := hxy
        rw [map_sub, this, sub_self]
      · intro c
        haveI : NeZero n := ⟨by omega⟩
        refine ⟨Submodule.Quotient.mk (fun _ => (c.val : ℤ)), ?_⟩
        change ((c.val : ℤ) : ZMod n) = c
        simp
    exact ⟨hmono, hdet, ⟨LinearEquiv.ofBijective φ hbij⟩⟩
  · have hmono : IsMonodromyMat bananaMat := by
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [bananaMat], fun v hv => ?_⟩
      have hdp : dotProduct v (bananaMat.mulVec v) =
          v 0 * v 0 + v 1 * v 1 + (v 0 - v 1) * (v 0 - v 1) := by
        simp [bananaMat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
      rw [hdp]
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := fun h1 => hv (by funext i; fin_cases i <;> assumption)
        have hsq : 0 < v 1 * v 1 := mul_self_pos.mpr h1
        rw [h0]; nlinarith
      · have hsq : 0 < v 0 * v 0 := mul_self_pos.mpr h0
        nlinarith [mul_self_nonneg (v 1), mul_self_nonneg (v 0 - v 1)]
    have hdet : bananaMat.det = 3 := by
      rw [Matrix.det_fin_two]; simp [bananaMat]
    let toZ3 : (Fin 2 → ℤ) →ₗ[ℤ] ZMod 3 :=
      { toFun := fun v => (v 0 + 2 * v 1 : ZMod 3)
        map_add' := fun u v => by
          simp only [Pi.add_apply]; push_cast; ring
        map_smul' := fun c v => by
          simp only [Pi.smul_apply, zsmul_eq_mul, RingHom.id_apply]; push_cast; ring }
    have hker : ∀ v : Fin 2 → ℤ, v ∈ LinearMap.range bananaMat.mulVecLin ↔ toZ3 v = 0 := by
      intro v
      constructor
      · rintro ⟨w, rfl⟩
        change (((bananaMat.mulVec w) 0 : ℤ) + 2 * ((bananaMat.mulVec w) 1 : ℤ) : ZMod 3) = 0
        have h0 : bananaMat.mulVec w 0 = 2 * w 0 - w 1 := by
          simp [bananaMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
        have h1 : bananaMat.mulVec w 1 = -w 0 + 2 * w 1 := by
          simp [bananaMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [h0, h1]
        have : (((2 * w 0 - w 1 : ℤ) : ZMod 3) + 2 * ((-w 0 + 2 * w 1 : ℤ) : ZMod 3)) =
            ((3 * w 1 : ℤ) : ZMod 3) := by push_cast; ring
        rw [this]; push_cast
        have h30 : (3 : ZMod 3) = 0 := by decide
        simp [h30]
      · intro h0
        have h0' : ((v 0 + 2 * v 1 : ℤ) : ZMod 3) = 0 := by
          change ((v 0 : ZMod 3) + 2 * (v 1 : ZMod 3)) = 0 at h0
          push_cast; exact h0
        obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (v 0 + 2 * v 1) 3).mp h0'
        refine ⟨![2 * k - v 1, k], ?_⟩
        funext i; fin_cases i
        · change bananaMat.mulVec ![2 * k - v 1, k] 0 = v 0
          simp [bananaMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; omega
        · change bananaMat.mulVec ![2 * k - v 1, k] 1 = v 1
          simp [bananaMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    let φ : ((Fin 2 → ℤ) ⧸ LinearMap.range bananaMat.mulVecLin) →ₗ[ℤ] ZMod 3 :=
      Submodule.liftQ _ toZ3 (fun v hv => (hker v).mp hv)
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        apply (Submodule.Quotient.eq _).mpr
        apply (hker (u - v)).mpr
        have : toZ3 u = toZ3 v := hxy
        rw [map_sub, this, sub_self]
      · intro c
        refine ⟨Submodule.Quotient.mk ![(c.val : ℤ), 0], ?_⟩
        change ((c.val : ℤ) : ZMod 3) + 2 * 0 = c
        simp
    exact ⟨hmono, hdet, ⟨LinearEquiv.ofBijective φ hbij⟩⟩
