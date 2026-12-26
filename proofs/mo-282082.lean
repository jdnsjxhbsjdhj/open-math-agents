import OMAStatements.S_mo_282082

open scoped Matrix

namespace OMA.P_mo_282082
open OMA.S_mo_282082

def A : Mat := !![1, 0; 0, -1]
def B : Mat := !![0, 1; 1, 0]
def Fb (b : Bool × Bool) : Mat := (if b.1 then A else 1) * (if b.2 then B else 1)

lemma A_mulVec (v : OMA.S_mo_282082.Vec) : A *ᵥ v = ![v 0, -v 1] := by
  funext i; fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma B_mulVec (v : OMA.S_mo_282082.Vec) : B *ᵥ v = ![v 1, v 0] := by
  funext i; fin_cases i <;> simp [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end OMA.P_mo_282082

open OMA.P_mo_282082 OMA.S_mo_282082

/-- Pauli-type projective representation of the Klein group of components (σ_z for the sign, σ_x for the swap). -/
theorem OMA.solution : type_of% @OMA.S_mo_282082.main := by
  refine ⟨fun g => Fb g.2, (continuous_of_discreteTopology (f := Fb)).comp continuous_snd,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨t, s, r⟩
    cases s <;> cases r <;> simp [Fb, A, B, Matrix.det_fin_two]
  · simp [Fb]
  · rintro ⟨t1, s1, r1⟩ ⟨t2, s2, r2⟩
    refine ⟨if r1 && s2 then -1 else 1, ?_⟩
    cases s1 <;> cases r1 <;> cases s2 <;> cases r2 <;>
      ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_282082.lorentzMul, Fb, A, B, Matrix.mul_apply, Fin.sum_univ_two]
  · intro t; simp [Fb]
  · intro W hW
    by_cases hb : W = ⊥
    · exact Or.inl hb
    right
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hb
    have hA : ∀ w ∈ W, A *ᵥ w ∈ W := fun w hw => by
      simpa [Fb] using hW (0, true, false) w hw
    have hB : ∀ w ∈ W, B *ᵥ w ∈ W := fun w hw => by
      simpa [Fb] using hW (0, false, true) w hw
    have ha : v + A *ᵥ v ∈ W := W.add_mem hv (hA v hv)
    have hb' : B *ᵥ (v - A *ᵥ v) ∈ W := hB _ (W.sub_mem hv (hA v hv))
    have he0 : (![1, 0] : OMA.S_mo_282082.Vec) ∈ W := by
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h1; apply hv0; funext i; fin_cases i <;> simp [h0, h1]
        have := W.smul_mem (2 * v 1)⁻¹ hb'
        rw [A_mulVec, B_mulVec] at this
        convert this using 1
        funext i; fin_cases i <;> simp [h0, Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring
      · have := W.smul_mem (2 * v 0)⁻¹ ha
        rw [A_mulVec] at this
        convert this using 1
        funext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> field_simp <;> ring
    have he1 : (![0, 1] : OMA.S_mo_282082.Vec) ∈ W := by
      have := hB _ he0
      rwa [B_mulVec] at this
    rw [Submodule.eq_top_iff']
    intro w
    have := W.add_mem (W.smul_mem (w 0) he0) (W.smul_mem (w 1) he1)
    convert this using 1
    funext i; fin_cases i <;> simp
  · rintro ⟨c, hc⟩
    have k1 := hc (0, true, false) (0, false, true)
    have k2 := hc (0, false, true) (0, true, false)
    have e : OMA.S_mo_282082.lorentzMul (0, false, true) (0, true, false) =
        OMA.S_mo_282082.lorentzMul (0, true, false) (0, false, true) := by
      simp [OMA.S_mo_282082.lorentzMul]
    rw [e] at k2
    have k := congrFun (congrFun (k1.trans k2.symm) 0) 1
    simp [Fb, A, B, Matrix.mul_apply, Fin.sum_univ_two] at k
    have h1 := (c (0, true, false)).ne_zero
    have h2 := (c (0, false, true)).ne_zero
    have h3 : (2 : ℂ) * (c (0, true, false) * c (0, false, true)) = 0 := by
      linear_combination k
    simp [h1, h2] at h3
