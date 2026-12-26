import OMAStatements.S_mo_432196

namespace OMA.Proof_mo_432196

open OMA.S_mo_432196

variable (G : Type) [Group G]

lemma leftReg_apply (g : G) (f : G → ℂ) (x : G) : leftReg G g f x = f (g⁻¹ * x) := rfl

/-- Right translation, a monoid hom into the endomorphisms. -/
noncomputable def rightReg : G →* Module.End ℂ (G → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (fun x : G => x * g)
  map_one' := by
    ext f x; simp [LinearMap.funLeft_apply]
  map_mul' g h := by
    ext f x
    simp [LinearMap.funLeft_apply, Module.End.mul_apply, mul_assoc]

lemma rightReg_apply (g : G) (f : G → ℂ) (x : G) : rightReg G g f x = f (x * g) := rfl

noncomputable def Phi : MonoidAlgebra ℂ G →ₐ[ℂ] Module.End ℂ (G → ℂ) :=
  MonoidAlgebra.lift ℂ (Module.End ℂ (G → ℂ)) G (rightReg G)

lemma Phi_apply [Fintype G] (a : MonoidAlgebra ℂ G) (f : G → ℂ) (x : G) :
    Phi G a f x = ∑ y, a.coeff y * f (x * y) := by
  unfold Phi
  rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [LinearMap.sum_apply, Finset.sum_apply]
  rfl

lemma delta_eq (z : G) [DecidableEq G] :
    (fun x : G => if z = x then (1 : ℂ) else 0) =
      leftReg G z (fun x : G => if (1 : G) = x then (1 : ℂ) else 0) := by
  funext x
  rw [leftReg_apply]
  by_cases h : z = x
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h1
    exact h (inv_mul_eq_one.1 h1.symm)

end OMA.Proof_mo_432196

open OMA.Proof_mo_432196 OMA.S_mo_432196 in
theorem OMA.solution : type_of% @OMA.S_mo_432196.main := by
  intro G _ _
  classical
  refine ⟨?_, ?_, ?_, ?_, Phi G, ?_, Phi_apply G, ?_⟩
  · intro f
    constructor
    · intro hf
      refine ⟨f 1, funext fun x => ?_⟩
      have := congrFun (hf x) x
      rw [leftReg_apply, inv_mul_cancel] at this
      exact this.symm
    · rintro ⟨c, rfl⟩ g
      rfl
  · intro g f h
    rfl
  · intro g f
    simp only [leftReg_apply]
    exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun _ => rfl)
  · intro f hf
    funext x
    have := hf (fun y => if y = x then 1 else 0)
    simpa using this
  · intro a b hab
    ext y
    have h1 := congrArg (fun T : Module.End ℂ (G → ℂ) =>
      T (fun z => if z = 1 then (1 : ℂ) else 0) y⁻¹) hab
    simp only [Phi_apply] at h1
    have e : ∀ c : MonoidAlgebra ℂ G,
        ∑ z, c.coeff z * (if y⁻¹ * z = 1 then (1 : ℂ) else 0) = c.coeff y := by
      intro c
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hz
        rw [if_neg, mul_zero]
        intro h; apply hz
        rw [inv_mul_eq_one] at h
        exact h.symm
      · simp
    rw [e, e] at h1
    exact h1
  · intro T
    constructor
    · intro hT
      let δ : G → ℂ := fun x => if (1 : G) = x then 1 else 0
      let k : G → ℂ := T δ
      refine ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm (fun y => k y⁻¹)), ?_⟩
      apply LinearMap.ext; intro f; funext x
      rw [Phi_apply]
      simp only [MonoidAlgebra.coeff_ofCoeff, Finsupp.coe_equivFunOnFinite_symm]
      have hf := pi_eq_sum_univ f
      conv_rhs => rw [hf]
      rw [map_sum, Finset.sum_apply]
      have hz : ∀ z : G, T (fun j => if z = j then (1 : ℂ) else 0) x = k (z⁻¹ * x) := by
        intro z
        rw [delta_eq G z]
        have := congrArg (fun S : Module.End ℂ (G → ℂ) => S δ x) (hT z)
        simp only [Module.End.mul_apply] at this
        rw [this, leftReg_apply]
      simp only [map_smul, Pi.smul_apply, hz, smul_eq_mul]
      refine Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun y => ?_)
      simp only [Equiv.coe_mulLeft, mul_inv_rev, inv_mul_cancel_right]
      ring
    · rintro ⟨a, rfl⟩ g
      apply LinearMap.ext; intro f; funext x
      simp only [Module.End.mul_apply, Phi_apply, leftReg_apply, mul_assoc]
