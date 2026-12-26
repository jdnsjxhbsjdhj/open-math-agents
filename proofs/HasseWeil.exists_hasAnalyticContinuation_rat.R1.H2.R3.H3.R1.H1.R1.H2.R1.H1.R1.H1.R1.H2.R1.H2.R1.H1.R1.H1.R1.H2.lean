import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# A character of the stabiliser of a line

The orbit of the first line consists of the two given lines. Restriction
to its stabiliser gives a character and its conjugate. If they were equal,
an eigenline of a coset representative would be stable under the group.
-/

namespace Monomial

open scoped Classical

private abbrev V := Fin 2 → ℂ

variable {G : Type} [Group G]

private lemma stabiliser (A : G →* Module.End ℂ V) (u : V) (hu : u ≠ 0) :
    ∃ H : Subgroup G, (∀ g : G, g ∈ H ↔ ∃ z : ℂ, A g u = z • u) ∧
      ∃ χ : H →* ℂ, ∀ h : H, A (h : G) u = χ h • u := by
  let H : Subgroup G :=
    { carrier := {g | ∃ z : ℂ, A g u = z • u}
      one_mem' := ⟨1, by rw [map_one, Module.End.one_apply, one_smul]⟩
      mul_mem' := by
        rintro g h ⟨a, ha⟩ ⟨b, hb⟩
        refine ⟨b * a, ?_⟩
        rw [map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul]
      inv_mem' := by
        rintro g ⟨a, ha⟩
        have h : u = a • A (g⁻¹) u := by
          calc
            u = A (g⁻¹) (A g u) := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
            _ = _ := by rw [ha, map_smul]
        have hn : a ≠ 0 := by
          intro hz
          rw [hz, zero_smul] at h
          exact hu h
        exact ⟨a⁻¹, (eq_inv_smul_iff₀ hn).mpr h.symm⟩ }
  have he (g : H) : ∃ z : ℂ, A (g : G) u = z • u := g.property
  choose ψ hψ using he
  have h1 : ψ 1 = 1 := by
    apply smul_left_injective ℂ hu
    change ψ 1 • u = (1 : ℂ) • u
    rw [← hψ, Subgroup.coe_one, map_one, Module.End.one_apply, one_smul]
  have hm (g h : H) : ψ (g * h) = ψ g * ψ h := by
    apply smul_left_injective ℂ hu
    change ψ (g * h) • u = (ψ g * ψ h) • u
    rw [← hψ (g * h), Subgroup.coe_mul, map_mul, Module.End.mul_apply,
      hψ h, map_smul, hψ g, smul_smul, mul_comm]
  let χ : H →* ℂ := { toFun := ψ, map_one' := h1, map_mul' := hm }
  exact ⟨H, fun _ => Iff.rfl, χ, hψ⟩

private lemma distinct (A : G →* Module.End ℂ V) (b : Module.Basis (Fin 2) ℂ V)
    (hirr : ∀ v : V, v ≠ 0 → ∃ g : G, ∀ a : ℂ, A g v ≠ a • v)
    {H : Subgroup G} [H.Normal] (r : G) (χ : H →* ℂ)
    (cover : ∀ g : G, g ∉ H → r * g ∈ H)
    (h₀ : ∀ h : H, A (h : G) (b 0) = χ h • b 0)
    (h₁ : ∀ h : H, A (h : G) (b 1) = χ (MulAut.conjNormal r h) • b 1) :
    ∃ h : H, χ h ≠ χ (MulAut.conjNormal r h) := by
  by_contra! heq
  have scalar (h : H) (v : V) : A (h : G) v = χ h • v := by
    have hs : A (h : G) = χ h • (1 : Module.End ℂ V) := by
      apply b.ext
      intro i
      change A (h : G) (b i) = χ h • b i
      have hi : i = 0 ∨ i = 1 := by omega
      rcases hi with rfl | rfl
      · exact h₀ h
      · rw [h₁ h, heq h]
    exact congrArg (fun B : Module.End ℂ V => B v) hs
  obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (A (r⁻¹))
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  obtain ⟨g, hg⟩ := hirr v hv.2
  by_cases h : g ∈ H
  · exact hg (χ ⟨g, h⟩) (scalar ⟨g, h⟩ v)
  let k : H := ⟨r * g, cover g h⟩
  apply hg (χ k * μ)
  calc
    A g v = A (r⁻¹ * (k : G)) v := by
      exact congrArg (fun x => A x v) (inv_mul_cancel_left r g).symm
    _ = _ := by
      rw [map_mul, Module.End.mul_apply, scalar k, map_smul, hv.apply_eq_smul, smul_smul]

private lemma describe (A : G →* Module.End ℂ V) (b : Module.Basis (Fin 2) ℂ V)
    (hirr : ∀ v : V, v ≠ 0 → ∃ g : G, ∀ a : ℂ, A g v ≠ a • v)
    (orbit : ∀ g : G, (∃ a : ℂ, A g (b 0) = a • b 0) ∨ (∃ a : ℂ, A g (b 0) = a • b 1)) :
    ∃ (H : Subgroup G) (_ : H.Normal) (r : G) (χ : H →* ℂ),
      H.index = 2 ∧ r ∉ H ∧ (∃ h : H, χ h ≠ χ (MulAut.conjNormal r h)) ∧
      ∀ g : G, LinearMap.trace ℂ V (A g) =
        if hg : g ∈ H then χ ⟨g, hg⟩ + χ (MulAut.conjNormal r (⟨g, hg⟩ : H)) else 0 := by
  obtain ⟨H, hH, χ, h₀⟩ := stabiliser A (b 0) (b.ne_zero 0)
  obtain ⟨s, hs⟩ := hirr (b 0) (b.ne_zero 0)
  have hsH : s ∉ H := by
    intro h
    obtain ⟨a, ha⟩ := (hH s).mp h
    exact hs a ha
  have hr : s⁻¹ ∉ H := fun h => hsH (H.inv_mem_iff.mp h)
  have swap (g : G) (hg : g ∉ H) : ∃ a : ℂ, A g (b 0) = a • b 1 :=
    (orbit g).resolve_left (fun h => hg ((hH g).mpr h))
  obtain ⟨a, ha⟩ := swap s hsH
  have ha0 : a ≠ 0 := by
    intro h
    apply hs 0
    rw [ha, h, zero_smul, zero_smul]
  have hb : b 1 = a⁻¹ • A s (b 0) := (eq_inv_smul_iff₀ ha0).mpr ha.symm
  have cover (g : G) (hg : g ∉ H) : s⁻¹ * g ∈ H := by
    obtain ⟨c, hc⟩ := swap g hg
    apply (hH _).mpr
    refine ⟨c * a⁻¹, ?_⟩
    rw [map_mul, Module.End.mul_apply, hc, hb, map_smul, map_smul,
      ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, mul_smul]
  have hind : H.index = 2 := by
    refine Subgroup.index_eq_two_iff_exists_notMem_and'.mpr ⟨s⁻¹, hr, ?_⟩
    intro g
    by_cases h : g ∈ H
    · exact Or.inr h
    · exact Or.inl (cover g h)
  letI hN : H.Normal := Subgroup.normal_of_index_eq_two hind
  have h₁ (h : H) : A (h : G) (b 1) = χ (MulAut.conjNormal s⁻¹ h) • b 1 := by
    have hm : (h : G) * s = s * ((MulAut.conjNormal s⁻¹ h : H) : G) := by
      rw [MulAut.conjNormal_apply, inv_inv, ← mul_assoc, mul_inv_cancel_left]
    rw [hb, map_smul, ← Module.End.mul_apply, ← map_mul, hm, map_mul,
      Module.End.mul_apply, h₀, map_smul, smul_comm]
  refine ⟨H, hN, s⁻¹, χ, hind, hr, distinct A b hirr s⁻¹ χ cover h₀ h₁, ?_⟩
  intro g
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace_fin_two,
    LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  by_cases hg : g ∈ H
  · rw [dif_pos hg, h₀ ⟨g, hg⟩, h₁ ⟨g, hg⟩]
    simp [Finsupp.smul_apply]
  · obtain ⟨c, hc⟩ := swap g hg
    have hgs : g * s ∈ H := (Subgroup.mul_mem_iff_of_index_two hind).mpr (iff_of_false hg hsH)
    obtain ⟨d, hd⟩ := (hH _).mp hgs
    have hgv : A g (b 1) = (a⁻¹ * d) • b 0 := by
      rw [hb, map_smul, ← Module.End.mul_apply, ← map_mul, hd, smul_smul]
    rw [dif_neg hg, hc, hgv]
    simp [Finsupp.smul_apply, Finsupp.single_apply]

/-- The trace is induced from a character of a subgroup of index two,
and that character differs from its conjugate. -/
theorem induce (ρ : G →* Matrix.GeneralLinearGroup (Fin 2) ℂ)
    (hirr : ∀ v : Fin 2 → ℂ, v ≠ 0 →
      ∃ σ : G, ∀ a : ℂ, (ρ σ).1.mulVec v ≠ a • v)
    (hpair : let Γ := MonoidHom.range ρ
      ∃ u v : Fin 2 → ℂ, LinearIndependent ℂ ![u, v] ∧ ∀ g : Γ,
      ((∃ z : ℂ, g.val.val.mulVec u = z • u) ∨ (∃ z : ℂ, g.val.val.mulVec u = z • v)) ∧
      ((∃ z : ℂ, g.val.val.mulVec v = z • u) ∨ (∃ z : ℂ, g.val.val.mulVec v = z • v))) :
    ∃ (H : Subgroup G) (_ : H.Normal) (r : G) (χ : H →* ℂ),
      H.index = 2 ∧ r ∉ H ∧ (∃ h : H, χ h ≠ χ (MulAut.conjNormal r h)) ∧
      ∀ g : G, (ρ g).val.trace =
        if hg : g ∈ H then χ ⟨g, hg⟩ + χ (MulAut.conjNormal r (⟨g, hg⟩ : H)) else 0 := by
  obtain ⟨u, v, huv, horbit⟩ := hpair
  let b : Module.Basis (Fin 2) ℂ V := basisOfPiSpaceOfLinearIndependent huv
  have hb : ⇑b = ![u, v] := coe_basisOfPiSpaceOfLinearIndependent huv
  have hu : b 0 = u := congrFun hb 0
  have hv : b 1 = v := congrFun hb 1
  let A : G →* Module.End ℂ V :=
    { toFun := fun g => Matrix.toLin' (ρ g).val
      map_one' := by
        change Matrix.toLin' (ρ 1).val = (1 : Module.End ℂ V)
        rw [map_one, Units.val_one, Matrix.toLin'_one, Module.End.one_eq_id]
      map_mul' := by
        intro g h
        change Matrix.toLin' (ρ (g * h)).val = Matrix.toLin' (ρ g).val * Matrix.toLin' (ρ h).val
        rw [map_mul, Units.val_mul, Matrix.toLin'_mul, Module.End.mul_eq_comp] }
  have orbit (g : G) : (∃ a : ℂ, A g (b 0) = a • b 0) ∨ (∃ a : ℂ, A g (b 0) = a • b 1) := by
    rw [hu, hv]
    exact (horbit ⟨ρ g, g, rfl⟩).1
  obtain ⟨H, hN, r, χ, hind, hr, hne, ht⟩ := describe A b hirr orbit
  refine ⟨H, hN, r, χ, hind, hr, hne, ?_⟩
  intro g
  rw [← Matrix.trace_toLin'_eq]
  exact ht g

end Monomial

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  fun G _ => Monomial.induce (G := G)
