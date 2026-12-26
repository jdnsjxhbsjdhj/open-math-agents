import OMAStatements.S_mo_417445
import Mathlib

namespace OMA_Helpers
open Metric unitInterval

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The cone map from the cylinder over the sphere to the closed ball. -/
def cone (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    C(I × sphere (0 : E) 1, closedBall (0 : E) 1) where
  toFun p := ⟨(1 - (p.1 : ℝ)) • (p.2 : E), by
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    have h3 : ‖(p.2 : E)‖ = 1 := by simpa using p.2.2
    rw [mem_closedBall_zero_iff, norm_smul, h3, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith⟩
  continuous_toFun := by fun_prop

lemma cone_coe (u : I) (x : sphere (0 : E) 1) :
    (cone E (u, x) : E) = (1 - (u : ℝ)) • (x : E) := rfl

lemma cone_norm (u : I) (x : sphere (0 : E) 1) : ‖(cone E (u, x) : E)‖ = 1 - (u : ℝ) := by
  have h2 := u.2.2
  have h3 : ‖(x : E)‖ = 1 := by simpa using x.2
  rw [cone_coe, norm_smul, h3, Real.norm_eq_abs, abs_of_nonneg (by linarith), mul_one]

lemma cone_zero (x : sphere (0 : E) 1) : cone E (0, x) = ⟨x, sphere_subset_closedBall x.2⟩ := by
  apply Subtype.ext
  rw [cone_coe]
  simp

lemma cone_surj [Nontrivial E] (d : closedBall (0 : E) 1) : ∃ p, cone E p = d := by
  by_cases hd : (d : E) = 0
  · obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).2 zero_le_one
    refine ⟨(1, ⟨x, hx⟩), Subtype.ext ?_⟩
    rw [cone_coe, hd]
    simp
  · have hn : ‖(d : E)‖ ≠ 0 := norm_ne_zero_iff.2 hd
    have h1 : ‖(d : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 d.2
    refine ⟨(⟨1 - ‖(d : E)‖, by linarith, by linarith [norm_nonneg (d : E)]⟩,
      ⟨‖(d : E)‖⁻¹ • (d : E), ?_⟩), Subtype.ext ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    · rw [cone_coe]
      simp [smul_smul, hn]

end OMA_Helpers

open Metric unitInterval OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_417445.main := by
  intro E _ _ _ _ B _ _ _ A hA J _ Φ hcov hbd hint hinj Y _ s att hatt
  constructor
  · rintro ⟨t, ht⟩ j
    refine ⟨t (Φ j ⟨0, by simp⟩), ⟨⟨⟨fun p => t (Φ j (cone E p)), by fun_prop⟩, ?_, ?_⟩⟩⟩
    · intro x
      change t (Φ j (cone E (0, x))) = s (att j x)
      rw [cone_zero, ← hatt, ht]
    · intro x
      change t (Φ j (cone E (1, x))) = t (Φ j ⟨0, by simp⟩)
      congr 2
      apply Subtype.ext
      rw [cone_coe]
      simp
  · intro h
    choose y hy using h
    have H := fun j => (hy j).some
    haveI : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
    haveI : CompactSpace (sphere (0 : E) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    let p : C(A ⊕ (Σ _ : J, I × sphere (0 : E) 1), B) :=
      ⟨Sum.elim (fun a => (a : B)) (fun z => Φ z.1 (cone E z.2)), by
        refine continuous_subtype_val.sumElim (continuous_sigma fun j => ?_)
        exact (Φ j).continuous.comp (cone E).continuous⟩
    let F : C(A ⊕ (Σ _ : J, I × sphere (0 : E) 1), Y) :=
      ⟨Sum.elim s (fun z => H z.1 z.2), by
        refine s.continuous.sumElim (continuous_sigma fun j => ?_)
        exact (H j).continuous⟩
    have hsurj : Function.Surjective p := by
      intro b
      rcases hcov b with hb | ⟨j, d, rfl⟩
      · exact ⟨Sum.inl ⟨b, hb⟩, rfl⟩
      · obtain ⟨q, rfl⟩ := cone_surj d
        exact ⟨Sum.inr ⟨j, q⟩, rfl⟩
    have hq : Topology.IsQuotientMap p :=
      p.continuous.isClosedMap.isQuotientMap p.continuous hsurj
    have key : ∀ (a : A) j (u : I) (x : sphere (0 : E) 1),
        (a : B) = Φ j (cone E (u, x)) → s a = H j (u, x) := by
      intro a j u x hax
      have hu : u = 0 := by
        by_contra hu
        have hpos : 0 < (u : ℝ) := unitInterval.pos_iff_ne_zero.2 hu
        exact hint j (cone E (u, x)) (by rw [cone_norm]; linarith) (hax ▸ a.2)
      subst hu
      rw [cone_zero, ← hatt] at hax
      rw [Subtype.ext hax, (H j).apply_zero]
      rfl
    have hF : Function.FactorsThrough F p := by
      rintro (a | ⟨j, u, x⟩) (b | ⟨k, v, z⟩) hab
      · exact congrArg s (Subtype.ext hab)
      · exact key a k v z hab
      · exact (key b j u x hab.symm).symm
      · change Φ j (cone E (u, x)) = Φ k (cone E (v, z)) at hab
        change H j (u, x) = H k (v, z)
        by_cases hm : Φ j (cone E (u, x)) ∈ A
        · rw [← key ⟨_, hm⟩ j u x rfl, ← key ⟨_, hm⟩ k v z hab]
        · have lt : ∀ i (d : closedBall (0 : E) 1), Φ i d ∉ A → ‖(d : E)‖ < 1 := by
            intro i d hd
            have h1 : ‖(d : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 d.2
            exact lt_of_le_of_ne h1 fun h => hd (hbd i d h)
          obtain ⟨rfl, hd⟩ := hinj j k _ _ (lt _ _ hm) (lt _ _ (hab ▸ hm)) hab
          have huv : u = v := by
            have := congrArg (fun d : closedBall (0 : E) 1 => ‖(d : E)‖) hd
            simp only [cone_norm] at this
            exact Subtype.ext (by linarith)
          subst huv
          by_cases hu : u = 1
          · subst hu
            rw [(H j).apply_one, (H j).apply_one]
            rfl
          · have hne : (1 - (u : ℝ)) ≠ 0 := fun h0 => hu (Subtype.ext (by
              simp only [Set.Icc.coe_one]; linarith))
            have h2 := congrArg (fun d : closedBall (0 : E) 1 => (d : E)) hd
            simp only [cone_coe] at h2
            rw [Subtype.ext (smul_right_injective E hne h2)]
    refine ⟨hq.lift F hF, fun a => ?_⟩
    exact DFunLike.congr_fun (hq.lift_comp F hF) (Sum.inl a)
