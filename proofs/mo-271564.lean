import OMAStatements.S_mo_271564

open OMA.S_mo_271564

namespace OMA.P271564

section algebra

variable {V₀ V₁ V₂ : Type} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]

/-- a splitting whose first part takes values in a complement of the kernel -/
theorem good_splitting {A : V₀ →L[ℂ] V₁} {B : V₁ →L[ℂ] V₂} (hBA : B ∘L A = 0)
    [FiniteDimensional ℂ (LinearMap.ker A.toLinearMap)] (h : IsSplitExact A B) :
    ∃ (p : V₀ →L[ℂ] V₀) (h₁ : V₁ →L[ℂ] V₀) (h₂ : V₂ →L[ℂ] V₁),
      (∀ x, A (p x) = 0) ∧ (∀ x, A x = 0 → p x = x) ∧ (∀ y, p (h₁ y) = 0) ∧
      (∀ x, h₁ (A x) + p x = x) ∧ ∀ y, A (h₁ y) + h₂ (B y) = y := by
  obtain ⟨g₁, g₂, hg⟩ := h
  obtain ⟨f, hf⟩ := Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.ker A.toLinearMap)
  let p : V₀ →L[ℂ] V₀ := (LinearMap.ker A.toLinearMap).subtypeL ∘L f
  have p1 : ∀ x, A (p x) = 0 := fun x => (f x).2
  have p2 : ∀ x, A x = 0 → p x = x := fun x hx => congrArg Subtype.val (hf ⟨x, hx⟩)
  have hg' : ∀ y, A (g₁ y) + g₂ (B y) = y := fun y => congrArg (fun F : V₁ →L[ℂ] V₁ => F y) hg
  have hBA' : ∀ x, B (A x) = 0 := fun x => congrArg (fun F : V₀ →L[ℂ] V₂ => F x) hBA
  have p3 : ∀ y, p (g₁ y - p (g₁ y)) = 0 := fun y => by
    rw [map_sub, p2 _ (p1 _), sub_self]
  refine ⟨p, g₁ - p ∘L g₁, g₂, p1, p2, p3, fun x => ?_, fun y => ?_⟩
  · show g₁ (A x) - p (g₁ (A x)) + p x = x
    have h1 : A (g₁ (A x) - x) = 0 := by
      have h2 := hg' (A x)
      rw [hBA', map_zero, add_zero] at h2
      rw [map_sub, h2, sub_self]
    have h3 := p2 _ h1
    rw [map_sub] at h3
    have h4 : g₁ (A x) - p (g₁ (A x)) + p x = g₁ (A x) - (p (g₁ (A x)) - p x) := by abel
    rw [h4, h3]
    abel
  · show A (g₁ y - p (g₁ y)) + g₂ (B y) = y
    rw [map_sub, p1, sub_zero]
    exact hg' y

/-- if both operators are invertible, the kernel is the image of the old kernel -/
theorem kernel_image {A A' : V₀ →L[ℂ] V₁} {B' : V₁ →L[ℂ] V₂} (hBA : B' ∘L A' = 0)
    {p : V₀ →L[ℂ] V₀} {h₁ : V₁ →L[ℂ] V₀} {h₂ : V₂ →L[ℂ] V₁}
    (p1 : ∀ x, A (p x) = 0) (p2 : ∀ x, A x = 0 → p x = x) (p3 : ∀ y, p (h₁ y) = 0)
    (hQ : IsUnit (h₁ ∘L A' + p : V₀ →L[ℂ] V₀)) (hP : IsUnit (A' ∘L h₁ + h₂ ∘L B' : V₁ →L[ℂ] V₁)) :
    Submodule.map (Ring.inverse (h₁ ∘L A' + p : V₀ →L[ℂ] V₀)).toLinearMap (LinearMap.ker A.toLinearMap) =
      LinearMap.ker A'.toLinearMap := by
  have q1 : ∀ x, (h₁ ∘L A' + p : V₀ →L[ℂ] V₀) (Ring.inverse (h₁ ∘L A' + p : V₀ →L[ℂ] V₀) x) = x := fun x =>
    congrArg (fun F : V₀ →L[ℂ] V₀ => F x) (Ring.mul_inverse_cancel _ hQ)
  have q2 : ∀ x, Ring.inverse (h₁ ∘L A' + p : V₀ →L[ℂ] V₀) ((h₁ ∘L A' + p : V₀ →L[ℂ] V₀) x) = x := fun x =>
    congrArg (fun F : V₀ →L[ℂ] V₀ => F x) (Ring.inverse_mul_cancel _ hQ)
  have r2 : ∀ y, Ring.inverse (A' ∘L h₁ + h₂ ∘L B' : V₁ →L[ℂ] V₁) ((A' ∘L h₁ + h₂ ∘L B' : V₁ →L[ℂ] V₁) y) = y :=
    fun y => congrArg (fun F : V₁ →L[ℂ] V₁ => F y) (Ring.inverse_mul_cancel _ hP)
  have hBA' : ∀ x, B' (A' x) = 0 := fun x => congrArg (fun F : V₀ →L[ℂ] V₂ => F x) hBA
  ext v
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : A k = 0 := hk
    show A' (Ring.inverse (h₁ ∘L A' + p : V₀ →L[ℂ] V₀) k) = 0
    set v := Ring.inverse (h₁ ∘L A' + p : V₀ →L[ℂ] V₀) k
    have e1 : h₁ (A' v) + p v = k := q1 k
    have e2 : p v = k := by
      have e3 := congrArg p e1
      rw [map_add, p3, zero_add, p2 _ (p1 _), p2 _ hk'] at e3
      exact e3
    have e4 : h₁ (A' v) = 0 := by
      rw [e2] at e1
      exact add_eq_right.1 e1
    have e5 : (A' ∘L h₁ + h₂ ∘L B' : V₁ →L[ℂ] V₁) (A' v) = 0 := by
      show A' (h₁ (A' v)) + h₂ (B' (A' v)) = 0
      rw [e4, hBA', map_zero, map_zero, add_zero]
    have e6 := r2 (A' v)
    rw [e5, map_zero] at e6
    exact e6.symm
  · intro hv
    have hv' : A' v = 0 := hv
    refine ⟨p v, p1 v, ?_⟩
    have e1 : (h₁ ∘L A' + p : V₀ →L[ℂ] V₀) v = p v := by
      show h₁ (A' v) + p v = p v
      rw [hv', map_zero, zero_add]
    have e2 := q2 v
    rw [e1] at e2
    exact e2

end algebra

section family

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
  {V₀ V₁ V₂ : Type} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [CompleteSpace V₀]
  [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
  {n : WithTop ℕ∞} {D₀ : E → V₀ →L[ℂ] V₁} {D₁ : E → V₁ →L[ℂ] V₂}

theorem frame (hS : IsOpen S) (hD₀ : ContDiffOn ℝ n D₀ S) (hD₁ : ContDiffOn ℝ n D₁ S)
    (hc : ∀ J ∈ S, D₁ J ∘L D₀ J = 0) {J₀ : E} (hJ₀ : J₀ ∈ S)
    (hf : FiniteDimensional ℂ (LinearMap.ker (D₀ J₀).toLinearMap)) (hx : IsSplitExact (D₀ J₀) (D₁ J₀)) :
    ∃ U ⊆ S, IsOpen U ∧ J₀ ∈ U ∧ ∃ s : Fin (Module.finrank ℂ (LinearMap.ker (D₀ J₀).toLinearMap)) → E → V₀,
      (∀ i, ContDiffOn ℝ n (s i) U) ∧
      ∀ J ∈ U, LinearIndependent ℂ (fun i => s i J) ∧
        Submodule.span ℂ (Set.range fun i => s i J) = LinearMap.ker (D₀ J).toLinearMap := by
  obtain ⟨p, h₁, h₂, p1, p2, p3, hQ, hP⟩ := good_splitting (hc _ hJ₀) hx
  let Q : E → V₀ →L[ℂ] V₀ := fun J => h₁ ∘L D₀ J + p
  let P : E → V₁ →L[ℂ] V₁ := fun J => D₀ J ∘L h₁ + h₂ ∘L D₁ J
  have Q0 : Q J₀ = 1 := by
    ext x
    exact hQ x
  have P0 : P J₀ = 1 := by
    ext y
    exact hP y
  have hQs : ContDiffOn ℝ n Q S := by
    have h : ContDiffOn ℝ n (fun J => (ContinuousLinearMap.compL ℂ V₀ V₁ V₀ h₁).restrictScalars ℝ (D₀ J)) S :=
      (ContinuousLinearMap.contDiff _).comp_contDiffOn hD₀
    exact h.add contDiffOn_const
  have hPc : ContinuousOn P S :=
    (hD₀.continuousOn.clm_comp continuousOn_const).add (continuousOn_const.clm_comp hD₁.continuousOn)
  let U₁ : Set E := S ∩ Q ⁻¹' {F | IsUnit F}
  let U₂ : Set E := S ∩ P ⁻¹' {F | IsUnit F}
  have hU₁ : IsOpen U₁ := hQs.continuousOn.isOpen_inter_preimage hS Units.isOpen
  have hU₂ : IsOpen U₂ := hPc.isOpen_inter_preimage hS Units.isOpen
  let b := Module.finBasis ℂ (LinearMap.ker (D₀ J₀).toLinearMap)
  refine ⟨U₁ ∩ U₂, fun J hJ => hJ.1.1, hU₁.inter hU₂,
    ⟨⟨hJ₀, by show IsUnit (Q J₀); rw [Q0]; exact isUnit_one⟩, ⟨hJ₀, by show IsUnit (P J₀); rw [P0]; exact isUnit_one⟩⟩,
    fun i J => Ring.inverse (Q J) (b i : V₀), ?_, ?_⟩
  · intro i J hJ
    have hu : IsUnit (Q J) := hJ.1.2
    obtain ⟨u, hu⟩ := hu
    have h1 : ContDiffAt ℝ n (Ring.inverse : (V₀ →L[ℂ] V₀) → V₀ →L[ℂ] V₀) (Q J) := by
      rw [← hu]
      exact (contDiffAt_ringInverse ℂ u).restrict_scalars ℝ
    have h2 : ContDiffAt ℝ n Q J := (hQs J hJ.1.1).contDiffAt (hS.mem_nhds hJ.1.1)
    have h3 : ContDiffAt ℝ n (fun J => Ring.inverse (Q J)) J := ContDiffAt.comp J h1 h2
    have h4 : ContDiffAt ℝ n (fun J => (ContinuousLinearMap.apply ℂ V₀ (b i : V₀)).restrictScalars ℝ
        (Ring.inverse (Q J))) J := (ContinuousLinearMap.contDiff _).contDiffAt.comp J h3
    exact h4.contDiffWithinAt
  · intro J hJ
    have hu : IsUnit (Q J) := hJ.1.2
    have hinj : Function.Injective ⇑(Ring.inverse (Q J) : V₀ →L[ℂ] V₀) := by
      intro x y hxy
      have e : ∀ x, Q J (Ring.inverse (Q J) x) = x := fun x =>
        congrArg (fun F : V₀ →L[ℂ] V₀ => F x) (Ring.mul_inverse_cancel _ hu)
      rw [← e x, ← e y, hxy]
    have hb : LinearIndependent ℂ fun i => (b i : V₀) :=
      b.linearIndependent.map' (LinearMap.ker (D₀ J₀).toLinearMap).subtype (Submodule.ker_subtype _)
    refine ⟨hb.map' (Ring.inverse (Q J)).toLinearMap (LinearMap.ker_eq_bot.2 hinj), ?_⟩
    rw [← kernel_image (A := D₀ J₀) (hc J hJ.1.1) p1 p2 p3 hu hJ.2.2]
    have h5 : Submodule.span ℂ (Set.range fun i => (b i : V₀)) = LinearMap.ker (D₀ J₀).toLinearMap := by
      have h6 := congrArg (Submodule.map (LinearMap.ker (D₀ J₀).toLinearMap).subtype) b.span_eq
      rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at h6
      exact h6
    refine Eq.trans ?_ (congrArg (Submodule.map (Ring.inverse (Q J) : V₀ →L[ℂ] V₀).toLinearMap) h5)
    rw [Submodule.map_span, ← Set.range_comp]
    rfl

end family

end OMA.P271564

theorem OMA.solution : type_of% @OMA.S_mo_271564.main := by
  intro E _ _ S hS hS' V₀ V₁ V₂ _ _ _ _ _ _ _ _ n D₀ D₁ hD₀ hD₁ hc hf hx
  have key := fun J hJ => OMA.P271564.frame hS hD₀ hD₁ hc hJ (hf J hJ) (hx J hJ)
  let d : E → ℕ := fun J => Module.finrank ℂ (LinearMap.ker (D₀ J).toLinearMap)
  have hd : ContinuousOn d S := by
    intro J hJ
    obtain ⟨U, -, hU, hJU, s, -, h⟩ := key J hJ
    have h1 : ∀ J' ∈ U, d J' = d J := by
      intro J' hJ'
      obtain ⟨h2, h3⟩ := h J' hJ'
      have h4 := finrank_span_eq_card h2
      rw [h3, Fintype.card_fin] at h4
      exact h4
    have h5 : d =ᶠ[nhds J] fun _ => d J := Filter.eventually_of_mem (hU.mem_nhds hJU) h1
    exact (continuousAt_const.congr h5.symm).continuousWithinAt
  rcases S.eq_empty_or_nonempty with rfl | ⟨J₁, hJ₁⟩
  · exact ⟨0, fun J hJ => absurd hJ (Set.notMem_empty J), fun J hJ => absurd hJ (Set.notMem_empty J)⟩
  · have h : ∀ J ∈ S, d J = d J₁ := fun J hJ => hS'.constant hd hJ hJ₁
    refine ⟨d J₁, h, fun J hJ => ?_⟩
    rw [← h J hJ]
    exact key J hJ
