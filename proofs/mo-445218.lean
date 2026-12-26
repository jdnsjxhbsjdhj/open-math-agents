import OMAStatements.S_mo_445218
import Mathlib
open Cardinal
namespace OMA_Helpers

theorem card_le {A X : Type} [MetricSpace X] (f : A → X) (hf : DenseRange f) (hA : #A ≤ 𝔠) :
    #X ≤ 𝔠 := by
  have h (x : X) : ∃ u : ℕ → A, Filter.Tendsto (fun n => f (u n)) Filter.atTop (nhds x) := by
    obtain ⟨u, hu, hx⟩ := mem_closure_iff_seq_limit.1 (hf x)
    choose g hg using hu
    exact ⟨g, by simpa [hg] using hx⟩
  choose u hu using h
  have hinj : Function.Injective u := by
    intro x y hxy
    have hx := hu x
    rw [hxy] at hx
    exact tendsto_nhds_unique hx (hu y)
  refine (mk_le_of_injective hinj).trans ?_
  rw [← power_def, mk_nat, ← continuum_power_aleph0]
  exact power_le_power_right hA

theorem card_Cp (p : ℕ) [Fact p.Prime] : #ℂ_[p] = 𝔠 := by
  apply le_antisymm
  · refine card_le _ (UniformSpace.Completion.denseRange_coe (α := PadicAlgCl p)) ?_
    refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans ?_
    refine max_le ?_ aleph0_le_continuum
    refine card_le (fun q : ℚ => (q : ℚ_[p])) (Padic.denseRange_ratCast p) ?_
    simpa using aleph0_le_continuum
  · exact continuum_le_cardinal_of_nontriviallyNormedField ℂ_[p]

theorem exists_equiv {K : Type} [Field K] [CharZero K] [IsAlgClosed K] (hK : ℵ₀ < #K) (a b : K)
    (ha : Transcendental ℚ a) (hb : Transcendental ℚ b) : ∃ σ : K ≃+* K, σ a = b := by
  have key : ∀ a : K, Transcendental ℚ a →
      ∃ s : Set K, a ∈ s ∧ IsTranscendenceBasis ℚ ((↑) : s → K) ∧ #s = #K := by
    intro a ha
    obtain ⟨t, h1, h2⟩ := exists_isTranscendenceBasis_superset (R := ℚ) (s := {a})
      (algebraicIndependent_unique_type_iff.mpr ha)
    refine ⟨t, by simpa using h1, h2, ?_⟩
    exact (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt' _ h2
      (by simp) hK).symm
  obtain ⟨s, has, hs, cs⟩ := key a ha
  obtain ⟨t, hbt, ht, ct⟩ := key b hb
  obtain ⟨e0⟩ := Cardinal.eq.1 (cs.trans ct.symm)
  classical
  let e : s ≃ t := e0.trans (Equiv.swap (e0 ⟨a, has⟩) ⟨b, hbt⟩)
  have he : e ⟨a, has⟩ = ⟨b, hbt⟩ := by simp [e]
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis _ ht
  let E : Algebra.adjoin ℚ (Set.range ((↑) : s → K)) ≃+*
      Algebra.adjoin ℚ (Set.range ((↑) : t → K)) :=
    (hs.1.aevalEquiv.symm.trans
      ((MvPolynomial.renameEquiv ℚ e).trans ht.1.aevalEquiv)).toRingEquiv
  have h1 := IsAlgClosure.equivOfEquiv_algebraMap K K E
    (hs.1.aevalEquiv (MvPolynomial.X ⟨a, has⟩))
  refine ⟨IsAlgClosure.equivOfEquiv K K E, ?_⟩
  simpa [E, he] using h1

theorem exists_two (p : ℕ) [Fact p.Prime] : ∃ j₁ j₂ : ℂ_[p],
    Transcendental ℚ j₁ ∧ Transcendental ℚ j₂ ∧ ‖j₁‖ ≤ 1 ∧ 1 < ‖j₂‖ := by
  obtain ⟨t, ht⟩ : ∃ t : ℂ_[p], Transcendental ℚ t := by
    by_contra h
    simp only [Transcendental, not_exists, not_not] at h
    have h1 := Algebraic.cardinalMk_le_max ℚ ℂ_[p]
    rw [Cardinal.mk_congr (Equiv.subtypeUnivEquiv h), card_Cp] at h1
    simp only [mk_eq_aleph0, max_self] at h1
    exact absurd h1 (not_le.2 aleph0_lt_continuum)
  rcases le_or_gt ‖t‖ 1 with h | h
  · refine ⟨t, t + ((p : ℂ_[p]) ^ 2)⁻¹, ht, fun h' => ht ?_, h, ?_⟩
    · have h2 : IsAlgebraic ℚ (((p : ℂ_[p]) ^ 2)⁻¹) := ((isAlgebraic_natCast p).pow 2).inv
      simpa using h'.sub h2
    · have hp : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
        have := PadicComplex.norm_extends' p (p : ℚ_[p])
        rw [Padic.norm_p] at this
        rw [← this]
        simp
      have h2 : ‖((p : ℂ_[p]) ^ 2)⁻¹‖ = (p : ℝ) ^ 2 := by simp [hp]
      have h3 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
      have h4 := norm_sub_le (t + ((p : ℂ_[p]) ^ 2)⁻¹) t
      rw [add_sub_cancel_left, h2] at h4
      nlinarith
  · refine ⟨t⁻¹, t, fun h' => ht ?_, ht, ?_, h⟩
    · simpa using h'.inv
    · rw [norm_inv]
      exact inv_le_one_of_one_le₀ h.le

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_445218.main := by
  intro p _
  have hK : ℵ₀ < #ℂ_[p] := by
    rw [OMA_Helpers.card_Cp]
    exact aleph0_lt_continuum
  have ha := OMA_Helpers.exists_equiv hK
  obtain ⟨j₁, j₂, h1, h2, h3, h4⟩ := OMA_Helpers.exists_two p
  refine ⟨ha, ⟨j₁, j₂, h1, h2, h3, h4⟩, fun j hj => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨σ, hσ⟩ := ha j j₁ hj h1
    exact ⟨σ, hσ ▸ h3⟩
  · obtain ⟨σ, hσ⟩ := ha j j₂ hj h2
    exact ⟨σ, hσ ▸ h4⟩
  · refine IsAlgClosed.ringEquiv_of_equiv_of_charZero hK (Cardinal.eq.1 ?_)
    rw [OMA_Helpers.card_Cp, Cardinal.mk_complex]
