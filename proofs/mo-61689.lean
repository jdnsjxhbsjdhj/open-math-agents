import OMAStatements.S_mo_61689
import Mathlib

open OMA.S_mo_61689 in
theorem OMA_Helpers.generic (k K : Type) [Field k] [Field K] [Algebra k K]
    (η : ZR k K) (hη : η.1 = ⊤) (U : Set (ZR k K)) (hU : IsOpen U) (hne : U.Nonempty) :
    η ∈ U := by
  obtain ⟨V, hV⟩ := hne
  induction hU with
  | basic s hs =>
    obtain ⟨x, rfl⟩ := hs
    change x ∈ η.1
    rw [hη]
    exact ValuationSubring.mem_top x
  | univ => trivial
  | inter s t _ _ hs ht => exact ⟨hs hV.1, ht hV.2⟩
  | sUnion S _ ih =>
    obtain ⟨s, hs, hVs⟩ := hV
    exact ⟨s, hs, ih s hs hVs⟩

open OMA.S_mo_61689 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_61689.main := by
  intro k K _ _ _
  let η : ZR k K := ⟨⊤, fun a => ValuationSubring.mem_top _⟩
  have hg := OMA_Helpers.generic k K η rfl
  refine ⟨⟨η, rfl, hg⟩, ?_, ?_, ?_⟩
  · have : PreirreducibleSpace (ZR k K) := ⟨by
      intro u v hu hv hu' hv'
      obtain ⟨a, _, ha⟩ := hu'
      obtain ⟨b, _, hb⟩ := hv'
      exact ⟨η, trivial, hg u hu ⟨a, ha⟩, hg v hv ⟨b, hb⟩⟩⟩
    exact { toNonempty := ⟨η⟩ }
  · rw [contractible_iff_id_nullhomotopic]
    classical
    refine ⟨η, ⟨⟨⟨fun p => if p.1 = 0 then p.2 else η, ?_⟩, ?_, ?_⟩⟩⟩
    · refine ⟨fun U hU => ?_⟩
      by_cases hne : U.Nonempty
      · have hηU := hg U hU hne
        have : (fun p : unitInterval × ZR k K => if p.1 = 0 then p.2 else η) ⁻¹' U
            = (Prod.fst ⁻¹' {0}ᶜ) ∪ (Prod.snd ⁻¹' U) := by
          ext p
          by_cases h : p.1 = 0 <;> simp [h, hηU]
        rw [this]
        exact (isOpen_compl_singleton.preimage continuous_fst).union
          (hU.preimage continuous_snd)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne]
        simp
    · intro x
      simp
    · intro x
      simp
  · constructor
    · intro hs
      refine ⟨fun x => ?_⟩
      by_contra hx
      have hx0 : x ≠ 0 := by
        rintro rfl
        exact hx isAlgebraic_zero
      let A : Subring K := (Algebra.adjoin k {x}).toSubring
      have hxA : x ∈ A := Algebra.subset_adjoin (Set.mem_singleton x)
      let y : A := ⟨x, hxA⟩
      have hI : Ideal.span {y} ≠ ⊤ := by
        intro h
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at h
        obtain ⟨⟨c, hc⟩, hc'⟩ := h
        have hc1 : (1 : K) = x * c := congrArg Subtype.val hc'
        have hc2 : c ∈ Algebra.adjoin k {x} := hc
        rw [Algebra.adjoin_singleton_eq_range_aeval] at hc2
        obtain ⟨p, hp⟩ := hc2
        have hp' : aeval x p = c := hp
        apply hx
        refine ⟨X * p - 1, fun h0 => ?_, by simp [hp', ← hc1]⟩
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      obtain ⟨B, hAB, hB⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
      have hxB : x ∈ B.nonunits := hB ⟨y, Ideal.subset_span rfl, rfl⟩
      let V : ZR k K := ⟨B, fun a => hAB ((Algebra.adjoin k {x}).algebraMap_mem a)⟩
      have hV : B = ⊤ := congrArg Subtype.val (hs.elim V η)
      have h1 : x⁻¹ ∈ B := by rw [hV]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_nonunits_iff] at hxB
      rw [← ValuationSubring.valuation_le_one_iff, map_inv₀] at h1
      have h2 : B.valuation x ≠ 0 := by simpa using hx0
      exact absurd ((inv_le_one₀ (zero_lt_iff.mpr h2)).mp h1) (not_le.mpr hxB)
    · intro ha
      have key : ∀ V : ZR k K, V = η := by
        intro V
        apply Subtype.ext
        change V.1 = ⊤
        ext x
        refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
        obtain ⟨p, hp, hpx⟩ := (ha.isAlgebraic x).isIntegral
        let φ : k →+* V.1 := (algebraMap k K).codRestrict V.1.toSubring V.2
        have hi : IsIntegral V.1 x := by
          refine ⟨p.map φ, hp.map _, ?_⟩
          rw [Polynomial.eval₂_map]
          exact hpx
        obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
        rw [← hz]
        exact z.2
      exact ⟨fun a b => (key a).trans (key b).symm⟩
