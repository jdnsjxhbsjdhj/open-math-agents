import OMAStatements.S_mo_375615

open OMA.S_mo_375615 PrimeSpectrum

namespace OMA.P_mo_375615

variable {A : Type} [CommRing A] (G : Type) [Group G] [MulSemiringAction G A]

theorem mem_act (g : G) (x : PrimeSpectrum A) (a : A) : a ∈ (act G g x).asIdeal ↔ g • a ∈ x.asIdeal :=
  Iff.rfl

theorem act_one (x : PrimeSpectrum A) : act G 1 x = x := by
  ext a; change a ∈ (act G 1 x).asIdeal ↔ _; rw [mem_act, one_smul]

theorem mem_range (p y : PrimeSpectrum A) :
    y ∈ Set.range (toSpec G p) ↔ ∀ s ∈ away G p, s ∉ y.asIdeal := by
  unfold toSpec
  rw [localization_comap_range (Loc G p) (away G p), Set.mem_setOf_eq, Set.disjoint_left]
  rfl

theorem basic_inv (p : PrimeSpectrum A) (f : A) (hf : f ∈ away G p) :
    InvOpen G (basicOpen f : Set (PrimeSpectrum A)) ∧ p ∈ basicOpen f := by
  refine ⟨⟨(basicOpen f).2, fun g x hx => ?_⟩, hf.2⟩
  change f ∉ (act G g x).asIdeal
  rw [mem_act, hf.1 g]
  exact hx

variable [Finite G]

instance : Algebra.IsInvariant (FixedPoints.subring A G) A G :=
  ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩

theorem conjOver (p y : PrimeSpectrum A)
    (h : p.asIdeal.comap (algebraMap (FixedPoints.subring A G) A) =
      y.asIdeal.comap (algebraMap (FixedPoints.subring A G) A)) : ∃ g : G, y = act G g p := by
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (FixedPoints.subring A G) A G
    p.asIdeal y.asIdeal h
  refine ⟨g⁻¹, ?_⟩
  ext a
  change a ∈ y.asIdeal ↔ a ∈ (act G g⁻¹ p).asIdeal
  rw [mem_act, hg]
  open Pointwise in
  exact Ideal.mem_pointwise_smul_iff_inv_smul_mem

theorem integral : (algebraMap (FixedPoints.subring A G) A).IsIntegral :=
  (Algebra.IsInvariant.isIntegral (FixedPoints.subring A G) A G).isIntegral

theorem le_orbit (p y : PrimeSpectrum A) :
    (∀ s ∈ away G p, s ∉ y.asIdeal) ↔ ∃ g : G, y ≤ act G g p := by
  constructor
  · intro h
    haveI := Algebra.IsInvariant.isIntegral (FixedPoints.subring A G) A G
    obtain ⟨Q, hQ, hQp, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
      (p.asIdeal.comap (algebraMap (FixedPoints.subring A G) A)) y.asIdeal (by
        intro s hs
        by_contra hsp
        exact h s.1 ⟨s.2, hsp⟩ hs)
    obtain ⟨g, hg⟩ := conjOver G p ⟨Q, hQp⟩ hQc.symm
    exact ⟨g, hg ▸ hQ⟩
  · rintro ⟨g, hg⟩ s hs hsy
    have h1 : s ∈ (act G g p).asIdeal := hg hsy
    rw [mem_act, hs.1 g] at h1
    exact hs.2 h1

theorem cofinal (p : PrimeSpectrum A) (U : Set (PrimeSpectrum A)) (hU : InvOpen G U) (hp : p ∈ U) :
    ∃ f ∈ away G p, (basicOpen f : Set (PrimeSpectrum A)) ⊆ U := by
  let π := comap (algebraMap (FixedPoints.subring A G) A)
  have hcl : IsClosed (π '' Uᶜ) := isClosedMap_comap_of_isIntegral _ (integral G) _ hU.1.isClosed_compl
  have hnp : π p ∈ (π '' Uᶜ)ᶜ := by
    rintro ⟨z, hz, hzp⟩
    obtain ⟨g, rfl⟩ := conjOver G p z (congrArg PrimeSpectrum.asIdeal hzp).symm
    exact hz (hU.2 g p hp)
  obtain ⟨V, ⟨f, rfl⟩, hpf, hf⟩ :=
    isTopologicalBasis_basic_opens.exists_subset_of_mem_open hnp hcl.isOpen_compl
  refine ⟨f.1, ⟨f.2, hpf⟩, fun x hx => ?_⟩
  by_contra hxU
  exact hf (show π x ∈ basicOpen f from hx) ⟨x, hxU, rfl⟩

theorem act_eq (p : PrimeSpectrum A) (g h : G) (hgh : act G g p ≤ act G h p) :
    act G g p = act G h p := by
  open Pointwise in
  have key : ∀ k : G, (act G k p).asIdeal = k⁻¹ • p.asIdeal := by
    intro k; ext a
    rw [mem_act, Ideal.mem_inv_pointwise_smul_iff]
  have h1 : (act G g p).asIdeal ≤ (act G h p).asIdeal := hgh
  ext1
  rw [key, key] at *
  open Pointwise in
  have h2 : p.asIdeal ≤ (g * h⁻¹) • p.asIdeal := by
    rw [mul_smul]
    exact Ideal.subset_pointwise_smul_iff.2 h1
  have h3 := smul_eq_of_le_smul h2
  rw [mul_smul] at h3
  exact (eq_inv_smul_iff.2 h3).symm

end OMA.P_mo_375615

open OMA.P_mo_375615

theorem OMA.solution : type_of% @OMA.S_mo_375615.main := by
  intro A _ G _ _ _ p
  have hemb : Topology.IsEmbedding (toSpec G p) := localization_comap_isEmbedding (Loc G p) (away G p)
  have hr2 : Set.range (toSpec G p) = {y | ∃ z ∈ orbit G p, y ⤳ z} := by
    ext y
    rw [mem_range, le_orbit]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨_, ⟨g, rfl⟩, (le_iff_specializes _ _).1 hg⟩
    · rintro ⟨_, ⟨g, rfl⟩, hg⟩
      exact ⟨g, (le_iff_specializes _ _).2 hg⟩
  have hor : orbit G p ⊆ Set.range (toSpec G p) := by
    rw [hr2]; exact fun z hz => ⟨z, hz, specializes_rfl⟩
  have hle : ∀ a b : PrimeSpectrum (Loc G p), toSpec G p a ≤ toSpec G p b → a ≤ b := by
    intro a b hab
    rw [le_iff_specializes] at hab ⊢
    exact hemb.isInducing.specializes_iff.1 hab
  have hclosed : ∀ y : PrimeSpectrum (Loc G p), IsClosed ({y} : Set (PrimeSpectrum (Loc G p))) ↔
      toSpec G p y ∈ orbit G p := by
    intro y
    rw [isClosed_singleton_iff_isMaximal]
    constructor
    · intro hy
      obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (hr2 ▸ Set.mem_range_self y :
        toSpec G p y ∈ {y | ∃ z ∈ orbit G p, y ⤳ z})
      obtain ⟨z, hz⟩ := hor ⟨g, rfl⟩
      have h1 : y ≤ z := hle y z (by rw [hz]; exact (le_iff_specializes _ _).2 hg)
      have h2 : y = z := by
        ext1; exact hy.eq_of_le z.isPrime.ne_top h1
      rw [h2, hz]; exact ⟨g, rfl⟩
    · rintro ⟨g, hg⟩
      obtain ⟨m, hm, hym⟩ := Ideal.exists_le_maximal y.asIdeal y.isPrime.ne_top
      let m' : PrimeSpectrum (Loc G p) := ⟨m, hm.isPrime⟩
      have h1 : toSpec G p y ≤ toSpec G p m' := Ideal.comap_mono hym
      obtain ⟨h, hh⟩ := (le_orbit G p (toSpec G p m')).1 ((mem_range G p _).1 ⟨m', rfl⟩)
      have h2 := act_eq G p g h (by
        have := h1.trans hh
        rw [← hg] at this; exact this)
      have h3 : m' ≤ y := hle _ _ (hh.trans (h2.symm.le.trans hg.le))
      have h4 : y.asIdeal = m := le_antisymm hym h3
      rw [h4]; exact hm
  refine ⟨basic_inv G p, cofinal G p, hemb, ?_, hr2, ?_, hor, ?_, hclosed, ?_⟩
  · ext y
    rw [mem_range]
    constructor
    · rintro h U ⟨hU, hpU⟩
      obtain ⟨f, hf, hfU⟩ := cofinal G p U hU hpU
      exact hfU (h f hf)
    · intro h s hs
      exact h _ (basic_inv G p s hs)
  · intro g
    refine ⟨IsLocalization.ringEquivOfRingEquiv (M := away G p) (T := away G p) (Loc G p) (Loc G p)
      (MulSemiringAction.toRingEquiv G A g) ?_, fun a => ?_⟩
    · ext s
      constructor
      · rintro ⟨t, ht, rfl⟩
        change g • t ∈ away G p
        rw [ht.1 g]; exact ht
      · intro hs
        exact ⟨s, hs, hs.1 g⟩
    · rw [IsLocalization.ringEquivOfRingEquiv_eq]
      rfl
  · have hfin : (toSpec G p ⁻¹' orbit G p).Finite :=
      (Set.finite_range _).preimage hemb.injective.injOn
    rw [← Set.biUnion_of_singleton (toSpec G p ⁻¹' orbit G p)]
    exact hfin.isClosed_biUnion fun y hy => (hclosed y).2 hy
  · intro B _ φ hφ
    have hu : ∀ s : away G p, IsUnit (φ s) := by
      intro s
      by_contra hs
      obtain ⟨m, hm, hsm⟩ := exists_max_ideal_of_mem_nonunits hs
      exact hφ _ (basic_inv G p s.1 s.2).1 (basic_inv G p s.1 s.2).2 ⟨m, hm.isPrime⟩ hsm
    refine ⟨IsLocalization.lift hu, IsLocalization.lift_comp hu, fun ψ hψ => ?_⟩
    apply IsLocalization.ringHom_ext (away G p)
    rw [hψ, IsLocalization.lift_comp hu]
