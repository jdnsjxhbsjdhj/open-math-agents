import OMAStatements.S_mo_110052
import Mathlib.Topology.LocalAtTarget

-- Credit: @pankajarm

open OMA.S_mo_110052 Set

namespace OMA.P_mo_110052

noncomputable def fibreChart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f) (hs : Function.Surjective f)
    {A : Set Y} (ha : SimpleOver f A) : (f ⁻¹' A) ≃ₜ A :=
  (Equiv.ofBijective (A.restrictPreimage f)
    ⟨fun x y e => Subtype.ext (ha x y x.property (congrArg Subtype.val e)),
      A.restrictPreimage_surjective hs⟩).toHomeomorphOfContinuousClosed
    hc.restrictPreimage (hf.restrictPreimage A)

lemma fibreChart_val {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hc : Continuous f) (hf : IsClosedMap f) (hs : Function.Surjective f)
    {A : Set Y} (ha : SimpleOver f A) (x : f ⁻¹' A) :
    (fibreChart hc hf hs ha x).val = f x := rfl

end OMA.P_mo_110052

open OMA.P_mo_110052

theorem OMA.solution : type_of% @OMA.S_mo_110052.main := by
  intro M Z _ _ _ small ball q hqc hqclosed hqsurj p U hU hp simple noncell
  have fixed : ∀ h : Z ≃ₜ Z, h p ∈ U → h p = p := by
    intro h hh
    by_contra hne
    apply noncell
    intro O hO hKO
    let V := U \ q '' Oᶜ
    have hV : IsOpen V := hU.sdiff (hqclosed _ hO.isClosed_compl)
    have hpV : p ∈ V := by
      refine ⟨hp, ?_⟩
      rintro ⟨z, hz, hzq⟩
      exact hz (hKO (show q z ∈ ({p} : Set Z) from mem_singleton_iff.mpr hzq))
    let f := h ∘ q
    have hfc : Continuous f := h.continuous.comp hqc
    have hfclosed : IsClosedMap f := h.isClosedMap.comp hqclosed
    have hfsurj : Function.Surjective f := h.surjective.comp hqsurj
    let T := (U \ {p}) ∩ h '' V
    have hT : IsOpen T :=
      (hU.sdiff isClosed_singleton).inter (h.isOpenMap _ hV)
    obtain ⟨b, hb⟩ := hqsurj (h p)
    have hbT : q b ∈ T := by
      rw [hb]
      exact ⟨⟨hh, fun e => hne (mem_singleton_iff.mp e)⟩, ⟨p, hpV, rfl⟩⟩
    obtain ⟨W, D, ⟨hW, hD, cover, e, he⟩, hbW, hbD, hWT, hDT⟩ :=
      small b (q ⁻¹' T) (hT.preimage hqc) hbT
    have mem_image_iff {A : Set M} (hAT : A ⊆ q ⁻¹' T) (z : M) :
        q z ∈ q '' A ↔ z ∈ A := by
      constructor
      · rintro ⟨x, hx, eq⟩
        rwa [← simple x z (hAT hx).1 eq]
      · exact fun hz => ⟨z, hz, rfl⟩
    have open_image {A : Set M} (ha : IsOpen A) (hAT : A ⊆ q ⁻¹' T) :
        IsOpen (q '' A) := by
      have eq : q '' A = (q '' Aᶜ)ᶜ := by
        ext y
        obtain ⟨x, rfl⟩ := hqsurj y
        rw [mem_image_iff hAT]
        constructor
        · intro hx hy
          obtain ⟨z, hz, eq⟩ := hy
          exact hz (simple x z (hAT hx).1 eq.symm ▸ hx)
        · intro hx
          by_contra hn
          exact hx ⟨x, hn, rfl⟩
      rw [eq]
      exact (hqclosed _ ha.isClosed_compl).isOpen_compl
    have hiW := open_image isOpen_interior (interior_subset.trans hWT)
    have simpleD : SimpleOver q (q '' D) := by
      rintro x z ⟨a, ha, eq⟩ hxz
      exact simple x z (eq ▸ (hDT ha).1) hxz
    have simpleFD : SimpleOver f (q '' D) := by
      rintro x z ⟨a, ha, eq⟩ hxz
      obtain ⟨v, hv, hvq⟩ := (hDT ha).2
      have hxv : q x = v := h.injective (eq.symm.trans hvq.symm)
      have hxnp : q x ≠ p := by
        intro eqp
        apply hbD
        exact (mem_image_iff hDT b).mp (hb ▸ (show h p ∈ q '' D from
          ⟨a, ha, eq.trans (congrArg h eqp)⟩))
      exact simple x z ⟨hxv.symm ▸ hv.1, fun hm => hxnp (mem_singleton_iff.mp hm)⟩
        (h.injective hxz)
    let W' := f ⁻¹' (q '' W)
    let D' := f ⁻¹' (q '' D)
    have hInt : f ⁻¹' (q '' interior W) ⊆ interior W' := by
      apply interior_maximal _ (hiW.preimage hfc)
      exact preimage_mono (image_mono interior_subset)
    have eqD : q ⁻¹' (q '' D) = D := Set.ext (mem_image_iff hDT)
    let c := fibreChart hqc hqclosed hqsurj simpleD
    let d := fibreChart hfc hfclosed hfsurj simpleFD
    let k : D' ≃ₜ D := (d.trans c.symm).trans (Homeomorph.setCongr eqD)
    have hk (x : D') : q (k x).val = f x := by
      change q (c.symm (d x)).val = f x
      rw [← fibreChart_val hqc hqclosed hqsurj simpleD, c.apply_symm_apply]
      exact fibreChart_val hfc hfclosed hfsurj simpleFD x
    have collar' : Collar W' D' := by
      refine ⟨(hqclosed _ hW).preimage hfc, (open_image hD hDT).preimage hfc, ?_, k.trans e, ?_⟩
      · rintro x ⟨a, ha, eq⟩
        rcases cover a ha with had | hai
        · exact Or.inl ⟨a, had, eq⟩
        · exact Or.inr (hInt ⟨a, hai, eq⟩)
      · intro x
        change f x ∈ q '' W ↔ ‖(e (k x)).val‖ ≤ 1
        rw [← hk x, mem_image_iff hWT]
        exact he (k x)
    refine ⟨W', ?_, ?_, ball W' D' collar'⟩
    · intro x hx
      have eqp : q x = p := mem_singleton_iff.mp hx
      exact hInt ⟨b, hbW, hb.trans (congrArg h eqp).symm⟩
    · rintro x ⟨a, ha, eq⟩
      obtain ⟨v, hv, hvq⟩ := (hWT ha).2
      have hxv : q x = v := h.injective (eq.symm.trans hvq.symm)
      by_contra hn
      exact hv.2 ⟨x, hn, hxv⟩
  refine ⟨fixed, ?_⟩
  intro I _ _ h hc i hi j
  let S := (fun t => h t p) ⁻¹' ({p} : Set Z)
  have eqS : S = (fun t => h t p) ⁻¹' U := by
    ext t
    change h t p ∈ ({p} : Set Z) ↔ h t p ∈ U
    exact ⟨fun ht => (mem_singleton_iff.mp ht).symm ▸ hp,
      fun ht => mem_singleton_iff.mpr (fixed (h t) ht)⟩
  have hS : IsClopen S := ⟨isClosed_singleton.preimage hc, eqS.symm ▸ hU.preimage hc⟩
  have allS : S = univ := hS.eq_univ ⟨i, mem_singleton_iff.mpr hi⟩
  exact mem_singleton_iff.mp (show j ∈ S from allS.symm ▸ mem_univ j)
