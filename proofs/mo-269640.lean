import OMAStatements.S_mo_269640
import Mathlib

namespace OMA_Helpers

/-- Characters of the target of a surjection are the characters of the source killing the kernel. -/
theorem char_equiv {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (hf : Function.Surjective f) (G : AddSubgroup (A →+ C))
    (hG : ∀ χ : A →+ C, χ ∈ G ↔ ∀ a, f a = 0 → χ a = 0) : Nonempty ((B →+ C) ≃+ G) := by
  let F : (B →+ C) →+ G :=
    { toFun := fun χ => ⟨χ.comp f, (hG _).2 fun a ha => by simp [ha]⟩
      map_zero' := by ext; rfl
      map_add' := fun _ _ => by ext; rfl }
  refine ⟨AddEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · intro χ ψ h
    ext b
    obtain ⟨a, rfl⟩ := hf b
    exact DFunLike.congr_fun (congrArg Subtype.val h) a
  · rintro ⟨χ, hχ⟩
    refine ⟨f.liftOfSurjective hf ⟨χ, fun a ha => (hG χ).1 hχ a ha⟩, ?_⟩
    apply Subtype.ext
    ext a
    exact f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf) ⟨χ, _⟩ a

end OMA_Helpers

open OMA.S_mo_269640 in
theorem OMA.solution : type_of% @OMA.S_mo_269640.main := by
  intro n hn L L' _ _ _ _ S
  refine ⟨?_, ?_⟩
  · intro F _ H a b c hb hab hc hF x
    obtain ⟨g, hg⟩ := hb (Multiplicative.ofAdd x)
    obtain ⟨k, hk⟩ := hF g
    refine ⟨(a ⟨_, hk⟩).toAdd, ?_⟩
    rw [hab]
    simp [hc, hg]
  intro hs
  obtain ⟨s, hsec⟩ := Module.projective_lifting_property S.push LinearMap.id hs
  have hsec' : ∀ x, S.push (s x) = x := fun x => LinearMap.congr_fun hsec x
  -- a cycle orthogonal to the Prym lattice is a pull-back
  have key : ∀ x : L', (∀ y, S.push y = 0 → S.form' x y = 0) → ∃ z, x = S.pull z := by
    intro x hx
    obtain ⟨z, hz⟩ := S.unimodular.2 ((S.form' x) ∘ₗ s)
    refine ⟨z, S.unimodular'.1 ?_⟩
    ext y
    rw [S.adjoint, hz]
    have := hx (y - s (S.push y)) (by simp [hsec'])
    rw [map_sub, sub_eq_zero] at this
    simpa using this
  have hpol : ∀ p q : S.Prym, S.polarization p q = S.form' p q := fun _ _ => rfl
  have hinj : Function.Injective S.polarization := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨z, hz⟩ := key p fun y hy => by
      rw [← hpol p ⟨y, hy⟩, hp]; rfl
    have h1 : S.push p = 0 := p.2
    rw [hz, S.push_pull] at h1
    have h2 : z = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · omega
      · exact h
    apply Subtype.ext
    rw [hz, h2]; simp
  let q : L' →ₗ[ℤ] (S.Prym →ₗ[ℤ] ℤ) := (LinearMap.lcomp ℤ ℤ S.Prym.subtype) ∘ₗ S.form'
  have hq : ∀ x (p : S.Prym), q x p = S.form' x p := fun _ _ => rfl
  have hqs : Function.Surjective q := by
    intro f
    let r : L' →ₗ[ℤ] S.Prym := LinearMap.codRestrict S.Prym (LinearMap.id - s ∘ₗ S.push)
      (fun y => by
        change S.push _ = 0
        simp [hsec'])
    obtain ⟨x, hx⟩ := S.unimodular'.2 (f ∘ₗ r)
    refine ⟨x, ?_⟩
    ext p
    rw [hq, hx]
    change f (r p) = f p
    congr 1
    apply Subtype.ext
    have h1 : S.push p = 0 := p.2
    change (p : L') - s (S.push p) = p
    simp [h1]
  let u := (LinearMap.range S.polarization).mkQ ∘ₗ q
  let v := (LinearMap.range ((n : ℤ) • (LinearMap.id : L →ₗ[ℤ] L))).mkQ ∘ₗ S.push
  have hu : Function.Surjective u := (Submodule.mkQ_surjective _).comp hqs
  have hv : Function.Surjective v := (Submodule.mkQ_surjective _).comp hs
  have huv : LinearMap.ker u = LinearMap.ker v := by
    ext x
    simp only [u, v, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
    constructor
    · rintro ⟨p, hp⟩
      obtain ⟨z, hz⟩ := key (x - p) fun y hy => by
        have := LinearMap.congr_fun hp ⟨y, hy⟩
        rw [hpol, hq] at this
        rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
        exact this.symm
      refine ⟨z, ?_⟩
      have h1 : S.push p = 0 := p.2
      have h2 := congrArg S.push hz
      rw [map_sub, h1, sub_zero, S.push_pull] at h2
      simpa using h2.symm
    · rintro ⟨w, hw⟩
      have hw' : (n : ℤ) • w = S.push x := by simpa using hw
      refine ⟨⟨x - S.pull w, ?_⟩, ?_⟩
      · change S.push _ = 0
        rw [map_sub, S.push_pull, hw', sub_self]
      · ext p
        have h1 : S.push p = 0 := p.2
        rw [hpol, hq]
        simp [S.adjoint, h1]
  let e := (u.quotKerEquivOfSurjective hu).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ huv ≪≫ₗ
    v.quotKerEquivOfSurjective hv
  refine ⟨hinj, ⟨e⟩, ?_, ?_⟩
  · intro χ
    obtain ⟨h, hh⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
      S.polarization.toAddMonoidHom hinj χ
    exact ⟨h, hh⟩
  · obtain ⟨e1⟩ := OMA_Helpers.char_equiv (C := UnitAddCircle)
      (e.toLinearMap ∘ₗ (LinearMap.range S.polarization).mkQ).toAddMonoidHom
      (e.surjective.comp (Submodule.mkQ_surjective _)) S.toDual.ker (by
        intro χ
        have h0 : ∀ a, (e.toLinearMap ∘ₗ (LinearMap.range S.polarization).mkQ).toAddMonoidHom a = 0
            ↔ ∃ p, S.polarization p = a := by
          intro a
          change e (Submodule.Quotient.mk a) = 0 ↔ _
          rw [LinearEquiv.map_eq_zero_iff, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
        simp only [h0]
        rw [AddMonoidHom.mem_ker]
        constructor
        · rintro h _ ⟨p, rfl⟩
          exact DFunLike.congr_fun h p
        · intro h
          ext p
          exact h _ ⟨p, rfl⟩)
    obtain ⟨e2⟩ := OMA_Helpers.char_equiv (C := UnitAddCircle)
      (LinearMap.range ((n : ℤ) • (LinearMap.id : L →ₗ[ℤ] L))).mkQ.toAddMonoidHom
      (Submodule.mkQ_surjective _)
      (nsmulAddMonoidHom n : (L →+ UnitAddCircle) →+ (L →+ UnitAddCircle)).ker (by
        intro χ
        have h0 : ∀ a, (LinearMap.range ((n : ℤ) • (LinearMap.id : L →ₗ[ℤ] L))).mkQ.toAddMonoidHom a
            = 0 ↔ ∃ w : L, n • w = a := by
          intro a
          change Submodule.Quotient.mk a = 0 ↔ _
          rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
          simp
        simp only [h0]
        rw [AddMonoidHom.mem_ker]
        constructor
        · rintro h _ ⟨p, rfl⟩
          rw [map_nsmul]
          exact DFunLike.congr_fun h p
        · intro h
          ext p
          have := h _ ⟨p, rfl⟩
          rw [map_nsmul] at this
          exact this)
    exact ⟨e1.symm.trans e2⟩
