import OMAStatements.S_mo_427689
import Mathlib

open OMA.S_mo_427689

theorem OMA.solution : type_of% @OMA.S_mo_427689.main := by
  intro k _
  refine ⟨?_, ?_⟩
  · intro V _ _ dneg d0 d1 hd0neg hd10
    have hle : LinearMap.range dneg ≤ LinearMap.ker d0 := by
      rintro _ ⟨x, rfl⟩
      have h := congrArg (fun f => f x) hd0neg
      simpa using h
    let d0bar : (V 0 ⧸ LinearMap.range dneg) →ₗ[k] V 1 :=
      Submodule.liftQ (LinearMap.range dneg) d0 hle
    have hd0_mk : ∀ x : V 0, d0bar (Submodule.Quotient.mk x) = d0 x := fun _ => rfl
    have hd10bar : d1.comp d0bar = 0 := by
      ext q
      change d1 (d0 q) = 0
      have h := congrArg (fun f => f q) hd10
      simpa using h
    let R0 : Submodule k (LinearMap.ker d0) :=
      (LinearMap.range dneg).comap (LinearMap.ker d0).subtype
    let toF : (LinearMap.ker d0 ⧸ R0) →ₗ[k] LinearMap.ker d0bar :=
      Submodule.liftQ R0
        { toFun := fun x => ⟨Submodule.Quotient.mk x.1, x.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        (by
          intro x hx
          change (⟨Submodule.Quotient.mk x.1, x.2⟩ : LinearMap.ker d0bar) = 0
          apply Subtype.ext
          exact (Submodule.Quotient.mk_eq_zero _).mpr hx)
    have hbij : Function.Bijective toF := by
      constructor
      · intro a b hab
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R0 a
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective R0 b
        have hval : (Submodule.Quotient.mk x.1 : V 0 ⧸ LinearMap.range dneg) =
            Submodule.Quotient.mk y.1 := congrArg Subtype.val hab
        have hsub : x.1 - y.1 ∈ LinearMap.range dneg :=
          (Submodule.Quotient.eq _).mp hval
        exact (Submodule.Quotient.eq _).mpr hsub
      · rintro ⟨q, hq⟩
        refine Submodule.Quotient.induction_on _ q (fun x hx => ?_) hq
        refine ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩
    refine ⟨⟨d0bar, hd0_mk, hd10bar, ⟨(LinearEquiv.ofBijective toF hbij).symm⟩⟩, ?_⟩
    intro i hi
    cases i with
    | ofNat m =>
      exfalso
      exact (Int.ofNat_nonneg m).not_gt hi
    | negSucc m =>
      change Subsingleton PUnit
      infer_instance
  · intro n nz hnz hn
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p q h
      have := hnz p q h
      omega
    · intro p q h ht
      have := hnz p q h
      omega
    · intro p q h ht
      have := hnz p q h
      omega
    · intro t p h
      have := hnz p (t - p) h
      refine ⟨by omega, le_min (by omega) (by omega)⟩
