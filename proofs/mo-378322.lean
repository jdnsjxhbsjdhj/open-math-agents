import OMAStatements.S_mo_378322
import Mathlib

open OMA.S_mo_378322

theorem OMA.solution : type_of% @OMA.S_mo_378322.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ H0c H0Fl H0Z H1c _ _ _ _ _ _ _ _ i res δ hi hres hex1 hex2 hsurj
    have hH0c : Subsingleton H0c := ⟨fun x y => by
      have h0 : ∀ a : H0c, a = 0 := by
        intro a
        apply hi
        rw [map_zero]
        apply hres
        rw [map_zero]
        have hmem : i a ∈ LinearMap.range i := ⟨a, rfl⟩
        rw [hex1] at hmem
        exact hmem
      rw [h0 x, h0 y]⟩
    let φ : (H0Z ⧸ LinearMap.range res) →ₗ[k] H1c :=
      Submodule.liftQ (LinearMap.range res) δ (le_of_eq hex2)
    have hbij : Function.Bijective φ := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        apply (Submodule.Quotient.eq _).mpr
        rw [hex2, LinearMap.mem_ker, map_sub]
        exact sub_eq_zero.mpr hxy
      · intro z
        obtain ⟨y, hy⟩ := hsurj z
        exact ⟨Submodule.Quotient.mk y, hy⟩
    let e := LinearEquiv.ofBijective φ hbij
    refine ⟨hH0c, ⟨e⟩, ?_⟩
    intro _ _
    have hrn := Submodule.finrank_quotient_add_finrank (LinearMap.range res)
    rw [e.finrank_eq, LinearMap.finrank_range_of_inj hres] at hrn
    exact hrn
  · intro k _ G _ B
    let e : (G ⧸ B → k) ≃ₗ[k] indTriv k G B :=
      { toFun := fun f => ⟨fun g => f (g : G ⧸ B), fun g b =>
          congrArg f (QuotientGroup.mk_mul_of_mem g b.2)⟩
        invFun := fun F => Quotient.lift F.1 (fun a b hab => by
          have hb : a⁻¹ * b ∈ B := QuotientGroup.leftRel_apply.mp hab
          have := F.2 a ⟨a⁻¹ * b, hb⟩
          have heq : a * (a⁻¹ * b) = b := by group
          rw [heq] at this
          exact this.symm)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => by
          funext x
          obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
          rfl
        right_inv := fun F => by
          apply Subtype.ext; funext g; rfl }
    refine ⟨e, fun g f => ?_⟩
    apply Subtype.ext; funext h; rfl
  · intro k _ X _ hFin
    obtain ⟨x0⟩ := ‹Nonempty X›
    let ec : constSub k X ≃ₗ[k] k :=
      { toFun := fun f => f.1 x0
        invFun := fun c => ⟨fun _ => c, ⟨c, rfl⟩⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun ⟨_, c, rfl⟩ => rfl
        right_inv := fun _ => rfl }
    have hdim1 : Module.finrank k (constSub k X) = 1 :=
      ec.finrank_eq.trans (Module.finrank_self k)
    have hrn := Submodule.finrank_quotient_add_finrank (constSub k X)
    rw [hdim1, Module.finrank_pi k] at hrn
    exact ⟨hdim1, hrn⟩
  · intro q
    exact ⟨by ring, by ring⟩
