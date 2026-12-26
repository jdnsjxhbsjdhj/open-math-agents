import OMAStatements.S_mo_212605
import Mathlib

namespace OMA.P_mo_212605

open OMA.S_mo_212605

private lemma ss_submodule {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsSemisimple R M) (S : Submodule R M) : IsSemisimple R S := fun N => by
  obtain ⟨P, hP⟩ := hM (N.map S.subtype)
  refine ⟨P.comap S.subtype, ?_, ?_⟩
  · rw [disjoint_iff]
    ext ⟨x, hx⟩
    simp only [Submodule.mem_inf, Submodule.mem_bot, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨hxN, hxP⟩
      have hx' : x ∈ N.map S.subtype ⊓ P := ⟨⟨⟨x, hx⟩, hxN, rfl⟩, hxP⟩
      rw [hP.inf_eq_bot] at hx'
      exact Subtype.ext hx'
    · intro h0
      have hx0 : x = 0 := congrArg Subtype.val h0
      rw [h0]
      exact ⟨N.zero_mem, hx0 ▸ P.zero_mem⟩
  · rw [codisjoint_iff]
    ext ⟨x, hx⟩
    simp only [Submodule.mem_top, iff_true]
    have hx' : x ∈ N.map S.subtype ⊔ P := by rw [hP.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hx'
    obtain ⟨a, ha, b, hb, hab⟩ := hx'
    obtain ⟨⟨a', ha'S⟩, ha'N, rfl⟩ := ha
    have hbS : b ∈ S := by
      have : b = x - a' := eq_sub_of_add_eq' hab
      rw [this]
      exact S.sub_mem hx ha'S
    rw [Submodule.mem_sup]
    refine ⟨⟨a', ha'S⟩, ha'N, ⟨b, hbS⟩, hb, ?_⟩
    exact Subtype.ext hab

private lemma ss_quotient {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    (hM : IsSemisimple R M) (S : Submodule R M) : IsSemisimple R (M ⧸ S) := fun N => by
  obtain ⟨P, hP⟩ := hM (N.comap S.mkQ)
  refine ⟨P.map S.mkQ, ?_, ?_⟩
  · rw [disjoint_iff]
    ext y
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hyN, p, hpP, rfl⟩
      have hp' : p ∈ N.comap S.mkQ ⊓ P := ⟨hyN, hpP⟩
      rw [hP.inf_eq_bot] at hp'
      rw [show p = 0 from hp', map_zero]
    · rintro rfl
      exact ⟨N.zero_mem, P.map S.mkQ |>.zero_mem⟩
  · rw [codisjoint_iff]
    ext y
    simp only [Submodule.mem_top, iff_true]
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S y
    have hx' : x ∈ N.comap S.mkQ ⊔ P := by rw [hP.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hx'
    obtain ⟨a, ha, b, hb, hab⟩ := hx'
    rw [Submodule.mem_sup]
    refine ⟨S.mkQ a, ha, S.mkQ b, ⟨b, hb, rfl⟩, ?_⟩
    rw [← map_add, hab]

private lemma ss_of_equiv {R : Type u} [Ring R] {M : Type v} {N : Type w}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (hM : IsSemisimple R M) : IsSemisimple R N := fun L => by
  obtain ⟨P, hP⟩ := hM (L.comap e.toLinearMap)
  refine ⟨P.map e.toLinearMap, ?_, ?_⟩
  · rw [disjoint_iff]
    ext y
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    constructor
    · rintro ⟨hyL, x, hxP, rfl⟩
      have hx' : x ∈ L.comap e.toLinearMap ⊓ P := ⟨hyL, hxP⟩
      rw [hP.inf_eq_bot] at hx'
      rw [show x = 0 from hx', map_zero]
    · rintro rfl
      exact ⟨L.zero_mem, (P.map e.toLinearMap).zero_mem⟩
  · rw [codisjoint_iff]
    ext y
    simp only [Submodule.mem_top, iff_true]
    have hx' : e.symm y ∈ L.comap e.toLinearMap ⊔ P := by rw [hP.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hx'
    obtain ⟨a, ha, b, hb, hab⟩ := hx'
    rw [Submodule.mem_sup]
    refine ⟨e a, ha, e b, ⟨b, hb, rfl⟩, ?_⟩
    rw [← map_add, hab, e.apply_symm_apply]

private lemma ss_prod {R : Type u} [Ring R] {A B : Type v}
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (hA : IsSemisimple R A) (hB : IsSemisimple R B) : IsSemisimple R (A × B) := fun N => by
  obtain ⟨P₁, hP₁⟩ := hA (N.comap (LinearMap.inl R A B))
  obtain ⟨P₂, hP₂⟩ := hB (N.map (LinearMap.snd R A B))
  refine ⟨P₁.prod P₂, ?_, ?_⟩
  · rw [disjoint_iff]
    ext ⟨a, b⟩
    simp only [Submodule.mem_inf, Submodule.mem_bot, Submodule.mem_prod, Prod.mk_eq_zero]
    constructor
    · rintro ⟨habN, haP₁, hbP₂⟩
      have hb' : b ∈ N.map (LinearMap.snd R A B) ⊓ P₂ := ⟨⟨(a, b), habN, rfl⟩, hbP₂⟩
      rw [hP₂.inf_eq_bot] at hb'
      have hb0 : b = 0 := hb'
      subst hb0
      have ha' : a ∈ N.comap (LinearMap.inl R A B) ⊓ P₁ := ⟨habN, haP₁⟩
      rw [hP₁.inf_eq_bot] at ha'
      exact ⟨ha', rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨N.zero_mem, P₁.zero_mem, P₂.zero_mem⟩
  · rw [codisjoint_iff]
    ext ⟨a, b⟩
    simp only [Submodule.mem_top, iff_true]
    have hb' : b ∈ N.map (LinearMap.snd R A B) ⊔ P₂ := by rw [hP₂.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hb'
    obtain ⟨bN, ⟨⟨a₀, bN'⟩, h0N, rfl⟩, bP, hbP, hbeq⟩ := hb'
    have ha' : a - a₀ ∈ N.comap (LinearMap.inl R A B) ⊔ P₁ := by rw [hP₁.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at ha'
    obtain ⟨aN, haN, aP, haP, haeq⟩ := ha'
    rw [Submodule.mem_sup]
    refine ⟨(a₀, bN') + (aN, 0), N.add_mem h0N haN, (aP, bP), ⟨haP, hbP⟩, ?_⟩
    apply Prod.ext
    · simp only [Prod.fst_add]
      have : aN + aP = a - a₀ := haeq
      calc a₀ + aN + aP = a₀ + (aN + aP) := add_assoc _ _ _
        _ = a₀ + (a - a₀) := by rw [this]
        _ = a := add_sub_cancel a₀ a
    · simp only [Prod.snd_add, add_zero]
      exact hbeq

private lemma not_ss_zmod4 : ¬ IsSemisimple ℤ (ZMod 4) := by
  intro h
  let S : Submodule ℤ (ZMod 4) := Submodule.span ℤ {(2 : ZMod 4)}
  obtain ⟨P, hP⟩ := h S
  have h1 : (1 : ZMod 4) ∈ S ⊔ P := by rw [hP.sup_eq_top]; trivial
  rw [Submodule.mem_sup] at h1
  obtain ⟨s, hs, p, hp, hsp⟩ := h1
  have h2s : (2 : ℤ) • s = 0 := by
    rw [Submodule.mem_span_singleton] at hs
    obtain ⟨k, rfl⟩ := hs
    change (2 : ℤ) • (k • (2 : ZMod 4)) = 0
    rw [smul_comm]
    have h4 : (2 : ℤ) • (2 : ZMod 4) = 0 := by decide
    rw [h4, smul_zero]
  have h2p : (2 : ZMod 4) ∈ P := by
    have : (2 : ℤ) • (1 : ZMod 4) = (2 : ℤ) • s + (2 : ℤ) • p := by rw [← smul_add, hsp]
    rw [h2s, zero_add] at this
    have heq : (2 : ZMod 4) = (2 : ℤ) • p := by
      calc (2 : ZMod 4) = (2 : ℤ) • (1 : ZMod 4) := by decide
        _ = (2 : ℤ) • p := this
    rw [heq]
    exact P.smul_mem 2 hp
  have h2S : (2 : ZMod 4) ∈ S := Submodule.subset_span (Set.mem_singleton _)
  have hbot : (2 : ZMod 4) ∈ S ⊓ P := ⟨h2S, h2p⟩
  rw [hP.inf_eq_bot] at hbot
  have hne : (2 : ZMod 4) ≠ 0 := by decide
  exact hne hbot

end OMA.P_mo_212605

theorem OMA.solution : type_of% @OMA.S_mo_212605.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α Base op₁ op₂ IsSubQ IsSummand hsub
    refine ⟨fun x y hy hxy => OMA.S_mo_212605.GeomOrig.subQ hy (hsub x y hxy),
      fun x y hy hxy => OMA.S_mo_212605.GeomOrig.subQ (OMA.S_mo_212605.GeomOrig.apply₁ hy) (hsub x _ hxy),
      fun C hB h1 h2 hS x hx => ?_⟩
    induction hx with
    | base hb => exact hB _ hb
    | apply₁ _ ih => exact h1 _ ih
    | apply₂ _ _ ih1 ih2 => exact h2 _ _ ih1 ih2
    | subQ _ hsq ih => exact hS _ _ ih hsq
  · intro R _ M _ _ hM
    refine ⟨fun S => OMA.P_mo_212605.ss_submodule hM S,
      fun S => OMA.P_mo_212605.ss_quotient hM S, ?_⟩
    intro A _ _ B _ _ ⟨e⟩
    have hAB : OMA.S_mo_212605.IsSemisimple R (A × B) := OMA.P_mo_212605.ss_of_equiv e hM
    refine ⟨?_, ?_⟩
    · have hS := OMA.P_mo_212605.ss_submodule hAB (LinearMap.range (LinearMap.inl R A B))
      let eA : (LinearMap.range (LinearMap.inl R A B)) ≃ₗ[R] A :=
        { toFun := fun x => x.1.1
          invFun := fun a => ⟨(a, 0), a, rfl⟩
          left_inv := by
            rintro ⟨⟨a, b⟩, a', h⟩
            cases h
            rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact OMA.P_mo_212605.ss_of_equiv eA hS
    · have hS := OMA.P_mo_212605.ss_submodule hAB (LinearMap.range (LinearMap.inr R A B))
      let eB : (LinearMap.range (LinearMap.inr R A B)) ≃ₗ[R] B :=
        { toFun := fun x => x.1.2
          invFun := fun b => ⟨(0, b), b, rfl⟩
          left_inv := by
            rintro ⟨⟨a, b⟩, b', h⟩
            cases h
            rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact OMA.P_mo_212605.ss_of_equiv eB hS
  · intro R _ A _ _ B _ _ hA hB
    exact OMA.P_mo_212605.ss_prod hA hB
  · intro K _ V _ _ N
    exact Submodule.exists_isCompl N
  · intro R _ M _ _ hM N
    rcases hM.2 N with rfl | rfl
    · exact ⟨⊤, isCompl_bot_top⟩
    · exact ⟨⊥, isCompl_top_bot⟩
  · exact OMA.P_mo_212605.not_ss_zmod4
