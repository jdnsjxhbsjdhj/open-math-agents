import OMAStatements.S_mo_357010
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_357010

theorem inflate {G M : Type} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (H : Subgroup G) [H.Normal] (f : G → M) (hf : IsCocycle f) (m : M)
    (hm : ∀ h ∈ H, f h = h • m - m) :
    ∃ c : G → M, IsCocycle c ∧ (∀ g : G, f g = c g + (g • m - m)) ∧
      (∀ g : G, ∀ h ∈ H, c (g * h) = c g) ∧ (∀ g : G, ∀ h ∈ H, h • c g = c g) := by
  have hc : IsCocycle (fun g => f g - (g • m - m)) := by
    intro g h
    simp only [hf g h, mul_smul, smul_sub]
    abel
  have h0 : ∀ h ∈ H, f h - (h • m - m) = 0 := fun h hh => by rw [hm h hh, sub_self]
  have h1 : ∀ g : G, ∀ h ∈ H, f (g * h) - ((g * h) • m - m) = f g - (g • m - m) := by
    intro g h hh
    have := hc g h
    simp only [h0 h hh, smul_zero, add_zero] at this
    exact this
  refine ⟨fun g => f g - (g • m - m), hc, fun g => by simp, h1, ?_⟩
  intro g h hh
  have h2 := hc h g
  have h3 := h1 g (g⁻¹ * h * g) (by simpa using Subgroup.Normal.conj_mem ‹H.Normal› h hh g⁻¹)
  have e : g * (g⁻¹ * h * g) = h * g := by group
  rw [e] at h3
  simp only [h0 h hh, zero_add] at h2
  exact h2.symm.trans h3

theorem tame {k G M : Type} [Field k] [Group G] [AddCommGroup M] [Module k M]
    [DistribMulAction G M] [SMulCommClass G k M] (H : Subgroup G) (c : G → M)
    (hc : IsCocycle c) (h1 : ∀ g : G, ∀ h ∈ H, c (g * h) = c g) (hk : (H.index : k) ≠ 0) :
    ∃ m : M, ∀ g : G, c g = g • m - m := by
  have hi : H.index ≠ 0 := fun h => hk (by simp [h])
  haveI : H.FiniteIndex := ⟨hi⟩
  letI : Fintype (G ⧸ H) := Fintype.ofFinite _
  have hout : ∀ g : G, c ((g : G ⧸ H).out) = c g := by
    intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    rw [hh, h1 g h h.2]
  have hq : ∀ (g : G) (q : G ⧸ H), c ((g • q).out) = c g + g • c q.out := by
    intro g q
    induction q using QuotientGroup.induction_on with
    | H x =>
      have : g • (x : G ⧸ H) = ((g * x : G) : G ⧸ H) := rfl
      rw [this, hout, hout, hc]
  have hs : ∀ g : G, (∑ q : G ⧸ H, c q.out) = (H.index : k) • c g + g • ∑ q : G ⧸ H, c q.out := by
    intro g
    have h2 := Equiv.sum_comp (MulAction.toPerm g : Equiv.Perm (G ⧸ H)) (fun q => c q.out)
    simp only [MulAction.toPerm_apply, hq, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, ← Finset.smul_sum] at h2
    rw [Nat.cast_smul_eq_nsmul, Subgroup.index, Nat.card_eq_fintype_card]
    exact h2.symm
  refine ⟨-((H.index : k)⁻¹ • ∑ q : G ⧸ H, c q.out), fun g => ?_⟩
  have h3 : (H.index : k) • c g = (∑ q : G ⧸ H, c q.out) - g • ∑ q : G ⧸ H, c q.out :=
    eq_sub_of_add_eq (hs g).symm
  have h4 : c g = (H.index : k)⁻¹ • ((H.index : k) • c g) := (inv_smul_smul₀ hk _).symm
  rw [h4, h3, smul_neg, smul_comm g, smul_sub]
  abel

end OMA_Helpers

open OMA.S_mo_357010 in
theorem OMA.solution : type_of% @OMA.S_mo_357010.main := by
  refine ⟨?_, ?_⟩
  · intro k G A _ _ _ _ ρ D
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro g x y
      ext
      · simp [lift]
      · simp [lift]
        ring
    · intro H g h a
      have := congrArg Prod.snd (H g h ((ρ (g * h)).symm a, 0))
      have e : ρ h ((ρ (g * h)).symm a) = (ρ g).symm a := by
        apply (ρ g).injective
        rw [AlgEquiv.apply_symm_apply, ← AlgEquiv.mul_apply, ← map_mul,
          AlgEquiv.apply_symm_apply]
      simp only [lift, map_zero, zero_add, AlgEquiv.apply_symm_apply, e] at this
      rw [this, add_comm]
    · intro H g h x
      ext
      · simp [lift]
      · simp [lift, H]
        ring
    · intro E D' H g x
      ext
      · simp [lift, shear]
      · simp [lift, shear, H]
        ring
  · intro k G M _ _ _ _ _ _ H _ f hf
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro g
      refine ⟨f g, fun h _ => ?_⟩
      have h1 := hf g (g⁻¹ * h * g)
      have e : g * (g⁻¹ * h * g) = h * g := by group
      rw [e, hf h g] at h1
      rw [← sub_eq_iff_eq_add'.mpr h1]
      abel
    · rintro ⟨m, hm⟩
      exact ⟨m, OMA_Helpers.inflate H f hf m hm⟩
    · rintro ⟨m, c, hc, h1, h2, -⟩
      refine ⟨m, fun h hh => ?_⟩
      have h3 := hc 1 1
      have h4 := h2 1 h hh
      simp only [one_mul, one_smul, left_eq_add] at h3 h4
      rw [h1, h4, h3, zero_add]
    · rintro hk ⟨m, hm⟩
      obtain ⟨c, hc, h1, h2, -⟩ := OMA_Helpers.inflate H f hf m hm
      obtain ⟨n, hn⟩ := OMA_Helpers.tame (k := k) H c hc h2 hk
      refine ⟨n + m, fun g => ?_⟩
      rw [h1, hn, smul_add]
      abel
