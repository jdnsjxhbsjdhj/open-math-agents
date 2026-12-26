import OMAStatements.S_mo_72311

/-!
Source: https://mathoverflow.net/questions/72311
Credit: @Kay0k1

An algebra isomorphism between endomorphism algebras is a conjugation, and the centre is scalar.
-/

open Module

namespace OMA.S_mo_72311

section

variable {Γ ι V W : Type*} [Group Γ] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

lemma scalar {X : ι → End ℂ V} (hX : Submodule.span ℂ (Set.range X) = ⊤) (M : End ℂ V)
    (hM : ∀ i, M * X i = X i * M) : ∃ z : ℂ, ∀ v, M v = z • v := by
  have h1 : ∀ N : End ℂ V, N * M = M * N := by
    intro N
    have hN : N ∈ Submodule.span ℂ (Set.range X) := hX ▸ Submodule.mem_top
    induction hN using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact (hM i).symm
    | zero => rw [zero_mul, mul_zero]
    | add x y _ _ hx hy => rw [add_mul, mul_add, hx, hy]
    | smul a x _ hx => rw [smul_mul_assoc, mul_smul_comm, hx]
  have h2 : M ∈ Subalgebra.center ℂ (End ℂ V) := Subalgebra.mem_center_iff.2 h1
  rw [Algebra.IsCentral.center_eq_bot ℂ (End ℂ V)] at h2
  obtain ⟨z, hz⟩ := Algebra.mem_bot.1 h2
  exact ⟨z, fun v => by rw [← hz, Module.algebraMap_end_apply]⟩

lemma core {X : ι → End ℂ V} {Y : ι → End ℂ W} (hX : Submodule.span ℂ (Set.range X) = ⊤)
    (T : V ≃ₗ[ℂ] W) (hT : ∀ i v, T (X i v) = Y i (T v))
    {act : Γ → ι → ι} {χ : Γ → ι → ℂ} {ρ : Γ → V ≃ₗ[ℂ] V} {σ : Γ → W ≃ₗ[ℂ] W}
    (hρ : Covariant act χ X ρ) (hσ : Covariant act χ Y σ) : NaturallyIso X Y ρ σ := by
  have uniq : ∀ T' : V →ₗ[ℂ] W, (∀ i v, T' (X i v) = Y i (T' v)) →
      ∃ z : ℂ, ∀ v, T' v = z • T v := by
    intro T' h
    obtain ⟨z, hz⟩ := scalar hX (T.symm.toLinearMap ∘ₗ T') (fun i => by
      ext v
      apply T.injective
      simp [h, hT])
    refine ⟨z, fun v => ?_⟩
    have := congrArg T (hz v)
    simpa using this
  have eqv : ∀ γ, ∃ s : ℂ, s ≠ 0 ∧ ∀ v, T (ρ γ v) = s • σ γ (T v) := by
    intro γ
    obtain ⟨z, hz⟩ := uniq ((σ γ).symm.toLinearMap ∘ₗ T.toLinearMap ∘ₗ (ρ γ).toLinearMap)
      (fun i v => by
        apply (σ γ).injective
        have h1 := hσ γ i ((σ γ).symm (T (ρ γ v)))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1 ⊢
        rw [h1, hρ γ i v, map_smul, hT])
    have hz' : ∀ v, T (ρ γ v) = z • σ γ (T v) := fun v => by
      have := congrArg (σ γ) (hz v)
      simpa using this
    by_cases h0 : z = 0
    · refine ⟨1, one_ne_zero, fun v => ?_⟩
      have hv : ∀ u : V, u = 0 := fun u => by
        have h3 := hz' ((ρ γ).symm u)
        rw [h0, zero_smul, LinearEquiv.apply_symm_apply] at h3
        exact (LinearEquiv.map_eq_zero_iff T).1 h3
      rw [hv (ρ γ v), hv v]
      simp
    · exact ⟨z, h0, hz'⟩
  refine ⟨T, hT, uniq, eqv, fun mρ mσ hp => ?_⟩
  rcases subsingleton_or_nontrivial V with hV | hV
  · intro γ v
    rw [Subsingleton.elim (ρ γ v) 0, Subsingleton.elim v 0]
    simp
  choose s hs0 hs using eqv
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  have mul : ∀ γ δ, s (γ * δ) = s γ * s δ := by
    intro γ δ
    have h1 := hs (γ * δ) u
    rw [mρ, hs, hs, map_smul, smul_smul, mσ] at h1
    have h2 : σ γ (σ δ (T u)) ≠ 0 := by simpa using hu
    exact (smul_left_injective ℂ h2 h1).symm
  let f : Γ →* ℂˣ := MonoidHom.mk' (fun γ => Units.mk0 (s γ) (hs0 γ)) fun γ δ => by
    ext
    simp [mul]
  intro γ v
  have h1 : γ ∈ f.ker := Abelianization.commutator_subset_ker f hp.mem_commutator
  have h2 : s γ = 1 := by
    have := congrArg Units.val (MonoidHom.mem_ker.1 h1)
    simpa [f] using this
  rw [hs, h2, one_smul]

lemma of_algEquiv {X : ι → End ℂ V} {Y : ι → End ℂ W}
    (hX : Submodule.span ℂ (Set.range X) = ⊤) (f : End ℂ V ≃ₐ[ℂ] End ℂ W) (hf : ∀ i, f (X i) = Y i)
    {act : Γ → ι → ι} {χ : Γ → ι → ℂ} {ρ : Γ → V ≃ₗ[ℂ] V} {σ : Γ → W ≃ₗ[ℂ] W}
    (hρ : Covariant act χ X ρ) (hσ : Covariant act χ Y σ) : NaturallyIso X Y ρ σ := by
  obtain ⟨T, hT⟩ := f.eq_linearEquivConjAlgEquiv
  refine core hX T (fun i v => ?_) hρ hσ
  rw [← hf, hT, LinearEquiv.conjAlgEquiv_apply]
  simp

lemma trace_zero {E : Type*} [AddCommGroup E] {c : E → E → ℂ} (h0 : ∀ a b, c a b ≠ 0)
    (hc : ∀ a, a ≠ 0 → ∃ b, c a b ≠ c b a) {X : E → End ℂ V} (hX : IsHeisenberg c X)
    {a : E} (ha : a ≠ 0) : LinearMap.trace ℂ V (X a) = 0 := by
  obtain ⟨b, hb⟩ := hc a ha
  have h1 : X a * X b = (c a b / c b a) • (X b * X a) := by
    rw [hX.mul, hX.mul, smul_smul, div_mul_cancel₀ _ (h0 b a), add_comm]
  have h2 : X b * X (-b) = c b (-b) • 1 := by rw [hX.mul, add_neg_cancel, hX.zero]
  have h3 : LinearMap.trace ℂ V (X a * (X b * X (-b)))
      = (c a b / c b a) * LinearMap.trace ℂ V (X a * (X (-b) * X b)) := by
    rw [← mul_assoc, h1, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc,
      LinearMap.trace_mul_comm, mul_assoc]
  have h4 : X (-b) * X b = c (-b) b • 1 := by rw [hX.mul, neg_add_cancel, hX.zero]
  have h5 : c (-b) b • X b = c b (-b) • X b := by
    calc c (-b) b • X b = X b * (X (-b) * X b) := by rw [h4, mul_smul_comm, mul_one]
      _ = c b (-b) • X b := by rw [← mul_assoc, h2, smul_mul_assoc, one_mul]
  by_cases hXb : X b = 0
  · have h6 : c b (-b) • (1 : End ℂ V) = 0 := by rw [← h2, hXb, zero_mul]
    have h7 : (1 : End ℂ V) = 0 := (smul_eq_zero.1 h6).resolve_left (h0 _ _)
    rw [← mul_one (X a), h7, mul_zero, map_zero]
  · have h8 : c (-b) b = c b (-b) := smul_left_injective ℂ hXb h5
    rw [h2, h4, h8, mul_smul_comm, mul_one, map_smul, smul_eq_mul] at h3
    have h9 : c b (-b) * (LinearMap.trace ℂ V (X a) * (1 - c a b / c b a)) = 0 := by
      linear_combination h3
    have h10 := (mul_eq_zero.1 h9).resolve_left (h0 _ _)
    refine (mul_eq_zero.1 h10).resolve_right fun h => hb ?_
    have h11 : c a b / c b a = 1 := (sub_eq_zero.1 h).symm
    exact (div_eq_one_iff_eq (h0 _ _)).1 h11

lemma linInd {E : Type*} [AddCommGroup E] [Fintype E] {c : E → E → ℂ} (h0 : ∀ a b, c a b ≠ 0)
    (hc : ∀ a, a ≠ 0 → ∃ b, c a b ≠ c b a) {X : E → End ℂ V} (hX : IsHeisenberg c X)
    (hd : finrank ℂ V ≠ 0) : LinearIndependent ℂ X := by
  have : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (Nat.pos_of_ne_zero hd)
  rw [Fintype.linearIndependent_iff]
  intro g hg d
  have h1 : LinearMap.trace ℂ V ((∑ a, g a • X a) * X (-d)) = 0 := by rw [hg, zero_mul, map_zero]
  rw [Finset.sum_mul, map_sum, Finset.sum_eq_single d] at h1
  · rw [smul_mul_assoc, hX.mul, add_neg_cancel, hX.zero, map_smul, map_smul, LinearMap.trace_one,
      smul_eq_mul, smul_eq_mul] at h1
    have h2 : (finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast hd
    exact (mul_eq_zero.1 h1).resolve_right (mul_ne_zero (h0 _ _) h2)
  · intro b _ hb
    rw [smul_mul_assoc, hX.mul, map_smul, map_smul,
      trace_zero h0 hc hX (fun h => hb (by rwa [← sub_eq_add_neg, sub_eq_zero] at h)),
      smul_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ d) h

end

end OMA.S_mo_72311

open OMA.S_mo_72311 in
theorem OMA.solution : type_of% @OMA.S_mo_72311.main := by
  constructor
  · intro Γ V W A _ _ _ _ _ _ _ p q hp hq hpq act χ ρ σ hρ hσ
    have hk : RingHom.ker p = RingHom.ker q := by
      ext a
      rw [RingHom.mem_ker, RingHom.mem_ker]
      exact hpq a
    let f : End ℂ V ≃ₐ[ℂ] End ℂ W :=
      (Ideal.quotientKerAlgEquivOfSurjective hp).symm.trans
        ((Ideal.quotientEquivAlgOfEq ℂ hk).trans (Ideal.quotientKerAlgEquivOfSurjective hq))
    have hf : ∀ a, f (p a) = q a := by
      intro a
      have h1 : (Ideal.quotientKerAlgEquivOfSurjective hp).symm (p a) = Ideal.Quotient.mk _ a := by
        rw [AlgEquiv.symm_apply_eq]
        rfl
      simp only [f, AlgEquiv.trans_apply]
      rw [h1]
      rfl
    refine of_algEquiv ?_ f hf hρ hσ
    rw [Set.range_eq_univ.2 hp, Submodule.span_univ]
  · intro Γ V W E _ _ _ _ _ _ _ c h0 hc X Y hX hY dV dW act χ ρ σ hρ hσ
    classical
    have := Fintype.ofFinite E
    have hE : Nat.card E ≠ 0 := Nat.card_ne_zero.2 ⟨⟨0⟩, inferInstance⟩
    have eV : finrank ℂ V ≠ 0 := fun h => hE (by rw [← dV, h]; rfl)
    have eW : finrank ℂ W ≠ 0 := fun h => hE (by rw [← dW, h]; rfl)
    have : FiniteDimensional ℂ V := FiniteDimensional.of_finrank_pos (Nat.pos_of_ne_zero eV)
    have : FiniteDimensional ℂ W := FiniteDimensional.of_finrank_pos (Nat.pos_of_ne_zero eW)
    have cV : Fintype.card E = finrank ℂ (End ℂ V) := by
      rw [Module.finrank_linearMap, ← sq, dV, Nat.card_eq_fintype_card]
    have cW : Fintype.card E = finrank ℂ (End ℂ W) := by
      rw [Module.finrank_linearMap, ← sq, dW, Nat.card_eq_fintype_card]
    let bV := basisOfLinearIndependentOfCardEqFinrank (linInd h0 hc hX eV) cV
    let bW := basisOfLinearIndependentOfCardEqFinrank (linInd h0 hc hY eW) cW
    have hbV : ∀ a, bV a = X a := fun a => by simp [bV]
    have hbW : ∀ a, bW a = Y a := fun a => by simp [bW]
    let l : End ℂ V ≃ₗ[ℂ] End ℂ W := bV.equiv bW (Equiv.refl E)
    have hl : ∀ a, l (X a) = Y a := fun a => by
      rw [← hbV, ← hbW]
      simp [l]
    have hmul : ∀ x y, l (x * y) = l x * l y := by
      have h1 : (LinearMap.mul ℂ (End ℂ V)).compr₂ l.toLinearMap
          = (LinearMap.mul ℂ (End ℂ W)).compl₁₂ l.toLinearMap l.toLinearMap := by
        refine bV.ext fun a => bV.ext fun b => ?_
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          LinearEquiv.coe_coe, hbV]
        rw [hX.mul, map_smul, hl, hl, hl, hY.mul]
      intro x y
      exact LinearMap.congr_fun (LinearMap.congr_fun h1 x) y
    let f : End ℂ V ≃ₐ[ℂ] End ℂ W := AlgEquiv.ofLinearEquiv l
      (by rw [← hX.zero, hl, hY.zero]) hmul
    refine of_algEquiv ?_ f hl hρ hσ
    have h2 : Set.range X = Set.range bV := by
      congr 1
      exact funext fun a => (hbV a).symm
    rw [h2, bV.span_eq]
