import OMAStatements.S_mo_442607
import Mathlib

open CategoryTheory

namespace OMA_Helpers

theorem split_of_mono (T : Type 1) [Category.{0} T] [Preadditive T] [Limits.HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] (X Y : T) (f : X ⟶ Y) (hf : Mono f) :
    ∃ r : Y ⟶ X, f ≫ r = 𝟙 X := by
  obtain ⟨Z, g, h, H⟩ := Pretriangulated.distinguished_cocone_triangle f
  have h1 : h ≫ f⟦(1:ℤ)⟧' = 0 := Pretriangulated.comp_distTriang_mor_zero₃₁ _ H
  have h0 : h = 0 := (cancel_mono (f⟦(1:ℤ)⟧')).1 (by rw [h1, Limits.zero_comp])
  subst h0
  have key : ∀ {W V : T} (a : W ⟶ V) (b : V ⟶ X), a = 0 → (-(a ≫ b)) ≫ 𝟙 X = 0 := by
    intro W V a b ha
    subst ha
    simp
  obtain ⟨r, hr⟩ := Pretriangulated.Triangle.yoneda_exact₂ _
    (Pretriangulated.inv_rot_of_distTriang _ H) (𝟙 X)
    (key _ _ (Functor.map_zero (shiftFunctor T (-1:ℤ)) _ _))
  exact ⟨r, hr.symm⟩

theorem split_of_equiv (T : Type 1) [Category.{0} T] [Preadditive T] [Limits.HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] (C : Type 1) [Category.{0} C]
    (e : C ≌ T) (X Y : C) (f : X ⟶ Y) (hf : Mono f) : ∃ r : Y ⟶ X, f ≫ r = 𝟙 X := by
  obtain ⟨r, hr⟩ := split_of_mono T _ _ (e.functor.map f) inferInstance
  refine ⟨e.functor.preimage r, e.functor.map_injective ?_⟩
  simp [hr]

open Polynomial in
theorem trace_split {L V : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (T : Module.End L V) (u v q : L[X]) (n r : ℕ) (h : u * X ^ n + v * q = 1)
    (hp : aeval T (X ^ r * q) = 0) :
    LinearMap.trace L V T = LinearMap.trace L V (aeval T (X * (u * X ^ n))) := by
  have hn : IsNilpotent (aeval T (X * (v * q))) := by
    refine ⟨r + 1, ?_⟩
    rw [← map_pow]
    have : (X * (v * q)) ^ (r+1) = (X * v ^ (r+1) * q ^ r) * (X ^ r * q) := by ring
    rw [this, map_mul, hp, mul_zero]
  have h2 := (LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero
  have h3 : T = aeval T (X * (u * X ^ n)) + aeval T (X * (v * q)) := by
    rw [← map_add, ← mul_add, h, mul_one, aeval_X]
  conv_lhs => rw [h3]
  rw [map_add, h2, add_zero]

open Polynomial in
theorem trace_eq {L V W : Type} [Field L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    [AddCommGroup W] [Module L W] [FiniteDimensional L W]
    (S : Module.End L V) (T : Module.End L W) (n : ℕ)
    (h : ∀ m, n ≤ m → LinearMap.trace L V (S ^ m) = LinearMap.trace L W (T ^ m)) :
    LinearMap.trace L V S = LinearMap.trace L W T := by
  have hp : S.charpoly * T.charpoly ≠ 0 :=
    mul_ne_zero S.charpoly_monic.ne_zero T.charpoly_monic.ne_zero
  obtain ⟨q, hq, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hp 0
  rw [C_0, sub_zero] at hq hd
  obtain ⟨u, v, huv⟩ : IsCoprime (X ^ n) q :=
    ((irreducible_X.coprime_iff_not_dvd).2 hd).pow_left
  rw [trace_split S u v q n _ huv (by rw [← hq, map_mul, LinearMap.aeval_self_charpoly, zero_mul]),
    trace_split T u v q n _ huv (by rw [← hq, map_mul, LinearMap.aeval_self_charpoly, mul_zero])]
  have e : X * (u * X ^ n) = u * X ^ (n+1) := by ring
  rw [e]
  clear huv e
  induction u using Polynomial.induction_on' with
  | add a b ha hb => simp only [add_mul, map_add, ha, hb]
  | monomial i a =>
    have : (monomial i a : L[X]) * X ^ (n+1) = C a * X ^ (i + (n+1)) := by
      rw [← C_mul_X_pow_eq_monomial]; ring
    rw [this]
    simp only [map_mul, aeval_C, map_pow, aeval_X, ← Algebra.smul_def, map_smul]
    rw [h _ (by omega)]

theorem part4 (k L A H₀ H₁ : Type) [Field k] [Field L] [Algebra k L] [Ring A] [Algebra k A]
      [AddCommGroup H₀] [Module L H₀] [FiniteDimensional L H₀] [AddCommGroup H₁] [Module L H₁] [FiniteDimensional L H₁]
      (ρ₀ : A →+* Module.End L H₀) (ρ₁ : A →+* Module.End L H₁) (t : A →ₗ[k] k)
      (ht : ∀ a, algebraMap k L (t a) = LinearMap.trace L H₀ (ρ₀ a) - LinearMap.trace L H₁ (ρ₁ a)) :
        ∃ (B : Type) (_ : Ring B) (_ : Algebra k B) (π : A →ₐ[k] B), Function.Surjective π ∧
          (∀ a, π a = 0 ↔ ∀ b, t (a * b) = 0) ∧ Module.Finite k B ∧ IsSemisimpleRing B := by
  have inj := (algebraMap k L).injective
  have hc : ∀ a b, t (a * b) = t (b * a) := fun a b => inj (by
    rw [ht, ht, ρ₀.map_mul, ρ₁.map_mul, ρ₀.map_mul, ρ₁.map_mul, LinearMap.trace_mul_comm,
      LinearMap.trace_mul_comm L (ρ₁ a)])
  let I : Ideal A :=
    { carrier := {a | ∀ b, t (a * b) = 0}
      add_mem' := fun {x y} hx hy b => by rw [add_mul, map_add, hx b, hy b, add_zero]
      zero_mem' := fun b => by simp
      smul_mem' := fun c x hx b => by
        rw [smul_eq_mul, mul_assoc, hc, mul_assoc]; exact hx _ }
  have hI : ∀ a, a ∈ I ↔ ∀ b, t (a * b) = 0 := fun a => Iff.rfl
  haveI : I.IsTwoSided := ⟨fun {a} b ha c => by rw [mul_assoc]; exact ha _⟩
  have hπ : ∀ a, Ideal.Quotient.mkₐ k I a = 0 ↔ ∀ b, t (a * b) = 0 := fun a => by
    rw [← hI]; exact Ideal.Quotient.eq_zero_iff_mem
  have hs : Function.Surjective (Ideal.Quotient.mkₐ k I) := Ideal.Quotient.mk_surjective
  -- finiteness
  have hfin : Module.Finite k (A ⧸ I) := by
    let R : A → Module.End L H₀ × Module.End L H₁ := fun a => (ρ₀ a, ρ₁ a)
    obtain ⟨s, hsub, hspan⟩ := Submodule.fg_span_iff_fg_span_finset_subset (R := L) (Set.range R) |>.1
      (IsNoetherian.noetherian _)
    have hsub' : ∀ x, x ∈ s → ∃ a, R a = x := fun x hx => hsub hx
    choose! c hcs using hsub'
    let F : A →ₗ[k] (s → k) := LinearMap.pi fun i => t ∘ₗ LinearMap.mulRight k (c i)
    have hF : LinearMap.ker F = LinearMap.ker (Ideal.Quotient.mkₐ k I).toLinearMap := by
      ext a
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      refine Iff.trans ?_ (hπ a).symm
      constructor
      · intro h b
        let τ : Module.End L H₀ × Module.End L H₁ →ₗ[L] L :=
          (LinearMap.trace L H₀ ∘ₗ LinearMap.mulLeft L (ρ₀ a)) ∘ₗ LinearMap.fst L _ _ -
          (LinearMap.trace L H₁ ∘ₗ LinearMap.mulLeft L (ρ₁ a)) ∘ₗ LinearMap.snd L _ _
        have hτ : ∀ b, τ (R b) = algebraMap k L (t (a * b)) := fun b => by
          rw [ht, ρ₀.map_mul, ρ₁.map_mul]; rfl
        have hle : Submodule.span L (Set.range R) ≤ LinearMap.ker τ := by
          rw [hspan, Submodule.span_le]
          intro x hx
          have h1 : t (a * c x) = 0 := congrFun h ⟨x, hx⟩
          have h2 := hτ (c x)
          rw [hcs x hx, h1, map_zero] at h2
          exact h2
        have h3 : τ (R b) = 0 := hle (Submodule.subset_span ⟨b, rfl⟩)
        exact inj (by rw [← hτ, h3, map_zero])
      · intro h
        funext i
        exact h _
    have e1 := (LinearMap.quotKerEquivOfSurjective (Ideal.Quotient.mkₐ k I).toLinearMap hs)
    rw [← hF] at e1
    haveI : Module.Finite k (A ⧸ LinearMap.ker F) :=
      Module.Finite.equiv F.quotKerEquivRange.symm
    exact Module.Finite.equiv e1
  refine ⟨A ⧸ I, inferInstance, inferInstance, Ideal.Quotient.mkₐ k I, hs, hπ, hfin, ?_⟩
  haveI : IsArtinianRing (A ⧸ I) := IsArtinianRing.of_finite k _
  rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
  intro x hx
  obtain ⟨a, rfl⟩ := hs x
  rw [Submodule.mem_bot, hπ]
  intro b
  obtain ⟨n, hn⟩ := IsSemiprimaryRing.isNilpotent (R := A ⧸ I)
  have hab : Ideal.Quotient.mkₐ k I (a * b) ∈ Ring.jacobson (A ⧸ I) := by
    rw [map_mul]; exact Ideal.mul_mem_right _ _ hx
  have hz : Ideal.Quotient.mkₐ k I ((a * b) ^ n) = 0 := by
    have := Ideal.pow_mem_pow hab n
    rw [hn] at this
    rw [map_pow]; exact this
  rw [hπ] at hz
  apply inj
  rw [ht, map_zero, sub_eq_zero]
  refine trace_eq _ _ n fun m hm => ?_
  rw [← map_pow, ← map_pow, ← sub_eq_zero, ← ht]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, hz, map_zero]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_442607.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro T _ _ _ _ _ _ X Y f hf
    exact OMA_Helpers.split_of_mono T X Y f hf
  · intro T _ _ _ _ _ _ C _ _ ⟨e⟩ S hS
    obtain ⟨r, hr⟩ := OMA_Helpers.split_of_equiv T C e _ _ S.f hS.mono_f
    haveI := hS.epi_g
    exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g⟩
  · intro T _ _ _ _ _ _
    refine ⟨fun e => ?_⟩
    let f : ModuleCat.of ℤ ℤ ⟶ ModuleCat.of ℤ ℤ := ModuleCat.ofHom (LinearMap.mulLeft ℤ (2:ℤ))
    have hf : Mono f := by
      rw [ModuleCat.mono_iff_injective]
      intro a b hab
      have : (2:ℤ) * a = 2 * b := hab
      exact mul_left_cancel₀ two_ne_zero this
    obtain ⟨r, hr⟩ := OMA_Helpers.split_of_equiv T _ e _ _ f hf
    have h1 : r.hom ((2:ℤ) * 1) = (1:ℤ) := congrArg (fun g => g.hom (1:ℤ)) hr
    have h2 : r.hom ((2:ℤ) * 1) = (2:ℤ) * (r.hom (1:ℤ) : ℤ) := r.hom.map_smul (2:ℤ) (1:ℤ)
    have h3 : (2:ℤ) * (r.hom (1:ℤ) : ℤ) = 1 := h2.symm.trans h1
    generalize (r.hom (1:ℤ) : ℤ) = z at h3
    omega
  · intro k L A H₀ H₁ _ _ _ _ _ _ _ _ _ _ _ ρ₀ ρ₁ t ht
    exact OMA_Helpers.part4 k L A H₀ H₁ ρ₀ ρ₁ t ht
