import OMAStatements.S_mo_84959
import Mathlib
namespace OMA_H_O
open CategoryTheory Limits OMA.S_mo_84959
open scoped TensorProduct
universe v u

theorem idem (k K : Type) [Field k] [Field K] [Algebra k K] [Module.Finite k K] [Algebra.IsSeparable k K]
    (h : ∀ e : K ⊗[k] K, IsIdempotentElem e → e = 0 ∨ e = 1) : Module.finrank k K = 1 := by
  have hu : Algebra.FormallyUnramified k K := Algebra.FormallyUnramified.of_isSeparable k K
  obtain ⟨t, h1, h2⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.mp hu
  have key : ∀ x : K ⊗[k] K, x * t = (Algebra.TensorProduct.lmul' k x) ⊗ₜ[k] 1 * t := by
    intro x
    induction x with
    | zero => simp
    | add x y hx hy => rw [add_mul, hx, hy, map_add, TensorProduct.add_tmul, add_mul]
    | tmul a b =>
      have hb := h1 b
      rw [sub_mul, sub_eq_zero] at hb
      have e1 : a ⊗ₜ[k] b = (a ⊗ₜ[k] (1:K)) * ((1:K) ⊗ₜ[k] b) := by simp
      have e2 : (Algebra.TensorProduct.lmul' k (a ⊗ₜ[k] b)) ⊗ₜ[k] (1:K) = (a ⊗ₜ[k] (1:K)) * (b ⊗ₜ[k] (1:K)) := by simp
      rw [e2, e1, mul_assoc, mul_assoc, hb]
  have h2' : Algebra.TensorProduct.lmul' k t = 1 := h2
  have ht : IsIdempotentElem t := by
    have := key t
    rw [h2', ← Algebra.TensorProduct.one_def, one_mul] at this
    exact this
  rcases h t ht with h0 | h0
  · rw [h0, map_zero] at h2'; exact absurd h2' zero_ne_one
  · subst h0
    have inj : Function.Injective (Algebra.TensorProduct.lmul' k (S := K)).toLinearMap := by
      intro x y hxy
      have hx := key x
      have hy := key y
      have hxy' : Algebra.TensorProduct.lmul' k x = Algebra.TensorProduct.lmul' k y := hxy
      rw [mul_one, mul_one] at hx hy
      rw [hx, hy, hxy']
    have := LinearMap.finrank_le_finrank_of_injective inj
    rw [Module.finrank_tensorProduct] at this
    have hp : 0 < Module.finrank k K := Module.finrank_pos
    nlinarith

theorem p1 (k : Type) [Field k] (H : Type u) [Category.{v} H] (C : Cohesion H) (R : Realization k H)
    (h : ∀ (K : Type) [Field K] [Algebra k K] [Module.Finite k K], Nonempty (Unique (C.shape.obj (R.j.obj (spec k K))))) :
    IsSepClosed k := by
  have ne : ∀ (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A] [Nontrivial A],
      Nonempty (C.shape.obj (R.j.obj (spec k A))) := by
    intro A _ _ _ _
    obtain ⟨m, hm⟩ := Ideal.exists_maximal A
    letI : Field (A ⧸ m) := Ideal.Quotient.field m
    obtain ⟨q⟩ := h (A ⧸ m)
    exact ⟨C.shape.map (R.j.map (specMap (Ideal.Quotient.mkₐ k m))) q.default⟩
  have conn : ∀ (K : Type) [Field K] [Algebra k K] [Module.Finite k K] (e : K ⊗[k] K),
      IsIdempotentElem e → e = 0 ∨ e = 1 := by
    intro K _ _ _ e he
    by_contra hcon
    push Not at hcon
    obtain ⟨q⟩ := h K
    have ss : Subsingleton (C.shape.obj (R.j.obj (spec k K))) := @Unique.instSubsingleton _ q
    haveI := C.shape_prod
    obtain ⟨l⟩ := R.prod K K
    have l' := mapIsLimitOfPreservesOfIsLimit C.shape _ _ l
    have sub : ∀ x y : C.shape.obj (R.j.obj (spec k (K ⊗[k] K))), x = y := by
      intro x y
      have := BinaryFan.IsLimit.hom_ext l' (f := (↾(fun _ : PUnit => x))) (g := (↾(fun _ : PUnit => y)))
        (by ext; exact ss.elim _ _) (by ext; exact ss.elim _ _)
      exact ConcreteCategory.congr_hom this PUnit.unit
    let E := AlgEquiv.prodQuotientOfIsIdempotentElem k he he.one_sub (by simp) (by rw [mul_sub, mul_one, he.eq, sub_self])
    haveI : Nontrivial ((K ⊗[k] K) ⧸ Ideal.span {e}) := by
      rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
      intro hu
      exact hcon.2 ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp he)
    haveI : Nontrivial ((K ⊗[k] K) ⧸ Ideal.span {1 - e}) := by
      rw [Ideal.Quotient.nontrivial_iff, Ne, Ideal.span_singleton_eq_top]
      intro hu
      have := (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp he.one_sub
      exact hcon.1 (by simpa using this)
    obtain ⟨a⟩ := ne ((K ⊗[k] K) ⧸ Ideal.span {e})
    obtain ⟨b⟩ := ne ((K ⊗[k] K) ⧸ Ideal.span {1 - e})
    obtain ⟨c⟩ := R.coprod ((K ⊗[k] K) ⧸ Ideal.span {e}) ((K ⊗[k] K) ⧸ Ideal.span {1 - e})
    haveI := C.adj₁.leftAdjoint_preservesColimits
    have c' := mapIsColimitOfPreservesOfIsColimit C.shape _ _ c
    obtain ⟨d, d1, d2⟩ := BinaryCofan.IsColimit.desc' c' (↾(fun _ => true)) (↾(fun _ => false))
    have hid : specMap E.toAlgHom ≫ specMap E.symm.toAlgHom = 𝟙 _ := by
      apply Quiver.Hom.unop_inj
      ext x
      exact E.apply_symm_apply x
    have sub2 : ∀ x y : C.shape.obj (R.j.obj (spec k (((K ⊗[k] K) ⧸ Ideal.span {e}) × ((K ⊗[k] K) ⧸ Ideal.span {1 - e})))), x = y := by
      have hh : ∀ x, C.shape.map (R.j.map (specMap E.symm.toAlgHom)) (C.shape.map (R.j.map (specMap E.toAlgHom)) x) = x := by
        intro x
        have h0 := congrArg (fun f => C.shape.map (R.j.map f)) hid
        simp only [Functor.map_comp] at h0
        have this := h0.trans ((congrArg (fun f => C.shape.map f) (R.j.map_id _)).trans (C.shape.map_id _))
        exact ConcreteCategory.congr_hom this x
      intro x y
      rw [← hh x, ← hh y, sub (C.shape.map (R.j.map (specMap E.toAlgHom)) x)]
    have d1' := ConcreteCategory.congr_hom d1 a
    have d2' := ConcreteCategory.congr_hom d2 b
    have := congrArg d (sub2 (C.shape.map (R.j.map (specMap (AlgHom.fst k _ _))) a) (C.shape.map (R.j.map (specMap (AlgHom.snd k _ _))) b))
    exact Bool.noConfusion (d1'.symm.trans (this.trans d2'))
  refine (isSepClosed_iff_isPurelyInseparable_algebraicClosure k (AlgebraicClosure k)).mpr ⟨inferInstance, fun x hx => ?_⟩
  have hx' : IsSeparable k x := hx
  haveI := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable k (AlgebraicClosure k)).mpr hx'
  haveI : Module.Finite k (IntermediateField.adjoin k {x}) := IntermediateField.adjoin.finiteDimensional hx'.isIntegral
  have := idem k (IntermediateField.adjoin k {x}) (conn _)
  rw [IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff] at this
  exact IntermediateField.mem_bot.mp this

def CT : Cohesion Type where
  shape := 𝟭 _
  disc := 𝟭 _
  points := 𝟭 _
  codisc := 𝟭 _
  adj₁ := Adjunction.id
  adj₂ := Adjunction.id
  adj₃ := Adjunction.id
  full := inferInstance
  faithful := inferInstance
  shape_prod := inferInstance

variable (k : Type) [Field k]
noncomputable def J : (FinAlg k)ᵒᵖ ⥤ Type where
  obj A := (A.unop.obj →ₐ[k] AlgebraicClosure k)
  map f := ↾(fun φ => φ.comp f.unop.hom.hom)

theorem lft {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A × B →ₐ[k] AlgebraicClosure k)
    (h : φ (1, 0) = 1) : ∃ ψ : A →ₐ[k] AlgebraicClosure k, ψ.comp (AlgHom.fst k A B) = φ := by
  refine ⟨AlgHom.ofLinearMap (φ.toLinearMap ∘ₗ LinearMap.inl k A B) h (fun x y => ?_), ?_⟩
  · change φ (x * y, 0) = φ (x, 0) * φ (y, 0)
    rw [← map_mul]; simp
  · ext x
    change φ (x.1, 0) = φ x
    have : φ (x * (1, 0)) = φ x := by rw [map_mul, h, mul_one]
    rw [← this]; congr 1; ext <;> simp

theorem rgt {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (φ : A × B →ₐ[k] AlgebraicClosure k)
    (h : φ (0, 1) = 1) : ∃ ψ : B →ₐ[k] AlgebraicClosure k, ψ.comp (AlgHom.snd k A B) = φ := by
  refine ⟨AlgHom.ofLinearMap (φ.toLinearMap ∘ₗ LinearMap.inr k A B) h (fun x y => ?_), ?_⟩
  · change φ (0, x * y) = φ (0, x) * φ (0, y)
    rw [← map_mul]; simp
  · ext x
    change φ (0, x.2) = φ x
    have : φ (x * (0, 1)) = φ x := by rw [map_mul, h, mul_one]
    rw [← this]; congr 1; ext <;> simp

theorem liftL {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] AlgebraicClosure k)
    (g : B →ₐ[k] AlgebraicClosure k) : (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) : A ⊗[k] B →ₐ[k] _).comp
      (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B) = f := by
  apply AlgHom.ext; intro a; simp
theorem liftR {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] AlgebraicClosure k)
    (g : B →ₐ[k] AlgebraicClosure k) : (Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) : A ⊗[k] B →ₐ[k] _).comp
      (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B) = g := by
  apply AlgHom.ext; intro a; simp
theorem liftU {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (m : A ⊗[k] B →ₐ[k] AlgebraicClosure k) :
    m = Algebra.TensorProduct.lift (m.comp (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B))
      (m.comp (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)) (fun _ _ => Commute.all _ _) := by
  apply AlgHom.ext; intro x
  induction x with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b => simp [← map_mul]

noncomputable def RT : Realization k Type where
  j := J k
  prod A B _ _ _ _ _ _ := ⟨BinaryFan.IsLimit.mk _
    (fun f g => ↾(fun t => (Algebra.TensorProduct.lift (f t) (g t) (fun _ _ => Commute.all _ _) : A ⊗[k] B →ₐ[k] AlgebraicClosure k)))
    (fun f g => by ext t; exact liftL k (f t) (g t))
    (fun f g => by ext t; exact liftR k (f t) (g t))
    (fun f g m h1 h2 => by
      subst h1 h2
      ext t
      exact liftU k (m t))⟩
  coprod A B _ _ _ _ _ _ := by
    rw [Types.binaryCofan_isColimit_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro (φ : A →ₐ[k] _) (ψ : A →ₐ[k] _) h
      have h' : φ.comp (AlgHom.fst k A B) = ψ.comp (AlgHom.fst k A B) := h
      exact AlgHom.ext fun a => DFunLike.congr_fun h' (a, 0)
    · intro (φ : B →ₐ[k] _) (ψ : B →ₐ[k] _) h
      have h' : φ.comp (AlgHom.snd k A B) = ψ.comp (AlgHom.snd k A B) := h
      exact AlgHom.ext fun a => DFunLike.congr_fun h' (0, a)
    · rw [Set.disjoint_iff_forall_ne]
      rintro _ ⟨(φ : A →ₐ[k] _), rfl⟩ _ ⟨(ψ : B →ₐ[k] _), rfl⟩ h
      have h' : φ.comp (AlgHom.fst k A B) = ψ.comp (AlgHom.snd k A B) := h
      have := DFunLike.congr_fun h' (1, 0)
      simp at this
    · refine codisjoint_iff.mpr (Set.eq_univ_iff_forall.mpr ?_)
      intro (φ : A × B →ₐ[k] AlgebraicClosure k)
      have hi : IsIdempotentElem (φ (1, 0)) := by
        change _ * _ = _
        rw [← map_mul]; simp
      rcases IsIdempotentElem.iff_eq_zero_or_one.mp hi with h | h
      · refine Or.inr ?_
        have h1 : φ (1, 0) + φ (0, 1) = 1 := by
          rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
          exact map_one φ
        rw [h, zero_add] at h1
        exact rgt k φ h1
      · refine Or.inl ?_
        exact lft k φ h

theorem p2 : ∃ (C : Cohesion Type) (R : Realization k Type), C.PiecesHavePoints ∧
      (∀ (A : Type) [CommRing A] [Algebra k A] [Module.Finite k A], Nonempty (C.shape.obj (R.j.obj (spec k A)) ≃ (A →ₐ[k] AlgebraicClosure k))) ∧
      (IsSepClosed k → ∀ (K : Type) [Field K] [Algebra k K] [Module.Finite k K], Nonempty (Unique (C.shape.obj (R.j.obj (spec k K))))) := by
  refine ⟨CT, RT k, fun X x => ⟨x, rfl⟩, fun A _ _ _ => ⟨Equiv.refl _⟩, fun _ K _ _ _ => ?_⟩
  haveI : Subsingleton (K →ₐ[k] AlgebraicClosure k) := inferInstance
  exact ⟨(uniqueOfSubsingleton (IsAlgClosed.lift : K →ₐ[k] AlgebraicClosure k) : Unique (K →ₐ[k] AlgebraicClosure k))⟩

theorem p3 (k : Type) [NormedField k] [IsUltrametricDist k] (r : ℝ) (hr : 0 < r) :
    ∃ w : AbsoluteValue (Polynomial k) ℝ, IsNonarchimedean w ∧ (∀ a, w (Polynomial.C a) = ‖a‖) ∧ w Polynomial.X = r := by
  let v : AbsoluteValue k ℝ := NormedField.toAbsoluteValue k
  have hv : IsNonarchimedean v := fun x y => IsUltrametricDist.norm_add_le_max x y
  haveI := Polynomial.gaussNorm_isAbsoluteValue hv hr
  refine ⟨IsAbsoluteValue.toAbsoluteValue (Polynomial.gaussNorm v r), Polynomial.isNonarchimedean_gaussNorm v hv hr.le,
    fun a => Polynomial.gaussNorm_C v r a, ?_⟩
  change Polynomial.gaussNorm v r Polynomial.X = r
  rw [← Polynomial.monomial_one_one_eq_X, Polynomial.gaussNorm_monomial]
  simp
end OMA_H_O

theorem OMA.solution : type_of% @OMA.S_mo_84959.main := by
  refine ⟨fun k _ H _ C R h => OMA_H_O.p1 k H C R h, fun k _ => OMA_H_O.p2 k, fun k _ _ r hr hn => ⟨OMA_H_O.p3 k r hr, ?_⟩⟩
  intro H _ C hC X ⟨e⟩
  refine ⟨fun x => ?_⟩
  obtain ⟨y, -⟩ := hC X x
  have z := C.adj₁.counit.app _ y
  exact hn _ (e z).2
