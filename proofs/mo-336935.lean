import OMAStatements.S_mo_336935
import Mathlib

open CategoryTheory

namespace OMA_Helpers

open OMA.S_mo_336935

/-- Partial prime ideals. -/
structure PP {S : Type} [Ring S] (P : Set S) : Prop where
  zero : (0 : S) ∈ P
  one : (1 : S) ∉ P
  add : ∀ a b : S, a * b = b * a → a ∈ P → b ∈ P → a + b ∈ P
  mul : ∀ a b : S, a * b = b * a → a ∈ P → a * b ∈ P
  prime : ∀ a b : S, a * b = b * a → a * b ∈ P → a ∈ P ∨ b ∈ P

theorem PP.preimage {S T : Type} [Ring S] [Ring T] (f : S →+* T) {P : Set T} (h : PP P) :
    PP (f ⁻¹' P) where
  zero := by simpa using h.zero
  one := by simpa using h.one
  add a b c ha hb := by
    simpa using h.add (f a) (f b) (by rw [← map_mul, c, map_mul]) ha hb
  mul a b c ha := by
    simpa using h.mul (f a) (f b) (by rw [← map_mul, c, map_mul]) ha
  prime a b c hab := h.prime (f a) (f b) (by rw [← map_mul, c, map_mul]) (by simpa using hab)

def ppF : RingCat.{0}ᵒᵖ ⥤ Type where
  obj S := {P : Set S.unop // PP P}
  map f := TypeCat.ofHom (fun P => ⟨f.unop.hom ⁻¹' P.1, P.2.preimage _⟩)

def ppEquiv (C : Type) [CommRing C] : {P : Set C // PP P} ≃ PrimeSpectrum C where
  toFun P := ⟨{ carrier := P.1
                zero_mem' := P.2.zero
                add_mem' := fun {a b} ha hb => P.2.add a b (mul_comm _ _) ha hb
                smul_mem' := fun c x hx => by
                  have := P.2.mul x c (mul_comm _ _) hx
                  rwa [mul_comm] at this },
    { ne_top' := fun h => P.2.one ((Ideal.eq_top_iff_one _).1 h)
      mem_or_mem' := fun {a b} h => P.2.prime a b (mul_comm _ _) h }⟩
  invFun p := ⟨p.asIdeal, p.asIdeal.zero_mem, fun h => p.2.ne_top ((Ideal.eq_top_iff_one _).2 h),
    fun _ _ _ ha hb => p.asIdeal.add_mem ha hb, fun _ _ _ ha => p.asIdeal.mul_mem_right _ ha,
    fun _ _ _ h => p.2.mem_or_mem h⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem ppF_ext : ExtendsSpec ppF :=
  ⟨NatIso.ofComponents (fun C => (ppEquiv C.unop).toIso) (fun f => by ext x; rfl)⟩

theorem exists_PP {F : RingCat.{0}ᵒᵖ ⥤ Type} (hF : ExtendsSpec F) (S : Type) [Ring S]
    (x : pts F S) : ∃ P : Set S, PP P := by
  obtain ⟨i⟩ := hF
  let q : ∀ (C : Type) [CommRing C], (C →+* S) → PrimeSpectrum C := fun C _ g =>
    i.hom.app (Opposite.op (CommRingCat.of C)) (F.map (RingCat.ofHom g).op x)
  have hq : ∀ (C D : Type) [CommRing C] [CommRing D] (h : C →+* D) (g : D →+* S),
      q C (g.comp h) = PrimeSpectrum.comap h (q D g) := by
    intro C D _ _ h g
    have := ConcreteCategory.congr_hom (i.hom.naturality (CommRingCat.ofHom h).op)
      (F.map (RingCat.ofHom g).op x)
    refine Eq.trans ?_ this
    change i.hom.app _ _ = i.hom.app _ (F.map _ (F.map _ x))
    rw [← FunctorToTypes.map_comp_apply]
    rfl
  let ev : S → (Polynomial ℤ →+* S) := fun a => (Polynomial.aeval a).toRingHom
  let P : Set S := {a | Polynomial.X ∈ (q _ (ev a)).asIdeal}
  have key : ∀ (C : Type) [CommRing C] (g : C →+* S) (c : C),
      g c ∈ P ↔ c ∈ (q C g).asIdeal := by
    intro C _ g c
    have h1 : ev (g c) = g.comp (Polynomial.aeval c).toRingHom := by
      apply Polynomial.ringHom_ext' (Subsingleton.elim _ _)
      simp [ev]
    change Polynomial.X ∈ (q _ (ev (g c))).asIdeal ↔ _
    rw [h1, hq]
    simp [PrimeSpectrum.comap_asIdeal]
  have two : ∀ a b : S, a * b = b * a → ∃ (C : Type) (_ : CommRing C) (g : C →+* S) (c d : C),
      g c = a ∧ g d = b := by
    intro a b h
    refine ⟨Subring.closure {a, b}, Subring.closureCommRingOfComm ?_,
      (Subring.closure {a, b}).subtype, ⟨a, Subring.subset_closure (by simp)⟩,
      ⟨b, Subring.subset_closure (by simp)⟩, rfl, rfl⟩
    rintro x (rfl | rfl) y (rfl | rfl) <;> first | rfl | exact h | exact h.symm
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · have := (key ℤ (Int.castRingHom S) 0).2 (Ideal.zero_mem _)
    simpa using this
  · intro h
    have := (key ℤ (Int.castRingHom S) 1).1 (by simpa using h)
    exact (q ℤ (Int.castRingHom S)).2.ne_top ((Ideal.eq_top_iff_one _).2 this)
  · intro a b h ha hb
    obtain ⟨C, _, g, c, d, rfl, rfl⟩ := two a b h
    rw [← map_add, key]
    exact Ideal.add_mem _ ((key _ _ _).1 ha) ((key _ _ _).1 hb)
  · intro a b h ha
    obtain ⟨C, _, g, c, d, rfl, rfl⟩ := two a b h
    rw [← map_mul, key]
    exact Ideal.mul_mem_right _ _ ((key _ _ _).1 ha)
  · intro a b h hab
    obtain ⟨C, _, g, c, d, rfl, rfl⟩ := two a b h
    rw [← map_mul, key] at hab
    rw [key, key]
    exact (q C g).2.mem_or_mem hab

abbrev M4 := Matrix (Fin 4) (Fin 4) ℤ

def pr (a b c d : ℤ) : M4 := fun i j =>
  (4 / (a * a + b * b + c * c + d * d)) * (![a, b, c, d] i * ![a, b, c, d] j)

open Classical in
theorem basis_count {S : Type} [Ring S] {P : Set S} (hP : PP P) (h2 : IsUnit (2 : S))
    (f : M4 →+* S) (A B C D : M4)
    (h : A * B = 0 ∧ B * A = 0 ∧ A * C = 0 ∧ C * A = 0 ∧ A * D = 0 ∧ D * A = 0 ∧
      B * C = 0 ∧ C * B = 0 ∧ B * D = 0 ∧ D * B = 0 ∧ C * D = 0 ∧ D * C = 0 ∧
      A + B + C + D = 4) :
    (if f A ∈ P then 0 else 1) + (if f B ∈ P then 0 else 1) + (if f C ∈ P then 0 else 1) +
      (if f D ∈ P then 0 else 1) = 1 := by
  obtain ⟨ab, ba, ac, ca, ad, da, bc, cb, bd, db, cd, dc, hs⟩ := h
  have pz : ∀ X Y : M4, X * Y = 0 → Y * X = 0 → f X ∈ P ∨ f Y ∈ P := by
    intro X Y h1 h2
    apply hP.prime
    · rw [← map_mul, ← map_mul, h1, h2]
    · rw [← map_mul, h1, map_zero]; exact hP.zero
  have pa : ∀ X Y : M4, X * Y = Y * X → f X ∈ P → f Y ∈ P → f (X + Y) ∈ P := by
    intro X Y h hx hy
    rw [map_add]
    exact hP.add _ _ (by rw [← map_mul, h, map_mul]) hx hy
  have h4 : f 4 ∉ P := by
    intro h
    obtain ⟨u, hu⟩ : IsUnit (4 : S) := by
      have := h2.mul h2
      norm_num at this
      exact this
    have e : f 4 = (4 : S) := map_ofNat f 4
    rw [e, ← hu] at h
    have := hP.mul _ (↑u⁻¹ : S) (by simp) h
    exact hP.one (by simpa using this)
  have hall : ¬ (f A ∈ P ∧ f B ∈ P ∧ f C ∈ P ∧ f D ∈ P) := by
    rintro ⟨a, b, c, d⟩
    apply h4
    rw [← hs]
    refine pa _ _ ?_ (pa _ _ ?_ (pa _ _ ?_ a b) c) d <;> simp [add_mul, mul_add, *]
  have := pz _ _ ab ba
  have := pz _ _ ac ca
  have := pz _ _ ad da
  have := pz _ _ bc cb
  have := pz _ _ bd db
  have := pz _ _ cd dc
  split_ifs <;> simp_all

theorem no_PP {S : Type} [Ring S] {P : Set S} (hP : PP P) (h2 : IsUnit (2 : S))
    (f : M4 →+* S) : False := by
  have b := basis_count hP h2 f
  have b1 := b (pr 0 0 0 1) (pr 0 0 1 0) (pr 1 1 0 0) (pr 1 (-1) 0 0) (by decide +kernel)
  have b2 := b (pr 0 0 0 1) (pr 0 1 0 0) (pr 1 0 1 0) (pr 1 0 (-1) 0) (by decide +kernel)
  have b3 := b (pr 1 (-1) 1 (-1)) (pr 1 (-1) (-1) 1) (pr 1 1 0 0) (pr 0 0 1 1) (by decide +kernel)
  have b4 := b (pr 1 (-1) 1 (-1)) (pr 1 1 1 1) (pr 1 0 (-1) 0) (pr 0 1 0 (-1)) (by decide +kernel)
  have b5 := b (pr 0 0 1 0) (pr 0 1 0 0) (pr 1 0 0 1) (pr 1 0 0 (-1)) (by decide +kernel)
  have b6 := b (pr 1 (-1) (-1) 1) (pr 1 1 1 1) (pr 1 0 0 (-1)) (pr 0 1 (-1) 0) (by decide +kernel)
  have b7 := b (pr 1 1 (-1) 1) (pr 1 1 1 (-1)) (pr 1 (-1) 0 0) (pr 0 0 1 1) (by decide +kernel)
  have b8 := b (pr 1 1 (-1) 1) (pr (-1) 1 1 1) (pr 1 0 1 0) (pr 0 1 0 (-1)) (by decide +kernel)
  have b9 := b (pr 1 1 1 (-1)) (pr (-1) 1 1 1) (pr 1 0 0 1) (pr 0 1 (-1) 0) (by decide +kernel)
  clear b
  omega

theorem empty_pts {F : RingCat.{0}ᵒᵖ ⥤ Type} (hF : ExtendsSpec F) (R S : Type) [Ring R] [Ring S]
    (h2 : IsUnit (2 : R)) (f : Matrix (Fin 4) (Fin 4) R →+* S) : IsEmpty (pts F S) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨P, hP⟩ := exists_PP hF S x
  refine no_PP hP ?_ (f.comp (Int.castRingHom R).mapMatrix)
  have := (h2.map (Matrix.scalar (Fin 4))).map f
  rwa [map_ofNat, map_ofNat] at this

theorem derived_equiv {A B : Type 1} [Category.{0} A] [Category.{0} B] [Abelian A] [Abelian B]
    [HasDerivedCategory.{1} A] [HasDerivedCategory.{1} B] (e : A ≌ B) :
    Nonempty (DerivedCategory A ≌ DerivedCategory B) := by
  haveI : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  haveI : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let Φ := e.functor.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ)
  let Ψ := e.inverse.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ)
  let E := e.mapHomologicalComplex (ComplexShape.up ℤ)
  haveI : Φ.IsLocalizedEquivalence :=
    Φ.isLocalizedEquivalence_of_unit_of_unit Ψ E.unitIso.hom E.counitIso.inv
      (fun X => (inferInstance : QuasiIso (E.unitIso.hom.app X)))
      (fun X => (inferInstance : QuasiIso (E.counitIso.inv.app X)))
  exact ⟨(Φ.localizedFunctor DerivedCategory.Q DerivedCategory.Q).asEquivalence⟩

theorem nonempty_rat {F : RingCat.{0}ᵒᵖ ⥤ Type} (hF : ExtendsSpec F) : Nonempty (pts F ℚ) := by
  obtain ⟨i⟩ := hF
  exact ⟨i.inv.app (Opposite.op (CommRingCat.of ℚ)) (⊥ : PrimeSpectrum ℚ)⟩

theorem empty_mat {F : RingCat.{0}ᵒᵖ ⥤ Type} (hF : ExtendsSpec F) :
    IsEmpty (pts F (Matrix (Fin 4) (Fin 4) ℚ)) :=
  empty_pts hF ℚ _ (by norm_num) (RingHom.id _)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_336935.main := by
  refine ⟨⟨ppF, ppF_ext⟩, fun F hF => ⟨fun R S _ _ h2 f => empty_pts hF R S h2 f, ?_, ?_⟩⟩
  · intro h
    obtain ⟨e⟩ := h ℚ (Matrix (Fin 4) (Fin 4) ℚ) ⟨ModuleCat.matrixEquivalence ℚ 0⟩
    exact (empty_mat hF).elim (e (nonempty_rat hF).some)
  · intro h
    letI : HasDerivedCategory.{1} (ModuleCat.{0} ℚ) := HasDerivedCategory.standard _
    letI : HasDerivedCategory.{1} (ModuleCat.{0} (Matrix (Fin 4) (Fin 4) ℚ)) :=
      HasDerivedCategory.standard _
    obtain ⟨e⟩ := h ℚ (Matrix (Fin 4) (Fin 4) ℚ) (derived_equiv (ModuleCat.matrixEquivalence ℚ 0))
    exact (empty_mat hF).elim (e (nonempty_rat hF).some)
