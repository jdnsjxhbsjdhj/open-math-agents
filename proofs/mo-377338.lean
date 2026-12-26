import OMAStatements.S_mo_377338
import Mathlib

open CategoryTheory OMA.S_mo_377338

namespace OMA_Helpers

lemma F1 (k : ℕ) (x : ZMod (2 ^ (k + 1))) : ∃ y, x = 2 * y ∨ x = 1 + 2 * y := by
  haveI : NeZero (2 ^ (k + 1)) := ⟨by positivity⟩
  obtain ⟨v, rfl⟩ := ZMod.natCast_zmod_surjective x
  rcases Nat.even_or_odd' v with ⟨c, h | h⟩
  · exact ⟨c, Or.inl (by rw [h]; push_cast; ring)⟩
  · exact ⟨c, Or.inr (by rw [h]; push_cast; ring)⟩

lemma F2 (k : ℕ) (y : ZMod (2 ^ (k + 1))) : (1 : ZMod (2 ^ (k + 1))) ≠ 2 * y := by
  intro h
  have := congrArg (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)) h
  rw [map_mul, map_one, map_ofNat] at this
  generalize (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)) y = z at this
  revert z; decide

lemma F3 (k : ℕ) (x : ZMod (2 ^ (k + 1))) (h : 2 * x = 0) : x = 0 ∨ x = 2 ^ k := by
  haveI : NeZero (2 ^ (k + 1)) := ⟨by positivity⟩
  have hv := ZMod.val_lt x
  rw [← ZMod.natCast_zmod_val x] at h ⊢
  generalize x.val = v at *
  have h2 : ((2 * v : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff, pow_succ, mul_comm] at h2
  obtain ⟨c, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
  have hc : c < 2 := by
    rw [pow_succ] at hv; exact Nat.lt_of_mul_lt_mul_left hv
  interval_cases c
  · left; simp
  · right; simp

lemma F4 (k : ℕ) : (2 ^ k : ZMod (2 ^ (k + 1))) ≠ 0 := by
  intro h
  have h2 : ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) = 0 := by push_cast; exact h
  rw [ZMod.natCast_eq_zero_iff] at h2
  have := Nat.le_of_dvd (by positivity) h2
  rw [pow_succ] at this
  have : 0 < 2 ^ k := by positivity
  omega

lemma F5 (k : ℕ) : (2 * 2 ^ k : ZMod (2 ^ (k + 1))) = 0 := by
  have h : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) = 0 := ZMod.natCast_self _
  rw [← h]; push_cast; ring

lemma gen (x : ℤˣ) : x ∈ Subgroup.zpowers (-1 : ℤˣ) := by
  rcases Int.units_eq_one_or x with rfl | rfl
  · exact one_mem _
  · exact Subgroup.mem_zpowers _

universe u

lemma cardQ {k A H : Type u} [CommRing k] [AddCommGroup A] [AddCommGroup H] [Module k A]
    [Module k H] (K R : Submodule k A)
    (p : K →ₗ[k] H) (hp : Function.Surjective p) (h : ∀ x, p x = 0 ↔ x.1 ∈ R)
    (e : A) (he : e ∈ K) (he' : e ∉ R) (h2 : ∀ x ∈ K, x ∈ R ∨ x - e ∈ R) :
    Nat.card H = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨0, p ⟨e, he⟩, fun h0 => he' ((h _).1 h0.symm), ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := hp y
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  rcases h2 x.1 x.2 with h3 | h3
  · exact Or.inl ((h _).2 h3)
  · right
    rw [← sub_eq_zero, ← map_sub]
    exact (h _).2 h3

lemma sub_apply (n : ℕ) (A : Type) [AddCommGroup A] (x : A) :
    (Rep.applyAsHom (Coef n A) (-1 : ℤˣ) - 𝟙 (Coef n A)).hom.toLinearMap x =
    ((-1 : ℤ) ^ n) • x - x := by
  change (signAct n A (-1)) x - x = _
  simp [signAct]

lemma norm_apply (n : ℕ) (A : Type) [AddCommGroup A] (x : A) :
    (Coef n A).ρ.norm x = x + ((-1 : ℤ) ^ n) • x := by
  simp [Representation.norm, signAct]

lemma cardEven {k G : Type u} [CommRing k] [CommGroup G] [Fintype G] [DecidableEq G]
    (A : Rep.{u} k G) (i : ℕ) (h : Even i) (hi : 1 ≤ i) (a : G)
    (g : ∀ x, x ∈ Subgroup.zpowers a) (e : A)
    (he : e ∈ LinearMap.ker A.ρ.norm)
    (he' : e ∉ LinearMap.range (Rep.applyAsHom A a - 𝟙 A).hom.toLinearMap)
    (h2 : ∀ x ∈ LinearMap.ker A.ρ.norm,
      x ∈ LinearMap.range (Rep.applyAsHom A a - 𝟙 A).hom.toLinearMap ∨
      x - e ∈ LinearMap.range (Rep.applyAsHom A a - 𝟙 A).hom.toLinearMap) :
    Nat.card (groupHomology A i) = 2 := by
  haveI : NeZero i := ⟨by omega⟩
  have hs : Function.Surjective (Rep.FiniteCyclicGroup.groupHomologyπEven A a g i h) := by
    refine (ModuleCat.epi_iff_surjective _).1 ?_
    exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv _))
      (epi_comp' inferInstance inferInstance)
  exact cardQ _ _ (Rep.FiniteCyclicGroup.groupHomologyπEven A a g i h).hom hs
    (fun x => Rep.FiniteCyclicGroup.groupHomologyπEven_eq_zero_iff A a g i h x) e he he' h2

lemma cardOdd {k G : Type u} [CommRing k] [CommGroup G] [Fintype G] [DecidableEq G]
    (A : Rep.{u} k G) (i : ℕ) (h : Odd i) (a : G)
    (g : ∀ x, x ∈ Subgroup.zpowers a) (e : A)
    (he : e ∈ LinearMap.ker (Rep.applyAsHom A a - 𝟙 A).hom.toLinearMap)
    (he' : e ∉ LinearMap.range A.ρ.norm)
    (h2 : ∀ x ∈ LinearMap.ker (Rep.applyAsHom A a - 𝟙 A).hom.toLinearMap,
      x ∈ LinearMap.range A.ρ.norm ∨ x - e ∈ LinearMap.range A.ρ.norm) :
    Nat.card (groupHomology A i) = 2 := by
  have hs : Function.Surjective (Rep.FiniteCyclicGroup.groupHomologyπOdd A a g i h) := by
    refine (ModuleCat.epi_iff_surjective _).1 ?_
    exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv _))
      (epi_comp' inferInstance inferInstance)
  exact cardQ _ _ (Rep.FiniteCyclicGroup.groupHomologyπOdd A a g i h).hom hs
    (fun x => Rep.FiniteCyclicGroup.groupHomologyπOdd_eq_zero_iff A a g i h x) e he he' h2

lemma cardOps (n k i : ℕ) (hi : 1 ≤ i) :
    Nat.card (Ops n i (ZMod (2 ^ (k + 1)))) = 2 := by
  rcases Nat.even_or_odd i with h | h
  · rcases Nat.even_or_odd n with hn | hn
    · refine cardEven _ i h hi (-1) gen ((2 : ZMod (2 ^ (k + 1))) ^ k) ?_ ?_ ?_
      · rw [LinearMap.mem_ker, norm_apply, hn.neg_one_pow, one_smul, ← two_mul, F5]
      · rintro ⟨y, hy⟩
        rw [sub_apply, hn.neg_one_pow, one_smul, sub_self] at hy
        exact F4 k hy.symm
      · intro x hx
        rw [LinearMap.mem_ker, norm_apply, hn.neg_one_pow, one_smul, ← two_mul] at hx
        rcases F3 k x hx with rfl | rfl
        · exact Or.inl (zero_mem _)
        · right; rw [sub_self]; exact zero_mem _
    · refine cardEven _ i h hi (-1) gen (1 : ZMod (2 ^ (k + 1))) ?_ ?_ ?_
      · rw [LinearMap.mem_ker, norm_apply, hn.neg_one_pow, neg_one_smul, add_neg_cancel]
      · rintro ⟨y, hy⟩
        rw [sub_apply, hn.neg_one_pow, neg_one_smul] at hy
        exact F2 k (-y) (by rw [← hy]; ring)
      · intro x _
        obtain ⟨y, hy | hy⟩ := F1 k x
        · left; refine ⟨-y, ?_⟩
          rw [sub_apply, hn.neg_one_pow, neg_one_smul, hy]; ring
        · right; refine ⟨-y, ?_⟩
          rw [sub_apply, hn.neg_one_pow, neg_one_smul, hy]; ring
  · rcases Nat.even_or_odd n with hn | hn
    · refine cardOdd _ i h (-1) gen (1 : ZMod (2 ^ (k + 1))) ?_ ?_ ?_
      · rw [LinearMap.mem_ker, sub_apply, hn.neg_one_pow, one_smul, sub_self]
      · rintro ⟨y, hy⟩
        rw [norm_apply, hn.neg_one_pow, one_smul] at hy
        exact F2 k y (by rw [← hy]; ring)
      · intro x _
        obtain ⟨y, hy | hy⟩ := F1 k x
        · left; refine ⟨y, ?_⟩
          rw [norm_apply, hn.neg_one_pow, one_smul, hy]; ring
        · right; refine ⟨y, ?_⟩
          rw [norm_apply, hn.neg_one_pow, one_smul, hy]; ring
    · refine cardOdd _ i h (-1) gen ((2 : ZMod (2 ^ (k + 1))) ^ k) ?_ ?_ ?_
      · rw [LinearMap.mem_ker, sub_apply, hn.neg_one_pow, neg_one_smul, sub_eq_zero,
          neg_eq_iff_add_eq_zero, ← two_mul, F5]
      · rintro ⟨y, hy⟩
        rw [norm_apply, hn.neg_one_pow, neg_one_smul, add_neg_cancel] at hy
        exact F4 k hy.symm
      · intro x hx
        rw [LinearMap.mem_ker, sub_apply, hn.neg_one_pow, neg_one_smul, sub_eq_zero,
          neg_eq_iff_add_eq_zero, ← two_mul] at hx
        rcases F3 k x hx with rfl | rfl
        · exact Or.inl (zero_mem _)
        · right; rw [sub_self]; exact zero_mem _

lemma ops0 (n : ℕ) (A : Type) [AddCommGroup A] :
    Nonempty (Ops n 0 A ≃+ (A ⧸ LinearMap.range
      (Rep.applyAsHom (Coef n A) (-1 : ℤˣ) - 𝟙 (Coef n A)).hom.toLinearMap)) :=
  ⟨(Rep.FiniteCyclicGroup.groupHomologyIso₀ (Coef n A) (-1) gen).toLinearEquiv.toAddEquiv⟩

lemma ops0even (n : ℕ) (hn : Even n) (A : Type) [AddCommGroup A] :
    Nonempty (Ops n 0 A ≃+ A) := by
  obtain ⟨e⟩ := ops0 n A
  refine ⟨e.trans (Submodule.quotEquivOfEqBot _ ?_).toAddEquiv⟩
  rw [LinearMap.range_eq_bot]
  apply LinearMap.ext
  intro x
  rw [sub_apply, hn.neg_one_pow, one_smul, sub_self]; rfl

lemma cardOps0 (n k : ℕ) (hn : Odd n) :
    Nat.card (Ops n 0 (ZMod (2 ^ (k + 1)))) = 2 := by
  obtain ⟨e⟩ := ops0 n (ZMod (2 ^ (k + 1)))
  rw [Nat.card_congr e.toEquiv]
  refine cardQ ⊤ (LinearMap.range
      (Rep.applyAsHom (Coef n (ZMod (2 ^ (k + 1)))) (-1 : ℤˣ) - 𝟙 _).hom.toLinearMap)
      ((Submodule.mkQ _).comp (Submodule.subtype ⊤)) ?_ ?_ (1 : ZMod (2 ^ (k + 1))) trivial ?_ ?_
  · intro y
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    exact ⟨⟨x, trivial⟩, rfl⟩
  · intro x
    exact Submodule.Quotient.mk_eq_zero _
  · rintro ⟨y, hy⟩
    rw [sub_apply, hn.neg_one_pow, neg_one_smul] at hy
    exact F2 k (-y) (by rw [← hy]; ring)
  · intro x _
    obtain ⟨y, hy | hy⟩ := F1 k x
    · left; refine ⟨-y, ?_⟩
      rw [sub_apply, hn.neg_one_pow, neg_one_smul, hy]; ring
    · right; refine ⟨-y, ?_⟩
      rw [sub_apply, hn.neg_one_pow, neg_one_smul, hy]; ring

lemma equiv2 {H : Type} [AddCommGroup H] (h : Nat.card H = 2) : Nonempty (H ≃+ ZMod 2) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : IsAddCyclic H := isAddCyclic_of_prime_card h
  exact ⟨(h ▸ zmodAddCyclicAddEquiv (G := H) inferInstance).symm⟩

lemma exRep {k G : Type u} [CommRing k] [Group G] (X : ShortComplex (Rep.{u} k G))
    (hf : Function.Injective X.f.hom) (hg : Function.Surjective X.g.hom)
    (h : ∀ x, X.g.hom x = 0 → ∃ y, X.f.hom y = x) : X.ShortExact := by
  haveI : Mono X.f := (Rep.mono_iff_injective _).2 hf
  haveI : Epi X.g := (Rep.epi_iff_surjective _).2 hg
  refine ShortComplex.ShortExact.mk ?_
  apply (forget₂ (Rep k G) (ModuleCat k)).reflects_exact_of_faithful
  rw [ShortComplex.moduleCat_exact_iff]
  exact h

/-- elementwise short exactness -/
def SES {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) : Prop :=
  Function.Injective f ∧ Function.Surjective g ∧ ∀ x, g x = 0 ↔ ∃ y, f y = x

lemma comp_exact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hs : SES f g) (n : ℕ) :
    ∃ w, (ShortComplex.mk (coefMap n f) (coefMap n g) w).ShortExact := by
  obtain ⟨hf, hg, hfg⟩ := hs
  have w : coefMap n f ≫ coefMap n g = 0 := by
    ext x
    exact (hfg _).2 ⟨x, rfl⟩
  exact ⟨w, exRep _ hf hg fun x => (hfg x).1⟩

lemma epi0 {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (n : ℕ)
    (hf : Function.Surjective f) : Function.Surjective (opsMap n 0 f) := by
  haveI : Epi (coefMap n f) := (Rep.epi_iff_surjective _).2 hf
  exact (ModuleCat.epi_iff_surjective _).1 (groupHomology.epi_map_0_of_epi (coefMap n f))

lemma bijOps {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) (n i : ℕ)
    (hf : Function.Bijective f) : Function.Bijective (opsMap n i f) := by
  haveI : Mono (coefMap n f) := (Rep.mono_iff_injective _).2 hf.1
  haveI : Epi (coefMap n f) := (Rep.epi_iff_surjective _).2 hf.2
  haveI : IsIso (coefMap n f) := isIso_of_mono_of_epi _
  exact ConcreteCategory.bijective_of_isIso ((groupHomology.functor ℤ ℤˣ i).map (coefMap n f))

lemma les {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hs : SES f g) (n : ℕ) (i : ℕ) :
    (∀ x, opsMap n i g x = 0 ↔ ∃ y, opsMap n i f y = x) ∧
    ∃ d : Ops n (i + 1) C →ₗ[ℤ] Ops n i A, (∀ x, opsMap n i f x = 0 ↔ ∃ y, d y = x) ∧
      (∀ x, d x = 0 ↔ ∃ y, opsMap n (i + 1) g y = x) := by
  obtain ⟨w, h⟩ := comp_exact f g hs n
  have h1 := groupHomology.mapShortComplex₁_exact h (i := i + 1) (j := i) rfl
  have h2 := groupHomology.mapShortComplex₂_exact h i
  have h3 := groupHomology.mapShortComplex₃_exact h (i := i + 1) (j := i) rfl
  refine ⟨fun x => ⟨(ShortComplex.moduleCat_exact_iff _).1 h2 x, ?_⟩,
    (groupHomology.δ h (i + 1) i rfl).hom,
    fun x => ⟨(ShortComplex.moduleCat_exact_iff _).1 h1 x, ?_⟩,
    fun x => ⟨(ShortComplex.moduleCat_exact_iff _).1 h3 x, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact congr($((groupHomology.mapShortComplex₂
      (ShortComplex.mk (coefMap n f) (coefMap n g) w) i).zero) y)
  · rintro ⟨y, rfl⟩
    exact congr($((groupHomology.mapShortComplex₁ h (i := i + 1) (j := i) rfl).zero) y)
  · rintro ⟨y, rfl⟩
    exact congr($((groupHomology.mapShortComplex₃ h (i := i + 1) (j := i) rfl).zero) y)

lemma dich {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℤ A] [Module ℤ B]
    (f : A →ₗ[ℤ] B)
    (hA : Nat.card A = 2) (hB : Nat.card B = 2) (h : Function.Surjective f) :
    Function.Bijective f := by
  haveI : Finite A := Nat.finite_of_card_ne_zero (by omega)
  haveI : Finite B := Nat.finite_of_card_ne_zero (by omega)
  exact (Nat.bijective_iff_surjective_and_card f).2 ⟨h, by omega⟩

lemma step {A0 A B C C' : Type} [AddCommGroup A0] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup C'] [Module ℤ A0] [Module ℤ A] [Module ℤ B] [Module ℤ C]
    [Module ℤ C'] (hA : Nat.card A = 2) (hB : Nat.card B = 2)
    (hC : Nat.card C = 2)
    (f0 : A0 →ₗ[ℤ] C') (d : C →ₗ[ℤ] A0) (g : B →ₗ[ℤ] C) (f : A →ₗ[ℤ] B)
    (h1 : ∀ x, f0 x = 0 ↔ ∃ y, d y = x) (h2 : ∀ x, d x = 0 ↔ ∃ y, g y = x)
    (h3 : ∀ x, g x = 0 ↔ ∃ y, f y = x) :
    (Function.Injective f0 → Function.Bijective g ∧ f = 0) ∧
    (Nat.card A0 = 2 → f0 = 0 → g = 0 ∧ Function.Bijective f) := by
  constructor
  · intro h
    have hg : Function.Bijective g := dich g hB hC fun x =>
      (h2 x).1 (h (by rw [map_zero]; exact (h1 _).2 ⟨x, rfl⟩))
    refine ⟨hg, ?_⟩
    apply LinearMap.ext
    intro x
    exact hg.1 (by rw [LinearMap.zero_apply, map_zero]; exact (h3 _).2 ⟨x, rfl⟩)
  · intro h0 h
    have hd : Function.Bijective d := dich d hC h0 fun x => (h1 x).1 (by rw [h]; rfl)
    have hg : g = 0 := by
      apply LinearMap.ext
      intro x
      exact hd.1 (by rw [LinearMap.zero_apply, map_zero]; exact (h2 _).2 ⟨x, rfl⟩)
    exact ⟨hg, dich f hA hB fun x => (h3 x).1 (by rw [hg]; rfl)⟩

lemma inj0 {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module ℤ A]
    [Module ℤ B] [Module ℤ C] [Finite A] [Finite B] [Finite C]
    (f : A →ₗ[ℤ] B) (g : B →ₗ[ℤ] C) (h : ∀ x, g x = 0 ↔ ∃ y, f y = x)
    (hc : Nat.card B = Nat.card A * Nat.card C) : Function.Injective f := by
  have e1 := g.toAddMonoidHom.ker.card_eq_card_quotient_mul_card_addSubgroup
  rw [Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g.toAddMonoidHom).toEquiv] at e1
  have e2 : Nat.card g.toAddMonoidHom.range ≤ Nat.card C :=
    Nat.card_le_card_of_injective _ Subtype.val_injective
  have p : 0 < Nat.card C := Nat.card_pos
  have hs : ∀ y : A, f y ∈ g.toAddMonoidHom.ker := fun y => (h _).2 ⟨y, rfl⟩
  let F : A → g.toAddMonoidHom.ker := fun y => ⟨f y, hs y⟩
  have hF : Function.Surjective F := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := (h x).1 hx
    exact ⟨y, rfl⟩
  have e3 : Nat.card g.toAddMonoidHom.ker ≤ Nat.card A := Nat.card_le_card_of_surjective _ hF
  have e4 : Nat.card A = Nat.card g.toAddMonoidHom.ker := by nlinarith
  have := ((Nat.bijective_iff_surjective_and_card F).2 ⟨hF, e4⟩).1
  intro x y hxy
  exact this (Subtype.ext hxy)

lemma key {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) (hs : SES f g) (n : ℕ)
    (hA : ∀ i, 1 ≤ i → Nat.card (Ops n i A) = 2) (hB : ∀ i, 1 ≤ i → Nat.card (Ops n i B) = 2)
    (hC : ∀ i, 1 ≤ i → Nat.card (Ops n i C) = 2)
    (he : Even n → Function.Injective (opsMap n 0 f))
    (ho : Odd n → Nat.card (Ops n 0 A) = 2 ∧ Nat.card (Ops n 0 B) = 2 ∧
      Nat.card (Ops n 0 C) = 2) (i : ℕ) :
    (Even (n + (i + 1)) → opsMap n (i + 1) g = 0 ∧ Function.Bijective (opsMap n (i + 1) f)) ∧
    (Odd (n + (i + 1)) → Function.Bijective (opsMap n (i + 1) g) ∧ opsMap n (i + 1) f = 0) := by
  have st : ∀ i, (Function.Injective (opsMap n i f) →
        Function.Bijective (opsMap n (i + 1) g) ∧ opsMap n (i + 1) f = 0) ∧
      (Nat.card (Ops n i A) = 2 → opsMap n i f = 0 →
        opsMap n (i + 1) g = 0 ∧ Function.Bijective (opsMap n (i + 1) f)) := fun i => by
    obtain ⟨-, d, h1, h2⟩ := les f g hs n i
    exact step (hA (i + 1) (by omega)) (hB (i + 1) (by omega)) (hC (i + 1) (by omega))
      (opsMap n i f) d (opsMap n (i + 1) g) (opsMap n (i + 1) f) h1 h2
      (les f g hs n (i + 1)).1
  induction i with
  | zero =>
    refine ⟨fun h => ?_, fun h => (st 0).1 (he (by rcases h with ⟨r, hr⟩; exact ⟨r, by omega⟩))⟩
    obtain ⟨a, b, c⟩ := ho (by rcases h with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩)
    refine (st 0).2 a ?_
    have hb := dich (opsMap n 0 g) b c (epi0 g n hs.2.1)
    apply LinearMap.ext
    intro x
    exact hb.1 (by
      rw [LinearMap.zero_apply, map_zero]; exact ((les f g hs n 0).1 _).2 ⟨x, rfl⟩)
  | succ i ih =>
    refine ⟨fun h => (st (i + 1)).2 (hA _ (by omega)) (ih.2 ?_).2,
      fun h => (st (i + 1)).1 (ih.1 ?_).2.1⟩
    · rcases h with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
    · rcases h with ⟨r, hr⟩; exact ⟨r, by omega⟩

lemma keyZ (a b c : ℕ) (habc : b + 1 = (a + 1) + (c + 1))
    (f : ZMod (2 ^ (a + 1)) →+ ZMod (2 ^ (b + 1))) (g : ZMod (2 ^ (b + 1)) →+ ZMod (2 ^ (c + 1)))
    (hs : SES f g) (n i : ℕ) (hi : 1 ≤ i) :
    (Even (n + i) → opsMap n i g = 0 ∧ Function.Bijective (opsMap n i f)) ∧
    (Odd (n + i) → Function.Bijective (opsMap n i g) ∧ opsMap n i f = 0) := by
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  refine key f g hs n (cardOps n a) (cardOps n b) (cardOps n c) (fun hn => ?_)
    (fun hn => ⟨cardOps0 n a hn, cardOps0 n b hn, cardOps0 n c hn⟩) i
  have hc : ∀ k, Nat.card (Ops n 0 (ZMod (2 ^ (k + 1)))) = 2 ^ (k + 1) := fun k => by
    obtain ⟨e⟩ := ops0even n hn (ZMod (2 ^ (k + 1)))
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have hfin : ∀ k, Finite (Ops n 0 (ZMod (2 ^ (k + 1)))) := fun k =>
    Nat.finite_of_card_ne_zero (by rw [hc]; positivity)
  haveI := hfin a
  haveI := hfin b
  haveI := hfin c
  exact inj0 (opsMap n 0 f) (opsMap n 0 g) (les f g hs n 0).1
    (by rw [hc a, hc b, hc c, habc, pow_add])

lemma ses (a b N : ℕ) (hN : N = b * a) (hb : 0 < b) (f : ZMod a →+ ZMod N)
    (g : ZMod N →+ ZMod b) (hf : ∀ c : ℤ, f c = b * c) (hg : ∀ c : ℤ, g c = c) :
    SES f g := by
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective x
    rw [hf] at hx
    have h2 : ((b * c : ℤ) : ZMod N) = 0 := by push_cast; exact hx
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hN] at h2
    push_cast at h2
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hb.ne') h2
  · intro y
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective y
    exact ⟨c, hg c⟩
  · intro x
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective x
    rw [hg, ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨d, by rw [hf]; push_cast; rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨d, rfl⟩ := ZMod.intCast_surjective y
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← hg, ← hy, hf]
      have : ((b : ZMod N) * d) = ((b * d : ℤ) : ZMod N) := by push_cast; rfl
      rw [this, hg]
      simp

lemma red_int (k : ℕ) (c : ℤ) : red k c = c :=
  map_intCast (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)) c

lemma inc_int (k : ℕ) (c : ℤ) : inc k c = ((2 ^ k : ℕ) : ZMod (2 ^ (k + 1))) * c := by
  unfold inc
  erw [ZMod.lift_coe]
  push_cast
  rfl

/-- multiplication by two -/
def dbl (k : ℕ) : ZMod (2 ^ k) →+ ZMod (2 ^ (k + 1)) :=
  ZMod.lift (2 ^ k) ⟨(AddMonoidHom.mulLeft (2 : ZMod (2 ^ (k + 1)))).comp (Int.castAddHom _), by
    have h : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) = 0 := ZMod.natCast_self _
    simpa [pow_succ, mul_comm] using h⟩

lemma dbl_int (k : ℕ) (c : ℤ) : dbl k c = ((2 : ℕ) : ZMod (2 ^ (k + 1))) * c := by
  unfold dbl
  erw [ZMod.lift_coe]
  rfl

/-- reduction -/
def cst (k : ℕ) : ZMod (2 ^ (k + 1)) →+ ZMod (2 ^ k) :=
  (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))).toAddMonoidHom

lemma cst_int (k : ℕ) (c : ℤ) : cst k c = c :=
  map_intCast (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ k)) (ZMod (2 ^ k))) c

lemma ses_red (k : ℕ) : SES (dbl k) (red k) :=
  ses (2 ^ k) 2 (2 ^ (k + 1)) (by ring) (by norm_num) (dbl k) (red k) (dbl_int k) (red_int k)

lemma ses_inc (k : ℕ) : SES (inc k) (cst k) :=
  ses 2 (2 ^ k) (2 ^ (k + 1)) (by ring) (by positivity) (inc k) (cst k) (inc_int k) (cst_int k)

lemma red_all (k n i : ℕ) (hi : 1 ≤ i) :
    (Even (n + i) → opsMap n i (red (k + 1)) = 0) ∧
    (Odd (n + i) → Function.Bijective (opsMap n i (red (k + 1)))) :=
  have h := keyZ k (k + 1) 0 (by omega) (dbl (k + 1)) (red (k + 1)) (ses_red (k + 1)) n i hi
  ⟨fun e => (h.1 e).1, fun o => (h.2 o).1⟩

lemma inc_all (k n i : ℕ) (hi : 1 ≤ i) :
    (Even (n + i) → Function.Bijective (opsMap n i (inc (k + 1)))) ∧
    (Odd (n + i) → opsMap n i (inc (k + 1)) = 0) :=
  have h := keyZ 0 (k + 1) k (by omega) (inc (k + 1)) (cst (k + 1)) (ses_inc (k + 1)) n i hi
  ⟨fun e => (h.1 e).2, fun o => (h.2 o).2⟩

lemma red0 : Function.Bijective (red 0) := by
  haveI : Finite (ZMod (2 ^ (0 + 1))) := Nat.finite_of_card_ne_zero (by simp)
  exact (Nat.bijective_iff_surjective_and_card _).2 ⟨(ses_red 0).2.1, by simp⟩

lemma inc0 : Function.Bijective (inc 0) := by
  haveI : Finite (ZMod (2 ^ (0 + 1))) := Nat.finite_of_card_ne_zero (by simp)
  exact (Nat.bijective_iff_injective_and_card _).2 ⟨(ses_inc 0).1, by simp⟩

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_377338.main := by
  refine ⟨fun n k hn => ops0even n hn _, fun n k hn => equiv2 (cardOps0 n k hn),
    fun n k i hi => equiv2 (cardOps n k i hi), fun n k i hi h => ?_, fun n k i hi h => ?_,
    fun n k i hk hi => ?_⟩
  · cases k with
    | zero => exact bijOps _ n i red0
    | succ k => exact (red_all k n i hi).2 h
  · cases k with
    | zero => exact bijOps _ n i inc0
    | succ k => exact (inc_all k n i hi).1 h
  · obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    exact ⟨(red_all k n i hi).1, (inc_all k n i hi).2⟩
