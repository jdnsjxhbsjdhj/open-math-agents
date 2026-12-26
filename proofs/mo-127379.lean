import OMAStatements.S_mo_127379

section Part_red


open OMA.S_mo_127379
open CategoryTheory Abelian

namespace OMA_Hom

universe u

/-! ## Section 1: Reduction and universe lifting -/

namespace Reduction

theorem krull_zero_self {P : Type*} [PartialOrder P] (a : P) : intervalKrullDimLE 0 a a := by
  intro f _ hf
  refine ⟨0, fun i _ => ?_⟩
  have h1 := hf i
  have h2 := hf (i + 1)
  rw [Set.Icc_self, Set.mem_singleton_iff] at h1 h2
  rw [h1, h2]

theorem krull_succ {P : Type*} [PartialOrder P] (n : ℕ) :
    ∀ a b : P, intervalKrullDimLE n a b → intervalKrullDimLE (n + 1) a b := by
  induction n with
  | zero =>
    intro a b h f hf hm
    obtain ⟨N, hN⟩ := h f hf hm
    refine ⟨N, fun i hi => ?_⟩
    rw [hN i hi]
    exact krull_zero_self _
  | succ n ih =>
    intro a b h f hf hm
    obtain ⟨N, hN⟩ := h f hf hm
    exact ⟨N, fun i hi => ih _ _ (hN i hi)⟩

theorem krull_mono {P : Type*} [PartialOrder P] {n m : ℕ} (hnm : n ≤ m) {a b : P}
    (h : intervalKrullDimLE n a b) : intervalKrullDimLE m a b := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact krull_succ _ _ _ ih

theorem krull_sub {P : Type*} [PartialOrder P] {n : ℕ} {a b c d : P} (hac : a ≤ c) (hdb : d ≤ b)
    (h : intervalKrullDimLE n a b) : intervalKrullDimLE n c d := by
  cases n with
  | zero =>
    intro f hf hm
    exact h f hf (fun i => ⟨hac.trans (hm i).1, (hm i).2.trans hdb⟩)
  | succ n =>
    intro f hf hm
    exact h f hf (fun i => ⟨hac.trans (hm i).1, (hm i).2.trans hdb⟩)

theorem krull_of_strictMono {P Q : Type*} [PartialOrder P] [PartialOrder Q] {F : P → Q}
    (hF : StrictMono F) (n : ℕ) :
    ∀ a b : P, intervalKrullDimLE n (F a) (F b) → intervalKrullDimLE n a b := by
  induction n with
  | zero =>
    intro a b h f hf hm
    obtain ⟨N, hN⟩ := h (fun i => F (f i)) (fun i j hij => hF.monotone (hf hij))
      (fun i => ⟨hF.monotone (hm i).1, hF.monotone (hm i).2⟩)
    refine ⟨N, fun i hi => ?_⟩
    by_contra hne
    exact (hF (lt_of_le_of_ne (hf (Nat.le_succ i)) hne)).ne (hN i hi)
  | succ n ih =>
    intro a b h f hf hm
    obtain ⟨N, hN⟩ := h (fun i => F (f i)) (fun i j hij => hF.monotone (hf hij))
      (fun i => ⟨hF.monotone (hm i).1, hF.monotone (hm i).2⟩)
    exact ⟨N, fun i hi => ih _ _ (hN i hi)⟩

theorem exists_nat_injDim {R : Type u} [Ring R] [Nontrivial R] {d : ℕ}
    (h : HasInjectiveDimensionLE (ModuleCat.of R R) d) :
    ∃ n : ℕ, n ≤ d ∧ injectiveDimension (ModuleCat.of R R) = n := by
  have h1 : injectiveDimension (ModuleCat.of R R) ≤ d := (injectiveDimension_le_iff _ d).2 h
  have h2 : injectiveDimension (ModuleCat.of R R) ≠ ⊥ := by
    rw [Ne, injectiveDimension_eq_bot_iff, ModuleCat.isZero_iff_subsingleton]
    exact not_subsingleton R
  generalize injectiveDimension (ModuleCat.of R R) = x at h1 h2 ⊢
  induction x with
  | bot => exact absurd rfl h2
  | coe x =>
    have h3 : x ≤ (d : ℕ∞) := WithBot.coe_le_coe.1 h1
    induction x with
    | top => exact absurd h3 (by simp)
    | coe n => exact ⟨n, Nat.cast_le.1 h3, rfl⟩

theorem injDim_ringEquiv {R R' : Type u} [Ring R] [Ring R'] (e : R ≃+* R') :
    injectiveDimension (ModuleCat.of R R) = injectiveDimension (ModuleCat.of R' R') := by
  have := RingHomInvPair.of_ringEquiv e
  have := RingHomInvPair.symm (↑e : R →+* R') (e.symm : R' →+* R)
  exact ModuleCat.injectiveDimension_eq_of_semiLinearEquiv (M := ModuleCat.of R R)
    (N := ModuleCat.of R' R') e e.toSemilinearEquiv

/-- `S × Sᵐᵒᵖ` is isomorphic to its opposite by swapping the factors. -/
def swapEquiv (S : Type u) [Ring S] : S × Sᵐᵒᵖ ≃+* (S × Sᵐᵒᵖ)ᵐᵒᵖ where
  toFun x := MulOpposite.op (x.2.unop, MulOpposite.op x.1)
  invFun y := (y.unop.2.unop, MulOpposite.op y.unop.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem baer_restrict {R A M : Type*} [Ring R] [Ring A] [AddCommGroup M] [Module A M] [Module R M]
    (f : R →+* A) (hs : ∀ (r : R) (m : M), r • m = f r • m)
    (j : A →+ R) (h1 : ∀ r a, r * j a = j (f r * a)) (h2 : ∀ r, j (f r) = j 1 * r)
    (h3 : ∀ a, f (j a) = a) (h : Module.Baer A M) : Module.Baer R M := by
  intro I g
  let J : Ideal A :=
    { carrier := {a | j a ∈ I}
      add_mem' := fun {a b} ha hb => by
        show j (a + b) ∈ I
        rw [map_add]
        exact I.add_mem ha hb
      zero_mem' := by
        show j 0 ∈ I
        rw [map_zero]
        exact I.zero_mem
      smul_mem' := fun c a ha => by
        show j (c * a) ∈ I
        have h4 : j c * j a ∈ I := I.mul_mem_left (j c) ha
        rwa [h1, h3] at h4 }
  let g0 : J →ₗ[A] M :=
    { toFun := fun a => g ⟨j a.1, a.2⟩
      map_add' := fun a b => by
        rw [← map_add]
        exact congrArg g (Subtype.ext (map_add j a.1 b.1))
      map_smul' := fun c a => by
        have h4 : (⟨j (c • a).1, (c • a).2⟩ : I) = (j c) • (⟨j a.1, a.2⟩ : I) := by
          apply Subtype.ext
          show j (c * a.1) = j c * j a.1
          rw [h1, h3]
        show g ⟨j (c • a).1, (c • a).2⟩ = c • g ⟨j a.1, a.2⟩
        rw [h4, map_smul, hs, h3] }
  obtain ⟨g', hg'⟩ := h J g0
  let G : R →ₗ[R] M :=
    { toFun := fun r => g' (f r)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun c a => by
        show g' (f (c * a)) = c • g' (f a)
        rw [map_mul, ← smul_eq_mul, map_smul, hs] }
  refine ⟨G, fun r hr => ?_⟩
  have hj : j (f r) ∈ I := by
    rw [h2]
    exact I.mul_mem_left _ hr
  have h5 : g' (f r) = g ⟨j (f r), hj⟩ := hg' (f r) hj
  have h6 : (⟨j (f r), hj⟩ : I) = j 1 • (⟨r, hr⟩ : I) := Subtype.ext (h2 r)
  show g' (f r) = g ⟨r, hr⟩
  rw [h5, h6, map_smul, hs, h3, one_smul]

theorem injective_restrict {R A M : Type u} [Ring R] [Ring A] [AddCommGroup M] [Module A M]
    [Module R M] (f : R →+* A) (hs : ∀ (r : R) (m : M), r • m = f r • m)
    (j : A →+ R) (h1 : ∀ r a, r * j a = j (f r * a)) (h2 : ∀ r, j (f r) = j 1 * r)
    (h3 : ∀ a, f (j a) = a) (h : CategoryTheory.Injective (ModuleCat.of A M)) :
    CategoryTheory.Injective (ModuleCat.of R M) := by
  have hB : Module.Baer A M :=
    Module.Baer.iff_injective.2 ((Module.injective_iff_injective_object A M).2 h)
  exact (Module.injective_iff_injective_object R M).1
    (Module.Baer.iff_injective.1 (baer_restrict f hs j h1 h2 h3 hB))

theorem injDim_restrict {R A : Type u} [Ring R] [Ring A] (f : R →+* A)
    (j : A →+ R) (h1 : ∀ r a, r * j a = j (f r * a)) (h2 : ∀ r, j (f r) = j 1 * r)
    (h3 : ∀ a, f (j a) = a) (d : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module R M],
      (∀ (r : R) (m : M), r • m = f r • m) →
      HasInjectiveDimensionLE (ModuleCat.of A M) d →
      HasInjectiveDimensionLE (ModuleCat.of R M) d := by
  induction d with
  | zero =>
    intro M _ _ _ hs hM
    exact injective_iff_hasInjectiveDimensionLT_one.1 (injective_restrict f hs j h1 h2 h3
      (injective_iff_hasInjectiveDimensionLT_one.2 hM))
  | succ n ih =>
    intro M _ _ _ hs hM
    obtain ⟨⟨I, hI, k, hk⟩⟩ := EnoughInjectives.presentation (ModuleCat.of A M)
    have hinj : Function.Injective k.hom := (ModuleCat.mono_iff_injective k).1 hk
    let _ : Module R I := Module.compHom I f
    let _ : Module R (I ⧸ LinearMap.range k.hom) := Module.compHom _ f
    have exactA := ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero k.hom (LinearMap.range k.hom).mkQ
        k.hom.exact_map_mkQ_range.linearMap_comp_eq_zero)
      k.hom.exact_map_mkQ_range hinj (Submodule.mkQ_surjective _)
    let kR : M →ₗ[R] I :=
      { toFun := fun m => k.hom m
        map_add' := fun a b => map_add k.hom a b
        map_smul' := fun r m => by
          show k.hom (r • m) = f r • k.hom m
          rw [hs]
          exact map_smul k.hom (f r) m }
    let qR : I →ₗ[R] (I ⧸ LinearMap.range k.hom) :=
      { toFun := fun x => (LinearMap.range k.hom).mkQ x
        map_add' := fun a b => map_add (LinearMap.range k.hom).mkQ a b
        map_smul' := fun r m => map_smul (LinearMap.range k.hom).mkQ (f r) m }
    have hex : Function.Exact kR qR := k.hom.exact_map_mkQ_range
    have exactR := ModuleCat.shortComplex_shortExact
      (ModuleCat.shortComplexOfCompEqZero kR qR hex.linearMap_comp_eq_zero)
      hex hinj (Submodule.mkQ_surjective (LinearMap.range k.hom))
    have hIR : CategoryTheory.Injective (ModuleCat.of R I) :=
      injective_restrict f (fun _ _ => rfl) j h1 h2 h3 hI
    exact (exactR.hasInjectiveDimensionLT_X₃_iff n hIR).1
      (ih (I ⧸ LinearMap.range k.hom) (fun _ _ => rfl)
        ((exactA.hasInjectiveDimensionLT_X₃_iff n hI).2 hM))

theorem injDim_ext {R A B : Type u} [Ring R] [AddCommGroup A] [Module R A] [AddCommGroup B]
    [Module R B] (i : A →ₗ[R] R) (p : R →ₗ[R] B) (hi : Function.Injective i)
    (hp : Function.Surjective p) (hex : Function.Exact i p) (d : ℕ)
    (hA : HasInjectiveDimensionLE (ModuleCat.of R A) d)
    (hB : HasInjectiveDimensionLE (ModuleCat.of R B) d) :
    HasInjectiveDimensionLE (ModuleCat.of R R) d :=
  (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero i p hex.linearMap_comp_eq_zero)
    hex hi hp).hasInjectiveDimensionLT_X₂ (d + 1) hA hB

theorem injDim_prod {A B : Type u} [Ring A] [Ring B] (d : ℕ)
    (hA : HasInjectiveDimensionLE (ModuleCat.of A A) d)
    (hB : HasInjectiveDimensionLE (ModuleCat.of B B) d) :
    HasInjectiveDimensionLE (ModuleCat.of (A × B) (A × B)) d := by
  let _ : Module (A × B) A := Module.compHom A (RingHom.fst A B)
  let _ : Module (A × B) B := Module.compHom B (RingHom.snd A B)
  have hA' : HasInjectiveDimensionLE (ModuleCat.of (A × B) A) d :=
    injDim_restrict (RingHom.fst A B) (AddMonoidHom.inl A B)
      (fun r _ => Prod.ext rfl (mul_zero r.2))
      (fun r => Prod.ext (one_mul r.1).symm (zero_mul r.2).symm)
      (fun _ => rfl) d A (fun _ _ => rfl) hA
  have hB' : HasInjectiveDimensionLE (ModuleCat.of (A × B) B) d :=
    injDim_restrict (RingHom.snd A B) (AddMonoidHom.inr A B)
      (fun r _ => Prod.ext (mul_zero r.1) rfl)
      (fun r => Prod.ext (zero_mul r.1).symm (one_mul r.2).symm)
      (fun _ => rfl) d B (fun _ _ => rfl) hB
  refine injDim_ext (R := A × B) (A := A) (B := B)
    { toFun := fun a => (a, 0)
      map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm
      map_smul' := fun r _ => Prod.ext rfl (mul_zero r.2).symm }
    { toFun := fun x => x.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun _ _ h => congrArg Prod.fst h) (fun b => ⟨(0, b), rfl⟩) (fun y => ⟨?_, ?_⟩) d hA' hB'
  · intro h
    exact ⟨y.1, Prod.ext rfl (Eq.symm h)⟩
  · rintro ⟨a, rfl⟩
    rfl

theorem reduction {S : Type u} [Ring S] (hl : IsNoetherianRing S) (hr : IsNoetherianRing Sᵐᵒᵖ)
    (d : ℕ) (il : HasInjectiveDimensionLE (ModuleCat.of S S) d)
    (ir : HasInjectiveDimensionLE (ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ) d)
    (hk : ¬ intervalKrullDimLE d (⊥ : Submodule Sᵐᵒᵖ Sᵐᵒᵖ) ⊤) :
    ∃ (R : Type u) (ring : Ring R) (n : ℕ),
      letI := ring
      IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
        injectiveDimension (ModuleCat.of R R) = n ∧
        injectiveDimension (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) = n ∧
        ¬ intervalKrullDimLE n (⊥ : Submodule R R) ⊤ := by
  have hnt : Nontrivial S := by
    by_contra hS
    rw [not_nontrivial_iff_subsingleton] at hS
    apply hk
    have h0 : (⊥ : Submodule Sᵐᵒᵖ Sᵐᵒᵖ) = ⊤ := by
      ext x
      exact ⟨fun _ => trivial, fun _ => (Submodule.mem_bot _).2 (Subsingleton.elim _ _)⟩
    rw [h0]
    exact krull_mono (Nat.zero_le d) (krull_zero_self _)
  have hN : IsNoetherianRing (S × Sᵐᵒᵖ) := inferInstance
  have hNo : IsNoetherianRing (S × Sᵐᵒᵖ)ᵐᵒᵖ := isNoetherianRing_of_ringEquiv _ (swapEquiv S)
  obtain ⟨n, hn, hd⟩ := exists_nat_injDim (R := S × Sᵐᵒᵖ) (injDim_prod d il ir)
  refine ⟨S × Sᵐᵒᵖ, inferInstance, n, hN, hNo, hd,
    (injDim_ringEquiv (swapEquiv S)).symm.trans hd, fun h => hk ?_⟩
  have hF : StrictMono (fun I : Submodule Sᵐᵒᵖ Sᵐᵒᵖ =>
      (Ideal.comap (RingHom.snd S Sᵐᵒᵖ) I : Submodule (S × Sᵐᵒᵖ) (S × Sᵐᵒᵖ))) :=
    Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h)
      (Ideal.comap_injective_of_surjective _ (fun b => ⟨(0, b), rfl⟩))
  exact krull_of_strictMono hF d _ _ (krull_sub bot_le le_top (krull_mono hn h))

theorem reduction_left {S : Type u} [Ring S] (hl : IsNoetherianRing S)
    (hr : IsNoetherianRing Sᵐᵒᵖ)
    (d : ℕ) (il : HasInjectiveDimensionLE (ModuleCat.of S S) d)
    (ir : HasInjectiveDimensionLE (ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ) d)
    (hk : ¬ intervalKrullDimLE d (⊥ : Submodule S S) ⊤) :
    ∃ (R : Type u) (ring : Ring R) (n : ℕ),
      letI := ring
      IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
        injectiveDimension (ModuleCat.of R R) = n ∧
        injectiveDimension (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) = n ∧
        ¬ intervalKrullDimLE n (⊥ : Submodule R R) ⊤ := by
  have hnt : Nontrivial S := by
    by_contra hS
    rw [not_nontrivial_iff_subsingleton] at hS
    apply hk
    have h0 : (⊥ : Submodule S S) = ⊤ := by
      ext x
      exact ⟨fun _ => trivial, fun _ => (Submodule.mem_bot _).2 (Subsingleton.elim _ _)⟩
    rw [h0]
    exact krull_mono (Nat.zero_le d) (krull_zero_self _)
  have hN : IsNoetherianRing (S × Sᵐᵒᵖ) := inferInstance
  have hNo : IsNoetherianRing (S × Sᵐᵒᵖ)ᵐᵒᵖ := isNoetherianRing_of_ringEquiv _ (swapEquiv S)
  obtain ⟨n, hn, hd⟩ := exists_nat_injDim (R := S × Sᵐᵒᵖ) (injDim_prod d il ir)
  refine ⟨S × Sᵐᵒᵖ, inferInstance, n, hN, hNo, hd,
    (injDim_ringEquiv (swapEquiv S)).symm.trans hd, fun h => hk ?_⟩
  have hF : StrictMono (fun I : Submodule S S =>
      (Ideal.comap (RingHom.fst S Sᵐᵒᵖ) I : Submodule (S × Sᵐᵒᵖ) (S × Sᵐᵒᵖ))) :=
    Monotone.strictMono_of_injective (fun _ _ h => Ideal.comap_mono h)
      (Ideal.comap_injective_of_surjective _ (fun a => ⟨(a, 0), rfl⟩))
  exact krull_of_strictMono hF d _ _ (krull_sub bot_le le_top (krull_mono hn h))

theorem reduction_type0 {S : Type 0} [Ring S] (hl : IsNoetherianRing S)
    (hr : IsNoetherianRing Sᵐᵒᵖ)
    (d : ℕ) (il : HasInjectiveDimensionLE (ModuleCat.of S S) d)
    (ir : HasInjectiveDimensionLE (ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ) d)
    (hk : ¬ intervalKrullDimLE d (⊥ : Submodule S S) ⊤) :
    ∃ (R : Type u) (ring : Ring R) (n : ℕ),
      letI := ring
      IsNoetherianRing R ∧ IsNoetherianRing Rᵐᵒᵖ ∧
        injectiveDimension (ModuleCat.of R R) = n ∧
        injectiveDimension (ModuleCat.of Rᵐᵒᵖ Rᵐᵒᵖ) = n ∧
        ¬ intervalKrullDimLE n (⊥ : Submodule R R) ⊤ := by
  let S' := ULift.{u} S
  let e : S ≃+* S' := ULift.ringEquiv.symm
  have hl' : IsNoetherianRing S' := isNoetherianRing_of_ringEquiv S e
  have hr' : IsNoetherianRing S'ᵐᵒᵖ := isNoetherianRing_of_ringEquiv Sᵐᵒᵖ e.op
  have il' : HasInjectiveDimensionLE (ModuleCat.of S' S') d := by
    have := RingHomInvPair.of_ringEquiv e
    have := RingHomInvPair.symm (↑e : S →+* S') (e.symm : S' →+* S)
    exact (ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv (M := ModuleCat.of S S)
      (N := ModuleCat.of S' S') e e.toSemilinearEquiv d).1 il
  have ir' : HasInjectiveDimensionLE (ModuleCat.of S'ᵐᵒᵖ S'ᵐᵒᵖ) d := by
    have := RingHomInvPair.of_ringEquiv e.op
    have := RingHomInvPair.symm (↑e.op : Sᵐᵒᵖ →+* S'ᵐᵒᵖ) (e.op.symm : S'ᵐᵒᵖ →+* Sᵐᵒᵖ)
    exact (ModuleCat.hasInjectiveDimensionLE_iff_of_semiLinearEquiv (M := ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ)
      (N := ModuleCat.of S'ᵐᵒᵖ S'ᵐᵒᵖ) e.op e.op.toSemilinearEquiv d).1 ir
  have hk' : ¬ intervalKrullDimLE d (⊥ : Submodule S' S') ⊤ := by
    intro h
    have hF : StrictMono (fun I : Submodule S S =>
        (Ideal.comap (e.symm : S' →+* S) I : Submodule S' S')) :=
      Monotone.strictMono_of_injective (fun _ _ hle => Ideal.comap_mono hle)
        (Ideal.comap_injective_of_surjective _ e.symm.surjective)
    exact hk (krull_of_strictMono hF d _ _ (krull_sub bot_le le_top h))
  exact reduction_left hl' hr' d il' ir' hk'

end Reduction

/-! ## Section 2: Helper3 (Krull dimension and Noetherianity criteria) -/

namespace Helper3

section Krull

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- A strictly decreasing sequence refutes dimension at most zero. -/
theorem not_zero_of_strictAnti {a b : P} (f : ℕ → P) (hf : StrictAnti f)
    (hab : ∀ i, f i ∈ Set.Icc a b) : ¬ intervalKrullDimLE 0 a b := by
  intro H
  obtain ⟨N, hN⟩ := H f hf.antitone hab
  exact (hf (Nat.lt_succ_self N)).ne (hN N le_rfl)

/-- Infinitely many steps of dimension not at most `n` refute dimension at most `n + 1`. -/
theorem not_succ_of_frequently {n : ℕ} {a b : P} (f : ℕ → P) (hf : Antitone f)
    (hab : ∀ i, f i ∈ Set.Icc a b)
    (h : ∀ N, ∃ i ≥ N, ¬ intervalKrullDimLE n (f (i + 1)) (f i)) :
    ¬ intervalKrullDimLE (n + 1) a b := by
  intro H
  obtain ⟨N, hN⟩ := H f hf hab
  obtain ⟨i, hi, hi'⟩ := h N
  exact hi' (hN i hi)

/-- The failure passes to larger intervals. -/
theorem not_mono {n : ℕ} {a b a' b' : P} (ha : a ≤ a') (hb : b' ≤ b)
    (h : ¬ intervalKrullDimLE n a' b') : ¬ intervalKrullDimLE n a b := by
  intro H
  apply h
  cases n with
  | zero => exact fun f hf hab => H f hf fun i => ⟨ha.trans (hab i).1, (hab i).2.trans hb⟩
  | succ n => exact fun f hf hab => H f hf fun i => ⟨ha.trans (hab i).1, (hab i).2.trans hb⟩

/-- The bound pulls back along an order embedding. -/
theorem of_orderEmbedding {n : ℕ} (e : P ↪o Q) :
    ∀ {a b : P}, intervalKrullDimLE n (e a) (e b) → intervalKrullDimLE n a b := by
  induction n with
  | zero =>
    intro a b H f hf hab
    obtain ⟨N, hN⟩ := H (fun i => e (f i)) (fun i j hij => e.monotone (hf hij))
      (fun i => ⟨e.monotone (hab i).1, e.monotone (hab i).2⟩)
    exact ⟨N, fun i hi => e.injective (hN i hi)⟩
  | succ n ih =>
    intro a b H f hf hab
    obtain ⟨N, hN⟩ := H (fun i => e (f i)) (fun i j hij => e.monotone (hf hij))
      (fun i => ⟨e.monotone (hab i).1, e.monotone (hab i).2⟩)
    exact ⟨N, fun i hi => ih (hN i hi)⟩

/-- Doubly nested data refute dimension at most two. -/
theorem not_two_of_nested {a b : P} (f : ℕ → P) (hf : Antitone f)
    (hab : ∀ i, f i ∈ Set.Icc a b)
    (h : ∀ N, ∃ i ≥ N, ∃ g : ℕ → P, Antitone g ∧
      (∀ j, g j ∈ Set.Icc (f (i + 1)) (f i)) ∧
      ∀ N', ∃ j ≥ N', ∃ k : ℕ → P, StrictAnti k ∧
        ∀ l, k l ∈ Set.Icc (g (j + 1)) (g j)) :
    ¬ intervalKrullDimLE 2 a b := by
  refine not_succ_of_frequently f hf hab fun N => ?_
  obtain ⟨i, hi, g, hg, hgi, h'⟩ := h N
  refine ⟨i, hi, not_succ_of_frequently g hg hgi fun N' => ?_⟩
  obtain ⟨j, hj, k, hk, hkj⟩ := h' N'
  exact ⟨j, hj, not_zero_of_strictAnti k hk hkj⟩

end Krull

section Left

variable {T : Type*} [Ring T] (S : Subring T) (I : Submodule T T)

/-- If `I m = 0`, then `I` kills every `S`-submodule of `S m`. -/
theorem smul_eq_zero_of_le_span (hI : ∀ i ∈ I, ∀ s ∈ S, i * s ∈ I)
    {M : Type*} [AddCommGroup M] [Module T M] {m : M} (hm : ∀ i ∈ I, i • m = 0)
    {N : Submodule S M} (hN : N ≤ Submodule.span S {m}) {x : M} (hx : x ∈ N)
    {i : T} (hi : i ∈ I) : i • x = 0 := by
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 (hN hx)
  have h : i • (s • m) = (i * (s : T)) • m := by rw [mul_smul]; rfl
  rw [h]
  exact hm _ (hI i hi s s.2)

/-- Right multiplication by `u` as an `S`-linear map from `T` to `S`, when `T u` lies in `S`. -/
def mulTo (u : T) (hu : ∀ x : T, x * u ∈ S) : T →ₗ[S] S where
  toFun x := ⟨x * u, hu x⟩
  map_add' x y := Subtype.ext (add_mul x y u)
  map_smul' s x := Subtype.ext (mul_assoc (s : T) x u)

/-- Multiplying by a right regular `t` in `I` raises the lower bound by one. -/
theorem not_succ_of_regular {n : ℕ} (hIS : ∀ i ∈ I, i ∈ S) {t : T} (ht : t ∈ I)
    (hreg : ∀ x : T, x * t = 0 → x = 0)
    (h : ¬ intervalKrullDimLE n ((Submodule.span T {t}).restrictScalars S)
      (⊤ : Submodule S T)) :
    ¬ intervalKrullDimLE (n + 1) (⊥ : Submodule S S) ⊤ := by
  have hu : ∀ (j : ℕ) (x : T), x * t ^ (j + 1) ∈ S := by
    intro j x
    rw [pow_succ, ← mul_assoc]
    exact hIS _ (I.smul_mem (x * t ^ j) ht)
  have hr : ∀ (j : ℕ) (x : T), x * t ^ j = 0 → x = 0 := by
    intro j
    induction j with
    | zero => intro x hx; simpa using hx
    | succ j ih =>
      intro x hx
      rw [pow_succ, ← mul_assoc] at hx
      exact ih x (hreg _ hx)
  have hinj : ∀ j, Function.Injective (mulTo S (t ^ (j + 1)) (hu j)) := by
    intro j
    rw [injective_iff_map_eq_zero]
    intro x hx
    exact hr (j + 1) x (congrArg Subtype.val hx)
  have hstep : ∀ j, (⊤ : Submodule S T).map (mulTo S (t ^ (j + 1 + 1)) (hu (j + 1))) =
      ((Submodule.span T {t}).restrictScalars S).map (mulTo S (t ^ (j + 1)) (hu j)) := by
    intro j
    apply le_antisymm
    · rintro _ ⟨x, -, rfl⟩
      refine ⟨x * t, Submodule.mem_span_singleton.2 ⟨x, rfl⟩, Subtype.ext ?_⟩
      change x * t * t ^ (j + 1) = x * t ^ (j + 1 + 1)
      rw [pow_succ' t (j + 1), mul_assoc]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hy
      refine ⟨x, trivial, Subtype.ext ?_⟩
      change x * t ^ (j + 1 + 1) = x * t * t ^ (j + 1)
      rw [pow_succ' t (j + 1), mul_assoc]
  refine not_succ_of_frequently
    (fun j => (⊤ : Submodule S T).map (mulTo S (t ^ (j + 1)) (hu j)))
    (antitone_nat_of_succ_le fun j => ?_) (fun j => ⟨bot_le, le_top⟩)
    (fun N => ⟨N, le_rfl, fun H => h ?_⟩)
  · rw [hstep j]
    exact Submodule.map_mono le_top
  · rw [hstep N] at H
    exact of_orderEmbedding (OrderEmbedding.ofMapLEIff
      (fun p : Submodule S T => p.map (mulTo S (t ^ (N + 1)) (hu N)))
      (fun p q => Submodule.map_le_map_iff_of_injective (hinj N) p q)) H

/-- The usable criterion. `K` is a decreasing sequence of left ideals of `T` containing `t`;
infinitely many quotients `K n / K (n + 1)` contain an `m` whose annihilator in `S` lies in `I`;
and `S / I` has a strictly decreasing sequence of left ideals `L j`. -/
theorem not_two_of_ideals (hIS : ∀ i ∈ I, i ∈ S) {t : T} (ht : t ∈ I)
    (hreg : ∀ x : T, x * t = 0 → x = 0)
    (K : ℕ → Submodule T T) (hK : Antitone K) (htK : ∀ n, t ∈ K n)
    (hm : ∀ N, ∃ n ≥ N, ∃ m ∈ K n, ∀ s : S, (s : T) * m ∈ K (n + 1) → (s : T) ∈ I)
    (L : ℕ → Submodule S S) (hL : StrictAnti L)
    (hLI : ∀ j, ∀ s : S, (s : T) ∈ I → s ∈ L j) :
    ¬ intervalKrullDimLE 2 (⊥ : Submodule S S) ⊤ := by
  refine not_succ_of_regular S I hIS ht hreg ?_
  refine not_succ_of_frequently (fun n => (K n).restrictScalars S)
    (fun a b hab x hx => hK hab hx) (fun n => ⟨?_, le_top⟩) fun N => ?_
  · intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact (K n).smul_mem a (htK n)
  obtain ⟨n, hn, m, hmK, hmI⟩ := hm N
  refine ⟨n, hn, not_zero_of_strictAnti
    (fun j => (L j).map (LinearMap.toSpanSingleton S T m) ⊔ (K (n + 1)).restrictScalars S)
    (strictAnti_nat_of_succ_lt fun j => ?_) fun j => ⟨le_sup_right, sup_le ?_ ?_⟩⟩
  · refine lt_of_le_not_ge
      (sup_le_sup_right (Submodule.map_mono (hL (Nat.lt_succ_self j)).le) _) fun hge => ?_
    refine (hL (Nat.lt_succ_self j)).not_ge fun l hl => ?_
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1
      (hge (Submodule.mem_sup_left (Submodule.mem_map_of_mem hl)))
    obtain ⟨l', hl', rfl⟩ := hy
    have hd : ((l - l' : S) : T) * m = z := by
      have h1 : (l' : T) * m + z = (l : T) * m := hyz
      have h2 : ((l - l' : S) : T) = (l : T) - (l' : T) := rfl
      rw [h2, sub_mul, ← h1, add_sub_cancel_left]
    have hd' : l - l' ∈ L (j + 1) := hLI _ _ (hmI _ (by rw [hd]; exact hz))
    have := (L (j + 1)).add_mem hd' hl'
    rwa [sub_add_cancel] at this
  · rintro _ ⟨s, -, rfl⟩
    exact (K n).smul_mem (s : T) hmK
  · exact fun x hx => hK (Nat.le_succ n) hx

/-- The elements killed by `I`, as an `S`-submodule. -/
def killed (hI : ∀ i ∈ I, ∀ s ∈ S, i * s ∈ I) (M : Type*) [AddCommGroup M] [Module T M] :
    Submodule S M where
  carrier := {x | ∀ i ∈ I, i • x = 0}
  add_mem' := fun ha hb i hi => by rw [smul_add, ha i hi, hb i hi, add_zero]
  zero_mem' := fun i _ => smul_zero i
  smul_mem' := fun s x hx i hi => by
    have h : i • (s • x) = (i * (s : T)) • x := by rw [mul_smul]; rfl
    rw [h]
    exact hx _ (hI i hi s s.2)

/-- The inclusion of `S` in `T` as an `S`-linear map. -/
def incl : S →ₗ[S] T where
  toFun s := s
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If `1` is in `I T` and `I` lies in `S`, then `T` is a finite left `S`-module. -/
theorem finite_of_sum_eq_one (hIS : ∀ i ∈ I, i ∈ S) {n : ℕ} (a b : Fin n → T)
    (ha : ∀ k, a k ∈ I) (hab : ∑ k, a k * b k = 1) : Module.Finite S T := by
  classical
  refine ⟨⟨Finset.univ.image b, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  have h : x = ∑ k, (⟨x * a k, hIS _ (I.smul_mem x (ha k))⟩ : S) • b k := by
    calc x = x * ∑ k, a k * b k := by rw [hab, mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm
  rw [h]
  exact Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

/-- Easy side. The hypothesis for `J = I` already contains that `S / I` is left noetherian. -/
theorem isNoetherianRing_of_killed (hIS : ∀ i ∈ I, i ∈ S)
    (hI : ∀ i ∈ I, ∀ s ∈ S, i * s ∈ I) {n : ℕ} (a b : Fin n → T)
    (ha : ∀ k, a k ∈ I) (hab : ∑ k, a k * b k = 1) [IsNoetherianRing T]
    (h : ∀ J : Submodule T T, IsNoetherian S (killed S I hI (T ⧸ J))) :
    IsNoetherianRing S := by
  have := finite_of_sum_eq_one S I hIS a b ha hab
  refine isNoetherianRing_iff.2 (isNoetherian_def.2 fun L => ?_)
  refine Submodule.fg_of_fg_map_injective (incl S) Subtype.val_injective ?_
  let J : Submodule T T := Submodule.span T {x | ∃ i ∈ I, ∃ l ∈ L, x = i * (l : T)}
  have hJL : J.restrictScalars S ≤ L.map (incl S) := by
    have key : ∀ x ∈ J, ∀ t : T, t * x ∈ L.map (incl S) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i, hi, l, hl, rfl⟩ := hx
        intro t
        rw [← mul_assoc]
        exact (L.map (incl S)).smul_mem (⟨t * i, hIS _ (I.smul_mem t hi)⟩ : S)
          (Submodule.mem_map_of_mem hl)
      | zero => intro t; rw [mul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => intro t; rw [mul_add]; exact Submodule.add_mem _ (hx t) (hy t)
      | smul c x _ hx => intro t; rw [smul_eq_mul, ← mul_assoc]; exact hx _
    intro x hx
    have := key x hx 1
    rwa [one_mul] at this
  have hfg : (J.restrictScalars S).FG := by
    have : Module.Finite S J := Module.Finite.trans T J
    exact Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite S J))
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (J.mkQ.restrictScalars S) ?_ ?_
  · refine isNoetherian_submodule.1 (h J) _ ?_
    rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩ i hi
    change Submodule.Quotient.mk (i * (l : T)) = (0 : T ⧸ J)
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.subset_span ⟨i, hi, l, hl, rfl⟩
  · have he : L.map (incl S) ⊓ LinearMap.ker (J.mkQ.restrictScalars S) =
        J.restrictScalars S := by
      apply le_antisymm
      · rintro x ⟨-, hx⟩
        exact (Submodule.Quotient.mk_eq_zero J).1 hx
      · exact fun x hx => ⟨hJL hx, (Submodule.Quotient.mk_eq_zero J).2 hx⟩
    rw [he]
    exact hfg

end Left

section Right

variable {A : Type*} [Ring A] (S : Subring A) (I : AddSubgroup A)

/-- The `S`-submodule of `A` generated by the products `i h`. It is the additive group `I H`
as soon as `S I` lies in `I`. -/
def prodSub (H : Submodule A A) : Submodule S A :=
  Submodule.span S {x | ∃ i ∈ I, ∃ h ∈ H, x = i * h}

/-- Other side, written for left modules: here `I` is a RIGHT ideal of `A` inside `S`. -/
theorem isNoetherianRing_of_quot (hIS : ∀ i ∈ I, i ∈ S) (hIA : ∀ i ∈ I, ∀ a : A, i * a ∈ I)
    [IsNoetherianRing A]
    (h : ∀ H : Submodule A A, IsNoetherian S
      ((H.restrictScalars S ⊓ LinearMap.range (incl S)).map (prodSub S I H).mkQ)) :
    IsNoetherianRing S := by
  refine isNoetherianRing_iff.2 (isNoetherian_def.2 fun L => ?_)
  refine Submodule.fg_of_fg_map_injective (incl S) Subtype.val_injective ?_
  let H : Submodule A A := Submodule.span A (L.map (incl S) : Set A)
  obtain ⟨F, hF, hFH⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (L.map (incl S) : Set A)).1 (IsNoetherian.noetherian H)
  let G : Submodule S A := Submodule.span S (F : Set A)
  have hGL : G ≤ L.map (incl S) := Submodule.span_le.2 hF
  have hPG : prodSub S I H ≤ G := by
    have key : ∀ x ∈ Submodule.span A (F : Set A), ∀ i ∈ I, i * x ∈ G := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        intro i hi
        exact G.smul_mem (⟨i, hIS i hi⟩ : S) (Submodule.subset_span hx)
      | zero => intro i _; rw [mul_zero]; exact G.zero_mem
      | add x y _ _ hx hy => intro i hi; rw [mul_add]; exact G.add_mem (hx i hi) (hy i hi)
      | smul c x _ hx => intro i hi; rw [smul_eq_mul, ← mul_assoc]; exact hx _ (hIA i hi c)
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, hi, x, hx, rfl⟩
    exact key x (hFH ▸ hx) i hi
  refine Submodule.fg_of_fg_map_of_fg_inf_ker G.mkQ ?_ ?_
  · have h1 : ((L.map (incl S)).map (prodSub S I H).mkQ).FG :=
      isNoetherian_submodule.1 (h H) _ (Submodule.map_mono
        (le_inf (fun x hx => Submodule.subset_span hx) LinearMap.map_le_range))
    have h2 := h1.map (Submodule.factor hPG)
    rwa [← Submodule.map_comp, Submodule.factor_comp_mk] at h2
  · rw [Submodule.ker_mkQ, inf_eq_right.2 hGL]
    exact ⟨F, rfl⟩

end Right

end Helper3

end OMA_Hom

end Part_red

section Part_pd


open OMA.S_mo_127379
open CategoryTheory Abelian

namespace OMA_Hom

universe u

/-! ## Section 3: HasProjectiveDimensionLE convenience API -/

section ProjDimAPI

variable {R : Type 0} [Ring R]

theorem hasPD_mono {M : ModuleCat.{0} R} {n m : ℕ} (hnm : n ≤ m)
    (h : HasProjectiveDimensionLE M n) : HasProjectiveDimensionLE M m :=
  hasProjectiveDimensionLT_of_ge M (n + 1) (m + 1) (Nat.add_le_add_right hnm 1)

theorem hasPD_X₁_of_exact {A B C : Type 0} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    {n : ℕ} (hB : HasProjectiveDimensionLE (ModuleCat.of R B) n)
    (hC : HasProjectiveDimensionLE (ModuleCat.of R C) (n + 1)) :
    HasProjectiveDimensionLE (ModuleCat.of R A) n :=
  (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero f g hex.linearMap_comp_eq_zero)
    hex hf hg).hasProjectiveDimensionLT_X₁ (n + 1) hB hC

theorem hasPD_X₂_of_exact {A B C : Type 0} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    {n : ℕ} (hA : HasProjectiveDimensionLE (ModuleCat.of R A) n)
    (hC : HasProjectiveDimensionLE (ModuleCat.of R C) n) :
    HasProjectiveDimensionLE (ModuleCat.of R B) n :=
  (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero f g hex.linearMap_comp_eq_zero)
    hex hf hg).hasProjectiveDimensionLT_X₂ (n + 1) hA hC

theorem hasPD_of_shortExact {A B C : Type 0} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    {n : ℕ} (hA : HasProjectiveDimensionLE (ModuleCat.of R A) n)
    (hC : HasProjectiveDimensionLE (ModuleCat.of R C) n) :
    HasProjectiveDimensionLE (ModuleCat.of R B) n :=
  hasPD_X₂_of_exact f g hf hg hex hA hC

theorem hasPD_X₃_of_exact {A B C : Type 0} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    {n : ℕ} (hA : HasProjectiveDimensionLE (ModuleCat.of R A) n)
    (hB : HasProjectiveDimensionLE (ModuleCat.of R B) (n + 1)) :
    HasProjectiveDimensionLE (ModuleCat.of R C) (n + 1) :=
  (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero f g hex.linearMap_comp_eq_zero)
    hex hf hg).hasProjectiveDimensionLT_X₃ (n + 1) hA hB

theorem hasPD_X₃_iff_X₁_of_projective {A B C : Type 0}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    [Module.Projective R B] (n : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of R C) (n + 1) ↔
      HasProjectiveDimensionLE (ModuleCat.of R A) n := by
  have hP : Projective (ModuleCat.of R B) := (IsProjective.iff_projective B).1 inferInstance
  exact (ModuleCat.shortComplex_shortExact
    (ModuleCat.shortComplexOfCompEqZero f g hex.linearMap_comp_eq_zero)
    hex hf hg).hasProjectiveDimensionLT_X₃_iff n hP

theorem hasPD_of_retract {A B : Type 0} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B]
    (i : A →ₗ[R] B) (r : B →ₗ[R] A) (hir : r.comp i = LinearMap.id)
    {n : ℕ} (hB : HasProjectiveDimensionLE (ModuleCat.of R B) n) :
    HasProjectiveDimensionLE (ModuleCat.of R A) n :=
  Retract.hasProjectiveDimensionLT
    { i := ModuleCat.ofHom i
      r := ModuleCat.ofHom r
      retract := ModuleCat.hom_ext hir }
    (n + 1)

theorem hasPD_of_linearEquiv {A B : Type 0} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B]
    (e : A ≃ₗ[R] B) {n : ℕ} (hA : HasProjectiveDimensionLE (ModuleCat.of R A) n) :
    HasProjectiveDimensionLE (ModuleCat.of R B) n :=
  hasPD_of_retract e.symm.toLinearMap e.toLinearMap e.comp_symm hA

theorem hasPD_zero_of_projective {M : Type 0} [AddCommGroup M] [Module R M]
    [Module.Projective R M] :
    HasProjectiveDimensionLE (ModuleCat.of R M) 0 := by
  have : Projective (ModuleCat.of R M) := (IsProjective.iff_projective M).1 inferInstance
  infer_instance

theorem projective_of_hasPD_zero {M : Type 0} [AddCommGroup M] [Module R M]
    (h : HasProjectiveDimensionLE (ModuleCat.of R M) 0) :
    Module.Projective R M :=
  (IsProjective.iff_projective M).2
    ((projective_iff_hasProjectiveDimensionLE_zero (ModuleCat.of R M)).2 h)

theorem hasPD_fin_fun {M : Type 0} [AddCommGroup M] [Module R M] {n : ℕ}
    (hM : HasProjectiveDimensionLE (ModuleCat.of R M) n) :
    ∀ k : ℕ, HasProjectiveDimensionLE (ModuleCat.of R (Fin k → M)) n
  | 0 => by
    have hz : Limits.IsZero (ModuleCat.of R (Fin 0 → M)) :=
      ModuleCat.isZero_iff_subsingleton.2 inferInstance
    have := hz.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 (n + 1) (Nat.zero_le _)
  | k + 1 => by
    have ih := hasPD_fin_fun hM k
    let f : M →ₗ[R] (Fin (k + 1) → M) :=
      { toFun := fun m => Fin.cons m 0
        map_add' := fun a b => by
          ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_smul' := fun r m => by
          ext i; refine Fin.cases ?_ ?_ i <;> simp }
    let g : (Fin (k + 1) → M) →ₗ[R] (Fin k → M) :=
      { toFun := fun v => Fin.tail v
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine hasPD_X₂_of_exact f g ?_ ?_ ?_ hM ih
    · intro a b hab
      have := congrFun hab 0
      simpa [f] using this
    · intro v
      exact ⟨Fin.cons 0 v, by ext i; rfl⟩
    · intro v
      constructor
      · intro hv
        refine ⟨v 0, ?_⟩
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [f]
        · intro j
          have hj : v j.succ = 0 := congrFun hv j
          simpa [f] using hj.symm
      · rintro ⟨m, rfl⟩
        ext j
        rfl

theorem projective_finsupp_of_projective {S T : Type 0} [Ring S] [Ring T]
    [Module S T] [Module.Projective S T] (ι : Type 0) :
    Module.Projective S (ι →₀ T) := by
  refine Module.Projective.of_lifting_property fun {A B} _ _ _ _ f g hf => ?_
  have hlift : ∀ i : ι, ∃ h : T →ₗ[S] A, f.comp h = g.comp (Finsupp.lsingle i) := fun i =>
    Module.projective_lifting_property f (g.comp (Finsupp.lsingle i)) hf
  choose h hh using hlift
  refine ⟨Finsupp.lsum ℕ h, ?_⟩
  ext i t
  change f (Finsupp.lsum ℕ h (Finsupp.single i t)) = g (Finsupp.single i t)
  rw [Finsupp.lsum_single]
  exact LinearMap.congr_fun (hh i) t

theorem projective_restrict_of_smul {S T : Type 0} [Ring S] [Ring T] (φ : S →+* T)
    [Module S T] (hT : ∀ (s : S) (t : T), s • t = φ s * t) [Module.Projective S T]
    {M : Type 0} [AddCommGroup M] [Module T M] [Module S M]
    (hM : ∀ (s : S) (m : M), s • m = φ s • m) [Module.Projective T M] :
    Module.Projective S M := by
  have := projective_finsupp_of_projective (S := S) (T := T) M
  obtain ⟨f, hfg⟩ := Module.projective_def'.1 (inferInstance : Module.Projective T M)
  let sS : (M →₀ T) →ₗ[S] M :=
    { toFun := Finsupp.linearCombination T id
      map_add' := map_add _
      map_smul' := fun r x => by
        have hx : r • x = φ r • x := by
          ext m
          exact hT r (x m)
        show (Finsupp.linearCombination T id) (r • x) = r • (Finsupp.linearCombination T id) x
        rw [hx, map_smul, hM] }
  let fS : M →ₗ[S] (M →₀ T) :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r m => by
        show f (r • m) = r • f m
        rw [hM, map_smul]
        ext x
        exact (hT r (f m x)).symm }
  exact Module.Projective.of_split fS sS (LinearMap.ext fun m => LinearMap.congr_fun hfg m)

theorem hasPD_restrict_of_smul {S T : Type 0} [Ring S] [Ring T] (φ : S →+* T)
    [Module S T] (hT : ∀ (s : S) (t : T), s • t = φ s * t) [Module.Projective S T] (n : ℕ) :
    ∀ {M : Type 0} [AddCommGroup M] [Module T M] [Module S M],
      (∀ (s : S) (m : M), s • m = φ s • m) →
      HasProjectiveDimensionLE (ModuleCat.of T M) n →
      HasProjectiveDimensionLE (ModuleCat.of S M) n := by
  induction n with
  | zero =>
    intro M _ _ _ hM hpd
    have := projective_of_hasPD_zero hpd
    have := projective_restrict_of_smul φ hT hM
    exact hasPD_zero_of_projective
  | succ n ih =>
    intro M _ _ _ hM hpd
    let sc := (ModuleCat.of T M).projectiveShortComplex
    have hsc := (ModuleCat.of T M).shortExact_projectiveShortComplex
    have hP_T : Projective sc.X₂ := inferInstance
    have hP_T_mod : Module.Projective T sc.X₂ := (IsProjective.iff_projective sc.X₂).2 hP_T
    have hK_T : HasProjectiveDimensionLE sc.X₁ n :=
      (hsc.hasProjectiveDimensionLT_X₃_iff n hP_T).1 hpd
    let _ : Module S sc.X₁ := Module.compHom sc.X₁ φ
    let _ : Module S sc.X₂ := Module.compHom sc.X₂ φ
    have hK_S : HasProjectiveDimensionLE (ModuleCat.of S sc.X₁) n :=
      ih (M := sc.X₁) (fun _ _ => rfl) hK_T
    have hP_S : Module.Projective S sc.X₂ :=
      projective_restrict_of_smul φ hT (M := sc.X₂) (fun _ _ => rfl)
    have hP_S_pd : HasProjectiveDimensionLE (ModuleCat.of S sc.X₂) (n + 1) :=
      hasPD_mono (Nat.zero_le _) (hasPD_zero_of_projective (R := S) (M := sc.X₂))
    let fS : sc.X₁ →ₗ[S] sc.X₂ :=
      { toFun := sc.f.hom
        map_add' := map_add sc.f.hom
        map_smul' := fun r x => map_smul sc.f.hom (φ r) x }
    let gS : sc.X₂ →ₗ[S] M :=
      { toFun := sc.g.hom
        map_add' := map_add sc.g.hom
        map_smul' := fun r x => by
          show sc.g.hom (φ r • x) = r • sc.g.hom x
          rw [map_smul, hM] }
    have hex : Function.Exact fS gS :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact sc).1 hsc.exact
    exact hasPD_X₃_of_exact fS gS hsc.moduleCat_injective_f hsc.moduleCat_surjective_g hex
      hK_S hP_S_pd

theorem hasPD_restrict_of_projective {S T : Type 0} [Ring S] [Ring T] (φ : S →+* T)
    (hPT : @Module.Projective S _ T _ (Module.compHom T φ))
    {M : Type 0} [AddCommGroup M] [Module T M] (n : ℕ)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of T M) n) :
    let _ : Module S M := Module.compHom M φ
    HasProjectiveDimensionLE (ModuleCat.of S M) n := by
  let _ : Module S T := Module.compHom T φ
  let _ : Module S M := Module.compHom M φ
  exact hasPD_restrict_of_smul φ (fun _ _ => rfl) n (fun _ _ => rfl) hpd

theorem hasPD_restrict_subring_of_projective {T : Type 0} [Ring T] (S : Subring T)
    [Module.Projective S T] {M : Type 0} [AddCommGroup M] [Module T M] (n : ℕ)
    (hpd : HasProjectiveDimensionLE (ModuleCat.of T M) n) :
    HasProjectiveDimensionLE (ModuleCat.of S M) n :=
  hasPD_restrict_of_smul S.subtype (fun _ _ => rfl) n (fun _ _ => rfl) hpd

end ProjDimAPI

/-! ## Section 4: Auslander's Theorem -/

section Auslander

theorem injective_of_subsingleton_ext_one_cyclic {R : Type 0} [Ring R] (Y : ModuleCat.{0} R)
    (h : ∀ J : Ideal R, Subsingleton (Ext (ModuleCat.of R (R ⧸ J)) Y 1)) :
    Injective Y := by
  refine (Module.injective_iff_injective_object R Y).1 (Module.Baer.injective fun J g => ?_)
  have hex : Function.Exact J.subtype J.mkQ := by
    intro r
    constructor
    · intro hr
      exact ⟨⟨r, (Submodule.Quotient.mk_eq_zero J).1 hr⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero J).2 hx
  let sc := ModuleCat.shortComplexOfCompEqZero J.subtype J.mkQ hex.linearMap_comp_eq_zero
  have hsc : sc.ShortExact :=
    ModuleCat.shortComplex_shortExact sc hex J.injective_subtype (Submodule.mkQ_surjective J)
  have h0 : hsc.extClass.comp (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero 1) = 0 :=
    (h J).elim _ _
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hsc Y
    (Ext.mk₀ (ModuleCat.ofHom g)) (add_zero 1) h0
  obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
  have hφ : sc.f ≫ φ = ModuleCat.ofHom g :=
    Ext.homEquiv₀.symm.injective (by simpa [Ext.mk₀_comp_mk₀] using hx₂)
  refine ⟨φ.hom, fun r hr => ?_⟩
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 hφ) ⟨r, hr⟩

theorem hasInjectiveDimensionLE_of_cyclic_ext {R : Type 0} [Ring R] (d : ℕ) :
    ∀ (X : ModuleCat.{0} R),
      (∀ J : Ideal R, Subsingleton (Ext (ModuleCat.of R (R ⧸ J)) X (d + 1))) →
      HasInjectiveDimensionLE X d := by
  induction d with
  | zero =>
    intro X hX
    have : Injective X := injective_of_subsingleton_ext_one_cyclic X hX
    exact injective_iff_hasInjectiveDimensionLT_one.1 this
  | succ d ih =>
    intro X hX
    obtain ⟨⟨I, hI, k, hk⟩⟩ := EnoughInjectives.presentation X
    have hinj : Function.Injective k.hom := (ModuleCat.mono_iff_injective k).1 hk
    let sc := ModuleCat.shortComplexOfCompEqZero k.hom (LinearMap.range k.hom).mkQ
      k.hom.exact_map_mkQ_range.linearMap_comp_eq_zero
    have hsc : sc.ShortExact :=
      ModuleCat.shortComplex_shortExact sc k.hom.exact_map_mkQ_range hinj
        (Submodule.mkQ_surjective _)
    refine (hsc.hasInjectiveDimensionLT_X₃_iff d hI).1 (ih sc.X₃ fun J => ?_)
    refine subsingleton_of_forall_eq 0 fun e => ?_
    have he0 : e.comp hsc.extClass (rfl : (d + 1) + 1 = d + 2) = 0 := (hX J).elim _ _
    obtain ⟨e₂, he₂⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R (R ⧸ J)) hsc e
      (rfl : (d + 1) + 1 = d + 2) he0
    have he₂0 : e₂ = 0 := Ext.eq_zero_of_injective e₂
    rw [← he₂, he₂0, Ext.zero_comp]

theorem all_injDim_and_projDim_of_cyclic {R : Type 0} [Ring R] (d : ℕ)
    (h : ∀ J : Ideal R, HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) d) :
    (∀ X : ModuleCat.{0} R, HasInjectiveDimensionLE X d) ∧
    (∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M d) := by
  have hinj : ∀ X : ModuleCat.{0} R, HasInjectiveDimensionLE X d := fun X =>
    hasInjectiveDimensionLE_of_cyclic_ext d X fun J =>
      @HasProjectiveDimensionLT.subsingleton _ _ _ _ (ModuleCat.of R (R ⧸ J)) (d + 1) (h J)
        (d + 1) le_rfl X
  refine ⟨hinj, fun M => ?_⟩
  change HasProjectiveDimensionLT M (d + 1)
  rw [hasProjectiveDimensionLT_iff]
  intro i hi Y e
  have := hinj Y
  exact e.eq_zero_of_hasInjectiveDimensionLT (d + 1) hi

end Auslander

end OMA_Hom

end Part_pd

section Part_homH

open OMA.S_mo_127379
open CategoryTheory Abelian

namespace OMA_Hom

/-! ## Section 5: F.g. free resolutions, Ext cohomology, and projective dimension drop -/

section FgFreeResolution

/-- An infinite finitely generated free resolution of a left `R`-module `M`. -/
structure FgFreeRes (R : Type 0) [Ring R] (M : Type 0) [AddCommGroup M] [Module R M] where
  r : ℕ → ℕ
  ε : (Fin (r 0) → R) →ₗ[R] M
  surj_ε : Function.Surjective ε
  d : ∀ k : ℕ, (Fin (r (k + 1)) → R) →ₗ[R] (Fin (r k) → R)
  exact_zero : Function.Exact (d 0) ε
  exact_succ : ∀ k : ℕ, Function.Exact (d (k + 1)) (d k)

theorem exists_fg_free_surj {R : Type 0} [Ring R] {M : Type 0} [AddCommGroup M] [Module R M]
    [Module.Finite R M] :
    ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective f := by
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let e : Fin s.card ≃ s := s.equivFin.symm
  let f : (Fin s.card → R) →ₗ[R] M :=
    { toFun := fun v => ∑ i : Fin s.card, v i • (e i : M)
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum] }
  refine ⟨s.card, f, ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← hs, Submodule.span_le]
  intro m hm
  let i : Fin s.card := e.symm ⟨m, hm⟩
  refine ⟨Pi.single i 1, ?_⟩
  change ∑ j : Fin s.card, (Pi.single i (1 : R) : Fin s.card → R) j • (e j : M) = m
  rw [Finset.sum_eq_single i]
  · simp [i]
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private structure SyzygyStep (R : Type 0) [Ring R] where
  K : Type 0
  instAdd : AddCommGroup K
  instMod : Module R K
  instFin : Module.Finite R K
  r : ℕ
  π : (Fin r → R) →ₗ[R] K
  hπ : Function.Surjective π

private noncomputable def nextSyzygyStep {R : Type 0} [Ring R] [IsNoetherianRing R]
    (s : SyzygyStep R) : SyzygyStep R := by
  let _ := s.instAdd
  let _ := s.instMod
  have hfin : Module.Finite R (LinearMap.ker s.π) := by
    have : IsNoetherian R (Fin s.r → R) := inferInstance
    exact Module.Finite.iff_fg.2 (IsNoetherian.noetherian (LinearMap.ker s.π))
  have hex := exists_fg_free_surj (R := R) (M := LinearMap.ker s.π)
  exact
    { K := LinearMap.ker s.π
      instAdd := inferInstance
      instMod := inferInstance
      instFin := hfin
      r := hex.choose
      π := hex.choose_spec.choose
      hπ := hex.choose_spec.choose_spec }

private noncomputable def syzygyChain {R : Type 0} [Ring R] [IsNoetherianRing R]
    {M : Type 0} [AddCommGroup M] [Module R M] [Module.Finite R M] : ℕ → SyzygyStep R
  | 0 =>
    let hex := exists_fg_free_surj (R := R) (M := M)
    { K := M
      instAdd := inferInstance
      instMod := inferInstance
      instFin := inferInstance
      r := hex.choose
      π := hex.choose_spec.choose
      hπ := hex.choose_spec.choose_spec }
  | k + 1 => nextSyzygyStep (syzygyChain (M := M) k)

theorem nonempty_fgFreeRes {R : Type 0} [Ring R] [IsNoetherianRing R]
    (M : Type 0) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Nonempty (FgFreeRes R M) := by
  let ch := syzygyChain (R := R) (M := M)
  let d : ∀ k : ℕ, (Fin (ch (k + 1)).r → R) →ₗ[R] (Fin (ch k).r → R) := fun k =>
    let _ := (ch k).instAdd
    let _ := (ch k).instMod
    (LinearMap.ker (ch k).π).subtype.comp (ch (k + 1)).π
  refine ⟨⟨fun k => (ch k).r, (ch 0).π, (ch 0).hπ, d, ?_, ?_⟩⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := (ch 1).hπ ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact ((ch 1).π y).2
  · intro k x
    let _ := (ch k).instAdd
    let _ := (ch k).instMod
    let _ := (ch (k + 1)).instAdd
    let _ := (ch (k + 1)).instMod
    constructor
    · intro hx
      have hx' : (ch (k + 1)).π x = 0 := Subtype.ext hx
      obtain ⟨y, hy⟩ := (ch (k + 2)).hπ ⟨x, hx'⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      have h0 : (ch (k + 1)).π ((d (k + 1)) y) = 0 := ((ch (k + 2)).π y).2
      exact congrArg (LinearMap.ker (ch k).π).subtype h0

namespace FgFreeRes

variable {R : Type 0} [Ring R] {M : Type 0} [AddCommGroup M] [Module R M]

/-- The `k`-th syzygy of an `FgFreeRes`: `syz 0 = M`, `syz 1 = ker ε`, `syz (k + 2) = ker (d k)`. -/
def syz (res : FgFreeRes R M) : ℕ → Type 0
  | 0 => M
  | 1 => LinearMap.ker res.ε
  | k + 2 => LinearMap.ker (res.d k)

instance syzAddCommGroup (res : FgFreeRes R M) : ∀ k, AddCommGroup (res.syz k)
  | 0 => inferInstanceAs (AddCommGroup M)
  | 1 => inferInstanceAs (AddCommGroup (LinearMap.ker res.ε))
  | k + 2 => inferInstanceAs (AddCommGroup (LinearMap.ker (res.d k)))

instance syzModule (res : FgFreeRes R M) : ∀ k, Module R (res.syz k)
  | 0 => inferInstanceAs (Module R M)
  | 1 => inferInstanceAs (Module R (LinearMap.ker res.ε))
  | k + 2 => inferInstanceAs (Module R (LinearMap.ker (res.d k)))

/-- The inclusion `syz (k + 1) ↪ Fin (r k) → R`. -/
def syzIncl (res : FgFreeRes R M) : ∀ k : ℕ, res.syz (k + 1) →ₗ[R] (Fin (res.r k) → R)
  | 0 => (LinearMap.ker res.ε).subtype
  | k + 1 => (LinearMap.ker (res.d k)).subtype

/-- The surjection `(Fin (r k) → R) ↠ syz k`. -/
def syzProj (res : FgFreeRes R M) : ∀ k : ℕ, (Fin (res.r k) → R) →ₗ[R] res.syz k
  | 0 => res.ε
  | 1 => (res.d 0).codRestrict (LinearMap.ker res.ε) fun x => (res.exact_zero _).2 ⟨x, rfl⟩
  | k + 2 => (res.d (k + 1)).codRestrict (LinearMap.ker (res.d k))
      fun x => (res.exact_succ k _).2 ⟨x, rfl⟩

theorem syzIncl_injective (res : FgFreeRes R M) : ∀ k : ℕ, Function.Injective (res.syzIncl k)
  | 0 => (LinearMap.ker res.ε).injective_subtype
  | k + 1 => (LinearMap.ker (res.d k)).injective_subtype

theorem syzProj_surjective (res : FgFreeRes R M) : ∀ k : ℕ, Function.Surjective (res.syzProj k)
  | 0 => res.surj_ε
  | 1 => fun ⟨x, hx⟩ => by
    obtain ⟨y, rfl⟩ := (res.exact_zero x).1 hx
    exact ⟨y, rfl⟩
  | k + 2 => fun ⟨x, hx⟩ => by
    obtain ⟨y, rfl⟩ := (res.exact_succ k x).1 hx
    exact ⟨y, rfl⟩

theorem syzIncl_comp_syzProj (res : FgFreeRes R M) :
    ∀ k : ℕ, (res.syzIncl k).comp (res.syzProj (k + 1)) = res.d k
  | 0 => rfl
  | _ + 1 => rfl

theorem syz_exact (res : FgFreeRes R M) :
    ∀ k : ℕ, Function.Exact (res.syzIncl k) (res.syzProj k)
  | 0 => fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨_, hy⟩, h⟩ => h ▸ hy⟩
  | 1 => fun x => ⟨fun hx => ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩,
      fun ⟨⟨_, hy⟩, h⟩ => Subtype.ext (h ▸ hy)⟩
  | _ + 2 => fun x => ⟨fun hx => ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩,
      fun ⟨⟨_, hy⟩, h⟩ => Subtype.ext (h ▸ hy)⟩

private theorem subsingleton_ext_succ_iff_of_shortExact {A P B Y : Type 0}
    [AddCommGroup A] [AddCommGroup P] [AddCommGroup B] [AddCommGroup Y]
    [Module R A] [Module R P] [Module R B] [Module R Y]
    (f : A →ₗ[R] P) (g : P →ₗ[R] B)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    [Module.Projective R P] (m : ℕ) :
    Subsingleton (Ext (ModuleCat.of R B) (ModuleCat.of R Y) (m + 2)) ↔
      Subsingleton (Ext (ModuleCat.of R A) (ModuleCat.of R Y) (m + 1)) := by
  let sc := ModuleCat.shortComplexOfCompEqZero f g hex.linearMap_comp_eq_zero
  have hsc : sc.ShortExact := ModuleCat.shortComplex_shortExact sc hex hf hg
  have hP : Projective sc.X₂ := (IsProjective.iff_projective P).1 inferInstance
  constructor
  · intro hB
    refine subsingleton_of_forall_eq 0 fun x₁ => ?_
    have hx₁ : hsc.extClass.comp x₁ (add_comm 1 (m + 1)) = 0 := hB.elim _ _
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hsc (ModuleCat.of R Y) x₁
      (add_comm 1 (m + 1)) hx₁
    have hx₂0 : x₂ = 0 := Ext.eq_zero_of_projective x₂
    rw [← hx₂, hx₂0, Ext.comp_zero]
  · intro hA
    refine subsingleton_of_forall_eq 0 fun x₃ => ?_
    have hx₃ : (Ext.mk₀ sc.g).comp x₃ (zero_add (m + 2)) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hsc (ModuleCat.of R Y) x₃ hx₃
      (add_comm 1 (m + 1))
    have hx₁0 : x₁ = 0 := hA.elim _ _
    rw [← hx₁, hx₁0, Ext.comp_zero]

private theorem subsingleton_ext_one_iff_of_shortExact {A P B Y : Type 0}
    [AddCommGroup A] [AddCommGroup P] [AddCommGroup B] [AddCommGroup Y]
    [Module R A] [Module R P] [Module R B] [Module R Y]
    (f : A →ₗ[R] P) (g : P →ₗ[R] B)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    [Module.Projective R P] :
    Subsingleton (Ext (ModuleCat.of R B) (ModuleCat.of R Y) 1) ↔
      ∀ φ : A →ₗ[R] Y, ∃ ψ : P →ₗ[R] Y, ψ.comp f = φ := by
  let sc := ModuleCat.shortComplexOfCompEqZero f g hex.linearMap_comp_eq_zero
  have hsc : sc.ShortExact := ModuleCat.shortComplex_shortExact sc hex hf hg
  have hP : Projective sc.X₂ := (IsProjective.iff_projective P).1 inferInstance
  constructor
  · intro hB φ
    have h0 : hsc.extClass.comp (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1) = 0 := hB.elim _ _
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hsc (ModuleCat.of R Y)
      (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1) h0
    obtain ⟨ψ, rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
    have hψ : sc.f ≫ ψ = ModuleCat.ofHom φ :=
      Ext.homEquiv₀.symm.injective (by simpa [Ext.mk₀_comp_mk₀] using hx₂)
    exact ⟨ψ.hom, ModuleCat.hom_ext_iff.1 hψ⟩
  · intro hext
    refine subsingleton_of_forall_eq 0 fun x₃ => ?_
    have hx₃ : (Ext.mk₀ sc.g).comp x₃ (zero_add 1) = 0 := Ext.eq_zero_of_projective _
    obtain ⟨x₁, hx₁⟩ := Ext.contravariant_sequence_exact₃ hsc (ModuleCat.of R Y) x₃ hx₃
      (add_zero 1)
    obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective x₁
    obtain ⟨ψ, hψ⟩ := hext φ.hom
    have hφ : φ = sc.f ≫ ModuleCat.ofHom ψ := ModuleCat.hom_ext hψ.symm
    rw [← hx₁, hφ, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀]
    exact ShortComplex.ShortExact.extClass_comp_assoc hsc (Ext.mk₀ (ModuleCat.ofHom ψ))

private theorem subsingleton_ext_syz_iff (res : FgFreeRes R M)
    (Y : Type 0) [AddCommGroup Y] [Module R Y] :
    ∀ (d k m : ℕ), k + d = m →
      (Subsingleton (Ext (ModuleCat.of R (res.syz k)) (ModuleCat.of R Y) (d + 1)) ↔
        Subsingleton (Ext (ModuleCat.of R (res.syz m)) (ModuleCat.of R Y) 1))
  | 0, k, m, hkm => by
    subst hkm
    exact Iff.rfl
  | d + 1, k, m, hkm => by
    have hstep := subsingleton_ext_succ_iff_of_shortExact (Y := Y)
      (res.syzIncl k) (res.syzProj k)
      (res.syzIncl_injective k) (res.syzProj_surjective k) (res.syz_exact k) d
    exact hstep.trans (subsingleton_ext_syz_iff res Y d (k + 1) m (by omega))

theorem subsingleton_ext_iff (res : FgFreeRes R M) (d : ℕ)
    (Y : Type 0) [AddCommGroup Y] [Module R Y] :
    Subsingleton (Ext (ModuleCat.of R M) (ModuleCat.of R Y) (d + 1)) ↔
      ∀ f : (Fin (res.r (d + 1)) → R) →ₗ[R] Y,
        f.comp (res.d (d + 1)) = 0 →
        ∃ g : (Fin (res.r d) → R) →ₗ[R] Y, g.comp (res.d d) = f := by
  have h1 := subsingleton_ext_syz_iff res Y d 0 d (Nat.zero_add d)
  have h2 := subsingleton_ext_one_iff_of_shortExact (Y := Y)
    (res.syzIncl d) (res.syzProj d)
    (res.syzIncl_injective d) (res.syzProj_surjective d) (res.syz_exact d)
  refine Iff.trans h1 (h2.trans ?_)
  constructor
  · intro hext f hf
    have hker : LinearMap.ker (res.syzProj (d + 1)) ≤ LinearMap.ker f := by
      intro x hx
      have hx' : res.d d x = 0 := by
        rw [← res.syzIncl_comp_syzProj d, LinearMap.comp_apply, LinearMap.mem_ker.1 hx, map_zero]
      obtain ⟨y, rfl⟩ := (res.exact_succ d x).1 hx'
      exact LinearMap.congr_fun hf y
    let q : ((Fin (res.r (d + 1)) → R) ⧸ LinearMap.ker (res.syzProj (d + 1))) ≃ₗ[R]
        res.syz (d + 1) :=
      LinearMap.quotKerEquivOfSurjective (res.syzProj (d + 1)) (res.syzProj_surjective (d + 1))
    let φ : res.syz (d + 1) →ₗ[R] Y :=
      (Submodule.liftQ (LinearMap.ker (res.syzProj (d + 1))) f hker).comp q.symm.toLinearMap
    have hφ : φ.comp (res.syzProj (d + 1)) = f := by
      apply LinearMap.ext
      intro x
      change Submodule.liftQ _ f hker (q.symm (res.syzProj (d + 1) x)) = f x
      have hq : q.symm (res.syzProj (d + 1) x) = Submodule.Quotient.mk x := by
        apply q.injective
        simp [q]
      rw [hq]
      rfl
    obtain ⟨g, hg⟩ := hext φ
    refine ⟨g, ?_⟩
    rw [← res.syzIncl_comp_syzProj d, ← LinearMap.comp_assoc, hg, hφ]
  · intro hcoh φ
    let f : (Fin (res.r (d + 1)) → R) →ₗ[R] Y := φ.comp (res.syzProj (d + 1))
    have hf : f.comp (res.d (d + 1)) = 0 := by
      apply LinearMap.ext
      intro x
      have h0 : res.d d (res.d (d + 1) x) = 0 := (res.exact_succ d _).2 ⟨x, rfl⟩
      have h1 : res.syzProj (d + 1) (res.d (d + 1) x) = 0 := by
        apply res.syzIncl_injective d
        rw [map_zero]
        have hc := LinearMap.congr_fun (res.syzIncl_comp_syzProj d) (res.d (d + 1) x)
        exact hc.trans h0
      show φ (res.syzProj (d + 1) (res.d (d + 1) x)) = 0
      rw [h1, map_zero]
    obtain ⟨g, hg⟩ := hcoh f hf
    refine ⟨g, ?_⟩
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := res.syzProj_surjective (d + 1) y
    have := LinearMap.congr_fun hg x
    rw [← res.syzIncl_comp_syzProj d] at this
    exact this

end FgFreeRes

end FgFreeResolution

/-! ## Section 6: Theorem (H) -/

section TheoremH

variable {S : Type 0} [Ring S]

/-- Extract the `n × m` matrix over `S` representing a left `Sᵐᵒᵖ`-linear map
`(Fin m → Sᵐᵒᵖ) →ₗ[Sᵐᵒᵖ] (Fin n → Sᵐᵒᵖ)`. -/
def opMat {m n : ℕ} (φ : (Fin m → Sᵐᵒᵖ) →ₗ[Sᵐᵒᵖ] (Fin n → Sᵐᵒᵖ)) :
    Fin n → Fin m → S :=
  fun p q => MulOpposite.unop (φ (Pi.single q 1) p)

/-- Action of a matrix `A : Fin n → Fin m → S` on `Fin m → C` for any left `S`-module `C`. -/
def applyMat {m n : ℕ} (A : Fin n → Fin m → S) (C : Type 0) [AddCommGroup C] [Module S C] :
    (Fin m → C) →+ (Fin n → C) where
  toFun v p := ∑ q : Fin m, A p q • v q
  map_zero' := by ext p; simp
  map_add' u v := by ext p; simp [smul_add, Finset.sum_add_distrib]

@[simp]
theorem applyMat_apply {m n : ℕ} (A : Fin n → Fin m → S) (C : Type 0) [AddCommGroup C] [Module S C]
    (v : Fin m → C) (p : Fin n) :
    applyMat A C v p = ∑ q : Fin m, A p q • v q := rfl

/-- The left `S`-linear dual map `(Fin n → S) →ₗ[S] (Fin m → S)` associated to `A`. -/
def dualMat {m n : ℕ} (A : Fin n → Fin m → S) :
    (Fin n → S) →ₗ[S] (Fin m → S) where
  toFun z q := ∑ p : Fin n, z p * A p q
  map_add' u v := by ext q; simp [add_mul, Finset.sum_add_distrib]
  map_smul' r z := by ext q; simp [mul_assoc, Finset.mul_sum]

@[simp]
theorem dualMat_apply {m n : ℕ} (A : Fin n → Fin m → S) (z : Fin n → S) (q : Fin m) :
    dualMat A z q = ∑ p : Fin n, z p * A p q := rfl

private theorem op_sum {ι α : Type*} [AddCommMonoid α] (s : Finset ι) (f : ι → α) :
    MulOpposite.op (∑ i ∈ s, f i) = ∑ i ∈ s, MulOpposite.op (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem applyMat_natural {m n : ℕ} (A : Fin n → Fin m → S)
    {C₁ C₂ : Type 0} [AddCommGroup C₁] [AddCommGroup C₂] [Module S C₁] [Module S C₂]
    (α : C₁ →ₗ[S] C₂) (v : Fin m → C₁) :
    (fun p => α (applyMat A C₁ v p)) = applyMat A C₂ (fun q => α (v q)) := by
  ext p
  simp [map_sum, map_smul]

private theorem opMat_apply {m n : ℕ} (φ : (Fin m → Sᵐᵒᵖ) →ₗ[Sᵐᵒᵖ] (Fin n → Sᵐᵒᵖ))
    (w : Fin m → S) (p : Fin n) :
    φ (fun q => MulOpposite.op (w q)) p = MulOpposite.op (applyMat (opMat φ) S w p) := by
  have hw : (fun q => MulOpposite.op (w q)) =
      ∑ q : Fin m, MulOpposite.op (w q) • Pi.single q (1 : Sᵐᵒᵖ) := by
    ext q
    rw [Finset.sum_apply, Finset.sum_eq_single q]
    · simp
    · intro q' _ hne; simp [Pi.single_eq_of_ne hne.symm]
    · intro h; exact absurd (Finset.mem_univ q) h
  conv_lhs => rw [hw]
  rw [map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, applyMat_apply, opMat, op_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [MulOpposite.op_mul, MulOpposite.op_unop]

private theorem applyMat_exact_self {k m n : ℕ}
    (φ : (Fin k → Sᵐᵒᵖ) →ₗ[Sᵐᵒᵖ] (Fin m → Sᵐᵒᵖ))
    (ψ : (Fin m → Sᵐᵒᵖ) →ₗ[Sᵐᵒᵖ] (Fin n → Sᵐᵒᵖ))
    (hex : Function.Exact φ ψ) :
    Function.Exact (applyMat (opMat φ) S) (applyMat (opMat ψ) S) := by
  intro w
  constructor
  · intro hw
    have hψ : ψ (fun q => MulOpposite.op (w q)) = 0 := by
      ext p
      rw [opMat_apply ψ w p, hw]
      rfl
    obtain ⟨u, hu⟩ := (hex _).1 hψ
    refine ⟨fun t => MulOpposite.unop (u t), ?_⟩
    ext q
    apply MulOpposite.op_injective
    have hu' : (fun t => MulOpposite.op (MulOpposite.unop (u t))) = u := by
      ext t; simp
    rw [← opMat_apply φ (fun t => MulOpposite.unop (u t)) q, hu']
    exact congrFun hu q
  · rintro ⟨u, rfl⟩
    ext p
    apply MulOpposite.op_injective
    rw [← opMat_apply ψ, ← (funext fun q => opMat_apply φ u q)]
    have h0 : ψ (φ (fun t => MulOpposite.op (u t))) = 0 := (hex _).2 ⟨_, rfl⟩
    exact congrFun h0 p

private theorem applyMat_comp_eq_zero {k m n : ℕ}
    (A : Fin m → Fin k → S) (B : Fin n → Fin m → S)
    (hS0 : ∀ w : Fin k → S, applyMat B S (applyMat A S w) = 0)
    (C : Type 0) [AddCommGroup C] [Module S C] (v : Fin k → C) :
    applyMat B C (applyMat A C v) = 0 := by
  have hcoeff : ∀ p t, ∑ q : Fin m, B p q * A q t = 0 := by
    intro p t
    have h := congrFun (hS0 (Pi.single t 1)) p
    have h1 : ∀ q : Fin m, applyMat A S (Pi.single t 1) q = A q t := fun q => by
      simp only [applyMat_apply, smul_eq_mul]
      rw [Finset.sum_eq_single t]
      · simp
      · intro t' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    simpa only [applyMat_apply, smul_eq_mul, Pi.zero_apply, h1] using h
  ext p
  simp only [applyMat_apply, Finset.smul_sum, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  calc ∑ q : Fin m, B p q • (A q t • v t)
      = ∑ q : Fin m, (B p q * A q t) • v t := Finset.sum_congr rfl fun q _ => (mul_smul _ _ _).symm
    _ = (∑ q : Fin m, B p q * A q t) • v t := Finset.sum_smul.symm
    _ = 0 := by rw [hcoeff p t, zero_smul]

private theorem applyMat_exact_finsupp {k m n : ℕ}
    (A : Fin m → Fin k → S) (B : Fin n → Fin m → S)
    (hex : Function.Exact (applyMat A S) (applyMat B S)) (ι : Type 0) :
    Function.Exact (applyMat A (ι →₀ S)) (applyMat B (ι →₀ S)) := by
  classical
  have h0 : ∀ w : Fin k → S, applyMat B S (applyMat A S w) = 0 := fun w =>
    (hex _).2 ⟨w, rfl⟩
  intro v
  constructor
  · intro hv
    let U : Finset ι := Finset.univ.biUnion fun q : Fin m => (v q).support
    have hex_i : ∀ i : ι, ∃ u : Fin k → S,
        applyMat A S u = (fun q => v q i) ∧ (i ∉ U → u = 0) := by
      intro i
      by_cases hi : i ∈ U
      · have hvi : applyMat B S (fun q => v q i) = 0 := by
          ext p
          have hp := congrArg (fun f : ι →₀ S => f i) (congrFun hv p)
          simpa [applyMat_apply, Finsupp.finsetSum_apply] using hp
        obtain ⟨u, hu⟩ := (hex _).1 hvi
        exact ⟨u, hu, fun hni => absurd hi hni⟩
      · refine ⟨0, ?_, fun _ => rfl⟩
        ext q
        have hq : i ∉ (v q).support := fun h => hi (Finset.mem_biUnion.2 ⟨q, Finset.mem_univ q, h⟩)
        rw [Finsupp.notMem_support_iff.1 hq]
        simp [applyMat_apply]
    choose u hu_eq hu_zero using hex_i
    let w : Fin k → (ι →₀ S) := fun t =>
      Finsupp.onFinset U (fun i => u i t) fun i hi => by
        by_contra hni
        exact hi (by rw [hu_zero i hni]; rfl)
    refine ⟨w, ?_⟩
    ext q i
    have hq := congrFun (hu_eq i) q
    simpa [applyMat_apply, w, Finsupp.finsetSum_apply] using hq
  · rintro ⟨w, rfl⟩
    exact applyMat_comp_eq_zero A B h0 (ι →₀ S) w

private theorem applyMat_exact_of_projective {k m n : ℕ}
    (A : Fin m → Fin k → S) (B : Fin n → Fin m → S)
    (hex : Function.Exact (applyMat A S) (applyMat B S))
    (P : Type 0) [AddCommGroup P] [Module S P] [Module.Projective S P] :
    Function.Exact (applyMat A P) (applyMat B P) := by
  have h0 : ∀ w : Fin k → S, applyMat B S (applyMat A S w) = 0 := fun w =>
    (hex _).2 ⟨w, rfl⟩
  obtain ⟨ι, hι⟩ := Module.projective_def'.1 (inferInstance : Module.Projective S P)
  let ρ : (P →₀ S) →ₗ[S] P := Finsupp.linearCombination S id
  intro v
  constructor
  · intro hv
    have hpush : applyMat B (P →₀ S) (fun q => ι (v q)) = 0 := by
      rw [← applyMat_natural B ι v, hv]
      funext p
      exact map_zero ι
    obtain ⟨w, hw⟩ := (applyMat_exact_finsupp A B hex P _).1 hpush
    refine ⟨fun t => ρ (w t), ?_⟩
    rw [← applyMat_natural A ρ w, hw]
    ext q
    exact LinearMap.congr_fun hι (v q)
  · rintro ⟨w, rfl⟩
    exact applyMat_comp_eq_zero A B h0 P w

/-- One-step diagram chase (connecting homomorphism): exactness at `(A_{k+1}, A_k)` for `B`
and at `(A_k, A_{k-1})` for `A` yields exactness at `(A_{k+1}, A_k)` for `C`. -/
private theorem applyMat_exact_step_of_shortExact {r0 r1 r2 r3 : ℕ}
    (A0 : Fin r0 → Fin r1 → S) (A1 : Fin r1 → Fin r2 → S) (A2 : Fin r2 → Fin r3 → S)
    (h01 : ∀ w : Fin r2 → S, applyMat A0 S (applyMat A1 S w) = 0)
    (h12 : ∀ w : Fin r3 → S, applyMat A1 S (applyMat A2 S w) = 0)
    {M₁ M₂ M₃ : Type 0} [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [Module S M₁] [Module S M₂] [Module S M₃]
    (i : M₁ →ₗ[S] M₂) (p : M₂ →ₗ[S] M₃)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hexM : Function.Exact i p)
    (hM₂ : Function.Exact (applyMat A2 M₂) (applyMat A1 M₂))
    (hM₁ : Function.Exact (applyMat A1 M₁) (applyMat A0 M₁)) :
    Function.Exact (applyMat A2 M₃) (applyMat A1 M₃) := by
  intro c
  constructor
  · intro hc
    have hlift : ∀ q : Fin r2, ∃ b : M₂, p b = c q := fun q => hp (c q)
    choose b hb using hlift
    have hpb : ∀ t : Fin r1, p (applyMat A1 M₂ b t) = 0 := fun t => by
      have := congrFun (applyMat_natural A1 p b) t
      rw [this]
      have hcb : (fun q => p (b q)) = c := funext hb
      rw [hcb, hc]
      rfl
    have ha_ex : ∀ t : Fin r1, ∃ a : M₁, i a = applyMat A1 M₂ b t := fun t =>
      (hexM _).1 (hpb t)
    choose a ha using ha_ex
    have ha0 : applyMat A0 M₁ a = 0 := by
      ext s
      apply hi
      simp only [Pi.zero_apply, map_zero]
      have h1 := congrFun (applyMat_natural A0 i a) s
      rw [h1]
      have h2 : (fun t => i (a t)) = applyMat A1 M₂ b := funext ha
      rw [h2, applyMat_comp_eq_zero A1 A0 h01 M₂ b]
      rfl
    obtain ⟨a', ha'⟩ := (hM₁ a).1 ha0
    let b1 : Fin r2 → M₂ := b - fun q => i (a' q)
    have hb1 : applyMat A1 M₂ b1 = 0 := by
      change applyMat A1 M₂ (b - fun q => i (a' q)) = 0
      rw [map_sub, ← applyMat_natural A1 i a', ha']
      ext t
      show applyMat A1 M₂ b t - i (a t) = 0
      rw [ha t, sub_self]
    obtain ⟨b', hb'⟩ := (hM₂ b1).1 hb1
    refine ⟨fun u => p (b' u), ?_⟩
    rw [← applyMat_natural A2 p b', hb']
    ext q
    show p (b q - i (a' q)) = c q
    rw [map_sub, (hexM _).2 ⟨a' q, rfl⟩, sub_zero, hb q]
  · rintro ⟨c', rfl⟩
    exact applyMat_comp_eq_zero A2 A1 h12 M₃ c'

private theorem applyMat_exact_of_hasPD
    {r : ℕ → ℕ} (A : ∀ k : ℕ, Fin (r k) → Fin (r (k + 1)) → S)
    (hS_ex : ∀ k : ℕ, Function.Exact (applyMat (A (k + 1)) S) (applyMat (A k) S)) :
    ∀ (n : ℕ) (C : Type 0) [AddCommGroup C] [Module S C],
      HasProjectiveDimensionLE (ModuleCat.of S C) n →
      ∀ k : ℕ, n ≤ k →
        Function.Exact (applyMat (A (k + 1)) C) (applyMat (A k) C)
  | 0, C, _, _, hpd, k, _ => by
    have := projective_of_hasPD_zero hpd
    exact applyMat_exact_of_projective (A (k + 1)) (A k) (hS_ex k) C
  | n + 1, C, _, _, hpd, k, hk => by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hk' : n ≤ k' + n := Nat.le_add_left n k'
    let sc := (ModuleCat.of S C).projectiveShortComplex
    have hsc := (ModuleCat.of S C).shortExact_projectiveShortComplex
    have hP : Projective sc.X₂ := inferInstance
    have hP_mod : Module.Projective S sc.X₂ := (IsProjective.iff_projective sc.X₂).2 hP
    have hK_pd : HasProjectiveDimensionLE sc.X₁ n :=
      (hsc.hasProjectiveDimensionLT_X₃_iff n hP).1 hpd
    have hK_ex := applyMat_exact_of_hasPD A hS_ex n sc.X₁ hK_pd (k' + n) hk'
    have hP_ex := applyMat_exact_of_projective (A (k' + n + 1 + 1)) (A (k' + n + 1))
      (hS_ex (k' + n + 1)) sc.X₂
    have h01 : ∀ w, applyMat (A (k' + n)) S (applyMat (A (k' + n + 1)) S w) = 0 := fun w =>
      (hS_ex (k' + n) _).2 ⟨w, rfl⟩
    have h12 : ∀ w, applyMat (A (k' + n + 1)) S (applyMat (A (k' + n + 1 + 1)) S w) = 0 :=
      fun w => (hS_ex (k' + n + 1) _).2 ⟨w, rfl⟩
    exact applyMat_exact_step_of_shortExact
      (A (k' + n)) (A (k' + n + 1)) (A (k' + n + 1 + 1)) h01 h12
      sc.f.hom sc.g.hom hsc.moduleCat_injective_f hsc.moduleCat_surjective_g
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact sc).1 hsc.exact)
      hP_ex hK_ex

private theorem applyMat_eval_dualMat {m n : ℕ} (A : Fin n → Fin m → S)
    {C : Type 0} [AddCommGroup C] [Module S C]
    (h : (Fin m → S) →ₗ[S] C) :
    applyMat A C (fun q => h (Pi.single q 1)) =
      fun p => (h.comp (dualMat A)) (Pi.single p 1) := by
  ext p
  have hsingle : dualMat A (Pi.single p 1) = ∑ q : Fin m, A p q • Pi.single q (1 : S) := by
    ext q
    rw [Finset.sum_apply, Finset.sum_eq_single q]
    · simp only [dualMat, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, mul_one]
      rw [Finset.sum_eq_single p]
      · simp
      · intro p' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    · intro q' _ hne; simp [Pi.single_eq_of_ne hne.symm]
    · intro hq; exact absurd (Finset.mem_univ q) hq
  show ∑ q : Fin m, A p q • h (Pi.single q 1) = h (dualMat A (Pi.single p 1))
  rw [hsingle, map_sum]
  exact Finset.sum_congr rfl fun q _ => (map_smul h (A p q) (Pi.single q 1)).symm

private theorem dualMat_ker_le_range {k m n : ℕ}
    (A : Fin m → Fin k → S) (B : Fin n → Fin m → S)
    (hex : Function.Exact (applyMat A ((Fin m → S) ⧸ LinearMap.range (dualMat B)))
      (applyMat B ((Fin m → S) ⧸ LinearMap.range (dualMat B)))) :
    LinearMap.ker (dualMat A) ≤ LinearMap.range (dualMat B) := by
  let C := (Fin m → S) ⧸ LinearMap.range (dualMat B)
  let q : (Fin m → S) →ₗ[S] C := (LinearMap.range (dualMat B)).mkQ
  have hqB : q.comp (dualMat B) = 0 := by
    apply LinearMap.ext
    intro z
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨z, rfl⟩
  have hq0 : applyMat B C (fun j => q (Pi.single j 1)) = 0 := by
    rw [applyMat_eval_dualMat B q, hqB]
    rfl
  obtain ⟨w, hw⟩ := (hex _).1 hq0
  let h : (Fin k → S) →ₗ[S] C :=
    { toFun := fun v => ∑ t : Fin k, v t • w t
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [mul_smul, Finset.smul_sum] }
  have hw' : (fun t => h (Pi.single t 1)) = w := by
    ext t
    show ∑ t' : Fin k, (Pi.single t (1 : S) : Fin k → S) t' • w t' = w t
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ hne; simp [Pi.single_eq_of_ne hne]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  have hhA : h.comp (dualMat A) = q := by
    ext j
    have h1 := congrFun (applyMat_eval_dualMat A h) j
    rw [hw', hw] at h1
    exact h1.symm
  intro u hu
  have hqu : q u = 0 := by
    rw [← hhA]
    show h (dualMat A u) = 0
    rw [hu, map_zero]
  exact (Submodule.Quotient.mk_eq_zero _).1 hqu

private theorem op_hom_eq_dualMat {m n : ℕ}
    (φ : (Fin m → Sᵐᵒᵖ) →ₗ[Sᵐᵒᵖ] (Fin n → Sᵐᵒᵖ))
    (f : (Fin n → Sᵐᵒᵖ) →ₗ[Sᵐᵒᵖ] Sᵐᵒᵖ) (t : Fin m) :
    f (φ (Pi.single t 1)) =
      MulOpposite.op (dualMat (opMat φ) (fun p => MulOpposite.unop (f (Pi.single p 1))) t) := by
  have hφ : φ (Pi.single t 1) = ∑ p : Fin n, (φ (Pi.single t 1) p) • Pi.single p (1 : Sᵐᵒᵖ) := by
    ext p
    rw [Finset.sum_apply, Finset.sum_eq_single p]
    · simp
    · intro p' _ hne; simp [Pi.single_eq_of_ne hne.symm]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  conv_lhs => rw [hφ]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dualMat_apply, opMat, op_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MulOpposite.op_mul, MulOpposite.op_unop, MulOpposite.op_unop]

/-- General Theorem (H): if `Sᵐᵒᵖ` is left Noetherian and every left `S`-module has projective
dimension at most `d`, then `Sᵐᵒᵖ` has left self-injective dimension at most `d`. -/
theorem right_injDim_le_of_left_gldim_le {S : Type 0} [Ring S] [IsNoetherianRing Sᵐᵒᵖ] (d : ℕ)
    (hS : ∀ M : ModuleCat.{0} S, HasProjectiveDimensionLE M d) :
    HasInjectiveDimensionLE (ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ) d := by
  refine hasInjectiveDimensionLE_of_cyclic_ext d (ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ) fun J' => ?_
  obtain ⟨res⟩ := nonempty_fgFreeRes (R := Sᵐᵒᵖ) (Sᵐᵒᵖ ⧸ J')
  refine (res.subsingleton_ext_iff d Sᵐᵒᵖ).2 fun f hf => ?_
  let A : ∀ k : ℕ, Fin (res.r k) → Fin (res.r (k + 1)) → S := fun k => opMat (res.d k)
  have hS_ex : ∀ k : ℕ, Function.Exact (applyMat (A (k + 1)) S) (applyMat (A k) S) := fun k =>
    applyMat_exact_self (res.d (k + 1)) (res.d k) (res.exact_succ k)
  let C := (Fin (res.r (d + 1)) → S) ⧸ LinearMap.range (dualMat (A d))
  have hC_ex : Function.Exact (applyMat (A (d + 1)) C) (applyMat (A d) C) :=
    applyMat_exact_of_hasPD A hS_ex d C (hS (ModuleCat.of S C)) d le_rfl
  have hker : LinearMap.ker (dualMat (A (d + 1))) ≤ LinearMap.range (dualMat (A d)) :=
    dualMat_ker_le_range (A (d + 1)) (A d) hC_ex
  let u : Fin (res.r (d + 1)) → S := fun p => MulOpposite.unop (f (Pi.single p 1))
  have hu : u ∈ LinearMap.ker (dualMat (A (d + 1))) := by
    ext t
    apply MulOpposite.op_injective
    rw [← op_hom_eq_dualMat (res.d (d + 1)) f t]
    exact LinearMap.congr_fun hf (Pi.single t 1)
  obtain ⟨z, hz⟩ := hker hu
  let g : (Fin (res.r d) → Sᵐᵒᵖ) →ₗ[Sᵐᵒᵖ] Sᵐᵒᵖ :=
    { toFun := fun v => ∑ j : Fin (res.r d), v j * MulOpposite.op (z j)
      map_add' := fun v1 v2 => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [mul_assoc, Finset.mul_sum] }
  have hgz : (fun j => MulOpposite.unop (g (Pi.single j 1))) = z := by
    ext j
    show MulOpposite.unop (∑ j' : Fin (res.r d), Pi.single j (1 : Sᵐᵒᵖ) j' *
      MulOpposite.op (z j')) = z j
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  refine ⟨g, ?_⟩
  ext p
  show g (res.d d (Pi.single p 1)) = f (Pi.single p 1)
  rw [op_hom_eq_dualMat (res.d d) g p, hgz, hz]
  simp [u]

/-- Theorem (H): if `Sᵐᵒᵖ` is left Noetherian and `l.gldim S ≤ 2`, then
`injDim_{Sᵐᵒᵖ}(Sᵐᵒᵖ) ≤ 2`. -/
theorem right_injDim_le_two_of_left_gldim_le_two {S : Type 0} [Ring S] [IsNoetherianRing Sᵐᵒᵖ]
    (hS : ∀ M : ModuleCat.{0} S, HasProjectiveDimensionLE M 2) :
    HasInjectiveDimensionLE (ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ) 2 :=
  right_injDim_le_of_left_gldim_le 2 hS

end TheoremH

end OMA_Hom

end Part_homH

section Part_iface


open CategoryTheory Polynomial

namespace OMA_S

/-- Coefficient ring axioms. -/
structure Good {A : Type} [CommRing A] [Algebra ℂ A] (δ e : Derivation ℂ A A) (π : A) : Prop where
  irr : Irreducible π
  δπ : IsUnit (δ π)
  eπ : π ^ 2 ∣ e π
  comm : ∀ a, δ (e a) = e (δ a)
  ker : ∀ a, e a = 0 → ∃ c : ℂ, a = algebraMap ℂ A c
  res : ∀ a, π ∣ e a → ∃ c : ℂ, π ∣ a - algebraMap ℂ A c
  unit : ∃ a, IsUnit (e a)

structure Weyl {A : Type} [CommRing A] [Algebra ℂ A] (δ e : Derivation ℂ A A)
    (T : Type) [Ring T] [Algebra ℂ T] where
  ι : A →ₐ[ℂ] T
  d : T
  p : T
  d_ι : ∀ a, d * ι a = ι a * d + ι (δ a)
  p_ι : ∀ a, p * ι a = ι a * p + ι (e a)
  dp : d * p = p * d
  gen : ∀ U : Subring T, (∀ a, ι a ∈ U) → d ∈ U → p ∈ U → U = ⊤

variable {A : Type} [CommRing A] [Algebra ℂ A] {δ e : Derivation ℂ A A}
  {T : Type} [Ring T] [Algebra ℂ T]

/-- left normal form `∑ ι aᵢ * d ^ i` -/
noncomputable def Weyl.σ (W : Weyl δ e T) (f : A[X]) : T := f.sum fun i a => W.ι a * W.d ^ i

/-- right normal form `∑ d ^ i * ι aᵢ` -/
noncomputable def Weyl.ρ (W : Weyl δ e T) (f : A[X]) : T := f.sum fun i a => W.d ^ i * W.ι a

structure Weyl.NF (W : Weyl δ e T) : Prop where
  exL : ∀ t, ∃ (u : T) (f : A[X]), t = u * W.p + W.σ f
  uniqL : ∀ (u : T) (f : A[X]), u * W.p + W.σ f = 0 → u = 0 ∧ f = 0
  exR : ∀ t, ∃ (u : T) (f : A[X]), t = u * W.p + W.ρ f
  uniqR : ∀ (u : T) (f : A[X]), u * W.p + W.ρ f = 0 → u = 0 ∧ f = 0

/-- the idealizer of the left ideal `T p` -/
def idl {T : Type} [Ring T] (p : T) : Subring T where
  carrier := {s | ∃ u, p * s = u * p}
  mul_mem' := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u * v, by rw [← mul_assoc, hu, mul_assoc, hv, mul_assoc]⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u + v, by rw [mul_add, hu, hv, add_mul]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := by
    rintro a ⟨u, hu⟩
    exact ⟨-u, by rw [mul_neg, hu, neg_mul]⟩

end OMA_S

end Part_iface

section Part_ore


namespace OMA_Ore

noncomputable section

open CategoryTheory

/-! ### 1. Ring derivations -/

structure RingDeriv (R : Type*) [Ring R] where
  toFun : R → R
  map_add' : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul' : ∀ a b, toFun (a * b) = toFun a * b + a * toFun b

namespace RingDeriv

variable {R : Type*} [Ring R]

instance : FunLike (RingDeriv R) R R where
  coe δ := δ.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

lemma ext {δ₁ δ₂ : RingDeriv R} (h : ∀ a, δ₁ a = δ₂ a) : δ₁ = δ₂ :=
  DFunLike.ext _ _ h

@[simp]
lemma coe_mk (f : R → R) (hadd hmul) : (RingDeriv.mk f hadd hmul : R → R) = f := rfl

@[simp]
lemma map_add (δ : RingDeriv R) (a b : R) : δ (a + b) = δ a + δ b :=
  δ.map_add' a b

@[simp]
lemma map_mul (δ : RingDeriv R) (a b : R) : δ (a * b) = δ a * b + a * δ b :=
  δ.map_mul' a b

@[simp]
lemma map_zero (δ : RingDeriv R) : δ 0 = 0 := by
  have h : δ (0 + 0) = δ 0 + δ 0 := δ.map_add 0 0
  rw [add_zero] at h
  simpa using h

def toAddMonoidHom (δ : RingDeriv R) : R →+ R where
  toFun := δ
  map_zero' := δ.map_zero
  map_add' := δ.map_add

@[simp]
lemma toAddMonoidHom_apply (δ : RingDeriv R) (a : R) : δ.toAddMonoidHom a = δ a := rfl

@[simp]
lemma map_one (δ : RingDeriv R) : δ 1 = 0 := by
  have h : δ (1 * 1) = δ 1 * 1 + 1 * δ 1 := δ.map_mul 1 1
  simp only [mul_one, one_mul] at h
  simpa using h

@[simp]
lemma map_neg (δ : RingDeriv R) (a : R) : δ (-a) = -δ a :=
  δ.toAddMonoidHom.map_neg a

@[simp]
lemma map_sub (δ : RingDeriv R) (a b : R) : δ (a - b) = δ a - δ b :=
  δ.toAddMonoidHom.map_sub a b

lemma map_nsmul (δ : RingDeriv R) (n : ℕ) (a : R) : δ (n • a) = n • δ a :=
  _root_.map_nsmul δ.toAddMonoidHom n a

lemma map_zsmul (δ : RingDeriv R) (z : ℤ) (a : R) : δ (z • a) = z • δ a :=
  _root_.map_zsmul δ.toAddMonoidHom z a

lemma map_sum {ι : Type*} (δ : RingDeriv R) (s : Finset ι) (f : ι → R) :
    δ (∑ i ∈ s, f i) = ∑ i ∈ s, δ (f i) :=
  _root_.map_sum δ.toAddMonoidHom f s

lemma map_pow (δ : RingDeriv R) (a : R) (n : ℕ) :
    δ (a ^ n) = ∑ i ∈ Finset.range n, a ^ i * δ a * a ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, δ.map_mul, ih, Finset.sum_mul, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n := Finset.mem_range.mp hi
    have hsub : n - i = n - 1 - i + 1 := by omega
    rw [mul_assoc, hsub, pow_succ]

lemma map_pow_of_commute (δ : RingDeriv R) {a : R} (h : Commute a (δ a)) (n : ℕ) :
    δ (a ^ n) = n • (a ^ (n - 1) * δ a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, δ.map_mul, ih]
    cases n with
    | zero => simp
    | succ m =>
      have hstep : (a ^ m * δ a) * a = a ^ (m + 1) * δ a := by
        rw [mul_assoc, ← h.eq, ← mul_assoc, ← pow_succ]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul]
      rw [mul_assoc, hstep]
      push_cast
      noncomm_ring

@[simp]
lemma iterate_map_zero (δ : RingDeriv R) (n : ℕ) : δ^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, δ.map_zero]

lemma iterate_map_one (δ : RingDeriv R) {n : ℕ} (hn : n ≠ 0) : δ^[n] 1 = 0 := by
  cases n with
  | zero => contradiction
  | succ m =>
    rw [Function.iterate_succ_apply, δ.map_one, δ.iterate_map_zero]

lemma iterate_map_add (δ : RingDeriv R) (n : ℕ) (a b : R) :
    δ^[n] (a + b) = δ^[n] a + δ^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', ih, δ.map_add]

lemma iterate_map_neg (δ : RingDeriv R) (n : ℕ) (a : R) :
    δ^[n] (-a) = -(δ^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, δ.map_neg]

lemma iterate_map_sub (δ : RingDeriv R) (n : ℕ) (a b : R) :
    δ^[n] (a - b) = δ^[n] a - δ^[n] b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', ih, δ.map_sub]

lemma iterate_map_nsmul (δ : RingDeriv R) (n k : ℕ) (a : R) :
    δ^[n] (k • a) = k • (δ^[n] a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, δ.map_nsmul]

def zero : RingDeriv R where
  toFun _ := 0
  map_add' _ _ := by simp
  map_mul' _ _ := by simp

def neg (δ : RingDeriv R) : RingDeriv R where
  toFun a := -δ a
  map_add' a b := by simp; abel
  map_mul' a b := by simp; abel

def add (δ₁ δ₂ : RingDeriv R) : RingDeriv R where
  toFun a := δ₁ a + δ₂ a
  map_add' a b := by simp only [map_add]; abel
  map_mul' a b := by simp only [map_mul, add_mul, mul_add]; abel

def sub (δ₁ δ₂ : RingDeriv R) : RingDeriv R where
  toFun a := δ₁ a - δ₂ a
  map_add' a b := by simp only [map_add]; abel
  map_mul' a b := by simp only [map_mul, sub_mul, mul_sub]; abel

instance : Zero (RingDeriv R) := ⟨zero⟩
instance : Neg (RingDeriv R) := ⟨neg⟩
instance : Add (RingDeriv R) := ⟨add⟩
instance : Sub (RingDeriv R) := ⟨sub⟩

@[simp] lemma zero_apply (a : R) : (0 : RingDeriv R) a = 0 := rfl
@[simp] lemma neg_apply (δ : RingDeriv R) (a : R) : (-δ) a = -δ a := rfl
@[simp] lemma add_apply (δ₁ δ₂ : RingDeriv R) (a : R) : (δ₁ + δ₂) a = δ₁ a + δ₂ a := rfl
@[simp] lemma sub_apply (δ₁ δ₂ : RingDeriv R) (a : R) : (δ₁ - δ₂) a = δ₁ a - δ₂ a := rfl

def opNeg (δ : RingDeriv R) : RingDeriv Rᵐᵒᵖ where
  toFun x := MulOpposite.op (-δ (MulOpposite.unop x))
  map_add' x y := by
    simp only [MulOpposite.unop_add, map_add, neg_add, MulOpposite.op_add, add_comm]
  map_mul' x y := by
    induction x using MulOpposite.rec' with | h x =>
    induction y using MulOpposite.rec' with | h y =>
    simp only [← MulOpposite.op_mul, MulOpposite.unop_op, map_mul, neg_add, MulOpposite.op_add,
      mul_neg, neg_mul]
    exact add_comm _ _

@[simp]
lemma opNeg_apply (δ : RingDeriv R) (x : Rᵐᵒᵖ) :
    δ.opNeg x = MulOpposite.op (-δ (MulOpposite.unop x)) := rfl

end RingDeriv

/-! ### 2. Differential Ore extension DiffOre R δ -/

structure DiffOre (R : Type*) [Ring R] (δ : RingDeriv R) where
  toFinsupp : ℕ →₀ R

namespace DiffOre

section AddGroup

variable {R : Type*} [Ring R] {δ : RingDeriv R}

lemma ext {p q : DiffOre R δ} (h : p.toFinsupp = q.toFinsupp) : p = q := by
  cases p; cases q; congr

lemma ext_iff {p q : DiffOre R δ} : p = q ↔ p.toFinsupp = q.toFinsupp :=
  ⟨fun h => congrArg toFinsupp h, ext⟩

def coeff (p : DiffOre R δ) (n : ℕ) : R := p.toFinsupp n

lemma coeff_ext {p q : DiffOre R δ} (h : ∀ n, p.coeff n = q.coeff n) : p = q :=
  ext (Finsupp.ext h)

def monomial (n : ℕ) (a : R) : DiffOre R δ := ⟨Finsupp.single n a⟩

@[simp]
lemma monomial_toFinsupp (n : ℕ) (a : R) :
    (monomial (δ := δ) n a).toFinsupp = Finsupp.single n a := rfl

lemma coeff_monomial (n : ℕ) (a : R) (k : ℕ) :
    (monomial (δ := δ) n a).coeff k = if n = k then a else 0 :=
  Finsupp.single_apply

@[simp]
lemma coeff_monomial_same (n : ℕ) (a : R) :
    (monomial (δ := δ) n a).coeff n = a :=
  Finsupp.single_eq_same

instance : Zero (DiffOre R δ) := ⟨⟨0⟩⟩
instance : Add (DiffOre R δ) := ⟨fun p q => ⟨p.toFinsupp + q.toFinsupp⟩⟩
instance : Neg (DiffOre R δ) := ⟨fun p => ⟨-p.toFinsupp⟩⟩
instance : Sub (DiffOre R δ) := ⟨fun p q => ⟨p.toFinsupp - q.toFinsupp⟩⟩

@[simp] lemma zero_toFinsupp : (0 : DiffOre R δ).toFinsupp = 0 := rfl
@[simp] lemma add_toFinsupp (p q : DiffOre R δ) : (p + q).toFinsupp = p.toFinsupp + q.toFinsupp := rfl
@[simp] lemma neg_toFinsupp (p : DiffOre R δ) : (-p).toFinsupp = -p.toFinsupp := rfl
@[simp] lemma sub_toFinsupp (p q : DiffOre R δ) : (p - q).toFinsupp = p.toFinsupp - q.toFinsupp := rfl

instance : AddCommGroup (DiffOre R δ) where
  add_assoc p q r := ext (add_assoc p.toFinsupp q.toFinsupp r.toFinsupp)
  zero_add p := ext (zero_add p.toFinsupp)
  add_zero p := ext (add_zero p.toFinsupp)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel p := ext (neg_add_cancel p.toFinsupp)
  add_comm p q := ext (add_comm p.toFinsupp q.toFinsupp)
  sub_eq_add_neg p q := ext (sub_eq_add_neg p.toFinsupp q.toFinsupp)

def toFinsuppAddEquiv : DiffOre R δ ≃+ (ℕ →₀ R) where
  toFun := toFinsupp
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp]
lemma nsmul_toFinsupp (n : ℕ) (p : DiffOre R δ) : (n • p).toFinsupp = n • p.toFinsupp :=
  map_nsmul (toFinsuppAddEquiv (δ := δ)) n p

@[simp]
lemma zsmul_toFinsupp (z : ℤ) (p : DiffOre R δ) : (z • p).toFinsupp = z • p.toFinsupp :=
  map_zsmul (toFinsuppAddEquiv (δ := δ)) z p

@[simp] lemma coeff_zero (n : ℕ) : (0 : DiffOre R δ).coeff n = 0 := rfl
@[simp] lemma coeff_add (p q : DiffOre R δ) (n : ℕ) : (p + q).coeff n = p.coeff n + q.coeff n := rfl
@[simp] lemma coeff_neg (p : DiffOre R δ) (n : ℕ) : (-p).coeff n = -p.coeff n := rfl
@[simp] lemma coeff_sub (p q : DiffOre R δ) (n : ℕ) : (p - q).coeff n = p.coeff n - q.coeff n := rfl
@[simp] lemma coeff_nsmul (k : ℕ) (p : DiffOre R δ) (n : ℕ) : (k • p).coeff n = k • p.coeff n := by
  simp [coeff]
@[simp] lemma coeff_zsmul (z : ℤ) (p : DiffOre R δ) (n : ℕ) : (z • p).coeff n = z • p.coeff n := by
  simp [coeff]

lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → DiffOre R δ) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  have h : (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp :=
    map_sum (toFinsuppAddEquiv (δ := δ)) f s
  simp only [coeff, h, Finsupp.finsetSum_apply]

@[simp]
lemma monomial_zero (n : ℕ) : monomial (δ := δ) n (0 : R) = 0 :=
  ext (Finsupp.single_zero n)

lemma monomial_add (n : ℕ) (a b : R) :
    monomial (δ := δ) n (a + b) = monomial n a + monomial n b :=
  ext (Finsupp.single_add n a b)

lemma sum_monomial (p : DiffOre R δ) :
    p = ∑ n ∈ p.toFinsupp.support, monomial n (p.coeff n) := by
  apply ext
  change p.toFinsupp = toFinsuppAddEquiv (∑ n ∈ p.toFinsupp.support, monomial n (p.coeff n))
  rw [map_sum]
  exact (Finsupp.sum_single p.toFinsupp).symm

end AddGroup

/-! ### Generic Leibniz commutation formula for powers -/

section Commutation

private lemma pow_mul_hom_eq {R E : Type*} [Ring R] [Ring E] (δ : RingDeriv R)
    (f : R →+* E) (t : E) (ht : ∀ a, t * f a = f a * t + f (δ a)) (i : ℕ) (b : R) :
    t ^ i * f b = ∑ k ∈ Finset.range (i + 1), f ((Nat.choose i k : ℕ) • (δ^[i - k] b)) * t ^ k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have hsplit :
        ∑ k ∈ Finset.range (i + 1),
          t * (f ((Nat.choose i k : ℕ) • (δ^[i - k] b)) * t ^ k) =
        (∑ k ∈ Finset.range (i + 1),
          f ((Nat.choose i k : ℕ) • (δ^[i - k] b)) * t ^ (k + 1)) +
        (∑ k ∈ Finset.range (i + 1),
          f ((Nat.choose i k : ℕ) • (δ^[i + 1 - k] b)) * t ^ k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [← mul_assoc, ht, add_mul, mul_assoc, ← pow_succ', δ.map_nsmul]
      have hsub : i + 1 - k = (i - k) + 1 := by omega
      rw [hsub, Function.iterate_succ_apply']
    rw [hsplit]
    have h1 :
        ∑ k ∈ Finset.range (i + 1),
          f ((Nat.choose i k : ℕ) • (δ^[i - k] b)) * t ^ (k + 1) =
        (∑ k ∈ Finset.range i,
          f ((Nat.choose i k : ℕ) • (δ^[i - k] b)) * t ^ (k + 1)) +
        f ((Nat.choose i i : ℕ) • (δ^[i - i] b)) * t ^ (i + 1) :=
      Finset.sum_range_succ _ i
    have h2 :
        ∑ k ∈ Finset.range (i + 1),
          f ((Nat.choose i k : ℕ) • (δ^[i + 1 - k] b)) * t ^ k =
        (∑ k ∈ Finset.range i,
          f ((Nat.choose i (k + 1) : ℕ) • (δ^[i + 1 - (k + 1)] b)) * t ^ (k + 1)) +
        f ((Nat.choose i 0 : ℕ) • (δ^[i + 1 - 0] b)) * t ^ 0 :=
      Finset.sum_range_succ' _ i
    have hrhs :
        ∑ k ∈ Finset.range (i + 2),
          f ((Nat.choose (i + 1) k : ℕ) • (δ^[i + 1 - k] b)) * t ^ k =
        (∑ k ∈ Finset.range i,
          f ((Nat.choose (i + 1) (k + 1) : ℕ) • (δ^[i + 1 - (k + 1)] b)) * t ^ (k + 1)) +
        f ((Nat.choose (i + 1) 0 : ℕ) • (δ^[i + 1 - 0] b)) * t ^ 0 +
        f ((Nat.choose (i + 1) (i + 1) : ℕ) • (δ^[i + 1 - (i + 1)] b)) * t ^ (i + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
    rw [h1, h2, hrhs]
    have hmid :
        (∑ k ∈ Finset.range i,
          f ((Nat.choose i k : ℕ) • (δ^[i - k] b)) * t ^ (k + 1)) +
        (∑ k ∈ Finset.range i,
          f ((Nat.choose i (k + 1) : ℕ) • (δ^[i + 1 - (k + 1)] b)) * t ^ (k + 1)) =
        ∑ k ∈ Finset.range i,
          f ((Nat.choose (i + 1) (k + 1) : ℕ) • (δ^[i + 1 - (k + 1)] b)) * t ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Nat.add_sub_add_right, ← add_mul, ← map_add, ← add_nsmul, Nat.choose_succ_succ]
    simp only [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right, Nat.sub_zero]
    rw [← hmid]
    abel

end Commutation

/-! ### Faithful endomorphism representation and Ring instance -/

section RingStruct

variable {R : Type*} [Ring R] {δ : RingDeriv R}

private def opL (r : R) : AddMonoid.End (ℕ →₀ R) where
  toFun f := f.mapRange (r * ·) (mul_zero r)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp [mul_add]

private lemma opL_apply (r : R) (f : ℕ →₀ R) (n : ℕ) : (opL r f) n = r * f n := rfl

private lemma end_mul_apply (φ ψ : AddMonoid.End (ℕ →₀ R)) (f : ℕ →₀ R) :
    (φ * ψ) f = φ (ψ f) := rfl

private lemma end_add_apply (φ ψ : AddMonoid.End (ℕ →₀ R)) (f : ℕ →₀ R) :
    (φ + ψ) f = φ f + ψ f := rfl

private lemma end_zero_apply (f : ℕ →₀ R) : (0 : AddMonoid.End (ℕ →₀ R)) f = 0 := rfl

private lemma end_one_apply (f : ℕ →₀ R) : (1 : AddMonoid.End (ℕ →₀ R)) f = f := rfl

private lemma end_sum_apply {ι : Type*} (s : Finset ι) (φ : ι → AddMonoid.End (ℕ →₀ R))
    (f : ℕ →₀ R) : (∑ i ∈ s, φ i) f = ∑ i ∈ s, φ i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [end_zero_apply]
  | insert a s ha ih => rw [Finset.sum_insert ha, end_add_apply, ih, Finset.sum_insert ha]

private def opLHom (R : Type*) [Ring R] : R →+* AddMonoid.End (ℕ →₀ R) where
  toFun := opL
  map_one' := by
    ext f n
    rw [opL_apply, end_one_apply, one_mul]
  map_mul' r s := by
    ext f n
    rw [opL_apply, end_mul_apply, opL_apply, opL_apply, mul_assoc]
  map_zero' := by
    ext f n
    rw [opL_apply, end_zero_apply, Finsupp.zero_apply, zero_mul]
  map_add' r s := by
    ext f n
    rw [opL_apply, end_add_apply, Finsupp.add_apply, opL_apply, opL_apply, add_mul]

private lemma opLHom_apply (r : R) (f : ℕ →₀ R) (n : ℕ) : (opLHom R r f) n = r * f n := rfl

private def opT (δ : RingDeriv R) : AddMonoid.End (ℕ →₀ R) where
  toFun f := f.mapRange δ δ.map_zero + f.embDomain ⟨Nat.succ, Nat.succ_injective⟩
  map_zero' := by ext n; simp
  map_add' f g := by
    ext n
    cases n with
    | zero => simp [Finsupp.embDomain_of_notMem_range]
    | succ n =>
      have hsucc : ∀ h : ℕ →₀ R,
          (h.embDomain ⟨Nat.succ, Nat.succ_injective⟩) (n + 1) = h n := fun h =>
        Finsupp.embDomain_apply_self ⟨Nat.succ, Nat.succ_injective⟩ h n
      simp only [Finsupp.add_apply, Finsupp.mapRange_apply, hsucc, δ.map_add]
      abel

private lemma opT_apply_zero (δ : RingDeriv R) (f : ℕ →₀ R) :
    (opT δ f) 0 = δ (f 0) := by
  change (f.mapRange δ δ.map_zero + f.embDomain ⟨Nat.succ, Nat.succ_injective⟩) 0 = δ (f 0)
  rw [Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.embDomain_of_notMem_range]
  · simp
  · simp

private lemma opT_apply_succ (δ : RingDeriv R) (f : ℕ →₀ R) (n : ℕ) :
    (opT δ f) (n + 1) = δ (f (n + 1)) + f n := by
  change (f.mapRange δ δ.map_zero + f.embDomain ⟨Nat.succ, Nat.succ_injective⟩) (n + 1) = _
  rw [Finsupp.add_apply, Finsupp.mapRange_apply]
  congr 1
  exact Finsupp.embDomain_apply_self ⟨Nat.succ, Nat.succ_injective⟩ f n

private lemma opT_mul_opL (δ : RingDeriv R) (r : R) :
    opT δ * opLHom R r = opLHom R r * opT δ + opLHom R (δ r) := by
  ext f n
  cases n with
  | zero =>
    rw [end_mul_apply, end_add_apply, Finsupp.add_apply, end_mul_apply,
      opT_apply_zero, opLHom_apply, opLHom_apply, opT_apply_zero, opLHom_apply, δ.map_mul, add_comm]
  | succ n =>
    rw [end_mul_apply, end_add_apply, Finsupp.add_apply, end_mul_apply,
      opT_apply_succ, opLHom_apply, opLHom_apply, opLHom_apply, opT_apply_succ, opLHom_apply,
      δ.map_mul, mul_add]
    abel

private lemma opT_pow_single_zero_one (δ : RingDeriv R) (n : ℕ) :
    ((opT δ) ^ n) (Finsupp.single 0 (1 : R)) = Finsupp.single n 1 := by
  induction n with
  | zero =>
    rw [pow_zero, end_one_apply]
  | succ n ih =>
    rw [pow_succ', end_mul_apply, ih]
    ext k
    cases k with
    | zero =>
      rw [opT_apply_zero, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> first | omega | simp_all
    | succ k =>
      rw [opT_apply_succ, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
      simp only [Nat.add_right_cancel_iff]
      split_ifs <;> simp_all

private def repr (p : DiffOre R δ) : AddMonoid.End (ℕ →₀ R) :=
  p.toFinsupp.sum fun i a => opLHom R a * (opT δ) ^ i

private lemma repr_zero : repr (0 : DiffOre R δ) = 0 := by
  simp [repr]

private lemma repr_add (p q : DiffOre R δ) : repr (p + q) = repr p + repr q := by
  simp only [repr, add_toFinsupp]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

private lemma repr_monomial (n : ℕ) (a : R) :
    repr (monomial (δ := δ) n a) = opLHom R a * (opT δ) ^ n := by
  simp [repr, Finsupp.sum_single_index]

private lemma repr_sum {ι : Type*} (s : Finset ι) (f : ι → DiffOre R δ) :
    repr (∑ i ∈ s, f i) = ∑ i ∈ s, repr (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [repr_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, repr_add, ih, Finset.sum_insert ha]

private lemma repr_apply_single_zero_one (p : DiffOre R δ) :
    repr p (Finsupp.single 0 1) = p.toFinsupp := by
  conv_lhs => rw [p.sum_monomial]
  rw [repr_sum, end_sum_apply]
  have hterm : ∀ n ∈ p.toFinsupp.support,
      repr (monomial (δ := δ) n (p.coeff n)) (Finsupp.single 0 1) =
        Finsupp.single n (p.coeff n) := by
    intro n _
    rw [repr_monomial, end_mul_apply, opT_pow_single_zero_one]
    ext k
    rw [opLHom_apply, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  exact Finsupp.sum_single p.toFinsupp

private lemma repr_injective : Function.Injective (repr (R := R) (δ := δ)) := by
  intro p q h
  apply ext
  rw [← repr_apply_single_zero_one p, ← repr_apply_single_zero_one q, h]

instance : One (DiffOre R δ) := ⟨monomial 0 1⟩
instance : Mul (DiffOre R δ) := ⟨fun p q => ⟨repr p q.toFinsupp⟩⟩

lemma one_def : (1 : DiffOre R δ) = monomial 0 1 := rfl
lemma mul_toFinsupp (p q : DiffOre R δ) : (p * q).toFinsupp = repr p q.toFinsupp := rfl

private lemma repr_one : repr (1 : DiffOre R δ) = 1 := by
  rw [one_def, repr_monomial]
  simp

private lemma monomial_mul_monomial_aux (i j : ℕ) (a b : R) :
    monomial (δ := δ) i a * monomial j b =
      ∑ k ∈ Finset.range (i + 1),
        monomial (k + j) (a * ((Nat.choose i k : ℕ) • (δ^[i - k] b))) := by
  have hcomp :
      repr (monomial (δ := δ) i a) * repr (monomial (δ := δ) j b) =
        repr (∑ k ∈ Finset.range (i + 1),
          monomial (δ := δ) (k + j) (a * ((Nat.choose i k : ℕ) • (δ^[i - k] b)))) := by
    rw [repr_monomial, repr_monomial, repr_sum]
    rw [mul_assoc, ← mul_assoc ((opT δ) ^ i), pow_mul_hom_eq δ (opLHom R) (opT δ) (opT_mul_opL δ)]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [repr_monomial, map_mul, pow_add]
    simp only [mul_assoc]
  apply ext
  rw [mul_toFinsupp]
  have h1 : (monomial (δ := δ) j b).toFinsupp =
      repr (monomial (δ := δ) j b) (Finsupp.single 0 1) :=
    (repr_apply_single_zero_one _).symm
  rw [h1, ← end_mul_apply, hcomp, repr_apply_single_zero_one]

private lemma repr_mul_monomial (i j : ℕ) (a b : R) :
    repr (monomial (δ := δ) i a * monomial j b) =
      repr (monomial (δ := δ) i a) * repr (monomial (δ := δ) j b) := by
  rw [monomial_mul_monomial_aux, repr_sum, repr_monomial, repr_monomial]
  rw [mul_assoc, ← mul_assoc ((opT δ) ^ i), pow_mul_hom_eq δ (opLHom R) (opT δ) (opT_mul_opL δ)]
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [repr_monomial, map_mul, pow_add]
  simp only [mul_assoc]

private lemma add_mul_aux (p₁ p₂ q : DiffOre R δ) : (p₁ + p₂) * q = p₁ * q + p₂ * q := by
  apply ext
  rw [mul_toFinsupp, add_toFinsupp, repr_add, end_add_apply, mul_toFinsupp, mul_toFinsupp]

private lemma mul_add_aux (p q₁ q₂ : DiffOre R δ) : p * (q₁ + q₂) = p * q₁ + p * q₂ := by
  apply ext
  simp only [mul_toFinsupp, add_toFinsupp, map_add]

private lemma zero_mul_aux (q : DiffOre R δ) : (0 : DiffOre R δ) * q = 0 := by
  apply ext
  rw [mul_toFinsupp, repr_zero, end_zero_apply, zero_toFinsupp]

private lemma mul_zero_aux (p : DiffOre R δ) : p * (0 : DiffOre R δ) = 0 := by
  apply ext
  simp [mul_toFinsupp]

private lemma sum_mul_aux {ι : Type*} (s : Finset ι) (f : ι → DiffOre R δ) (q : DiffOre R δ) :
    (∑ i ∈ s, f i) * q = ∑ i ∈ s, f i * q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_mul_aux]
  | insert a s ha ih => rw [Finset.sum_insert ha, add_mul_aux, ih, Finset.sum_insert ha]

private lemma mul_sum_aux {ι : Type*} (p : DiffOre R δ) (s : Finset ι) (f : ι → DiffOre R δ) :
    p * (∑ i ∈ s, f i) = ∑ i ∈ s, p * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mul_zero_aux]
  | insert a s ha ih => rw [Finset.sum_insert ha, mul_add_aux, ih, Finset.sum_insert ha]

private lemma repr_mul (p q : DiffOre R δ) : repr (p * q) = repr p * repr q := by
  conv_lhs => rw [p.sum_monomial, q.sum_monomial]
  conv_rhs => rw [p.sum_monomial, q.sum_monomial]
  rw [sum_mul_aux, repr_sum, repr_sum, repr_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_sum_aux, repr_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact repr_mul_monomial i j (p.coeff i) (q.coeff j)

instance : Ring (DiffOre R δ) where
  mul_assoc p q r := repr_injective (by simp only [repr_mul, mul_assoc])
  one_mul p := repr_injective (by simp only [repr_mul, repr_one, one_mul])
  mul_one p := repr_injective (by simp only [repr_mul, repr_one, mul_one])
  left_distrib := mul_add_aux
  right_distrib := add_mul_aux
  zero_mul := zero_mul_aux
  mul_zero := mul_zero_aux

lemma monomial_mul_monomial (i j : ℕ) (a b : R) :
    monomial (δ := δ) i a * monomial j b =
      ∑ k ∈ Finset.range (i + 1),
        monomial (k + j) (a * ((Nat.choose i k : ℕ) • (δ^[i - k] b))) :=
  monomial_mul_monomial_aux i j a b

/-! ### Basic elements C and X, commutation relations, and coefficients -/

def C : R →+* DiffOre R δ where
  toFun a := monomial 0 a
  map_one' := rfl
  map_mul' a b := by
    rw [monomial_mul_monomial]
    simp
  map_zero' := monomial_zero 0
  map_add' a b := monomial_add 0 a b

def X : DiffOre R δ := monomial 1 1

lemma C_apply (a : R) : C (δ := δ) a = monomial 0 a := rfl

lemma C_injective : Function.Injective (C (R := R) (δ := δ)) := by
  intro a b h
  have := congrArg (fun p : DiffOre R δ => p.coeff 0) h
  simpa [C_apply] using this

@[simp]
lemma coeff_C_zero (a : R) : (C (δ := δ) a).coeff 0 = a :=
  coeff_monomial_same 0 a

lemma coeff_C (a : R) (n : ℕ) : (C (δ := δ) a).coeff n = if n = 0 then a else 0 := by
  rw [C_apply, coeff_monomial]
  simp [eq_comm]

lemma coeff_X (n : ℕ) : (X (δ := δ)).coeff n = if n = 1 then 1 else 0 := by
  rw [X, coeff_monomial]
  simp [eq_comm]

@[simp]
lemma coeff_X_one : (X (δ := δ)).coeff 1 = 1 := coeff_monomial_same 1 1

@[simp]
lemma coeff_X_zero : (X (δ := δ)).coeff 0 = 0 := by simp [coeff_X]

private lemma repr_C (a : R) : repr (C (δ := δ) a) = opLHom R a := by
  rw [C_apply, repr_monomial]
  simp

private lemma repr_X : repr (X (δ := δ)) = opT δ := by
  rw [X, repr_monomial]
  simp

lemma X_mul_C (a : R) : (X : DiffOre R δ) * C a = C a * X + C (δ a) := by
  apply repr_injective
  simp only [repr_mul, repr_add, repr_X, repr_C]
  exact opT_mul_opL δ a

lemma C_mul_X (a : R) : C a * (X : DiffOre R δ) = X * C a - C (δ a) := by
  rw [X_mul_C]
  abel

lemma X_pow_eq (n : ℕ) : (X : DiffOre R δ) ^ n = monomial n 1 := by
  apply repr_injective
  have hrpow : ∀ m, repr ((X : DiffOre R δ) ^ m) = (opT δ) ^ m := by
    intro m
    induction m with
    | zero => simp [repr_one]
    | succ m ih => rw [pow_succ, repr_mul, ih, repr_X, pow_succ]
  rw [hrpow, repr_monomial]
  simp

lemma monomial_eq (n : ℕ) (a : R) : monomial (δ := δ) n a = C a * X ^ n := by
  apply repr_injective
  rw [repr_monomial, repr_mul, repr_C, X_pow_eq, repr_monomial]
  simp

lemma sum_C_mul_X_pow (p : DiffOre R δ) :
    p = ∑ n ∈ p.toFinsupp.support, C (p.coeff n) * X ^ n := by
  conv_lhs => rw [p.sum_monomial]
  refine Finset.sum_congr rfl fun n _ => monomial_eq n (p.coeff n)

@[simp]
lemma coeff_C_mul (a : R) (p : DiffOre R δ) (n : ℕ) :
    (C a * p).coeff n = a * p.coeff n := by
  change (repr (C a) p.toFinsupp) n = a * p.toFinsupp n
  rw [repr_C, opLHom_apply]

lemma monomial_mul_X (n : ℕ) (a : R) : monomial (δ := δ) n a * X = monomial (n + 1) a := by
  rw [monomial_eq, monomial_eq, mul_assoc, ← pow_succ]

@[simp]
lemma coeff_mul_X_zero (p : DiffOre R δ) : (p * X).coeff 0 = 0 := by
  rw [p.sum_monomial, Finset.sum_mul, coeff_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [monomial_mul_X, coeff_monomial]
  simp

@[simp]
lemma coeff_mul_X_succ (p : DiffOre R δ) (n : ℕ) : (p * X).coeff (n + 1) = p.coeff n := by
  conv_lhs => rw [p.sum_monomial]
  rw [Finset.sum_mul, coeff_sum]
  have hterm : ∀ k ∈ p.toFinsupp.support,
      (monomial (δ := δ) k (p.coeff k) * X).coeff (n + 1) = if k = n then p.coeff k else 0 := by
    intro k _
    rw [monomial_mul_X, coeff_monomial]
    simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hn : n ∈ p.toFinsupp.support
  · rw [Finset.sum_ite_eq' _ _ (fun k => p.coeff k)]
    simp [hn]
  · rw [Finset.sum_ite_eq' _ _ (fun k => p.coeff k)]
    simp only [hn, ↓reduceIte]
    exact (Finsupp.notMem_support_iff.mp hn).symm

@[simp]
lemma coeff_X_mul_zero (p : DiffOre R δ) : (X * p).coeff 0 = δ (p.coeff 0) := by
  change (repr X p.toFinsupp) 0 = δ (p.toFinsupp 0)
  rw [repr_X, opT_apply_zero]

@[simp]
lemma coeff_X_mul_succ (p : DiffOre R δ) (n : ℕ) :
    (X * p).coeff (n + 1) = p.coeff n + δ (p.coeff (n + 1)) := by
  change (repr X p.toFinsupp) (n + 1) = p.toFinsupp n + δ (p.toFinsupp (n + 1))
  rw [repr_X, opT_apply_succ, add_comm]

/-! ### Degree and leading coefficient -/

def natDegree (p : DiffOre R δ) : ℕ := p.toFinsupp.support.sup id

def leadingCoeff (p : DiffOre R δ) : R := p.coeff p.natDegree

@[simp]
lemma natDegree_zero : (0 : DiffOre R δ).natDegree = 0 := by
  simp [natDegree]

@[simp]
lemma leadingCoeff_zero : (0 : DiffOre R δ).leadingCoeff = 0 := rfl

lemma le_natDegree_of_ne_zero {p : DiffOre R δ} {n : ℕ} (h : p.coeff n ≠ 0) :
    n ≤ p.natDegree :=
  Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr h)

lemma coeff_eq_zero_of_natDegree_lt {p : DiffOre R δ} {n : ℕ} (h : p.natDegree < n) :
    p.coeff n = 0 := by
  by_contra hc
  exact absurd (le_natDegree_of_ne_zero hc) (not_le.mpr h)

lemma natDegree_le_iff_coeff_eq_zero {p : DiffOre R δ} {n : ℕ} :
    p.natDegree ≤ n ↔ ∀ k, n < k → p.coeff k = 0 := by
  constructor
  · intro h k hk
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h hk)
  · intro h
    rw [natDegree, Finset.sup_le_iff]
    intro k hk
    by_contra hlt
    exact Finsupp.mem_support_iff.mp hk (h k (lt_of_not_ge hlt))

@[simp]
lemma leadingCoeff_eq_zero {p : DiffOre R δ} : p.leadingCoeff = 0 ↔ p = 0 := by
  constructor
  · intro h
    apply coeff_ext
    intro k
    rcases lt_trichotomy k p.natDegree with hlt | rfl | hgt
    · by_contra hne
      have hne0 : p.toFinsupp.support.Nonempty := ⟨k, Finsupp.mem_support_iff.mpr hne⟩
      obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup p.toFinsupp.support hne0 id
      have hm_eq : m = p.natDegree := hsup.symm
      rw [leadingCoeff, ← hm_eq] at h
      exact Finsupp.mem_support_iff.mp hm h
    · exact h
    · exact coeff_eq_zero_of_natDegree_lt hgt
  · rintro rfl
    rfl

lemma leadingCoeff_ne_zero {p : DiffOre R δ} : p.leadingCoeff ≠ 0 ↔ p ≠ 0 :=
  not_congr leadingCoeff_eq_zero

lemma natDegree_monomial_le (n : ℕ) (a : R) : (monomial (δ := δ) n a).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_monomial]
  simp [Nat.ne_of_lt hk]

lemma natDegree_monomial_eq (n : ℕ) {a : R} (ha : a ≠ 0) :
    (monomial (δ := δ) n a).natDegree = n :=
  le_antisymm (natDegree_monomial_le n a) (le_natDegree_of_ne_zero (by simpa using ha))

@[simp]
lemma natDegree_C (a : R) : (C (δ := δ) a).natDegree = 0 :=
  Nat.eq_zero_of_le_zero (natDegree_monomial_le 0 a)

lemma natDegree_X_le : (X (δ := δ)).natDegree ≤ 1 :=
  natDegree_monomial_le 1 1

lemma natDegree_add_le (p q : DiffOre R δ) :
    (p + q).natDegree ≤ max p.natDegree q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_add, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_left _ _) hk),
    coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (le_max_right _ _) hk), add_zero]

@[simp]
lemma natDegree_neg (p : DiffOre R δ) : (-p).natDegree = p.natDegree := by
  apply le_antisymm <;> rw [natDegree_le_iff_coeff_eq_zero] <;> intro k hk
  · rw [coeff_neg, coeff_eq_zero_of_natDegree_lt hk, neg_zero]
  · have h := coeff_eq_zero_of_natDegree_lt hk
    rw [coeff_neg, neg_eq_zero] at h
    exact h

lemma natDegree_sub_le (p q : DiffOre R δ) :
    (p - q).natDegree ≤ max p.natDegree q.natDegree := by
  rw [sub_eq_add_neg, ← natDegree_neg q]
  exact natDegree_add_le p (-q)

lemma natDegree_sum_le {ι : Type*} (s : Finset ι) (f : ι → DiffOre R δ) (d : ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d) : (∑ i ∈ s, f i).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_sum]
  exact Finset.sum_eq_zero fun i hi => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h i hi) hk)

private lemma coeff_monomial_mul_monomial_of_gt (i j m : ℕ) (a b : R) (h : i + j < m) :
    (monomial (δ := δ) i a * monomial j b).coeff m = 0 := by
  rw [monomial_mul_monomial, coeff_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_monomial, if_neg (by omega)]

private lemma coeff_monomial_mul_monomial_add (i j : ℕ) (a b : R) :
    (monomial (δ := δ) i a * monomial j b).coeff (i + j) = a * b := by
  rw [monomial_mul_monomial, coeff_sum, Finset.sum_range_succ]
  have hzero :
      ∑ k ∈ Finset.range i,
        (monomial (δ := δ) (k + j) (a * ((Nat.choose i k : ℕ) • (δ^[i - k] b)))).coeff (i + j) =
        0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk' : k < i := Finset.mem_range.mp hk
    rw [coeff_monomial, if_neg (by omega)]
  rw [hzero, zero_add, coeff_monomial_same]
  simp

lemma natDegree_mul_le (p q : DiffOre R δ) :
    (p * q).natDegree ≤ p.natDegree + q.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  conv_lhs => rw [p.sum_monomial, q.sum_monomial]
  rw [Finset.sum_mul, coeff_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [Finset.mul_sum, coeff_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hi' : i ≤ p.natDegree := le_natDegree_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hj' : j ≤ q.natDegree := le_natDegree_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  exact coeff_monomial_mul_monomial_of_gt i j m _ _ (by omega)

lemma coeff_mul_of_natDegree_le {p q : DiffOre R δ} {d₁ d₂ : ℕ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) :
    (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  conv_lhs => rw [p.sum_monomial, q.sum_monomial]
  rw [Finset.sum_mul, coeff_sum]
  have hinner : ∀ i ∈ p.toFinsupp.support,
      (monomial (δ := δ) i (p.coeff i) *
        ∑ j ∈ q.toFinsupp.support, monomial j (q.coeff j)).coeff (d₁ + d₂) =
        if i = d₁ then p.coeff d₁ * q.coeff d₂ else 0 := by
    intro i hi
    have hi' : i ≤ d₁ := le_trans (le_natDegree_of_ne_zero (Finsupp.mem_support_iff.mp hi)) hp
    rw [Finset.mul_sum, coeff_sum]
    split_ifs with hid
    · subst hid
      have hterm : ∀ j ∈ q.toFinsupp.support,
          (monomial (δ := δ) i (p.coeff i) * monomial j (q.coeff j)).coeff (i + d₂) =
            if j = d₂ then p.coeff i * q.coeff d₂ else 0 := by
        intro j hj
        have hj' : j ≤ d₂ := le_trans (le_natDegree_of_ne_zero (Finsupp.mem_support_iff.mp hj)) hq
        split_ifs with hjd
        · subst hjd
          exact coeff_monomial_mul_monomial_add i j _ _
        · exact coeff_monomial_mul_monomial_of_gt i j (i + d₂) _ _ (by omega)
      rw [Finset.sum_congr rfl hterm]
      by_cases hd₂ : d₂ ∈ q.toFinsupp.support
      · simp [hd₂]
      · simp only [Finset.sum_ite_eq', hd₂, ↓reduceIte]
        have h0 : q.coeff d₂ = 0 := Finsupp.notMem_support_iff.mp hd₂
        simp [h0]
    · refine Finset.sum_eq_zero fun j hj => ?_
      have hj' : j ≤ d₂ := le_trans (le_natDegree_of_ne_zero (Finsupp.mem_support_iff.mp hj)) hq
      exact coeff_monomial_mul_monomial_of_gt i j (d₁ + d₂) _ _ (by omega)
  rw [Finset.sum_congr rfl hinner]
  by_cases hd₁ : d₁ ∈ p.toFinsupp.support
  · simp [hd₁]
  · simp only [Finset.sum_ite_eq', hd₁, ↓reduceIte]
    have h0 : p.coeff d₁ = 0 := Finsupp.notMem_support_iff.mp hd₁
    simp [h0]

lemma coeff_mul_add_eq (p q : DiffOre R δ) :
    (p * q).coeff (p.natDegree + q.natDegree) = p.leadingCoeff * q.leadingCoeff :=
  coeff_mul_of_natDegree_le le_rfl le_rfl

end RingStruct

/-! ### 3. Universal property lift -/

section Lift

variable {R : Type*} [Ring R] {δ : RingDeriv R}

def lift {S : Type*} [Ring S] (φ : R →+* S) (x : S)
    (hx : ∀ a, x * φ a = φ a * x + φ (δ a)) : DiffOre R δ →+* S where
  toFun p := p.toFinsupp.sum fun n a => φ a * x ^ n
  map_one' := by
    simp [one_def, Finsupp.sum_single_index]
  map_zero' := by simp
  map_add' p q := by
    simp only [add_toFinsupp]
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])
  map_mul' p q := by
    let F : DiffOre R δ →+ S :=
      { toFun := fun r => r.toFinsupp.sum fun n a => φ a * x ^ n
        map_zero' := by simp
        map_add' := fun r₁ r₂ =>
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul]) }
    change F (p * q) = F p * F q
    have hmono : ∀ i j a b,
        F (monomial (δ := δ) i a * monomial j b) =
          F (monomial (δ := δ) i a) * F (monomial (δ := δ) j b) := by
      intro i j a b
      rw [monomial_mul_monomial, map_sum]
      have hF : ∀ n r, F (monomial (δ := δ) n r) = φ r * x ^ n := fun n r => by
        change (Finsupp.single n r).sum (fun m a => φ a * x ^ m) = φ r * x ^ n
        exact Finsupp.sum_single_index (by simp)
      simp only [hF]
      rw [mul_assoc, ← mul_assoc (x ^ i), pow_mul_hom_eq δ φ x hx, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, pow_add]
      simp only [mul_assoc]
    conv_lhs => rw [p.sum_monomial, q.sum_monomial]
    conv_rhs => rw [p.sum_monomial, q.sum_monomial]
    rw [Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => hmono i j (p.coeff i) (q.coeff j)

@[simp]
lemma lift_monomial {S : Type*} [Ring S] (φ : R →+* S) (x : S)
    (hx : ∀ a, x * φ a = φ a * x + φ (δ a)) (n : ℕ) (a : R) :
    lift φ x hx (monomial n a) = φ a * x ^ n := by
  change (Finsupp.single n a).sum (fun m r => φ r * x ^ m) = φ a * x ^ n
  exact Finsupp.sum_single_index (by simp)

@[simp]
lemma lift_C {S : Type*} [Ring S] (φ : R →+* S) (x : S)
    (hx : ∀ a, x * φ a = φ a * x + φ (δ a)) (a : R) :
    lift φ x hx (C a) = φ a := by
  rw [C_apply, lift_monomial, pow_zero, mul_one]

@[simp]
lemma lift_X {S : Type*} [Ring S] (φ : R →+* S) (x : S)
    (hx : ∀ a, x * φ a = φ a * x + φ (δ a)) :
    lift φ x hx X = x := by
  rw [X, lift_monomial, map_one, pow_one, one_mul]

lemma ringHom_ext {S : Type*} [Ring S] {f g : DiffOre R δ →+* S}
    (hC : ∀ a, f (C a) = g (C a)) (hX : f X = g X) : f = g := by
  ext p
  rw [p.sum_C_mul_X_pow, map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, hC, hX]

end Lift

/-! ### 4. Extending a commuting derivation to DiffOre -/

section ExtendDeriv

variable {R : Type*} [Ring R]

private lemma iterate_comm {δ₁ δ₂ : RingDeriv R} (hcomm : ∀ a, δ₁ (δ₂ a) = δ₂ (δ₁ a))
    (m : ℕ) (a : R) : δ₂ (δ₁^[m] a) = δ₁^[m] (δ₂ a) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hcomm, ih]

def extendDeriv (δ₁ δ₂ : RingDeriv R) (hcomm : ∀ a, δ₁ (δ₂ a) = δ₂ (δ₁ a)) :
    RingDeriv (DiffOre R δ₁) where
  toFun p := ⟨p.toFinsupp.mapRange δ₂ δ₂.map_zero⟩
  map_add' p q := by
    apply ext
    ext n
    simp
  map_mul' p q := by
    let D : DiffOre R δ₁ →+ DiffOre R δ₁ :=
      { toFun := fun r => ⟨r.toFinsupp.mapRange δ₂ δ₂.map_zero⟩
        map_zero' := by apply ext; ext n; simp
        map_add' := fun r₁ r₂ => by apply ext; ext n; simp }
    change D (p * q) = D p * q + p * D q
    have hDmono : ∀ n a, D (monomial (δ := δ₁) n a) = monomial n (δ₂ a) := fun n a => by
      apply ext
      simp [D, Finsupp.mapRange_single]
    have hmono : ∀ i j a b,
        D (monomial (δ := δ₁) i a * monomial j b) =
          D (monomial (δ := δ₁) i a) * monomial j b +
            monomial (δ := δ₁) i a * D (monomial j b) := by
      intro i j a b
      rw [hDmono, hDmono, monomial_mul_monomial, monomial_mul_monomial, monomial_mul_monomial,
        map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hDmono, ← monomial_add, δ₂.map_mul, δ₂.map_nsmul, iterate_comm hcomm]
    conv_lhs => rw [p.sum_monomial, q.sum_monomial]
    conv_rhs => rw [p.sum_monomial, q.sum_monomial]
    rw [Finset.sum_mul, map_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => hmono i j (p.coeff i) (q.coeff j)

@[simp]
lemma extendDeriv_coeff (δ₁ δ₂ : RingDeriv R) (hcomm : ∀ a, δ₁ (δ₂ a) = δ₂ (δ₁ a))
    (p : DiffOre R δ₁) (n : ℕ) :
    (extendDeriv δ₁ δ₂ hcomm p).coeff n = δ₂ (p.coeff n) :=
  rfl

@[simp]
lemma extendDeriv_monomial (δ₁ δ₂ : RingDeriv R) (hcomm : ∀ a, δ₁ (δ₂ a) = δ₂ (δ₁ a))
    (n : ℕ) (a : R) :
    extendDeriv δ₁ δ₂ hcomm (monomial n a) = monomial n (δ₂ a) := by
  apply ext
  simp [extendDeriv, Finsupp.mapRange_single]

@[simp]
lemma extendDeriv_C (δ₁ δ₂ : RingDeriv R) (hcomm : ∀ a, δ₁ (δ₂ a) = δ₂ (δ₁ a)) (a : R) :
    extendDeriv δ₁ δ₂ hcomm (C a) = C (δ₂ a) :=
  extendDeriv_monomial δ₁ δ₂ hcomm 0 a

@[simp]
lemma extendDeriv_X (δ₁ δ₂ : RingDeriv R) (hcomm : ∀ a, δ₁ (δ₂ a) = δ₂ (δ₁ a)) :
    extendDeriv δ₁ δ₂ hcomm X = 0 := by
  rw [X, extendDeriv_monomial, δ₂.map_one, monomial_zero]

@[simp]
lemma extendDeriv_X_pow (δ₁ δ₂ : RingDeriv R) (hcomm : ∀ a, δ₁ (δ₂ a) = δ₂ (δ₁ a)) (n : ℕ) :
    extendDeriv δ₁ δ₂ hcomm (X ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, (extendDeriv δ₁ δ₂ hcomm).map_mul, ih, extendDeriv_X]
    simp

end ExtendDeriv

/-! ### 5. Opposite ring equivalence and right normal form -/

section OppositeEquiv

variable {R : Type*} [Ring R] {δ : RingDeriv R}

private def opToHomBase : DiffOre R δ →+* (DiffOre Rᵐᵒᵖ δ.opNeg)ᵐᵒᵖ :=
  let φ : R →+* (DiffOre Rᵐᵒᵖ δ.opNeg)ᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (C (MulOpposite.op a))
      map_one' := by simp
      map_mul' := fun a b => by
        rw [MulOpposite.op_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp }
  lift φ (MulOpposite.op X) (fun a => by
    change MulOpposite.op X * MulOpposite.op (C (MulOpposite.op a)) =
      MulOpposite.op (C (MulOpposite.op a)) * MulOpposite.op X +
        MulOpposite.op (C (MulOpposite.op (δ a)))
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_add]
    apply congrArg MulOpposite.op
    rw [X_mul_C, RingDeriv.opNeg_apply, MulOpposite.unop_op]
    rw [add_assoc, ← map_add, ← MulOpposite.op_add, neg_add_cancel, MulOpposite.op_zero, map_zero,
      add_zero])

private def opToHom : (DiffOre R δ)ᵐᵒᵖ →+* DiffOre Rᵐᵒᵖ δ.opNeg where
  toFun p := MulOpposite.unop (opToHomBase (MulOpposite.unop p))
  map_one' := by simp [opToHomBase]
  map_mul' p q := by
    simp only [MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul]
  map_zero' := by simp
  map_add' p q := by simp

private def opInvHom : DiffOre Rᵐᵒᵖ δ.opNeg →+* (DiffOre R δ)ᵐᵒᵖ :=
  let ψ : Rᵐᵒᵖ →+* (DiffOre R δ)ᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (C (MulOpposite.unop a))
      map_one' := by simp
      map_mul' := fun a b => by
        rw [MulOpposite.unop_mul, map_mul, MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp }
  lift ψ (MulOpposite.op X) (fun a => by
    change MulOpposite.op X * MulOpposite.op (C (MulOpposite.unop a)) =
      MulOpposite.op (C (MulOpposite.unop a)) * MulOpposite.op X +
        MulOpposite.op (C (MulOpposite.unop (δ.opNeg a)))
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_add]
    apply congrArg MulOpposite.op
    rw [RingDeriv.opNeg_apply, MulOpposite.unop_op, X_mul_C, add_assoc, ← map_add,
      add_neg_cancel, map_zero, add_zero])

def opEquiv : (DiffOre R δ)ᵐᵒᵖ ≃+* DiffOre Rᵐᵒᵖ δ.opNeg where
  toFun := opToHom
  invFun := opInvHom
  map_mul' := opToHom.map_mul
  map_add' := opToHom.map_add
  left_inv p := by
    induction p using MulOpposite.rec' with | h p =>
    let g : DiffOre R δ →+* DiffOre R δ :=
      { toFun := fun q => MulOpposite.unop (opInvHom (opToHom (MulOpposite.op q)))
        map_one' := by simp
        map_mul' := fun q₁ q₂ => by
          simp only [MulOpposite.op_mul, map_mul, MulOpposite.unop_mul]
        map_zero' := by simp
        map_add' := fun q₁ q₂ => by simp }
    have hg : g = RingHom.id (DiffOre R δ) := by
      apply ringHom_ext
      · intro a
        simp [g, opToHom, opToHomBase, opInvHom]
      · simp [g, opToHom, opToHomBase, opInvHom]
    have hq := RingHom.congr_fun hg p
    change MulOpposite.unop (opInvHom (opToHom (MulOpposite.op p))) = p at hq
    exact MulOpposite.unop_injective (by simpa using hq)
  right_inv q := by
    have h : opToHom.comp opInvHom = RingHom.id (DiffOre Rᵐᵒᵖ δ.opNeg) := by
      apply ringHom_ext
      · intro a
        simp [opToHom, opToHomBase, opInvHom]
      · simp [opToHom, opToHomBase, opInvHom]
    exact RingHom.congr_fun h q

@[simp]
lemma opEquiv_op_C (a : R) :
    opEquiv (δ := δ) (MulOpposite.op (C a)) = C (MulOpposite.op a) := by
  simp [opEquiv, opToHom, opToHomBase]

@[simp]
lemma opEquiv_op_X :
    opEquiv (R := R) (δ := δ) (MulOpposite.op X) = X := by
  simp [opEquiv, opToHom, opToHomBase]

@[simp]
lemma opEquiv_symm_C (a : Rᵐᵒᵖ) :
    (opEquiv (δ := δ)).symm (C a) = MulOpposite.op (C (MulOpposite.unop a)) := by
  simp [opEquiv, opInvHom]

@[simp]
lemma opEquiv_symm_X :
    (opEquiv (R := R) (δ := δ)).symm X = MulOpposite.op X := by
  simp [opEquiv, opInvHom]

def rightCoeff (f : DiffOre R δ) (n : ℕ) : R :=
  MulOpposite.unop ((opEquiv (MulOpposite.op f)).coeff n)

@[simp]
lemma rightCoeff_zero (n : ℕ) : rightCoeff (0 : DiffOre R δ) n = 0 := by
  simp [rightCoeff]

@[simp]
lemma rightCoeff_add (f g : DiffOre R δ) (n : ℕ) :
    rightCoeff (f + g) n = rightCoeff f n + rightCoeff g n := by
  simp [rightCoeff]

@[simp]
lemma rightCoeff_neg (f : DiffOre R δ) (n : ℕ) :
    rightCoeff (-f) n = -rightCoeff f n := by
  simp [rightCoeff]

@[simp]
lemma rightCoeff_sub (f g : DiffOre R δ) (n : ℕ) :
    rightCoeff (f - g) n = rightCoeff f n - rightCoeff g n := by
  simp [rightCoeff]

lemma rightCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → DiffOre R δ) (n : ℕ) :
    rightCoeff (∑ i ∈ s, f i) n = ∑ i ∈ s, rightCoeff (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, rightCoeff_add, ih, Finset.sum_insert ha]

lemma ext_rightCoeff {f g : DiffOre R δ} (h : ∀ n, rightCoeff f n = rightCoeff g n) : f = g := by
  apply MulOpposite.op_injective
  apply (opEquiv (δ := δ)).injective
  apply coeff_ext
  intro n
  exact MulOpposite.unop_injective (h n)

lemma sum_X_pow_mul_C (f : DiffOre R δ) :
    f = ∑ n ∈ (opEquiv (MulOpposite.op f)).toFinsupp.support, X ^ n * C (rightCoeff f n) := by
  apply MulOpposite.op_injective
  apply (opEquiv (δ := δ)).injective
  change opEquiv (MulOpposite.op f) =
    opEquiv (MulOpposite.opAddEquiv (∑ n ∈ (opEquiv (MulOpposite.op f)).toFinsupp.support,
      X ^ n * C (rightCoeff f n)))
  rw [map_sum, map_sum]
  conv_lhs => rw [(opEquiv (MulOpposite.op f)).sum_C_mul_X_pow]
  refine Finset.sum_congr rfl fun n _ => ?_
  change C ((opEquiv (MulOpposite.op f)).coeff n) * X ^ n =
    opEquiv (MulOpposite.op (X ^ n * C (rightCoeff f n)))
  rw [MulOpposite.op_mul, MulOpposite.op_pow, map_mul, map_pow, opEquiv_op_C, opEquiv_op_X]
  simp [rightCoeff]

lemma rightCoeff_X_pow_mul_C (n : ℕ) (a : R) (k : ℕ) :
    rightCoeff (X ^ n * C (δ := δ) a) k = if n = k then a else 0 := by
  unfold rightCoeff
  rw [MulOpposite.op_mul, MulOpposite.op_pow, map_mul, map_pow, opEquiv_op_C, opEquiv_op_X,
    ← monomial_eq, coeff_monomial]
  split_ifs <;> simp

@[simp]
lemma rightCoeff_X_pow_mul_C_same (n : ℕ) (a : R) :
    rightCoeff (X ^ n * C (δ := δ) a) n = a := by
  simp [rightCoeff_X_pow_mul_C]

lemma rightCoeff_C (a : R) (k : ℕ) :
    rightCoeff (C (δ := δ) a) k = if k = 0 then a else 0 := by
  simpa [eq_comm] using rightCoeff_X_pow_mul_C (δ := δ) 0 a k

@[simp]
lemma rightCoeff_X_mul (f : DiffOre R δ) (n : ℕ) :
    rightCoeff (X * f) (n + 1) = rightCoeff f n := by
  unfold rightCoeff
  rw [MulOpposite.op_mul, map_mul, opEquiv_op_X, coeff_mul_X_succ]

@[simp]
lemma rightCoeff_X_mul_zero (f : DiffOre R δ) :
    rightCoeff (X * f) 0 = 0 := by
  unfold rightCoeff
  rw [MulOpposite.op_mul, map_mul, opEquiv_op_X, coeff_mul_X_zero]
  rfl

@[simp]
lemma rightCoeff_mul_C (f : DiffOre R δ) (a : R) (n : ℕ) :
    rightCoeff (f * C a) n = rightCoeff f n * a := by
  unfold rightCoeff
  rw [MulOpposite.op_mul, map_mul, opEquiv_op_C, coeff_C_mul, MulOpposite.unop_mul,
    MulOpposite.unop_op]

@[simp]
lemma rightCoeff_mul_X_zero (f : DiffOre R δ) :
    rightCoeff (f * X) 0 = -δ (rightCoeff f 0) := by
  unfold rightCoeff
  rw [MulOpposite.op_mul, map_mul, opEquiv_op_X, coeff_X_mul_zero, RingDeriv.opNeg_apply,
    MulOpposite.unop_op]

@[simp]
lemma rightCoeff_mul_X_succ (f : DiffOre R δ) (n : ℕ) :
    rightCoeff (f * X) (n + 1) = rightCoeff f n - δ (rightCoeff f (n + 1)) := by
  unfold rightCoeff
  rw [MulOpposite.op_mul, map_mul, opEquiv_op_X, coeff_X_mul_succ, RingDeriv.opNeg_apply,
    MulOpposite.unop_add, MulOpposite.unop_op, sub_eq_add_neg]

lemma rightCoeff_mul (p q : DiffOre R δ) (k : ℕ) :
    rightCoeff (p * q) k =
      ∑ j ∈ (opEquiv (MulOpposite.op q)).toFinsupp.support,
        rightCoeff (p * X ^ j) k * rightCoeff q j := by
  conv_lhs => rw [sum_X_pow_mul_C q]
  rw [Finset.mul_sum, rightCoeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, rightCoeff_mul_C]

lemma rightCoeff_mul_mem (J : Submodule R R) (p f : DiffOre R δ)
    (hf : ∀ i, rightCoeff f i ∈ J) (k : ℕ) :
    rightCoeff (p * f) k ∈ J := by
  rw [rightCoeff_mul]
  refine J.sum_mem fun j _ => ?_
  exact J.smul_mem (rightCoeff (p * X ^ j) k) (hf j)

lemma rightCoeff_C_mul_mem (J : Submodule R R) (a : R) (f : DiffOre R δ)
    (hf : ∀ i, rightCoeff f i ∈ J) (k : ℕ) :
    rightCoeff (C a * f) k ∈ J :=
  rightCoeff_mul_mem J (C a) f hf k

lemma rightCoeff_extendDeriv (δ₁ δ₂ : RingDeriv R) (hcomm : ∀ a, δ₁ (δ₂ a) = δ₂ (δ₁ a))
    (f : DiffOre R δ₁) (k : ℕ) :
    rightCoeff (extendDeriv δ₁ δ₂ hcomm f) k = δ₂ (rightCoeff f k) := by
  conv_lhs => rw [sum_X_pow_mul_C f]
  rw [(extendDeriv δ₁ δ₂ hcomm).map_sum, rightCoeff_sum]
  have hterm : ∀ n ∈ (opEquiv (MulOpposite.op f)).toFinsupp.support,
      rightCoeff (extendDeriv δ₁ δ₂ hcomm (X ^ n * C (rightCoeff f n))) k =
        if n = k then δ₂ (rightCoeff f n) else 0 := by
    intro n _
    rw [(extendDeriv δ₁ δ₂ hcomm).map_mul, extendDeriv_X_pow, extendDeriv_C, zero_mul, zero_add]
    exact rightCoeff_X_pow_mul_C n (δ₂ (rightCoeff f n)) k
  rw [Finset.sum_congr rfl hterm]
  by_cases hk : k ∈ (opEquiv (MulOpposite.op f)).toFinsupp.support
  · simp [hk]
  · simp only [Finset.sum_ite_eq', hk, ↓reduceIte]
    have h0 : (opEquiv (MulOpposite.op f)).coeff k = 0 := Finsupp.notMem_support_iff.mp hk
    have h0' : rightCoeff f k = 0 := by simp [rightCoeff, h0]
    rw [h0', δ₂.map_zero]

lemma rightCoeff_extendDeriv_mem (δ₁ δ₂ : RingDeriv R) (hcomm : ∀ a, δ₁ (δ₂ a) = δ₂ (δ₁ a))
    (J : Submodule R R) (hJ : ∀ x ∈ J, δ₂ x ∈ J) (f : DiffOre R δ₁)
    (hf : ∀ i, rightCoeff f i ∈ J) (k : ℕ) :
    rightCoeff (extendDeriv δ₁ δ₂ hcomm f) k ∈ J := by
  rw [rightCoeff_extendDeriv]
  exact hJ _ (hf k)

end OppositeEquiv

/-! ### 6. NoZeroDivisors and IsDomain -/

section Domain

variable {R : Type*} [Ring R] {δ : RingDeriv R}

instance nontrivial [Nontrivial R] : Nontrivial (DiffOre R δ) :=
  C_injective.nontrivial

instance noZeroDivisors [NoZeroDivisors R] : NoZeroDivisors (DiffOre R δ) where
  eq_zero_or_eq_zero_of_mul_eq_zero {p q} h := by
    by_contra hne
    push Not at hne
    have hp : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne.1
    have hq : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne.2
    have hmul : p.leadingCoeff * q.leadingCoeff ≠ 0 := mul_ne_zero hp hq
    have h0 : (p * q).coeff (p.natDegree + q.natDegree) = 0 := by rw [h, coeff_zero]
    rw [coeff_mul_add_eq] at h0
    exact hmul h0

instance isDomain [IsDomain R] : IsDomain (DiffOre R δ) :=
  NoZeroDivisors.to_isDomain _

end Domain

/-! ### 7. Hilbert Basis Theorem -/

section HilbertBasis

variable {R : Type*} [Ring R] {δ : RingDeriv R}

private def leadIdeal (I : Ideal (DiffOre R δ)) (d : ℕ) : Ideal R where
  carrier := { r : R | ∃ p ∈ I, p.natDegree ≤ d ∧ p.coeff d = r }
  zero_mem' := ⟨0, I.zero_mem, by simp, rfl⟩
  add_mem' := by
    rintro a b ⟨p, hpI, hpd, rfl⟩ ⟨q, hqI, hqd, rfl⟩
    exact ⟨p + q, I.add_mem hpI hqI, le_trans (natDegree_add_le p q) (max_le hpd hqd), rfl⟩
  smul_mem' := by
    rintro c a ⟨p, hpI, hpd, rfl⟩
    refine ⟨C c * p, I.mul_mem_left (C c) hpI, ?_, ?_⟩
    · calc (C c * p).natDegree ≤ (C c).natDegree + p.natDegree := natDegree_mul_le _ _
        _ = p.natDegree := by simp
        _ ≤ d := hpd
    · exact coeff_C_mul c p d

private lemma leadIdeal_mono (I : Ideal (DiffOre R δ)) :
    Monotone (leadIdeal I) := by
  intro d₁ d₂ h
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine le_trans ih ?_
    rintro r ⟨p, hpI, hpm, rfl⟩
    refine ⟨X * p, I.mul_mem_left X hpI, ?_, ?_⟩
    · calc (X * p).natDegree ≤ X.natDegree + p.natDegree := natDegree_mul_le _ _
        _ ≤ 1 + m := Nat.add_le_add natDegree_X_le hpm
        _ = m + 1 := Nat.add_comm 1 m
    · have h1 := coeff_mul_of_natDegree_le (p := X) (q := p) natDegree_X_le hpm
      rw [Nat.add_comm 1 m, coeff_X_one, one_mul] at h1
      exact h1

instance isNoetherianRing [IsNoetherianRing R] : IsNoetherianRing (DiffOre R δ) := by
  classical
  rw [isNoetherianRing_iff_ideal_fg]
  intro I
  let chain : ℕ →o Ideal R := ⟨leadIdeal I, leadIdeal_mono I⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) chain
  have hfg : ∀ d : Fin (N + 1), ∃ s : Finset R, Submodule.span R (s : Set R) = leadIdeal I d :=
    fun d => Ideal.fg_of_isNoetherianRing (leadIdeal I d)
  choose S hS using hfg
  have hmem : ∀ (d : Fin (N + 1)) (r : R), r ∈ S d →
      ∃ p ∈ I, p.natDegree ≤ d ∧ p.coeff d = r := by
    intro d r hr
    have : r ∈ leadIdeal I d := by
      rw [← hS d]
      exact Submodule.subset_span hr
    exact this
  let pick : Fin (N + 1) → R → DiffOre R δ := fun d r =>
    if hr : r ∈ S d then Classical.choose (hmem d r hr) else 0
  have hpick_spec : ∀ (d : Fin (N + 1)) {r : R} (hr : r ∈ S d),
      pick d r ∈ I ∧ (pick d r).natDegree ≤ d ∧ (pick d r).coeff d = r := by
    intro d r hr
    simp only [pick, dif_pos hr]
    exact Classical.choose_spec (hmem d r hr)
  let G : Finset (DiffOre R δ) :=
    (Finset.univ : Finset (Fin (N + 1))).biUnion fun d => (S d).image (pick d)
  refine ⟨G, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro g hg
    simp only [Finset.mem_coe, G, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image] at hg
    rcases hg with ⟨d, r, hr, rfl⟩
    exact (hpick_spec d hr).1
  · intro p hpI
    suffices ∀ n : ℕ, ∀ p ∈ I, p.natDegree ≤ n → p ∈ Submodule.span (DiffOre R δ) (G : Set _) from
      this p.natDegree p hpI le_rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hpI hpn
      by_cases hp0 : p = 0
      · subst hp0
        exact Submodule.zero_mem _
      have hlead : p.coeff n ∈ leadIdeal I n := ⟨p, hpI, hpn, rfl⟩
      let d0 : Fin (N + 1) := ⟨min n N, Nat.lt_succ_of_le (Nat.min_le_right n N)⟩
      have hd0_le_n : (d0 : ℕ) ≤ n := Nat.min_le_left n N
      have hlead_d0 : p.coeff n ∈ leadIdeal I d0 := by
        by_cases hle : n ≤ N
        · have hd0_eq : (d0 : ℕ) = n := Nat.min_eq_left hle
          rwa [hd0_eq]
        · have hge : N ≤ n := le_of_not_ge hle
          have hd0_eq : (d0 : ℕ) = N := Nat.min_eq_right hge
          rw [hd0_eq]
          have hstab : leadIdeal I N = leadIdeal I n := hN n hge
          rwa [hstab]
      rw [← hS d0, Submodule.mem_span_finset] at hlead_d0
      rcases hlead_d0 with ⟨c, _, hc⟩
      let q : DiffOre R δ := ∑ r ∈ S d0, monomial (n - d0) (c r) * pick d0 r
      have hq_span : q ∈ Submodule.span (DiffOre R δ) (G : Set _) := by
        refine Submodule.sum_mem _ fun r hr => ?_
        have hpickG : pick d0 r ∈ (G : Set _) := by
          simp only [Finset.mem_coe, G, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image]
          exact ⟨d0, r, hr, rfl⟩
        exact Submodule.smul_mem _ (monomial (n - d0) (c r)) (Submodule.subset_span hpickG)
      have hq_I : q ∈ I := by
        refine I.sum_mem fun r hr => I.mul_mem_left _ (hpick_spec d0 hr).1
      have hq_deg : q.natDegree ≤ n := by
        refine natDegree_sum_le (S d0) _ n fun r hr => ?_
        calc (monomial (δ := δ) (n - d0) (c r) * pick d0 r).natDegree
            ≤ (monomial (δ := δ) (n - d0) (c r)).natDegree + (pick d0 r).natDegree :=
              natDegree_mul_le _ _
          _ ≤ (n - d0) + d0 := Nat.add_le_add (natDegree_monomial_le _ _) (hpick_spec d0 hr).2.1
          _ = n := Nat.sub_add_cancel hd0_le_n
      have hq_coeff : q.coeff n = p.coeff n := by
        rw [coeff_sum]
        have hterm : ∀ r ∈ S d0,
            (monomial (δ := δ) (n - d0) (c r) * pick d0 r).coeff n = c r * r := by
          intro r hr
          have h := coeff_mul_of_natDegree_le
            (p := monomial (δ := δ) (n - d0) (c r)) (q := pick d0 r)
            (natDegree_monomial_le _ _) (hpick_spec d0 hr).2.1
          rwa [Nat.sub_add_cancel hd0_le_n, coeff_monomial_same, (hpick_spec d0 hr).2.2] at h
        rw [Finset.sum_congr rfl hterm]
        simpa [smul_eq_mul] using hc
      have hsub_I : p - q ∈ I := I.sub_mem hpI hq_I
      have hsub_deg : (p - q).natDegree ≤ n := le_trans (natDegree_sub_le p q) (max_le hpn hq_deg)
      have hsub_coeff : (p - q).coeff n = 0 := by rw [coeff_sub, hq_coeff, sub_self]
      have hsub_span : p - q ∈ Submodule.span (DiffOre R δ) (G : Set _) := by
        by_cases hsub0 : p - q = 0
        · rw [hsub0]
          exact Submodule.zero_mem _
        · have hlt : (p - q).natDegree < n := by
            refine lt_of_le_of_ne hsub_deg ?_
            intro heq
            have hne := leadingCoeff_ne_zero.mpr hsub0
            rw [leadingCoeff, heq] at hne
            exact hne hsub_coeff
          exact ih (p - q).natDegree hlt (p - q) hsub_I le_rfl
      have hp_eq : p = (p - q) + q := by abel
      rw [hp_eq]
      exact Submodule.add_mem _ hsub_span hq_span

instance isNoetherianRing_op [IsNoetherianRing Rᵐᵒᵖ] :
    IsNoetherianRing (DiffOre R δ)ᵐᵒᵖ :=
  isNoetherianRing_of_ringEquiv (DiffOre Rᵐᵒᵖ δ.opNeg) (opEquiv (δ := δ)).symm

end HilbertBasis

end DiffOre

end

end OMA_Ore

end Part_ore

section Part_e1

open CategoryTheory Polynomial

namespace OMA_S

section E1

open Polynomial

theorem e1_stab {A : Type} [CommRing A] [Algebra ℂ A] {δ e : Derivation ℂ A A}
    {T : Type} [Ring T] [Algebra ℂ T] {M : Type} [AddCommGroup M] [Module T M]
    (W : Weyl δ e T) (L : AddSubgroup M)
    (hι : ∀ a, ∀ x ∈ L, W.ι a • x ∈ L) (hd : ∀ x ∈ L, W.d • x ∈ L)
    (hp : ∀ x ∈ L, W.p • x ∈ L) (t : T) : ∀ x ∈ L, t • x ∈ L := by
  let U : Subring T :=
    { carrier := {t | ∀ x ∈ L, t • x ∈ L}
      mul_mem' := fun {a b} ha hb x hx => by
        rw [mul_smul]; exact ha _ (hb _ hx)
      one_mem' := fun x hx => by rw [one_smul]; exact hx
      add_mem' := fun {a b} ha hb x hx => by
        rw [add_smul]; exact L.add_mem (ha _ hx) (hb _ hx)
      zero_mem' := fun x hx => by rw [zero_smul]; exact L.zero_mem
      neg_mem' := fun {a} ha x hx => by rw [neg_smul]; exact L.neg_mem (ha _ hx) }
  have hU : U = ⊤ := W.gen U hι hd hp
  have ht : t ∈ U := hU ▸ Subring.mem_top t
  exact ht

variable {A : Type} [CommRing A] [Algebra ℂ A] {δ e : Derivation ℂ A A}
  {T : Type} [Ring T] [Algebra ℂ T] {M : Type} [AddCommGroup M] [Module T M]

theorem e1_dι (W : Weyl δ e T) (a : A) (x : M) :
    W.d • W.ι a • x = W.ι a • W.d • x + W.ι (δ a) • x := by
  rw [← mul_smul, W.d_ι, add_smul, mul_smul]

theorem e1_pι (W : Weyl δ e T) (a : A) (x : M) :
    W.p • W.ι a • x = W.ι a • W.p • x + W.ι (e a) • x := by
  rw [← mul_smul, W.p_ι, add_smul, mul_smul]

theorem e1_pdpow (W : Weyl δ e T) (n : ℕ) (x : M) :
    W.p • W.d ^ n • x = W.d ^ n • W.p • x := by
  have h : Commute W.p (W.d ^ n) := Commute.pow_right W.dp.symm n
  rw [← mul_smul, h.eq, mul_smul]

theorem e1_p_aeval (W : Weyl δ e T) (f : ℂ[X]) (x : M) :
    W.p • aeval W.d f • x = aeval W.d f • W.p • x := by
  have h : Commute W.p (aeval W.d f) := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact hf.add_right hg
    | monomial n c =>
      rw [aeval_monomial]
      exact Commute.mul_right (show Commute W.p (algebraMap ℂ T c) from
        (Algebra.commutes c W.p).symm) (Commute.pow_right W.dp.symm n)
  rw [← mul_smul, h.eq, mul_smul]

theorem e1_right_form (W : Weyl δ e T) {h : M} (hp : W.p • h = 0) (t : T) :
    ∃ f : ℕ →₀ A, t • h = f.sum fun i a => W.d ^ i • W.ι a • h := by
  let Φ : (ℕ →₀ A) →+ M := Finsupp.liftAddHom fun i =>
    { toFun := fun a => W.d ^ i • W.ι a • h
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul] }
  have hΦ : ∀ f, Φ f = f.sum fun i a => W.d ^ i • W.ι a • h := fun f => rfl
  have hs : ∀ i a, W.d ^ i • W.ι a • h ∈ Φ.range := fun i a =>
    ⟨Finsupp.single i a, by rw [hΦ, Finsupp.sum_single_index]; simp⟩
  have hgen : ∀ (ψ : M →+ M), (∀ i a, ψ (W.d ^ i • W.ι a • h) ∈ Φ.range) →
      ∀ x ∈ Φ.range, ψ x ∈ Φ.range := by
    rintro ψ hψ _ ⟨f, rfl⟩
    rw [hΦ, Finsupp.sum, map_sum]
    exact AddSubgroup.sum_mem _ fun i _ => hψ i _
  have hd : ∀ x ∈ Φ.range, W.d • x ∈ Φ.range :=
    hgen (DistribSMul.toAddMonoidHom M W.d) fun i a => by
      have h1 := hs (i + 1) a
      rwa [pow_succ', mul_smul] at h1
  have hι : ∀ a, ∀ x ∈ Φ.range, W.ι a • x ∈ Φ.range := fun a =>
    hgen (DistribSMul.toAddMonoidHom M (W.ι a)) fun i b => by
      show W.ι a • W.d ^ i • W.ι b • h ∈ Φ.range
      induction i generalizing a with
      | zero =>
        have h1 := hs 0 (a * b)
        simpa [mul_smul] using h1
      | succ i ih =>
        have h1 : W.ι a • W.d ^ (i + 1) • W.ι b • h =
            W.d • W.ι a • W.d ^ i • W.ι b • h - W.ι (δ a) • W.d ^ i • W.ι b • h := by
          rw [pow_succ', mul_smul, e1_dι]; abel
        rw [h1]
        exact sub_mem (hd _ (ih a)) (ih (δ a))
  have hp' : ∀ x ∈ Φ.range, W.p • x ∈ Φ.range :=
    hgen (DistribSMul.toAddMonoidHom M W.p) fun i a => by
      show W.p • W.d ^ i • W.ι a • h ∈ Φ.range
      rw [e1_pdpow, e1_pι, hp, smul_zero, zero_add]
      exact hs i (e a)
  have h0 : h ∈ Φ.range := by simpa using hs 0 1
  obtain ⟨f, hf⟩ := e1_stab W Φ.range hι hd hp' t h h0
  exact ⟨f, hf.symm⟩

theorem e1_left_form (W : Weyl δ e T) {h : M} (hp : W.p • h = 0) (t : T) :
    ∃ f : ℕ →₀ A, t • h = f.sum fun i a => W.ι a • W.d ^ i • h := by
  let Φ : (ℕ →₀ A) →+ M := Finsupp.liftAddHom fun i =>
    { toFun := fun a => W.ι a • W.d ^ i • h
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul] }
  have hΦ : ∀ f, Φ f = f.sum fun i a => W.ι a • W.d ^ i • h := fun f => rfl
  have hs : ∀ i a, W.ι a • W.d ^ i • h ∈ Φ.range := fun i a =>
    ⟨Finsupp.single i a, by rw [hΦ, Finsupp.sum_single_index]; simp⟩
  have hgen : ∀ (ψ : M →+ M), (∀ i a, ψ (W.ι a • W.d ^ i • h) ∈ Φ.range) →
      ∀ x ∈ Φ.range, ψ x ∈ Φ.range := by
    rintro ψ hψ _ ⟨f, rfl⟩
    rw [hΦ, Finsupp.sum, map_sum]
    exact AddSubgroup.sum_mem _ fun i _ => hψ i _
  have hd : ∀ x ∈ Φ.range, W.d • x ∈ Φ.range :=
    hgen (DistribSMul.toAddMonoidHom M W.d) fun i a => by
      show W.d • W.ι a • W.d ^ i • h ∈ Φ.range
      have h1 := hs (i + 1) a
      rw [pow_succ', mul_smul] at h1
      rw [e1_dι]
      exact add_mem h1 (hs i (δ a))
  have hι : ∀ a, ∀ x ∈ Φ.range, W.ι a • x ∈ Φ.range := fun a =>
    hgen (DistribSMul.toAddMonoidHom M (W.ι a)) fun i b => by
      show W.ι a • W.ι b • W.d ^ i • h ∈ Φ.range
      have h1 := hs i (a * b)
      rwa [map_mul, mul_smul] at h1
  have hp' : ∀ x ∈ Φ.range, W.p • x ∈ Φ.range :=
    hgen (DistribSMul.toAddMonoidHom M W.p) fun i a => by
      show W.p • W.ι a • W.d ^ i • h ∈ Φ.range
      rw [e1_pι, e1_pdpow, hp, smul_zero, smul_zero, zero_add]
      exact hs i (e a)
  have h0 : h ∈ Φ.range := by simpa using hs 0 1
  obtain ⟨f, hf⟩ := e1_stab W Φ.range hι hd hp' t h h0
  exact ⟨f, hf.symm⟩

/-- sums of `d ^ i • y`, `i < n`, with `y` killed by `π` -/
def e1_F (M : Type) [AddCommGroup M] [Module T M] (W : Weyl δ e T) (π : A) (n : ℕ) :
    AddSubgroup M :=
  AddSubgroup.closure {x | ∃ i < n, ∃ y : M, W.ι π • y = 0 ∧ x = W.d ^ i • y}

theorem e1_F_mem (W : Weyl δ e T) {π : A} {n i : ℕ} (hi : i < n) {y : M} (hy : W.ι π • y = 0) :
    W.d ^ i • y ∈ e1_F M W π n :=
  AddSubgroup.subset_closure ⟨i, hi, y, hy, rfl⟩

theorem e1_F_mono (W : Weyl δ e T) (π : A) {n m : ℕ} (h : n ≤ m) :
    e1_F M W π n ≤ e1_F M W π m :=
  AddSubgroup.closure_mono fun _ ⟨i, hi, r⟩ => ⟨i, hi.trans_le h, r⟩

theorem e1_F_d (W : Weyl δ e T) (π : A) {n : ℕ} {x : M} (hx : x ∈ e1_F M W π n) :
    W.d • x ∈ e1_F M W π (n + 1) := by
  have h : e1_F M W π n ≤
      (e1_F M W π (n + 1)).comap (DistribSMul.toAddMonoidHom M W.d) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, y, hy, rfl⟩
    show (W.d • W.d ^ i • y : M) ∈ e1_F M W π (n + 1)
    rw [← mul_smul, ← pow_succ']
    exact e1_F_mem W (Nat.succ_lt_succ hi) hy
  exact h hx

theorem e1_killed (W : Weyl δ e T) {π : A} {y : M} (hy : W.ι π • y = 0) (a : A) :
    W.ι π • W.ι a • y = 0 := by
  rw [← mul_smul, ← map_mul, mul_comm, map_mul, mul_smul, hy, smul_zero]

theorem e1_F_comm (W : Weyl δ e T) {π : A} {y : M} (hy : W.ι π • y = 0) (i : ℕ) :
    ∀ a, W.ι a • W.d ^ i • y - W.d ^ i • W.ι a • y ∈ e1_F M W π i := by
  induction i with
  | zero => intro a; simp
  | succ i ih =>
    intro a
    have h1 : W.ι a • W.d ^ (i + 1) • y - W.d ^ (i + 1) • W.ι a • y =
        W.d • (W.ι a • W.d ^ i • y - W.d ^ i • W.ι a • y)
          - (W.ι (δ a) • W.d ^ i • y - W.d ^ i • W.ι (δ a) • y) - W.d ^ i • W.ι (δ a) • y := by
      rw [pow_succ', mul_smul, mul_smul, smul_sub, e1_dι]; abel
    rw [h1]
    exact sub_mem (sub_mem (e1_F_d W π (ih a)) (e1_F_mono W π (Nat.le_succ i) (ih _)))
      (e1_F_mem W (Nat.lt_succ_self i) (e1_killed W hy _))

theorem e1_F_key (W : Weyl δ e T) {π : A} {y : M} (hy : W.ι π • y = 0) (i : ℕ) :
    W.ι π • W.d ^ (i + 1) • y + (i + 1) • W.d ^ i • W.ι (δ π) • y ∈ e1_F M W π i := by
  induction i with
  | zero =>
    have h1 := e1_dι W π y
    rw [hy, smul_zero] at h1
    have h2 : W.ι π • W.d ^ (0 + 1) • y + (0 + 1) • W.d ^ 0 • W.ι (δ π) • y = 0 := by
      simpa using h1.symm
    rw [h2]
    exact zero_mem _
  | succ i ih =>
    have h1 : W.ι π • W.d ^ (i + 1 + 1) • y + (i + 1 + 1) • W.d ^ (i + 1) • W.ι (δ π) • y =
        W.d • (W.ι π • W.d ^ (i + 1) • y + (i + 1) • W.d ^ i • W.ι (δ π) • y)
          - (W.ι (δ π) • W.d ^ (i + 1) • y - W.d ^ (i + 1) • W.ι (δ π) • y) := by
      have h2 : W.d • (i + 1) • W.d ^ i • W.ι (δ π) • y =
          (i + 1) • W.d ^ (i + 1) • W.ι (δ π) • y := by
        rw [smul_comm W.d (i + 1), ← mul_smul, ← pow_succ']
      have h3 : W.ι π • W.d ^ (i + 1 + 1) • y =
          W.d • W.ι π • W.d ^ (i + 1) • y - W.ι (δ π) • W.d ^ (i + 1) • y := by
        rw [e1_dι, ← mul_smul W.d, ← pow_succ']; abel
      rw [smul_add, h2, h3, succ_nsmul _ (i + 1)]; abel
    rw [h1]
    exact sub_mem (e1_F_d W π ih) (e1_F_comm W hy (i + 1) _)

theorem e1_F_π (W : Weyl δ e T) (π : A) {n : ℕ} {x : M} (hx : x ∈ e1_F M W π (n + 1)) :
    W.ι π • x ∈ e1_F M W π n := by
  have h : e1_F M W π (n + 1) ≤
      (e1_F M W π n).comap (DistribSMul.toAddMonoidHom M (W.ι π)) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨i, hi, y, hy, rfl⟩
    show (W.ι π • W.d ^ i • y : M) ∈ e1_F M W π n
    cases i with
    | zero => rw [pow_zero, one_smul, hy]; exact zero_mem _
    | succ k =>
      have hk : k < n := Nat.lt_of_succ_lt_succ hi
      have h1 := e1_F_mono W π hk.le (e1_F_key W hy k)
      have h2 := nsmul_mem (e1_F_mem W hk (e1_killed W hy (δ π))) (k + 1)
      simpa using sub_mem h1 h2
  exact h hx

theorem e1_F_top (W : Weyl δ e T) {π : A} (hπ : IsUnit (δ π)) (n : ℕ) :
    ∀ y : M, W.ι π • y = 0 → W.d ^ n • y ∈ e1_F M W π n → y = 0 := by
  induction n with
  | zero =>
    intro y _ h
    have h0 : e1_F M W π 0 ≤ ⊥ := by
      refine (AddSubgroup.closure_le _).2 ?_
      rintro _ ⟨i, hi, _⟩
      exact absurd hi (Nat.not_lt_zero i)
    simpa using h0 h
  | succ n ih =>
    intro y hy h
    have h1 : (n + 1) • W.d ^ n • W.ι (δ π) • y ∈ e1_F M W π n := by
      simpa using sub_mem (e1_F_key W hy n) (e1_F_π W π h)
    have h2 : (n + 1) • W.ι (δ π) • y = W.ι (((n + 1 : ℕ) : A) * δ π) • y := by
      rw [map_mul, map_natCast, mul_smul, Nat.cast_smul_eq_nsmul]
    rw [smul_comm (n + 1) (W.d ^ n), h2] at h1
    have h3 := ih _ (e1_killed W hy _) h1
    have hu : IsUnit (((n + 1 : ℕ) : A) * δ π) := by
      refine IsUnit.mul ?_ hπ
      have h4 : IsUnit ((n + 1 : ℕ) : ℂ) := (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)).isUnit
      simpa using h4.map (algebraMap ℂ A)
    obtain ⟨v, hv⟩ := hu.exists_left_inv
    calc y = W.ι (v * (((n + 1 : ℕ) : A) * δ π)) • y := by rw [hv, map_one, one_smul]
      _ = 0 := by rw [map_mul, mul_smul, h3, smul_zero]

theorem e1_sum_zero (W : Weyl δ e T) {π : A} (hπ : IsUnit (δ π)) (y : ℕ → M)
    (hy : ∀ i, W.ι π • y i = 0) (n : ℕ) :
    ∑ i ∈ Finset.range n, W.d ^ i • y i = 0 → ∀ i < n, y i = 0 := by
  induction n with
  | zero => intro _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro h i hi
    rw [Finset.sum_range_succ] at h
    have h1 : W.d ^ n • y n ∈ e1_F M W π n := by
      rw [eq_neg_of_add_eq_zero_right h]
      exact neg_mem (sum_mem fun j hj => e1_F_mem W (Finset.mem_range.1 hj) (hy j))
    have h2 := e1_F_top W hπ n _ (hy n) h1
    rw [h2, smul_zero, add_zero] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h3 | rfl
    · exact ih h i h3
    · exact h2

theorem e1_unit_or_dvd [IsDomain A] [IsDiscreteValuationRing A] {π : A} (hπ : Irreducible π)
    (a : A) : IsUnit a ∨ π ∣ a := by
  by_cases h : IsUnit a
  · exact Or.inl h
  · right
    have h1 := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
    have h2 : a ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal a).2 h
    rw [h1] at h2
    exact Ideal.mem_span_singleton.1 h2

theorem e1_poly (W : Weyl δ e T) (h : M) (s : Finset ℕ) (c : ℕ → ℂ) :
    aeval W.d (∑ i ∈ s, monomial i (c i)) • h =
      ∑ i ∈ s, algebraMap ℂ T (c i) • W.d ^ i • h := by
  rw [map_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [aeval_monomial, mul_smul]

theorem e1_claim_tors [IsDomain A] [IsDiscreteValuationRing A] {π : A} (hG : Good δ e π)
    (W : Weyl δ e T) {h : M} (h0 : h ≠ 0) (hp : W.p • h = 0) (hπ : W.ι π • h = 0) (t : T)
    (hx : W.p • t • h = 0) : ∃ f : ℂ[X], t • h = aeval W.d f • h := by
  obtain ⟨f, hf⟩ := e1_right_form W hp t
  let n := f.support.sup id + 1
  have hsub : f.support ⊆ Finset.range n := fun i hi =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  rw [Finsupp.sum_of_support_subset f hsub _ (fun i _ => by simp)] at hf
  have h1 : ∑ i ∈ Finset.range n, W.d ^ i • W.ι (e (f i)) • h = 0 := by
    rw [hf, Finset.smul_sum] at hx
    rw [← hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e1_pdpow, e1_pι, hp, smul_zero, zero_add]
  have h2 := e1_sum_zero W hG.δπ (fun i => W.ι (e (f i)) • h)
    (fun i => e1_killed W hπ _) n h1
  have h3 : ∀ i, ∃ c : ℂ, i ∈ Finset.range n → W.ι (f i) • h = algebraMap ℂ T c • h := by
    intro i
    by_cases hi : i ∈ Finset.range n
    · have h4 : W.ι (e (f i)) • h = 0 := h2 i (Finset.mem_range.1 hi)
      have h5 : π ∣ e (f i) := by
        rcases e1_unit_or_dvd hG.irr (e (f i)) with hu | hd
        · obtain ⟨v, hv⟩ := hu.exists_left_inv
          refine absurd ?_ h0
          calc h = W.ι (v * e (f i)) • h := by rw [hv, map_one, one_smul]
            _ = 0 := by rw [map_mul, mul_smul, h4, smul_zero]
        · exact hd
      obtain ⟨c, b, hb⟩ := hG.res _ h5
      refine ⟨c, fun _ => ?_⟩
      have h6 : f i = algebraMap ℂ A c + b * π := by rw [mul_comm, ← hb]; ring
      rw [h6, map_add, add_smul, map_mul, mul_smul, hπ, smul_zero, add_zero, AlgHom.commutes]
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using h3
  refine ⟨∑ i ∈ Finset.range n, monomial i (c i), ?_⟩
  rw [e1_poly, hf]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hc i hi, ← mul_smul, ← mul_smul, Algebra.commutes]

theorem e1_powdvd {π : A} (hG : Good δ e π) (n : ℕ) : π ^ (n + 1) ∣ e (π ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := hG.eπ
    obtain ⟨b, hb⟩ := ih
    refine ⟨c + b, ?_⟩
    rw [pow_succ, Derivation.leibniz, hc, hb, smul_eq_mul, smul_eq_mul]
    ring

theorem e1_dvd_self [IsDomain A] [IsDiscreteValuationRing A] {π : A} (hG : Good δ e π)
    {a : A} (ha : a ≠ 0) : a ∣ e a := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hG.irr
  obtain ⟨b, hb⟩ := e1_powdvd hG n
  refine ⟨π * b + (↑u⁻¹ : A) * e u, ?_⟩
  have hu : (u : A) * (↑u⁻¹ : A) = 1 := u.mul_inv
  rw [Derivation.leibniz, hb, smul_eq_mul, smul_eq_mul]
  linear_combination (-(π ^ n * e u)) * hu

theorem e1_tf [IsDomain A] [IsDiscreteValuationRing A] {π : A} (hG : Good δ e π)
    (W : Weyl δ e T) (H : ∀ h : M, W.p • h = 0 → W.ι π • h = 0 → h = 0) {h : M}
    (hp : W.p • h = 0) {a : A} (ha : a ≠ 0) (h0 : W.ι a • h = 0) : h = 0 := by
  obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hG.irr
  have h1 : W.ι (π ^ n) • h = 0 := by
    calc W.ι (π ^ n) • h = W.ι ((↑u⁻¹ : A) * (u * π ^ n)) • h := by
          rw [← mul_assoc, u.inv_mul, one_mul]
      _ = 0 := by rw [map_mul, mul_smul, h0, smul_zero]
  clear h0 ha
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    refine ih (H _ ?_ ?_)
    · obtain ⟨b, hb⟩ := e1_powdvd hG n
      rw [e1_pι, hp, smul_zero, zero_add, hb, mul_comm, map_mul, mul_smul, h1, smul_zero]
    · rw [← mul_smul, ← map_mul, ← pow_succ', h1]

theorem e1_wron [IsDomain A] [IsDiscreteValuationRing A] {π : A} (hG : Good δ e π)
    (W : Weyl δ e T) (H : ∀ h : M, W.p • h = 0 → W.ι π • h = 0 → h = 0) {h : M}
    (hp : W.p • h = 0) (hind : ∀ f : ℂ[X], aeval W.d f • h = 0 → f = 0) (s : Finset ℕ) :
    ∀ a : ℕ → A, ∑ i ∈ s, W.ι (a i) • W.d ^ i • h = 0 → ∀ i ∈ s, a i = 0 := by
  classical
  induction s using Finset.strongInduction with
  | H s IH =>
  intro a ha
  by_cases hz : ∃ i ∈ s, a i = 0
  · obtain ⟨i0, hi0, h0⟩ := hz
    have h1 : ∑ i ∈ s.erase i0, W.ι (a i) • W.d ^ i • h = 0 := by
      rw [Finset.sum_erase _ (by rw [h0, map_zero, zero_smul]), ha]
    have h2 := IH _ (Finset.erase_ssubset hi0) a h1
    intro i hi
    by_cases hii : i = i0
    · rw [hii, h0]
    · exact h2 i (Finset.mem_erase.2 ⟨hii, hi⟩)
  · intro j hj
    exfalso
    obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image s
      (fun i => IsDiscreteValuationRing.addVal A (a i)) ⟨j, hj⟩
    have hne : a i0 ≠ 0 := fun h0 => hz ⟨i0, hi0, h0⟩
    have hc0 : ∀ i, ∃ c, i ∈ s → a i = a i0 * c := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨c, hc⟩ := IsDiscreteValuationRing.addVal_le_iff_dvd.1 (hmin i hi)
        exact ⟨c, fun _ => hc⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose c hc using hc0
    have hc1 : c i0 = 1 := by
      have h1 := hc i0 hi0
      exact (mul_left_cancel₀ hne (by rw [mul_one]; exact h1)).symm
    obtain ⟨q, hq⟩ := e1_dvd_self hG hne
    have h1 : ∑ i ∈ s, W.ι (a i0 * e (c i)) • W.d ^ i • h = 0 := by
      have h4 : ∑ i ∈ s, W.ι (a i0 * e (c i)) • W.d ^ i • h =
          W.p • ∑ i ∈ s, W.ι (a i) • W.d ^ i • h
            - W.ι q • ∑ i ∈ s, W.ι (a i) • W.d ^ i • h := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [e1_pι, e1_pdpow, hp, smul_zero, smul_zero, zero_add, ← mul_smul (W.ι q), ← map_mul,
          ← sub_smul, ← map_sub]
        congr 2
        rw [hc i hi, Derivation.leibniz, hq, smul_eq_mul, smul_eq_mul]
        ring
      rw [h4, ha, smul_zero, smul_zero, sub_zero]
    have h2 : ∀ i ∈ s, e (c i) = 0 := by
      intro i hi
      by_cases hii : i = i0
      · rw [hii, hc1]; simp
      · have h3 : ∑ i ∈ s.erase i0, W.ι (a i0 * e (c i)) • W.d ^ i • h = 0 := by
          rw [Finset.sum_erase _ (by rw [hc1]; simp), h1]
        have h4 := IH _ (Finset.erase_ssubset hi0) (fun i => a i0 * e (c i)) h3 i
          (Finset.mem_erase.2 ⟨hii, hi⟩)
        exact (mul_eq_zero.1 h4).resolve_left hne
    have h3 : ∀ i, ∃ γ : ℂ, i ∈ s → c i = algebraMap ℂ A γ := by
      intro i
      by_cases hi : i ∈ s
      · obtain ⟨γ, hγ⟩ := hG.ker _ (h2 i hi)
        exact ⟨γ, fun _ => hγ⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose γ hγ using h3
    have h4 : aeval W.d (∑ i ∈ s, monomial i (γ i)) • h = 0 := by
      refine e1_tf hG W H (by rw [e1_p_aeval, hp, smul_zero]) hne ?_
      rw [e1_poly, Finset.smul_sum, ← ha]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hc i hi, map_mul, hγ i hi, AlgHom.commutes, mul_smul]
    have h5 := congrArg (fun f => coeff f i0) (hind _ h4)
    simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', hi0, if_true,
      coeff_zero] at h5
    have h6 := hγ i0 hi0
    rw [hc1, h5, map_zero] at h6
    exact one_ne_zero h6

theorem e1_eigen (W : Weyl δ e T) (n : ℕ) : ∀ (f : ℂ[X]), f.natDegree = n → f ≠ 0 →
    ∀ h : M, h ≠ 0 → W.p • h = 0 → aeval W.d f • h = 0 →
    ∃ (h1 : M) (c : ℂ), h1 ≠ 0 ∧ W.p • h1 = 0 ∧ W.d • h1 = algebraMap ℂ T c • h1 := by
  induction n with
  | zero =>
    intro f hf hf0 h h0 _ hfh
    exfalso
    rw [eq_C_of_natDegree_eq_zero hf] at hfh hf0
    have hc : f.coeff 0 ≠ 0 := fun h1 => hf0 (by rw [h1, map_zero])
    rw [aeval_C] at hfh
    apply h0
    calc h = (algebraMap ℂ T (f.coeff 0)⁻¹ * algebraMap ℂ T (f.coeff 0)) • h := by
          rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_smul]
      _ = 0 := by rw [mul_smul, hfh, smul_zero]
  | succ n ih =>
    intro f hf hf0 h h0 hp hfh
    have hdeg : f.degree ≠ 0 := by
      intro h1
      have h2 : f.natDegree = 0 := natDegree_eq_of_degree_eq_some h1
      omega
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root f hdeg
    obtain ⟨g, hg⟩ := dvd_iff_isRoot.2 hc
    have hg0 : g ≠ 0 := by rintro rfl; exact hf0 (by rw [hg, mul_zero])
    have hgn : g.natDegree = n := by
      have h1 := natDegree_mul (X_sub_C_ne_zero c) hg0
      rw [← hg, hf, natDegree_X_sub_C] at h1
      omega
    by_cases h1 : aeval W.d g • h = 0
    · exact ih g hgn hg0 h h0 hp h1
    · refine ⟨aeval W.d g • h, c, h1, by rw [e1_p_aeval, hp, smul_zero], ?_⟩
      rw [hg, map_mul, mul_smul, map_sub, aeval_X, aeval_C, sub_smul] at hfh
      exact sub_eq_zero.1 hfh

theorem e1_claim_free [IsDomain A] [IsDiscreteValuationRing A] {π : A} (hG : Good δ e π)
    (W : Weyl δ e T) (H : ∀ h : M, W.p • h = 0 → W.ι π • h = 0 → h = 0) {h : M}
    (hp : W.p • h = 0) (hind : ∀ f : ℂ[X], aeval W.d f • h = 0 → f = 0) (t : T)
    (hx : W.p • t • h = 0) : ∃ f : ℂ[X], t • h = aeval W.d f • h := by
  obtain ⟨f, hf⟩ := e1_left_form W hp t
  rw [Finsupp.sum] at hf
  have h1 : ∑ i ∈ f.support, W.ι (e (f i)) • W.d ^ i • h = 0 := by
    rw [hf, Finset.smul_sum] at hx
    rw [← hx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [e1_pι, e1_pdpow, hp, smul_zero, smul_zero, zero_add]
  have h2 := e1_wron hG W H hp hind f.support (fun i => e (f i)) h1
  have h3 : ∀ i, ∃ γ : ℂ, i ∈ f.support → f i = algebraMap ℂ A γ := by
    intro i
    by_cases hi : i ∈ f.support
    · obtain ⟨γ, hγ⟩ := hG.ker _ (h2 i hi)
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose γ hγ using h3
  refine ⟨∑ i ∈ f.support, monomial i (γ i), ?_⟩
  rw [e1_poly, hf]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hγ i hi, AlgHom.commutes]

theorem e1_claim_eigen [IsDomain A] [IsDiscreteValuationRing A] {π : A} (hG : Good δ e π)
    (W : Weyl δ e T) (H : ∀ h : M, W.p • h = 0 → W.ι π • h = 0 → h = 0) {h : M} (h0 : h ≠ 0)
    (hp : W.p • h = 0) (c : ℂ) (hd : W.d • h = algebraMap ℂ T c • h) (t : T)
    (hx : W.p • t • h = 0) : ∃ f : ℂ[X], t • h = aeval W.d f • h := by
  let Φ : A →+ M :=
    { toFun := fun a => W.ι a • h
      map_zero' := by simp
      map_add' := fun a b => by simp [add_smul] }
  have key : ∃ a, W.ι a • h = t • h := by
    refine e1_stab W Φ.range ?_ ?_ ?_ t h ⟨1, by simp [Φ]⟩
    · rintro a _ ⟨b, rfl⟩
      exact ⟨a * b, by simp [Φ, mul_smul]⟩
    · rintro _ ⟨b, rfl⟩
      refine ⟨b * algebraMap ℂ A c + δ b, ?_⟩
      show W.ι _ • h = W.d • W.ι b • h
      rw [e1_dι, hd, map_add, add_smul, map_mul, AlgHom.commutes, mul_smul]
    · rintro _ ⟨b, rfl⟩
      refine ⟨e b, ?_⟩
      show W.ι _ • h = W.p • W.ι b • h
      rw [e1_pι, hp, smul_zero, zero_add]
  obtain ⟨a, ha⟩ := key
  rw [← ha, e1_pι, hp, smul_zero, zero_add] at hx
  have h1 : e a = 0 := by
    by_contra h2
    exact h0 (e1_tf hG W H hp h2 hx)
  obtain ⟨γ, rfl⟩ := hG.ker a h1
  exact ⟨C γ, by rw [aeval_C, ← ha, AlgHom.commutes]⟩

theorem e1_claim [IsDomain A] [IsDiscreteValuationRing A] {π : A} (hG : Good δ e π)
    (W : Weyl δ e T) {h : M} (h0 : h ≠ 0) (hp : W.p • h = 0) :
    ∃ h1 : M, h1 ≠ 0 ∧ W.p • h1 = 0 ∧
      ∀ t : T, W.p • t • h1 = 0 → ∃ f : ℂ[X], t • h1 = aeval W.d f • h1 := by
  by_cases H : ∀ h : M, W.p • h = 0 → W.ι π • h = 0 → h = 0
  · by_cases hind : ∀ f : ℂ[X], aeval W.d f • h = 0 → f = 0
    · exact ⟨h, h0, hp, e1_claim_free hG W H hp hind⟩
    · push Not at hind
      obtain ⟨f, hf, hf0⟩ := hind
      obtain ⟨h1, c, h2, h3, h4⟩ := e1_eigen W _ f rfl hf0 h h0 hp hf
      exact ⟨h1, h2, h3, e1_claim_eigen hG W H h2 h3 c h4⟩
  · push Not at H
    obtain ⟨h1, h2, h3, h4⟩ := H
    exact ⟨h1, h4, h2, e1_claim_tors hG W h4 h2 h3⟩

end E1

section KerFg

open Polynomial

variable {A : Type} [CommRing A] [Algebra ℂ A] {δ e : Derivation ℂ A A}
  {T : Type} [Ring T] [Algebra ℂ T]

theorem ker_fg [IsDomain A] [IsDiscreteValuationRing A] {π : A} (hG : Good δ e π)
    (W : Weyl δ e T) (M : Type) [AddCommGroup M] [Module T M] [IsNoetherian T M] :
    ∃ s : Finset M, (∀ g ∈ s, W.p • g = 0) ∧ ∀ m : M, W.p • m = 0 →
      m ∈ AddSubgroup.closure
        {x | ∃ (f : ℂ[X]) (g : M), g ∈ s ∧ x = (Polynomial.aeval W.d f) • g} := by
  let φ : ℂ[X] →+* T := (aeval W.d : ℂ[X] →ₐ[ℂ] T).toRingHom
  let _ : Module ℂ[X] M := Module.compHom M φ
  let H : Submodule T M → Submodule ℂ[X] M := fun N =>
    { carrier := {m | m ∈ N ∧ W.p • m = 0}
      add_mem' := fun {a b} ha hb => ⟨N.add_mem ha.1 hb.1, by rw [smul_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨N.zero_mem, smul_zero _⟩
      smul_mem' := fun f m hm => ⟨N.smul_mem (φ f) hm.1, by
        show W.p • aeval W.d f • m = 0
        rw [e1_p_aeval, hm.2, smul_zero]⟩ }
  have hbot : (H ⊥).FG := by
    have h1 : H ⊥ = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro x ⟨hx, _⟩
      exact (Submodule.mem_bot T).1 hx
    rw [h1]
    exact Submodule.fg_bot
  obtain ⟨N, hN, hmax⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian T M)
    {N | (H N).FG} ⟨⊥, hbot⟩
  have hall : ∀ m, W.p • m = 0 → m ∈ N := by
    by_contra hc
    push Not at hc
    obtain ⟨m, hm, hmN⟩ := hc
    have hm0 : (Submodule.Quotient.mk m : M ⧸ N) ≠ 0 := fun h =>
      hmN ((Submodule.Quotient.mk_eq_zero N).1 h)
    have hmp : W.p • (Submodule.Quotient.mk m : M ⧸ N) = 0 := by
      rw [← Submodule.Quotient.mk_smul, hm, Submodule.Quotient.mk_zero]
    obtain ⟨h1', h10, hp1, hcl⟩ := e1_claim hG W hm0 hmp
    obtain ⟨m1, rfl⟩ := Submodule.Quotient.mk_surjective N h1'
    have hm1 : m1 ∉ N := fun h => h10 ((Submodule.Quotient.mk_eq_zero N).2 h)
    let N2 := N ⊔ Submodule.span T {m1}
    have hlt : N < N2 := by
      refine lt_of_le_of_ne le_sup_left fun h => hm1 ?_
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self m1)
    refine hmax N2 ?_ hlt
    let _ : Module ℂ[X] (M ⧸ N) := Module.compHom (M ⧸ N) φ
    let q : M →ₗ[ℂ[X]] M ⧸ N :=
      { toFun := N.mkQ
        map_add' := map_add N.mkQ
        map_smul' := fun f x => map_smul N.mkQ (φ f) x }
    refine Submodule.fg_of_fg_map_of_fg_inf_ker q ?_ ?_
    · refine Submodule.FG.of_le (Submodule.fg_span_singleton
        (R := ℂ[X]) (Submodule.Quotient.mk m1 : M ⧸ N)) ?_
      rintro _ ⟨x, ⟨hx2, hxp⟩, rfl⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx2
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have hq : q (y + t • m1) = t • (Submodule.Quotient.mk m1 : M ⧸ N) := by
        show N.mkQ (y + t • m1) = _
        rw [map_add, map_smul, (Submodule.Quotient.mk_eq_zero N).2 hy |> fun h =>
          (show N.mkQ y = 0 from h), zero_add]
        rfl
      have h2 : W.p • t • (Submodule.Quotient.mk m1 : M ⧸ N) = 0 := by
        rw [← hq]
        show W.p • N.mkQ (y + t • m1) = 0
        rw [← map_smul, hxp, map_zero]
      obtain ⟨f, hf⟩ := hcl t h2
      rw [hq, hf]
      exact Submodule.smul_mem _ f (Submodule.mem_span_singleton_self _)
    · have h1 : H N2 ⊓ LinearMap.ker q = H N := by
        ext x
        constructor
        · rintro ⟨⟨_, h2⟩, h3⟩
          exact ⟨(Submodule.Quotient.mk_eq_zero N).1 h3, h2⟩
        · rintro ⟨h2, h3⟩
          exact ⟨⟨hlt.le h2, h3⟩, (Submodule.Quotient.mk_eq_zero N).2 h2⟩
      rw [h1]
      exact hN
  obtain ⟨s, hs⟩ := hN
  refine ⟨s, fun g hg => ?_, fun m hm => ?_⟩
  · have h1 : g ∈ H N := hs ▸ Submodule.subset_span hg
    exact h1.2
  · have h1 : m ∈ Submodule.span ℂ[X] (s : Set M) := by
      rw [hs]; exact ⟨hall m hm, hm⟩
    clear hm
    induction h1 using Submodule.span_induction with
    | mem x hx => exact AddSubgroup.subset_closure ⟨1, x, hx, by simp⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul f x _ hx =>
      have h2 : AddSubgroup.closure
          {x | ∃ (f : ℂ[X]) (g : M), g ∈ s ∧ x = (Polynomial.aeval W.d f) • g} ≤
          (AddSubgroup.closure
            {x | ∃ (f : ℂ[X]) (g : M), g ∈ s ∧ x = (Polynomial.aeval W.d f) • g}).comap
            (DistribSMul.toAddMonoidHom M (aeval W.d f)) := by
        refine (AddSubgroup.closure_le _).2 ?_
        rintro _ ⟨f', g, hg, rfl⟩
        refine AddSubgroup.subset_closure ⟨f * f', g, hg, ?_⟩
        show aeval W.d f • aeval W.d f' • g = _
        rw [map_mul, mul_smul]
      exact h2 hx

end KerFg

end OMA_S

end Part_e1

section Part_f

open OMA.S_mo_127379
open CategoryTheory Abelian
open CategoryTheory Polynomial

namespace OMA_S

section helper3a

variable {A : Type} [CommRing A] [Algebra ℂ A] {δ e : Derivation ℂ A A}
  {T : Type} [Ring T] [Algebra ℂ T]

/-- a derivation applied to the coefficients -/
noncomputable def f_D (δ : Derivation ℂ A A) : A[X] →+ A[X] where
  toFun f := f.sum fun i a => monomial i (δ a)
  map_zero' := by simp
  map_add' f g := Polynomial.sum_add_index f g _ (by simp) (by simp)

theorem f_D_monomial (δ : Derivation ℂ A A) (n : ℕ) (a : A) :
    f_D δ (monomial n a) = monomial n (δ a) := by
  change (monomial n a).sum (fun i a => monomial i (δ a)) = _
  exact Polynomial.sum_monomial_index _ _ (by rw [map_zero, map_zero])

theorem f_D_coeff (δ : Derivation ℂ A A) (f : A[X]) (n : ℕ) :
    (f_D δ f).coeff n = δ (f.coeff n) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    rw [f_D_monomial, coeff_monomial, coeff_monomial]
    split_ifs <;> simp

theorem f_D_mul_map (δ : Derivation ℂ A A) (f : A[X]) (g : ℂ[X]) :
    f_D δ (f * g.map (algebraMap ℂ A)) = f_D δ f * g.map (algebraMap ℂ A) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]
  | monomial m a =>
    induction g using Polynomial.induction_on' with
    | add p q hp hq => simp only [Polynomial.map_add, mul_add, map_add, hp, hq]
    | monomial n c =>
      rw [Polynomial.map_monomial, monomial_mul_monomial, f_D_monomial, f_D_monomial,
        monomial_mul_monomial]
      congr 1
      rw [Derivation.leibniz, Derivation.map_algebraMap]
      simp [mul_comm]

theorem f_D_C_mul (δ : Derivation ℂ A A) (a : A) (f : A[X]) :
    f_D δ (C a * f) = C a * f_D δ f + C (δ a) * f := by
  ext n
  simp only [f_D_coeff, coeff_C_mul, coeff_add, Derivation.leibniz, smul_eq_mul]
  ring

theorem f_D_map (δ : Derivation ℂ A A) (g : ℂ[X]) : f_D δ (g.map (algebraMap ℂ A)) = 0 := by
  ext n
  simp [f_D_coeff]

theorem f_const (e : Derivation ℂ A A)
    (hker : ∀ a, e a = 0 → ∃ c : ℂ, a = algebraMap ℂ A c) (f : A[X])
    (hf : f_D e f = 0) : ∃ g : ℂ[X], f = g.map (algebraMap ℂ A) := by
  have h : f ∈ Polynomial.lifts (algebraMap ℂ A) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨c, hc⟩ := hker (f.coeff n) (by rw [← f_D_coeff, hf, coeff_zero])
    exact ⟨c, hc.symm⟩
  obtain ⟨g, hg⟩ := (Polynomial.mem_lifts _).1 h
  exact ⟨g, hg.symm⟩

theorem f_σ_add (W : Weyl δ e T) (f g : A[X]) : W.σ (f + g) = W.σ f + W.σ g :=
  Polynomial.sum_add_index f g _ (by simp) (by simp [add_mul])

theorem f_σ_monomial (W : Weyl δ e T) (n : ℕ) (a : A) :
    W.σ (monomial n a) = W.ι a * W.d ^ n :=
  Polynomial.sum_monomial_index _ _ (by simp)

theorem f_σ_C_mul (W : Weyl δ e T) (a : A) (f : A[X]) : W.σ (C a * f) = W.ι a * W.σ f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, f_σ_add, f_σ_add, hp, hq, mul_add]
  | monomial m b =>
    rw [C_mul_monomial, f_σ_monomial, f_σ_monomial, map_mul, mul_assoc]

theorem f_σ_X_mul (W : Weyl δ e T) (f : A[X]) :
    W.σ (X * f + f_D δ f) = W.d * W.σ f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [f_σ_add W p q, mul_add W.d, ← hp, ← hq, ← f_σ_add, map_add]
    congr 1
    ring
  | monomial m b =>
    rw [X_mul_monomial, f_D_monomial, f_σ_add, f_σ_monomial, f_σ_monomial, f_σ_monomial,
      ← mul_assoc, W.d_ι, add_mul, mul_assoc, ← pow_succ']

theorem f_aeval_p (W : Weyl δ e T) (g : ℂ[X]) :
    W.p * aeval W.d g = aeval W.d g * W.p := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, add_mul, hp, hq]
  | monomial m c =>
    have h : Commute W.p (W.d ^ m) := (show Commute W.p W.d from W.dp.symm).pow_right m
    rw [aeval_monomial, ← mul_assoc, ← Algebra.commutes c W.p, mul_assoc, h.eq, mul_assoc]

theorem f_p_σ (W : Weyl δ e T) (f : A[X]) :
    W.p * W.σ f = W.σ f * W.p + W.σ (f_D e f) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, f_σ_add, f_σ_add, mul_add, add_mul, hp, hq]
    abel
  | monomial m b =>
    have h : Commute W.p (W.d ^ m) := (show Commute W.p W.d from W.dp.symm).pow_right m
    rw [f_D_monomial, f_σ_monomial, f_σ_monomial, ← mul_assoc, W.p_ι, add_mul, mul_assoc, h.eq,
      mul_assoc]

theorem f_σ_mul_aeval (W : Weyl δ e T) (f : A[X]) (g : ℂ[X]) :
    W.σ (f * g.map (algebraMap ℂ A)) = W.σ f * aeval W.d g := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, f_σ_add, f_σ_add, hp, hq, add_mul]
  | monomial m a =>
    induction g using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, mul_add, f_σ_add, hp, hq, map_add, mul_add]
    | monomial n c =>
      rw [Polynomial.map_monomial, monomial_mul_monomial, f_σ_monomial, f_σ_monomial,
        aeval_monomial, map_mul, AlgHom.commutes, pow_add, ← mul_assoc, ← mul_assoc,
        mul_assoc (W.ι a) (W.d ^ m) (algebraMap ℂ T c), ← Algebra.commutes c (W.d ^ m),
        ← mul_assoc]

theorem f_σ_map (W : Weyl δ e T) (g : ℂ[X]) :
    W.σ (g.map (algebraMap ℂ A)) = aeval W.d g := by
  have h := f_σ_mul_aeval W 1 g
  have h1 : W.σ (1 : A[X]) = 1 := by
    have := f_σ_monomial W 0 1
    simpa using this
  rwa [one_mul, h1, one_mul] at h

theorem f_sym_ex (W : Weyl δ e T) (hN : W.NF) (t : T) :
    ∃ f : A[X], ∃ u : T, t = u * W.p + W.σ f := by
  obtain ⟨u, f, h⟩ := hN.exL t
  exact ⟨f, u, h⟩

theorem f_sym_unique (W : Weyl δ e T) (hN : W.NF) {u v : T} {f g : A[X]}
    (h : u * W.p + W.σ f = v * W.p + W.σ g) : f = g := by
  have hσ : W.σ (f - g) = W.σ f - W.σ g := by
    have := f_σ_add W (f - g) g
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have := (hN.uniqL (u - v) (f - g) (by
    rw [hσ, sub_mul]
    calc u * W.p - v * W.p + (W.σ f - W.σ g)
        = (u * W.p + W.σ f) - (v * W.p + W.σ g) := by abel
      _ = 0 := by rw [h, sub_self])).2
  exact sub_eq_zero.1 this

/-- the coefficient vector of `t` modulo `T p` -/
noncomputable def f_sym (W : Weyl δ e T) (hN : W.NF) : T →+ A[X] where
  toFun t := (f_sym_ex W hN t).choose
  map_zero' := by
    obtain ⟨u, h⟩ := (f_sym_ex W hN 0).choose_spec
    refine f_sym_unique W hN (u := u) (v := 0) ?_
    rw [← h]
    simp [Weyl.σ]
  map_add' s t := by
    obtain ⟨u, h⟩ := (f_sym_ex W hN (s + t)).choose_spec
    obtain ⟨v, hv⟩ := (f_sym_ex W hN s).choose_spec
    obtain ⟨w, hw⟩ := (f_sym_ex W hN t).choose_spec
    refine f_sym_unique W hN (u := u) (v := v + w) ?_
    rw [← h, f_σ_add, add_mul]
    nth_rw 1 [hv, hw]
    abel

theorem f_sym_spec (W : Weyl δ e T) (hN : W.NF) (t : T) :
    ∃ u : T, t = u * W.p + W.σ (f_sym W hN t) :=
  (f_sym_ex W hN t).choose_spec

theorem f_sym_eq (W : Weyl δ e T) (hN : W.NF) {t u : T} {f : A[X]}
    (h : t = u * W.p + W.σ f) : f_sym W hN t = f := by
  obtain ⟨v, hv⟩ := f_sym_spec W hN t
  exact f_sym_unique W hN (hv.symm.trans h)

theorem f_sym_σ (W : Weyl δ e T) (hN : W.NF) (f : A[X]) : f_sym W hN (W.σ f) = f :=
  f_sym_eq W hN (u := 0) (by simp)

theorem f_sym_p (W : Weyl δ e T) (hN : W.NF) (u : T) : f_sym W hN (u * W.p) = 0 :=
  f_sym_eq W hN (u := u) (by simp [Weyl.σ])

theorem f_sym_eq_zero (W : Weyl δ e T) (hN : W.NF) (t : T) :
    f_sym W hN t = 0 ↔ ∃ u, t = u * W.p := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := f_sym_spec W hN t
    rw [h] at hu
    exact ⟨u, by simpa [Weyl.σ] using hu⟩
  · rintro ⟨u, rfl⟩
    exact f_sym_p W hN u

theorem f_sym_ι_mul (W : Weyl δ e T) (hN : W.NF) (a : A) (t : T) :
    f_sym W hN (W.ι a * t) = C a * f_sym W hN t := by
  obtain ⟨u, hu⟩ := f_sym_spec W hN t
  refine f_sym_eq W hN (u := W.ι a * u) ?_
  rw [f_σ_C_mul, mul_assoc, ← mul_add, ← hu]

theorem f_sym_d_mul (W : Weyl δ e T) (hN : W.NF) (t : T) :
    f_sym W hN (W.d * t) = X * f_sym W hN t + f_D δ (f_sym W hN t) := by
  obtain ⟨u, hu⟩ := f_sym_spec W hN t
  refine f_sym_eq W hN (u := W.d * u) ?_
  rw [f_σ_X_mul, mul_assoc, ← mul_add, ← hu]

theorem f_sym_p_mul (W : Weyl δ e T) (hN : W.NF) (t : T) :
    f_sym W hN (W.p * t) = f_D e (f_sym W hN t) := by
  obtain ⟨u, hu⟩ := f_sym_spec W hN t
  refine f_sym_eq W hN (u := W.p * u + W.σ (f_sym W hN t)) ?_
  rw [add_mul, add_assoc, ← f_p_σ, mul_assoc, ← mul_add, ← hu]

theorem f_sym_mul_aeval (W : Weyl δ e T) (hN : W.NF) (t : T) (g : ℂ[X]) :
    f_sym W hN (t * aeval W.d g) = f_sym W hN t * g.map (algebraMap ℂ A) := by
  obtain ⟨u, hu⟩ := f_sym_spec W hN t
  refine f_sym_eq W hN (u := u * aeval W.d g) ?_
  rw [f_σ_mul_aeval, mul_assoc, ← f_aeval_p, ← mul_assoc, ← add_mul, ← hu]

theorem f_sym_aeval (W : Weyl δ e T) (hN : W.NF) (g : ℂ[X]) :
    f_sym W hN (aeval W.d g) = g.map (algebraMap ℂ A) := by
  rw [← f_σ_map, f_sym_σ]

theorem f_up_mem (W : Weyl δ e T) (u : T) : u * W.p ∈ idl W.p := ⟨W.p * u, by rw [mul_assoc]⟩

theorem f_aeval_mem (W : Weyl δ e T) (g : ℂ[X]) : aeval W.d g ∈ idl W.p :=
  ⟨aeval W.d g, f_aeval_p W g⟩

theorem f_mem_idl (W : Weyl δ e T) (hN : W.NF) (t : T) :
    t ∈ idl W.p ↔ f_D e (f_sym W hN t) = 0 := by
  rw [← f_sym_p_mul, f_sym_eq_zero]
  rfl

theorem f_mem_form {π : A} (hG : Good δ e π) (W : Weyl δ e T) (hN : W.NF) {t : T}
    (ht : t ∈ idl W.p) : ∃ (u : T) (f : ℂ[X]), t = u * W.p + aeval W.d f := by
  obtain ⟨g, hg⟩ := f_const e hG.ker _ ((f_mem_idl W hN t).1 ht)
  obtain ⟨u, hu⟩ := f_sym_spec W hN t
  exact ⟨u, g, by rw [← f_σ_map, ← hg, ← hu]⟩

theorem f_cancel [IsDomain A] (W : Weyl δ e T) (hN : W.NF) {t : T} {g : ℂ[X]} (hg : g ≠ 0)
    (h : t * aeval W.d g ∈ idl W.p) : t ∈ idl W.p := by
  rw [f_mem_idl W hN, f_sym_mul_aeval, f_D_mul_map] at h
  rw [f_mem_idl W hN]
  refine (mul_eq_zero.1 h).resolve_right ?_
  rwa [Polynomial.map_eq_zero]

theorem f_sym_dvd (W : Weyl δ e T) (hN : W.NF) (t : T) (g : ℂ[X]) :
    g.map (algebraMap ℂ A) ∣ f_sym W hN t ↔ ∃ v u : T, t = v * aeval W.d g + u * W.p := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨u, hu⟩ := f_sym_spec W hN t
    refine ⟨W.σ q, u, ?_⟩
    rw [← f_σ_mul_aeval, mul_comm q, ← hq, add_comm, ← hu]
  · rintro ⟨v, u, rfl⟩
    rw [map_add, f_sym_mul_aeval, f_sym_p, add_zero]
    exact dvd_mul_left _ _

end helper3a

end OMA_S

namespace OMA_S

open OMA_Hom

section helper3b

variable {R : Type} [Ring R]

theorem f_pd_quot {V P L : Type} [AddCommGroup V] [AddCommGroup P] [AddCommGroup L]
    [Module R V] [Module R P] [Module R L]
    (q : L →ₗ[R] P) (hq : Function.Surjective q) (i : L →ₗ[R] V) (A B : Submodule R V)
    (hAB : A ≤ B) (hi : ∀ l, i l ∈ B) (hB : ∀ v ∈ B, ∃ l, v - i l ∈ A)
    (hk : ∀ l, i l ∈ A ↔ q l = 0) {n : ℕ}
    (hP : HasProjectiveDimensionLE (ModuleCat.of R P) n)
    (hA : HasProjectiveDimensionLE (ModuleCat.of R (V ⧸ A)) (n + 1)) :
    HasProjectiveDimensionLE (ModuleCat.of R (V ⧸ B)) (n + 1) := by
  have hker : LinearMap.ker q ≤ LinearMap.ker (A.mkQ.comp i) := fun l hl => by
    rw [LinearMap.mem_ker] at hl ⊢
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact (hk l).2 hl
  let f : P →ₗ[R] (V ⧸ A) := ((LinearMap.ker q).liftQ (A.mkQ.comp i) hker).comp
    (q.quotKerEquivOfSurjective hq).symm.toLinearMap
  have hf : ∀ l, f (q l) = A.mkQ (i l) := by
    intro l
    have h1 : (q.quotKerEquivOfSurjective hq).symm (q l) = (LinearMap.ker q).mkQ l := by
      rw [LinearEquiv.symm_apply_eq]
      rfl
    change (LinearMap.ker q).liftQ (A.mkQ.comp i) hker
      ((q.quotKerEquivOfSurjective hq).symm (q l)) = _
    rw [h1]
    rfl
  refine hasPD_X₃_of_exact f (Submodule.factor hAB) ?_ ?_ ?_ hP hA
  · rw [injective_iff_map_eq_zero]
    intro p hp
    obtain ⟨l, rfl⟩ := hq p
    rw [hf, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hp
    exact (hk l).1 hp
  · intro x
    obtain ⟨v, rfl⟩ := B.mkQ_surjective x
    exact ⟨A.mkQ v, rfl⟩
  · intro x
    obtain ⟨v, rfl⟩ := A.mkQ_surjective x
    have h2 : Submodule.factor hAB (A.mkQ v) = B.mkQ v := rfl
    rw [h2, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hv
      obtain ⟨l, hl⟩ := hB v hv
      refine ⟨q l, ?_⟩
      rw [hf]
      exact ((Submodule.Quotient.eq A).2 hl).symm
    · rintro ⟨p, hp⟩
      obtain ⟨l, rfl⟩ := hq p
      rw [hf] at hp
      have h3 := (Submodule.Quotient.eq A).1 hp
      have h4 := B.sub_mem (hi l) (hAB h3)
      rwa [sub_sub_cancel] at h4

theorem f_pd_pi {n : ℕ} : ∀ (k : ℕ) (M : Fin k → Type) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)], (∀ i, HasProjectiveDimensionLE (ModuleCat.of R (M i)) n) →
    HasProjectiveDimensionLE (ModuleCat.of R (∀ i, M i)) n := by
  intro k
  induction k with
  | zero =>
    intro M _ _ _
    have hz : Limits.IsZero (ModuleCat.of R (∀ i, M i)) :=
      ModuleCat.isZero_iff_subsingleton.2 inferInstance
    have := hz.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge _ 0 (n + 1) (Nat.zero_le _)
  | succ k ih =>
    intro M _ _ hM
    refine hasPD_X₂_of_exact (LinearMap.single R M 0)
      (LinearMap.pi fun j : Fin k => LinearMap.proj j.succ) ?_ ?_ ?_ (hM 0)
      (ih (fun j => M j.succ) fun j => hM j.succ)
    · exact Pi.single_injective (0 : Fin (k + 1))
    · intro v
      exact ⟨Fin.cons (α := M) 0 v, by funext i; rfl⟩
    · intro v
      constructor
      · intro hv
        refine ⟨v 0, ?_⟩
        funext i
        refine Fin.cases ?_ ?_ i
        · exact Pi.single_eq_same 0 (v 0)
        · intro j
          have hj : v j.succ = 0 := congrFun hv j
          rw [hj]
          exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) (v 0)
      · rintro ⟨m, rfl⟩
        funext j
        exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) m

theorem f_pd_ideal (J : Ideal R) (hJ : HasProjectiveDimensionLE (ModuleCat.of R J) 1) :
    HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ J)) 2 := by
  refine hasPD_X₃_of_exact J.subtype J.mkQ J.injective_subtype (Submodule.mkQ_surjective J) ?_ hJ
    (hasPD_mono (Nat.zero_le _) (hasPD_zero_of_projective (R := R) (M := R)))
  intro r
  constructor
  · intro hr
    exact ⟨⟨r, (Submodule.Quotient.mk_eq_zero J).1 hr⟩, rfl⟩
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero J).2 hx

/-- the kernel of a map from a finite free module to the ring is projective in global dimension 2 -/
theorem f_pd_ker (gl : ∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M 2) {b : ℕ}
    (Ψ : (Fin b → R) →ₗ[R] R) :
    HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.ker Ψ)) 0 := by
  have hR : HasProjectiveDimensionLE (ModuleCat.of R R) 0 := hasPD_zero_of_projective
  have h1 : HasProjectiveDimensionLE (ModuleCat.of R (LinearMap.range Ψ)) 1 :=
    hasPD_X₁_of_exact (LinearMap.range Ψ).subtype (LinearMap.range Ψ).mkQ
      (Submodule.injective_subtype _) (Submodule.mkQ_surjective _)
      (LinearMap.exact_subtype_mkQ _) (hasPD_mono (Nat.zero_le _) hR) (gl _)
  refine hasPD_X₁_of_exact (LinearMap.ker Ψ).subtype Ψ.rangeRestrict
    (Submodule.injective_subtype _) Ψ.surjective_rangeRestrict ?_ (hasPD_fin_fun hR b) h1
  intro x
  constructor
  · intro hx
    exact ⟨⟨x, LinearMap.mem_ker.2 (congrArg Subtype.val hx)⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact Subtype.ext (LinearMap.mem_ker.1 y.2)

end helper3b

end OMA_S

namespace OMA_S

section helper3c

theorem f_smith {b : ℕ} (N : Submodule ℂ[X] (Fin b → ℂ[X])) :
    ∃ (B : Module.Basis (Fin b) ℂ[X] (Fin b → ℂ[X])) (g : Fin b → ℂ[X]),
      (∀ i, g i = 0 ∨ (g i).Monic) ∧ ∀ m, m ∈ N ↔ ∀ i, g i ∣ B.repr m i := by
  classical
  obtain ⟨n, snf⟩ := Submodule.smithNormalForm (Pi.basisFun ℂ[X] (Fin b)) N
  let g0 : Fin b → ℂ[X] := fun k => if h : ∃ i, snf.f i = k then snf.a h.choose else 0
  have hg0 : ∀ i, g0 (snf.f i) = snf.a i := by
    intro i
    have h : ∃ j, snf.f j = snf.f i := ⟨i, rfl⟩
    have h1 : g0 (snf.f i) = snf.a h.choose := dif_pos h
    rw [h1, snf.f.injective h.choose_spec]
  have hg1 : ∀ k, k ∉ Set.range snf.f → g0 k = 0 := fun k hk => dif_neg hk
  refine ⟨snf.bM, fun k => normalize (g0 k), ?_, ?_⟩
  · intro k
    by_cases h : g0 k = 0
    · left
      simp only [h, normalize_zero]
    · right
      exact Polynomial.monic_normalize h
  · intro m
    simp only [normalize_dvd_iff]
    constructor
    · intro hm k
      by_cases hk : k ∈ Set.range snf.f
      · obtain ⟨i, rfl⟩ := hk
        rw [hg0]
        have h1 : snf.bM.repr m (snf.f i) = snf.bN.repr (snf.a i • ⟨m, hm⟩) i :=
          snf.repr_apply_embedding_eq_repr_smul ⟨m, hm⟩
        rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul]
        exact dvd_mul_right _ _
      · have h1 : snf.bM.repr m k = 0 := snf.repr_eq_zero_of_notMem_range ⟨m, hm⟩ hk
        rw [h1]
        exact dvd_zero _
    · intro h
      rw [← snf.bM.sum_repr m]
      refine N.sum_mem fun k _ => ?_
      by_cases hk : k ∈ Set.range snf.f
      · obtain ⟨i, rfl⟩ := hk
        obtain ⟨c, hc⟩ := h (snf.f i)
        rw [hg0] at hc
        rw [hc, mul_comm, mul_smul, ← snf.snf]
        exact N.smul_mem _ (snf.bN i).2
      · have h1 := h k
        rw [hg1 k hk, zero_dvd_iff] at h1
        rw [h1, zero_smul]
        exact N.zero_mem

variable {A : Type} [CommRing A] [Algebra ℂ A] {δ e : Derivation ℂ A A}
  {T : Type} [Ring T] [Algebra ℂ T]

/-- the combination of the `j i` with coefficients in `ℂ[d]` -/
noncomputable def f_φ (W : Weyl δ e T) {b : ℕ} (j : Fin b → T) : (Fin b → ℂ[X]) →+ T where
  toFun f := ∑ i, aeval W.d (f i) * j i
  map_zero' := by simp
  map_add' f g := by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

theorem f_φ_apply (W : Weyl δ e T) {b : ℕ} (j : Fin b → T) (f : Fin b → ℂ[X]) :
    f_φ W j f = ∑ i, aeval W.d (f i) * j i := rfl

theorem f_φ_smul (W : Weyl δ e T) {b : ℕ} (j : Fin b → T) (h : ℂ[X]) (f : Fin b → ℂ[X]) :
    f_φ W j (h • f) = aeval W.d h * f_φ W j f := by
  rw [f_φ_apply, f_φ_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]

theorem f_φ_single (W : Weyl δ e T) {b : ℕ} (j : Fin b → T) (i : Fin b) :
    f_φ W j (Pi.single i 1) = j i := by
  rw [f_φ_apply, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, map_one, one_mul]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, map_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem f_gens (W : Weyl δ e T) [IsNoetherianRing (idl W.p)] (J : Ideal (idl W.p))
    (I : Submodule T T) :
    ∃ (b : ℕ) (j : Fin b → idl W.p) (g : Fin b → ℂ[X]),
      Submodule.span (idl W.p) (Set.range j) = J ∧ (∀ i, g i = 0 ∨ (g i).Monic) ∧
      ∀ f : Fin b → ℂ[X], (∑ i, aeval W.d (f i) * (j i : T)) ∈ I ↔ ∀ i, g i ∣ f i := by
  obtain ⟨b, j0, hj0⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian J)
  let φ := f_φ W (fun i => (j0 i : T))
  let N : Submodule ℂ[X] (Fin b → ℂ[X]) :=
    { carrier := {f | φ f ∈ I}
      add_mem' := by
        intro f g hf hg
        change φ (f + g) ∈ I
        rw [map_add]
        exact I.add_mem hf hg
      zero_mem' := by
        change φ 0 ∈ I
        rw [map_zero]
        exact I.zero_mem
      smul_mem' := by
        intro h f hf
        change φ (h • f) ∈ I
        rw [show φ (h • f) = aeval W.d h * φ f from f_φ_smul W _ h f]
        exact I.smul_mem _ hf }
  obtain ⟨B, g, hg, hN⟩ := f_smith N
  let j : Fin b → idl W.p := fun k => ∑ i, ⟨aeval W.d (B k i), f_aeval_mem W _⟩ * j0 i
  have hj : ∀ k, (j k : T) = φ (B k) := by
    intro k
    change ((∑ i, ⟨aeval W.d (B k i), f_aeval_mem W _⟩ * j0 i : idl W.p) : T) = _
    rw [AddSubmonoidClass.coe_finsetSum]
    rfl
  have hsum : ∀ f : Fin b → ℂ[X], ∑ k, aeval W.d (f k) * (j k : T) = φ (∑ k, f k • B k) := by
    intro f
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hj]
    exact (f_φ_smul W _ (f k) (B k)).symm
  refine ⟨b, j, g, le_antisymm ?_ ?_, hg, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine J.sum_mem fun i _ => J.mul_mem_left _ ?_
    rw [← hj0]
    exact Submodule.subset_span ⟨i, rfl⟩
  · rw [← hj0, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : j0 i = ∑ k, (⟨aeval W.d (B.repr (Pi.single i 1) k), f_aeval_mem W _⟩ : idl W.p) •
        j k := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      change (j0 i : T) = ∑ k, aeval W.d (B.repr (Pi.single i 1) k) * (j k : T)
      rw [hsum, B.sum_repr]
      exact (f_φ_single W (fun i => (j0 i : T)) i).symm
    rw [h1]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro f
    rw [hsum]
    have h1 : φ (∑ k, f k • B k) ∈ I ↔ (∑ k, f k • B k) ∈ N := Iff.rfl
    rw [h1, hN, B.repr_sum_self]

end helper3c

end OMA_S

namespace OMA_S

section helper3d

variable {A : Type} [CommRing A] [Algebra ℂ A] {δ e : Derivation ℂ A A} {π : A} {b : ℕ}

/-- closure properties of the image of a submodule of `T ^ b` in `A[X] ^ b` -/
structure f_Stable (δ e : Derivation ℂ A A) (g : Fin b → ℂ[X])
    (Y : AddSubgroup (Fin b → A[X])) : Prop where
  hg : ∀ i, g i = 0 ∨ (g i).Monic
  hC : ∀ (a : A), ∀ y ∈ Y, (fun i => C a * y i) ∈ Y
  hX : ∀ y ∈ Y, (fun i => X * y i + f_D δ (y i)) ∈ Y
  he : ∀ y ∈ Y, (fun i => f_D e (y i)) ∈ Y
  hY : ∀ f : Fin b → ℂ[X], (fun i => (f i).map (algebraMap ℂ A)) ∈ Y ↔ ∀ i, g i ∣ f i

theorem f_e_pow (hG : Good δ e π) (n : ℕ) : ∃ w, e (π ^ n) = π ^ n * w := by
  obtain ⟨r, hr⟩ := hG.eπ
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨π * r + w, ?_⟩
    rw [pow_succ, Derivation.leibniz, hw, hr]
    simp only [smul_eq_mul]
    ring

theorem f_δ_pow (δ : Derivation ℂ A A) (π : A) (n : ℕ) :
    δ (π ^ (n + 1)) = π ^ n * (((n + 1 : ℕ) : A) * δ π) := by
  rw [Derivation.leibniz_pow]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_sub_cancel]
  ring

theorem f_δ_pow' (δ : Derivation ℂ A A) (π : A) (n : ℕ) :
    π * δ (π ^ n) = π ^ n * ((n : A) * δ π) := by
  cases n with
  | zero => simp
  | succ n => rw [f_δ_pow]; ring

theorem f_core1 [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π)
    {g : Fin b → ℂ[X]} {Y : AddSubgroup (Fin b → A[X])} (hS : f_Stable δ e g Y) :
    ∀ (N : ℕ) (y : Fin b → A[X]), y ∈ Y →
      (∀ i k, (g i).natDegree ≤ k → (y i).coeff k = 0) → y ≠ 0 →
      ∑ i, (y i).support.card ≤ N →
      ∃ (n : ℕ) (z : Fin b → ℂ[X]), z ≠ 0 ∧
        (∀ i k, (g i).natDegree ≤ k → (z i).coeff k = 0) ∧
        (fun i => C (π ^ n) * (z i).map (algebraMap ℂ A)) ∈ Y := by
  classical
  intro N
  induction N with
  | zero =>
    intro y _ _ h0 hc
    exfalso
    apply h0
    funext i
    have h1 : ∑ i, (y i).support.card = 0 := Nat.le_zero.1 hc
    have h2 := (Finset.sum_eq_zero_iff.1 h1) i (Finset.mem_univ i)
    exact Polynomial.support_eq_empty.1 (Finset.card_eq_zero.1 h2)
  | succ N ih =>
    intro y hy hr h0 hcard
    have hex : ∃ n, ∃ (i : Fin b) (k : ℕ) (u : Aˣ), (y i).coeff k = u * π ^ n := by
      by_contra hcon
      apply h0
      funext i
      ext k
      rw [Pi.zero_apply, coeff_zero]
      by_contra hk
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hk hG.irr
      exact hcon ⟨n, i, k, u, hu⟩
    obtain ⟨n, ⟨i0, k0, u, hu⟩, hmin⟩ : ∃ n, (∃ (i : Fin b) (k : ℕ) (u : Aˣ),
        (y i).coeff k = u * π ^ n) ∧ ∀ m, (∃ (i : Fin b) (k : ℕ) (u : Aˣ),
        (y i).coeff k = u * π ^ m) → n ≤ m :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min' hex hm⟩
    have hpn : π ^ n ≠ 0 := pow_ne_zero n hG.irr.ne_zero
    have hdiv : ∀ i k, ∃ c, (y i).coeff k = π ^ n * c := by
      intro i k
      by_cases hk : (y i).coeff k = 0
      · exact ⟨0, by rw [hk, mul_zero]⟩
      · obtain ⟨m, v, hv⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hk hG.irr
        have hnm := hmin m ⟨i, k, v, hv⟩
        refine ⟨v * π ^ (m - n), ?_⟩
        rw [hv, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hnm]
    choose c hc using hdiv
    obtain ⟨w, hw⟩ := f_e_pow hG n
    have hc0 : ∀ i k, (y i).coeff k = 0 → c i k = 0 := by
      intro i k h
      rw [hc] at h
      exact (mul_eq_zero.1 h).resolve_left hpn
    have hc1 : c i0 k0 = u := by
      have h1 := hc i0 k0
      rw [hu, mul_comm] at h1
      exact (mul_left_cancel₀ hpn h1).symm
    have hy1 := hS.hC (↑u⁻¹ : A) y hy
    have hy2 := Y.sub_mem (hS.he _ hy1) (hS.hC w _ hy1)
    have h2c : ∀ i k, (((fun i => f_D e (C (↑u⁻¹ : A) * y i)) -
        fun i => C w * (C (↑u⁻¹ : A) * y i) : Fin b → A[X]) i).coeff k =
        π ^ n * e (↑u⁻¹ * c i k) := by
      intro i k
      rw [Pi.sub_apply, coeff_sub, f_D_coeff, coeff_C_mul, coeff_C_mul, coeff_C_mul, hc,
        mul_left_comm (↑u⁻¹ : A) (π ^ n) (c i k), Derivation.leibniz, hw]
      simp only [smul_eq_mul]
      ring
    by_cases h2 : ((fun i => f_D e (C (↑u⁻¹ : A) * y i)) -
        fun i => C w * (C (↑u⁻¹ : A) * y i) : Fin b → A[X]) = 0
    · have hcc : ∀ i k, ∃ q : ℂ, ↑u⁻¹ * c i k = algebraMap ℂ A q := by
        intro i k
        apply hG.ker
        have h3 := h2c i k
        rw [h2, Pi.zero_apply, coeff_zero] at h3
        exact (mul_eq_zero.1 h3.symm).resolve_left hpn
      choose q hq using hcc
      have hzc : ∀ i k, (∑ k ∈ Finset.range (g i).natDegree, monomial k (q i k)).coeff k =
          if k < (g i).natDegree then q i k else 0 := by
        intro i k
        rw [finsetSum_coeff]
        simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
      have hy1z : (fun i => C (↑u⁻¹ : A) * y i) = fun i => C (π ^ n) *
          (∑ k ∈ Finset.range (g i).natDegree, monomial k (q i k)).map (algebraMap ℂ A) := by
        funext i
        ext k
        rw [coeff_C_mul, coeff_C_mul, coeff_map, hzc]
        split_ifs with hk
        · rw [← hq, hc]; ring
        · rw [hr i k (not_lt.1 hk)]; simp
      refine ⟨n, fun i => ∑ k ∈ Finset.range (g i).natDegree, monomial k (q i k), ?_, ?_, ?_⟩
      · intro hz
        have h3 := congrFun hy1z i0
        have h4 := congrFun hz i0
        simp only [Pi.zero_apply] at h4
        rw [h4, Polynomial.map_zero, mul_zero] at h3
        have h5 := congrArg (fun f : A[X] => f.coeff k0) h3
        simp only [coeff_C_mul, coeff_zero, hu] at h5
        rw [← mul_assoc, Units.inv_mul, one_mul] at h5
        exact hpn h5
      · intro i k hk
        simp only [hzc, not_lt.2 hk, if_false]
      · rw [← hy1z]
        exact hy1
    · refine ih _ hy2 ?_ h2 ?_
      · intro i k hk
        rw [h2c, hc0 i k (hr i k hk)]
        simp
      · have hsub : ∀ i, (((fun i => f_D e (C (↑u⁻¹ : A) * y i)) -
            fun i => C w * (C (↑u⁻¹ : A) * y i) : Fin b → A[X]) i).support ⊆ (y i).support := by
          intro i k hk
          rw [mem_support_iff] at hk ⊢
          intro h
          apply hk
          rw [h2c, hc0 i k h]
          simp
        have hlt : ∑ i, (((fun i => f_D e (C (↑u⁻¹ : A) * y i)) -
            fun i => C w * (C (↑u⁻¹ : A) * y i) : Fin b → A[X]) i).support.card <
            ∑ i, (y i).support.card := by
          refine Finset.sum_lt_sum (fun i _ => Finset.card_le_card (hsub i))
            ⟨i0, Finset.mem_univ _, Finset.card_lt_card ⟨hsub i0, fun h => ?_⟩⟩
          have hk0 : k0 ∈ (y i0).support := by
            rw [mem_support_iff, hu]
            exact mul_ne_zero u.ne_zero hpn
          have h3 := h hk0
          rw [mem_support_iff, h2c, hc1, Units.inv_mul] at h3
          exact h3 (by simp)
        exact Nat.le_of_lt_succ (hlt.trans_le hcard)

theorem f_core_X {g : Fin b → ℂ[X]} {Y : AddSubgroup (Fin b → A[X])} (hS : f_Stable δ e g Y)
    (m : ℕ) (z : Fin b → ℂ[X]) (l : ℂ)
    (h : (fun i => C (π ^ m) * (z i).map (algebraMap ℂ A)) ∈ Y) :
    (fun i => C (π ^ (m + 1)) * ((X - C l) * z i).map (algebraMap ℂ A)) ∈ Y := by
  have h1 := Y.sub_mem (hS.hC π _ (hS.hX _ h))
    (hS.hC ((m : A) * δ π + π * algebraMap ℂ A l) _ h)
  convert h1 using 1
  funext i
  have h2 : (C π * C (δ (π ^ m)) : A[X]) = C (π ^ m) * (C (m : A) * C (δ π)) := by
    rw [← C_mul, ← C_mul, ← C_mul, f_δ_pow']
  simp only [Pi.sub_apply, f_D_C_mul, f_D_map, mul_zero, zero_add, Polynomial.map_mul,
    Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, C_add, C_mul, pow_succ]
  linear_combination (-(z i).map (algebraMap ℂ A)) * h2

theorem f_core2 {g : Fin b → ℂ[X]} {Y : AddSubgroup (Fin b → A[X])} (hS : f_Stable δ e g Y)
    (n : ℕ) (z : Fin b → ℂ[X]) (hz : z ≠ 0)
    (hr : ∀ i k, (g i).natDegree ≤ k → (z i).coeff k = 0)
    (h : (fun i => C (π ^ n) * (z i).map (algebraMap ℂ A)) ∈ Y) :
    ∃ (m : ℕ) (z' : Fin b → ℂ[X]) (l : ℂ), ¬ (∀ i, g i ∣ z' i) ∧
      (∀ i, g i ∣ (X - C l) * z' i) ∧
      (fun i => C (π ^ m) * (z' i).map (algebraMap ℂ A)) ∈ Y := by
  classical
  have h1 : ¬ ∀ i, g i ∣ z i := by
    intro hd
    apply hz
    funext i
    by_contra hzi
    exact hzi (Polynomial.leadingCoeff_eq_zero.1
      (hr i _ (Polynomial.natDegree_le_of_dvd (hd i) hzi)))
  have key : ∀ (N : ℕ) (G : ℂ[X]), G.natDegree = N → G ≠ 0 → ∀ (m : ℕ) (z' : Fin b → ℂ[X]),
      ¬ (∀ i, g i ∣ z' i) → (∀ i, g i ∣ G * z' i) →
      (fun i => C (π ^ m) * (z' i).map (algebraMap ℂ A)) ∈ Y →
      ∃ (m : ℕ) (z' : Fin b → ℂ[X]) (l : ℂ), ¬ (∀ i, g i ∣ z' i) ∧
        (∀ i, g i ∣ (X - C l) * z' i) ∧
        (fun i => C (π ^ m) * (z' i).map (algebraMap ℂ A)) ∈ Y := by
    intro N
    induction N with
    | zero =>
      intro G hGd hG0 m z' hz' hd _
      exfalso
      apply hz'
      intro i
      have hu : IsUnit G := by
        obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.1 hGd
        rw [← hc]
        refine Polynomial.isUnit_C.2 (IsUnit.mk0 c ?_)
        rintro rfl
        exact hG0 (by rw [← hc, C_0])
      exact (hu.dvd_mul_left).1 (hd i)
    | succ N ih =>
      intro G hGd hG0 m z' hz' hd hmem
      obtain ⟨l, hl⟩ := Complex.exists_root (f := G) (by
        rw [Polynomial.degree_eq_natDegree hG0, hGd]
        exact_mod_cast Nat.succ_pos N)
      obtain ⟨G', hG'⟩ := Polynomial.dvd_iff_isRoot.2 hl
      by_cases hc : ∀ i, g i ∣ (X - C l) * z' i
      · exact ⟨m, z', l, hz', hc, hmem⟩
      · have hG'0 : G' ≠ 0 := by
          rintro rfl
          exact hG0 (by rw [hG', mul_zero])
        refine ih G' ?_ hG'0 (m + 1) (fun i => (X - C l) * z' i) hc ?_
          (f_core_X hS m z' l hmem)
        · rw [hG', Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero l) hG'0,
            Polynomial.natDegree_X_sub_C] at hGd
          omega
        · intro i
          have h2 := hd i
          have h3 : G * z' i = G' * ((X - C l) * z' i) := by
            rw [hG']
            ring
          rw [h3] at h2
          exact h2
  refine key _ (∏ i, if g i = 0 then 1 else g i) rfl ?_ n z h1 ?_ h
  · refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
    split_ifs with hi
    · exact one_ne_zero
    · exact hi
  · intro i
    by_cases hi : g i = 0
    · have hzi : z i = 0 := by
        ext k
        rw [coeff_zero]
        exact hr i k (by rw [hi]; simp)
      rw [hzi, mul_zero]
      exact dvd_zero _
    · refine Dvd.dvd.mul_right ?_ _
      have h3 := Finset.dvd_prod_of_mem (fun i => if g i = 0 then 1 else g i) (Finset.mem_univ i)
      simpa only [hi, if_false] using h3

theorem f_core3 (hG : Good δ e π)
    {g : Fin b → ℂ[X]} {Y : AddSubgroup (Fin b → A[X])} (hS : f_Stable δ e g Y)
    (z : Fin b → ℂ[X]) (l : ℂ) (hl : ∀ i, g i ∣ (X - C l) * z i) :
    ∀ m : ℕ, (fun i => C (π ^ m) * (z i).map (algebraMap ℂ A)) ∈ Y → ∀ i, g i ∣ z i := by
  intro m
  induction m with
  | zero =>
    intro h
    refine (hS.hY z).1 ?_
    simpa using h
  | succ m ih =>
    intro h
    apply ih
    have hu : IsUnit (((m + 1 : ℕ) : A) * δ π) := by
      refine IsUnit.mul ?_ hG.δπ
      have h1 : ((m + 1 : ℕ) : A) = algebraMap ℂ A ((m + 1 : ℕ) : ℂ) :=
        (map_natCast (algebraMap ℂ A) (m + 1)).symm
      rw [h1]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero m))).map _
    obtain ⟨v, hv⟩ := hu
    have h2 := (hS.hY _).2 hl
    have h3 := Y.sub_mem (Y.sub_mem (hS.hX _ h) (hS.hC (π ^ (m + 1)) _ h2))
      (hS.hC (algebraMap ℂ A l) _ h)
    have h4 := hS.hC (↑v⁻¹ : A) _ h3
    convert h4 using 1
    funext i
    have h5 : (C (↑v⁻¹ : A) * C (δ (π ^ (m + 1))) : A[X]) = C (π ^ m) := by
      rw [← C_mul, f_δ_pow, ← hv, mul_left_comm, Units.inv_mul, mul_one]
    simp only [Pi.sub_apply, f_D_C_mul, f_D_map, mul_zero, zero_add, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    linear_combination (-(z i).map (algebraMap ℂ A)) * h5

theorem f_core4 [Nontrivial A] {g : Fin b → ℂ[X]} {Y : AddSubgroup (Fin b → A[X])} (hS : f_Stable δ e g Y)
    (y : Fin b → A[X]) (hy : y ∈ Y) (h0 : ∀ i, g i = 0 → y i = 0) :
    ∃ y' ∈ Y, (∀ i k, (g i).natDegree ≤ k → (y' i).coeff k = 0) ∧
      ∀ i, (g i).map (algebraMap ℂ A) ∣ y i - y' i := by
  classical
  have h1 : ∀ (i : Fin b) (q : A[X]),
      (fun j => if j = i then (g i).map (algebraMap ℂ A) * q else 0) ∈ Y := by
    intro i q
    induction q using Polynomial.induction_on' with
    | add p q hp hq =>
      convert Y.add_mem hp hq using 1
      funext j
      change (if j = i then (g i).map (algebraMap ℂ A) * (p + q) else 0) =
        (if j = i then (g i).map (algebraMap ℂ A) * p else 0) +
        (if j = i then (g i).map (algebraMap ℂ A) * q else 0)
      split_ifs
      · ring
      · simp
    | monomial n a =>
      have h2 := (hS.hY (fun j => if j = i then g i * X ^ n else 0)).2 (by
        intro j
        change g j ∣ if j = i then g i * X ^ n else 0
        split_ifs with hj
        · subst hj
          exact dvd_mul_right _ _
        · exact dvd_zero _)
      convert hS.hC a _ h2 using 1
      funext j
      change (if j = i then (g i).map (algebraMap ℂ A) * monomial n a else 0) =
        C a * (if j = i then g i * X ^ n else 0 : ℂ[X]).map (algebraMap ℂ A)
      split_ifs
      · rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, ← C_mul_X_pow_eq_monomial]
        ring
      · simp
  have h2 : ∀ q : Fin b → A[X], (fun i => (g i).map (algebraMap ℂ A) * q i) ∈ Y := by
    intro q
    have h3 := Y.sum_mem (fun i (_ : i ∈ Finset.univ) => h1 i (q i))
    convert h3 using 1
    funext j
    rw [Finset.sum_apply]
    simp
  have h3 : ∀ i, y i %ₘ (g i).map (algebraMap ℂ A) +
      (g i).map (algebraMap ℂ A) * (y i /ₘ (g i).map (algebraMap ℂ A)) = y i := by
    intro i
    exact Polynomial.modByMonic_add_div _ _
  refine ⟨fun i => y i %ₘ (g i).map (algebraMap ℂ A), ?_, ?_, ?_⟩
  · convert Y.sub_mem hy (h2 fun i => y i /ₘ (g i).map (algebraMap ℂ A)) using 1
    funext i
    rw [Pi.sub_apply]
    exact eq_sub_of_add_eq (h3 i)
  · intro i k hk
    rcases hS.hg i with hi | hi
    · simp [h0 i hi]
    · refine Polynomial.coeff_eq_zero_of_degree_lt ?_
      refine (Polynomial.degree_modByMonic_lt _ (hi.map _)).trans_le ?_
      refine Polynomial.degree_le_natDegree.trans ?_
      exact_mod_cast Polynomial.natDegree_map_le.trans hk
  · intro i
    refine ⟨y i /ₘ (g i).map (algebraMap ℂ A), ?_⟩
    change y i - y i %ₘ (g i).map (algebraMap ℂ A) =
      (g i).map (algebraMap ℂ A) * (y i /ₘ (g i).map (algebraMap ℂ A))
    linear_combination (-1 : A[X]) * h3 i

theorem f_core [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π)
    {g : Fin b → ℂ[X]} {Y : AddSubgroup (Fin b → A[X])} (hS : f_Stable δ e g Y)
    (y : Fin b → A[X]) (hy : y ∈ Y) (h0 : ∀ i, g i = 0 → y i = 0) :
    ∀ i, (g i).map (algebraMap ℂ A) ∣ y i := by
  obtain ⟨y', hy', hr, hd⟩ := f_core4 hS y hy h0
  by_cases h : y' = 0
  · intro i
    have h1 := hd i
    rwa [h, Pi.zero_apply, sub_zero] at h1
  · exfalso
    obtain ⟨n, z, hz, hzr, hzY⟩ := f_core1 hG hS _ y' hy' hr h le_rfl
    obtain ⟨m, z', l, hz', hl, hm⟩ := f_core2 hS n z hz hzr hzY
    exact hz' (f_core3 hG hS z' l hl m hm)

end helper3d

end OMA_S

namespace OMA_S

open OMA_Hom

section helper3e

theorem f_pd_pi_quot {R : Type} [Ring R] {V : Type} [AddCommGroup V] [Module R V] {n k : ℕ}
    (p : Fin k → Submodule R V)
    (h : ∀ i, HasProjectiveDimensionLE (ModuleCat.of R (V ⧸ p i)) n) :
    ∃ P : Submodule R (Fin k → V), (∀ x, x ∈ P ↔ ∀ i, x i ∈ p i) ∧
      HasProjectiveDimensionLE (ModuleCat.of R ((Fin k → V) ⧸ P)) n := by
  let F : (Fin k → V) →ₗ[R] (∀ i, V ⧸ p i) :=
    LinearMap.pi fun i => (p i).mkQ.comp (LinearMap.proj i)
  have hF : Function.Surjective F := by
    intro y
    choose x hx using fun i => (p i).mkQ_surjective (y i)
    exact ⟨x, funext hx⟩
  refine ⟨LinearMap.ker F, ?_, ?_⟩
  · intro x
    rw [LinearMap.mem_ker, funext_iff]
    exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero (p i)
  · exact hasPD_of_linearEquiv (F.quotKerEquivOfSurjective hF).symm (f_pd_pi k _ h)

variable {A : Type} [CommRing A] [Algebra ℂ A] {δ e : Derivation ℂ A A} {π : A}
  {T : Type} [Ring T] [Algebra ℂ T]

theorem f_proj (hG : Good δ e π) (W : Weyl δ e T) : Module.Projective (idl W.p) T := by
  obtain ⟨a, u, hu⟩ := hG.unit
  have h2 : W.ι ↑u⁻¹ * W.ι (e a) = 1 := by rw [← map_mul, ← hu, Units.inv_mul, map_one]
  have h1 : W.ι ↑u⁻¹ * W.p * W.ι a - W.ι (↑u⁻¹ * a) * W.p = 1 := by
    rw [mul_assoc, W.p_ι, mul_add, h2, map_mul, mul_assoc (W.ι ↑u⁻¹) (W.ι a) W.p,
      add_sub_cancel_left]
  let i : T →ₗ[idl W.p] (idl W.p × idl W.p) :=
    { toFun := fun x => (⟨x * W.ι ↑u⁻¹ * W.p, f_up_mem W _⟩,
        ⟨x * W.ι (↑u⁻¹ * a) * W.p, f_up_mem W _⟩)
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (x + y) * W.ι ↑u⁻¹ * W.p = x * W.ι ↑u⁻¹ * W.p + y * W.ι ↑u⁻¹ * W.p
          rw [add_mul, add_mul]
        · change (x + y) * W.ι (↑u⁻¹ * a) * W.p =
            x * W.ι (↑u⁻¹ * a) * W.p + y * W.ι (↑u⁻¹ * a) * W.p
          rw [add_mul, add_mul]
      map_smul' := fun s x => by
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · change (s : T) * x * W.ι ↑u⁻¹ * W.p = (s : T) * (x * W.ι ↑u⁻¹ * W.p)
          simp only [mul_assoc]
        · change (s : T) * x * W.ι (↑u⁻¹ * a) * W.p = (s : T) * (x * W.ι (↑u⁻¹ * a) * W.p)
          simp only [mul_assoc] }
  let r : (idl W.p × idl W.p) →ₗ[idl W.p] T :=
    { toFun := fun y => (y.1 : T) * W.ι a - (y.2 : T)
      map_add' := fun x y => by
        change ((x.1 : T) + (y.1 : T)) * W.ι a - ((x.2 : T) + (y.2 : T)) =
          ((x.1 : T) * W.ι a - (x.2 : T)) + ((y.1 : T) * W.ι a - (y.2 : T))
        rw [add_mul]
        abel
      map_smul' := fun s y => by
        change ((s : T) * (y.1 : T)) * W.ι a - (s : T) * (y.2 : T) =
          (s : T) * ((y.1 : T) * W.ι a - (y.2 : T))
        rw [mul_sub, mul_assoc] }
  exact Module.Projective.of_split i r (LinearMap.ext fun x => by
    change x * W.ι ↑u⁻¹ * W.p * W.ι a - x * W.ι (↑u⁻¹ * a) * W.p = x
    calc x * W.ι ↑u⁻¹ * W.p * W.ι a - x * W.ι (↑u⁻¹ * a) * W.p
        = x * (W.ι ↑u⁻¹ * W.p * W.ι a - W.ι (↑u⁻¹ * a) * W.p) := by
          rw [mul_sub]
          simp only [mul_assoc]
      _ = x := by rw [h1, mul_one])

/-- the idealizer as a submodule of `T` -/
def f_one (p : T) : Submodule (idl p) T where
  carrier := {t | t ∈ idl p}
  add_mem' ha hb := (idl p).add_mem ha hb
  zero_mem' := (idl p).zero_mem
  smul_mem' s _ ht := (idl p).mul_mem s.2 ht

theorem f_pd_one (p : T) [Module.Projective (idl p) T] :
    HasProjectiveDimensionLE (ModuleCat.of (idl p) (T ⧸ f_one p)) 1 := by
  let F : idl p →ₗ[idl p] T :=
    { toFun := fun s => (s : T)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine hasPD_X₃_of_exact F (f_one p).mkQ (fun x y h => Subtype.ext h)
    (Submodule.mkQ_surjective _) ?_ hasPD_zero_of_projective
    (hasPD_mono (Nat.zero_le _) hasPD_zero_of_projective)
  intro x
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx
    exact ⟨⟨x, hx⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact s.2

/-- right multiplication -/
def f_rmul (S : Subring T) (x : T) : T →ₗ[S] T where
  toFun t := t * x
  map_add' a b := add_mul a b x
  map_smul' s t := mul_assoc (s : T) t x

/-- `T g(d) + S` -/
def f_Cg (W : Weyl δ e T) (g : ℂ[X]) : Submodule (idl W.p) T where
  carrier := {t | ∃ v, t - v * aeval W.d g ∈ idl W.p}
  add_mem' := by
    rintro a b ⟨v, hv⟩ ⟨w, hw⟩
    refine ⟨v + w, ?_⟩
    have h := (idl W.p).add_mem hv hw
    convert h using 1
    rw [add_mul]
    abel
  zero_mem' := ⟨0, by rw [zero_mul, sub_zero]; exact (idl W.p).zero_mem⟩
  smul_mem' := by
    rintro s t ⟨v, hv⟩
    refine ⟨s * v, ?_⟩
    have h := (idl W.p).mul_mem s.2 hv
    convert h using 1
    change (s : T) * t - (s : T) * v * aeval W.d g = (s : T) * (t - v * aeval W.d g)
    rw [mul_sub, mul_assoc]

theorem f_pd_Cg [IsDomain A] (W : Weyl δ e T) (hN : W.NF) [Module.Projective (idl W.p) T]
    (g : ℂ[X]) : HasProjectiveDimensionLE (ModuleCat.of (idl W.p) (T ⧸ f_Cg W g)) 2 := by
  have h1 := f_pd_one W.p
  by_cases hg : g = 0
  · have h : f_Cg W g = f_one W.p := by
      ext t
      constructor
      · rintro ⟨v, hv⟩
        rw [hg, map_zero, mul_zero, sub_zero] at hv
        exact hv
      · intro ht
        exact ⟨0, by rw [zero_mul, sub_zero]; exact ht⟩
    rw [h]
    exact hasPD_mono (by norm_num) h1
  · refine f_pd_quot (f_one W.p).mkQ (Submodule.mkQ_surjective _) (f_rmul _ (aeval W.d g))
      (f_one W.p) (f_Cg W g) ?_ ?_ (fun v hv => hv) ?_ h1 (hasPD_mono (by norm_num) h1)
    · intro t ht
      exact ⟨0, by rw [zero_mul, sub_zero]; exact ht⟩
    · intro l
      refine ⟨l, ?_⟩
      change l * aeval W.d g - l * aeval W.d g ∈ idl W.p
      rw [sub_self]
      exact (idl W.p).zero_mem
    · intro l
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      constructor
      · intro hl
        exact f_cancel W hN hg hl
      · intro hl
        exact (idl W.p).mul_mem hl (f_aeval_mem W g)

/-- the relation submodule attached to the generators -/
structure f_Rel (W : Weyl δ e T) {b : ℕ} (g : Fin b → ℂ[X]) (W0 : Submodule T (Fin b → T)) :
    Prop where
  hg : ∀ i, g i = 0 ∨ (g i).Monic
  hp : ∀ u : Fin b → T, (fun i => u i * W.p) ∈ W0
  h2 : ∀ f : Fin b → ℂ[X], (fun i => aeval W.d (f i)) ∈ W0 ↔ ∀ i, g i ∣ f i

/-- `W0 + S ^ b` -/
def f_B (W : Weyl δ e T) {b : ℕ} (W0 : Submodule T (Fin b → T)) :
    Submodule (idl W.p) (Fin b → T) where
  carrier := {x | ∃ w ∈ W0, ∀ i, x i - w i ∈ idl W.p}
  add_mem' := by
    rintro x y ⟨v, hv, h⟩ ⟨w, hw, h'⟩
    refine ⟨v + w, W0.add_mem hv hw, fun i => ?_⟩
    have h1 := (idl W.p).add_mem (h i) (h' i)
    convert h1 using 1
    rw [Pi.add_apply, Pi.add_apply]
    abel
  zero_mem' := ⟨0, W0.zero_mem, fun i => by rw [sub_self]; exact (idl W.p).zero_mem⟩
  smul_mem' := by
    rintro s x ⟨v, hv, h⟩
    refine ⟨(s : T) • v, W0.smul_mem _ hv, fun i => ?_⟩
    have h1 := (idl W.p).mul_mem s.2 (h i)
    convert h1 using 1
    change (s : T) * x i - (s : T) * v i = (s : T) * (x i - v i)
    rw [mul_sub]

/-- the `T`-span of the elements of `S ^ b` in `W0` -/
def f_TN (W : Weyl δ e T) {b : ℕ} (g : Fin b → ℂ[X]) : Submodule T (Fin b → T) where
  carrier := {x | ∀ i, ∃ v u, x i = v * aeval W.d (g i) + u * W.p}
  add_mem' := by
    intro x y hx hy i
    obtain ⟨v, u, h⟩ := hx i
    obtain ⟨v', u', h'⟩ := hy i
    refine ⟨v + v', u + u', ?_⟩
    rw [Pi.add_apply, h, h', add_mul, add_mul]
    abel
  zero_mem' := fun i => ⟨0, 0, by simp⟩
  smul_mem' := by
    intro t x hx i
    obtain ⟨v, u, h⟩ := hx i
    refine ⟨t * v, t * u, ?_⟩
    rw [Pi.smul_apply, h, smul_eq_mul, mul_add, mul_assoc, mul_assoc]

theorem f_vg {W : Weyl δ e T} {b : ℕ} {g : Fin b → ℂ[X]} {W0 : Submodule T (Fin b → T)}
    (hR : f_Rel W g W0) (v : Fin b → T) : (fun i => v i * aeval W.d (g i)) ∈ W0 := by
  classical
  have h1 : ∀ i, (fun j => aeval W.d (if j = i then g i else 0)) ∈ W0 := by
    intro i
    refine (hR.h2 fun j => if j = i then g i else 0).2 fun j => ?_
    change g j ∣ if j = i then g i else 0
    split_ifs with hj
    · subst hj
      exact dvd_rfl
    · exact dvd_zero _
  have h2 := W0.sum_mem (fun i (_ : i ∈ Finset.univ) => W0.smul_mem (v i) (h1 i))
  convert h2 using 1
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

theorem f_key [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π) (W : Weyl δ e T)
    (hN : W.NF) {b : ℕ} {g : Fin b → ℂ[X]} {W0 : Submodule T (Fin b → T)}
    (hR : f_Rel W g W0) (x : Fin b → T) (hx : x ∈ W0)
    (h0 : ∀ i, g i = 0 → ∃ u, x i = u * W.p) : x ∈ f_TN W g := by
  have hcong : ∀ x x' : Fin b → T, (∀ i, f_sym W hN (x i) = f_sym W hN (x' i)) →
      x ∈ W0 → x' ∈ W0 := by
    intro x x' h hx
    have h1 : ∀ i, ∃ u, x i - x' i = u * W.p := fun i =>
      (f_sym_eq_zero W hN _).1 (by rw [map_sub, h i, sub_self])
    choose u hu using h1
    have h2 := W0.sub_mem hx (hR.hp u)
    convert h2 using 1
    funext i
    change x' i = x i - u i * W.p
    rw [← hu i, sub_sub_cancel]
  let Y : AddSubgroup (Fin b → A[X]) :=
    { carrier := {y | ∃ x ∈ W0, ∀ i, f_sym W hN (x i) = y i}
      add_mem' := by
        rintro y z ⟨x, hx, h⟩ ⟨x', hx', h'⟩
        exact ⟨x + x', W0.add_mem hx hx', fun i => by
          rw [Pi.add_apply, map_add, h, h', Pi.add_apply]⟩
      zero_mem' := ⟨0, W0.zero_mem, fun i => by simp⟩
      neg_mem' := by
        rintro y ⟨x, hx, h⟩
        exact ⟨-x, W0.neg_mem hx, fun i => by rw [Pi.neg_apply, map_neg, h, Pi.neg_apply]⟩ }
  have hS : f_Stable δ e g Y :=
    { hg := hR.hg
      hC := by
        rintro a y ⟨x, hx, h⟩
        exact ⟨W.ι a • x, W0.smul_mem _ hx, fun i => by
          rw [Pi.smul_apply, smul_eq_mul, f_sym_ι_mul, h]⟩
      hX := by
        rintro y ⟨x, hx, h⟩
        exact ⟨W.d • x, W0.smul_mem _ hx, fun i => by
          rw [Pi.smul_apply, smul_eq_mul, f_sym_d_mul, h]⟩
      he := by
        rintro y ⟨x, hx, h⟩
        exact ⟨W.p • x, W0.smul_mem _ hx, fun i => by
          rw [Pi.smul_apply, smul_eq_mul, f_sym_p_mul, h]⟩
      hY := by
        intro f
        constructor
        · rintro ⟨x, hx, h⟩
          exact (hR.h2 f).1 (hcong x _ (fun i => by rw [h, f_sym_aeval]) hx)
        · intro h
          exact ⟨_, (hR.h2 f).2 h, fun i => f_sym_aeval W hN (f i)⟩ }
  have h1 := f_core hG hS (fun i => f_sym W hN (x i)) ⟨x, hx, fun i => rfl⟩
    (fun i hi => (f_sym_eq_zero W hN _).2 (h0 i hi))
  exact fun i => (f_sym_dvd W hN (x i) (g i)).1 (h1 i)

theorem f_pdP [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π) (W : Weyl δ e T)
    (hN : W.NF) (glT : ∀ M : ModuleCat.{0} T, HasProjectiveDimensionLE M 2)
    {b : ℕ} {g : Fin b → ℂ[X]} {W0 : Submodule T (Fin b → T)} (hR : f_Rel W g W0) :
    HasProjectiveDimensionLE
      (ModuleCat.of T (W0 ⧸ (f_TN W g).comap W0.subtype)) 1 := by
  classical
  let ψ : T →ₗ[T] T := LinearMap.toSpanSingleton T T W.p
  have hψ : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have h1 : t * W.p = 0 := ht
    exact (hN.uniqL t 0 (by rw [h1]; simp [Weyl.σ])).1
  have hT0 : HasProjectiveDimensionLE (ModuleCat.of T T) 0 := hasPD_zero_of_projective
  have hU : HasProjectiveDimensionLE (ModuleCat.of T (T ⧸ LinearMap.range ψ)) 1 :=
    hasPD_X₃_of_exact ψ (LinearMap.range ψ).mkQ hψ (Submodule.mkQ_surjective _)
      ψ.exact_map_mkQ_range hT0 (hasPD_mono (Nat.zero_le _) hT0)
  let Θ : W0 →ₗ[T] (Fin b → T ⧸ LinearMap.range ψ) := LinearMap.pi fun i =>
    if g i = 0 then (LinearMap.range ψ).mkQ.comp ((LinearMap.proj i).comp W0.subtype) else 0
  have hΘ1 : ∀ (x : W0) i, g i = 0 →
      Θ x i = (LinearMap.range ψ).mkQ ((x : Fin b → T) i) := by
    intro x i hi
    change (if g i = 0 then (LinearMap.range ψ).mkQ.comp
      ((LinearMap.proj i).comp W0.subtype) else 0 : W0 →ₗ[T] (T ⧸ LinearMap.range ψ)) x = _
    rw [if_pos hi]
    rfl
  have hΘ2 : ∀ (x : W0) i, g i ≠ 0 → Θ x i = 0 := by
    intro x i hi
    change (if g i = 0 then (LinearMap.range ψ).mkQ.comp
      ((LinearMap.proj i).comp W0.subtype) else 0 : W0 →ₗ[T] (T ⧸ LinearMap.range ψ)) x = _
    rw [if_neg hi]
    rfl
  have hΘ : ∀ x : W0, Θ x = 0 ↔ ∀ i, g i = 0 → ∃ u, (x : Fin b → T) i = u * W.p := by
    intro x
    constructor
    · intro h i hi
      have h3 := hΘ1 x i hi
      rw [h] at h3
      obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero _).1 h3.symm
      exact ⟨u, hu.symm⟩
    · intro h
      funext i
      by_cases hi : g i = 0
      · rw [hΘ1 x i hi]
        obtain ⟨u, hu⟩ := h i hi
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨u, hu.symm⟩
      · exact hΘ2 x i hi
  have hle : (f_TN W g).comap W0.subtype ≤ LinearMap.ker Θ := by
    intro x hx
    have hx' : ∀ i, ∃ v u, (x : Fin b → T) i = v * aeval W.d (g i) + u * W.p := hx
    refine LinearMap.mem_ker.2 ((hΘ x).2 fun i hi => ?_)
    obtain ⟨v, u, h⟩ := hx' i
    exact ⟨u, by rw [h, hi, map_zero, mul_zero, zero_add]⟩
  let θ := Submodule.liftQ _ Θ hle
  have hθ : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ y
    have h1 : Θ x = 0 := hy
    exact (Submodule.Quotient.mk_eq_zero _).2 (f_key hG W hN hR x x.2 ((hΘ x).1 h1))
  exact hasPD_X₁_of_exact θ (LinearMap.range θ).mkQ hθ (Submodule.mkQ_surjective _)
    θ.exact_map_mkQ_range (hasPD_fin_fun hU b) (glT _)

theorem f_TN_iff {W : Weyl δ e T} (hG : Good δ e π) (hN : W.NF) {b : ℕ} {g : Fin b → ℂ[X]}
    {W0 : Submodule T (Fin b → T)} (hR : f_Rel W g W0) (l : Fin b → T) (hl0 : l ∈ W0) :
    (∀ i, l i ∈ f_Cg W (g i)) ↔ l ∈ f_TN W g := by
  constructor
  · intro hl
    have hl' : ∀ i, ∃ v, l i - v * aeval W.d (g i) ∈ idl W.p := hl
    choose v hv using hl'
    choose u f huf using fun i => f_mem_form hG W hN (hv i)
    have h2 : (fun i => aeval W.d (f i)) ∈ W0 := by
      have h3 := W0.sub_mem (W0.sub_mem hl0 (f_vg hR v)) (hR.hp u)
      convert h3 using 1
      funext i
      change aeval W.d (f i) = l i - v i * aeval W.d (g i) - u i * W.p
      rw [huf i, add_sub_cancel_left]
    have h4 := (hR.h2 f).1 h2
    intro i
    obtain ⟨c, hc⟩ := h4 i
    refine ⟨v i + aeval W.d c, u i, ?_⟩
    have h5 := huf i
    rw [hc, mul_comm (g i) c, map_mul, sub_eq_iff_eq_add] at h5
    rw [h5, add_mul]
    abel
  · intro hl i
    obtain ⟨v, u, h⟩ := hl i
    refine ⟨v, ?_⟩
    rw [h, add_sub_cancel_left]
    exact f_up_mem W u

theorem f_Cg_le {W : Weyl δ e T} {b : ℕ} {g : Fin b → ℂ[X]} {W0 : Submodule T (Fin b → T)}
    (hR : f_Rel W g W0) (x : Fin b → T) (hx : ∀ i, x i ∈ f_Cg W (g i)) : x ∈ f_B W W0 := by
  have hx' : ∀ i, ∃ v, x i - v * aeval W.d (g i) ∈ idl W.p := hx
  choose v hv using hx'
  exact ⟨_, f_vg hR v, hv⟩

theorem f_quot_map (S : Subring T) {V : Type} [AddCommGroup V] [Module T V]
    (W0 N : Submodule T V) :
    ∃ q : W0 →ₗ[S] (W0 ⧸ N.comap W0.subtype), Function.Surjective q ∧
      ∀ l, q l = 0 ↔ (l : V) ∈ N := by
  refine ⟨{ toFun := fun x => (N.comap W0.subtype).mkQ x
            map_add' := fun x y => map_add _ x y
            map_smul' := fun s x => rfl }, ?_, ?_⟩
  · intro y
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ y
    exact ⟨x, hx⟩
  · intro l
    exact Submodule.Quotient.mk_eq_zero _

theorem f_incl (S : Subring T) {V : Type} [AddCommGroup V] [Module T V] (W0 : Submodule T V) :
    ∃ i : W0 →ₗ[S] V, ∀ l, i l = (l : V) :=
  ⟨{ toFun := fun x => x
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl }, fun _ => rfl⟩

theorem f_pdPS [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π) (W : Weyl δ e T)
    (hN : W.NF) (glT : ∀ M : ModuleCat.{0} T, HasProjectiveDimensionLE M 2)
    {b : ℕ} {g : Fin b → ℂ[X]} {W0 : Submodule T (Fin b → T)} (hR : f_Rel W g W0) :
    HasProjectiveDimensionLE
      (ModuleCat.of (idl W.p) (W0 ⧸ (f_TN W g).comap W0.subtype)) 1 := by
  have := f_proj hG W
  exact hasPD_restrict_of_smul (idl W.p).subtype (fun _ _ => rfl) 1 (fun _ _ => rfl)
    (f_pdP hG W hN glT hR)

set_option maxHeartbeats 1000000 in
theorem f_main [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π) (W : Weyl δ e T)
    (hN : W.NF) (glT : ∀ M : ModuleCat.{0} T, HasProjectiveDimensionLE M 2)
    {b : ℕ} {g : Fin b → ℂ[X]} {W0 : Submodule T (Fin b → T)} (hR : f_Rel W g W0) :
    HasProjectiveDimensionLE (ModuleCat.of (idl W.p) ((Fin b → T) ⧸ f_B W W0)) 2 := by
  have := f_proj hG W
  have hPS := f_pdPS hG W hN glT hR
  obtain ⟨q, hq, hq0⟩ := f_quot_map (idl W.p) W0 (f_TN W g)
  obtain ⟨inc, hinc⟩ := f_incl (idl W.p) W0
  obtain ⟨P, hP, hPpd⟩ := f_pd_pi_quot (fun i => f_Cg W (g i)) (fun i => f_pd_Cg W hN (g i))
  refine f_pd_quot q hq inc P (f_B W W0) ?_ ?_ ?_ ?_ hPS hPpd
  · intro x hx
    exact f_Cg_le hR x ((hP x).1 hx)
  · intro l
    rw [hinc]
    exact ⟨l, l.2, fun i => by rw [sub_self]; exact (idl W.p).zero_mem⟩
  · rintro v ⟨w, hw, h⟩
    refine ⟨⟨w, hw⟩, (hP _).2 fun i => ⟨0, ?_⟩⟩
    rw [zero_mul, sub_zero, hinc]
    exact h i
  · intro l
    rw [hq0, hP, hinc]
    exact f_TN_iff hG hN hR l l.2

theorem f_pdJ [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π) (W : Weyl δ e T)
    (hN : W.NF) [IsNoetherianRing (idl W.p)]
    (glT : ∀ M : ModuleCat.{0} T, HasProjectiveDimensionLE M 2) (J : Ideal (idl W.p)) :
    HasProjectiveDimensionLE (ModuleCat.of (idl W.p) J) 1 := by
  have hproj := f_proj hG W
  let I : Submodule T T := Submodule.span T {x | ∃ s ∈ J, x = W.p * (s : T)}
  have hIJ : ∀ x ∈ I, ∀ t : T, ∃ s ∈ J, (s : T) = t * x := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      obtain ⟨s, hs, rfl⟩ := h
      intro t
      refine ⟨⟨t * W.p, f_up_mem W t⟩ * s, J.mul_mem_left _ hs, ?_⟩
      change t * W.p * (s : T) = _
      rw [mul_assoc]
    | zero => intro t; exact ⟨0, J.zero_mem, by simp⟩
    | add x y _ _ hx hy =>
      intro t
      obtain ⟨s, hs, h1⟩ := hx t
      obtain ⟨r, hr, h2⟩ := hy t
      exact ⟨s + r, J.add_mem hs hr, by rw [Subring.coe_add, h1, h2, mul_add]⟩
    | smul a x _ hx =>
      intro t
      obtain ⟨s, hs, h1⟩ := hx (t * a)
      exact ⟨s, hs, by rw [h1, smul_eq_mul, mul_assoc]⟩
  obtain ⟨b, j, g, hspan, hg, hrel⟩ := f_gens W J I
  have hj : ∀ i, j i ∈ J := by
    intro i
    rw [← hspan]
    exact Submodule.subset_span ⟨i, rfl⟩
  let Ψ : (Fin b → T) →ₗ[T] T :=
    { toFun := fun x => ∑ i, x i * (j i : T)
      map_add' := fun x y => by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun t x => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, RingHom.id_apply] }
  have hΨ : ∀ x, Ψ x = ∑ i, x i * (j i : T) := fun x => rfl
  let W0 : Submodule T (Fin b → T) := I.comap Ψ
  have hR : f_Rel W g W0 :=
    { hg := hg
      hp := by
        intro u
        change Ψ (fun i => u i * W.p) ∈ I
        rw [hΨ]
        refine I.sum_mem fun i _ => ?_
        rw [mul_assoc]
        exact I.smul_mem (u i) (Submodule.subset_span ⟨j i, hj i, rfl⟩)
      h2 := fun f => hrel f }
  have hmain := f_main hG W hN glT hR
  have hTS : HasProjectiveDimensionLE (ModuleCat.of (idl W.p) T) 0 := hasPD_zero_of_projective
  have hV : HasProjectiveDimensionLE (ModuleCat.of (idl W.p) (Fin b → T)) 0 :=
    hasPD_fin_fun hTS b
  have hB : HasProjectiveDimensionLE (ModuleCat.of (idl W.p) (f_B W W0)) 1 :=
    hasPD_X₁_of_exact (f_B W W0).subtype (f_B W W0).mkQ (Submodule.injective_subtype _)
      (Submodule.mkQ_surjective _) (LinearMap.exact_subtype_mkQ _)
      (hasPD_mono (Nat.zero_le _) hV) hmain
  have hmem : ∀ x : f_B W W0, ∃ s : J, ((s : idl W.p) : T) = Ψ (x : Fin b → T) := by
    rintro ⟨x, w, hw, h⟩
    obtain ⟨s, hs, h1⟩ := hIJ (Ψ w) hw 1
    refine ⟨⟨s + ∑ i, ⟨x i - w i, h i⟩ * j i,
      J.add_mem hs (J.sum_mem fun i _ => J.mul_mem_left _ (hj i))⟩, ?_⟩
    change ((s + ∑ i, ⟨x i - w i, h i⟩ * j i : idl W.p) : T) = Ψ x
    have h2 : Ψ x = Ψ w + Ψ (fun i => x i - w i) := by
      rw [← map_add]
      congr 1
      funext i
      change x i = w i + (x i - w i)
      rw [add_sub_cancel]
    rw [h2, Subring.coe_add, h1, one_mul, AddSubmonoidClass.coe_finsetSum]
    rfl
  choose s hs using hmem
  let G : f_B W W0 →ₗ[idl W.p] J :=
    { toFun := s
      map_add' := fun x y => Subtype.ext (Subtype.ext (by
        change ((s (x + y) : idl W.p) : T) = ((s x : idl W.p) : T) + ((s y : idl W.p) : T)
        rw [hs, hs, hs]
        exact map_add Ψ (x : Fin b → T) (y : Fin b → T)))
      map_smul' := fun c x => Subtype.ext (Subtype.ext (by
        change ((s (c • x) : idl W.p) : T) = (c : T) * ((s x : idl W.p) : T)
        rw [hs, hs]
        exact map_smul Ψ (c : T) (x : Fin b → T))) }
  let F : LinearMap.ker Ψ →ₗ[idl W.p] f_B W W0 :=
    { toFun := fun x => ⟨(x : Fin b → T), (x : Fin b → T), by
          change Ψ (x : Fin b → T) ∈ I
          rw [LinearMap.mem_ker.1 x.2]
          exact I.zero_mem, fun i => by
          rw [sub_self]
          exact (idl W.p).zero_mem⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hkS : HasProjectiveDimensionLE (ModuleCat.of (idl W.p) (LinearMap.ker Ψ)) 0 :=
    hasPD_restrict_of_smul (idl W.p).subtype (fun _ _ => rfl) 0 (fun _ _ => rfl)
      (f_pd_ker glT Ψ)
  refine hasPD_X₃_of_exact F G ?_ ?_ ?_ hkS hB
  · intro x y h
    exact Subtype.ext (congrArg (fun z : f_B W W0 => (z : Fin b → T)) h)
  · rintro ⟨y, hy⟩
    have hy' := hy
    rw [← hspan] at hy'
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (idl W.p)).1 hy'
    refine ⟨⟨fun i => (c i : T), 0, W0.zero_mem, fun i => ?_⟩, ?_⟩
    · rw [Pi.zero_apply, sub_zero]
      exact (c i).2
    · refine Subtype.ext (Subtype.ext ?_)
      refine (hs _).trans ?_
      change ∑ i, (c i : T) * (j i : T) = (y : T)
      rw [← hc, AddSubmonoidClass.coe_finsetSum]
      rfl
  · intro x
    constructor
    · intro h
      have h1 : Ψ (x : Fin b → T) = 0 := by
        rw [← hs x]
        exact congrArg (fun z : J => ((z : idl W.p) : T)) h
      exact ⟨⟨x, LinearMap.mem_ker.2 h1⟩, rfl⟩
    · rintro ⟨z, rfl⟩
      exact Subtype.ext (Subtype.ext ((hs _).trans (LinearMap.mem_ker.1 z.2)))

theorem gl_S [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π) (W : Weyl δ e T)
    (hN : W.NF) [IsNoetherianRing T] [IsNoetherianRing (idl W.p)]
    (glT : ∀ M : ModuleCat.{0} T, HasProjectiveDimensionLE M 2) :
    ∀ M : ModuleCat.{0} (idl W.p), HasProjectiveDimensionLE M 2 :=
  (all_injDim_and_projDim_of_cyclic 2 fun J => f_pd_ideal J (f_pdJ hG W hN glT J)).2

end helper3e

end OMA_S

end Part_f

section Part_c

open CategoryTheory Polynomial

namespace OMA_S

open Polynomial

/-- coefficientwise `d/dt` on `ℂ[t][X]` -/
noncomputable def c_dt : Derivation ℂ ℂ[X][X] ℂ[X][X] :=
  PolynomialModule.equivPolynomialSelf.compDer (Polynomial.derivative' (R := ℂ)).mapCoeffs

theorem c_dt_coeff (P : ℂ[X][X]) (i : ℕ) : (c_dt P).coeff i = derivative (P.coeff i) := rfl

/-- `(t + 1) (X + 1) e` on `ℂ[t][X]` -/
noncomputable def c_E (P : ℂ[X][X]) : ℂ[X][X] :=
  C X * (X + 1) * c_dt P + X * (C X + 1) * derivative P

theorem c_E_eq (P : ℂ[X][X]) :
    c_E P = C X * (X * c_dt P) + C X * c_dt P + X * (C (X + 1) * derivative P) := by
  rw [c_E, map_add, map_one]
  ring

theorem c_E_coeff_zero (P : ℂ[X][X]) : (c_E P).coeff 0 = X * derivative (P.coeff 0) := by
  rw [c_E_eq, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul_zero, coeff_X_mul_zero,
    c_dt_coeff, mul_zero, zero_add, add_zero]

theorem c_E_coeff_succ (P : ℂ[X][X]) (n : ℕ) : (c_E P).coeff (n + 1) =
    X * derivative (P.coeff n) + X * derivative (P.coeff (n + 1)) +
      (X + 1) * (P.coeff (n + 1) * ((n : ℂ[X]) + 1)) := by
  rw [c_E_eq, coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_mul, coeff_X_mul,
    coeff_C_mul, c_dt_coeff, c_dt_coeff, coeff_derivative]

theorem c_Xd (p : ℂ[X]) (j : ℕ) : (X * derivative p).coeff j = j * p.coeff j := by
  cases j with
  | zero => rw [coeff_X_mul_zero, Nat.cast_zero, zero_mul]
  | succ j => rw [coeff_X_mul, coeff_derivative, mul_comm]; push_cast; rfl

theorem c_tlevel {p r1 r0 y : ℂ[X]} (m : ℕ) (hp : p ≠ 0) (h1 : X * derivative p = r1 * p)
    (h2 : X * derivative p + X * derivative y + (X + 1) * (p * (m : ℂ[X])) = r1 * y + r0 * p) :
    ∃ (k : ℕ) (c : ℂ), c ≠ 0 ∧ p = monomial k c ∧ r1 = C (k : ℂ) ∧ r0.coeff 0 = k + m := by
  have hlc : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hp
  have hr : r1.natDegree = 0 := by
    by_contra hne
    have hr0 : r1 ≠ 0 := by
      rintro rfl
      exact hne natDegree_zero
    have h3 : (r1 * p).coeff (r1.natDegree + p.natDegree) = r1.leadingCoeff * p.leadingCoeff :=
      coeff_mul_degree_add_degree r1 p
    rw [← h1, c_Xd, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero] at h3
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hr0) (leadingCoeff_ne_zero.2 hp) h3.symm
  obtain ⟨κ, rfl⟩ : ∃ κ, r1 = C κ := ⟨_, eq_C_of_natDegree_eq_zero hr⟩
  have hc : ∀ j : ℕ, (j : ℂ) * p.coeff j = κ * p.coeff j := fun j => by
    rw [← c_Xd, h1, coeff_C_mul]
  have hκ : (p.natDegree : ℂ) = κ := mul_right_cancel₀ hlc (hc _)
  subst hκ
  have hpm : p = monomial p.natDegree (p.coeff p.natDegree) := by
    ext j
    rw [coeff_monomial]
    split_ifs with hj
    · rw [hj]
    · by_contra hne
      exact hj (Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hne (hc j))).symm
  refine ⟨p.natDegree, p.coeff p.natDegree, hlc, hpm, rfl, ?_⟩
  generalize p.coeff p.natDegree = c at *
  generalize p.natDegree = k at *
  subst hpm
  have h3 := congrArg (fun q : ℂ[X] => q.coeff k) h2
  have h4 : (r0 * monomial k c).coeff k = r0.coeff 0 * c := by
    simpa using coeff_mul_monomial r0 k 0 c
  have h5 : ((X + 1) * (monomial k c * (m : ℂ[X]))).coeff k = m * c := by
    have h6 := coeff_mul_monomial (C (m : ℂ) * (X + 1)) k 0 c
    rw [zero_add, coeff_C_mul, coeff_add, coeff_X_zero, coeff_one_zero, zero_add, mul_one] at h6
    rw [← h6, map_natCast]
    congr 1
    ring
  simp only [coeff_add, c_Xd, coeff_C_mul] at h3
  rw [h4, h5, coeff_monomial, if_pos rfl] at h3
  exact mul_right_cancel₀ hlc (by linear_combination -h3)

theorem c_single {P R : ℂ[X][X]} (hP : P ≠ 0) (h : c_E P = R * P) :
    ∃ (k : ℕ) (c : ℂ), c ≠ 0 ∧ P.leadingCoeff = monomial k c ∧ R.coeff 1 = C (k : ℂ) ∧
      (R.coeff 0).coeff 0 = k + P.natDegree := by
  have hz : ∀ j, P.natDegree < j → P.coeff j = 0 := fun j hj => coeff_eq_zero_of_natDegree_lt hj
  have hR : R.natDegree ≤ 1 := by
    by_contra hcon
    have h1 : (R * P).coeff (R.natDegree + P.natDegree) = R.leadingCoeff * P.leadingCoeff :=
      coeff_mul_degree_add_degree R P
    obtain ⟨n, hn⟩ : ∃ n, R.natDegree + P.natDegree = n + 1 :=
      ⟨R.natDegree + P.natDegree - 1, by omega⟩
    rw [← h, hn, c_E_coeff_succ, hz n (by omega), hz (n + 1) (by omega)] at h1
    simp only [derivative_zero, mul_zero, zero_mul, add_zero] at h1
    have hR0 : R ≠ 0 := by
      rintro rfl
      exact hcon (by rw [natDegree_zero]; exact Nat.zero_le _)
    exact mul_ne_zero (leadingCoeff_ne_zero.2 hR0) (leadingCoeff_ne_zero.2 hP) h1.symm
  obtain ⟨r1, r0, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hR
  have hRP : (C r1 * X + C r0) * P = C r1 * (X * P) + C r0 * P := by ring
  rw [hRP] at h
  have top : X * derivative (P.coeff P.natDegree) = r1 * P.coeff P.natDegree := by
    have h2 := congrArg (fun q : ℂ[X][X] => q.coeff (P.natDegree + 1)) h
    simp only [c_E_coeff_succ, coeff_add, coeff_C_mul, coeff_X_mul,
      hz (P.natDegree + 1) (Nat.lt_succ_self _), derivative_zero, mul_zero, zero_mul,
      add_zero] at h2
    exact h2
  have second : ∀ m : ℕ, ∃ y : ℂ[X], X * derivative (P.coeff m) + X * derivative y +
      (X + 1) * (P.coeff m * (m : ℂ[X])) = r1 * y + r0 * P.coeff m := by
    intro m
    have h2 := congrArg (fun q : ℂ[X][X] => q.coeff m) h
    cases m with
    | zero =>
      simp only [c_E_coeff_zero, coeff_add, coeff_C_mul, coeff_X_mul_zero] at h2
      exact ⟨0, by rw [h2, derivative_zero, Nat.cast_zero]; ring⟩
    | succ n =>
      simp only [c_E_coeff_succ, coeff_add, coeff_C_mul, coeff_X_mul] at h2
      exact ⟨P.coeff n, by rw [← h2]; push_cast; ring⟩
  obtain ⟨y, hy⟩ := second P.natDegree
  obtain ⟨k, c, hc, hp, hr1, hr0⟩ := c_tlevel P.natDegree (leadingCoeff_ne_zero.2 hP) top hy
  refine ⟨k, c, hc, hp, ?_, ?_⟩
  · rw [coeff_add, coeff_C_mul, coeff_X_one, mul_one, coeff_C, if_neg one_ne_zero, add_zero]
    exact hr1
  · rw [coeff_add, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_add]
    exact hr0

theorem c_E_comb (P Q : ℂ[X][X]) (γ : ℂ) :
    c_E (P - C (C γ) * Q) = c_E P - C (C γ) * c_E Q := by
  have h0 : c_dt (C (C γ)) = 0 := c_dt.map_algebraMap γ
  rw [c_E, c_E, c_E, map_sub, Derivation.leibniz, h0, smul_eq_mul, smul_zero, add_zero,
    derivative_sub, derivative_C_mul]
  ring

/-- Two polynomials with the same cofactor for `c_E` are proportional over `ℂ`. -/
theorem c_darboux {P Q R : ℂ[X][X]} (hQ : Q ≠ 0) (h : c_E P = R * P) (h' : c_E Q = R * Q) :
    ∃ c : ℂ, P = C (C c) * Q := by
  by_cases hP : P = 0
  · exact ⟨0, by rw [hP, map_zero, map_zero, zero_mul]⟩
  obtain ⟨k, c, hc, hlc, hr1, hr0⟩ := c_single hP h
  obtain ⟨k', c', hc', hlc', hr1', hr0'⟩ := c_single hQ h'
  have hk : k = k' := Nat.cast_injective (R := ℂ) (C_injective (hr1.symm.trans hr1'))
  subst hk
  have hm : P.natDegree = Q.natDegree :=
    Nat.cast_injective (R := ℂ) (add_left_cancel (hr0.symm.trans hr0'))
  have hγ : c / c' ≠ 0 := div_ne_zero hc hc'
  have hγ' : (C (c / c') : ℂ[X]) ≠ 0 := C_ne_zero.2 hγ
  have hd : (C (C (c / c')) * Q).degree = Q.degree := degree_C_mul hγ'
  refine ⟨c / c', by_contra fun hne => ?_⟩
  have hS0 : P - C (C (c / c')) * Q ≠ 0 := sub_ne_zero.2 hne
  obtain ⟨k'', c'', -, -, hr1'', hr0''⟩ := c_single (R := R) hS0 (by
    rw [c_E_comb, h, h']
    ring)
  have hk : k = k'' := Nat.cast_injective (R := ℂ) (C_injective (hr1.symm.trans hr1''))
  subst hk
  have hm' : P.natDegree = (P - C (C (c / c')) * Q).natDegree :=
    Nat.cast_injective (R := ℂ) (add_left_cancel (hr0.symm.trans hr0''))
  have hlt : (P - C (C (c / c')) * Q).degree < P.degree := by
    refine degree_sub_lt_left ?_ hP ?_
    · rw [hd, degree_eq_natDegree hP, degree_eq_natDegree hQ, hm]
    · rw [leadingCoeff_mul, leadingCoeff_C, hlc, hlc', C_mul_monomial, div_mul_cancel₀ _ hc']
  exact (natDegree_lt_natDegree hS0 hlt).ne hm'.symm

theorem c_wdeg {p q : ℂ[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (h : derivative p * q = p * derivative q) : p.natDegree = q.natDegree := by
  have hle : ∀ f : ℂ[X], (X * derivative f).natDegree ≤ f.natDegree := fun f =>
    natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
      rw [c_Xd, coeff_eq_zero_of_natDegree_lt hj, mul_zero]
  have h1 : X * derivative p * q = p * (X * derivative q) := by linear_combination X * h
  have h2 := congrArg (fun f : ℂ[X] => f.coeff (p.natDegree + q.natDegree)) h1
  rw [coeff_mul_add_eq_of_natDegree_le (hle p) le_rfl, coeff_mul_add_eq_of_natDegree_le le_rfl (hle q),
    c_Xd, c_Xd] at h2
  have hp' : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hp
  have hq' : q.coeff q.natDegree ≠ 0 := leadingCoeff_ne_zero.2 hq
  exact Nat.cast_injective (R := ℂ)
    (mul_right_cancel₀ (mul_ne_zero hp' hq') (by linear_combination h2))

theorem c_wronsk {p q : ℂ[X]} (hq : q ≠ 0) (h : derivative p * q = p * derivative q) :
    ∃ c : ℂ, p = C c * q := by
  by_cases hp : p = 0
  · exact ⟨0, by rw [hp, map_zero, zero_mul]⟩
  have hm := c_wdeg hp hq h
  have hp' : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hp
  have hq' : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hq
  refine ⟨p.leadingCoeff / q.leadingCoeff, by_contra fun hne => ?_⟩
  have hS0 : p - C (p.leadingCoeff / q.leadingCoeff) * q ≠ 0 := sub_ne_zero.2 hne
  have hm' := c_wdeg hS0 hq (by
    rw [derivative_sub, derivative_C_mul]
    linear_combination h)
  have hlt : (p - C (p.leadingCoeff / q.leadingCoeff) * q).degree < p.degree := by
    refine degree_sub_lt_left ?_ hp ?_
    · rw [degree_C_mul (div_ne_zero hp' hq'), degree_eq_natDegree hp, degree_eq_natDegree hq, hm]
    · rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hq']
  exact (natDegree_lt_natDegree hS0 hlt).ne (hm'.trans hm.symm)

/-- chain rule on the diagonal -/
theorem c_chain (P : ℂ[X][X]) :
    derivative (P.eval X) = (c_dt P).eval X + (derivative P).eval X := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [eval_add, derivative_add, hP, hQ, map_add, derivative_add, eval_add, eval_add]
    ring
  | monomial n a =>
    have h : c_dt (monomial n a) = monomial n (derivative a) := by
      ext1 j
      rw [c_dt_coeff, coeff_monomial, coeff_monomial]
      split_ifs
      · rfl
      · exact derivative_zero
    rw [h, eval_monomial, eval_monomial, derivative_monomial, eval_monomial, derivative_mul,
      derivative_X_pow]
    simp only [map_natCast]
    ring

end OMA_S

namespace OMA_S

open Polynomial

theorem c_ext {R B : Type} [CommRing R] [CommRing B] [Algebra ℂ R] [Algebra ℂ B] [Algebra R B]
    [IsScalarTower ℂ R B] (M : Submonoid R) [IsLocalization M B] (D : Derivation ℂ R B) :
    ∃ D' : Derivation ℂ B B, ∀ r, D' (algebraMap R B r) = D r := by
  let f : R →+* TrivSqZeroExt B B :=
    { toFun := fun r => TrivSqZeroExt.inl (algebraMap R B r) + TrivSqZeroExt.inr (D r)
      map_one' := by
        ext
        · simp
        · simp
      map_zero' := by
        ext
        · simp
        · simp
      map_add' := fun a b => by
        ext
        · simp
        · simp
      map_mul' := fun a b => by
        ext
        · simp
        · have hl : D (a * b) = algebraMap R B a * D b + algebraMap R B b * D a := by
            rw [D.leibniz, Algebra.smul_def, Algebra.smul_def]
          rw [TrivSqZeroExt.snd_mul]
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_inl,
            TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add,
            add_zero, op_smul_eq_smul, smul_eq_mul, hl] }
  have hf1 : ∀ r, (f r).fst = algebraMap R B r := fun r => by simp [f]
  have hf2 : ∀ r, (f r).snd = D r := fun r => by simp [f]
  have hf : ∀ y : M, IsUnit (f y) := fun y =>
    TrivSqZeroExt.isUnit_iff_isUnit_fst.2 (by rw [hf1]; exact IsLocalization.map_units B y)
  let F : B →+* TrivSqZeroExt B B := IsLocalization.lift hf
  have h1 : ∀ r, F (algebraMap R B r) = f r := IsLocalization.lift_eq hf
  have hfst : ∀ b, (F b).fst = b := by
    intro b
    obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj M b
    have h2 := congrArg (fun z => (F z).fst) hs
    simp only [map_mul, h1, TrivSqZeroExt.fst_mul, hf1] at h2
    exact (IsLocalization.map_units B s).mul_right_cancel (h2.trans hs.symm)
  have hsnd : ∀ a b, (F (a * b)).snd = a * (F b).snd + b * (F a).snd := by
    intro a b
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, op_smul_eq_smul, smul_eq_mul, smul_eq_mul]
  let L : B →ₗ[ℂ] B :=
    { toFun := fun b => (F b).snd
      map_add' := fun a b => by rw [map_add, TrivSqZeroExt.snd_add]
      map_smul' := fun c b => by
        rw [Algebra.smul_def, hsnd, IsScalarTower.algebraMap_apply ℂ R B, h1, hf2,
          Derivation.map_algebraMap, mul_zero, add_zero, RingHom.id_apply, Algebra.smul_def,
          IsScalarTower.algebraMap_apply ℂ R B] }
  refine ⟨Derivation.mk' L fun a b => ?_, fun r => ?_⟩
  · exact hsnd a b
  · change (F (algebraMap R B r)).snd = D r
    rw [h1, hf2]

theorem c_uniq {R B : Type} [CommRing R] [CommRing B] [Algebra ℂ B] [Algebra R B]
    (M : Submonoid R) [IsLocalization M B] (D1 D2 : Derivation ℂ B B)
    (h : ∀ r, D1 (algebraMap R B r) = D2 (algebraMap R B r)) (b : B) : D1 b = D2 b := by
  obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj M b
  have h1 := congrArg D1 hs
  have h2 := congrArg D2 hs
  simp only [Derivation.leibniz, smul_eq_mul, h] at h1 h2
  exact (IsLocalization.map_units B s).mul_left_cancel (by linear_combination h1 - h2)

theorem c_gen {B : Type} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X][X] B]
    [IsScalarTower ℂ ℂ[X][X] B] (D : Derivation ℂ B B)
    (ht : D (algebraMap ℂ[X][X] B (C X)) = 0) (hX : D (algebraMap ℂ[X][X] B X) = 0) (P : ℂ[X][X]) :
    D (algebraMap ℂ[X][X] B P) = 0 := by
  have h1 : ∀ a : ℂ[X], D (algebraMap ℂ[X][X] B (C a)) = 0 := by
    intro a
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, add_zero]
    | monomial j c =>
      have h2 : (C (monomial j c) : ℂ[X][X]) = algebraMap ℂ ℂ[X][X] c * C X ^ j := by
        rw [← C_mul_X_pow_eq_monomial, C_mul, C_pow]
        rfl
      rw [h2, map_mul, map_pow, ← IsScalarTower.algebraMap_apply ℂ ℂ[X][X] B, Derivation.leibniz,
        Derivation.leibniz_pow, ht, Derivation.map_algebraMap, smul_zero, smul_zero, smul_zero,
        smul_zero, add_zero]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Derivation.leibniz, Derivation.leibniz_pow,
      hX, h1, smul_zero, smul_zero, smul_zero, smul_zero, add_zero]

end OMA_S

namespace OMA_S

open Polynomial

/-- the prime ideal `(X - t)` of `ℂ[t][X]` -/
noncomputable def c_P : Ideal ℂ[X][X] := Ideal.span {X - C X}

theorem c_P_prime : c_P.IsPrime :=
  (Ideal.span_singleton_prime (X_sub_C_ne_zero _)).2 (prime_X_sub_C _)

theorem c_mem_P (P : ℂ[X][X]) : P ∈ c_P ↔ P.eval X = 0 := by
  rw [c_P, Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot.def]

theorem c_dt_C (a : ℂ[X]) : c_dt (C a) = C (derivative a) := by
  ext1 j
  rw [c_dt_coeff, coeff_C, coeff_C]
  split_ifs
  · rfl
  · exact derivative_zero

theorem c_dt_X : c_dt X = 0 := by
  ext1 j
  rw [c_dt_coeff, coeff_X, coeff_zero]
  split_ifs
  · exact derivative_one
  · exact derivative_zero

theorem c_der {B : Type} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X][X] B]
    [IsScalarTower ℂ ℂ[X][X] B] (u v : B) : ∃ D : Derivation ℂ ℂ[X][X] B, ∀ P,
      D P = u * algebraMap ℂ[X][X] B (c_dt P) + v * algebraMap ℂ[X][X] B (derivative P) := by
  let L : ℂ[X][X] →ₗ[ℂ] B :=
    { toFun := fun P =>
        u * algebraMap ℂ[X][X] B (c_dt P) + v * algebraMap ℂ[X][X] B (derivative P)
      map_add' := fun P Q => by
        rw [map_add, derivative_add, map_add, map_add]
        ring
      map_smul' := fun c P => by
        rw [Derivation.map_smul, derivative_smul, Algebra.smul_def, Algebra.smul_def, map_mul,
          map_mul, ← IsScalarTower.algebraMap_apply, RingHom.id_apply, Algebra.smul_def]
        ring }
  have hL : ∀ P, L P =
      u * algebraMap ℂ[X][X] B (c_dt P) + v * algebraMap ℂ[X][X] B (derivative P) := fun P => rfl
  refine ⟨Derivation.mk' L fun P Q => ?_, fun P => rfl⟩
  rw [hL, hL, hL, Derivation.leibniz, derivative_mul, Algebra.smul_def, Algebra.smul_def,
    smul_eq_mul, smul_eq_mul]
  simp only [map_add, map_mul]
  ring

/-- the kernel of `e` is `ℂ` -/
theorem c_ker {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra ℂ[X][X] B]
    [IsScalarTower ℂ ℂ[X][X] B] (M : Submonoid ℂ[X][X]) (hM : M ≤ nonZeroDivisors ℂ[X][X])
    [IsLocalization M B] (e : Derivation ℂ B B) (k : B)
    (he : ∀ P, k * e (algebraMap ℂ[X][X] B P) = algebraMap ℂ[X][X] B (c_E P)) (x : B)
    (hx : e x = 0) : ∃ c : ℂ, x = algebraMap ℂ B c := by
  have hinj : Function.Injective (algebraMap ℂ[X][X] B) := IsLocalization.injective B hM
  obtain ⟨⟨P, Q⟩, hPQ⟩ := IsLocalization.surj M x
  have hQ : (Q : ℂ[X][X]) ≠ 0 := nonZeroDivisors.ne_zero (hM Q.2)
  obtain ⟨P', Q', c', hrel, hP', hQ'⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' P (Q : ℂ[X][X]) hQ
  simp only at hPQ
  rw [← hP', ← hQ', map_mul, map_mul] at hPQ
  have hc' : c' ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hQ', zero_mul])
  have hQ0 : Q' ≠ 0 := by
    rintro rfl
    exact hQ (by rw [← hQ', mul_zero])
  have hc0 : algebraMap ℂ[X][X] B c' ≠ 0 := by rwa [Ne, map_eq_zero_iff _ hinj]
  have hQB : algebraMap ℂ[X][X] B Q' ≠ 0 := by rwa [Ne, map_eq_zero_iff _ hinj]
  have h1 : x * algebraMap ℂ[X][X] B Q' = algebraMap ℂ[X][X] B P' :=
    mul_left_cancel₀ hc0 (by linear_combination hPQ)
  have h2 := congrArg (fun z => k * e z) h1
  simp only [Derivation.leibniz, hx, smul_eq_mul, mul_zero, add_zero] at h2
  rw [he, mul_left_comm, he] at h2
  have h3 : P' * c_E Q' = c_E P' * Q' := hinj (by
    rw [map_mul, map_mul, ← h1, ← h2]
    ring)
  obtain ⟨R, hR⟩ : Q' ∣ c_E Q' := hrel.symm.dvd_of_dvd_mul_left ⟨c_E P', by rw [h3, mul_comm]⟩
  have h4 : c_E P' = R * P' := mul_right_cancel₀ hQ0 (by rw [← h3, hR]; ring)
  obtain ⟨c, hc⟩ := c_darboux hQ0 h4 (by rw [hR, mul_comm])
  refine ⟨c, mul_right_cancel₀ hQB ?_⟩
  rw [h1, hc, map_mul, IsScalarTower.algebraMap_apply ℂ ℂ[X][X] B]
  rfl

theorem c_diag (P Q : ℂ[X][X]) (h : c_E P * Q - P * c_E Q ∈ c_P) :
    derivative (P.eval X) * Q.eval X = P.eval X * derivative (Q.eval X) := by
  rw [c_mem_P] at h
  have hE : ∀ F : ℂ[X][X], (c_E F).eval X = X * (X + 1) * derivative (F.eval X) := fun F => by
    rw [c_chain, c_E]
    simp only [eval_add, eval_mul, eval_C, eval_X, eval_one]
    ring
  rw [eval_sub, eval_mul, eval_mul, hE, hE] at h
  have h0 : (X * (X + 1) : ℂ[X]) ≠ 0 := mul_ne_zero X_ne_zero (by
    have := X_add_C_ne_zero (1 : ℂ)
    rwa [map_one] at this)
  exact mul_left_cancel₀ h0 (by linear_combination h)

/-- the constants of the residue field are `ℂ` -/
theorem c_res {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra ℂ[X][X] B]
    [IsScalarTower ℂ ℂ[X][X] B] [hp : c_P.IsPrime] [IsLocalization.AtPrime B c_P]
    (e : Derivation ℂ B B) (k π : B) (hπ : ¬IsUnit π) (hπ' : π ∣ algebraMap ℂ[X][X] B (X - C X))
    (he : ∀ P, k * e (algebraMap ℂ[X][X] B P) = algebraMap ℂ[X][X] B (c_E P)) (x : B)
    (hx : π ∣ e x) : ∃ c : ℂ, π ∣ x - algebraMap ℂ B c := by
  obtain ⟨⟨P, Q⟩, hPQ⟩ := IsLocalization.surj c_P.primeCompl x
  simp only at hPQ
  have hu : IsUnit (algebraMap ℂ[X][X] B Q) := IsLocalization.map_units B Q
  have hQ : (Q : ℂ[X][X]).eval X ≠ 0 := fun h => Q.2 ((c_mem_P _).2 h)
  have h2 := congrArg (fun z => k * e z) hPQ
  simp only [Derivation.leibniz, smul_eq_mul, mul_add] at h2
  rw [he, mul_left_comm, he] at h2
  obtain ⟨y, hy⟩ := hx
  have h3 : π ∣ algebraMap ℂ[X][X] B (c_E P * Q - P * c_E Q) :=
    ⟨y * k * algebraMap ℂ[X][X] B Q ^ 2, by
      rw [map_sub, map_mul, map_mul, ← h2, ← hPQ, hy]
      ring⟩
  have h4 : c_E P * Q - P * c_E Q ∈ c_P := by
    by_contra hne
    exact hπ (isUnit_of_dvd_unit h3
      ((IsLocalization.AtPrime.isUnit_to_map_iff B c_P _).2 hne))
  obtain ⟨c, hc⟩ := c_wronsk hQ (c_diag P Q h4)
  have h5 : P - C (C c) * (Q : ℂ[X][X]) ∈ c_P := by
    rw [c_mem_P, eval_sub, eval_mul, eval_C, hc, sub_self]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 h5
  have h6 : (x - algebraMap ℂ B c) * algebraMap ℂ[X][X] B Q =
      algebraMap ℂ[X][X] B (X - C X) * algebraMap ℂ[X][X] B z := by
    rw [← map_mul, ← hz, map_sub, map_mul, sub_mul, hPQ,
      IsScalarTower.algebraMap_apply ℂ ℂ[X][X] B]
    rfl
  exact ⟨c, hu.dvd_mul_right.1 (h6 ▸ hπ'.mul_right _)⟩

end OMA_S

namespace OMA_S

open Polynomial

theorem c_dvr {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ[X][X] B] [hp : c_P.IsPrime]
    [IsLocalization.AtPrime B c_P] :
    IsDiscreteValuationRing B ∧ Irreducible (algebraMap ℂ[X][X] B (X - C X)) := by
  have h1 : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B c_P
  have h2 : IsNoetherianRing B := IsLocalization.isNoetherianRing c_P.primeCompl B inferInstance
  have h0 : c_P ≠ ⊥ := by
    rw [c_P, Ne, Ideal.span_singleton_eq_bot]
    exact X_sub_C_ne_zero _
  have h3 : ¬IsField B := IsLocalization.AtPrime.not_isField ℂ[X][X] h0 B
  have h4 : IsLocalRing.maximalIdeal B = Ideal.span {algebraMap ℂ[X][X] B (X - C X)} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal c_P B, c_P, Ideal.map_span,
      Set.image_singleton]
  have h6 : (IsLocalRing.maximalIdeal B).IsPrincipal := ⟨⟨_, h4⟩⟩
  have h5 : IsDiscreteValuationRing B := ((IsDiscreteValuationRing.TFAE B h3).out 0 4).2 h6
  exact ⟨h5, (IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 h4⟩

theorem c_eπ {B : Type} [CommRing B] (t z a b τ : B) (ht : t * τ = 1) (ha : (t + 1) * a = 1)
    (hb : (z + 1) * b = 1) :
    (z * b - t * a) * ((t + 1) * τ) + (z - t) * (t * a * τ + (t + 1) * (-(τ * a))) =
      ((z - t) * ((t + 1) * τ)) ^ 2 * (-(t * a ^ 3 * b)) := by
  have h1 : z * b = 1 - b := by linear_combination hb
  have h2 : t * a = 1 - a := by linear_combination ha
  have h3 : a - b = a * b * (z - t) := by linear_combination (-a) * hb + b * ha
  have h5 : (z * b - t * a) * ((t + 1) * τ) + (z - t) * (t * a * τ + (t + 1) * (-(τ * a))) =
      -((z - t) ^ 2 * τ * a * b) := by
    rw [h1, h2]
    linear_combination ((t + 1) * τ - (z - t) * τ) * h3 + (z - t) * τ * (b - 1) * ha
  have h6 : ((z - t) * ((t + 1) * τ)) ^ 2 * (-(t * a ^ 3 * b)) =
      -((z - t) ^ 2 * τ * a * b) := by
    linear_combination (-((z - t) ^ 2 * τ * a * b * ((t + 1) * a) ^ 2)) * ht -
      ((z - t) ^ 2 * τ * a * b * ((t + 1) * a + 1)) * ha
  rw [h5, h6]

theorem c_good {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra ℂ[X][X] B]
    [IsScalarTower ℂ ℂ[X][X] B] [hp : c_P.IsPrime] [IsLocalization.AtPrime B c_P] :
    ∃ (δ e : Derivation ℂ B B) (π : B), Good δ e π := by
  have hunit : ∀ P : ℂ[X][X], P.eval X ≠ 0 → IsUnit (algebraMap ℂ[X][X] B P) := fun P hP =>
    (IsLocalization.AtPrime.isUnit_to_map_iff B c_P P).2 fun h => hP ((c_mem_P P).1 h)
  have hX1 : (X + 1 : ℂ[X]) ≠ 0 := by
    have := X_add_C_ne_zero (1 : ℂ)
    rwa [map_one] at this
  obtain ⟨-, hirr⟩ := c_dvr (B := B)
  rw [map_sub] at hirr
  generalize htd : algebraMap ℂ[X][X] B (C X) = t at hirr
  generalize hzd : algebraMap ℂ[X][X] B X = z at hirr
  have htu : IsUnit t := by
    rw [← htd]
    exact hunit _ (by rw [eval_C]; exact X_ne_zero)
  have hzu : IsUnit z := by
    rw [← hzd]
    exact hunit _ (by rw [eval_X]; exact X_ne_zero)
  have htu1 : IsUnit (t + 1) := by
    have h := hunit (C X + 1) (by rw [eval_add, eval_C, eval_one]; exact hX1)
    rwa [map_add, map_one, htd] at h
  have hzu1 : IsUnit (z + 1) := by
    have h := hunit (X + 1) (by rw [eval_add, eval_X, eval_one]; exact hX1)
    rwa [map_add, map_one, hzd] at h
  obtain ⟨τ, hτ⟩ := htu.exists_right_inv
  obtain ⟨a, ha⟩ := htu1.exists_right_inv
  obtain ⟨b, hb⟩ := hzu1.exists_right_inv
  have hτu : IsUnit τ := IsUnit.of_mul_eq_one t (by rw [mul_comm, hτ])
  have hau : IsUnit a := IsUnit.of_mul_eq_one (t + 1) (by rw [mul_comm, ha])
  have hbu : IsUnit b := IsUnit.of_mul_eq_one (z + 1) (by rw [mul_comm, hb])
  obtain ⟨De, hDe⟩ := c_der (B := B) (t * a) (z * b)
  obtain ⟨e, he⟩ := c_ext c_P.primeCompl De
  obtain ⟨Dδ, hDδ⟩ := c_der (B := B) 0 (z * b)
  obtain ⟨δ, hδ⟩ := c_ext c_P.primeCompl Dδ
  have inv : ∀ (D : Derivation ℂ B B) (u w : B), u * w = 1 → u * D w + w * D u = 0 := by
    intro D u w h
    have h1 := congrArg D h
    rwa [D.leibniz, D.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h1
  have et : e t = t * a := by
    rw [← htd, he, hDe, c_dt_C, derivative_C, derivative_X, map_one, map_one, map_zero, htd]
    ring
  have ez : e z = z * b := by
    rw [← hzd, he, hDe, c_dt_X, derivative_X, map_one, map_zero, hzd]
    ring
  have δt : δ t = 0 := by
    rw [← htd, hδ, hDδ, derivative_C, map_zero]
    ring
  have δz : δ z = z * b := by
    rw [← hzd, hδ, hDδ, derivative_X, map_one, hzd]
    ring
  have eτ : e τ = -(τ * a) := by
    have h := inv e t τ hτ
    rw [et] at h
    linear_combination τ * h - (e τ + τ * a) * hτ
  have δτ : δ τ = 0 := by
    have h := inv δ t τ hτ
    rw [δt] at h
    linear_combination τ * h - δ τ * hτ
  have δa : δ a = 0 := by
    have h := inv δ (t + 1) a ha
    rw [map_add, δt, δ.map_one_eq_zero] at h
    linear_combination a * h - δ a * ha
  have hδeb : δ b = e b := by
    have h := inv δ (z + 1) b hb
    have h' := inv e (z + 1) b hb
    rw [map_add, δz, δ.map_one_eq_zero] at h
    rw [map_add, ez, e.map_one_eq_zero] at h'
    exact hzu1.mul_left_cancel (by linear_combination h - h')
  have hk : ∀ P, (t + 1) * (z + 1) * e (algebraMap ℂ[X][X] B P) =
      algebraMap ℂ[X][X] B (c_E P) := by
    intro P
    rw [he, hDe, c_E]
    simp only [map_add, map_mul, map_one, htd, hzd]
    linear_combination (t * (z + 1) * algebraMap ℂ[X][X] B (c_dt P)) * ha +
      (z * (t + 1) * algebraMap ℂ[X][X] B (derivative P)) * hb
  have hvu : IsUnit ((t + 1) * τ) := htu1.mul hτu
  have hπ : Irreducible ((z - t) * ((t + 1) * τ)) := (irreducible_mul_isUnit hvu).2 hirr
  refine ⟨δ, e, (z - t) * ((t + 1) * τ), hπ, ?_, ?_, ?_, ?_, ?_, ⟨t, ?_⟩⟩
  · have h : δ ((z - t) * ((t + 1) * τ)) = z * b * ((t + 1) * τ) := by
      rw [δ.leibniz, δ.leibniz, δτ, map_add, map_sub, δz, δt, δ.map_one_eq_zero]
      simp only [smul_eq_mul]
      ring
    rw [h]
    exact (hzu.mul hbu).mul hvu
  · refine ⟨-(t * a ^ 3 * b), ?_⟩
    rw [← c_eπ t z a b τ hτ ha hb, e.leibniz, e.leibniz, eτ, map_add, map_sub, ez, et,
      e.map_one_eq_zero]
    simp only [smul_eq_mul]
    ring
  · have hD : ∀ x, ⁅δ, e⁆ x = (0 : Derivation ℂ B B) x := by
      refine c_uniq c_P.primeCompl _ _ fun r => ?_
      rw [c_gen ⁅δ, e⁆ ?_ ?_ r, Derivation.zero_apply]
      · rw [htd, Derivation.commutator_apply, et, δt, map_zero, δ.leibniz, δa, δt]
        simp only [smul_zero, add_zero, sub_zero]
      · rw [hzd, Derivation.commutator_apply, ez, δz, δ.leibniz, e.leibniz, hδeb, ez, δz, sub_self]
    intro x
    have h := hD x
    rw [Derivation.commutator_apply, Derivation.zero_apply] at h
    exact sub_eq_zero.1 h
  · exact c_ker c_P.primeCompl c_P.primeCompl_le_nonZeroDivisors e _ hk
  · refine c_res e _ _ hπ.not_isUnit ?_ hk
    rw [map_sub, htd, hzd]
    exact (hvu.dvd_mul_right (a := (z - t) * ((t + 1) * τ)) (b := z - t)).1 dvd_rfl
  · rw [et]
    exact htu.mul hau

theorem exists_good : ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A)
    (_ : IsDiscreteValuationRing A) (_ : Algebra ℂ A) (δ e : Derivation ℂ A A) (π : A),
    Good δ e π := by
  have hp : c_P.IsPrime := c_P_prime
  have hd : IsDomain (Localization.AtPrime c_P) :=
    IsLocalization.isDomain_localization c_P.primeCompl_le_nonZeroDivisors
  exact ⟨Localization.AtPrime c_P, inferInstance, hd, (c_dvr (B := Localization.AtPrime c_P)).1,
    inferInstance, c_good⟩

end OMA_S

end Part_c

section Part_g

open OMA.S_mo_127379
open CategoryTheory Abelian
open CategoryTheory Polynomial

namespace OMA_S

open CategoryTheory Polynomial
open OMA.S_mo_127379

section G

variable {A : Type} [CommRing A] [Algebra ℂ A] {δ e : Derivation ℂ A A} {π : A}
  {T : Type} [Ring T] [Algebra ℂ T]

theorem g_ρ_add (W : Weyl δ e T) (f g : A[X]) : W.ρ (f + g) = W.ρ f + W.ρ g :=
  Polynomial.sum_add_index f g _ (fun i => by simp) (fun i a b => by rw [map_add, mul_add])

theorem g_ρ_mono (W : Weyl δ e T) (i : ℕ) (a : A) :
    W.ρ (monomial i a) = W.d ^ i * W.ι a :=
  Polynomial.sum_monomial_index a _ (by simp)

theorem g_ρ_zero (W : Weyl δ e T) : W.ρ 0 = 0 := Polynomial.sum_zero_index _

theorem g_ρ_neg (W : Weyl δ e T) (f : A[X]) : W.ρ (-f) = -W.ρ f :=
  eq_neg_of_add_eq_zero_left (by rw [← g_ρ_add, neg_add_cancel, g_ρ_zero])

theorem g_p_pow (W : Weyl δ e T) (i : ℕ) : W.p * W.d ^ i = W.d ^ i * W.p :=
  ((show Commute W.d W.p from W.dp).pow_left i).eq.symm

theorem g_ρ_ι (W : Weyl δ e T) (a : A) (f : A[X]) : W.ρ f * W.ι a = W.ρ (C a * f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [g_ρ_add, add_mul, hf, hg, mul_add, g_ρ_add]
  | monomial i b => rw [C_mul_monomial, g_ρ_mono, g_ρ_mono, mul_assoc, ← map_mul, mul_comm b a]

theorem g_p_ρ (W : Weyl δ e T) (f : A[X]) : ∃ g : A[X], (∀ i, g.coeff i = e (f.coeff i)) ∧
    W.p * W.ρ f = W.ρ f * W.p + W.ρ g := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨f', hf', hf⟩ := hf
    obtain ⟨g', hg', hg⟩ := hg
    refine ⟨f' + g', fun i => by rw [coeff_add, coeff_add, map_add, hf', hg'], ?_⟩
    rw [g_ρ_add, g_ρ_add, mul_add, add_mul, hf, hg]
    abel
  | monomial i b =>
    refine ⟨monomial i (e b), fun j => ?_, ?_⟩
    · rw [coeff_monomial, coeff_monomial]
      split_ifs
      · rfl
      · rw [map_zero]
    · rw [g_ρ_mono, g_ρ_mono, ← mul_assoc, g_p_pow, mul_assoc, W.p_ι, mul_add, mul_assoc]

theorem g_aeval (W : Weyl δ e T) (f : ℂ[X]) :
    aeval W.d f = W.ρ (f.map (algebraMap ℂ A)) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, Polynomial.map_add, g_ρ_add, hf, hg]
  | monomial i b =>
    rw [map_monomial, g_ρ_mono, aeval_monomial, AlgHom.commutes, Algebra.commutes]

theorem g_mem_idl (hG : Good δ e π) (W : Weyl δ e T) (hN : W.NF) {s : T}
    (hs : s ∈ idl W.p) : ∃ (u : T) (f : ℂ[X]), s = u * W.p + aeval W.d f := by
  obtain ⟨v, hv⟩ := hs
  obtain ⟨u, f, rfl⟩ := hN.exR s
  obtain ⟨g, hg, hpg⟩ := g_p_ρ W f
  have h0 : (W.p * u + W.ρ f - v) * W.p + W.ρ g = 0 := by
    rw [mul_add, hpg] at hv
    rw [sub_mul, add_mul, ← hv]
    noncomm_ring
  have hg0 := (hN.uniqR _ _ h0).2
  have hl : f ∈ lifts (algebraMap ℂ A) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    obtain ⟨c, hc⟩ := hG.ker (f.coeff i) (by rw [← hg, hg0, coeff_zero])
    exact ⟨c, hc.symm⟩
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hl
  exact ⟨u, q, by rw [g_aeval, hq]⟩

theorem g_e_pow (hG : Good δ e π) (n : ℕ) : π ^ (n + 1) ∣ e (π ^ n) := by
  induction n with
  | zero => rw [pow_zero, Derivation.map_one_eq_zero]; exact dvd_zero _
  | succ n ih =>
    rw [pow_succ π n, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    obtain ⟨c, hc⟩ := ih
    obtain ⟨c', hc'⟩ := hG.eπ
    exact ⟨c' + c, by rw [hc, hc']; ring⟩

theorem g_e_dvd (hG : Good δ e π) (n : ℕ) (b : A) : ∃ c, e (π ^ n * b) = π ^ n * c := by
  obtain ⟨c, hc⟩ := g_e_pow hG n
  refine ⟨e b + b * π * c, ?_⟩
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hc]
  ring

/-- `T p` plus the right normal forms with coefficients divisible by `π ^ n` -/
def g_K0 (W : Weyl δ e T) (π : A) (n : ℕ) : AddSubgroup T where
  carrier := {x | ∃ (u : T) (f : A[X]), x = u * W.p + W.ρ (C (π ^ n) * f)}
  add_mem' := by
    rintro _ _ ⟨u, f, rfl⟩ ⟨v, g, rfl⟩
    exact ⟨u + v, f + g, by rw [mul_add, g_ρ_add, add_mul]; abel⟩
  zero_mem' := ⟨0, 0, by rw [mul_zero, g_ρ_zero, zero_mul, add_zero]⟩
  neg_mem' := by
    rintro _ ⟨u, f, rfl⟩
    exact ⟨-u, -f, by rw [mul_neg, g_ρ_neg, neg_mul, neg_add]⟩

theorem g_K0_gen (W : Weyl δ e T) (π : A) (n i : ℕ) (b : A) :
    W.d ^ i * W.ι (π ^ n * b) ∈ g_K0 W π n :=
  ⟨0, monomial i b, by rw [C_mul_monomial, g_ρ_mono, zero_mul, zero_add]⟩

theorem g_K0_p (W : Weyl δ e T) (π : A) (n : ℕ) (u : T) : u * W.p ∈ g_K0 W π n :=
  ⟨u, 0, by rw [mul_zero, g_ρ_zero, add_zero]⟩

theorem g_K0_of_gen (W : Weyl δ e T) (π : A) (n : ℕ) (s : T)
    (h : ∀ i b, s * (W.d ^ i * W.ι (π ^ n * b)) ∈ g_K0 W π n) {x : T}
    (hx : x ∈ g_K0 W π n) : s * x ∈ g_K0 W π n := by
  obtain ⟨u, f, rfl⟩ := hx
  rw [mul_add, ← mul_assoc]
  refine add_mem (g_K0_p W π n _) ?_
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [mul_add, g_ρ_add, mul_add]; exact add_mem hf hg
  | monomial i b => rw [C_mul_monomial, g_ρ_mono]; exact h i b

theorem g_K0_mul (hG : Good δ e π) (W : Weyl δ e T) (n : ℕ) (s : T) :
    ∀ x ∈ g_K0 W π n, s * x ∈ g_K0 W π n := by
  let U : Subring T :=
    { carrier := {s | ∀ x ∈ g_K0 W π n, s * x ∈ g_K0 W π n}
      mul_mem' := fun {a b} ha hb x hx => by rw [mul_assoc]; exact ha _ (hb _ hx)
      one_mem' := fun x hx => by rwa [one_mul]
      add_mem' := fun {a b} ha hb x hx => by rw [add_mul]; exact add_mem (ha _ hx) (hb _ hx)
      zero_mem' := fun x hx => by rw [zero_mul]; exact zero_mem _
      neg_mem' := fun {a} ha x hx => by rw [neg_mul]; exact neg_mem (ha _ hx) }
  have hd : W.d ∈ U := fun x hx => g_K0_of_gen W π n _ (fun i b => by
    rw [← mul_assoc, ← pow_succ']; exact g_K0_gen W π n _ _) hx
  have key : ∀ (i : ℕ) (a b : A), W.ι a * (W.d ^ i * W.ι (π ^ n * b)) ∈ g_K0 W π n := by
    intro i
    induction i with
    | zero =>
      intro a b
      have h2 : W.ι a * (W.d ^ 0 * W.ι (π ^ n * b)) = W.d ^ 0 * W.ι (π ^ n * (a * b)) := by
        rw [pow_zero, one_mul, one_mul, ← map_mul, mul_left_comm]
      rw [h2]
      exact g_K0_gen W π n 0 (a * b)
    | succ i ih =>
      intro a b
      have h2 : W.ι a * (W.d ^ (i + 1) * W.ι (π ^ n * b)) =
          W.d * (W.ι a * (W.d ^ i * W.ι (π ^ n * b))) -
            W.ι (δ a) * (W.d ^ i * W.ι (π ^ n * b)) := by
        rw [← mul_assoc W.d, W.d_ι, pow_succ']
        noncomm_ring
      rw [h2]
      exact sub_mem (hd _ (ih a b)) (ih (δ a) b)
  have hι : ∀ a, W.ι a ∈ U := fun a x hx => g_K0_of_gen W π n _ (fun i b => key i a b) hx
  have hp : W.p ∈ U := by
    intro x hx
    refine g_K0_of_gen W π n _ (fun i b => ?_) hx
    obtain ⟨c, hc⟩ := g_e_dvd hG n b
    have h2 : W.p * (W.d ^ i * W.ι (π ^ n * b)) =
        W.d ^ i * W.ι (π ^ n * b) * W.p + W.d ^ i * W.ι (π ^ n * c) := by
      rw [← mul_assoc, g_p_pow, mul_assoc, W.p_ι, hc, mul_add, mul_assoc]
    rw [h2]
    exact add_mem (g_K0_p W π n _) (g_K0_gen W π n _ _)
  have hU := W.gen U hι hd hp
  have hs : s ∈ U := hU ▸ Subring.mem_top s
  exact hs

/-- `g_K0` as a left ideal -/
def g_K (hG : Good δ e π) (W : Weyl δ e T) (n : ℕ) : Submodule T T where
  carrier := g_K0 W π n
  add_mem' := fun h1 h2 => add_mem h1 h2
  zero_mem' := zero_mem _
  smul_mem' := fun s x hx => g_K0_mul hG W n s x hx

/-- the left ideal of `idl p` generated by `d ^ j` and `T p` -/
def g_L (W : Weyl δ e T) (j : ℕ) : Submodule (idl W.p) (idl W.p) where
  carrier := {s | ∃ (t : idl W.p) (u : T), (s : T) = t * W.d ^ j + u * W.p}
  add_mem' := by
    rintro a b ⟨t, u, h⟩ ⟨t', u', h'⟩
    exact ⟨t + t', u + u', by
      rw [Subring.coe_add, Subring.coe_add, h, h', add_mul, add_mul]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro r s ⟨t, u, h⟩
    refine ⟨r * t, r * u, ?_⟩
    change (r : T) * s = (r : T) * t * W.d ^ j + (r : T) * u * W.p
    rw [h, mul_add, mul_assoc, mul_assoc]

theorem g_step [IsDomain A] (hG : Good δ e π) (W : Weyl δ e T) (hN : W.NF) (N : ℕ)
    (s : idl W.p) (hs : (s : T) * W.ι (π ^ N) ∈ g_K0 W π (N + 1)) :
    (s : T) ∈ Submodule.span T {W.p} := by
  obtain ⟨u, f, hsf⟩ := g_mem_idl hG W hN s.2
  obtain ⟨c, hc⟩ := g_e_pow hG N
  have h1 : u * W.p * W.ι (π ^ N) ∈ g_K0 W π (N + 1) := by
    rw [mul_assoc, W.p_ι, hc, mul_add, ← mul_assoc]
    refine add_mem (g_K0_p W π _ _) (g_K0_mul hG W _ u _ ?_)
    have := g_K0_gen W π (N + 1) 0 c
    rwa [pow_zero, one_mul] at this
  have h2 : W.ρ (C (π ^ N) * f.map (algebraMap ℂ A)) ∈ g_K0 W π (N + 1) := by
    have h3 : (s : T) * W.ι (π ^ N) =
        u * W.p * W.ι (π ^ N) + W.ρ (C (π ^ N) * f.map (algebraMap ℂ A)) := by
      rw [hsf, add_mul, g_aeval, g_ρ_ι]
    rw [h3] at hs
    exact (AddSubgroup.add_mem_cancel_left _ h1).1 hs
  obtain ⟨v, g, hvg⟩ := h2
  have h5 := (hN.uniqR v (C (π ^ (N + 1)) * g + -(C (π ^ N) * f.map (algebraMap ℂ A)))
    (by rw [g_ρ_add, g_ρ_neg, hvg]; abel)).2
  have h6 : f = 0 := by
    ext i
    have h7 := congrArg (fun q => q.coeff i) h5
    simp only [coeff_add, coeff_neg, coeff_C_mul, coeff_map, coeff_zero] at h7
    rw [coeff_zero]
    by_contra hne
    have h8 : algebraMap ℂ A (f.coeff i) = π * g.coeff i := by
      apply mul_left_cancel₀ (pow_ne_zero N hG.irr.ne_zero)
      linear_combination -h7
    have h9 : IsUnit (algebraMap ℂ A (f.coeff i)) := (isUnit_iff_ne_zero.2 hne).map _
    rw [h8] at h9
    exact hG.irr.not_isUnit (isUnit_of_mul_isUnit_left h9)
  rw [hsf, h6, map_zero, add_zero]
  exact Submodule.smul_mem _ u (Submodule.mem_span_singleton_self _)

theorem g_L_lt [IsDomain A] (hG : Good δ e π) (W : Weyl δ e T) (hN : W.NF) (j : ℕ) :
    g_L W (j + 1) < g_L W j := by
  have hd : W.d ∈ idl W.p := ⟨W.d, W.dp.symm⟩
  refine lt_of_le_not_ge ?_ ?_
  · rintro s ⟨t, u, h⟩
    refine ⟨t * ⟨W.d, hd⟩, u, ?_⟩
    change (s : T) = (t : T) * W.d * W.d ^ j + u * W.p
    rw [h, pow_succ', mul_assoc]
  · intro h
    have h0 : (⟨W.d ^ j, pow_mem hd j⟩ : idl W.p) ∈ g_L W j := ⟨1, 0, by simp⟩
    obtain ⟨t, u, htu⟩ := h h0
    obtain ⟨u', f, hf⟩ := g_mem_idl hG W hN t.2
    have htu' : (t : T) * W.d ^ (j + 1) + u * W.p - W.d ^ j = 0 := sub_eq_zero.2 htu.symm
    have h1 : (u' * W.d ^ (j + 1) + u) * W.p +
        W.ρ ((f * X ^ (j + 1) - X ^ j).map (algebraMap ℂ A)) = 0 := by
      rw [← htu', ← g_aeval, map_sub, map_mul, map_pow, map_pow, aeval_X, add_mul, mul_assoc,
        ← g_p_pow, hf]
      noncomm_ring
    have h2 := (hN.uniqR _ _ h1).2
    have h3 : f * X ^ (j + 1) - X ^ j = 0 :=
      Polynomial.map_injective _ (algebraMap ℂ A).injective (by rw [h2, Polynomial.map_zero])
    have h4 := congrArg (fun q => q.coeff j) h3
    simp [coeff_mul_X_pow'] at h4

theorem kdim_S [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π) (W : Weyl δ e T)
    (hN : W.NF) : ¬ intervalKrullDimLE 2 (⊥ : Submodule (idl W.p) (idl W.p)) ⊤ := by
  refine OMA_Hom.Helper3.not_two_of_ideals (idl W.p) (Submodule.span T {W.p}) ?_
    (Submodule.mem_span_singleton_self _) ?_ (g_K hG W) ?_ ?_ ?_ (g_L W) ?_ ?_
  · intro i hi
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hi
    exact ⟨W.p * u, (mul_assoc _ _ _).symm⟩
  · intro x hx
    exact (hN.uniqR x 0 (by rw [hx, g_ρ_zero, add_zero])).1
  · refine antitone_nat_of_succ_le fun n => ?_
    rintro _ ⟨u, f, rfl⟩
    exact ⟨u, C π * f, by rw [pow_succ, C_mul, mul_assoc]⟩
  · exact fun n => ⟨1, 0, by rw [mul_zero, g_ρ_zero, one_mul, add_zero]⟩
  · intro N
    refine ⟨N, le_rfl, W.ι (π ^ N), ?_, fun s hs => g_step hG W hN N s hs⟩
    have := g_K0_gen W π N 0 1
    rwa [pow_zero, one_mul, mul_one] at this
  · exact strictAnti_nat_of_succ_lt fun j => g_L_lt hG W hN j
  · intro j s hs
    obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.1 hs
    refine ⟨0, u, ?_⟩
    rw [← hu, Subring.coe_zero, zero_mul, zero_add, smul_eq_mul]

end G

end OMA_S

end Part_g

section Part_e2

open CategoryTheory Polynomial

namespace OMA_S

open Polynomial

section E2

variable {A : Type} [CommRing A] [Algebra ℂ A] {δ e : Derivation ℂ A A} {π : A}
  {T : Type} [Ring T] [Algebra ℂ T]

theorem e2_noeth_sub {S M : Type} [Ring S] [AddCommGroup M] [Module S M] (N : Submodule S M)
    (φ : ℂ[X] →+* S) (s : Finset M)
    (h : ∀ x ∈ N, x ∈ AddSubgroup.closure {x | ∃ (f : ℂ[X]) (g : M), g ∈ s ∧ x = φ f • g}) :
    IsNoetherian S N := by
  let _ : Module ℂ[X] M := Module.compHom M φ
  let _ : Module ℂ[X] S := Module.compHom S φ
  have : IsScalarTower ℂ[X] S M := ⟨fun f x m => mul_smul (φ f) x m⟩
  have hP : IsNoetherian ℂ[X] (Submodule.span ℂ[X] (s : Set M)) :=
    isNoetherian_span_of_finite ℂ[X] s.finite_toSet
  refine isNoetherian_submodule.2 fun L hL => ?_
  refine Submodule.FG.of_restrictScalars ℂ[X] ?_
  refine isNoetherian_submodule.1 hP _ fun x hx => ?_
  have h2 : AddSubgroup.closure {x | ∃ (f : ℂ[X]) (g : M), g ∈ s ∧ x = φ f • g} ≤
      (Submodule.span ℂ[X] (s : Set M)).toAddSubgroup := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨f, g, hg, rfl⟩
    exact (Submodule.span ℂ[X] (s : Set M)).smul_mem f (Submodule.subset_span hg)
  exact h2 (h x (hL hx))

theorem e2_comm (W : Weyl δ e T) (f : ℂ[X]) :
    W.p * aeval W.d f = aeval W.d f * W.p := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, mul_add, add_mul, hf, hg]
  | monomial n a =>
    rw [aeval_monomial, ← mul_assoc, ← Algebra.commutes, mul_assoc, mul_assoc,
      ((show Commute W.d W.p from W.dp).pow_left n).eq]

theorem e2_left [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π) (W : Weyl δ e T)
    [IsNoetherianRing T] : IsNoetherianRing (idl W.p) := by
  have hIS : ∀ i ∈ Submodule.span T {W.p}, i ∈ idl W.p := by
    intro i hi
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hi
    exact ⟨W.p * u, (mul_assoc _ _ _).symm⟩
  have hI : ∀ i ∈ Submodule.span T {W.p}, ∀ s ∈ idl W.p, i * s ∈ Submodule.span T {W.p} := by
    intro i hi s hs
    obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1 hi
    obtain ⟨v, hv⟩ := hs
    exact Submodule.mem_span_singleton.2
      ⟨u * v, by rw [smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc, hv]⟩
  obtain ⟨x, hx⟩ := hG.unit
  obtain ⟨c, hc⟩ := hx.exists_left_inv
  have h1 : W.ι c * W.p * W.ι x + -(W.ι c * W.ι x) * W.p * 1 = 1 := by
    have h2 : W.ι c * W.ι (e x) = 1 := by rw [← map_mul, hc, map_one]
    rw [mul_assoc (W.ι c), W.p_ι, mul_add, h2]
    noncomm_ring
  refine OMA_Hom.Helper3.isNoetherianRing_of_killed (idl W.p) (Submodule.span T {W.p}) hIS hI
    ![W.ι c * W.p, -(W.ι c * W.ι x) * W.p] ![W.ι x, 1] ?_ ?_ fun J => ?_
  · exact Fin.forall_fin_two.2 ⟨Submodule.mem_span_singleton.2 ⟨_, rfl⟩,
      Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩
  · rw [Fin.sum_univ_two]
    exact h1
  · obtain ⟨s, -, h⟩ := ker_fg hG W (T ⧸ J)
    let φ : ℂ[X] →+* idl W.p := (aeval (R := ℂ) W.d).toRingHom.codRestrict (idl W.p)
      fun f => ⟨aeval W.d f, e2_comm W f⟩
    exact e2_noeth_sub _ φ s fun x hx => h x (hx W.p (Submodule.mem_span_singleton_self _))

/-- the opposite data -/
noncomputable def e2_op (W : Weyl δ e T) : Weyl δ e Tᵐᵒᵖ where
  ι := W.ι.toOpposite fun a b => (Commute.all a b).map W.ι
  d := -MulOpposite.op W.d
  p := -MulOpposite.op W.p
  d_ι := fun a => by
    change -MulOpposite.op W.d * MulOpposite.op (W.ι a) =
      MulOpposite.op (W.ι a) * -MulOpposite.op W.d + MulOpposite.op (W.ι (δ a))
    rw [neg_mul, mul_neg, ← MulOpposite.op_mul, ← MulOpposite.op_mul, W.d_ι, MulOpposite.op_add]
    abel
  p_ι := fun a => by
    change -MulOpposite.op W.p * MulOpposite.op (W.ι a) =
      MulOpposite.op (W.ι a) * -MulOpposite.op W.p + MulOpposite.op (W.ι (e a))
    rw [neg_mul, mul_neg, ← MulOpposite.op_mul, ← MulOpposite.op_mul, W.p_ι, MulOpposite.op_add]
    abel
  dp := by
    rw [neg_mul_neg, neg_mul_neg, ← MulOpposite.op_mul, ← MulOpposite.op_mul, W.dp]
  gen := fun U hι hd hp => by
    have h := W.gen U.unop hι (by simpa using U.neg_mem hd) (by simpa using U.neg_mem hp)
    refine eq_top_iff.2 fun x _ => ?_
    have hx : x.unop ∈ U.unop := h ▸ Subring.mem_top _
    exact hx

theorem e2_aeval_op (W : Weyl δ e T) (f : ℂ[X]) :
    MulOpposite.op (aeval W.d f) = aeval (e2_op W).d (f.comp (-X)) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, MulOpposite.op_add, hf, hg, add_comp, map_add]
  | monomial n a =>
    rw [aeval_monomial, monomial_comp, map_mul, map_pow, map_neg, aeval_X, aeval_C,
      MulOpposite.op_mul, MulOpposite.op_pow, ← MulOpposite.algebraMap_apply, ← Algebra.commutes]
    change _ = _ * (- -MulOpposite.op W.d) ^ n
    rw [neg_neg]

/-- `T p` as an additive subgroup of the opposite ring -/
def e2_I (W : Weyl δ e T) : AddSubgroup Tᵐᵒᵖ where
  carrier := {x | ∃ u : T, x = MulOpposite.op (u * W.p)}
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u + v, by rw [add_mul, MulOpposite.op_add]⟩
  zero_mem' := ⟨0, by rw [zero_mul, MulOpposite.op_zero]⟩
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨-u, by rw [neg_mul, MulOpposite.op_neg]⟩

/-- polynomials occurring in the normal forms of the elements of `H` -/
noncomputable def e2_a (W : Weyl δ e T) (H : Submodule Tᵐᵒᵖ Tᵐᵒᵖ) : Ideal ℂ[X] where
  carrier := {f | ∃ u : T, MulOpposite.op (u * W.p + aeval W.d f) ∈ H}
  add_mem' := by
    rintro f g ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨u + v, ?_⟩
    have h := H.add_mem hu hv
    have h' : (u + v) * W.p + aeval W.d (f + g) =
        u * W.p + aeval W.d f + (v * W.p + aeval W.d g) := by
      rw [map_add, add_mul]
      abel
    rw [h', MulOpposite.op_add]
    exact h
  zero_mem' := ⟨0, by rw [map_zero, zero_mul, add_zero, MulOpposite.op_zero]; exact H.zero_mem⟩
  smul_mem' := by
    rintro c f ⟨u, hu⟩
    refine ⟨u * aeval W.d c, ?_⟩
    have h := H.smul_mem (MulOpposite.op (aeval W.d c)) hu
    have h' : u * aeval W.d c * W.p + aeval W.d (c • f) =
        (u * W.p + aeval W.d f) * aeval W.d c := by
      rw [smul_eq_mul, mul_comm c f, map_mul, add_mul, mul_assoc u, mul_assoc u, e2_comm]
    rw [h', MulOpposite.op_mul]
    exact h

/-- the image of `ker p` under multiplication by `p` -/
theorem e2_chase (W : Weyl δ e T) (H : Submodule Tᵐᵒᵖ Tᵐᵒᵖ) (P : Submodule (idl W.p).op Tᵐᵒᵖ)
    (hP : ∀ x ∈ H, MulOpposite.op W.p * x ∈ P) (φ : ℂ[X] →+* (idl W.p).op)
    (hφ : ∀ f, (φ f : Tᵐᵒᵖ) = aeval (e2_op W).d f) (s : Finset (Tᵐᵒᵖ ⧸ H)) (r : Tᵐᵒᵖ ⧸ H → Tᵐᵒᵖ)
    (hr : ∀ m, H.mkQ (r m) = m) (m : Tᵐᵒᵖ ⧸ H)
    (hm : m ∈ AddSubgroup.closure
      {x | ∃ (f : ℂ[X]) (g : Tᵐᵒᵖ ⧸ H), g ∈ s ∧ x = (aeval (e2_op W).d f) • g}) :
    ∀ u, H.mkQ u = m → P.mkQ (MulOpposite.op W.p * u) ∈ AddSubgroup.closure
      {x | ∃ (f : ℂ[X]) (g : Tᵐᵒᵖ ⧸ P), (∃ g' ∈ s, g = P.mkQ (MulOpposite.op W.p * r g')) ∧
        x = φ f • g} := by
  induction hm using AddSubgroup.closure_induction with
  | mem m hm =>
    obtain ⟨f, g, hg, rfl⟩ := hm
    intro u hu
    refine AddSubgroup.subset_closure ⟨f, _, ⟨g, hg, rfl⟩, ?_⟩
    have h1 : u - aeval (e2_op W).d f * r g ∈ H :=
      (Submodule.Quotient.mk_eq_zero H).1 (by
        change H.mkQ (u - aeval (e2_op W).d f • r g) = 0
        rw [map_sub, hu, map_smul, hr, sub_self])
    have h2 := hP _ h1
    have hc := e2_comm (e2_op W) f
    have h3 : MulOpposite.op W.p * aeval (e2_op W).d f =
        aeval (e2_op W).d f * MulOpposite.op W.p := by
      change -MulOpposite.op W.p * _ = _ * -MulOpposite.op W.p at hc
      rw [neg_mul, mul_neg] at hc
      exact neg_injective hc
    have h4 : φ f • (MulOpposite.op W.p * r g) =
        aeval (e2_op W).d f * (MulOpposite.op W.p * r g) := by
      rw [← hφ]
      rfl
    rw [← map_smul, h4, ← mul_assoc, ← h3, mul_assoc]
    refine (Submodule.Quotient.eq P).2 ?_
    rw [← mul_sub]
    exact h2
  | zero =>
    intro u hu
    have h1 : u ∈ H := (Submodule.Quotient.mk_eq_zero H).1 hu
    have h2 : P.mkQ (MulOpposite.op W.p * u) = 0 :=
      (Submodule.Quotient.mk_eq_zero P).2 (hP u h1)
    rw [h2]
    exact zero_mem _
  | add m m' _ _ hm hm' =>
    intro u hu
    have h1 := hm (r m) (hr m)
    have h2 := hm' (u - r m) (by rw [map_sub, hu, hr, add_sub_cancel_left])
    have h3 := add_mem h1 h2
    rwa [← map_add, ← mul_add, add_sub_cancel] at h3
  | neg m _ hm =>
    intro u hu
    have h1 := neg_mem (hm (-u) (by rw [map_neg, hu, neg_neg]))
    rwa [← map_neg, mul_neg, neg_neg] at h1

theorem e2_right [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π) (W : Weyl δ e T)
    (hN : W.NF) [IsNoetherianRing Tᵐᵒᵖ] : IsNoetherianRing (idl W.p).op := by
  classical
  have hIS : ∀ i ∈ e2_I W, i ∈ (idl W.p).op := by
    rintro _ ⟨u, rfl⟩
    exact ⟨W.p * u, (mul_assoc _ _ _).symm⟩
  have hIA : ∀ i ∈ e2_I W, ∀ a : Tᵐᵒᵖ, i * a ∈ e2_I W := by
    rintro _ ⟨u, rfl⟩ a
    exact ⟨a.unop * u, by rw [mul_assoc, MulOpposite.op_mul a.unop, MulOpposite.op_unop]⟩
  refine OMA_Hom.Helper3.isNoetherianRing_of_quot (idl W.p).op (e2_I W) hIS hIA fun H => ?_
  have hP : ∀ x ∈ H, MulOpposite.op W.p * x ∈
      OMA_Hom.Helper3.prodSub (idl W.p).op (e2_I W) H := fun x hx =>
    Submodule.subset_span ⟨MulOpposite.op W.p, ⟨1, by rw [one_mul]⟩, x, hx, rfl⟩
  generalize OMA_Hom.Helper3.prodSub (idl W.p).op (e2_I W) H = P at hP ⊢
  let φ : ℂ[X] →+* (idl W.p).op := (aeval (R := ℂ) (e2_op W).d).toRingHom.codRestrict (idl W.p).op
    fun f => by
      have hc := e2_comm (e2_op W) f
      change -MulOpposite.op W.p * _ = _ * -MulOpposite.op W.p at hc
      rw [neg_mul, mul_neg] at hc
      exact ⟨_, (congrArg MulOpposite.unop (neg_injective hc)).symm⟩
  have hφ : ∀ f, (φ f : Tᵐᵒᵖ) = aeval (e2_op W).d f := fun f => rfl
  obtain ⟨s, -, hs⟩ := ker_fg hG (e2_op W) (Tᵐᵒᵖ ⧸ H)
  choose r hr using H.mkQ_surjective
  obtain ⟨f0, hf0⟩ := (IsPrincipalIdealRing.principal (e2_a W H)).principal
  have hf0' : f0 ∈ e2_a W H := by
    rw [hf0]
    exact Submodule.mem_span_singleton_self _
  obtain ⟨u0, hu0⟩ := hf0'
  refine e2_noeth_sub _ φ (insert (P.mkQ (MulOpposite.op (u0 * W.p + aeval W.d f0)))
    (s.image fun g => P.mkQ (MulOpposite.op W.p * r g))) ?_
  rintro _ ⟨y, ⟨hyH, ⟨⟨y', hy'⟩, rfl⟩⟩, rfl⟩
  obtain ⟨u, f, huf⟩ := g_mem_idl hG W hN (s := y'.unop) hy'
  have hy : y' = MulOpposite.op (u * W.p + aeval W.d f) := by rw [← huf, MulOpposite.op_unop]
  subst hy
  change MulOpposite.op (u * W.p + aeval W.d f) ∈ H at hyH
  have hf : f ∈ e2_a W H := ⟨u, hyH⟩
  rw [hf0] at hf
  obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 hf
  have h1 : MulOpposite.op (u * W.p + aeval W.d f) =
      MulOpposite.op (aeval W.d q) * MulOpposite.op (u0 * W.p + aeval W.d f0) +
        MulOpposite.op W.p * MulOpposite.op (u - u0 * aeval W.d q) := by
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_add, ← hq, smul_eq_mul,
      mul_comm q f0, map_mul, add_mul, sub_mul, mul_assoc u0, mul_assoc u0, e2_comm]
    congr 1
    abel
  have h2 : MulOpposite.op W.p * MulOpposite.op (u - u0 * aeval W.d q) ∈ H := by
    have h3 := H.sub_mem hyH (H.smul_mem (MulOpposite.op (aeval W.d q)) hu0)
    rwa [h1, smul_eq_mul, add_sub_cancel_left] at h3
  have h4 : (e2_op W).p • H.mkQ (MulOpposite.op (u - u0 * aeval W.d q)) = 0 := by
    refine (Submodule.Quotient.mk_eq_zero H).2 ?_
    change -MulOpposite.op W.p * _ ∈ H
    rw [neg_mul]
    exact H.neg_mem h2
  have h5 := e2_chase W H P hP φ hφ s r hr _ (hs _ h4) _ rfl
  change P.mkQ (MulOpposite.op (u * W.p + aeval W.d f)) ∈ _
  rw [h1, map_add]
  refine add_mem (AddSubgroup.subset_closure
    ⟨q.comp (-X), _, Finset.mem_insert_self _ _, ?_⟩) (AddSubgroup.closure_mono ?_ h5)
  · rw [← map_smul, e2_aeval_op, ← hφ]
    rfl
  · rintro _ ⟨f, _, ⟨g, hg, rfl⟩, rfl⟩
    exact ⟨f, _, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hg), rfl⟩

theorem noeth_S [IsDomain A] [IsDiscreteValuationRing A] (hG : Good δ e π) (W : Weyl δ e T)
    (hN : W.NF) [IsNoetherianRing T] [IsNoetherianRing Tᵐᵒᵖ] :
    IsNoetherianRing (idl W.p) ∧ IsNoetherianRing (idl W.p)ᵐᵒᵖ := by
  refine ⟨e2_left hG W, ?_⟩
  have h := e2_right hG W hN
  let E : (idl W.p).op ≃+* (idl W.p)ᵐᵒᵖ :=
    { toFun := fun x => MulOpposite.op ⟨x.1.unop, x.2⟩
      invFun := fun x => ⟨MulOpposite.op x.unop.1, x.unop.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      map_mul' := fun x y => rfl
      map_add' := fun x y => rfl }
  exact isNoetherianRing_of_ringEquiv _ E

end E2

end OMA_S

end Part_e2

section Part_d1

open CategoryTheory Abelian

namespace OMA_S

section D1

open CategoryTheory OMA_Ore

theorem d1_coeff_mul_C {A : Type} [CommRing A] {δ : RingDeriv A} (b : DiffOre A δ) (c : A)
    (k N : ℕ) (hN : ∀ i, N ≤ i → b.coeff i = 0) :
    (b * DiffOre.C c).coeff k =
      ∑ i ∈ Finset.range N, b.coeff i * (Nat.choose i k • δ^[i - k] c) := by
  have h1 : b = ∑ i ∈ Finset.range N, DiffOre.monomial i (b.coeff i) := by
    refine DiffOre.coeff_ext fun n => ?_
    rw [DiffOre.coeff_sum]
    simp only [DiffOre.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · exact hN n (not_lt.1 h)
  conv_lhs => rw [h1]
  rw [Finset.sum_mul, DiffOre.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DiffOre.C_apply, DiffOre.monomial_mul_monomial, DiffOre.coeff_sum]
  simp only [add_zero, DiffOre.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul, mul_zero]

theorem d1_br_top {A : Type} [CommRing A] {δ : RingDeriv A} (b : DiffOre A δ) (c : A) (n : ℕ)
    (h : ∀ i, n + 1 < i → b.coeff i = 0) (i : ℕ) (hi : n < i) :
    (b * DiffOre.C c - DiffOre.C c * b).coeff i = 0 := by
  rw [DiffOre.coeff_sub, DiffOre.coeff_C_mul,
    d1_coeff_mul_C b c i (n + 2) (fun j hj => h j (by omega))]
  rcases Nat.lt_or_ge (n + 1) i with h1 | h1
  · rw [h i h1, mul_zero, sub_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have h2 := Finset.mem_range.1 hj
    rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul, mul_zero]
  · obtain rfl : i = n + 1 := by omega
    have h3 : ∑ j ∈ Finset.range (n + 1), b.coeff j * (Nat.choose j (n + 1) • δ^[j - (n + 1)] c)
        = 0 := Finset.sum_eq_zero fun j hj => by
      have h2 := Finset.mem_range.1 hj
      rw [Nat.choose_eq_zero_of_lt (by omega), zero_smul, mul_zero]
    rw [Finset.sum_range_succ, h3, Nat.choose_self, Nat.sub_self, one_smul, zero_add]
    show b.coeff (n + 1) * c - c * b.coeff (n + 1) = 0
    ring

theorem d1_br_coeff {A : Type} [CommRing A] {δ : RingDeriv A} (b : DiffOre A δ) (c : A) (n : ℕ)
    (h : ∀ i, n + 1 < i → b.coeff i = 0) :
    (b * DiffOre.C c - DiffOre.C c * b).coeff n = ((n + 1 : ℕ) : A) * b.coeff (n + 1) * δ c := by
  rw [DiffOre.coeff_sub, DiffOre.coeff_C_mul,
    d1_coeff_mul_C b c n (n + 2) (fun j hj => h j (by omega))]
  have h3 : ∑ j ∈ Finset.range n, b.coeff j * (Nat.choose j n • δ^[j - n] c) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.1 hj), zero_smul, mul_zero]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, h3, Nat.choose_self, Nat.sub_self, one_smul,
    zero_add, Nat.choose_succ_self_right, Nat.add_sub_cancel_left, nsmul_eq_mul]
  show b.coeff n * c + b.coeff (n + 1) * (((n + 1 : ℕ) : A) * δ c) - c * b.coeff n = _
  ring

theorem d1_top_unit {A : Type} [CommRing A] [Algebra ℂ A] {δ : RingDeriv A} {π : A}
    (hδ : IsUnit (δ π)) (H : AddSubgroup (DiffOre A δ))
    (hbr : ∀ b ∈ H, b * DiffOre.C π - DiffOre.C π * b ∈ H)
    (h1 : ∀ a, IsUnit a → DiffOre.C a ∈ H → 1 ∈ H) (n : ℕ) :
    ∀ b ∈ H, (∀ i, n < i → b.coeff i = 0) → IsUnit (b.coeff n) → 1 ∈ H := by
  induction n with
  | zero =>
    intro b hb h hu
    refine h1 _ hu ?_
    have h2 : DiffOre.C (b.coeff 0) = b := by
      refine DiffOre.coeff_ext fun i => ?_
      rw [DiffOre.coeff_C]
      split_ifs with hi
      · rw [hi]
      · exact (h i (Nat.pos_of_ne_zero hi)).symm
    rw [h2]
    exact hb
  | succ n ih =>
    intro b hb h hu
    refine ih _ (hbr b hb) (d1_br_top b π n h) ?_
    rw [d1_br_coeff b π n h]
    refine (IsUnit.mul ?_ hu).mul hδ
    have h4 : IsUnit ((n + 1 : ℕ) : ℂ) := (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)).isUnit
    simpa using h4.map (algebraMap ℂ A)

theorem d1_unit_or_dvd {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
    (hπ : Irreducible π) (a : A) : IsUnit a ∨ π ∣ a := by
  by_cases h : IsUnit a
  · exact Or.inl h
  · right
    have h1 := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
    have h2 : a ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal a).2 h
    rw [h1] at h2
    exact Ideal.mem_span_singleton.1 h2

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A] [IsDiscreteValuationRing A]
  {δ : RingDeriv A} {π : A}

theorem d1_dich (hπ : Irreducible π) (hδ : IsUnit (δ π)) (H Q : AddSubgroup (DiffOre A δ))
    (hbr : ∀ b ∈ H, b * DiffOre.C π - DiffOre.C π * b ∈ H)
    (h1 : ∀ a, IsUnit a → DiffOre.C a ∈ H → 1 ∈ H)
    (hQ : ∀ n a, ∃ q ∈ Q, q ∈ H ∧ (∀ i, n < i → q.coeff i = 0) ∧ q.coeff n = π * a) (n : ℕ) :
    ∀ b ∈ H, (∀ i, n ≤ i → b.coeff i = 0) → b ∈ Q ∨ 1 ∈ H := by
  induction n with
  | zero =>
    intro b _ h
    left
    have h2 : b = 0 := DiffOre.coeff_ext fun i => h i (Nat.zero_le i)
    rw [h2]
    exact zero_mem Q
  | succ n ih =>
    intro b hb h
    rcases d1_unit_or_dvd hπ (b.coeff n) with hu | ⟨a, ha⟩
    · exact Or.inr (d1_top_unit hδ H hbr h1 n b hb h hu)
    · obtain ⟨q, hq, hqH, hq1, hq2⟩ := hQ n a
      rcases ih (b - q) (sub_mem hb hqH) (fun i hi => by
        rw [DiffOre.coeff_sub]
        rcases Nat.eq_or_lt_of_le hi with rfl | hi
        · rw [ha, hq2, sub_self]
        · rw [h i hi, hq1 i hi, sub_zero]) with h3 | h3
      · left
        have h4 := add_mem h3 hq
        rwa [sub_add_cancel] at h4
      · exact Or.inr h3

theorem d1_left (hπ : Irreducible π) (hδ : IsUnit (δ π)) (L : Ideal (DiffOre A δ))
    (hP : DiffOre.C π ∈ L) {b : DiffOre A δ} (hb : b ∈ L) :
    (∃ q, b = q * DiffOre.C π) ∨ 1 ∈ L := by
  have key := d1_dich hπ hδ L.toAddSubgroup
    (Submodule.span (DiffOre A δ) {(DiffOre.C π : DiffOre A δ)}).toAddSubgroup
    (fun b hb => show b * DiffOre.C π - DiffOre.C π * b ∈ L from
      sub_mem (L.mul_mem_left b hP) (L.mul_mem_left _ (show b ∈ L from hb)))
    (fun a ha hCa => by
      obtain ⟨v, hv⟩ := ha.exists_left_inv
      have h2 := L.mul_mem_left (DiffOre.C v) (show DiffOre.C a ∈ L from hCa)
      rw [← map_mul, hv, map_one] at h2
      exact h2)
    (fun n a => by
      refine ⟨DiffOre.monomial n a * DiffOre.C π, ?_, show _ ∈ L from L.mul_mem_left _ hP, fun i hi => ?_, ?_⟩
      · show (DiffOre.monomial n a : DiffOre A δ) • (DiffOre.C π : DiffOre A δ) ∈
          Submodule.span (DiffOre A δ) {(DiffOre.C π : DiffOre A δ)}
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · refine DiffOre.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (DiffOre.natDegree_mul_le _ _) ?_)
        have h2 := DiffOre.natDegree_monomial_le (δ := δ) n a
        rw [DiffOre.natDegree_C]
        omega
      · have h2 := DiffOre.coeff_mul_of_natDegree_le (DiffOre.natDegree_monomial_le (δ := δ) n a)
          (DiffOre.natDegree_C (δ := δ) π).le
        rw [add_zero, DiffOre.coeff_monomial_same, DiffOre.coeff_C_zero] at h2
        rw [h2, mul_comm])
    (b.natDegree + 1) b hb
    (fun i hi => DiffOre.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi))
  rcases key with h | h
  · have h' : b ∈ Submodule.span (DiffOre A δ) {(DiffOre.C π : DiffOre A δ)} := h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.1 h'
    exact Or.inl ⟨q, hq.symm⟩
  · exact Or.inr h

theorem d1_right (hπ : Irreducible π) (hδ : IsUnit (δ π)) (H : AddSubgroup (DiffOre A δ))
    (hH : ∀ x ∈ H, ∀ t, x * t ∈ H) (hP : DiffOre.C π ∈ H) {b : DiffOre A δ} (hb : b ∈ H) :
    (∃ q, b = DiffOre.C π * q) ∨ 1 ∈ H := by
  let Q : AddSubgroup (DiffOre A δ) :=
    { carrier := {x | ∃ q, x = DiffOre.C π * q}
      add_mem' := by
        rintro _ _ ⟨q, rfl⟩ ⟨q', rfl⟩
        exact ⟨q + q', (mul_add _ _ _).symm⟩
      zero_mem' := ⟨0, (mul_zero _).symm⟩
      neg_mem' := by
        rintro _ ⟨q, rfl⟩
        exact ⟨-q, (mul_neg _ _).symm⟩ }
  exact d1_dich hπ hδ H Q
    (fun b hb => sub_mem (hH b hb _) (hH _ hP _))
    (fun a ha hCa => by
      obtain ⟨v, hv⟩ := ha.exists_right_inv
      have h2 := hH _ hCa (DiffOre.C v)
      rw [← map_mul, hv, map_one] at h2
      exact h2)
    (fun n a => by
      refine ⟨DiffOre.C π * DiffOre.monomial n a, ⟨_, rfl⟩, hH _ hP _, fun i hi => ?_, ?_⟩
      · rw [DiffOre.coeff_C_mul, DiffOre.coeff_monomial, if_neg (by omega), mul_zero]
      · rw [DiffOre.coeff_C_mul, DiffOre.coeff_monomial_same])
    (b.natDegree + 1) b hb
    (fun i hi => DiffOre.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi))

theorem d1_functional (hπ : Irreducible π) (J : Ideal (DiffOre A δ))
    [Module.Projective (DiffOre A δ) J] {j : DiffOre A δ} (hj : j ∉ J)
    (hPj : DiffOre.C π * j ∈ J) :
    ∃ φ : J →ₗ[DiffOre A δ] DiffOre A δ, ∀ q, φ ⟨DiffOre.C π * j, hPj⟩ ≠ DiffOre.C π * q := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s, hs⟩ := Module.projective_def.1 (inferInstance : Module.Projective (DiffOre A δ) J)
  have h1 : ∀ i : J, ∃ q, (s ⟨DiffOre.C π * j, hPj⟩) i = DiffOre.C π * q := fun i =>
    hcon ((Finsupp.lapply i).comp s)
  choose q hq using h1
  have h2 := hs ⟨DiffOre.C π * j, hPj⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h2
  let y : J := ∑ i ∈ (s ⟨DiffOre.C π * j, hPj⟩).support, q i • i
  have h3 : (DiffOre.C π : DiffOre A δ) • y = ⟨DiffOre.C π * j, hPj⟩ := by
    show (DiffOre.C π : DiffOre A δ) •
      (∑ i ∈ (s ⟨DiffOre.C π * j, hPj⟩).support, q i • i) = _
    rw [Finset.smul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
    rw [hq i, mul_smul]
    rfl
  have h4 : DiffOre.C π * (y : DiffOre A δ) = DiffOre.C π * j := congrArg Subtype.val h3
  have hP0 : (DiffOre.C π : DiffOre A δ) ≠ 0 := fun h =>
    hπ.ne_zero (DiffOre.C_injective (h.trans (map_zero _).symm))
  have h5 := mul_left_cancel₀ hP0 h4
  exact hj (by rw [← h5]; exact y.2)

theorem d1_key (hπ : Irreducible π) (hδ : IsUnit (δ π)) (J : Ideal (DiffOre A δ))
    [Module.Projective (DiffOre A δ) J] {j : DiffOre A δ} (hj : j ∉ J)
    (hPj : DiffOre.C π * j ∈ J) :
    Module.Projective (DiffOre A δ) ↥(J ⊔ Submodule.span (DiffOre A δ) {j}) := by
  have hI : ∀ b, b * j ∈ J → ∃ q, b = q * DiffOre.C π := by
    intro b hb
    rcases d1_left hπ hδ (Submodule.comap (LinearMap.toSpanSingleton (DiffOre A δ) (DiffOre A δ) j) J)
      hPj hb with h | h
    · exact h
    · exact absurd (show j ∈ J by simpa using h) hj
  obtain ⟨φ, hφ⟩ := d1_functional hπ J hj hPj
  let x0 : J := ⟨DiffOre.C π * j, hPj⟩
  let H : AddSubgroup (DiffOre A δ) :=
    { carrier := {x | ∃ c c', x = φ x0 * c + DiffOre.C π * c'}
      add_mem' := by
        rintro _ _ ⟨c, c', rfl⟩ ⟨d, d', rfl⟩
        exact ⟨c + d, c' + d', by rw [mul_add, mul_add]; abel⟩
      zero_mem' := ⟨0, 0, by rw [mul_zero, mul_zero, add_zero]⟩
      neg_mem' := by
        rintro _ ⟨c, c', rfl⟩
        exact ⟨-c, -c', by rw [mul_neg, mul_neg]; abel⟩ }
  have h1H : (1 : DiffOre A δ) ∈ H := by
    rcases d1_right hπ hδ H
      (by
        rintro _ ⟨c, c', rfl⟩ t
        exact ⟨c * t, c' * t, by rw [add_mul, mul_assoc, mul_assoc]⟩)
      ⟨0, 1, by rw [mul_zero, mul_one, zero_add]⟩
      (b := φ x0) ⟨1, 0, by rw [mul_zero, mul_one, add_zero]⟩ with ⟨q, hq⟩ | h
    · exact absurd hq (hφ q)
    · exact h
  obtain ⟨c, u, hcu⟩ := h1H
  have hj' : j ∈ J ⊔ Submodule.span (DiffOre A δ) {j} :=
    Submodule.mem_sup_right (Submodule.mem_span_singleton_self j)
  let Θ : (J × DiffOre A δ) →ₗ[DiffOre A δ] ↥(J ⊔ Submodule.span (DiffOre A δ) {j}) :=
    (Submodule.inclusion (le_sup_left : J ≤ J ⊔ Submodule.span (DiffOre A δ) {j})).coprod
      (LinearMap.toSpanSingleton (DiffOre A δ) _ ⟨j, hj'⟩)
  have hΘ : ∀ a b, ((Θ (a, b) : ↥(J ⊔ Submodule.span (DiffOre A δ) {j})) : DiffOre A δ) =
      a + b * j := fun a b => by simp [Θ]
  let r : (J × DiffOre A δ) →ₗ[DiffOre A δ] DiffOre A δ :=
    (-((LinearMap.toSpanSingleton (DiffOre A δ) (DiffOre A δ) c).comp φ)).coprod
      (LinearMap.toSpanSingleton (DiffOre A δ) (DiffOre A δ) u)
  have hr : ∀ a b, r (a, b) = -(φ a * c) + b * u := fun a b => by simp [r]
  let k0 : J × DiffOre A δ := (-x0, DiffOre.C π)
  have hrk : r k0 = 1 := by
    show r (-x0, DiffOre.C π) = 1
    rw [hr, map_neg, neg_mul, neg_neg, ← hcu]
  have hΘk : Θ k0 = 0 := by
    refine Subtype.ext ?_
    show ((Θ (-x0, DiffOre.C π) : ↥(J ⊔ Submodule.span (DiffOre A δ) {j})) : DiffOre A δ) = 0
    rw [hΘ]
    show -(DiffOre.C π * j) + DiffOre.C π * j = 0
    exact neg_add_cancel _
  let E : (J × DiffOre A δ) →ₗ[DiffOre A δ] (J × DiffOre A δ) :=
    LinearMap.id - (LinearMap.toSpanSingleton (DiffOre A δ) (J × DiffOre A δ) k0).comp r
  have hE : ∀ v, E v = v - r v • k0 := fun v => rfl
  have hker : ∀ v, Θ v = 0 → E v = 0 := by
    rintro ⟨a, b⟩ hv
    have h1 : (a : DiffOre A δ) + b * j = 0 := by rw [← hΘ, hv]; rfl
    have h2 : b * j ∈ J := by
      rw [eq_neg_of_add_eq_zero_right h1]
      exact neg_mem a.2
    obtain ⟨q, rfl⟩ := hI b h2
    have h3 : ((a, q * DiffOre.C π) : J × DiffOre A δ) = q • k0 := by
      refine Prod.ext (Subtype.ext ?_) rfl
      show (a : DiffOre A δ) = q * -(DiffOre.C π * j)
      rw [mul_neg, ← mul_assoc]
      exact eq_neg_of_add_eq_zero_left h1
    rw [h3, hE, map_smul, hrk, smul_eq_mul, mul_one, sub_self]
  have hΘE : ∀ v, Θ (E v) = Θ v := fun v => by
    rw [hE, map_sub, map_smul, hΘk, smul_zero, sub_zero]
  have hsurj : Function.Surjective Θ := by
    rintro ⟨x, hx⟩
    obtain ⟨a, ha, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨(⟨a, ha⟩, b), Subtype.ext (hΘ _ _)⟩
  refine Module.Projective.of_split
    (((LinearMap.ker Θ).liftQ E fun v hv => hker v hv).comp
      (Θ.quotKerEquivOfSurjective hsurj).symm.toLinearMap) Θ ?_
  refine LinearMap.ext fun y => ?_
  obtain ⟨v, rfl⟩ := hsurj y
  have h1 : (Θ.quotKerEquivOfSurjective hsurj).symm (Θ v) = Submodule.Quotient.mk v := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  exact (congrArg (fun z => Θ (((LinearMap.ker Θ).liftQ E fun v hv => hker v hv) z)) h1).trans
    (hΘE v)

theorem d1_div (hπ : Irreducible π) (J : Ideal (DiffOre A δ)) {c : DiffOre A δ} (hcJ : c ∈ J)
    (hc0 : c ≠ 0) (hmin : ∀ x ∈ J, x ≠ 0 → c.natDegree ≤ x.natDegree) (N : ℕ) :
    ∀ x ∈ J, (∀ i, N ≤ i → x.coeff i = 0) → ∃ (n : ℕ) (q : DiffOre A δ),
      DiffOre.C π ^ n * x = q * c := by
  obtain ⟨s, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible
    (DiffOre.leadingCoeff_ne_zero.2 hc0) hπ
  induction N with
  | zero =>
    intro x _ h
    have h2 : x = 0 := DiffOre.coeff_ext fun i => h i (Nat.zero_le i)
    exact ⟨0, 0, by rw [h2, mul_zero, zero_mul]⟩
  | succ N ih =>
    intro x hx h
    by_cases h0 : x.coeff N = 0
    · refine ih x hx fun i hi => ?_
      rcases Nat.eq_or_lt_of_le hi with rfl | hi
      · exact h0
      · exact h i hi
    · have hx0 : x ≠ 0 := by rintro rfl; exact h0 rfl
      have hxN : x.natDegree ≤ N := DiffOre.natDegree_le_iff_coeff_eq_zero.2 fun k hk => h k hk
      have hcN : c.natDegree ≤ N := (hmin x hx hx0).trans hxN
      let m := DiffOre.monomial (δ := δ) (N - c.natDegree) (x.coeff N * u)
      have hm1 : (m * c).natDegree ≤ N := by
        refine (DiffOre.natDegree_mul_le _ _).trans ?_
        have h2 := DiffOre.natDegree_monomial_le (δ := δ) (N - c.natDegree) (x.coeff N * u)
        show m.natDegree + c.natDegree ≤ N
        have h3 : m.natDegree ≤ N - c.natDegree := h2
        omega
      have hm2 : (m * c).coeff N = x.coeff N * π ^ s := by
        have h2 := DiffOre.coeff_mul_of_natDegree_le
          (DiffOre.natDegree_monomial_le (δ := δ) (N - c.natDegree) (x.coeff N * u))
          (le_refl c.natDegree)
        rw [Nat.sub_add_cancel hcN, DiffOre.coeff_monomial_same] at h2
        refine h2.trans ?_
        rw [mul_assoc, ← hu, mul_comm (u : A)]
        rfl
      obtain ⟨n, q, hq⟩ := ih (DiffOre.C (π ^ s) * x - m * c)
        (sub_mem (J.mul_mem_left _ hx) (J.mul_mem_left _ hcJ)) (fun i hi => by
          rw [DiffOre.coeff_sub, DiffOre.coeff_C_mul]
          rcases Nat.eq_or_lt_of_le hi with rfl | hi
          · rw [hm2, mul_comm, sub_self]
          · rw [h i hi, DiffOre.coeff_eq_zero_of_natDegree_lt (hm1.trans_lt hi), mul_zero,
              sub_zero])
      refine ⟨n + s, q + DiffOre.C π ^ n * m, ?_⟩
      rw [mul_sub, sub_eq_iff_eq_add, map_pow] at hq
      rw [pow_add, mul_assoc, hq, add_mul, mul_assoc]

theorem d1_ideal_proj (hπ : Irreducible π) (hδ : IsUnit (δ π)) (J : Ideal (DiffOre A δ)) :
    Module.Projective (DiffOre A δ) J := by
  classical
  by_cases hJ : J = ⊥
  · subst hJ
    exact Module.Projective.of_free
  have hex : ∃ n, ∃ c ∈ J, c ≠ 0 ∧ c.natDegree = n := by
    obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    exact ⟨_, c, hc, hc0, rfl⟩
  obtain ⟨c, hcJ, hc0, hcn⟩ := Nat.find_spec hex
  have hmin : ∀ x ∈ J, x ≠ 0 → c.natDegree ≤ x.natDegree := fun x hx hx0 => by
    rw [hcn]
    exact Nat.find_min' hex ⟨x, hx, hx0, rfl⟩
  obtain ⟨J0, ⟨h1, h2, h3⟩, hmax⟩ := set_has_maximal_iff_noetherian.2
    (inferInstance : IsNoetherian (DiffOre A δ) (DiffOre A δ))
    {K : Ideal (DiffOre A δ) | Submodule.span (DiffOre A δ) {c} ≤ K ∧ K ≤ J ∧
      Module.Projective (DiffOre A δ) K}
    ⟨Submodule.span (DiffOre A δ) {c}, le_rfl,
      (Submodule.span_singleton_le_iff_mem c J).2 hcJ,
      Module.Projective.of_equiv' (LinearEquiv.toSpanNonzeroSingleton (DiffOre A δ) _ c hc0)⟩
  have h4 : J0 = J := by
    by_contra hne
    obtain ⟨x, hxJ, hx0⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h2 hne)
    have hex2 : ∃ n, DiffOre.C π ^ n * x ∈ J0 := by
      obtain ⟨n, q, hq⟩ := d1_div hπ J hcJ hc0 hmin (x.natDegree + 1) x hxJ
        (fun i hi => DiffOre.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le hi))
      refine ⟨n, ?_⟩
      rw [hq]
      exact h1 (Submodule.smul_mem _ q (Submodule.mem_span_singleton_self c))
    have h5 := Nat.find_spec hex2
    have h6 : ∀ m, m < Nat.find hex2 → DiffOre.C π ^ m * x ∉ J0 := fun m hm =>
      Nat.find_min hex2 hm
    cases hn : Nat.find hex2 with
    | zero =>
      rw [hn, pow_zero, one_mul] at h5
      exact hx0 h5
    | succ k =>
      have h7 := h6 k (by omega)
      rw [hn, pow_succ', mul_assoc] at h5
      have h8 := d1_key hπ hδ J0 h7 h5
      refine hmax (J0 ⊔ Submodule.span (DiffOre A δ) {DiffOre.C π ^ k * x})
        ⟨h1.trans le_sup_left, sup_le h2 ((Submodule.span_singleton_le_iff_mem _ J).2
          (J.mul_mem_left _ hxJ)), h8⟩ (lt_of_le_of_ne le_sup_left fun h9 => h7 ?_)
      rw [h9]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  rw [← h4]
  exact h3

theorem d1_pd_le_one {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    [IsDiscreteValuationRing A] (δ : RingDeriv A) {π : A} (hπ : Irreducible π)
    (hδ : IsUnit (δ π)) : ∀ M : ModuleCat.{0} (DiffOre A δ), HasProjectiveDimensionLE M 1 := by
  refine (OMA_Hom.all_injDim_and_projDim_of_cyclic 1 fun J => ?_).2
  have h1 := d1_ideal_proj hπ hδ J
  exact (OMA_Hom.hasPD_X₃_iff_X₁_of_projective J.subtype J.mkQ J.injective_subtype
    (Submodule.mkQ_surjective J) (LinearMap.exact_subtype_mkQ J) 0).2
    OMA_Hom.hasPD_zero_of_projective

end D1

end OMA_S

end Part_d1

section Part_d2

open CategoryTheory Abelian

namespace OMA_S

noncomputable section D2

open CategoryTheory OMA_Ore

/-- the additive group `M[z]` -/
def d2_Z (M : Type) [AddCommGroup M] : Type := ℕ →₀ M

instance d2_Z_inst (M : Type) [AddCommGroup M] : AddCommGroup (d2_Z M) :=
  inferInstanceAs (AddCommGroup (ℕ →₀ M))

/-- `m ↦ m z ^ i` -/
def d2_z {M : Type} [AddCommGroup M] (i : ℕ) : M →+ d2_Z M := Finsupp.singleAddHom i

theorem d2_ext {M B : Type} [AddCommGroup M] [AddCommGroup B] {f g : d2_Z M →+ B}
    (h : ∀ i m, f (d2_z i m) = g (d2_z i m)) : f = g := Finsupp.addHom_ext h

/-- coefficientwise map -/
def d2_map {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) : d2_Z M →+ d2_Z N :=
  Finsupp.mapRange.addMonoidHom f

theorem d2_map_z {M N : Type} [AddCommGroup M] [AddCommGroup N] (f : M →+ N) (i : ℕ) (m : M) :
    d2_map f (d2_z i m) = d2_z i (f m) :=
  Finsupp.mapRange_single (hf := f.map_zero)

/-- multiplication by `z` -/
def d2_shift {M : Type} [AddCommGroup M] : d2_Z M →+ d2_Z M :=
  Finsupp.mapDomain.addMonoidHom Nat.succ

theorem d2_shift_z {M : Type} [AddCommGroup M] (i : ℕ) (m : M) :
    d2_shift (d2_z i m) = d2_z (i + 1) m := Finsupp.mapDomain_single

/-- coefficients of an element of `M[z]` -/
def d2_c {M : Type} [AddCommGroup M] (x : d2_Z M) : ℕ →₀ M := x

theorem d2_c_ext {M : Type} [AddCommGroup M] {x y : d2_Z M} (h : ∀ i, d2_c x i = d2_c y i) :
    x = y := Finsupp.ext (M := M) h

variable {R : Type} [Ring R] {ε : RingDeriv R}

/-- scalars act coefficientwise -/
def d2_actC (M : Type) [AddCommGroup M] [Module (DiffOre R ε) M] :
    R →+* AddMonoid.End (d2_Z M) where
  toFun r := d2_map (DistribSMul.toAddMonoidHom M (DiffOre.C r : DiffOre R ε))
  map_one' := d2_ext fun i m => by
    show d2_map _ (d2_z i m) = d2_z i m
    rw [d2_map_z]
    show d2_z i ((DiffOre.C 1 : DiffOre R ε) • m) = d2_z i m
    rw [map_one, one_smul]
  map_mul' r s := d2_ext fun i m => by
    show d2_map _ (d2_z i m) = d2_map _ (d2_map _ (d2_z i m))
    rw [d2_map_z, d2_map_z, d2_map_z]
    show d2_z i ((DiffOre.C (r * s) : DiffOre R ε) • m) =
      d2_z i ((DiffOre.C r : DiffOre R ε) • (DiffOre.C s : DiffOre R ε) • m)
    rw [map_mul, mul_smul]
  map_zero' := d2_ext fun i m => by
    show d2_map _ (d2_z i m) = 0
    rw [d2_map_z]
    show d2_z i ((DiffOre.C 0 : DiffOre R ε) • m) = 0
    rw [map_zero, zero_smul, map_zero]
  map_add' r s := d2_ext fun i m => by
    show d2_map _ (d2_z i m) = d2_map _ (d2_z i m) + d2_map _ (d2_z i m)
    rw [d2_map_z, d2_map_z, d2_map_z, ← map_add]
    show d2_z i ((DiffOre.C (r + s) : DiffOre R ε) • m) =
      d2_z i ((DiffOre.C r : DiffOre R ε) • m + (DiffOre.C s : DiffOre R ε) • m)
    rw [map_add (DiffOre.C : R →+* DiffOre R ε), add_smul]

/-- the variable acts by `m z ^ i ↦ (X m) z ^ i + m z ^ (i + 1)` -/
def d2_actX (R : Type) [Ring R] (ε : RingDeriv R) (M : Type) [AddCommGroup M]
    [Module (DiffOre R ε) M] : d2_Z M →+ d2_Z M :=
  d2_map (DistribSMul.toAddMonoidHom M (DiffOre.X : DiffOre R ε)) + d2_shift

theorem d2_actC_z (M : Type) [AddCommGroup M] [Module (DiffOre R ε) M] (r : R) (i : ℕ) (m : M) :
    d2_actC (ε := ε) M r (d2_z i m) = d2_z i ((DiffOre.C r : DiffOre R ε) • m) :=
  d2_map_z _ i m

theorem d2_actX_z (M : Type) [AddCommGroup M] [Module (DiffOre R ε) M] (i : ℕ) (m : M) :
    d2_actX R ε M (d2_z i m) = d2_z i ((DiffOre.X : DiffOre R ε) • m) + d2_z (i + 1) m := by
  show d2_map _ (d2_z i m) + d2_shift (d2_z i m) = _
  rw [d2_map_z, d2_shift_z] <;> rfl

theorem d2_X_C_smul {M : Type} [AddCommGroup M] [Module (DiffOre R ε) M] (r : R) (m : M) :
    (DiffOre.X : DiffOre R ε) • (DiffOre.C r : DiffOre R ε) • m =
      (DiffOre.C r : DiffOre R ε) • (DiffOre.X : DiffOre R ε) • m +
        (DiffOre.C (ε r) : DiffOre R ε) • m := by
  rw [← mul_smul, DiffOre.X_mul_C, add_smul, mul_smul]

theorem d2_rel (M : Type) [AddCommGroup M] [Module (DiffOre R ε) M] (r : R) :
    (d2_actX R ε M).comp (d2_map (DistribSMul.toAddMonoidHom M (DiffOre.C r : DiffOre R ε))) =
      (d2_map (DistribSMul.toAddMonoidHom M (DiffOre.C r : DiffOre R ε))).comp (d2_actX R ε M) +
        d2_map (DistribSMul.toAddMonoidHom M (DiffOre.C (ε r) : DiffOre R ε)) :=
  d2_ext fun i m => by
    have h : ∀ (s : R) (j : ℕ) (x : M),
        d2_map (DistribSMul.toAddMonoidHom M (DiffOre.C s : DiffOre R ε)) (d2_z j x) =
          d2_z j ((DiffOre.C s : DiffOre R ε) • x) := fun s j x => d2_map_z _ j x
    rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, d2_actX_z,
      map_add, h, h, h, h, d2_actX_z, d2_X_C_smul, map_add]
    abel

set_option maxHeartbeats 1000000 in
/-- the action of `DiffOre R ε` on `M[z]` -/
def d2_act (M : Type) [AddCommGroup M] [Module (DiffOre R ε) M] :
    DiffOre R ε →+* AddMonoid.End (d2_Z M) :=
  DiffOre.lift (S := AddMonoid.End (d2_Z M)) (d2_actC (ε := ε) M) (d2_actX R ε M) fun r => d2_rel M r

instance d2_mod (M : Type) [AddCommGroup M] [Module (DiffOre R ε) M] :
    Module (DiffOre R ε) (d2_Z M) := Module.compHom (d2_Z M) (d2_act (R := R) (ε := ε) M)

theorem d2_C_smul {M : Type} [AddCommGroup M] [Module (DiffOre R ε) M] (r : R) (i : ℕ) (m : M) :
    (DiffOre.C r : DiffOre R ε) • d2_z i m = d2_z i ((DiffOre.C r : DiffOre R ε) • m) := by
  show d2_act (R := R) (ε := ε) M (DiffOre.C r : DiffOre R ε) (d2_z i m) = _
  exact (DFunLike.congr_fun (DiffOre.lift_C (S := AddMonoid.End (d2_Z M)) (d2_actC (ε := ε) M)
    (d2_actX R ε M) (d2_rel M) r) (d2_z i m)).trans (d2_actC_z M r i m)

theorem d2_X_smul {M : Type} [AddCommGroup M] [Module (DiffOre R ε) M] (i : ℕ) (m : M) :
    (DiffOre.X : DiffOre R ε) • d2_z i m =
      d2_z i ((DiffOre.X : DiffOre R ε) • m) + d2_z (i + 1) m := by
  show d2_act (R := R) (ε := ε) M (DiffOre.X : DiffOre R ε) (d2_z i m) = _
  exact (DFunLike.congr_fun (DiffOre.lift_X (S := AddMonoid.End (d2_Z M)) (d2_actC (ε := ε) M)
    (d2_actX R ε M) (d2_rel M)) (d2_z i m)).trans (d2_actX_z M i m)

/-- an additive map commuting with the generators is linear -/
def d2_lin {M N : Type} [AddCommGroup M] [Module (DiffOre R ε) M] [AddCommGroup N]
    [Module (DiffOre R ε) N] (f : M →+ N)
    (hC : ∀ r m, f ((DiffOre.C r : DiffOre R ε) • m) = (DiffOre.C r : DiffOre R ε) • f m)
    (hX : ∀ m, f ((DiffOre.X : DiffOre R ε) • m) = (DiffOre.X : DiffOre R ε) • f m) :
    M →ₗ[DiffOre R ε] N :=
  { toFun := f
    map_add' := map_add f
    map_smul' := by
      let U : Subring (DiffOre R ε) :=
        { carrier := {t | ∀ m, f (t • m) = t • f m}
          mul_mem' := fun {a b} ha hb m => by rw [mul_smul, ha, hb, mul_smul]
          one_mem' := fun m => by rw [one_smul, one_smul]
          add_mem' := fun {a b} ha hb m => by rw [add_smul, map_add, ha, hb, add_smul]
          zero_mem' := fun m => by rw [zero_smul, zero_smul, map_zero]
          neg_mem' := fun {a} ha m => by rw [neg_smul, map_neg, ha, neg_smul] }
      intro t
      have h : t ∈ U := by
        rw [t.sum_C_mul_X_pow]
        exact sum_mem fun n _ => mul_mem (hC _) (pow_mem (show DiffOre.X ∈ U from hX) n)
      exact h }

/-- an additive map out of `M[z]` commuting with the generators is linear -/
def d2_linZ {M N : Type} [AddCommGroup M] [Module (DiffOre R ε) M] [AddCommGroup N]
    [Module (DiffOre R ε) N] (f : d2_Z M →+ N)
    (hC : ∀ r i m, f (d2_z i ((DiffOre.C r : DiffOre R ε) • m)) =
      (DiffOre.C r : DiffOre R ε) • f (d2_z i m))
    (hX : ∀ i m, f (d2_z i ((DiffOre.X : DiffOre R ε) • m)) + f (d2_z (i + 1) m) =
      (DiffOre.X : DiffOre R ε) • f (d2_z i m)) :
    d2_Z M →ₗ[DiffOre R ε] N :=
  d2_lin f
    (fun r x => by
      have h : f.comp (DistribSMul.toAddMonoidHom _ (DiffOre.C r : DiffOre R ε)) =
          (DistribSMul.toAddMonoidHom _ (DiffOre.C r : DiffOre R ε)).comp f :=
        d2_ext fun i m => by
          show f ((DiffOre.C r : DiffOre R ε) • d2_z i m) = _
          rw [d2_C_smul, hC] <;> rfl
      exact DFunLike.congr_fun h x)
    (fun x => by
      have h : f.comp (DistribSMul.toAddMonoidHom _ (DiffOre.X : DiffOre R ε)) =
          (DistribSMul.toAddMonoidHom _ (DiffOre.X : DiffOre R ε)).comp f :=
        d2_ext fun i m => by
          show f ((DiffOre.X : DiffOre R ε) • d2_z i m) = _
          rw [d2_X_smul, map_add, hX] <;> rfl
      exact DFunLike.congr_fun h x)

theorem d2_proj_Z (M : Type) [AddCommGroup M] [Module (DiffOre R ε) M] [Module R M]
    (hRM : ∀ (r : R) (m : M), r • m = (DiffOre.C r : DiffOre R ε) • m)
    [Module.Projective R M] : Module.Projective (DiffOre R ε) (d2_Z M) := by
  refine Module.Projective.of_lifting_property fun {A B} _ _ _ _ g h hg => ?_
  let _ : Module R A := Module.compHom A (DiffOre.C : R →+* DiffOre R ε)
  let _ : Module R B := Module.compHom B (DiffOre.C : R →+* DiffOre R ε)
  let gR : A →ₗ[R] B :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun r a => map_smul g (DiffOre.C r : DiffOre R ε) a }
  let h0 : M →ₗ[R] B :=
    { toFun := fun m => h (d2_z 0 m)
      map_add' := fun a b => by rw [map_add, map_add]
      map_smul' := fun r m => by
        show h (d2_z 0 (r • m)) = (DiffOre.C r : DiffOre R ε) • h (d2_z 0 m)
        rw [hRM, ← d2_C_smul, map_smul] }
  obtain ⟨f0, hf0⟩ := Module.projective_lifting_property gR h0 hg
  let F : ℕ → (M →+ A) := fun i => Nat.rec f0.toAddMonoidHom (fun _ φ =>
    (DistribSMul.toAddMonoidHom A (DiffOre.X : DiffOre R ε)).comp φ -
      φ.comp (DistribSMul.toAddMonoidHom M (DiffOre.X : DiffOre R ε))) i
  have FS : ∀ i m, F (i + 1) m = (DiffOre.X : DiffOre R ε) • F i m -
      F i ((DiffOre.X : DiffOre R ε) • m) := fun i m => rfl
  have FC : ∀ i r m, F i ((DiffOre.C r : DiffOre R ε) • m) =
      (DiffOre.C r : DiffOre R ε) • F i m := by
    intro i
    induction i with
    | zero =>
      intro r m
      show f0 ((DiffOre.C r : DiffOre R ε) • m) = (DiffOre.C r : DiffOre R ε) • f0 m
      rw [← hRM, map_smul] <;> rfl
    | succ i ih =>
      intro r m
      rw [FS, FS, ih, d2_X_C_smul, d2_X_C_smul, map_add, ih, ih, smul_sub]
      abel
  have Fg : ∀ i m, g (F i m) = h (d2_z i m) := by
    intro i
    induction i with
    | zero => exact fun m => LinearMap.congr_fun hf0 m
    | succ i ih =>
      intro m
      rw [FS, map_sub, map_smul, ih, ih, ← map_smul, d2_X_smul, map_add]
      abel
  let Ψ : d2_Z M →+ A := Finsupp.liftAddHom F
  have Ψz : ∀ i m, Ψ (d2_z i m) = F i m := fun i m => Finsupp.liftAddHom_apply_single F i m
  refine ⟨d2_linZ Ψ (fun r i m => by rw [Ψz, Ψz, FC]) (fun i m => by
    rw [Ψz, Ψz, Ψz, FS]; abel), ?_⟩
  have h1 : (g : A →+ B).comp Ψ = (h : d2_Z M →+ B) := d2_ext fun i m => by
    show g (Ψ (d2_z i m)) = h (d2_z i m)
    rw [Ψz, Fg]
  exact LinearMap.ext fun x => DFunLike.congr_fun h1 x

/-- functoriality of `M[z]` -/
def d2_mapL {M N : Type} [AddCommGroup M] [Module (DiffOre R ε) M] [AddCommGroup N]
    [Module (DiffOre R ε) N] (f : M →ₗ[DiffOre R ε] N) : d2_Z M →ₗ[DiffOre R ε] d2_Z N :=
  d2_linZ (d2_map (f : M →+ N))
    (fun r i m => by
      rw [d2_map_z, d2_map_z, d2_C_smul]
      exact congrArg (fun y => d2_z i y) (map_smul f (DiffOre.C r : DiffOre R ε) m))
    (fun i m => by
      rw [d2_map_z, d2_map_z, d2_map_z, d2_X_smul]
      exact congrArg (fun y => d2_z i y + d2_z (i + 1) (f m))
        (map_smul f (DiffOre.X : DiffOre R ε) m))

theorem d2_proj_self (R : Type) [Ring R] (ε : RingDeriv R) [Module R (DiffOre R ε)]
    (h : ∀ (r : R) (x : DiffOre R ε), r • x = DiffOre.C r * x) :
    Module.Projective R (DiffOre R ε) := by
  let E : DiffOre R ε ≃ₗ[R] (ℕ →₀ R) :=
    { DiffOre.toFinsuppAddEquiv with
      map_smul' := fun r x => by
        show (r • x).toFinsupp = r • x.toFinsupp
        rw [h]
        ext n
        exact DiffOre.coeff_C_mul r x n }
  exact Module.Projective.of_equiv' E.symm

set_option maxHeartbeats 1000000 in
theorem d2_pd_Z (ε : RingDeriv R) (H : ∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M 1)
    (M : Type) [AddCommGroup M] [Module (DiffOre R ε) M] :
    HasProjectiveDimensionLE (ModuleCat.of (DiffOre R ε) (d2_Z M)) 1 := by
  let g : (M →₀ DiffOre R ε) →ₗ[DiffOre R ε] M := Finsupp.linearCombination (DiffOre R ε) id
  have hg : Function.Surjective g := fun m => ⟨Finsupp.single m 1, by simp [g]⟩
  let K := LinearMap.ker g
  let _ : Module R (DiffOre R ε) := Module.compHom _ (DiffOre.C : R →+* DiffOre R ε)
  let _ : Module R (M →₀ DiffOre R ε) := Module.compHom _ (DiffOre.C : R →+* DiffOre R ε)
  let _ : Module R K := Module.compHom _ (DiffOre.C : R →+* DiffOre R ε)
  let _ : Module R M := Module.compHom _ (DiffOre.C : R →+* DiffOre R ε)
  have h1 : Module.Projective R (DiffOre R ε) := d2_proj_self R ε fun _ _ => rfl
  have h2 : Module.Projective R (M →₀ DiffOre R ε) :=
    OMA_Hom.projective_restrict_of_smul (DiffOre.C : R →+* DiffOre R ε) (fun _ _ => rfl)
      (fun _ _ => rfl)
  let iR : K →ₗ[R] (M →₀ DiffOre R ε) :=
    { toFun := K.subtype
      map_add' := map_add K.subtype
      map_smul' := fun r x => map_smul K.subtype (DiffOre.C r : DiffOre R ε) x }
  let gR : (M →₀ DiffOre R ε) →ₗ[R] M :=
    { toFun := g
      map_add' := map_add g
      map_smul' := fun r x => map_smul g (DiffOre.C r : DiffOre R ε) x }
  have hex : Function.Exact K.subtype g := g.exact_subtype_ker_map
  have h3 : HasProjectiveDimensionLE (ModuleCat.of R K) 0 :=
    (OMA_Hom.hasPD_X₃_iff_X₁_of_projective iR gR K.injective_subtype hg hex 0).1
      (H (ModuleCat.of R M))
  have h4 : Module.Projective R K := OMA_Hom.projective_of_hasPD_zero h3
  have h5 : Module.Projective (DiffOre R ε) (d2_Z K) := d2_proj_Z K fun _ _ => rfl
  have h6 : Module.Projective (DiffOre R ε) (d2_Z (M →₀ DiffOre R ε)) :=
    d2_proj_Z _ fun _ _ => rfl
  refine OMA_Hom.hasPD_X₃_of_exact
    (d2_mapL (R := R) (ε := ε) (M := K) (N := M →₀ DiffOre R ε) K.subtype)
    (d2_mapL (R := R) (ε := ε) (M := M →₀ DiffOre R ε) (N := M) g) ?_ ?_ ?_
    OMA_Hom.hasPD_zero_of_projective
    (OMA_Hom.hasPD_mono (Nat.zero_le _) OMA_Hom.hasPD_zero_of_projective)
  · intro a b hab
    refine d2_c_ext fun i => K.injective_subtype ?_
    exact congrArg (fun z => d2_c z i) hab
  · exact Finsupp.mapRange_surjective _ (map_zero g) hg
  · intro x
    constructor
    · intro hx
      have h7 : ∀ i, g (d2_c x i) = 0 := fun i => congrArg (fun z => d2_c z i) hx
      let y : ℕ →₀ K := Finsupp.onFinset (d2_c x).support
        (fun i => ⟨d2_c x i, LinearMap.mem_ker.2 (h7 i)⟩) (by
          intro i hi
          rw [Finsupp.mem_support_iff]
          intro h8
          exact hi (Subtype.ext h8))
      exact ⟨(y : d2_Z K), d2_c_ext fun i => rfl⟩
    · rintro ⟨y, rfl⟩
      exact d2_c_ext fun i => LinearMap.mem_ker.1 (d2_c y i).2

theorem d2_pd_le_two {R : Type} [Ring R] (ε : RingDeriv R)
    (H : ∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M 1) :
    ∀ M : ModuleCat.{0} (DiffOre R ε), HasProjectiveDimensionLE M 2 := by
  intro M
  let ζ : d2_Z M →ₗ[DiffOre R ε] d2_Z M := d2_linZ d2_shift
    (fun r i m => by rw [d2_shift_z, d2_shift_z, d2_C_smul])
    (fun i m => by rw [d2_shift_z, d2_shift_z, d2_shift_z, d2_X_smul])
  let q0 : d2_Z M →+ M := Finsupp.applyAddHom 0
  have hq0 : ∀ m, q0 (d2_z 0 m) = m := fun m => Finsupp.single_eq_same
  have hqs : ∀ i m, q0 (d2_z (i + 1) m) = 0 := fun i m =>
    Finsupp.single_eq_of_ne (Nat.succ_ne_zero i).symm
  let q : d2_Z M →ₗ[DiffOre R ε] M := d2_linZ q0
    (fun r i m => by
      cases i with
      | zero => rw [hq0, hq0]
      | succ i => rw [hqs, hqs, smul_zero])
    (fun i m => by
      cases i with
      | zero => rw [hq0, hq0, hqs, add_zero]
      | succ i => rw [hqs, hqs, hqs, smul_zero, add_zero])
  suffices h : HasProjectiveDimensionLE (ModuleCat.of (DiffOre R ε) M) 2 from h
  refine OMA_Hom.hasPD_X₃_of_exact ζ q ?_ (fun m => ⟨d2_z 0 m, hq0 m⟩) ?_
    (d2_pd_Z ε H M) (OMA_Hom.hasPD_mono (Nat.le_succ 1) (d2_pd_Z ε H M))
  · exact Finsupp.mapDomain_injective Nat.succ_injective
  · intro x
    constructor
    · intro hx
      refine ⟨Finsupp.comapDomain Nat.succ (d2_c x) Nat.succ_injective.injOn, ?_⟩
      refine Finsupp.mapDomain_comapDomain Nat.succ Nat.succ_injective (d2_c x) ?_
      intro i hi
      cases i with
      | zero => exact absurd hx (Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hi))
      | succ i => exact ⟨i, rfl⟩
    · rintro ⟨y, rfl⟩
      have h1 : q0.comp d2_shift = 0 := d2_ext fun i m => by
        show q0 (d2_shift (d2_z i m)) = 0
        rw [d2_shift_z, hqs]
      exact DFunLike.congr_fun h1 y

end D2

end OMA_S

end Part_d2

section Part_d3

open CategoryTheory Polynomial

namespace OMA_S

noncomputable section D3

open CategoryTheory Polynomial OMA_Ore

/-- a derivation as a `RingDeriv` -/
def d3_rd {A : Type} [CommRing A] [Algebra ℂ A] (δ : Derivation ℂ A A) : RingDeriv A where
  toFun := δ
  map_add' := map_add δ
  map_mul' a b := by rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

theorem d3_rd_apply {A : Type} [CommRing A] [Algebra ℂ A] (δ : Derivation ℂ A A) (a : A) :
    d3_rd δ a = δ a := rfl

theorem d3_mem {R : Type} [Ring R] {ε : RingDeriv R} (U : Subring (DiffOre R ε))
    (hC : ∀ a, DiffOre.C a ∈ U) (hX : DiffOre.X ∈ U) (x : DiffOre R ε) : x ∈ U := by
  rw [x.sum_C_mul_X_pow]
  exact sum_mem fun n _ => mul_mem (hC _) (pow_mem hX n)

theorem d3_split {R : Type} [Ring R] {ε : RingDeriv R} (t : DiffOre R ε) :
    ∃ (u : DiffOre R ε) (y : R), t = u * DiffOre.X + DiffOre.C y := by
  let V : AddSubgroup (DiffOre R ε) :=
    { carrier := {t | ∃ (u : DiffOre R ε) (y : R), t = u * DiffOre.X + DiffOre.C y}
      add_mem' := by
        rintro _ _ ⟨u, y, rfl⟩ ⟨v, z, rfl⟩
        exact ⟨u + v, y + z, by rw [add_mul, map_add]; abel⟩
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨u, y, rfl⟩
        exact ⟨-u, -y, by rw [neg_mul, map_neg]; abel⟩ }
  have h : t ∈ V := by
    rw [t.sum_C_mul_X_pow]
    refine sum_mem fun n _ => ?_
    cases n with
    | zero => exact ⟨0, t.coeff 0, by simp⟩
    | succ n => exact ⟨DiffOre.C (t.coeff (n + 1)) * DiffOre.X ^ n, 0, by
        rw [map_zero, add_zero, pow_succ, mul_assoc]⟩
  exact h

theorem d3_split_uniq {R : Type} [Ring R] {ε : RingDeriv R} (u : DiffOre R ε) (y : R)
    (h : u * DiffOre.X + DiffOre.C y = 0) : u = 0 ∧ y = 0 := by
  have h1 : y = 0 := by
    have h2 := congrArg (fun q => DiffOre.coeff q 0) h
    simpa using h2
  refine ⟨DiffOre.coeff_ext fun n => ?_, h1⟩
  rw [h1, map_zero, add_zero] at h
  have h2 := congrArg (fun q => DiffOre.coeff q (n + 1)) h
  simpa using h2

/-- left polynomial evaluation in `DiffOre` -/
def d3_L {A : Type} [CommRing A] {ε : RingDeriv A} : A[X] →+ DiffOre A ε where
  toFun f := f.sum fun i a => DiffOre.C a * DiffOre.X ^ i
  map_zero' := by simp
  map_add' f g := Polynomial.sum_add_index f g _ (by simp) (by simp [add_mul])

/-- right polynomial evaluation in `DiffOre` -/
def d3_R {A : Type} [CommRing A] {ε : RingDeriv A} : A[X] →+ DiffOre A ε where
  toFun f := f.sum fun i a => DiffOre.X ^ i * DiffOre.C a
  map_zero' := by simp
  map_add' f g := Polynomial.sum_add_index f g _ (by simp) (by simp [mul_add])

theorem d3_L_apply {A : Type} [CommRing A] {ε : RingDeriv A} (f : A[X]) :
    (d3_L f : DiffOre A ε) = ∑ i ∈ f.support, DiffOre.C (f.coeff i) * DiffOre.X ^ i := rfl

theorem d3_R_apply {A : Type} [CommRing A] {ε : RingDeriv A} (f : A[X]) :
    (d3_R f : DiffOre A ε) = ∑ i ∈ f.support, DiffOre.X ^ i * DiffOre.C (f.coeff i) := rfl

theorem d3_L_coeff {A : Type} [CommRing A] {ε : RingDeriv A} (f : A[X]) (n : ℕ) :
    (d3_L f : DiffOre A ε).coeff n = f.coeff n := by
  rw [d3_L_apply, DiffOre.coeff_sum]
  simp only [← DiffOre.monomial_eq, DiffOre.coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

theorem d3_R_coeff {A : Type} [CommRing A] {ε : RingDeriv A} (f : A[X]) (n : ℕ) :
    DiffOre.rightCoeff (d3_R f : DiffOre A ε) n = f.coeff n := by
  rw [d3_R_apply, DiffOre.rightCoeff_sum]
  simp only [DiffOre.rightCoeff_X_pow_mul_C, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

theorem d3_L_surj {A : Type} [CommRing A] {ε : RingDeriv A} (y : DiffOre A ε) :
    ∃ f : A[X], d3_L f = y := by
  refine ⟨∑ n ∈ y.toFinsupp.support, monomial n (y.coeff n), DiffOre.coeff_ext fun n => ?_⟩
  rw [d3_L_coeff]
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

theorem d3_R_surj {A : Type} [CommRing A] {ε : RingDeriv A} (y : DiffOre A ε) :
    ∃ f : A[X], d3_R f = y := by
  refine ⟨∑ n ∈ (DiffOre.opEquiv (MulOpposite.op y)).toFinsupp.support,
    monomial n (DiffOre.rightCoeff y n), DiffOre.ext_rightCoeff fun n => ?_⟩
  rw [d3_R_coeff]
  simp only [finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have h1 : (DiffOre.opEquiv (MulOpposite.op y)).coeff n = 0 := Finsupp.notMem_support_iff.1 h
    simp [DiffOre.rightCoeff, h1]

theorem d3_comm {A : Type} [CommRing A] [Algebra ℂ A] {δ e : Derivation ℂ A A}
    (h : ∀ a, δ (e a) = e (δ a)) : ∀ a, d3_rd δ (d3_rd e a) = d3_rd e (d3_rd δ a) := h

theorem d3_central {A : Type} [CommRing A] [Algebra ℂ A] (δ e : Derivation ℂ A A)
    (h : ∀ a, d3_rd δ (d3_rd e a) = d3_rd e (d3_rd δ a)) (c : ℂ)
    (x : DiffOre (DiffOre A (d3_rd δ)) (DiffOre.extendDeriv (d3_rd δ) (d3_rd e) h)) :
    DiffOre.C (DiffOre.C (algebraMap ℂ A c)) * x =
      x * DiffOre.C (DiffOre.C (algebraMap ℂ A c)) := by
  have h1 : ∀ y : DiffOre A (d3_rd δ),
      y ∈ Subring.centralizer {DiffOre.C (algebraMap ℂ A c)} := by
    refine d3_mem _ (fun a => ?_) ?_
    · rw [Subring.mem_centralizer_iff]
      rintro _ rfl
      rw [← map_mul, ← map_mul, mul_comm]
    · rw [Subring.mem_centralizer_iff]
      rintro _ rfl
      rw [DiffOre.X_mul_C, d3_rd_apply, Derivation.map_algebraMap, map_zero, add_zero]
  have h2 : x ∈ Subring.centralizer {DiffOre.C (DiffOre.C (algebraMap ℂ A c))} := by
    refine d3_mem _ (fun a => ?_) ?_ x
    · rw [Subring.mem_centralizer_iff]
      rintro _ rfl
      rw [← map_mul, ← map_mul, Subring.mem_centralizer_iff.1 (h1 a) _ rfl]
    · rw [Subring.mem_centralizer_iff]
      rintro _ rfl
      rw [DiffOre.X_mul_C, DiffOre.extendDeriv_C, d3_rd_apply, Derivation.map_algebraMap,
        map_zero, map_zero, add_zero]
  exact Subring.mem_centralizer_iff.1 h2 _ rfl

theorem exists_weyl {A : Type} [CommRing A] [Algebra ℂ A] [IsDomain A]
    [IsDiscreteValuationRing A] {δ e : Derivation ℂ A A} {π : A} (hG : Good δ e π) :
    ∃ (T : Type) (_ : Ring T) (_ : Algebra ℂ T) (W : Weyl δ e T),
      W.NF ∧ IsNoetherianRing T ∧ IsNoetherianRing Tᵐᵒᵖ ∧
        ∀ M : ModuleCat.{0} T, HasProjectiveDimensionLE M 2 := by
  have hc := d3_comm hG.comm
  let D := DiffOre A (d3_rd δ)
  let ε : RingDeriv D := DiffOre.extendDeriv (d3_rd δ) (d3_rd e) hc
  let T := DiffOre D ε
  let j : ℂ →+* T := (DiffOre.C : D →+* T).comp ((DiffOre.C : A →+* D).comp (algebraMap ℂ A))
  let algT : Algebra ℂ T := j.toAlgebra' (d3_central δ e hc)
  let W : Weyl δ e T :=
    { ι := { (DiffOre.C : D →+* T).comp (DiffOre.C : A →+* D) with commutes' := fun _ => rfl }
      d := DiffOre.C DiffOre.X
      p := DiffOre.X
      d_ι := fun a => by
        show (DiffOre.C DiffOre.X : T) * DiffOre.C (DiffOre.C a) =
          DiffOre.C (DiffOre.C a) * DiffOre.C DiffOre.X + DiffOre.C (DiffOre.C (δ a))
        rw [← map_mul, DiffOre.X_mul_C, map_add, map_mul]
        rfl
      p_ι := fun a => by
        show (DiffOre.X : T) * DiffOre.C (DiffOre.C a) =
          DiffOre.C (DiffOre.C a) * DiffOre.X + DiffOre.C (DiffOre.C (e a))
        rw [DiffOre.X_mul_C, DiffOre.extendDeriv_C]
        rfl
      dp := by
        rw [DiffOre.X_mul_C, DiffOre.extendDeriv_X, map_zero, add_zero]
      gen := fun U h1 h2 h3 => by
        refine (Subring.eq_top_iff' U).2 fun x => d3_mem U (fun y => ?_) h3 x
        exact d3_mem (U.comap (DiffOre.C : D →+* T)) h1 h2 y }
  have hσ : ∀ f : A[X], W.σ f = DiffOre.C (d3_L f) := by
    intro f
    rw [d3_L_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    rfl
  have hρ : ∀ f : A[X], W.ρ f = DiffOre.C (d3_R f) := by
    intro f
    rw [d3_R_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow]
    rfl
  have hNA : IsNoetherianRing Aᵐᵒᵖ := isNoetherianRing_of_ringEquiv A (RingEquiv.toOpposite A)
  have hND : IsNoetherianRing D := DiffOre.isNoetherianRing
  have hNDo : IsNoetherianRing Dᵐᵒᵖ := DiffOre.isNoetherianRing_op
  refine ⟨T, inferInstance, algT, W, ⟨?_, ?_, ?_, ?_⟩, DiffOre.isNoetherianRing,
    DiffOre.isNoetherianRing_op, ?_⟩
  · intro t
    obtain ⟨u, y, h⟩ := d3_split t
    obtain ⟨f, rfl⟩ := d3_L_surj y
    exact ⟨u, f, by rw [hσ]; exact h⟩
  · intro u f h
    rw [hσ] at h
    obtain ⟨h1, h2⟩ := d3_split_uniq u _ h
    refine ⟨h1, Polynomial.ext fun n => ?_⟩
    rw [← d3_L_coeff (ε := d3_rd δ), h2, DiffOre.coeff_zero, coeff_zero]
  · intro t
    obtain ⟨u, y, h⟩ := d3_split t
    obtain ⟨f, rfl⟩ := d3_R_surj y
    exact ⟨u, f, by rw [hρ]; exact h⟩
  · intro u f h
    rw [hρ] at h
    obtain ⟨h1, h2⟩ := d3_split_uniq u _ h
    refine ⟨h1, Polynomial.ext fun n => ?_⟩
    rw [← d3_R_coeff (ε := d3_rd δ), h2, DiffOre.rightCoeff_zero, coeff_zero]
  · exact d2_pd_le_two ε (d1_pd_le_one (d3_rd δ) hG.irr hG.δπ)

end D3

end OMA_S

end Part_d3

open OMA.S_mo_127379 in
theorem OMA.solution : type_of% @OMA.S_mo_127379.main := by
  obtain ⟨A, _, _, _, _, δ, e, π, hG⟩ := OMA_S.exists_good
  obtain ⟨T, _, _, W, hN, _, _, glT⟩ := OMA_S.exists_weyl hG
  obtain ⟨hl, hr⟩ := OMA_S.noeth_S hG W hN
  have gl := OMA_S.gl_S hG W hN glT
  exact OMA_Hom.Reduction.reduction_type0 hl hr 2
    ((OMA_Hom.all_injDim_and_projDim_of_cyclic 2 fun _ => gl _).1 _)
    (OMA_Hom.right_injDim_le_two_of_left_gldim_le_two gl) (OMA_S.kdim_S hG W hN)
