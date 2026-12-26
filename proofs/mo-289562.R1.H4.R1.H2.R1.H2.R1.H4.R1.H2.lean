import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2` (Semiprime Krull-dimension-1 theorem):
over a semiprime left and right Noetherian ring `R` of left Krull dimension at most `1`,
if `1 ≤ n` and every simple left `R`-module has projective dimension at most `n`, then every
cyclic right `R`-module `Rᵐᵒᵖ ⧸ J` has finite projective dimension (in fact at most `n`).

Proof outline:
1. Levitzki-style lemma: in a semiprime right Noetherian ring, no nonzero left ideal is nil.
2. Goldie regular-element lemma: in a semiprime left and right Noetherian ring, every essential
   left ideal `E` contains a right-regular element `c` (`∀ r, r * c = 0 → r = 0`).
3. Using `HasKrullDevLe 1 Set.univ`, `R ⧸ E` is Artinian (hence finite length), so
   `HasProjectiveDimensionLE (R ⧸ E) n`.
4. For any left ideal `I`, pick a maximal disjoint complement `K` (`I ⊓ K = ⊥`, `I ⊔ K` essential).
   Then `pd(I ⊔ K) ≤ n - 1`, and `I` is a direct summand of `I ⊔ K`, so `pd(I) ≤ n - 1` and
   `pd(R ⧸ I) ≤ n`.
5. Auslander cyclic-to-global gives `leftGlobalDim R ≤ n`, and character duality transfers the
   bound to every cyclic right `R`-module `Rᵐᵒᵖ ⧸ J`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

section ProjDimBridge

private lemma projDim_le_iff {R : Type} [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    exact hab ((h k hlt a).trans (h k hlt b).symm)

private lemma leftGlobalDim_le_iff_forall_hasInjectiveDimensionLE {R : Type} [Ring R] (d : ℕ) :
    leftGlobalDim R ≤ (d : ℕ∞) ↔ ∀ Y : ModuleCat.{0} R, HasInjectiveDimensionLE Y d := by
  unfold leftGlobalDim
  constructor
  · intro h Y
    rw [HasInjectiveDimensionLE, hasInjectiveDimensionLT_iff]
    intro i hi X e
    have hX : HasProjectiveDimensionLE X d :=
      (projDim_le_iff X d).mp (le_trans (le_iSup (projDim R) X) h)
    exact e.eq_zero_of_hasProjectiveDimensionLT (d + 1) hi
  · intro h
    refine iSup_le fun X => ?_
    rw [projDim_le_iff, HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
    intro i hi Y e
    have hY : HasInjectiveDimensionLE Y d := h Y
    exact e.eq_zero_of_hasInjectiveDimensionLT (d + 1) hi

private lemma shortExact_submodule (R : Type) [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    (ShortComplex.moduleCatMk N.subtype N.mkQ (by ext x; simp)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (Submodule.injective_subtype N)
    (Submodule.mkQ_surjective N)
  change Function.Exact N.subtype N.mkQ
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]

private lemma hasProjectiveDimensionLE_of_isFiniteLength {R : Type} [Ring R] (n : ℕ)
    (hsimp : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞))
    {M : Type} [AddCommGroup M] [Module R M] (hfl : IsFiniteLength R M) :
    HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  induction hfl with
  | @of_subsingleton M _ _ _ =>
    have : CategoryTheory.Projective (ModuleCat.of R M) :=
      ⟨fun f _ _ => ⟨0, by ext x; rw [Subsingleton.elim x 0]; simp⟩⟩
    exact hasProjectiveDimensionLT_of_ge (ModuleCat.of R M) 1 (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
  | @of_simple_quotient M _ _ N _ _ ih =>
    have hS : (ShortComplex.moduleCatMk N.subtype N.mkQ (by ext x; simp)).ShortExact :=
      shortExact_submodule R N
    have hQ : HasProjectiveDimensionLE (ModuleCat.of R (M ⧸ N)) n :=
      (projDim_le_iff (ModuleCat.of R (M ⧸ N)) n).mp (hsimp (M ⧸ N))
    exact hS.hasProjectiveDimensionLT_X₂ (n + 1) ih hQ

private lemma hasProjectiveDimensionLE_of_retract {R : Type} [Ring R]
    {A B : ModuleCat.{0} R} (ι : A ⟶ B) (ρ : B ⟶ A) (h : ι ≫ ρ = 𝟙 A) (m : ℕ)
    [HasProjectiveDimensionLE B m] :
    HasProjectiveDimensionLE A m := by
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  intro i hi N e
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  have h0 : (Ext.mk₀ ρ).comp e (zero_add i) = 0 :=
    ((Ext.mk₀ ρ).comp e (zero_add i)).eq_zero_of_hasProjectiveDimensionLT (m + 1) hi
  have hcomp : (Ext.mk₀ ι).comp ((Ext.mk₀ ρ).comp e (zero_add i)) (zero_add i) = e := by
    rw [← Ext.comp_assoc (Ext.mk₀ ι) (Ext.mk₀ ρ) e (zero_add 0) (zero_add i) (zero_add i),
      Ext.mk₀_comp_mk₀, h, Ext.mk₀_id_comp]
  rw [h0, Ext.comp_zero] at hcomp
  exact hcomp.symm

end ProjDimBridge

section AuslanderCyclic

private lemma injective_of_cyclic_ext1 (R : Type) [Ring R] (N : ModuleCat.{0} R)
    (h : ∀ I : Submodule R R,
      letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) N 1)) :
    CategoryTheory.Injective N := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  have hBaer : Module.Baer R N := by
    intro I g
    let S := ShortComplex.moduleCatMk I.subtype I.mkQ (by ext x; simp)
    have hS : S.ShortExact := shortExact_submodule R I
    have hsub1 : Subsingleton (Ext.{0} S.X₃ N 1) := h I
    let x₁ : Ext.{0} S.X₁ N 0 := Ext.mk₀ (ModuleCat.ofHom g)
    have hx₁ : hS.extClass.comp x₁ (add_zero 1) = 0 := Subsingleton.elim _ 0
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS N x₁ (add_zero 1) hx₁
    let g' : R →ₗ[R] N := (Ext.homEquiv₀ x₂).hom
    refine ⟨g', fun r hr => ?_⟩
    have hcomp : S.f ≫ Ext.homEquiv₀ x₂ = ModuleCat.ofHom g := by
      apply Ext.homEquiv₀.symm.injective
      have h1 : Ext.homEquiv₀.symm (S.f ≫ Ext.homEquiv₀ x₂) =
          (Ext.mk₀ S.f).comp (Ext.mk₀ (Ext.homEquiv₀ x₂)) (zero_add 0) := by
        rw [Ext.mk₀_comp_mk₀]; rfl
      rw [h1, Ext.mk₀_homEquiv₀_apply, hx₂]
      rfl
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp) ⟨r, hr⟩
  have : Module.Injective R N := hBaer.injective
  exact Module.injective_object_of_injective_module R N

private lemma subsingleton_ext_of_cyclic (R : Type) [Ring R] :
    ∀ (n : ℕ) (N : ModuleCat.{0} R),
      (∀ (I : Submodule R R) (k : ℕ), n < k →
        letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
        Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) N k)) →
      ∀ (M : ModuleCat.{0} R) (k : ℕ), n < k →
        letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
        Subsingleton (Ext.{0} M N k) := by
  intro n
  induction n with
  | zero =>
    intro N hN M k hk
    let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
    have : CategoryTheory.Injective N := injective_of_cyclic_ext1 R N (fun I => hN I 1 Nat.zero_lt_one)
    cases k with
    | zero => omega
    | succ m => exact Ext.subsingleton_of_injective M N m
  | succ n ih =>
    intro N hN
    let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
    obtain ⟨pres⟩ := EnoughInjectives.presentation N
    let E : ModuleCat.{0} R := pres.J
    have : CategoryTheory.Injective E := pres.injective
    let f : N ⟶ E := pres.f
    have : Mono f := pres.mono
    have injf : Function.Injective f.hom := (ModuleCat.mono_iff_injective f).mp ‹_›
    let S : ShortComplex (ModuleCat.{0} R) :=
      ModuleCat.shortComplexOfCompEqZero _ _ f.hom.exact_map_mkQ_range.linearMap_comp_eq_zero
    have exactS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      f.hom.exact_map_mkQ_range injf (Submodule.mkQ_surjective _)
    have hC_cyclic : ∀ (I : Submodule R R) (k : ℕ), n < k →
        Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) S.X₃ k) := by
      intro I k hk
      refine subsingleton_of_forall_eq 0 fun x₃ => ?_
      have hsubN : Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) S.X₁ (k + 1)) :=
        hN I (k + 1) (Nat.succ_lt_succ hk)
      have hx₃ : x₃.comp exactS.extClass rfl = 0 := Subsingleton.elim _ 0
      obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of R (R ⧸ I)) exactS x₃ rfl hx₃
      cases k with
      | zero => omega
      | succ m =>
        have hx₂0 : x₂ = 0 := Ext.eq_zero_of_injective x₂
        rw [← hx₂, hx₂0, Ext.zero_comp]
    have hC_all := ih S.X₃ hC_cyclic
    intro M k hk
    cases k with
    | zero => omega
    | succ k₀ =>
      have hk₀ : n < k₀ := Nat.lt_of_succ_lt_succ hk
      refine subsingleton_of_forall_eq 0 fun x₁ => ?_
      have hx₁ : x₁.comp (Ext.mk₀ S.f) (add_zero (k₀ + 1)) = 0 := Ext.eq_zero_of_injective _
      obtain ⟨x₃, hx₃⟩ := Ext.covariant_sequence_exact₁ M exactS x₁ hx₁ rfl
      have hsubC : Subsingleton (Ext.{0} M S.X₃ k₀) := hC_all M k₀ hk₀
      have hx₃0 : x₃ = 0 := Subsingleton.elim x₃ 0
      rw [← hx₃, hx₃0, Ext.zero_comp]

private lemma leftGlobalDim_le_of_cyclic {R : Type} [Ring R] (n : ℕ)
    (hcyc : ∀ I : Submodule R R, HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n) :
    leftGlobalDim R ≤ (n : ℕ∞) := by
  refine iSup_le fun M => iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
  by_contra hlt
  have hnk : n < k := by
    by_contra hle
    exact hlt (Nat.cast_le.mpr (Nat.le_of_not_lt hle))
  have hsub := subsingleton_ext_of_cyclic R n N
    (fun I j hj => by
      have := hcyc I
      let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of R (R ⧸ I)) (n + 1) j hj N)
    M k hnk
  exact not_subsingleton_iff_nontrivial.mpr hnt hsub

end AuslanderCyclic

section OpCharDual

/-- Character dual of a left `Rᵐᵒᵖ`-module `M`, equipped with its canonical left `R`-module
structure `(r • c) m = c (op r • m)`. -/
private structure OpCharDual (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Type where
  toChar : CharacterModule M

namespace OpCharDual

variable {R : Type} [Ring R] {M N P : Type}
  [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N] [AddCommGroup P] [Module Rᵐᵒᵖ P]

private lemma ext {c₁ c₂ : OpCharDual R M} (h : ∀ m, c₁.toChar m = c₂.toChar m) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := M) h

private instance : AddCommGroup (OpCharDual R M) where
  add c₁ c₂ := ⟨c₁.toChar + c₂.toChar⟩
  zero := ⟨0⟩
  neg c := ⟨-c.toChar⟩
  nsmul n c := ⟨n • c.toChar⟩
  zsmul n c := ⟨n • c.toChar⟩
  add_assoc a b c := ext fun m => add_assoc _ _ _
  zero_add a := ext fun m => zero_add _
  add_zero a := ext fun m => add_zero _
  nsmul_zero a := ext fun m => by
    change ((0 : ℕ) • a.toChar) m = (0 : CharacterModule M) m
    rw [zero_smul]
  nsmul_succ n a := ext fun m => by
    change ((n + 1) • a.toChar) m = (n • a.toChar) m + a.toChar m
    rw [add_smul, one_smul]; rfl
  zsmul_zero' a := ext fun m => by
    change ((0 : ℤ) • a.toChar) m = (0 : CharacterModule M) m
    rw [zero_smul]
  zsmul_succ' n a := ext fun m => by
    change ((Int.ofNat n.succ) • a.toChar) m = ((Int.ofNat n) • a.toChar) m + a.toChar m
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl
  zsmul_neg' n a := ext fun m => by
    change ((Int.negSucc n) • a.toChar) m = -(((Int.ofNat n.succ) • a.toChar) m)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ]; rfl
  neg_add_cancel a := ext fun m => neg_add_cancel _
  add_comm a b := ext fun m => add_comm _ _

private instance : Module R (OpCharDual R M) where
  smul r c :=
    ⟨{ toFun := fun m => c.toChar (MulOpposite.op r • m)
       map_zero' := by simp
       map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul c := ext fun m => by
    change c.toChar (MulOpposite.op (1 : R) • m) = c.toChar m
    simp
  mul_smul r₁ r₂ c := ext fun m => by
    change c.toChar (MulOpposite.op (r₁ * r₂) • m) =
      c.toChar (MulOpposite.op r₂ • (MulOpposite.op r₁ • m))
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero r := ext fun m => rfl
  smul_add r c₁ c₂ := ext fun m => rfl
  add_smul r₁ r₂ c := ext fun m => by
    change c.toChar (MulOpposite.op (r₁ + r₂) • m) =
      c.toChar (MulOpposite.op r₁ • m) + c.toChar (MulOpposite.op r₂ • m)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul c := ext fun m => by
    change c.toChar (MulOpposite.op (0 : R) • m) = 0
    simp

private def map (f : M →ₗ[Rᵐᵒᵖ] N) : OpCharDual R N →ₗ[R] OpCharDual R M where
  toFun c := ⟨c.toChar.comp f.toAddMonoidHom⟩
  map_add' _ _ := ext fun _ => rfl
  map_smul' r c := ext fun m => by
    change c.toChar (MulOpposite.op r • f m) = c.toChar (f (MulOpposite.op r • m))
    rw [LinearMap.map_smul]

private lemma map_comp (f : M →ₗ[Rᵐᵒᵖ] N) (g : N →ₗ[Rᵐᵒᵖ] P) :
    map (g.comp f) = (map f).comp (map g) := by
  apply LinearMap.ext
  intro c
  exact ext fun _ => rfl

private lemma map_injective_of_surjective (f : M →ₗ[Rᵐᵒᵖ] N) (hf : Function.Surjective f) :
    Function.Injective (map f) := by
  intro c₁ c₂ h
  refine ext fun n => ?_
  obtain ⟨m, rfl⟩ := hf n
  exact congrArg (fun d : OpCharDual R M => d.toChar m) h

private lemma map_surjective_of_injective (f : M →ₗ[Rᵐᵒᵖ] N) (hf : Function.Injective f) :
    Function.Surjective (map f) := by
  intro c
  obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
    f.toAddMonoidHom hf c.toChar
  exact ⟨⟨d⟩, ext fun m => congrArg (fun g : M →+ AddCircle (1 : ℚ) => g m) hd⟩

private lemma map_exact_of_shortExact (f : M →ₗ[Rᵐᵒᵖ] N) (g : N →ₗ[Rᵐᵒᵖ] P)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Function.Exact (map g) (map f) := by
  intro c
  constructor
  · intro hfc
    have hvan : ∀ n, g n = 0 → c.toChar n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ := (hex n).mp hn
      exact congrArg (fun d : OpCharDual R M => d.toChar m) hfc
    let liftFun : P → AddCircle (1 : ℚ) := fun p => c.toChar (Classical.choose (hg p))
    have hlift : ∀ n, liftFun (g n) = c.toChar n := by
      intro n
      have hspec : g (Classical.choose (hg (g n))) = g n := Classical.choose_spec (hg (g n))
      have hsub : g (Classical.choose (hg (g n)) - n) = 0 := by rw [map_sub, hspec, sub_self]
      have h0 := hvan _ hsub
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    let cP : OpCharDual R P :=
      ⟨{ toFun := liftFun
         map_zero' := by
           have := hlift 0
           rw [map_zero, map_zero] at this
           exact this
         map_add' := fun p₁ p₂ => by
           obtain ⟨n₁, rfl⟩ := hg p₁
           obtain ⟨n₂, rfl⟩ := hg p₂
           rw [← map_add, hlift, hlift, hlift, map_add] }⟩
    exact ⟨cP, ext fun n => hlift n⟩
  · rintro ⟨d, rfl⟩
    refine ext fun m => ?_
    change d.toChar (g (f m)) = 0
    have h0 : g (f m) = 0 := (hex (f m)).mpr ⟨m, rfl⟩
    rw [h0, map_zero]

private def obj (M : ModuleCat.{0} Rᵐᵒᵖ) : ModuleCat.{0} R :=
  ModuleCat.of R (OpCharDual R M)

private lemma shortExact_dual (S : ShortComplex (ModuleCat.{0} Rᵐᵒᵖ)) (hS : S.ShortExact) :
    (ModuleCat.shortComplexOfCompEqZero (map S.g.hom) (map S.f.hom) (by
      rw [← map_comp]
      apply LinearMap.ext
      intro c
      refine ext fun m => ?_
      change c.toChar (S.g (S.f m)) = 0
      rw [S.moduleCat_zero_apply, map_zero])).ShortExact := by
  have hex : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS.exact
  have hinj : Function.Injective S.f.hom := hS.moduleCat_injective_f
  have hsurj : Function.Surjective S.g.hom := hS.moduleCat_surjective_g
  exact ModuleCat.shortComplex_shortExact _
    (map_exact_of_shortExact S.f.hom S.g.hom hsurj hex)
    (map_injective_of_surjective S.g.hom hsurj)
    (map_surjective_of_injective S.f.hom hinj)

private structure LeftDual (R : Type) [Ring R] (Q : Type) [AddCommGroup Q] [Module R Q] : Type where
  toChar : CharacterModule Q

private lemma LeftDual.ext {Q : Type} [AddCommGroup Q] [Module R Q] {c₁ c₂ : LeftDual R Q}
    (h : ∀ q, c₁.toChar q = c₂.toChar q) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := Q) h

private instance {Q : Type} [AddCommGroup Q] [Module R Q] : AddCommGroup (LeftDual R Q) where
  add c₁ c₂ := ⟨c₁.toChar + c₂.toChar⟩
  zero := ⟨0⟩
  neg c := ⟨-c.toChar⟩
  nsmul n c := ⟨n • c.toChar⟩
  zsmul n c := ⟨n • c.toChar⟩
  add_assoc a b c := LeftDual.ext fun q => add_assoc _ _ _
  zero_add a := LeftDual.ext fun q => zero_add _
  add_zero a := LeftDual.ext fun q => add_zero _
  nsmul_zero a := LeftDual.ext fun q => by
    change ((0 : ℕ) • a.toChar) q = (0 : CharacterModule Q) q
    rw [zero_smul]
  nsmul_succ n a := LeftDual.ext fun q => by
    change ((n + 1) • a.toChar) q = (n • a.toChar) q + a.toChar q
    rw [add_smul, one_smul]; rfl
  zsmul_zero' a := LeftDual.ext fun q => by
    change ((0 : ℤ) • a.toChar) q = (0 : CharacterModule Q) q
    rw [zero_smul]
  zsmul_succ' n a := LeftDual.ext fun q => by
    change ((Int.ofNat n.succ) • a.toChar) q = ((Int.ofNat n) • a.toChar) q + a.toChar q
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl
  zsmul_neg' n a := LeftDual.ext fun q => by
    change ((Int.negSucc n) • a.toChar) q = -(((Int.ofNat n.succ) • a.toChar) q)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ]; rfl
  neg_add_cancel a := LeftDual.ext fun q => neg_add_cancel _
  add_comm a b := LeftDual.ext fun q => add_comm _ _

private instance {Q : Type} [AddCommGroup Q] [Module R Q] : Module Rᵐᵒᵖ (LeftDual R Q) where
  smul a c :=
    ⟨{ toFun := fun q => c.toChar (a.unop • q)
       map_zero' := by simp
       map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul c := LeftDual.ext fun q => by
    change c.toChar ((1 : Rᵐᵒᵖ).unop • q) = c.toChar q
    simp
  mul_smul a b c := LeftDual.ext fun q => by
    change c.toChar ((a * b).unop • q) = c.toChar (b.unop • (a.unop • q))
    rw [MulOpposite.unop_mul, mul_smul]
  smul_zero _ := LeftDual.ext fun _ => rfl
  smul_add _ _ _ := LeftDual.ext fun _ => rfl
  add_smul a b c := LeftDual.ext fun q => by
    change c.toChar ((a + b).unop • q) = c.toChar (a.unop • q) + c.toChar (b.unop • q)
    rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul c := LeftDual.ext fun q => by
    change c.toChar ((0 : Rᵐᵒᵖ).unop • q) = 0
    simp

private lemma injective_of_projective (P : ModuleCat.{0} Rᵐᵒᵖ) [Projective P] :
    Injective (obj P) := by
  have hP : Module.Projective Rᵐᵒᵖ P := inferInstance
  rw [← Module.injective_iff_injective_object]
  refine ⟨fun {Q₁ Q₂} _ _ _ _ ι hι f => ?_⟩
  let fT : P →ₗ[Rᵐᵒᵖ] LeftDual R Q₁ :=
    { toFun := fun p =>
        ⟨{ toFun := fun q => (f q).toChar p
           map_zero' := by rw [map_zero]; rfl
           map_add' := fun x y => by rw [map_add]; rfl }⟩
      map_add' := fun p₁ p₂ => LeftDual.ext fun q => by
        change (f q).toChar (p₁ + p₂) = (f q).toChar p₁ + (f q).toChar p₂
        rw [map_add]
      map_smul' := fun a p => LeftDual.ext fun q => by
        change (f q).toChar (a • p) = (f (a.unop • q)).toChar p
        rw [LinearMap.map_smul]
        change (f q).toChar (a • p) = (f q).toChar (MulOpposite.op a.unop • p)
        simp }
  let ιDual : LeftDual R Q₂ →ₗ[Rᵐᵒᵖ] LeftDual R Q₁ :=
    { toFun := fun c => ⟨c.toChar.comp ι.toAddMonoidHom⟩
      map_add' := fun _ _ => LeftDual.ext fun _ => rfl
      map_smul' := fun a c => LeftDual.ext fun q => by
        change c.toChar (a.unop • ι q) = c.toChar (ι (a.unop • q))
        rw [LinearMap.map_smul] }
  have hsurj : Function.Surjective ιDual := by
    intro c
    obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      ι.toAddMonoidHom hι c.toChar
    exact ⟨⟨d⟩, LeftDual.ext fun q => congrArg (fun g : Q₁ →+ AddCircle (1 : ℚ) => g q) hd⟩
  obtain ⟨gT, hgT⟩ := Module.projective_lifting_property ιDual fT hsurj
  refine ⟨{ toFun := fun q₂ =>
              ⟨{ toFun := fun p => (gT p).toChar q₂
                 map_zero' := by
                   change (gT 0).toChar q₂ = 0
                   rw [map_zero]; rfl
                 map_add' := fun p₁ p₂ => by
                   change (gT (p₁ + p₂)).toChar q₂ = (gT p₁).toChar q₂ + (gT p₂).toChar q₂
                   rw [map_add]; rfl }⟩
            map_add' := fun x y => ext fun p => map_add (gT p).toChar x y
            map_smul' := fun r q₂ => ext fun p => by
              change (gT p).toChar (r • q₂) = (gT (MulOpposite.op r • p)).toChar q₂
              have h1 : gT (MulOpposite.op r • p) = MulOpposite.op r • gT p :=
                map_smul gT (MulOpposite.op r) p
              rw [h1]
              change (gT p).toChar (r • q₂) = (gT p).toChar ((MulOpposite.op r).unop • q₂)
              simp }, ?_⟩
  intro q₁
  refine ext fun p => ?_
  have h1 := LinearMap.congr_fun hgT p
  exact congrArg (fun d : LeftDual R Q₁ => d.toChar q₁) h1

private lemma eq_sum_single {A : Type} [Ring A] {m : ℕ} (v : Fin m → A) :
    ∑ j : Fin m, v j • Pi.single j (1 : A) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private lemma exists_retract_one_of_injective_opCharDual {R : Type} [Ring R]
    {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] {m : ℕ}
    (π : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] M) (hπ : Function.Surjective π)
    (hInj : Injective (obj (ModuleCat.of Rᵐᵒᵖ M)))
    (y : LinearMap.ker π) :
    ∃ u : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] LinearMap.ker π, u y.1 = y := by
  let L := LinearMap.ker π
  have hBaer : Module.Baer R (OpCharDual R M) :=
    Module.Baer.iff_injective.mpr ((Module.injective_iff_injective_object R _).mpr hInj)
  let Φ : (Fin m → L) →+ L :=
    { toFun := fun z => ∑ j : Fin m, y.1 j • z j
      map_zero' := by simp
      map_add' := fun z₁ z₂ => by simp [smul_add, Finset.sum_add_distrib] }
  suffices hy : y ∈ Φ.range by
    obtain ⟨z, hz⟩ := hy
    refine ⟨{ toFun := fun v => ∑ j : Fin m, v j • z j
              map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun a v => by
                simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }, hz⟩
  by_contra hnot
  let Q := L ⧸ Φ.range
  have hqne : (QuotientAddGroup.mk y : Q) ≠ 0 := by
    intro h0
    rw [QuotientAddGroup.eq_zero_iff] at h0
    exact hnot h0
  obtain ⟨ψ, hψ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hqne
  let φ : CharacterModule L := ψ.comp (QuotientAddGroup.mk' Φ.range)
  have hφy : φ y ≠ 0 := hψ
  have hφvan : ∀ w ∈ Φ.range, φ w = 0 := by
    intro w hw
    change ψ (QuotientAddGroup.mk w) = 0
    have h0 : (QuotientAddGroup.mk w : Q) = 0 := (QuotientAddGroup.eq_zero_iff w).mpr hw
    rw [h0, map_zero]
  obtain ⟨φext, hφext⟩ :=
    (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      L.subtype.toAddMonoidHom L.injective_subtype φ
  let φtilde : OpCharDual R (Fin m → Rᵐᵒᵖ) := ⟨φext⟩
  have hφtilde_L : ∀ z : L, φtilde.toChar z.1 = φ z := fun z =>
    congrArg (fun g : L →+ AddCircle (1 : ℚ) => g z) hφext
  let I : Ideal R := Ideal.span (Set.range fun j : Fin m => (y.1 j).unop)
  have hI_van : ∀ (r : R), r ∈ I → ∀ z : L, φtilde.toChar (MulOpposite.op r • z.1) = 0 := by
    intro r hr z
    rw [Submodule.mem_span_range_iff_exists_fun] at hr
    obtain ⟨c, rfl⟩ := hr
    have hmem : MulOpposite.op (∑ j : Fin m, c j • (y.1 j).unop) • z ∈ Φ.range := by
      refine ⟨fun j => MulOpposite.op (c j) • z, ?_⟩
      change ∑ j : Fin m, y.1 j • (MulOpposite.op (c j) • z) = _
      have hop : MulOpposite.op (∑ j : Fin m, c j • (y.1 j).unop) =
          ∑ j : Fin m, MulOpposite.op (c j • (y.1 j).unop) :=
        map_sum MulOpposite.opAddEquiv _ _
      rw [hop, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, MulOpposite.op_mul, MulOpposite.op_unop, mul_smul]
    have hsub : (MulOpposite.op (∑ j : Fin m, c j • (y.1 j).unop) • z).1 =
        MulOpposite.op (∑ j : Fin m, c j • (y.1 j).unop) • z.1 := rfl
    rw [← hsub, hφtilde_L]
    exact hφvan _ hmem
  have hα_exists : ∀ r : I, ∃ d : OpCharDual R M, map π d = r.1 • φtilde := by
    intro r
    have hex := map_exact_of_shortExact L.subtype π hπ (fun v => by
      simp [L, LinearMap.mem_ker])
    refine (hex (r.1 • φtilde)).mp ?_
    refine ext fun z => ?_
    change φtilde.toChar (MulOpposite.op r.1 • z.1) = 0
    exact hI_van r.1 r.2 z
  let αFun : I → OpCharDual R M := fun r => Classical.choose (hα_exists r)
  have hα_spec : ∀ r : I, map π (αFun r) = r.1 • φtilde := fun r =>
    Classical.choose_spec (hα_exists r)
  have hmap_inj := map_injective_of_surjective π hπ
  let α : I →ₗ[R] OpCharDual R M :=
    { toFun := αFun
      map_add' := fun r₁ r₂ => hmap_inj (by
        rw [map_add, hα_spec, hα_spec, hα_spec]; exact add_smul r₁.1 r₂.1 φtilde)
      map_smul' := fun s r => hmap_inj (by
        rw [map_smul, hα_spec, hα_spec]; exact mul_smul s r.1 φtilde) }
  obtain ⟨β, hβ⟩ := hBaer I α
  let χ : OpCharDual R (Fin m → Rᵐᵒᵖ) := map π (β 1)
  have hχ_y : χ.toChar y.1 = 0 := by
    change (β 1).toChar (π y.1) = 0
    have hy0 : π y.1 = 0 := y.2
    rw [hy0, map_zero]
  have hχ_eq : ∀ j : Fin m,
      χ.toChar (y.1 j • Pi.single j (1 : Rᵐᵒᵖ)) = φtilde.toChar (y.1 j • Pi.single j (1 : Rᵐᵒᵖ)) := by
    intro j
    have hjI : (y.1 j).unop ∈ I := Ideal.subset_span ⟨j, rfl⟩
    have h1 : (y.1 j).unop • χ = (y.1 j).unop • φtilde := by
      calc (y.1 j).unop • χ
          = map π ((y.1 j).unop • β 1) := by rw [map_smul]
        _ = map π (β ((y.1 j).unop • 1)) := by rw [← map_smul]
        _ = map π (β (y.1 j).unop) := by rw [smul_eq_mul, mul_one]
        _ = map π (α ⟨(y.1 j).unop, hjI⟩) := by rw [hβ (y.1 j).unop hjI]
        _ = (y.1 j).unop • φtilde := hα_spec ⟨(y.1 j).unop, hjI⟩
    have h2 := congrArg (fun d : OpCharDual R (Fin m → Rᵐᵒᵖ) => d.toChar (Pi.single j (1 : Rᵐᵒᵖ))) h1
    change χ.toChar (MulOpposite.op (y.1 j).unop • Pi.single j (1 : Rᵐᵒᵖ)) =
      φtilde.toChar (MulOpposite.op (y.1 j).unop • Pi.single j (1 : Rᵐᵒᵖ)) at h2
    simpa only [MulOpposite.op_unop] using h2
  have hsum : χ.toChar y.1 = φtilde.toChar y.1 := by
    conv_lhs => rw [← eq_sum_single y.1]
    conv_rhs => rw [← eq_sum_single y.1]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => hχ_eq j
  rw [hχ_y, hφtilde_L] at hsum
  exact hφy hsum.symm

private lemma projective_of_injective_opCharDual_of_finite {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M]
    (hInj : Injective (obj M)) : Projective M := by
  classical
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
  let L := LinearMap.ker f
  have hLfin : Module.Finite Rᵐᵒᵖ L := inferInstance
  obtain ⟨s, hs⟩ := hLfin.fg_top
  have hind : ∀ t : Finset L, ∃ u : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] L, ∀ x ∈ t, u x.1 = x := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert y t _ ih =>
      obtain ⟨u', hu'⟩ := ih
      obtain ⟨v, hv⟩ := exists_retract_one_of_injective_opCharDual f hf hInj (y - u' y.1)
      refine ⟨u' + v.comp (LinearMap.id - L.subtype.comp u'), fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxt
      · change u' x.1 + v (x.1 - (u' x.1).1) = x
        have hsub : x.1 - (u' x.1).1 = (x - u' x.1).1 := rfl
        rw [hsub, hv, add_sub_cancel]
      · have h1 := hu' x hxt
        change u' x.1 + v (x.1 - (u' x.1).1) = x
        rw [h1, sub_self, map_zero, add_zero]
  obtain ⟨u, hu⟩ := hind s
  have hu_all : ∀ x : L, u x.1 = x := by
    intro x
    have hx : x ∈ Submodule.span Rᵐᵒᵖ (s : Set L) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy => hu y hy) (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb])
      (fun r a _ ha => by simp [ha]) hx
  let p : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin m → Rᵐᵒᵖ) := LinearMap.id - L.subtype.comp u
  have hp_ker : LinearMap.ker f ≤ LinearMap.ker p := by
    intro v hv
    rw [LinearMap.mem_ker]
    change v - (u v).1 = 0
    have h1 := hu_all ⟨v, hv⟩
    rw [h1]
    exact sub_self v
  let σ : M →ₗ[Rᵐᵒᵖ] (Fin m → Rᵐᵒᵖ) :=
    (L.liftQ p hp_ker).comp (LinearMap.quotKerEquivOfSurjective f hf).symm.toLinearMap
  have hsec : f.comp σ = LinearMap.id := by
    ext x
    obtain ⟨v, rfl⟩ := hf x
    have h1 : (LinearMap.quotKerEquivOfSurjective f hf).symm (f v) = Submodule.Quotient.mk v := by
      apply (LinearMap.quotKerEquivOfSurjective f hf).injective
      simp [LinearMap.quotKerEquivOfSurjective]
    change f (L.liftQ p hp_ker ((LinearMap.quotKerEquivOfSurjective f hf).symm (f v))) = f v
    rw [h1, Submodule.liftQ_apply]
    change f (v - (u v).1) = f v
    rw [map_sub, (u v).2, sub_zero]
  have hModProj : Module.Projective Rᵐᵒᵖ M := Module.Projective.of_split σ f hsec
  exact ModuleCat.projective_of_categoryTheory_projective M

private lemma hasProjectiveDimensionLE_of_hasInjectiveDimensionLE {R : Type} [Ring R]
    [IsNoetherianRing Rᵐᵒᵖ] (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M] (n : ℕ)
    [HasInjectiveDimensionLE (obj M) n] : HasProjectiveDimensionLE M n := by
  induction n generalizing M with
  | zero =>
    have hI : Injective (obj M) := injective_iff_hasInjectiveDimensionLT_one.mpr ‹_›
    have hP : Projective M := projective_of_injective_opCharDual_of_finite M hI
    exact (projective_iff_hasProjectiveDimensionLE_zero M).mp hP
  | succ n ih =>
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have hKfin : Module.Finite Rᵐᵒᵖ S.X₁ := inferInstance
    have hP2 : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective S.X₂
    have hIP2 : Injective (obj S.X₂) := injective_of_projective S.X₂
    have hSd := shortExact_dual S hS
    have hIK : HasInjectiveDimensionLE (obj S.X₁) n :=
      (hSd.hasInjectiveDimensionLT_X₃_iff n hIP2).mpr ‹_›
    have hPK : HasProjectiveDimensionLE S.X₁ n := ih S.X₁
    exact (hS.hasProjectiveDimensionLT_X₃_iff n hP2).mpr hPK

end OpCharDual

end OpCharDual

section GoldieRegular

private def rAnn {R : Type} [Ring R] (a : R) : Submodule Rᵐᵒᵖ Rᵐᵒᵖ where
  carrier := {s : Rᵐᵒᵖ | a * s.unop = 0}
  add_mem' := fun {s t} hs ht => by
    change a * (s + t).unop = 0
    rw [MulOpposite.unop_add, mul_add, hs, ht, add_zero]
  zero_mem' := by
    change a * (0 : Rᵐᵒᵖ).unop = 0
    rw [MulOpposite.unop_zero, mul_zero]
  smul_mem' := fun r {s} hs => by
    change a * (r • s).unop = 0
    rw [smul_eq_mul, MulOpposite.unop_mul, ← mul_assoc, hs, zero_mul]

private def lAnn {R : Type} [Ring R] (a : R) : Submodule R R where
  carrier := {r : R | r * a = 0}
  add_mem' := fun {x y} hx hy => by
    change (x + y) * a = 0
    rw [add_mul, hx, hy, add_zero]
  zero_mem' := by
    change (0 : R) * a = 0
    rw [zero_mul]
  smul_mem' := fun r {x} hx => by
    change (r • x) * a = 0
    rw [smul_eq_mul, mul_assoc, hx, mul_zero]

private lemma mul_pow_shift {R : Type} [Ring R] (a r : R) :
    ∀ k : ℕ, a * (r * a) ^ k = (a * r) ^ k * a
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_succ, ← mul_assoc, mul_pow_shift a r k, mul_assoc, mul_assoc, ← mul_assoc a r a]

private lemma exists_non_nilpotent_of_semiprime {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (hsp : ∀ a : R, (∀ x : R, a * x * a = 0) → a = 0)
    (I : Submodule R R) (hI : I ≠ ⊥) :
    ∃ x ∈ I, ∀ k : ℕ, x ^ (k + 1) ≠ 0 := by
  classical
  by_contra hnil
  push Not at hnil
  have hSne : ({J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ | ∃ a ∈ I, a ≠ 0 ∧ J = rAnn a}).Nonempty := by
    have hex : ∃ a ∈ I, a ≠ 0 := by
      by_contra h
      push Not at h
      apply hI
      ext x
      simp only [Submodule.mem_bot]
      exact ⟨fun hx => h x hx, fun hx => hx ▸ I.zero_mem⟩
    obtain ⟨a, haI, ha0⟩ := hex
    exact ⟨rAnn a, a, haI, ha0, rfl⟩
  obtain ⟨Jmax, ⟨a, haI, ha0, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian Rᵐᵒᵖ Rᵐᵒᵖ) _ hSne
  have hara : ∀ r : R, a * r * a = 0 := by
    intro r
    by_contra hne
    have hraI : r * a ∈ I := I.smul_mem r haI
    obtain ⟨m, hm⟩ := hnil (r * a) hraI
    have hex : ∃ k : ℕ, (a * r) ^ (k + 1) * a = 0 := by
      refine ⟨m, ?_⟩
      rw [← mul_pow_shift, hm, mul_zero]
    let k₀ := Nat.find hex
    have hk₀_spec : (a * r) ^ (k₀ + 1) * a = 0 := Nat.find_spec hex
    have hk₀_pos : k₀ ≠ 0 := by
      intro h0
      rw [h0] at hk₀_spec
      simp only [zero_add, pow_one] at hk₀_spec
      exact hne hk₀_spec
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk₀_pos
    rw [hj] at hk₀_spec
    let y : R := (a * r) ^ (j + 1) * a
    have hy0 : y ≠ 0 := Nat.find_min hex (by omega : j < k₀)
    have hyI : y ∈ I := I.smul_mem ((a * r) ^ (j + 1)) haI
    have hle : rAnn a ≤ rAnn y := by
      intro s hs
      change y * s.unop = 0
      dsimp only [y]
      rw [mul_assoc, hs, mul_zero]
    have heq : rAnn a = rAnn y := by
      by_contra hneq
      exact hmax (rAnn y) ⟨y, hyI, hy0, rfl⟩ (lt_of_le_of_ne hle hneq)
    have hy_ra : MulOpposite.op (r * a) ∈ rAnn y := by
      change y * (MulOpposite.op (r * a)).unop = 0
      rw [MulOpposite.unop_op]
      dsimp only [y]
      calc (a * r) ^ (j + 1) * a * (r * a)
          = (a * r) ^ (j + 1) * (a * r) * a := by simp only [mul_assoc]
        _ = (a * r) ^ (j + 2) * a := by rw [← pow_succ]
        _ = 0 := hk₀_spec
    have ha_ra : MulOpposite.op (r * a) ∈ rAnn a := heq ▸ hy_ra
    change a * (MulOpposite.op (r * a)).unop = 0 at ha_ra
    rw [MulOpposite.unop_op, ← mul_assoc] at ha_ra
    exact hne ha_ra
  exact ha0 (hsp a hara)

private lemma exists_pow_lAnn_eq_sq {R : Type} [Ring R] [IsNoetherianRing R]
    {x : R} (hx : ∀ k : ℕ, x ^ (k + 1) ≠ 0) :
    ∃ k : ℕ, x ^ (k + 1) ≠ 0 ∧ lAnn (x ^ (k + 1) * x ^ (k + 1)) = lAnn (x ^ (k + 1)) := by
  let f : ℕ →o Submodule R R :=
    ⟨fun i => lAnn (x ^ (i + 1)), fun i j hij r hr => by
      change r * x ^ (j + 1) = 0
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      have hpow : x ^ (i + d + 1) = x ^ (i + 1) * x ^ d := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow, ← mul_assoc, hr, zero_mul]⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian R R) f
  refine ⟨k, hx k, ?_⟩
  have heq : f k = f (2 * k + 1) := hk (2 * k + 1) (by omega)
  have hpow : x ^ (k + 1) * x ^ (k + 1) = x ^ (2 * k + 1 + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  exact heq.symm

private def GoodChain {R : Type} [Ring R] (E : Submodule R R) (l : List R) : Prop :=
  (∀ a ∈ l, a ∈ E ∧ a ≠ 0 ∧ lAnn (a * a) = lAnn a) ∧ l.Pairwise (fun a b => b * a = 0)

private lemma goodChain_direct {R : Type} [Ring R] {E : Submodule R R} :
    ∀ (l : List R), GoodChain E l → ∀ (f : Fin l.length → R),
      (∑ i : Fin l.length, f i * l[i]) = 0 → ∀ i : Fin l.length, f i * l[i] = 0
  | [], _, _, _, i => Fin.elim0 i
  | a :: t, hgood, f, hsum, i => by
    have ha_props := hgood.1 a (List.mem_cons_self ..)
    have hpair := List.pairwise_cons.mp hgood.2
    have ht_good : GoodChain E t := ⟨fun b hb => hgood.1 b (List.mem_cons_of_mem a hb), hpair.2⟩
    have hsplit : f 0 * a + ∑ j : Fin t.length, f j.succ * t[j] = 0 := by
      simpa [Fin.sum_univ_succ] using hsum
    have hmul_a : (∑ j : Fin t.length, f j.succ * t[j]) * a = 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [mul_assoc, hpair.1 t[j] (List.getElem_mem j.isLt), mul_zero]
    have hfa2 : f 0 * (a * a) = 0 := by
      have h0 := congrArg (· * a) hsplit
      rw [add_mul, hmul_a, add_zero, zero_mul, mul_assoc] at h0
      exact h0
    have hfa0 : f 0 * a = 0 := by
      have hmem : f 0 ∈ lAnn (a * a) := hfa2
      rw [ha_props.2.2] at hmem
      exact hmem
    have htsum : (∑ j : Fin t.length, f j.succ * t[j]) = 0 := by
      rw [hfa0, zero_add] at hsplit
      exact hsplit
    refine Fin.cases hfa0 (fun j => ?_) i
    exact goodChain_direct t ht_good (fun j => f j.succ) htsum j

private lemma mem_span_list_iff {R : Type} [Ring R] (l : List R) (x : R) :
    x ∈ Submodule.span R ({a : R | a ∈ l}) →
    ∃ f : Fin l.length → R, ∑ i : Fin l.length, f i * l[i] = x := by
  intro hx
  have hset : ({a : R | a ∈ l} : Set R) = Set.range (fun i : Fin l.length => l[i]) := by
    ext a
    simp only [Set.mem_setOf_eq, Set.mem_range]
    constructor
    · intro ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact List.getElem_mem i.isLt
  rw [hset, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨f, hf⟩ := hx
  exact ⟨f, by simpa [smul_eq_mul] using hf⟩

private lemma exists_right_regular_of_essential {R : Type} [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    (hsp : ∀ a : R, (∀ x : R, a * x * a = 0) → a = 0)
    (E : Submodule R R) (hE : ∀ L : Submodule R R, L ≠ ⊥ → E ⊓ L ≠ ⊥) :
    ∃ c ∈ E, ∀ r : R, r * c = 0 → r = 0 := by
  let S : Set (Submodule R R) :=
    {I : Submodule R R | ∃ l : List R, GoodChain E l ∧ I = Submodule.span R {a : R | a ∈ l}}
  have hSne : S.Nonempty := ⟨⊥, [], ⟨by simp, List.Pairwise.nil⟩, by simp⟩
  obtain ⟨Imax, ⟨l, hl, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S hSne
  let L : Submodule R R := ⨅ (i : Fin l.length), lAnn l[i]
  have hLbot : L = ⊥ := by
    by_contra hLne
    have hELne : E ⊓ L ≠ ⊥ := hE L hLne
    obtain ⟨x, hxEL, hxnil⟩ := exists_non_nilpotent_of_semiprime hsp (E ⊓ L) hELne
    obtain ⟨k, hb0, hbAnn⟩ := exists_pow_lAnn_eq_sq hxnil
    let b : R := x ^ (k + 1)
    have hbEL : b ∈ E ⊓ L := by
      have hpow : b = x ^ k * x := pow_succ x k
      rw [hpow]
      exact (E ⊓ L).smul_mem (x ^ k) hxEL
    have hbE : b ∈ E := hbEL.1
    have hbL : b ∈ L := hbEL.2
    have hba : ∀ a ∈ l, b * a = 0 := by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
      exact (iInf_le (fun j : Fin l.length => lAnn l[j]) ⟨i, hi⟩) hbL
    have hl'_good : GoodChain E (l ++ [b]) := by
      refine ⟨fun a ha => ?_, ?_⟩
      · rcases List.mem_append.mp ha with hal | hab
        · exact hl.1 a hal
        · rw [List.mem_singleton.mp hab]
          exact ⟨hbE, hb0, hbAnn⟩
      · rw [List.pairwise_append]
        refine ⟨hl.2, List.pairwise_singleton _ _, fun a ha b' hb' => ?_⟩
        rw [List.mem_singleton.mp hb']
        exact hba a ha
    have hle : Submodule.span R {a : R | a ∈ l} ≤ Submodule.span R {a : R | a ∈ l ++ [b]} :=
      Submodule.span_mono fun a ha => List.mem_append_left [b] ha
    have hne : Submodule.span R {a : R | a ∈ l} ≠ Submodule.span R {a : R | a ∈ l ++ [b]} := by
      intro heq
      have hb_in : b ∈ Submodule.span R {a : R | a ∈ l} := by
        rw [heq]
        exact Submodule.subset_span (List.mem_append_right l (List.mem_singleton_self b))
      obtain ⟨f, hf⟩ := mem_span_list_iff l b hb_in
      let g : Fin (l ++ [b]).length → R := fun i =>
        if h : i.1 < l.length then f ⟨i.1, h⟩ else -1
      have hlen : (l ++ [b]).length = l.length + 1 := by simp
      have hg_sum : ∑ i : Fin (l ++ [b]).length, g i * (l ++ [b])[i] = 0 := by
        let e : Fin (l.length + 1) ≃ Fin (l ++ [b]).length := finCongr hlen.symm
        rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
        have h1 : ∑ i : Fin l.length, g (e i.castSucc) * (l ++ [b])[e i.castSucc] =
            ∑ i : Fin l.length, f i * l[i] := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have hlt : (e i.castSucc).1 < l.length := i.isLt
          have hget : (l ++ [b])[e i.castSucc] = l[i] := by
            simp only [e, finCongr_apply]
            exact List.getElem_append_left i.isLt
          have hgval : g (e i.castSucc) = f i := by
            simp [g, e, i.isLt]
          exact congrArg₂ (· * ·) hgval hget
        have h2 : g (e (Fin.last l.length)) * (l ++ [b])[e (Fin.last l.length)] = -b := by
          have hnlt : ¬ (e (Fin.last l.length)).1 < l.length := by
            simp [e]
          have hget : (l ++ [b])[e (Fin.last l.length)] = b := by
            simp [e]
          have hgval : g (e (Fin.last l.length)) = -1 := by
            simp [g, hnlt]
          rw [hget, hgval, neg_one_mul]
        rw [h1, h2, hf, add_neg_cancel]
      let ilast : Fin (l ++ [b]).length := ⟨l.length, by simp⟩
      have hlast0 := goodChain_direct (l ++ [b]) hl'_good g hg_sum ilast
      have hget_last : (l ++ [b])[ilast] = b := by simp [ilast]
      have hg_last : g ilast = -1 := by simp [g, ilast]
      rw [hget_last, hg_last, neg_one_mul, neg_eq_zero] at hlast0
      exact hb0 hlast0
    exact hmax _ ⟨l ++ [b], hl'_good, rfl⟩ (lt_of_le_of_ne hle hne)
  let c : R := ∑ i : Fin l.length, l[i]
  refine ⟨c, ?_, ?_⟩
  · exact E.sum_mem fun i _ => (hl.1 l[i] (List.getElem_mem i.isLt)).1
  · intro r hrc
    have hsum : ∑ i : Fin l.length, r * l[i] = 0 := by
      simpa only [c, Finset.mul_sum] using hrc
    have hall : ∀ i : Fin l.length, r * l[i] = 0 :=
      goodChain_direct l hl (fun _ => r) hsum
    have hrL : r ∈ L :=
      (Submodule.span_singleton_le_iff_mem r L).mp
        (le_iInf fun i => (Submodule.span_singleton_le_iff_mem r (lAnn l[i])).mpr (hall i))
    rw [hLbot] at hrL
    exact hrL

private lemma exists_essential_disjoint {R : Type} [Ring R] [IsNoetherianRing R]
    (I : Submodule R R) :
    ∃ K : Submodule R R, I ⊓ K = ⊥ ∧ ∀ L : Submodule R R, L ≠ ⊥ → (I ⊔ K) ⊓ L ≠ ⊥ := by
  let S : Set (Submodule R R) := {K : Submodule R R | I ⊓ K = ⊥}
  have hSne : S.Nonempty := ⟨⊥, inf_bot_eq I⟩
  obtain ⟨K, hK, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) S hSne
  refine ⟨K, hK, fun L hL hdisj => ?_⟩
  have hIKL : I ⊓ (K ⊔ L) = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxI, hxKL⟩
    obtain ⟨k, hk, l, hl, rfl⟩ := Submodule.mem_sup.mp hxKL
    have hl_in : l ∈ (I ⊔ K) ⊓ L := by
      refine ⟨?_, hl⟩
      have : l = (k + l) - k := by abel
      rw [this]
      exact (I ⊔ K).sub_mem (Submodule.mem_sup_left hxI) (Submodule.mem_sup_right hk)
    rw [hdisj] at hl_in
    have hl0 : l = 0 := hl_in
    rw [hl0, add_zero] at hxI ⊢
    have hk_in : k ∈ I ⊓ K := ⟨hxI, hk⟩
    rw [hK] at hk_in
    exact hk_in
  have hKlt : K < K ⊔ L := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have hLleK : L ≤ K := by rw [heq]; exact le_sup_right
    have hLbot : L ≤ ⊥ := by
      rw [← hdisj]
      exact le_inf (le_trans hLleK le_sup_right) le_rfl
    exact hL (le_bot_iff.mp hLbot)
  exact hmax (K ⊔ L) hIKL hKlt

end GoldieRegular

section KrullOneArtinian

private lemma right_regular_pow {R : Type} [Ring R] {c : R}
    (hc : ∀ x : R, x * c = 0 → x = 0) :
    ∀ (N : ℕ) (x : R), x * c ^ N = 0 → x = 0
  | 0, x, h => by simpa using h
  | N + 1, x, h => by
    rw [pow_succ, ← mul_assoc] at h
    exact right_regular_pow hc N x (hc (x * c ^ N) h)

private lemma isArtinian_quotient_of_right_regular_krull1 {R : Type} [Ring R]
    (hkrull : HasKrullDevLe 1 (Set.univ : Set (Submodule R R)))
    (E : Submodule R R) {c : R} (hcE : c ∈ E) (hcreg : ∀ x : R, x * c = 0 → x = 0) :
    IsArtinian R (R ⧸ E) := by
  rw [isArtinian_iff]
  let a : ℕ → Submodule R R := fun i => Submodule.span R ({c ^ i} : Set R)
  have ha_anti : ∀ i, a (i + 1) ≤ a i := by
    intro i
    refine Submodule.span_le.mpr ?_
    rintro _ rfl
    rw [pow_succ']
    exact Submodule.smul_mem _ c (Submodule.subset_span rfl)
  obtain ⟨N, hN⟩ := hkrull a (fun _ => Set.mem_univ _) ha_anti
  have hN0 : HasKrullDevLe 0 {x ∈ (Set.univ : Set (Submodule R R)) | a (N + 1) ≤ x ∧ x ≤ a N} :=
    hN N le_rfl
  let mulR : R →ₗ[R] R :=
    { toFun := fun x => x * c ^ N
      map_add' := fun x y => add_mul x y (c ^ N)
      map_smul' := fun r x => by
        simp only [smul_eq_mul, RingHom.id_apply, mul_assoc] }
  have hmulR_inj : Function.Injective mulR := by
    intro x y hxy
    have hsub : (x - y) * c ^ N = 0 := by
      rw [sub_mul]
      exact sub_eq_zero.mpr hxy
    exact sub_eq_zero.mp (right_regular_pow hcreg N (x - y) hsub)
  rw [RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun f => ?_⟩
  let b : ℕ → Submodule R R := fun i => Submodule.comap E.mkQ (f i)
  have hb_strict : ∀ i, b (i + 1) < b i := by
    intro i
    have hlt : f (i + 1) < f i := f.map_rel_iff.mpr (Nat.lt_succ_self i)
    refine lt_of_le_of_ne (Submodule.comap_mono hlt.le) ?_
    intro heq
    have hmap : Submodule.map E.mkQ (b (i + 1)) = Submodule.map E.mkQ (b i) := congrArg _ heq
    rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective E),
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective E)] at hmap
    exact hlt.ne hmap
  let d : ℕ → Submodule R R := fun i => Submodule.map mulR (b i)
  have hd_mem : ∀ i, d i ∈ {x ∈ (Set.univ : Set (Submodule R R)) | a (N + 1) ≤ x ∧ x ≤ a N} := by
    intro i
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ rfl
      refine ⟨c, ?_, ?_⟩
      · change E.mkQ c ∈ f i
        have h0 : E.mkQ c = 0 := (Submodule.Quotient.mk_eq_zero E).mpr hcE
        rw [h0]
        exact (f i).zero_mem
      · change c * c ^ N = c ^ (N + 1)
        rw [pow_succ']
    · rintro y ⟨x, _, rfl⟩
      change x * c ^ N ∈ Submodule.span R ({c ^ N} : Set R)
      exact Submodule.smul_mem _ x (Submodule.subset_span rfl)
  have hd_anti : ∀ i, d (i + 1) ≤ d i := fun i => Submodule.map_mono (hb_strict i).le
  obtain ⟨M, hM⟩ := hN0 d hd_mem hd_anti
  have heq : d (M + 1) = d M := hM M le_rfl
  have hb_eq : b (M + 1) = b M := Submodule.map_injective_of_injective hmulR_inj heq
  exact (hb_strict M).ne hb_eq

private lemma hasProjectiveDimensionLE_of_sup_inf_bot {R : Type} [Ring R]
    (I K : Submodule R R) (hdisj : I ⊓ K = ⊥) (n : ℕ) (hn : 1 ≤ n)
    (hE : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ (I ⊔ K))) n) :
    HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hSE : (ShortComplex.moduleCatMk (I ⊔ K).subtype (I ⊔ K).mkQ (by ext x; simp)).ShortExact :=
    shortExact_submodule R (I ⊔ K)
  have hPR : CategoryTheory.Projective (ModuleCat.of R R) :=
    ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R R)
  have hpdE : HasProjectiveDimensionLE (ModuleCat.of R ↥(I ⊔ K)) m :=
    (hSE.hasProjectiveDimensionLT_X₃_iff m hPR).mp hE
  let eProd : (I × K) ≃ₗ[R] ↥(I ⊔ K) :=
    LinearEquiv.ofBijective
      (LinearMap.coprod (Submodule.inclusion (le_sup_left : I ≤ I ⊔ K))
        (Submodule.inclusion (le_sup_right : K ≤ I ⊔ K)))
      ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h => by
        have hval : (x₁.1 - x₂.1) = (y₂.1 - y₁.1) := by
          have h1 : x₁.1 + y₁.1 = x₂.1 + y₂.1 := congrArg Subtype.val h
          apply eq_of_sub_eq_zero
          calc (x₁.1 - x₂.1) - (y₂.1 - y₁.1)
              = (x₁.1 + y₁.1) - (x₂.1 + y₂.1) := by abel
            _ = 0 := sub_eq_zero.mpr h1
        have hmem : x₁.1 - x₂.1 ∈ I ⊓ K :=
          ⟨I.sub_mem x₁.2 x₂.2, hval ▸ K.sub_mem y₂.2 y₁.2⟩
        rw [hdisj] at hmem
        have hx : x₁ = x₂ := Subtype.ext (sub_eq_zero.mp hmem)
        have hy : y₁ = y₂ := Subtype.ext (sub_eq_zero.mp (hval.symm.trans hmem)).symm
        exact Prod.ext hx hy,
      fun ⟨z, hz⟩ => by
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
        exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩⟩
  let ι : ModuleCat.of R ↥I ⟶ ModuleCat.of R ↥(I ⊔ K) :=
    ModuleCat.ofHom (Submodule.inclusion (le_sup_left : I ≤ I ⊔ K))
  let ρ : ModuleCat.of R ↥(I ⊔ K) ⟶ ModuleCat.of R ↥I :=
    ModuleCat.ofHom ((LinearMap.fst R I K).comp eProd.symm.toLinearMap)
  have hret : ι ≫ ρ = 𝟙 (ModuleCat.of R ↥I) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (eProd.symm (Submodule.inclusion (le_sup_left : I ≤ I ⊔ K) x)).1 = x
    have hι : Submodule.inclusion (le_sup_left : I ≤ I ⊔ K) x = eProd (x, 0) :=
      Subtype.ext (by change x.1 = x.1 + (0 : R); rw [add_zero])
    rw [hι, eProd.symm_apply_apply]
  have : HasProjectiveDimensionLE (ModuleCat.of R ↥(I ⊔ K)) m := hpdE
  have hpdI : HasProjectiveDimensionLE (ModuleCat.of R ↥I) m :=
    hasProjectiveDimensionLE_of_retract ι ρ hret m
  have hSI : (ShortComplex.moduleCatMk I.subtype I.mkQ (by ext x; simp)).ShortExact :=
    shortExact_submodule R I
  exact (hSI.hasProjectiveDimensionLT_X₃_iff m hPR).mpr hpdI

end KrullOneArtinian

theorem h2_proof : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro R _ _ _ n hn hsp hkrull hsimp J
  have hcyc : ∀ I : Submodule R R, HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n := by
    intro I
    obtain ⟨K, hdisj, hess⟩ := exists_essential_disjoint I
    obtain ⟨c, hcE, hcreg⟩ := exists_right_regular_of_essential hsp (I ⊔ K) hess
    have : IsArtinian R (R ⧸ (I ⊔ K)) :=
      isArtinian_quotient_of_right_regular_krull1 hkrull (I ⊔ K) hcE hcreg
    have hfl : IsFiniteLength R (R ⧸ (I ⊔ K)) :=
      isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
    have hpdE : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ (I ⊔ K))) n :=
      hasProjectiveDimensionLE_of_isFiniteLength n hsimp hfl
    exact hasProjectiveDimensionLE_of_sup_inf_bot I K hdisj n hn hpdE
  have hgd : leftGlobalDim R ≤ (n : ℕ∞) := leftGlobalDim_le_of_cyclic n hcyc
  have hidJ : HasInjectiveDimensionLE (OpCharDual.obj (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J))) n :=
    (leftGlobalDim_le_iff_forall_hasInjectiveDimensionLE n).mp hgd
      (OpCharDual.obj (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)))
  have hpdJ : HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) n :=
    OpCharDual.hasProjectiveDimensionLE_of_hasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) n
  exact lt_of_le_of_lt ((projDim_le_iff (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) n).mpr hpdJ)
    (WithTop.coe_lt_top n)

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1.H2 :=
  OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2.h2_proof
