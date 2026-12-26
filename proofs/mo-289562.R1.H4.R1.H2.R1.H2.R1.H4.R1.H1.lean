import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1` (Module-finite over center theorem):
over a left and right Noetherian ring `R` that is finitely generated as a module over its center
`Z := Subring.center R`, if `1 ≤ n` and every simple left `R`-module has projective dimension
at most `n`, then every cyclic right `R`-module `Rᵐᵒᵖ ⧸ J` has projective dimension at most `n`
(hence `< ⊤`).

Proof outline:
1. For any maximal ideal `m : Ideal Z` (`S := m.primeCompl`), form the central localization
   `A := LocalizedModule S R` together with left-module localization `LocL R S` and
   opposite-module localization `LocOp R S`.
2. Show `A` and `Aᵐᵒᵖ` are Noetherian, `mk (z : R) 1 ∈ Ring.jacobson A` for every `z ∈ m`
   (by Nakayama's lemma over the local ring `Localization.AtPrime m`), and hence
   `A ⧸ Ring.jacobson A` is finite-dimensional over the field `Z ⧸ m`, so Artinian and
   therefore semisimple (`IsSemisimpleRing (A ⧸ Ring.jacobson A)`).
3. Show every simple left `A`-module `V` restricts to a simple left `R`-module with
   `LocL R S V ≃ₗ[A] V`; since `LocL R S` is exact and preserves projectives, `pd_A(V) ≤ n`.
4. Apply the semilocal character-dual projectivity engine on `A` to conclude that every
   finitely generated `Aᵐᵒᵖ`-module has projective dimension at most `n`.
5. Descend from all maximal localizations `m` to `Rᵐᵒᵖ` by induction on `d` (syzygy shifting)
   and clearing denominators in an ideal `I : Ideal Z` at `d = 0`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1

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

section SemilocalEngine

private structure CharDual (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] : Type where
  toChar : CharacterModule M

namespace CharDual

variable {R : Type} [Ring R] {M N P : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

private lemma ext {c₁ c₂ : CharDual R M} (h : ∀ m, c₁.toChar m = c₂.toChar m) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := M) h

private instance : AddCommGroup (CharDual R M) where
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

private instance : Module Rᵐᵒᵖ (CharDual R M) where
  smul a c :=
    ⟨{ toFun := fun m => c.toChar (a.unop • m)
       map_zero' := by simp
       map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul c := ext fun m => by
    change c.toChar ((1 : Rᵐᵒᵖ).unop • m) = c.toChar m
    simp
  mul_smul a b c := ext fun m => by
    change c.toChar ((a * b).unop • m) = c.toChar (b.unop • (a.unop • m))
    rw [MulOpposite.unop_mul, mul_smul]
  smul_zero _ := ext fun _ => rfl
  smul_add _ _ _ := ext fun _ => rfl
  add_smul a b c := ext fun m => by
    change c.toChar ((a + b).unop • m) = c.toChar (a.unop • m) + c.toChar (b.unop • m)
    rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul c := ext fun m => by
    change c.toChar ((0 : Rᵐᵒᵖ).unop • m) = 0
    simp

private def map (f : M →ₗ[R] N) : CharDual R N →ₗ[Rᵐᵒᵖ] CharDual R M where
  toFun c := ⟨c.toChar.comp f.toAddMonoidHom⟩
  map_add' _ _ := ext fun _ => rfl
  map_smul' a c := ext fun m => by
    change c.toChar (a.unop • f m) = c.toChar (f (a.unop • m))
    rw [LinearMap.map_smul]

private lemma map_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    map (g.comp f) = (map f).comp (map g) := by
  apply LinearMap.ext
  intro c
  exact ext fun _ => rfl

private lemma map_injective_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Function.Injective (map f) := by
  intro c₁ c₂ h
  refine ext fun n => ?_
  obtain ⟨m, rfl⟩ := hf n
  exact congrArg (fun d : CharDual R M => d.toChar m) h

private lemma map_surjective_of_injective (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Surjective (map f) := by
  intro c
  obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
    f.toAddMonoidHom hf c.toChar
  exact ⟨⟨d⟩, ext fun m => congrArg (fun g : M →+ AddCircle (1 : ℚ) => g m) hd⟩

private lemma map_exact_of_shortExact (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Function.Exact (map g) (map f) := by
  intro c
  constructor
  · intro hfc
    have hvan : ∀ n, g n = 0 → c.toChar n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ := (hex n).mp hn
      exact congrArg (fun d : CharDual R M => d.toChar m) hfc
    let liftFun : P → AddCircle (1 : ℚ) := fun p => c.toChar (Classical.choose (hg p))
    have hlift : ∀ n, liftFun (g n) = c.toChar n := by
      intro n
      have hspec : g (Classical.choose (hg (g n))) = g n := Classical.choose_spec (hg (g n))
      have hsub : g (Classical.choose (hg (g n)) - n) = 0 := by rw [map_sub, hspec, sub_self]
      have h0 := hvan _ hsub
      rw [map_sub, sub_eq_zero] at h0
      exact h0
    let cP : CharDual R P :=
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

private def obj (M : ModuleCat.{0} R) : ModuleCat.{0} Rᵐᵒᵖ :=
  ModuleCat.of Rᵐᵒᵖ (CharDual R M)

private lemma shortExact_dual (S : ShortComplex (ModuleCat.{0} R)) (hS : S.ShortExact) :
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

private structure OpDual (R : Type) [Ring R] (Q : Type) [AddCommGroup Q] [Module Rᵐᵒᵖ Q] : Type where
  toChar : CharacterModule Q

private lemma OpDual.ext {Q : Type} [AddCommGroup Q] [Module Rᵐᵒᵖ Q] {c₁ c₂ : OpDual R Q}
    (h : ∀ q, c₁.toChar q = c₂.toChar q) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := Q) h

private instance {Q : Type} [AddCommGroup Q] [Module Rᵐᵒᵖ Q] : AddCommGroup (OpDual R Q) where
  add c₁ c₂ := ⟨c₁.toChar + c₂.toChar⟩
  zero := ⟨0⟩
  neg c := ⟨-c.toChar⟩
  nsmul n c := ⟨n • c.toChar⟩
  zsmul n c := ⟨n • c.toChar⟩
  add_assoc a b c := OpDual.ext fun q => add_assoc _ _ _
  zero_add a := OpDual.ext fun q => zero_add _
  add_zero a := OpDual.ext fun q => add_zero _
  nsmul_zero a := OpDual.ext fun q => by
    change ((0 : ℕ) • a.toChar) q = (0 : CharacterModule Q) q
    rw [zero_smul]
  nsmul_succ n a := OpDual.ext fun q => by
    change ((n + 1) • a.toChar) q = (n • a.toChar) q + a.toChar q
    rw [add_smul, one_smul]; rfl
  zsmul_zero' a := OpDual.ext fun q => by
    change ((0 : ℤ) • a.toChar) q = (0 : CharacterModule Q) q
    rw [zero_smul]
  zsmul_succ' n a := OpDual.ext fun q => by
    change ((Int.ofNat n.succ) • a.toChar) q = ((Int.ofNat n) • a.toChar) q + a.toChar q
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl
  zsmul_neg' n a := OpDual.ext fun q => by
    change ((Int.negSucc n) • a.toChar) q = -(((Int.ofNat n.succ) • a.toChar) q)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ]; rfl
  neg_add_cancel a := OpDual.ext fun q => neg_add_cancel _
  add_comm a b := OpDual.ext fun q => add_comm _ _

private instance {Q : Type} [AddCommGroup Q] [Module Rᵐᵒᵖ Q] : Module R (OpDual R Q) where
  smul r c :=
    ⟨{ toFun := fun q => c.toChar (MulOpposite.op r • q)
       map_zero' := by simp
       map_add' := fun x y => by rw [smul_add, map_add] }⟩
  one_smul c := OpDual.ext fun q => by
    change c.toChar (MulOpposite.op (1 : R) • q) = c.toChar q
    simp
  mul_smul r₁ r₂ c := OpDual.ext fun q => by
    change c.toChar (MulOpposite.op (r₁ * r₂) • q) =
      c.toChar (MulOpposite.op r₂ • (MulOpposite.op r₁ • q))
    rw [MulOpposite.op_mul, mul_smul]
  smul_zero _ := OpDual.ext fun _ => rfl
  smul_add _ _ _ := OpDual.ext fun _ => rfl
  add_smul r₁ r₂ c := OpDual.ext fun q => by
    change c.toChar (MulOpposite.op (r₁ + r₂) • q) =
      c.toChar (MulOpposite.op r₁ • q) + c.toChar (MulOpposite.op r₂ • q)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul c := OpDual.ext fun q => by
    change c.toChar (MulOpposite.op (0 : R) • q) = 0
    simp

private lemma injective_of_projective (P : ModuleCat.{0} R) [Projective P] :
    Injective (obj P) := by
  have hP : Module.Projective R P := inferInstance
  rw [← Module.injective_iff_injective_object]
  refine ⟨fun {Q₁ Q₂} _ _ _ _ ι hι f => ?_⟩
  let fT : P →ₗ[R] OpDual R Q₁ :=
    { toFun := fun p =>
        ⟨{ toFun := fun q => (f q).toChar p
           map_zero' := by rw [map_zero]; rfl
           map_add' := fun x y => by rw [map_add]; rfl }⟩
      map_add' := fun p₁ p₂ => OpDual.ext fun q => by
        change (f q).toChar (p₁ + p₂) = (f q).toChar p₁ + (f q).toChar p₂
        rw [map_add]
      map_smul' := fun r p => OpDual.ext fun q => by
        change (f q).toChar (r • p) = (f (MulOpposite.op r • q)).toChar p
        rw [LinearMap.map_smul]; rfl }
  let ιDual : OpDual R Q₂ →ₗ[R] OpDual R Q₁ :=
    { toFun := fun c => ⟨c.toChar.comp ι.toAddMonoidHom⟩
      map_add' := fun _ _ => OpDual.ext fun _ => rfl
      map_smul' := fun r c => OpDual.ext fun q => by
        change c.toChar (MulOpposite.op r • ι q) = c.toChar (ι (MulOpposite.op r • q))
        rw [LinearMap.map_smul] }
  have hsurj : Function.Surjective ιDual := by
    intro c
    obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
      ι.toAddMonoidHom hι c.toChar
    exact ⟨⟨d⟩, OpDual.ext fun q => congrArg (fun g : Q₁ →+ AddCircle (1 : ℚ) => g q) hd⟩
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
            map_smul' := fun a q₂ => ext fun p => by
              change (gT p).toChar (a • q₂) = (gT (a.unop • p)).toChar q₂
              have h1 : gT (a.unop • p) = a.unop • gT p := map_smul gT a.unop p
              rw [h1]
              change (gT p).toChar (a • q₂) = (gT p).toChar (MulOpposite.op a.unop • q₂)
              simp }, ?_⟩
  intro q₁
  refine ext fun p => ?_
  have h1 := LinearMap.congr_fun hgT p
  exact congrArg (fun d : OpDual R Q₁ => d.toChar q₁) h1

private lemma hasInjectiveDimensionLE_of_hasProjectiveDimensionLE (M : ModuleCat.{0} R) (n : ℕ)
    [HasProjectiveDimensionLE M n] : HasInjectiveDimensionLE (obj M) n := by
  induction n generalizing M with
  | zero =>
    have hP : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr ‹_›
    have hI : Injective (obj M) := injective_of_projective M
    exact inferInstance
  | succ n ih =>
    let S := M.projectiveShortComplex
    have hS : S.ShortExact := M.shortExact_projectiveShortComplex
    have hK : HasProjectiveDimensionLE S.X₁ n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp ‹_›
    have hIK : HasInjectiveDimensionLE (obj S.X₁) n := ih S.X₁
    have hIP : Injective (obj S.X₂) := injective_of_projective S.X₂
    have hSd := shortExact_dual S hS
    exact (hSd.hasInjectiveDimensionLT_X₃_iff n hIP).mp hIK

end CharDual

private lemma exists_left_inv_of_mem_jacobson {R : Type} [Ring R] {x : R}
    (hx : x ∈ Ring.jacobson R) (r : R) : ∃ u : R, u * (1 - r * x) = 1 := by
  have htop : Submodule.span R ({1 - r * x} : Set R) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal (Submodule.span R ({1 - r * x} : Set R)) hne
    have h1 : 1 - r * x ∈ m := hle (Submodule.subset_span rfl)
    have h2 : r * x ∈ m := m.smul_mem r (Ring.jacobson_le_of_isMaximal m hx)
    have h3 : (1 : R) ∈ m := by
      have : (1 : R) = (1 - r * x) + r * x := by abel
      rw [this]
      exact m.add_mem h1 h2
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m h3 isUnit_one)
  have h1mem : (1 : R) ∈ Submodule.span R ({1 - r * x} : Set R) := by
    rw [htop]; trivial
  obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp h1mem
  exact ⟨u, hu⟩

private lemma mem_jacobson_iff_isUnit {R : Type} [Ring R] (x : R) :
    x ∈ Ring.jacobson R ↔ ∀ r : R, IsUnit (1 - r * x) := by
  constructor
  · intro hx r
    obtain ⟨u, hu⟩ := exists_left_inv_of_mem_jacobson hx r
    have hu_eq : 1 - (-(u * r)) * x = u := by
      have h1 : u - u * (r * x) = 1 := by
        simpa [mul_sub, mul_one, mul_assoc] using hu
      have h2 : u * (r * x) = u - 1 := by
        have := congrArg (fun t => u - t) h1
        simpa [sub_sub_cancel] using this
      rw [neg_mul, sub_neg_eq_add, mul_assoc, h2]
      abel
    obtain ⟨v, hv⟩ := exists_left_inv_of_mem_jacobson hx (-(u * r))
    rw [hu_eq] at hv
    have hv_eq : v = 1 - r * x := by
      calc v = v * 1 := (mul_one v).symm
        _ = v * (u * (1 - r * x)) := by rw [hu]
        _ = (v * u) * (1 - r * x) := (mul_assoc v u _).symm
        _ = 1 * (1 - r * x) := by rw [hv]
        _ = 1 - r * x := one_mul _
    rw [hv_eq] at hv
    exact ⟨⟨1 - r * x, u, hv, hu⟩, rfl⟩
  · intro h
    rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
    intro m hm
    by_contra hxm
    obtain ⟨r, i, hi, hri⟩ := hm.exists_inv hxm
    have hi_eq : i = 1 - r * x := by
      have := congrArg (fun t => t - r * x) hri
      simpa [add_sub_cancel_left] using this
    rw [hi_eq] at hi
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hi (h r))

private lemma isUnit_one_sub_mul_comm {R : Type} [Ring R] (r x : R) :
    IsUnit (1 - r * x) → IsUnit (1 - x * r) := by
  rintro ⟨⟨a, u, hau, hua⟩, ha⟩
  change a = 1 - r * x at ha
  subst ha
  refine ⟨⟨1 - x * r, 1 + x * u * r, ?_, ?_⟩, rfl⟩
  · calc (1 - x * r) * (1 + x * u * r)
        = (1 - x * r) + (1 - x * r) * (x * u * r) := by rw [mul_add, mul_one]
      _ = 1 - x * r + (x * u * r - x * r * (x * u * r)) := by rw [sub_mul, one_mul]
      _ = 1 - x * r + x * ((1 - r * x) * u) * r := by
          simp only [sub_mul, one_mul, mul_sub, mul_assoc]
      _ = 1 - x * r + x * 1 * r := by rw [hau]
      _ = 1 := by rw [mul_one]; abel
  · calc (1 + x * u * r) * (1 - x * r)
        = (1 - x * r) + (x * u * r) * (1 - x * r) := by rw [add_mul, one_mul]
      _ = 1 - x * r + x * (u * (1 - r * x)) * r := by
          simp only [mul_sub, mul_one, sub_mul, mul_assoc]
      _ = 1 - x * r + x * 1 * r := by rw [hua]
      _ = 1 := by rw [mul_one]; abel

private lemma isUnit_op_iff {R : Type} [Ring R] (a : R) :
    IsUnit (MulOpposite.op a) ↔ IsUnit a := by
  constructor
  · rintro ⟨⟨x, y, hxy, hyx⟩, hx⟩
    change x = MulOpposite.op a at hx
    refine ⟨⟨a, y.unop, ?_, ?_⟩, rfl⟩
    · have := congrArg MulOpposite.unop hyx
      simpa [hx] using this
    · have := congrArg MulOpposite.unop hxy
      simpa [hx] using this
  · rintro ⟨⟨x, y, hxy, hyx⟩, hx⟩
    change x = a at hx
    refine ⟨⟨MulOpposite.op a, MulOpposite.op y, ?_, ?_⟩, rfl⟩
    · rw [← MulOpposite.op_mul, ← hx, hyx, MulOpposite.op_one]
    · rw [← MulOpposite.op_mul, ← hx, hxy, MulOpposite.op_one]

private lemma mem_jacobson_op_iff {R : Type} [Ring R] (x : R) :
    MulOpposite.op x ∈ Ring.jacobson Rᵐᵒᵖ ↔ x ∈ Ring.jacobson R := by
  rw [mem_jacobson_iff_isUnit, mem_jacobson_iff_isUnit]
  constructor
  · intro h r
    have hop : IsUnit (1 - MulOpposite.op r * MulOpposite.op x) := h (MulOpposite.op r)
    have h1 : 1 - MulOpposite.op r * MulOpposite.op x = MulOpposite.op (1 - x * r) := by
      simp [MulOpposite.op_sub, MulOpposite.op_mul]
    rw [h1] at hop
    exact isUnit_one_sub_mul_comm x r ((isUnit_op_iff _).mp hop)
  · intro h a
    have h1 : 1 - a * MulOpposite.op x = MulOpposite.op (1 - x * a.unop) := by
      simp [MulOpposite.op_sub, MulOpposite.op_mul]
    rw [h1]
    exact (isUnit_op_iff _).mpr (isUnit_one_sub_mul_comm a.unop x (h a.unop))

private noncomputable def quotientJacobsonOpEquiv (R : Type) [Ring R] :
    (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) ≃+* (R ⧸ Ring.jacobson R)ᵐᵒᵖ := by
  let φ : Rᵐᵒᵖ →+* (R ⧸ Ring.jacobson R)ᵐᵒᵖ :=
    { toFun := fun a => MulOpposite.op (Ideal.Quotient.mk (Ring.jacobson R) a.unop)
      map_one' := by simp
      map_mul' := fun _ _ => by simp [MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun _ _ => by simp [MulOpposite.op_add] }
  have hsurj : Function.Surjective φ := by
    intro y
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective y.unop
    refine ⟨MulOpposite.op r, ?_⟩
    change MulOpposite.op (Ideal.Quotient.mk (Ring.jacobson R) r) = y
    rw [hr, MulOpposite.op_unop]
  have hker : RingHom.ker φ = Ring.jacobson Rᵐᵒᵖ := by
    ext a
    simp only [RingHom.mem_ker]
    change MulOpposite.op (Ideal.Quotient.mk (Ring.jacobson R) a.unop) = 0 ↔
      a ∈ Ring.jacobson Rᵐᵒᵖ
    rw [← MulOpposite.op_zero, MulOpposite.op_inj, Ideal.Quotient.eq_zero_iff_mem]
    have h := mem_jacobson_op_iff a.unop
    simpa [MulOpposite.op_unop] using h.symm
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

private lemma isSemisimpleRing_quotient_jacobson_op (R : Type) [Ring R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) :=
  (quotientJacobsonOpEquiv R).symm.isSemisimpleRing

private lemma isFiniteLength_quotient_jacobson (R : Type) [Ring R] [IsNoetherianRing R]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)] :
    IsFiniteLength R (R ⧸ Ring.jacobson R) := by
  have : IsArtinian (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) := inferInstance
  have hwfQ : WellFoundedLT (Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R)) :=
    ⟨(isArtinian_iff (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R)).mp inferInstance⟩
  let toQ : Submodule R (R ⧸ Ring.jacobson R) →
      Submodule (R ⧸ Ring.jacobson R) (R ⧸ Ring.jacobson R) := fun N =>
    { carrier := N
      add_mem' := N.add_mem
      zero_mem' := N.zero_mem
      smul_mem' := fun q x hx => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        have : Ideal.Quotient.mk (Ring.jacobson R) r • x = r • x := by
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
          rfl
        rw [this]
        exact N.smul_mem r hx }
  have hstrict : StrictMono toQ := by
    intro A B hAB
    refine lt_of_le_of_ne (fun x hx => hAB.le hx) fun heq => hAB.ne ?_
    ext x
    exact SetLike.ext_iff.mp heq x
  have hwfR : WellFoundedLT (Submodule R (R ⧸ Ring.jacobson R)) := hstrict.wellFoundedLT
  have : IsArtinian R (R ⧸ Ring.jacobson R) :=
    (isArtinian_iff R (R ⧸ Ring.jacobson R)).mpr hwfR.wf
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩

private abbrev ModJ (R : Type) [Ring R] (X : Type) [AddCommGroup X] [Module Rᵐᵒᵖ X] : Type :=
  X ⧸ (Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ X))

private lemma smul_mem_jacobson_top {R : Type} [Ring R] {X : Type} [AddCommGroup X]
    [Module Rᵐᵒᵖ X] {a : Rᵐᵒᵖ} (ha : a ∈ Ring.jacobson Rᵐᵒᵖ) (x : X) :
    a • x ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ X) :=
  Submodule.smul_mem_smul ha Submodule.mem_top

private def modJModuleQuot (R : Type) [Ring R] (X : Type) [AddCommGroup X] [Module Rᵐᵒᵖ X] :
    Module (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) (ModJ R X) := by
  let Jop := Ring.jacobson Rᵐᵒᵖ
  let S : Submodule Rᵐᵒᵖ X := Jop • (⊤ : Submodule Rᵐᵒᵖ X)
  let smulFun : (Rᵐᵒᵖ ⧸ Jop) → (X ⧸ S) → (X ⧸ S) :=
    Quotient.lift₂ (fun a x => Submodule.Quotient.mk (a • x)) (by
      intro a₁ x₁ a₂ x₂ ha hx
      change Submodule.Quotient.mk (a₁ • x₁) = Submodule.Quotient.mk (a₂ • x₂)
      rw [Submodule.Quotient.eq]
      have ha' : a₁ - a₂ ∈ Jop := by
        have := (Submodule.Quotient.eq Jop).mp (Quotient.sound ha)
        simpa using this
      have hx' : x₁ - x₂ ∈ S := by
        have := (Submodule.Quotient.eq S).mp (Quotient.sound hx)
        simpa using this
      have hdecomp : a₁ • x₁ - a₂ • x₂ = (a₁ - a₂) • x₁ + a₂ • (x₁ - x₂) := by
        rw [sub_smul, smul_sub]; abel
      rw [hdecomp]
      exact S.add_mem (smul_mem_jacobson_top ha' x₁) (S.smul_mem a₂ hx'))
  refine
    { smul := smulFun
      one_smul := fun y => Quotient.inductionOn y fun x => by
        change Submodule.Quotient.mk ((1 : Rᵐᵒᵖ) • x) = Submodule.Quotient.mk x
        rw [one_smul]
      mul_smul := fun q₁ q₂ y => Quotient.inductionOn₃ q₁ q₂ y fun a b x => by
        change Submodule.Quotient.mk ((a * b) • x) = Submodule.Quotient.mk (a • (b • x))
        rw [mul_smul]
      smul_zero := fun q => Quotient.inductionOn q fun a => by
        change Submodule.Quotient.mk (a • (0 : X)) = Submodule.Quotient.mk 0
        rw [smul_zero]
      smul_add := fun q y₁ y₂ => Quotient.inductionOn₃ q y₁ y₂ fun a x₁ x₂ => by
        change Submodule.Quotient.mk (a • (x₁ + x₂)) =
          Submodule.Quotient.mk (a • x₁) + Submodule.Quotient.mk (a • x₂)
        rw [smul_add]; rfl
      add_smul := fun q₁ q₂ y => Quotient.inductionOn₃ q₁ q₂ y fun a b x => by
        change Submodule.Quotient.mk ((a + b) • x) =
          Submodule.Quotient.mk (a • x) + Submodule.Quotient.mk (b • x)
        rw [add_smul]; rfl
      zero_smul := fun y => Quotient.inductionOn y fun x => by
        change Submodule.Quotient.mk ((0 : Rᵐᵒᵖ) • x) = Submodule.Quotient.mk 0
        rw [zero_smul] }

private lemma modJModuleQuot_mk_smul {R : Type} [Ring R] {X : Type} [AddCommGroup X]
    [Module Rᵐᵒᵖ X] (a : Rᵐᵒᵖ) (y : ModJ R X) :
    letI := modJModuleQuot R X
    Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) a • y = a • y :=
  Quotient.inductionOn y fun _ => rfl

private def toCharModJ {R : Type} [Ring R] {X : Type} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (f : X →ₗ[Rᵐᵒᵖ] CharDual R (R ⧸ Ring.jacobson R)) :
    CharacterModule (ModJ R X) := by
  let J := Ring.jacobson R
  let Jop := Ring.jacobson Rᵐᵒᵖ
  let S : Submodule Rᵐᵒᵖ X := Jop • (⊤ : Submodule Rᵐᵒᵖ X)
  let g : X →+ AddCircle (1 : ℚ) :=
    { toFun := fun x => (f x).toChar (Ideal.Quotient.mk J 1)
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun _ _ => by rw [map_add]; rfl }
  refine QuotientAddGroup.lift S.toAddSubgroup g ?_
  intro x hx
  change (f x).toChar (Ideal.Quotient.mk J 1) = 0
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y _
    have hsmul : (f (a • y)).toChar (Ideal.Quotient.mk J 1) =
        (f y).toChar (a.unop • Ideal.Quotient.mk J 1) := by
      rw [LinearMap.map_smul]; rfl
    rw [hsmul]
    have hmem : a.unop ∈ J := by
      have h := mem_jacobson_op_iff a.unop
      rw [MulOpposite.op_unop] at h
      exact h.mp ha
    have h0 : a.unop • Ideal.Quotient.mk J (1 : R) = 0 := by
      change Ideal.Quotient.mk J (a.unop * 1) = 0
      rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
      exact hmem
    rw [h0, map_zero]
  · intro y₁ y₂ hy₁ hy₂
    rw [map_add]
    change (f y₁).toChar (Ideal.Quotient.mk J 1) + (f y₂).toChar (Ideal.Quotient.mk J 1) = 0
    rw [hy₁, hy₂, add_zero]

private def ofCharModJ {R : Type} [Ring R] {X : Type} [AddCommGroup X] [Module Rᵐᵒᵖ X]
    (χ : CharacterModule (ModJ R X)) :
    X →ₗ[Rᵐᵒᵖ] CharDual R (R ⧸ Ring.jacobson R) where
  toFun x :=
    let J := Ring.jacobson R
    let g : R →+ AddCircle (1 : ℚ) :=
      { toFun := fun r => χ (Submodule.Quotient.mk (MulOpposite.op r • x))
        map_zero' := by simp
        map_add' := fun r₁ r₂ => by
          rw [MulOpposite.op_add, add_smul, Submodule.Quotient.mk_add, map_add] }
    ⟨QuotientAddGroup.lift J.toAddSubgroup g (by
      intro r hr
      change χ (Submodule.Quotient.mk (MulOpposite.op r • x)) = 0
      have hmem : MulOpposite.op r • x ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ X) :=
        smul_mem_jacobson_top ((mem_jacobson_op_iff r).mpr hr) x
      have h0 : (Submodule.Quotient.mk (MulOpposite.op r • x) : ModJ R X) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [h0, map_zero])⟩
  map_add' x₁ x₂ := CharDual.ext fun q => Quotient.inductionOn q fun r => by
    change χ (Submodule.Quotient.mk (MulOpposite.op r • (x₁ + x₂))) =
      χ (Submodule.Quotient.mk (MulOpposite.op r • x₁)) +
      χ (Submodule.Quotient.mk (MulOpposite.op r • x₂))
    rw [smul_add, Submodule.Quotient.mk_add, map_add]
  map_smul' a x := CharDual.ext fun q => Quotient.inductionOn q fun r => by
    change χ (Submodule.Quotient.mk (MulOpposite.op r • (a • x))) =
      χ (Submodule.Quotient.mk (MulOpposite.op (a.unop * r) • x))
    rw [MulOpposite.op_mul, MulOpposite.op_unop, mul_smul]

private lemma toCharModJ_ofCharModJ {R : Type} [Ring R] {X : Type} [AddCommGroup X]
    [Module Rᵐᵒᵖ X] (χ : CharacterModule (ModJ R X)) (y : ModJ R X) :
    toCharModJ (ofCharModJ χ) y = χ y :=
  Quotient.inductionOn y fun x => by
    change χ (Submodule.Quotient.mk (MulOpposite.op (1 : R) • x)) = χ (Submodule.Quotient.mk x)
    simp

private def mapModJ {R : Type} [Ring R] {L F : Type} [AddCommGroup L] [Module Rᵐᵒᵖ L]
    [AddCommGroup F] [Module Rᵐᵒᵖ F] (ι : L →ₗ[Rᵐᵒᵖ] F) :
    letI := modJModuleQuot R L
    letI := modJModuleQuot R F
    ModJ R L →ₗ[Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ] ModJ R F := by
  letI := modJModuleQuot R L
  letI := modJModuleQuot R F
  let S_L : Submodule Rᵐᵒᵖ L := Ring.jacobson Rᵐᵒᵖ • ⊤
  let S_F : Submodule Rᵐᵒᵖ F := Ring.jacobson Rᵐᵒᵖ • ⊤
  let base : ModJ R L →ₗ[Rᵐᵒᵖ] ModJ R F :=
    Submodule.mapQ S_L S_F ι (by
      intro x hx
      refine Submodule.smul_induction_on hx ?_ ?_
      · intro a ha y _
        change ι (a • y) ∈ S_F
        rw [LinearMap.map_smul]
        exact smul_mem_jacobson_top ha (ι y)
      · intro y₁ y₂ hy₁ hy₂
        exact (Submodule.comap ι S_F).add_mem hy₁ hy₂)
  exact
    { toFun := base
      map_add' := base.map_add
      map_smul' := fun q y => Quotient.inductionOn q fun a => by
        change base (Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) a • y) =
          Ideal.Quotient.mk (Ring.jacobson Rᵐᵒᵖ) a • base y
        rw [modJModuleQuot_mk_smul, modJModuleQuot_mk_smul, base.map_smul] }

private lemma toCharModJ_comp {R : Type} [Ring R] {L F : Type} [AddCommGroup L] [Module Rᵐᵒᵖ L]
    [AddCommGroup F] [Module Rᵐᵒᵖ F] (ι : L →ₗ[Rᵐᵒᵖ] F)
    (g : F →ₗ[Rᵐᵒᵖ] CharDual R (R ⧸ Ring.jacobson R)) (y : ModJ R L) :
    toCharModJ (g.comp ι) y = toCharModJ g (mapModJ ι y) :=
  Quotient.inductionOn y fun _ => rfl

private lemma oransky_injective_of_surjective {A L : Type} [Ring A] [AddCommGroup L]
    [Module A L] [IsNoetherian A L] (g : L →ₗ[A] L) (hg : Function.Surjective g) :
    Function.Injective g := by
  have hwf : WellFoundedGT (Submodule A L) := (isNoetherian_iff' (R := A) (M := L)).mp inferInstance
  let seq : ℕ → Submodule A L := fun k => LinearMap.ker (g ^ k)
  have hmono : Monotone seq := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    intro x hx
    change (g ^ (i + d)) x = 0
    rw [add_comm, pow_add, Module.End.mul_apply, hx, map_zero]
  obtain ⟨N, hN⟩ := WellFoundedGT.monotone_chain_condition ⟨seq, hmono⟩
  have hker_eq : LinearMap.ker (g ^ (N + 1)) = LinearMap.ker (g ^ N) :=
    (hN (N + 1) (Nat.le_succ N)).symm
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hpow_surj : Function.Surjective (g ^ N) := by
    have : ∀ k : ℕ, Function.Surjective (g ^ k) := by
      intro k
      induction k with
      | zero => exact Function.surjective_id
      | succ k ih =>
        rw [pow_succ']
        exact hg.comp ih
    exact this N
  obtain ⟨y, hy⟩ := hpow_surj x
  have hy_mem : y ∈ LinearMap.ker (g ^ (N + 1)) := by
    change (g ^ (N + 1)) y = 0
    rw [pow_succ', Module.End.mul_apply, hy]
    exact hx
  rw [hker_eq] at hy_mem
  rw [← hy]
  exact hy_mem

private lemma projective_of_ext1_charDual_jacobson {R : Type} [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M]
    (hExt1 : letI : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
      Subsingleton (Ext.{0} M (CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))) 1)) :
    CategoryTheory.Projective M := by
  let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
  let Y : ModuleCat.{0} Rᵐᵒᵖ := CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
  let L := LinearMap.ker f
  let F := Fin m → Rᵐᵒᵖ
  let ι : L →ₗ[Rᵐᵒᵖ] F := L.subtype
  let S := f.shortComplexKer
  have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
  have hsurj_hom : ∀ φ : L →ₗ[Rᵐᵒᵖ] CharDual R (R ⧸ Ring.jacobson R),
      ∃ ψ : F →ₗ[Rᵐᵒᵖ] CharDual R (R ⧸ Ring.jacobson R), ψ.comp ι = φ := by
    intro φ
    let φM : S.X₁ ⟶ Y := ModuleCat.ofHom φ
    let x₁ : Ext.{0} S.X₁ Y 0 := Ext.mk₀ φM
    have hx₁ : hS.extClass.comp x₁ (add_zero 1) = 0 := Subsingleton.elim _ 0
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS Y x₁ (add_zero 1) hx₁
    let ψM : S.X₂ ⟶ Y := Ext.homEquiv₀ x₂
    refine ⟨ψM.hom, ?_⟩
    have hcomp : S.f ≫ ψM = φM := by
      apply Ext.homEquiv₀.symm.injective
      have h1 : Ext.homEquiv₀.symm (S.f ≫ ψM) =
          (Ext.mk₀ S.f).comp (Ext.mk₀ ψM) (zero_add 0) := by
        rw [Ext.mk₀_comp_mk₀]; rfl
      rw [h1, Ext.mk₀_homEquiv₀_apply, hx₂]
      rfl
    exact ModuleCat.hom_ext_iff.mp hcomp
  let _ : Module (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) (ModJ R L) := modJModuleQuot R L
  let _ : Module (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) (ModJ R F) := modJModuleQuot R F
  have hbar_inj : Function.Injective (mapModJ ι) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    by_contra hyne
    obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hyne
    obtain ⟨ψ, hψ⟩ := hsurj_hom (ofCharModJ χ)
    have h0 : χ y = 0 := by
      calc χ y = toCharModJ (ofCharModJ χ) y := (toCharModJ_ofCharModJ χ y).symm
        _ = toCharModJ (ψ.comp ι) y := by rw [hψ]
        _ = toCharModJ ψ (mapModJ ι y) := toCharModJ_comp ι ψ y
        _ = toCharModJ ψ 0 := by rw [hy]
        _ = 0 := map_zero _
    exact hχ h0
  have : IsSemisimpleRing (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) := isSemisimpleRing_quotient_jacobson_op R
  have : IsSemisimpleModule (Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ) (ModJ R F) := inferInstance
  obtain ⟨C, hC⟩ := exists_isCompl (LinearMap.range (mapModJ ι))
  let rbar : ModJ R F →ₗ[Rᵐᵒᵖ ⧸ Ring.jacobson Rᵐᵒᵖ] ModJ R L :=
    LinearMap.linearProjOfIsCompl C (mapModJ ι) hbar_inj hC
  have hrbar_left : ∀ y : ModJ R L, rbar (mapModJ ι y) = y :=
    LinearMap.linearProjOfIsCompl_apply_left C (mapModJ ι) hbar_inj hC
  have hpick : ∀ j : Fin m, ∃ l : L,
      (Submodule.Quotient.mk l : ModJ R L) = rbar (Submodule.Quotient.mk (Pi.single j (1 : Rᵐᵒᵖ))) := by
    intro j
    exact Submodule.Quotient.mk_surjective _ _
  choose lvec hlvec using hpick
  let s : F →ₗ[Rᵐᵒᵖ] L :=
    { toFun := fun v => ∑ j : Fin m, v j • lvec j
      map_add' := fun v w => by
        change (∑ j : Fin m, (v j + w j) • lvec j) =
          (∑ j : Fin m, v j • lvec j) + (∑ j : Fin m, w j • lvec j)
        simp only [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a v => by
        simp only [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change (a * v j) • lvec j = a • (v j • lvec j)
        rw [mul_smul] }
  let qL : L →ₗ[Rᵐᵒᵖ] ModJ R L := (Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ L)).mkQ
  let qF : F →ₗ[Rᵐᵒᵖ] ModJ R F := (Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ F)).mkQ
  have hs_mod : ∀ v : F, qL (s v) = rbar (qF v) := by
    intro v
    have hv : v = ∑ j : Fin m, v j • Pi.single j (1 : Rᵐᵒᵖ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have hsmul_rbar : ∀ (a : Rᵐᵒᵖ) (z : ModJ R F), rbar (a • z) = a • rbar z := by
      intro a z
      rw [← modJModuleQuot_mk_smul a z, rbar.map_smul, modJModuleQuot_mk_smul]
    calc qL (s v)
        = ∑ j : Fin m, v j • qL (lvec j) := by
            change qL (∑ j : Fin m, v j • lvec j) = _
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => qL.map_smul (v j) (lvec j)
      _ = ∑ j : Fin m, v j • rbar (qF (Pi.single j (1 : Rᵐᵒᵖ))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [show qL (lvec j) = rbar (qF (Pi.single j (1 : Rᵐᵒᵖ))) from hlvec j]
      _ = ∑ j : Fin m, rbar (v j • qF (Pi.single j (1 : Rᵐᵒᵖ))) := by
            refine Finset.sum_congr rfl fun j _ => (hsmul_rbar _ _).symm
      _ = rbar (∑ j : Fin m, qF (v j • Pi.single j (1 : Rᵐᵒᵖ))) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => congrArg rbar (qF.map_smul _ _).symm
      _ = rbar (qF v) := by
            congr 1
            rw [← map_sum, ← hv]
  let g : L →ₗ[Rᵐᵒᵖ] L := s.comp ι
  have hg_mod : ∀ x : L, x - g x ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ L) := by
    intro x
    rw [← Submodule.Quotient.eq]
    change qL x = qL (s (ι x))
    rw [hs_mod (ι x)]
    exact (hrbar_left (qL x)).symm
  have hg_surj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top]
    let Q := L ⧸ LinearMap.range g
    have hQfg : (⊤ : Submodule Rᵐᵒᵖ Q).FG := Module.Finite.fg_top
    have hQle : (⊤ : Submodule Rᵐᵒᵖ Q) ≤ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ Q) := by
      intro q _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      have hmem : x - g x ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ L) := hg_mod x
      have hmap : Submodule.map (LinearMap.range g).mkQ (Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ L)) ≤
          Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ Q) := by
        rintro _ ⟨y, hy, rfl⟩
        refine Submodule.smul_induction_on hy ?_ ?_
        · intro a ha z _
          rw [map_smul]
          exact Submodule.smul_mem_smul ha Submodule.mem_top
        · intro z₁ z₂ hz₁ hz₂
          rw [map_add]
          exact Submodule.add_mem _ hz₁ hz₂
      have hsub_eq : (LinearMap.range g).mkQ (x - g x) = (LinearMap.range g).mkQ x := by
        rw [map_sub]
        have hg0 : (LinearMap.range g).mkQ (g x) = 0 :=
          (Submodule.Quotient.mk_eq_zero (LinearMap.range g)).mpr (LinearMap.mem_range_self g x)
        rw [hg0, sub_zero]
      change (LinearMap.range g).mkQ x ∈ Ring.jacobson Rᵐᵒᵖ • (⊤ : Submodule Rᵐᵒᵖ Q)
      rw [← hsub_eq]
      exact hmap ⟨x - g x, hmem, rfl⟩
    have hQbot : (⊤ : Submodule Rᵐᵒᵖ Q) = ⊥ := hQfg.eq_bot_of_le_jacobson_smul hQle
    ext x
    simp only [Submodule.mem_top, iff_true]
    have h0 : (LinearMap.range g).mkQ x = 0 := by
      have : (LinearMap.range g).mkQ x ∈ (⊥ : Submodule Rᵐᵒᵖ Q) := by
        rw [← hQbot]; trivial
      exact this
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have hg_inj : Function.Injective g := oransky_injective_of_surjective g hg_surj
  let e : L ≃ₗ[Rᵐᵒᵖ] L := LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩
  let ret : F →ₗ[Rᵐᵒᵖ] L := e.symm.toLinearMap.comp s
  have hret : ∀ x : L, ret (ι x) = x := fun x => e.symm_apply_apply x
  let p : F →ₗ[Rᵐᵒᵖ] F := LinearMap.id - ι.comp ret
  have hp_ker : L ≤ LinearMap.ker p := by
    intro v hv
    change v - ι (ret v) = 0
    have h1 : ret v = ⟨v, hv⟩ := hret ⟨v, hv⟩
    rw [h1]
    exact sub_self v
  let σ : M →ₗ[Rᵐᵒᵖ] F :=
    (L.liftQ p hp_ker).comp (LinearMap.quotKerEquivOfSurjective f hf).symm.toLinearMap
  have hsec : f.comp σ = LinearMap.id := by
    ext y
    obtain ⟨v, rfl⟩ := hf y
    have h1 : (LinearMap.quotKerEquivOfSurjective f hf).symm (f v) = Submodule.Quotient.mk v := by
      apply (LinearMap.quotKerEquivOfSurjective f hf).injective
      simp [LinearMap.quotKerEquivOfSurjective]
    change f (L.liftQ p hp_ker ((LinearMap.quotKerEquivOfSurjective f hf).symm (f v))) = f v
    rw [h1, Submodule.liftQ_apply]
    change f (v - (ret v).1) = f v
    rw [map_sub, (ret v).2, sub_zero]
  have hModProj : Module.Projective Rᵐᵒᵖ M := Module.Projective.of_split σ f hsec
  exact ModuleCat.projective_of_categoryTheory_projective M

private lemma hasProjectiveDimensionLE_of_ext_charDual_jacobson {R : Type} [Ring R]
    [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]
    [IsSemisimpleRing (R ⧸ Ring.jacobson R)]
    (n : ℕ) (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M]
    (hExt : ∀ k : ℕ, n < k →
      letI : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
      Subsingleton (Ext.{0} M (CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))) k)) :
    HasProjectiveDimensionLE M n := by
  induction n generalizing M with
  | zero =>
    have hP : CategoryTheory.Projective M :=
      projective_of_ext1_charDual_jacobson M (hExt 1 Nat.zero_lt_one)
    exact (projective_iff_hasProjectiveDimensionLE_zero M).mp hP
  | succ n ih =>
    let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have hKfin : Module.Finite Rᵐᵒᵖ S.X₁ := inferInstance
    have hP2 : CategoryTheory.Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective S.X₂
    have hKExt : ∀ k : ℕ, n < k →
        Subsingleton (Ext.{0} S.X₁ (CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))) k) := by
      intro k hk
      cases k with
      | zero => omega
      | succ k₀ =>
        refine subsingleton_of_forall_eq 0 fun x => ?_
        have hsub3 : Subsingleton
            (Ext.{0} S.X₃ (CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))) (k₀ + 2)) :=
          hExt (k₀ + 2) (Nat.succ_lt_succ hk)
        obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS
          (CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))) x (add_comm 1 (k₀ + 1))
          (Subsingleton.elim _ _)
        have hx₂0 : x₂ = 0 := Ext.eq_zero_of_projective x₂
        rw [← hx₂, hx₂0, Ext.comp_zero]
    have hKpd : HasProjectiveDimensionLE S.X₁ n := ih S.X₁ hKExt
    exact (hS.hasProjectiveDimensionLT_X₃_iff n hP2).mpr hKpd

private lemma semilocal_op_hasProjectiveDimensionLE {A : Type} [Ring A]
    [IsNoetherianRing A] [IsNoetherianRing Aᵐᵒᵖ]
    [IsSemisimpleRing (A ⧸ Ring.jacobson A)] (n : ℕ)
    (hsimp : ∀ (S : Type) [AddCommGroup S] [Module A S] [IsSimpleModule A S],
      projDim A (ModuleCat.of A S) ≤ (n : ℕ∞))
    (M : ModuleCat.{0} Aᵐᵒᵖ) [Module.Finite Aᵐᵒᵖ M] :
    HasProjectiveDimensionLE M n := by
  have hfl : IsFiniteLength A (A ⧸ Ring.jacobson A) := isFiniteLength_quotient_jacobson A
  have hpdJ : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ Ring.jacobson A)) n :=
    hasProjectiveDimensionLE_of_isFiniteLength n hsimp hfl
  have hidJ : HasInjectiveDimensionLE (CharDual.obj (ModuleCat.of A (A ⧸ Ring.jacobson A))) n :=
    CharDual.hasInjectiveDimensionLE_of_hasProjectiveDimensionLE (ModuleCat.of A (A ⧸ Ring.jacobson A)) n
  refine hasProjectiveDimensionLE_of_ext_charDual_jacobson n M fun k hk => ?_
  let _ : HasExt.{0} (ModuleCat.{0} Aᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Aᵐᵒᵖ)
  exact HasInjectiveDimensionLT.subsingleton _ (n + 1) k hk M

end SemilocalEngine

section CentralLocalization

private structure CenterMod (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] : Type where
  val : M

namespace CenterMod

variable {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]

private lemma ext {x y : CenterMod R M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : AddCommGroup (CenterMod R M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul_zero a := ext (zero_smul ℕ a.val)
  nsmul_succ n a := ext (by change (n + 1) • a.val = n • a.val + a.val; rw [succ_nsmul])
  zsmul_zero' a := ext (zero_smul ℤ a.val)
  zsmul_succ' n a := ext (by
    change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl)
  zsmul_neg' n a := ext (by
    change (Int.negSucc n) • a.val = -((Int.ofNat n.succ) • a.val)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ])
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)

private instance : Module (Subring.center R) (CenterMod R M) where
  smul z x := ⟨(z : R) • x.val⟩
  one_smul x := ext (one_smul R x.val)
  mul_smul z₁ z₂ x := ext (mul_smul (z₁ : R) (z₂ : R) x.val)
  smul_zero z := ext (smul_zero (z : R))
  smul_add z x y := ext (smul_add (z : R) x.val y.val)
  add_smul z₁ z₂ x := ext (add_smul (z₁ : R) (z₂ : R) x.val)
  zero_smul x := ext (zero_smul R x.val)

end CenterMod

private abbrev LocL (R : Type) [Ring R] (S : Submonoid (Subring.center R))
    (M : Type) [AddCommGroup M] [Module R M] : Type :=
  LocalizedModule S (CenterMod R M)

private lemma loc_mk_one {R : Type} [Ring R] (S : Submonoid (Subring.center R)) :
    (LocalizedModule.mk (1 : R) (1 : S) : LocalizedModule S R) = 1 :=
  OreLocalization.one_def.symm

private lemma center_smul_comm {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (z : Subring.center R) (r : R) (m : M) :
    (z : R) • (r • m) = r • ((z : R) • m) := by
  rw [← mul_smul, ← mul_smul, Subring.mem_center_iff.mp z.2 r]

private def locLSmulAux {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M : Type} [AddCommGroup M] [Module R M]
    (a : LocalizedModule S R) (x : LocL R S M) : LocL R S M :=
  LocalizedModule.liftOn a
    (fun p => LocalizedModule.liftOn x
      (fun q => LocalizedModule.mk (⟨p.1 • q.1.val⟩ : CenterMod R M) (p.2 * q.2)) (by
      rintro ⟨⟨m₁⟩, t₁⟩ ⟨⟨m₂⟩, t₂⟩ ⟨u, hu⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨u, CenterMod.ext ?_⟩
      have hm : (u : Subring.center R).1 • ((t₂ : Subring.center R).1 • m₁) =
          (u : Subring.center R).1 • ((t₁ : Subring.center R).1 • m₂) := congrArg CenterMod.val hu
      change (u : Subring.center R).1 • (((p.2 * t₂ : S) : Subring.center R).1 • (p.1 • m₁)) =
        (u : Subring.center R).1 • (((p.2 * t₁ : S) : Subring.center R).1 • (p.1 • m₂))
      simp only [Submonoid.coe_mul, Subring.coe_mul, mul_smul]
      rw [center_smul_comm t₂ p.1 m₁, center_smul_comm p.2 p.1, center_smul_comm u p.1,
        center_smul_comm t₁ p.1 m₂, center_smul_comm p.2 p.1, center_smul_comm u p.1]
      congr 1
      have hswap : ∀ y : M, u.1.1 • (p.2.1.1 • y) = p.2.1.1 • (u.1.1 • y) := fun y => by
        rw [← mul_smul, Subring.mem_center_iff.mp p.2.1.2 u.1.1, mul_smul]
      rw [hswap, hswap, hm]))
    (by
      rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ ⟨u, hu⟩
      induction x using LocalizedModule.induction_on with
      | h m t =>
        rw [LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk, LocalizedModule.mk_eq]
        refine ⟨u, CenterMod.ext ?_⟩
        have hr : (u : Subring.center R).1 * ((s₂ : Subring.center R).1 * r₁) =
            (u : Subring.center R).1 * ((s₁ : Subring.center R).1 * r₂) := hu
        change (u : Subring.center R).1 • (((s₂ * t : S) : Subring.center R).1 • (r₁ • m.val)) =
          (u : Subring.center R).1 • (((s₁ * t : S) : Subring.center R).1 • (r₂ • m.val))
        simp only [Submonoid.coe_mul, Subring.coe_mul, mul_smul]
        rw [center_smul_comm t.1 r₁ m.val, center_smul_comm t.1 r₂ m.val]
        have hstep : ∀ (s : S) (r : R),
            u.1.1 • (s.1.1 • (r • (t.1.1 • m.val))) =
              (u.1.1 * (s.1.1 * r)) • (t.1.1 • m.val) := by
          intro s r
          rw [← mul_smul, ← mul_smul, mul_assoc]
        rw [hstep s₂ r₁, hstep s₁ r₂, hr])

private lemma locLSmulAux_mk {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M : Type} [AddCommGroup M] [Module R M] (r : R) (s₁ : S) (m : CenterMod R M) (s₂ : S) :
    locLSmulAux S (LocalizedModule.mk r s₁) (LocalizedModule.mk m s₂) =
      LocalizedModule.mk (⟨r • m.val⟩ : CenterMod R M) (s₁ * s₂) := by
  simp only [locLSmulAux, LocalizedModule.liftOn_mk]

private instance instModuleLocL {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    (M : Type) [AddCommGroup M] [Module R M] :
    Module (LocalizedModule S R) (LocL R S M) where
  smul := locLSmulAux S
  one_smul x := by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      change locLSmulAux S 1 (LocalizedModule.mk m s) = LocalizedModule.mk m s
      rw [← loc_mk_one S, locLSmulAux_mk, one_mul]
      congr 1; exact CenterMod.ext (one_smul R m.val)
  mul_smul a b x := by
    induction a using LocalizedModule.induction_on with
    | h r₁ s₁ =>
      induction b using LocalizedModule.induction_on with
      | h r₂ s₂ =>
        induction x using LocalizedModule.induction_on with
        | h m s₃ =>
          change locLSmulAux S (LocalizedModule.mk r₁ s₁ * LocalizedModule.mk r₂ s₂)
            (LocalizedModule.mk m s₃) =
            locLSmulAux S (LocalizedModule.mk r₁ s₁)
              (locLSmulAux S (LocalizedModule.mk r₂ s₂) (LocalizedModule.mk m s₃))
          rw [LocalizedModule.mk_mul_mk, locLSmulAux_mk, locLSmulAux_mk, locLSmulAux_mk,
            mul_smul, mul_assoc]
  smul_zero a := by
    induction a using LocalizedModule.induction_on with
    | h r s =>
      change locLSmulAux S (LocalizedModule.mk r s) 0 = 0
      rw [← LocalizedModule.zero_mk (1 : S), locLSmulAux_mk]
      have h0 : (⟨r • (0 : CenterMod R M).val⟩ : CenterMod R M) = 0 :=
        CenterMod.ext (by change r • (0 : M) = 0; exact smul_zero r)
      rw [h0, LocalizedModule.zero_mk, LocalizedModule.zero_mk]
  smul_add a x y := by
    induction a using LocalizedModule.induction_on with
    | h r s =>
      induction x, y using LocalizedModule.induction_on₂ with
      | h m₁ m₂ t₁ t₂ =>
        change locLSmulAux S (LocalizedModule.mk r s)
          (LocalizedModule.mk m₁ t₁ + LocalizedModule.mk m₂ t₂) =
          locLSmulAux S (LocalizedModule.mk r s) (LocalizedModule.mk m₁ t₁) +
          locLSmulAux S (LocalizedModule.mk r s) (LocalizedModule.mk m₂ t₂)
        rw [LocalizedModule.mk_add_mk, locLSmulAux_mk, locLSmulAux_mk, locLSmulAux_mk,
          LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        refine ⟨1, CenterMod.ext ?_⟩
        change (1 : Subring.center R).1 • ((s * t₁ * (s * t₂) : S).1.1 • (r • (t₂.1.1 • m₁.val + t₁.1.1 • m₂.val))) =
          (1 : Subring.center R).1 • ((s * (t₁ * t₂) : S).1.1 • ((s * t₂ : S).1.1 • (r • m₁.val) +
            (s * t₁ : S).1.1 • (r • m₂.val)))
        simp only [OneMemClass.coe_one, one_smul, smul_add]
        rw [← center_smul_comm t₂.1 r m₁.val, ← center_smul_comm t₁.1 r m₂.val]
        simp only [← mul_smul]
        congr 1
        · congr 1
          simp only [← mul_assoc]
          congr 1
          simp only [Submonoid.coe_mul, Subring.coe_mul, ← mul_assoc]
          have h : (s.1 * t₁.1 * (s.1 * t₂.1) * t₂.1 : Subring.center R) =
              s.1 * (t₁.1 * t₂.1) * (s.1 * t₂.1) := by ring
          simpa only [Subring.coe_mul, ← mul_assoc] using congrArg Subtype.val h
        · congr 1
          simp only [← mul_assoc]
          congr 1
          simp only [Submonoid.coe_mul, Subring.coe_mul, ← mul_assoc]
          have h : (s.1 * t₁.1 * (s.1 * t₂.1) * t₁.1 : Subring.center R) =
              s.1 * (t₁.1 * t₂.1) * (s.1 * t₁.1) := by ring
          simpa only [Subring.coe_mul, ← mul_assoc] using congrArg Subtype.val h
  add_smul a b x := by
    induction a, b using LocalizedModule.induction_on₂ with
    | h r₁ r₂ s₁ s₂ =>
      induction x using LocalizedModule.induction_on with
      | h m t =>
        change locLSmulAux S (LocalizedModule.mk r₁ s₁ + LocalizedModule.mk r₂ s₂)
          (LocalizedModule.mk m t) =
          locLSmulAux S (LocalizedModule.mk r₁ s₁) (LocalizedModule.mk m t) +
          locLSmulAux S (LocalizedModule.mk r₂ s₂) (LocalizedModule.mk m t)
        rw [LocalizedModule.mk_add_mk, locLSmulAux_mk, locLSmulAux_mk, locLSmulAux_mk,
          LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        refine ⟨1, CenterMod.ext ?_⟩
        change (1 : Subring.center R).1 • ((s₁ * t * (s₂ * t) : S).1.1 • ((s₂.1.1 * r₁ + s₁.1.1 * r₂) • m.val)) =
          (1 : Subring.center R).1 • ((s₁ * s₂ * t : S).1.1 • ((s₂ * t : S).1.1 • (r₁ • m.val) +
            (s₁ * t : S).1.1 • (r₂ • m.val)))
        simp only [OneMemClass.coe_one, one_smul, add_smul, smul_add]
        simp only [← mul_smul, ← mul_assoc]
        congr 1
        · congr 1
          congr 1
          simp only [Submonoid.coe_mul, Subring.coe_mul, ← mul_assoc]
          have h : (s₁.1 * t.1 * (s₂.1 * t.1) * s₂.1 : Subring.center R) =
              s₁.1 * s₂.1 * t.1 * (s₂.1 * t.1) := by ring
          simpa only [Subring.coe_mul, ← mul_assoc] using congrArg Subtype.val h
        · congr 1
          congr 1
          simp only [Submonoid.coe_mul, Subring.coe_mul, ← mul_assoc]
          have h : (s₁.1 * t.1 * (s₂.1 * t.1) * s₁.1 : Subring.center R) =
              s₁.1 * s₂.1 * t.1 * (s₁.1 * t.1) := by ring
          simpa only [Subring.coe_mul, ← mul_assoc] using congrArg Subtype.val h
  zero_smul x := by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      change locLSmulAux S 0 (LocalizedModule.mk m s) = 0
      rw [← LocalizedModule.zero_mk (1 : S), locLSmulAux_mk]
      have h0 : (⟨(0 : R) • m.val⟩ : CenterMod R M) = 0 :=
        CenterMod.ext (by change (0 : R) • m.val = 0; exact zero_smul R m.val)
      rw [h0, LocalizedModule.zero_mk]

private lemma locL_smul_mk {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M : Type} [AddCommGroup M] [Module R M] (r : R) (s₁ : S) (m : M) (s₂ : S) :
    (LocalizedModule.mk r s₁ : LocalizedModule S R) •
      (LocalizedModule.mk (⟨m⟩ : CenterMod R M) s₂ : LocL R S M) =
      LocalizedModule.mk (⟨r • m⟩ : CenterMod R M) (s₁ * s₂) :=
  locLSmulAux_mk S r s₁ ⟨m⟩ s₂

private def locLMap {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : LocL R S M →ₗ[LocalizedModule S R] LocL R S N where
  toFun x := LocalizedModule.liftOn x (fun p => LocalizedModule.mk ⟨f p.1.val⟩ p.2) (by
    rintro ⟨⟨m₁⟩, s₁⟩ ⟨⟨m₂⟩, s₂⟩ ⟨u, hu⟩
    rw [LocalizedModule.mk_eq]
    refine ⟨u, CenterMod.ext ?_⟩
    have hval : (u : Subring.center R).1 • ((s₂ : Subring.center R).1 • m₁) =
        (u : Subring.center R).1 • ((s₁ : Subring.center R).1 • m₂) := congrArg CenterMod.val hu
    change (u : Subring.center R).1 • ((s₂ : Subring.center R).1 • f m₁) =
      (u : Subring.center R).1 • ((s₁ : Subring.center R).1 • f m₂)
    rw [← f.map_smul, ← f.map_smul, ← f.map_smul, ← f.map_smul, hval])
  map_add' x y := by
    induction x, y using LocalizedModule.induction_on₂ with
    | h m₁ m₂ s₁ s₂ =>
      change LocalizedModule.liftOn (LocalizedModule.mk m₁ s₁ + LocalizedModule.mk m₂ s₂) _ _ =
        LocalizedModule.mk (⟨f m₁.val⟩ : CenterMod R N) s₁ +
        LocalizedModule.mk (⟨f m₂.val⟩ : CenterMod R N) s₂
      rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.mk_add_mk]
      congr 1
      apply CenterMod.ext
      change f (s₂.1.1 • m₁.val + s₁.1.1 • m₂.val) = s₂.1.1 • f m₁.val + s₁.1.1 • f m₂.val
      rw [map_add, map_smul, map_smul]
  map_smul' a x := by
    induction a using LocalizedModule.induction_on with
    | h r s₁ =>
      induction x using LocalizedModule.induction_on with
      | h m s₂ =>
        change LocalizedModule.liftOn (locLSmulAux S (LocalizedModule.mk r s₁) (LocalizedModule.mk m s₂)) _ _ =
          locLSmulAux S (LocalizedModule.mk r s₁) (LocalizedModule.mk (⟨f m.val⟩ : CenterMod R N) s₂)
        rw [locLSmulAux_mk, locLSmulAux_mk, LocalizedModule.liftOn_mk, f.map_smul]

private lemma locLMap_mk {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (m : M) (s : S) :
    locLMap S f (LocalizedModule.mk ⟨m⟩ s) = LocalizedModule.mk ⟨f m⟩ s := rfl

private lemma locLMap_comp {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    locLMap S (g.comp f) = (locLMap S g).comp (locLMap S f) := by
  apply LinearMap.ext
  intro x
  induction x using LocalizedModule.induction_on with
  | h m s => rfl

private lemma locLMap_id {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    (M : Type) [AddCommGroup M] [Module R M] :
    locLMap S (LinearMap.id (R := R) (M := M)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using LocalizedModule.induction_on with
  | h m s => rfl

private lemma locLMap_injective {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) : Function.Injective (locLMap S f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using LocalizedModule.induction_on with
  | h m s =>
    rw [locLMap_mk, ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hx
    obtain ⟨u, hu⟩ := hx
    have hval : (u : Subring.center R).1 • f m.val = 0 := by
      have h1 : (u : Subring.center R).1 • ((1 : Subring.center R).1 • f m.val) =
          (u : Subring.center R).1 • (s.1.1 • (0 : N)) := congrArg CenterMod.val hu
      simpa only [OneMemClass.coe_one, one_smul, smul_zero] using h1
    rw [← f.map_smul] at hval
    have hm0 : (u : Subring.center R).1 • m.val = 0 := hf (hval.trans f.map_zero.symm)
    rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
    refine ⟨u, CenterMod.ext ?_⟩
    change (u : Subring.center R).1 • ((1 : Subring.center R).1 • m.val) =
      (u : Subring.center R).1 • (s.1.1 • (0 : M))
    simpa only [OneMemClass.coe_one, one_smul, smul_zero] using hm0

private lemma locLMap_surjective {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Surjective f) : Function.Surjective (locLMap S f) := by
  intro y
  induction y using LocalizedModule.induction_on with
  | h n s =>
    obtain ⟨m, hm⟩ := hf n.val
    refine ⟨LocalizedModule.mk ⟨m⟩ s, ?_⟩
    rw [locLMap_mk]
    congr 1
    exact CenterMod.ext hm

private lemma locLMap_exact {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hex : Function.Exact f g) :
    Function.Exact (locLMap S f) (locLMap S g) := by
  intro x
  constructor
  · intro hgx
    induction x using LocalizedModule.induction_on with
    | h n s =>
      rw [locLMap_mk, ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hgx
      obtain ⟨u, hu⟩ := hgx
      have hval : g ((u : Subring.center R).1 • n.val) = 0 := by
        have h1 : (u : Subring.center R).1 • ((1 : Subring.center R).1 • g n.val) =
            (u : Subring.center R).1 • (s.1.1 • (0 : P)) := congrArg CenterMod.val hu
        simp only [OneMemClass.coe_one, one_smul, smul_zero, ← map_smul] at h1
        exact h1
      obtain ⟨m, hm⟩ := (hex _).mp hval
      refine ⟨LocalizedModule.mk ⟨m⟩ (u * s), ?_⟩
      rw [locLMap_mk, LocalizedModule.mk_eq]
      refine ⟨1, CenterMod.ext ?_⟩
      change (1 : Subring.center R).1 • (s.1.1 • f m) =
        (1 : Subring.center R).1 • ((u * s).1.1 • n.val)
      rw [hm]
      simp only [OneMemClass.coe_one, one_smul]
      simp only [Submonoid.coe_mul, Subring.coe_mul, ← mul_smul]
      congr 1
      exact (Subring.mem_center_iff.mp s.1.2 u.1.1).symm
  · rintro ⟨m, rfl⟩
    induction m using LocalizedModule.induction_on with
    | h m s =>
      rw [locLMap_mk, locLMap_mk]
      have h0 : g (f m.val) = 0 := (hex (f m.val)).mpr ⟨m.val, rfl⟩
      have h0' : (⟨g (f m.val)⟩ : CenterMod R P) = 0 := CenterMod.ext h0
      rw [h0', LocalizedModule.zero_mk]

private noncomputable def locLFinsuppEquiv {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    (ι : Type) : LocL R S (ι →₀ R) ≃ₗ[LocalizedModule S R] (ι →₀ LocalizedModule S R) := by
  let A := LocalizedModule S R
  let toFun : LocL R S (ι →₀ R) →ₗ[A] (ι →₀ A) :=
    { toFun := fun x => LocalizedModule.liftOn x
        (fun p => p.1.val.mapRange (fun r => LocalizedModule.mk r p.2) (LocalizedModule.zero_mk p.2))
        (by
          rintro ⟨⟨f₁⟩, s₁⟩ ⟨⟨f₂⟩, s₂⟩ ⟨u, hu⟩
          ext i
          simp only [Finsupp.mapRange_apply]
          rw [LocalizedModule.mk_eq]
          refine ⟨u, ?_⟩
          have hval := congrArg (fun c : CenterMod R (ι →₀ R) => c.val i) hu
          exact hval)
      map_add' := fun x y => by
        induction x, y using LocalizedModule.induction_on₂ with
        | h f₁ f₂ s₁ s₂ =>
          change LocalizedModule.liftOn (LocalizedModule.mk f₁ s₁ + LocalizedModule.mk f₂ s₂) _ _ = _
          rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk]
          ext i
          simp only [Finsupp.mapRange_apply, Finsupp.add_apply]
          change LocalizedModule.mk (s₂.1.1 * f₁.val i + s₁.1.1 * f₂.val i) (s₁ * s₂) =
            LocalizedModule.mk (f₁.val i) s₁ + LocalizedModule.mk (f₂.val i) s₂
          rw [LocalizedModule.mk_add_mk]
          rfl
      map_smul' := fun a x => by
        induction a using LocalizedModule.induction_on with
        | h r s₁ =>
          induction x using LocalizedModule.induction_on with
          | h f s₂ =>
            have hsmul : (LocalizedModule.mk r s₁ : A) • (LocalizedModule.mk f s₂ : LocL R S (ι →₀ R)) =
                LocalizedModule.mk ⟨r • f.val⟩ (s₁ * s₂) := locLSmulAux_mk S r s₁ f s₂
            rw [hsmul, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk]
            ext i
            simp only [Finsupp.mapRange_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
            change LocalizedModule.mk (r * f.val i) (s₁ * s₂) =
              LocalizedModule.mk r s₁ * LocalizedModule.mk (f.val i) s₂
            rw [LocalizedModule.mk_mul_mk] }
  let invFun : (ι →₀ A) →ₗ[A] LocL R S (ι →₀ R) :=
    Finsupp.linearCombination A (fun i => LocalizedModule.mk ⟨Finsupp.single i (1 : R)⟩ 1)
  refine LinearEquiv.ofLinearMap toFun invFun ?_ ?_
  · apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext
    intro a
    induction a using LocalizedModule.induction_on with
    | h r s =>
      change toFun (invFun (Finsupp.single i (LocalizedModule.mk r s))) =
        Finsupp.single i (LocalizedModule.mk r s)
      simp only [invFun, Finsupp.linearCombination_single]
      rw [locL_smul_mk]
      ext j
      simp only [toFun, LinearMap.coe_mk, AddHom.coe_mk, LocalizedModule.liftOn_mk,
        Finsupp.mapRange_apply, mul_one]
      by_cases hij : i = j
      · subst hij
        simp [Finsupp.single_eq_same]
      · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
  · apply LinearMap.ext
    intro x
    induction x using LocalizedModule.induction_on with
    | h f s =>
      change invFun (f.val.mapRange (fun r => LocalizedModule.mk r s) (LocalizedModule.zero_mk s)) =
        LocalizedModule.mk f s
      rcases f with ⟨f⟩
      induction f using Finsupp.induction_linear with
      | zero =>
        change invFun 0 = LocalizedModule.mk (0 : CenterMod R (ι →₀ R)) s
        rw [map_zero, LocalizedModule.zero_mk]
      | add f₁ f₂ ih₁ ih₂ =>
        have hmap : (f₁ + f₂).mapRange (fun r => LocalizedModule.mk r s) (LocalizedModule.zero_mk s) =
            f₁.mapRange (fun r => LocalizedModule.mk r s) (LocalizedModule.zero_mk s) +
            f₂.mapRange (fun r => LocalizedModule.mk r s) (LocalizedModule.zero_mk s) := by
          ext i
          simp only [Finsupp.mapRange_apply, Finsupp.add_apply]
          rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [one_smul, Submonoid.coe_mul, Submonoid.smul_def, smul_add, ← mul_smul]
        rw [hmap, map_add, ih₁, ih₂, LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        refine ⟨1, CenterMod.ext ?_⟩
        ext i
        change (1 : Subring.center R).1 • (s.1.1 • (s.1.1 • f₁ i + s.1.1 • f₂ i)) =
          (1 : Subring.center R).1 • ((s * s : S).1.1 • (f₁ i + f₂ i))
        simp only [Submonoid.coe_mul, Subring.coe_mul, OneMemClass.coe_one, smul_eq_mul, one_mul,
          mul_add, mul_assoc]
      | single i r =>
        have hmap : (Finsupp.single i r).mapRange (fun r => LocalizedModule.mk r s)
            (LocalizedModule.zero_mk s) = Finsupp.single i (LocalizedModule.mk r s) := by
          ext j
          simp only [Finsupp.mapRange_apply]
          by_cases hij : i = j
          · subst hij; simp [Finsupp.single_eq_same]
          · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]
        rw [hmap]
        simp only [invFun, Finsupp.linearCombination_single]
        rw [locL_smul_mk, mul_one]
        congr 1
        apply CenterMod.ext
        ext j
        by_cases hij : i = j
        · subst hij; simp [Finsupp.single_eq_same]
        · simp [Finsupp.single_eq_of_ne (Ne.symm hij)]

private lemma locL_projective {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    (P : ModuleCat.{0} R) [CategoryTheory.Projective P] :
    CategoryTheory.Projective (ModuleCat.of (LocalizedModule S R) (LocL R S P)) := by
  have hP : Module.Projective R P := inferInstance
  let π : (P →₀ R) →ₗ[R] P := Finsupp.linearCombination R id
  have hπ : Function.Surjective π := fun p => ⟨Finsupp.single p 1, by simp [π]⟩
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  let A := LocalizedModule S R
  let e : LocL R S (P →₀ R) ≃ₗ[A] (P →₀ A) := locLFinsuppEquiv S P
  have hsplit : ((locLMap S π).comp e.symm.toLinearMap).comp (e.toLinearMap.comp (locLMap S σ)) =
      LinearMap.id := by
    apply LinearMap.ext
    intro x
    change locLMap S π (e.symm (e (locLMap S σ x))) = x
    rw [e.symm_apply_apply]
    have h1 := LinearMap.congr_fun (locLMap_comp S σ π).symm x
    rw [hσ, locLMap_id] at h1
    exact h1
  have hModProj : Module.Projective A (LocL R S P) :=
    Module.Projective.of_split (e.toLinearMap.comp (locLMap S σ))
      ((locLMap S π).comp e.symm.toLinearMap) hsplit
  exact ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of A (LocL R S P))

private lemma locL_hasProjectiveDimensionLE {R : Type} [Ring R] (S : Submonoid (Subring.center R)) :
    ∀ (k : ℕ) (M : ModuleCat.{0} R),
      HasProjectiveDimensionLE M k →
      HasProjectiveDimensionLE (ModuleCat.of (LocalizedModule S R) (LocL R S M)) k := by
  intro k
  induction k with
  | zero =>
    intro M hM
    have hP : CategoryTheory.Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr hM
    have hPL : CategoryTheory.Projective (ModuleCat.of (LocalizedModule S R) (LocL R S M)) :=
      locL_projective S M
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp hPL
  | succ k ih =>
    intro M hM
    let T := M.projectiveShortComplex
    have hT : T.ShortExact := M.shortExact_projectiveShortComplex
    have hK : HasProjectiveDimensionLE T.X₁ k :=
      (hT.hasProjectiveDimensionLT_X₃_iff k inferInstance).mp hM
    have hKL : HasProjectiveDimensionLE (ModuleCat.of (LocalizedModule S R) (LocL R S T.X₁)) k :=
      ih T.X₁ hK
    have hPL : CategoryTheory.Projective (ModuleCat.of (LocalizedModule S R) (LocL R S T.X₂)) :=
      locL_projective S T.X₂
    have hexT : Function.Exact T.f.hom T.g.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact
    let TL : ShortComplex (ModuleCat.{0} (LocalizedModule S R)) :=
      ShortComplex.moduleCatMk (locLMap S T.f.hom) (locLMap S T.g.hom) (by
        rw [← locLMap_comp]
        apply LinearMap.ext
        intro x
        induction x using LocalizedModule.induction_on with
        | h m s =>
          rw [locLMap_mk]
          have h0 : (T.g.hom.comp T.f.hom) m.val = 0 := T.moduleCat_zero_apply m.val
          have h0' : (⟨(T.g.hom.comp T.f.hom) m.val⟩ : CenterMod R T.X₃) = 0 := CenterMod.ext h0
          rw [h0', LocalizedModule.zero_mk]
          rfl)
    have hTL : TL.ShortExact := ModuleCat.shortComplex_shortExact TL
      (locLMap_exact S T.f.hom T.g.hom hexT)
      (locLMap_injective S T.f.hom hT.moduleCat_injective_f)
      (locLMap_surjective S T.g.hom hT.moduleCat_surjective_g)
    exact (hTL.hasProjectiveDimensionLT_X₃_iff k hPL).mpr hKL

private structure CenterOpMod (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Type where
  val : M

namespace CenterOpMod

variable {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M]

private lemma ext {x y : CenterOpMod R M} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : AddCommGroup (CenterOpMod R M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul_zero a := ext (zero_smul ℕ a.val)
  nsmul_succ n a := ext (by change (n + 1) • a.val = n • a.val + a.val; rw [succ_nsmul])
  zsmul_zero' a := ext (zero_smul ℤ a.val)
  zsmul_succ' n a := ext (by
    change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl)
  zsmul_neg' n a := ext (by
    change (Int.negSucc n) • a.val = -((Int.ofNat n.succ) • a.val)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ])
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)

private instance : Module (Subring.center R) (CenterOpMod R M) where
  smul z x := ⟨MulOpposite.op (z : R) • x.val⟩
  one_smul x := ext (by
    change MulOpposite.op (1 : R) • x.val = x.val
    rw [MulOpposite.op_one, one_smul])
  mul_smul z₁ z₂ x := ext (by
    change MulOpposite.op ((z₁ : R) * (z₂ : R)) • x.val =
      MulOpposite.op (z₁ : R) • (MulOpposite.op (z₂ : R) • x.val)
    rw [Subring.mem_center_iff.mp z₂.2 (z₁ : R), MulOpposite.op_mul, mul_smul])
  smul_zero z := ext (smul_zero _)
  smul_add z x y := ext (smul_add _ x.val y.val)
  add_smul z₁ z₂ x := ext (by
    change MulOpposite.op ((z₁ : R) + (z₂ : R)) • x.val =
      MulOpposite.op (z₁ : R) • x.val + MulOpposite.op (z₂ : R) • x.val
    rw [MulOpposite.op_add, add_smul])
  zero_smul x := ext (by
    change MulOpposite.op (0 : R) • x.val = 0
    rw [MulOpposite.op_zero, zero_smul])

end CenterOpMod

private abbrev LocOp (R : Type) [Ring R] (S : Submonoid (Subring.center R))
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] : Type :=
  LocalizedModule S (CenterOpMod R M)

private lemma center_op_smul_comm {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (z : Subring.center R) (r : R) (m : M) :
    MulOpposite.op (z : R) • (MulOpposite.op r • m) =
      MulOpposite.op r • (MulOpposite.op (z : R) • m) := by
  rw [← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
    Subring.mem_center_iff.mp z.2 r]

private def locOpSmulAux {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (a : (LocalizedModule S R)ᵐᵒᵖ) (x : LocOp R S M) : LocOp R S M :=
  LocalizedModule.liftOn a.unop
    (fun p => LocalizedModule.liftOn x
      (fun q => LocalizedModule.mk (⟨MulOpposite.op p.1 • q.1.val⟩ : CenterOpMod R M) (p.2 * q.2)) (by
      rintro ⟨⟨m₁⟩, t₁⟩ ⟨⟨m₂⟩, t₂⟩ ⟨u, hu⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨u, CenterOpMod.ext ?_⟩
      have hm : MulOpposite.op (u : Subring.center R).1 • (MulOpposite.op (t₂ : Subring.center R).1 • m₁) =
          MulOpposite.op (u : Subring.center R).1 • (MulOpposite.op (t₁ : Subring.center R).1 • m₂) :=
        congrArg CenterOpMod.val hu
      change MulOpposite.op (u : Subring.center R).1 •
        (MulOpposite.op ((p.2 * t₂ : S) : Subring.center R).1 • (MulOpposite.op p.1 • m₁)) =
        MulOpposite.op (u : Subring.center R).1 •
        (MulOpposite.op ((p.2 * t₁ : S) : Subring.center R).1 • (MulOpposite.op p.1 • m₂))
      have h1 : ∀ (t : S) (m : M),
          MulOpposite.op u.1.1 • (MulOpposite.op (p.2 * t : S).1.1 • (MulOpposite.op p.1 • m)) =
          MulOpposite.op p.1 • (MulOpposite.op p.2.1.1 • (MulOpposite.op u.1.1 • (MulOpposite.op t.1.1 • m))) := by
        intro t m
        simp only [← mul_smul, ← MulOpposite.op_mul]
        congr 2
        have hcomm : p.1 * ((p.2 * t : S).1.1 * u.1.1) = ((p.2 * t : S).1.1 * u.1.1) * p.1 := by
          simpa only [Subring.coe_mul] using
            Subring.mem_center_iff.mp ((p.2 * t : S).1 * u.1).2 p.1
        have hcen : (p.2 * t : S).1.1 * u.1.1 = t.1.1 * u.1.1 * p.2.1.1 := by
          have h : ((p.2 * t : S).1 * u.1 : Subring.center R) = t.1 * u.1 * p.2.1 := by
            simp only [Submonoid.coe_mul]; ring
          simpa only [Subring.coe_mul] using congrArg Subtype.val h
        rw [mul_assoc, hcomm, hcen]
      rw [h1 t₂ m₁, h1 t₁ m₂, hm]))
    (by
      rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ ⟨u, hu⟩
      induction x using LocalizedModule.induction_on with
      | h m t =>
        rw [LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk, LocalizedModule.mk_eq]
        refine ⟨u, CenterOpMod.ext ?_⟩
        have hr : (u : Subring.center R).1 * ((s₂ : Subring.center R).1 * r₁) =
            (u : Subring.center R).1 * ((s₁ : Subring.center R).1 * r₂) := hu
        change MulOpposite.op (u : Subring.center R).1 •
          (MulOpposite.op ((s₂ * t : S) : Subring.center R).1 • (MulOpposite.op r₁ • m.val)) =
          MulOpposite.op (u : Subring.center R).1 •
          (MulOpposite.op ((s₁ * t : S) : Subring.center R).1 • (MulOpposite.op r₂ • m.val))
        have h1 : ∀ (r : R) (s : S),
            MulOpposite.op u.1.1 • (MulOpposite.op (s * t : S).1.1 • (MulOpposite.op r • m.val)) =
            MulOpposite.op t.1.1 • (MulOpposite.op (u.1.1 * (s.1.1 * r)) • m.val) := by
          intro r s
          simp only [← mul_smul, ← MulOpposite.op_mul]
          congr 2
          have hcomm1 : r * ((s * t : S).1.1 * u.1.1) = ((s * t : S).1.1 * u.1.1) * r := by
            simpa only [Subring.coe_mul] using
              Subring.mem_center_iff.mp ((s * t : S).1 * u.1).2 r
          have hcomm2 : (u.1.1 * (s.1.1 * r)) * t.1.1 = t.1.1 * (u.1.1 * (s.1.1 * r)) :=
            Subring.mem_center_iff.mp t.1.2 (u.1.1 * (s.1.1 * r))
          have hcen : (s * t : S).1.1 * u.1.1 = t.1.1 * u.1.1 * s.1.1 := by
            have h : ((s * t : S).1 * u.1 : Subring.center R) = t.1 * u.1 * s.1 := by
              simp only [Submonoid.coe_mul]; ring
            simpa only [Subring.coe_mul] using congrArg Subtype.val h
          rw [mul_assoc r, hcomm1, hcomm2, hcen]
          simp only [mul_assoc]
        rw [h1 r₁ s₂, h1 r₂ s₁, hr])

private lemma locOpSmulAux_mk {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] (r : R) (s₁ : S) (m : CenterOpMod R M) (s₂ : S) :
    locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r s₁)) (LocalizedModule.mk m s₂) =
      LocalizedModule.mk (⟨MulOpposite.op r • m.val⟩ : CenterOpMod R M) (s₁ * s₂) := by
  simp only [locOpSmulAux, MulOpposite.unop_op, LocalizedModule.liftOn_mk]

private instance instModuleLocOp {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] :
    Module (LocalizedModule S R)ᵐᵒᵖ (LocOp R S M) where
  smul := locOpSmulAux S
  one_smul x := by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      have hone : (1 : (LocalizedModule S R)ᵐᵒᵖ) = MulOpposite.op (LocalizedModule.mk (1 : R) (1 : S)) := by
        rw [loc_mk_one S]; rfl
      change locOpSmulAux S 1 (LocalizedModule.mk m s) = LocalizedModule.mk m s
      rw [hone, locOpSmulAux_mk, one_mul]
      congr 1; exact CenterOpMod.ext (by rw [MulOpposite.op_one, one_smul])
  mul_smul a b x := by
    induction a using MulOpposite.rec' with
    | h a =>
      induction b using MulOpposite.rec' with
      | h b =>
        induction a using LocalizedModule.induction_on with
        | h r₁ s₁ =>
          induction b using LocalizedModule.induction_on with
          | h r₂ s₂ =>
            induction x using LocalizedModule.induction_on with
            | h m s₃ =>
              change locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r₂ s₂ * LocalizedModule.mk r₁ s₁))
                (LocalizedModule.mk m s₃) =
                locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r₁ s₁))
                  (locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r₂ s₂)) (LocalizedModule.mk m s₃))
              rw [LocalizedModule.mk_mul_mk, locOpSmulAux_mk, locOpSmulAux_mk, locOpSmulAux_mk,
                MulOpposite.op_mul, mul_smul]
              congr 1
              rw [mul_comm s₂ s₁, mul_assoc]
  smul_zero a := by
    induction a using MulOpposite.rec' with
    | h a =>
      induction a using LocalizedModule.induction_on with
      | h r s =>
        change locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r s)) 0 = 0
        rw [← LocalizedModule.zero_mk (1 : S), locOpSmulAux_mk]
        have h0 : (⟨MulOpposite.op r • (0 : CenterOpMod R M).val⟩ : CenterOpMod R M) = 0 :=
          CenterOpMod.ext (by change MulOpposite.op r • (0 : M) = 0; exact smul_zero _)
        rw [h0, LocalizedModule.zero_mk, LocalizedModule.zero_mk]
  smul_add a x y := by
    induction a using MulOpposite.rec' with
    | h a =>
      induction a using LocalizedModule.induction_on with
      | h r s =>
        induction x, y using LocalizedModule.induction_on₂ with
        | h m₁ m₂ t₁ t₂ =>
          change locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r s))
            (LocalizedModule.mk m₁ t₁ + LocalizedModule.mk m₂ t₂) =
            locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r s)) (LocalizedModule.mk m₁ t₁) +
            locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r s)) (LocalizedModule.mk m₂ t₂)
          rw [LocalizedModule.mk_add_mk, locOpSmulAux_mk, locOpSmulAux_mk, locOpSmulAux_mk,
            LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, CenterOpMod.ext ?_⟩
          change MulOpposite.op (1 : Subring.center R).1 •
            (MulOpposite.op (s * t₁ * (s * t₂) : S).1.1 •
              (MulOpposite.op r • (MulOpposite.op t₂.1.1 • m₁.val + MulOpposite.op t₁.1.1 • m₂.val))) =
            MulOpposite.op (1 : Subring.center R).1 •
            (MulOpposite.op (s * (t₁ * t₂) : S).1.1 •
              (MulOpposite.op (s * t₂ : S).1.1 • (MulOpposite.op r • m₁.val) +
               MulOpposite.op (s * t₁ : S).1.1 • (MulOpposite.op r • m₂.val)))
          simp only [smul_add]
          congr 1
          · simp only [← mul_smul, ← MulOpposite.op_mul]
            congr 2
            simp only [OneMemClass.coe_one, mul_one]
            rw [← Subring.mem_center_iff.mp t₂.1.2 r, mul_assoc r, mul_assoc r]
            congr 1
            have h : (t₂.1 * (s * t₁ * (s * t₂) : S).1 : Subring.center R) =
                (s * t₂ : S).1 * (s * (t₁ * t₂) : S).1 := by
              simp only [Submonoid.coe_mul]; ring
            simpa only [Subring.coe_mul] using congrArg Subtype.val h
          · simp only [← mul_smul, ← MulOpposite.op_mul]
            congr 2
            simp only [OneMemClass.coe_one, mul_one]
            rw [← Subring.mem_center_iff.mp t₁.1.2 r, mul_assoc r, mul_assoc r]
            congr 1
            have h : (t₁.1 * (s * t₁ * (s * t₂) : S).1 : Subring.center R) =
                (s * t₁ : S).1 * (s * (t₁ * t₂) : S).1 := by
              simp only [Submonoid.coe_mul]; ring
            simpa only [Subring.coe_mul] using congrArg Subtype.val h
  add_smul a b x := by
    induction a using MulOpposite.rec' with
    | h a =>
      induction b using MulOpposite.rec' with
      | h b =>
        induction a, b using LocalizedModule.induction_on₂ with
        | h r₁ r₂ s₁ s₂ =>
          induction x using LocalizedModule.induction_on with
          | h m t =>
            change locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r₁ s₁ + LocalizedModule.mk r₂ s₂))
              (LocalizedModule.mk m t) =
              locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r₁ s₁)) (LocalizedModule.mk m t) +
              locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r₂ s₂)) (LocalizedModule.mk m t)
            rw [LocalizedModule.mk_add_mk, locOpSmulAux_mk, locOpSmulAux_mk, locOpSmulAux_mk,
              LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
            refine ⟨1, CenterOpMod.ext ?_⟩
            change MulOpposite.op (1 : Subring.center R).1 •
              (MulOpposite.op (s₁ * t * (s₂ * t) : S).1.1 •
                (MulOpposite.op (s₂.1.1 * r₁ + s₁.1.1 * r₂) • m.val)) =
              MulOpposite.op (1 : Subring.center R).1 •
              (MulOpposite.op (s₁ * s₂ * t : S).1.1 •
                (MulOpposite.op (s₂ * t : S).1.1 • (MulOpposite.op r₁ • m.val) +
                 MulOpposite.op (s₁ * t : S).1.1 • (MulOpposite.op r₂ • m.val)))
            simp only [MulOpposite.op_add, add_smul, smul_add]
            congr 1
            · simp only [← mul_smul, ← MulOpposite.op_mul]
              congr 2
              simp only [OneMemClass.coe_one, mul_one]
              rw [← Subring.mem_center_iff.mp s₂.1.2 r₁, mul_assoc r₁, mul_assoc r₁]
              congr 1
              have h : (s₂.1 * (s₁ * t * (s₂ * t) : S).1 : Subring.center R) =
                  (s₂ * t : S).1 * (s₁ * s₂ * t : S).1 := by
                simp only [Submonoid.coe_mul]; ring
              simpa only [Subring.coe_mul] using congrArg Subtype.val h
            · simp only [← mul_smul, ← MulOpposite.op_mul]
              congr 2
              simp only [OneMemClass.coe_one, mul_one]
              rw [← Subring.mem_center_iff.mp s₁.1.2 r₂, mul_assoc r₂, mul_assoc r₂]
              congr 1
              have h : (s₁.1 * (s₁ * t * (s₂ * t) : S).1 : Subring.center R) =
                  (s₁ * t : S).1 * (s₁ * s₂ * t : S).1 := by
                simp only [Submonoid.coe_mul]; ring
              simpa only [Subring.coe_mul] using congrArg Subtype.val h
  zero_smul x := by
    induction x using LocalizedModule.induction_on with
    | h m s =>
      have hzero : (0 : (LocalizedModule S R)ᵐᵒᵖ) = MulOpposite.op (LocalizedModule.mk (0 : R) (1 : S)) := by
        rw [LocalizedModule.zero_mk]; rfl
      change locOpSmulAux S 0 (LocalizedModule.mk m s) = 0
      rw [hzero, locOpSmulAux_mk]
      have h0 : (⟨MulOpposite.op (0 : R) • m.val⟩ : CenterOpMod R M) = 0 :=
        CenterOpMod.ext (by change MulOpposite.op (0 : R) • m.val = 0; rw [MulOpposite.op_zero, zero_smul])
      rw [h0, LocalizedModule.zero_mk]

private lemma locOp_smul_mk {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] (r : R) (s₁ : S) (m : M) (s₂ : S) :
    (MulOpposite.op (LocalizedModule.mk r s₁) : (LocalizedModule S R)ᵐᵒᵖ) •
      (LocalizedModule.mk (⟨m⟩ : CenterOpMod R M) s₂ : LocOp R S M) =
      LocalizedModule.mk (⟨MulOpposite.op r • m⟩ : CenterOpMod R M) (s₁ * s₂) :=
  locOpSmulAux_mk S r s₁ ⟨m⟩ s₂

private def locOpMap {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (f : M →ₗ[Rᵐᵒᵖ] N) : LocOp R S M →ₗ[(LocalizedModule S R)ᵐᵒᵖ] LocOp R S N where
  toFun x := LocalizedModule.liftOn x (fun p => LocalizedModule.mk ⟨f p.1.val⟩ p.2) (by
    rintro ⟨⟨m₁⟩, s₁⟩ ⟨⟨m₂⟩, s₂⟩ ⟨u, hu⟩
    rw [LocalizedModule.mk_eq]
    refine ⟨u, CenterOpMod.ext ?_⟩
    have hval : MulOpposite.op (u : Subring.center R).1 • (MulOpposite.op (s₂ : Subring.center R).1 • m₁) =
        MulOpposite.op (u : Subring.center R).1 • (MulOpposite.op (s₁ : Subring.center R).1 • m₂) :=
      congrArg CenterOpMod.val hu
    change MulOpposite.op (u : Subring.center R).1 • (MulOpposite.op (s₂ : Subring.center R).1 • f m₁) =
      MulOpposite.op (u : Subring.center R).1 • (MulOpposite.op (s₁ : Subring.center R).1 • f m₂)
    rw [← f.map_smul, ← f.map_smul, ← f.map_smul, ← f.map_smul, hval])
  map_add' x y := by
    induction x, y using LocalizedModule.induction_on₂ with
    | h m₁ m₂ s₁ s₂ =>
      change LocalizedModule.liftOn (LocalizedModule.mk m₁ s₁ + LocalizedModule.mk m₂ s₂) _ _ =
        LocalizedModule.mk (⟨f m₁.val⟩ : CenterOpMod R N) s₁ +
        LocalizedModule.mk (⟨f m₂.val⟩ : CenterOpMod R N) s₂
      rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.mk_add_mk]
      congr 1
      apply CenterOpMod.ext
      change f (MulOpposite.op s₂.1.1 • m₁.val + MulOpposite.op s₁.1.1 • m₂.val) =
        MulOpposite.op s₂.1.1 • f m₁.val + MulOpposite.op s₁.1.1 • f m₂.val
      rw [map_add, map_smul, map_smul]
  map_smul' a x := by
    induction a using MulOpposite.rec' with
    | h a =>
      induction a using LocalizedModule.induction_on with
      | h r s₁ =>
        induction x using LocalizedModule.induction_on with
        | h m s₂ =>
          change LocalizedModule.liftOn (locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r s₁))
              (LocalizedModule.mk m s₂)) _ _ =
            locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r s₁))
              (LocalizedModule.mk (⟨f m.val⟩ : CenterOpMod R N) s₂)
          rw [locOpSmulAux_mk, locOpSmulAux_mk, LocalizedModule.liftOn_mk, f.map_smul]

private lemma locOpMap_mk {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (f : M →ₗ[Rᵐᵒᵖ] N) (m : M) (s : S) :
    locOpMap S f (LocalizedModule.mk ⟨m⟩ s) = LocalizedModule.mk ⟨f m⟩ s := rfl

private lemma locOpMap_comp {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N P : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    [AddCommGroup P] [Module Rᵐᵒᵖ P] (f : M →ₗ[Rᵐᵒᵖ] N) (g : N →ₗ[Rᵐᵒᵖ] P) :
    locOpMap S (g.comp f) = (locOpMap S g).comp (locOpMap S f) := by
  apply LinearMap.ext
  intro x
  induction x using LocalizedModule.induction_on with
  | h m s => rfl

private lemma locOpMap_injective {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (f : M →ₗ[Rᵐᵒᵖ] N) (hf : Function.Injective f) : Function.Injective (locOpMap S f) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  induction x using LocalizedModule.induction_on with
  | h m s =>
    rw [locOpMap_mk, ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hx
    obtain ⟨u, hu⟩ := hx
    have hval : MulOpposite.op (u : Subring.center R).1 • f m.val = 0 := by
      have := congrArg CenterOpMod.val hu
      simp only [one_smul, smul_zero] at this
      exact this
    rw [← f.map_smul] at hval
    have hm0 : MulOpposite.op (u : Subring.center R).1 • m.val = 0 := hf (hval.trans f.map_zero.symm)
    rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
    refine ⟨u, CenterOpMod.ext ?_⟩
    simp only [one_smul, smul_zero]
    exact hm0

private lemma locOpMap_surjective {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    (f : M →ₗ[Rᵐᵒᵖ] N) (hf : Function.Surjective f) : Function.Surjective (locOpMap S f) := by
  intro y
  induction y using LocalizedModule.induction_on with
  | h n s =>
    obtain ⟨m, hm⟩ := hf n.val
    refine ⟨LocalizedModule.mk ⟨m⟩ s, ?_⟩
    rw [locOpMap_mk]
    congr 1
    exact CenterOpMod.ext hm

private lemma locOpMap_exact {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    {M N P : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] [AddCommGroup N] [Module Rᵐᵒᵖ N]
    [AddCommGroup P] [Module Rᵐᵒᵖ P]
    (f : M →ₗ[Rᵐᵒᵖ] N) (g : N →ₗ[Rᵐᵒᵖ] P) (hex : Function.Exact f g) :
    Function.Exact (locOpMap S f) (locOpMap S g) := by
  intro x
  constructor
  · intro hgx
    induction x using LocalizedModule.induction_on with
    | h n s =>
      rw [locOpMap_mk, ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hgx
      obtain ⟨u, hu⟩ := hgx
      have hval : g (MulOpposite.op (u : Subring.center R).1 • n.val) = 0 := by
        have := congrArg CenterOpMod.val hu
        simp only [one_smul, smul_zero] at this
        change MulOpposite.op (u : Subring.center R).1 • g n.val = 0 at this
        rw [← g.map_smul] at this
        exact this
      obtain ⟨m, hm⟩ := (hex _).mp hval
      refine ⟨LocalizedModule.mk ⟨m⟩ (u * s), ?_⟩
      rw [locOpMap_mk, LocalizedModule.mk_eq]
      refine ⟨1, CenterOpMod.ext ?_⟩
      change MulOpposite.op (1 : Subring.center R).1 • (MulOpposite.op s.1.1 • f m) =
        MulOpposite.op (1 : Subring.center R).1 • (MulOpposite.op (u * s).1.1 • n.val)
      rw [hm]
      simp only [Submonoid.coe_mul, Subring.coe_mul, MulOpposite.op_mul, mul_smul]
  · rintro ⟨m, rfl⟩
    induction m using LocalizedModule.induction_on with
    | h m s =>
      rw [locOpMap_mk, locOpMap_mk]
      have h0 : g (f m.val) = 0 := (hex (f m.val)).mpr ⟨m.val, rfl⟩
      have h0' : (⟨g (f m.val)⟩ : CenterOpMod R P) = 0 := CenterOpMod.ext h0
      rw [h0', LocalizedModule.zero_mk]

private lemma locOp_finite {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M] :
    Module.Finite (LocalizedModule S R)ᵐᵒᵖ (LocOp R S M) := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite Rᵐᵒᵖ M).fg_top
  let img : Finset (LocOp R S M) :=
    s.image (fun m => (LocalizedModule.mk (⟨m⟩ : CenterOpMod R M) 1 : LocOp R S M))
  refine ⟨⟨img, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  induction x using LocalizedModule.induction_on with
  | h m t =>
    rcases m with ⟨m⟩
    have hmem : m ∈ Submodule.span Rᵐᵒᵖ (s : Set M) := hs.symm ▸ Submodule.mem_top
    have hmk1 : (LocalizedModule.mk (⟨m⟩ : CenterOpMod R M) 1 : LocOp R S M) ∈
        Submodule.span (LocalizedModule S R)ᵐᵒᵖ (img : Set (LocOp R S M)) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · intro y hy
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy))
      · change LocalizedModule.mk (0 : CenterOpMod R M) 1 ∈ _
        rw [LocalizedModule.zero_mk]
        exact Submodule.zero_mem _
      · intro y₁ y₂ _ _ h₁ h₂
        have hadd : (LocalizedModule.mk ⟨y₁ + y₂⟩ 1 : LocOp R S M) =
            LocalizedModule.mk ⟨y₁⟩ 1 + LocalizedModule.mk ⟨y₂⟩ 1 := by
          rw [LocalizedModule.mk_add_mk]
          simp; rfl
        rw [hadd]
        exact Submodule.add_mem _ h₁ h₂
      · intro a y _ hy
        have hsmul : (LocalizedModule.mk (⟨a • y⟩ : CenterOpMod R M) 1 : LocOp R S M) =
            MulOpposite.op (LocalizedModule.mk a.unop (1 : S)) •
              LocalizedModule.mk (⟨y⟩ : CenterOpMod R M) 1 := by
          rw [locOp_smul_mk, mul_one, MulOpposite.op_unop]
        rw [hsmul]
        exact Submodule.smul_mem _ _ hy
    have heq : (LocalizedModule.mk (⟨m⟩ : CenterOpMod R M) t : LocOp R S M) =
        MulOpposite.op (LocalizedModule.mk (1 : R) t) • LocalizedModule.mk (⟨m⟩ : CenterOpMod R M) 1 := by
      rw [locOp_smul_mk, mul_one, MulOpposite.op_one, one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ hmk1

private noncomputable def locOpFinEquiv {R : Type} [Ring R] (S : Submonoid (Subring.center R)) (r : ℕ) :
    LocOp R S (Fin r → Rᵐᵒᵖ) ≃ₗ[(LocalizedModule S R)ᵐᵒᵖ] (Fin r → (LocalizedModule S R)ᵐᵒᵖ) := by
  let A := LocalizedModule S R
  let toFun : LocOp R S (Fin r → Rᵐᵒᵖ) →ₗ[Aᵐᵒᵖ] (Fin r → Aᵐᵒᵖ) :=
    { toFun := fun x => LocalizedModule.liftOn x
        (fun p j => MulOpposite.op (LocalizedModule.mk (p.1.val j).unop p.2)) (by
          rintro ⟨⟨v₁⟩, s₁⟩ ⟨⟨v₂⟩, s₂⟩ ⟨u, hu⟩
          ext j
          apply MulOpposite.unop_injective
          simp only [MulOpposite.unop_op]
          rw [LocalizedModule.mk_eq]
          refine ⟨u, ?_⟩
          have hval := congrArg (fun c : CenterOpMod R (Fin r → Rᵐᵒᵖ) => (c.val j).unop) hu
          change u.1.1 * (s₂.1.1 * (v₁ j).unop) = u.1.1 * (s₁.1.1 * (v₂ j).unop)
          have h1 : (MulOpposite.op u.1.1 • (MulOpposite.op s₂.1.1 • v₁ j)).unop =
              (MulOpposite.op u.1.1 • (MulOpposite.op s₁.1.1 • v₂ j)).unop := hval
          simp only [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op] at h1
          rw [← Subring.mem_center_iff.mp s₂.1.2 (v₁ j).unop,
            ← Subring.mem_center_iff.mp s₁.1.2 (v₂ j).unop,
            ← Subring.mem_center_iff.mp u.1.2 ((v₁ j).unop * s₂.1.1),
            ← Subring.mem_center_iff.mp u.1.2 ((v₂ j).unop * s₁.1.1)]
          exact h1)
      map_add' := fun x y => by
        induction x, y using LocalizedModule.induction_on₂ with
        | h v₁ v₂ s₁ s₂ =>
          change LocalizedModule.liftOn (LocalizedModule.mk v₁ s₁ + LocalizedModule.mk v₂ s₂) _ _ = _
          rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk]
          ext j
          apply MulOpposite.unop_injective
          simp only [Pi.add_apply, MulOpposite.unop_add, MulOpposite.unop_op]
          change LocalizedModule.mk ((MulOpposite.op s₂.1.1 • v₁.val j).unop +
              (MulOpposite.op s₁.1.1 • v₂.val j).unop) (s₁ * s₂) =
            LocalizedModule.mk (v₁.val j).unop s₁ + LocalizedModule.mk (v₂.val j).unop s₂
          rw [LocalizedModule.mk_add_mk]
          congr 1
          simp only [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op]
          rw [Subring.mem_center_iff.mp s₂.1.2 (v₁.val j).unop,
            Subring.mem_center_iff.mp s₁.1.2 (v₂.val j).unop]
          rfl
      map_smul' := fun a x => by
        induction a using MulOpposite.rec' with
        | h a =>
          induction a using LocalizedModule.induction_on with
          | h r₀ s₁ =>
            induction x using LocalizedModule.induction_on with
            | h v s₂ =>
              ext j
              apply MulOpposite.unop_injective
              change ((LocalizedModule.liftOn
                (locOpSmulAux S (MulOpposite.op (LocalizedModule.mk r₀ s₁)) (LocalizedModule.mk v s₂))
                (fun p j => MulOpposite.op (LocalizedModule.mk (p.1.val j).unop p.2)) _) j).unop =
                (MulOpposite.op (LocalizedModule.mk r₀ s₁) *
                  MulOpposite.op (LocalizedModule.mk (v.val j).unop s₂)).unop
              rw [locOpSmulAux_mk, LocalizedModule.liftOn_mk, MulOpposite.unop_op,
                MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_op,
                LocalizedModule.mk_mul_mk]
              dsimp only
              rw [Pi.smul_apply, smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op,
                mul_comm s₂ s₁] }
  have hinj : Function.Injective toFun := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using LocalizedModule.induction_on with
    | h v s =>
      have hj : ∀ j : Fin r, ∃ u : S, MulOpposite.op u.1.1 • v.val j = 0 := by
        intro j
        have hxj : toFun (LocalizedModule.mk v s) j = 0 := congrFun hx j
        change MulOpposite.op (LocalizedModule.mk (v.val j).unop s) = 0 at hxj
        have hmk : LocalizedModule.mk (v.val j).unop s = (0 : A) := by
          apply MulOpposite.op_injective
          simpa using hxj
        rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hmk
        obtain ⟨u, hu⟩ := hmk
        refine ⟨u, ?_⟩
        apply MulOpposite.unop_injective
        simp only [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_zero]
        have hu' : u.1.1 * (v.val j).unop = 0 := by
          simpa [one_smul, smul_zero, Submonoid.smul_def, Subring.smul_def] using hu
        rw [Subring.mem_center_iff.mp u.1.2 (v.val j).unop]
        exact hu'
      choose uvec huvec using hj
      let U : S := ∏ j : Fin r, uvec j
      rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
      refine ⟨U, CenterOpMod.ext ?_⟩
      ext j
      simp only [one_smul, smul_zero]
      change MulOpposite.op U.1.1 • v.val j = 0
      have hU : U = (∏ k ∈ Finset.univ.erase j, uvec k) * uvec j :=
        (Finset.prod_erase_mul Finset.univ uvec (Finset.mem_univ j)).symm
      rw [hU]
      simp only [Submonoid.coe_mul, Subring.coe_mul, MulOpposite.op_mul, mul_smul]
      rw [center_op_smul_comm (uvec j).1, huvec j, smul_zero]
  have hsurj : Function.Surjective toFun := by
    intro w
    have hpick : ∀ j : Fin r, ∃ (a : R) (s : S), (w j).unop = LocalizedModule.mk a s := by
      intro j
      induction h : (w j).unop using LocalizedModule.induction_on with
      | h a s => exact ⟨a, s, rfl⟩
    choose avec svec hsvec using hpick
    let s : S := ∏ j : Fin r, svec j
    let sdiv : Fin r → S := fun j => ∏ k ∈ Finset.univ.erase j, svec k
    let v : Fin r → Rᵐᵒᵖ := fun j => MulOpposite.op ((sdiv j).1.1 * avec j)
    refine ⟨LocalizedModule.mk ⟨v⟩ s, ?_⟩
    ext j
    apply MulOpposite.unop_injective
    change LocalizedModule.mk ((sdiv j).1.1 * avec j) s = (w j).unop
    rw [hsvec j, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    have hsj : sdiv j * svec j = s := Finset.prod_erase_mul Finset.univ svec (Finset.mem_univ j)
    simp only [one_smul, Submonoid.smul_def, Subring.smul_def, smul_eq_mul]
    rw [← mul_assoc, ← Subring.mem_center_iff.mp (svec j).1.2 (sdiv j).1.1]
    have hsj' : (sdiv j).1.1 * (svec j).1.1 = s.1.1 := congrArg (fun t : S => t.1.1) hsj
    rw [hsj']
  exact LinearEquiv.ofBijective toFun ⟨hinj, hsurj⟩

end CentralLocalization

section LocalizedRingProperties

private lemma isNoetherianRing_localized {R : Type} [Ring R] [IsNoetherianRing R]
    (S : Submonoid (Subring.center R)) :
    IsNoetherianRing (LocalizedModule S R) := by
  classical
  let A := LocalizedModule S R
  rw [isNoetherianRing_iff]
  refine ⟨fun L => ?_⟩
  let L₀ : Submodule R R :=
    { carrier := {r : R | LocalizedModule.mk r (1 : S) ∈ L}
      add_mem' := fun {a b} ha hb => by
        have hadd : (LocalizedModule.mk (a + b) (1 : S) : A) =
            LocalizedModule.mk a 1 + LocalizedModule.mk b 1 := by
          rw [LocalizedModule.mk_add_mk]; simp
        change LocalizedModule.mk (a + b) (1 : S) ∈ L
        rw [hadd]
        exact L.add_mem ha hb
      zero_mem' := by
        change LocalizedModule.mk (0 : R) (1 : S) ∈ L
        rw [LocalizedModule.zero_mk]
        exact L.zero_mem
      smul_mem' := fun r {a} ha => by
        have hmul : (LocalizedModule.mk (r * a) (1 : S) : A) =
            LocalizedModule.mk r 1 * LocalizedModule.mk a 1 := by
          rw [LocalizedModule.mk_mul_mk, mul_one]
        change LocalizedModule.mk (r * a) (1 : S) ∈ L
        rw [hmul]
        exact L.smul_mem (LocalizedModule.mk r 1) ha }
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian L₀)
  refine ⟨s.image (fun r => LocalizedModule.mk r (1 : S)), ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨r, hr, rfl⟩ := hx
    have hrL₀ : r ∈ L₀ := by
      rw [← hs]
      exact Submodule.subset_span (Finset.mem_coe.mpr hr)
    exact hrL₀
  · intro x hx
    induction x using LocalizedModule.induction_on with
    | h r t =>
      have h1 : (LocalizedModule.mk r (1 : S) : A) ∈ L := by
        have heq : (LocalizedModule.mk r (1 : S) : A) =
            LocalizedModule.mk (t.1.1 : R) 1 * LocalizedModule.mk r t := by
          rw [LocalizedModule.mk_mul_mk, one_mul, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp [Submonoid.smul_def, Subring.smul_def]
        rw [heq]
        exact L.smul_mem _ hx
      have hrL₀ : r ∈ Submodule.span R (s : Set R) := hs.symm ▸ h1
      have hmk1 : (LocalizedModule.mk r (1 : S) : A) ∈
          Submodule.span A ((s.image (fun r => LocalizedModule.mk r (1 : S)) : Finset A) : Set A) := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hrL₀
        · intro a ha
          exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
        · rw [LocalizedModule.zero_mk]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb
          have hadd : (LocalizedModule.mk (a + b) (1 : S) : A) =
              LocalizedModule.mk a 1 + LocalizedModule.mk b 1 := by
            rw [LocalizedModule.mk_add_mk]; simp
          rw [hadd]
          exact Submodule.add_mem _ ha hb
        · intro c a _ ha
          have hmul : (LocalizedModule.mk (c * a) (1 : S) : A) =
              LocalizedModule.mk c 1 * LocalizedModule.mk a 1 := by
            rw [LocalizedModule.mk_mul_mk, mul_one]
          rw [smul_eq_mul, hmul]
          exact Submodule.smul_mem _ _ ha
      have heq : (LocalizedModule.mk r t : A) =
          LocalizedModule.mk (1 : R) t * LocalizedModule.mk r 1 := by
        rw [LocalizedModule.mk_mul_mk, one_mul, mul_one]
      rw [heq]
      exact Submodule.smul_mem _ _ hmk1

private lemma isNoetherianRing_localized_op {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (S : Submonoid (Subring.center R)) :
    IsNoetherianRing (LocalizedModule S R)ᵐᵒᵖ := by
  classical
  let A := LocalizedModule S R
  rw [isNoetherianRing_iff]
  refine ⟨fun L => ?_⟩
  let L₀ : Submodule Rᵐᵒᵖ Rᵐᵒᵖ :=
    { carrier := {a : Rᵐᵒᵖ | MulOpposite.op (LocalizedModule.mk a.unop (1 : S)) ∈ L}
      add_mem' := fun {a b} ha hb => by
        change MulOpposite.op (LocalizedModule.mk (a + b).unop (1 : S)) ∈ L
        have hadd : MulOpposite.op (LocalizedModule.mk (a + b).unop (1 : S) : A) =
            MulOpposite.op (LocalizedModule.mk a.unop 1) + MulOpposite.op (LocalizedModule.mk b.unop 1) := by
          rw [MulOpposite.unop_add, ← MulOpposite.op_add, LocalizedModule.mk_add_mk]
          simp
        rw [hadd]
        exact L.add_mem ha hb
      zero_mem' := by
        change MulOpposite.op (LocalizedModule.mk (0 : Rᵐᵒᵖ).unop (1 : S)) ∈ L
        rw [MulOpposite.unop_zero, LocalizedModule.zero_mk, MulOpposite.op_zero]
        exact L.zero_mem
      smul_mem' := fun r {a} ha => by
        change MulOpposite.op (LocalizedModule.mk (r * a).unop (1 : S)) ∈ L
        have hmul : MulOpposite.op (LocalizedModule.mk (r * a).unop (1 : S) : A) =
            MulOpposite.op (LocalizedModule.mk r.unop 1) * MulOpposite.op (LocalizedModule.mk a.unop 1) := by
          rw [MulOpposite.unop_mul, ← MulOpposite.op_mul, LocalizedModule.mk_mul_mk, mul_one]
        rw [hmul]
        exact L.smul_mem _ ha }
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian L₀)
  refine ⟨s.image (fun a => MulOpposite.op (LocalizedModule.mk a.unop (1 : S))), ?_⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have haL₀ : a ∈ L₀ := by
      rw [← hs]
      exact Submodule.subset_span (Finset.mem_coe.mpr ha)
    exact haL₀
  · intro x hx
    induction x using MulOpposite.rec' with
    | h x =>
      induction x using LocalizedModule.induction_on with
      | h r t =>
        have h1 : MulOpposite.op (LocalizedModule.mk r (1 : S) : A) ∈ L := by
          have heq : MulOpposite.op (LocalizedModule.mk r (1 : S) : A) =
              MulOpposite.op (LocalizedModule.mk (t.1.1 : R) 1) * MulOpposite.op (LocalizedModule.mk r t) := by
            rw [← MulOpposite.op_mul, LocalizedModule.mk_mul_mk, mul_one]
            apply congrArg MulOpposite.op
            rw [LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp only [one_smul, Submonoid.smul_def, Subring.smul_def, smul_eq_mul]
            rw [Subring.mem_center_iff.mp t.1.2 r]
          rw [heq]
          exact L.smul_mem _ hx
        have hrL₀ : MulOpposite.op r ∈ Submodule.span Rᵐᵒᵖ (s : Set Rᵐᵒᵖ) := hs.symm ▸ h1
        have hmk1 : MulOpposite.op (LocalizedModule.mk r (1 : S) : A) ∈
            Submodule.span Aᵐᵒᵖ
              ((s.image (fun a => MulOpposite.op (LocalizedModule.mk a.unop (1 : S))) : Finset Aᵐᵒᵖ) : Set Aᵐᵒᵖ) := by
          have hgen : ∀ a ∈ Submodule.span Rᵐᵒᵖ (s : Set Rᵐᵒᵖ),
              MulOpposite.op (LocalizedModule.mk a.unop (1 : S) : A) ∈
              Submodule.span Aᵐᵒᵖ
                ((s.image (fun a => MulOpposite.op (LocalizedModule.mk a.unop (1 : S))) : Finset Aᵐᵒᵖ) : Set Aᵐᵒᵖ) := by
            intro a ha
            refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
            · intro b hb
              exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb))
            · rw [MulOpposite.unop_zero, LocalizedModule.zero_mk, MulOpposite.op_zero]
              exact Submodule.zero_mem _
            · intro a₁ a₂ _ _ h₁ h₂
              have hadd : MulOpposite.op (LocalizedModule.mk (a₁ + a₂).unop (1 : S) : A) =
                  MulOpposite.op (LocalizedModule.mk a₁.unop 1) +
                  MulOpposite.op (LocalizedModule.mk a₂.unop 1) := by
                rw [MulOpposite.unop_add, ← MulOpposite.op_add, LocalizedModule.mk_add_mk]; simp
              rw [hadd]
              exact Submodule.add_mem _ h₁ h₂
            · intro c b _ hb
              have hmul : MulOpposite.op (LocalizedModule.mk (c * b).unop (1 : S) : A) =
                  MulOpposite.op (LocalizedModule.mk c.unop 1) *
                  MulOpposite.op (LocalizedModule.mk b.unop 1) := by
                rw [MulOpposite.unop_mul, ← MulOpposite.op_mul, LocalizedModule.mk_mul_mk, mul_one]
              rw [smul_eq_mul, hmul]
              exact Submodule.smul_mem _ _ hb
          exact hgen (MulOpposite.op r) hrL₀
        have heq : MulOpposite.op (LocalizedModule.mk r t : A) =
            MulOpposite.op (LocalizedModule.mk (1 : R) t) * MulOpposite.op (LocalizedModule.mk r 1) := by
          rw [← MulOpposite.op_mul, LocalizedModule.mk_mul_mk, mul_one, one_mul]
        rw [heq]
        exact Submodule.smul_mem _ _ hmk1

private lemma module_finite_localized_center {R : Type} [Ring R]
    (hfin : Module.Finite (Subring.center R) R)
    (S : Submonoid (Subring.center R)) :
    Module.Finite (Localization S) (LocalizedModule S R) := by
  classical
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨⟨s.image (fun r => LocalizedModule.mk r (1 : S)), ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  induction x using LocalizedModule.induction_on with
  | h r t =>
    have hr : r ∈ Submodule.span (Subring.center R) (s : Set R) := hs.symm ▸ Submodule.mem_top
    have hmk1 : (LocalizedModule.mk r (1 : S) : LocalizedModule S R) ∈
        Submodule.span (Localization S)
          ((s.image (fun r => LocalizedModule.mk r (1 : S)) : Finset _) : Set _) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
      · intro a ha
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
      · rw [LocalizedModule.zero_mk]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb
        have hadd : (LocalizedModule.mk (a + b) (1 : S) : LocalizedModule S R) =
            LocalizedModule.mk a 1 + LocalizedModule.mk b 1 := by
          rw [LocalizedModule.mk_add_mk]; simp
        rw [hadd]
        exact Submodule.add_mem _ ha hb
      · intro z a _ ha
        have hsmul : (LocalizedModule.mk (z • a) (1 : S) : LocalizedModule S R) =
            (Localization.mk z (1 : S) : Localization S) • (LocalizedModule.mk a (1 : S) : LocalizedModule S R) := by
          rw [LocalizedModule.mk_smul_mk, mul_one]
        rw [hsmul]
        exact Submodule.smul_mem _ _ ha
    have heq : (LocalizedModule.mk r t : LocalizedModule S R) =
        (Localization.mk (1 : Subring.center R) t : Localization S) • (LocalizedModule.mk r (1 : S) : LocalizedModule S R) := by
      rw [LocalizedModule.mk_smul_mk, one_smul (Subring.center R), mul_one]
    rw [heq]
    exact Submodule.smul_mem _ _ hmk1

private lemma loc_smul_mul_left {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    (c : Localization S) (x y : LocalizedModule S R) :
    c • (x * y) = (c • x) * y := by
  induction c using Localization.induction_on with
  | H p =>
    rcases p with ⟨z, s₀⟩
    induction x, y using LocalizedModule.induction_on₂ with
    | h r₁ r₂ s₁ s₂ =>
      rw [LocalizedModule.mk_mul_mk, LocalizedModule.mk_smul_mk, LocalizedModule.mk_smul_mk,
        LocalizedModule.mk_mul_mk, mul_assoc]
      congr 1
      change z.1 * (r₁ * r₂) = (z.1 * r₁) * r₂
      rw [mul_assoc]

private lemma loc_smul_mul_right {R : Type} [Ring R] (S : Submonoid (Subring.center R))
    (c : Localization S) (x y : LocalizedModule S R) :
    c • (x * y) = x * (c • y) := by
  induction c using Localization.induction_on with
  | H p =>
    rcases p with ⟨z, s₀⟩
    induction x, y using LocalizedModule.induction_on₂ with
    | h r₁ r₂ s₁ s₂ =>
      rw [LocalizedModule.mk_mul_mk, LocalizedModule.mk_smul_mk, LocalizedModule.mk_smul_mk,
        LocalizedModule.mk_mul_mk]
      have hmul : z.1 * (r₁ * r₂) = r₁ * (z.1 * r₂) := by
        rw [← mul_assoc, ← Subring.mem_center_iff.mp z.2 r₁, mul_assoc]
      have hs : s₀ * (s₁ * s₂) = s₁ * (s₀ * s₂) := by
        rw [← mul_assoc, mul_comm s₀ s₁, mul_assoc]
      change LocalizedModule.mk (z.1 * (r₁ * r₂)) (s₀ * (s₁ * s₂)) =
        LocalizedModule.mk (r₁ * (z.1 * r₂)) (s₁ * (s₀ * s₂))
      rw [hmul, hs]

private lemma mem_jacobson_of_mem_maximal {R : Type} [Ring R]
    (hfin : Module.Finite (Subring.center R) R)
    (m : Ideal (Subring.center R)) [m.IsMaximal]
    {z : Subring.center R} (hz : z ∈ m) :
    LocalizedModule.mk (z : R) (1 : m.primeCompl) ∈ Ring.jacobson (LocalizedModule m.primeCompl R) := by
  let Z := Subring.center R
  let S := m.primeCompl
  let A := LocalizedModule S R
  let Zm := Localization.AtPrime m
  have hfinA : Module.Finite Zm A := module_finite_localized_center hfin S
  have hzJ : (Localization.mk z (1 : S) : Zm) ∈ Ring.jacobson Zm := by
    rw [mem_jacobson_iff_isUnit]
    intro c
    induction c using Localization.induction_on with
    | H p =>
      rcases p with ⟨a, s⟩
      have h1 : (1 : Zm) - Localization.mk a s * Localization.mk z 1 =
          Localization.mk ((s : Z) - a * z) s := by
        symm
        rw [eq_sub_iff_add_eq, Localization.mk_mul, mul_one, Localization.add_mk_self,
          sub_add_cancel, Localization.mk_self]
      rw [h1]
      have hnotm : (s : Z) - a * z ∉ m := by
        intro hmem
        have hs : (s : Z) ∈ m := by
          have : (s : Z) = ((s : Z) - a * z) + a * z := by abel
          rw [this]
          exact m.add_mem hmem (m.mul_mem_left a hz)
        exact s.2 hs
      refine ⟨⟨Localization.mk ((s : Z) - a * z) s,
        Localization.mk (s : Z) ⟨(s : Z) - a * z, hnotm⟩, ?_, ?_⟩, rfl⟩
      · rw [Localization.mk_mul, ← Localization.mk_self (1 : S)]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp [mul_comm]
      · rw [Localization.mk_mul, ← Localization.mk_self (1 : S)]
        rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        refine ⟨1, ?_⟩
        simp [mul_comm]
  rw [mem_jacobson_iff_isUnit]
  intro y
  let u : A := 1 - y * LocalizedModule.mk (z : R) 1
  have hmul_z : ∀ x : A, x * LocalizedModule.mk (z : R) (1 : S) = (Localization.mk z 1 : Zm) • x := by
    intro x
    induction x using LocalizedModule.induction_on with
    | h r s =>
      rw [LocalizedModule.mk_mul_mk, LocalizedModule.mk_smul_mk, mul_one, one_mul]
      change LocalizedModule.mk (r * z.1) s = LocalizedModule.mk (z.1 * r) s
      rw [Subring.mem_center_iff.mp z.2 r]
  have hleft : ∃ v : A, v * u = 1 := by
    let L : Submodule Zm A :=
      { carrier := {w : A | ∃ x : A, x * u = w}
        add_mem' := fun {w₁ w₂} ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => ⟨x₁ + x₂, by rw [add_mul, hx₁, hx₂]⟩
        zero_mem' := ⟨0, zero_mul u⟩
        smul_mem' := fun c {w} ⟨x, hx⟩ => ⟨c • x, by rw [← loc_smul_mul_left, hx]⟩ }
    let Q := A ⧸ L
    have hQfg : (⊤ : Submodule Zm Q).FG := Module.Finite.fg_top
    have hQle : (⊤ : Submodule Zm Q) ≤ Ring.jacobson Zm • (⊤ : Submodule Zm Q) := by
      intro q _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L q
      have hdecomp : x = x * u + (Localization.mk z (1 : S) : Zm) • (x * y) := by
        dsimp only [u]
        rw [mul_sub, mul_one, ← mul_assoc, hmul_z]
        abel
      have hq : L.mkQ x = (Localization.mk z (1 : S) : Zm) • L.mkQ (x * y) := by
        conv_lhs => rw [hdecomp]
        rw [map_add, map_smul]
        have h0 : L.mkQ (x * u) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr ⟨x, rfl⟩
        rw [h0, zero_add]
      change L.mkQ x ∈ Ring.jacobson Zm • (⊤ : Submodule Zm Q)
      rw [hq]
      exact Submodule.smul_mem_smul hzJ Submodule.mem_top
    have hQbot : (⊤ : Submodule Zm Q) = ⊥ := hQfg.eq_bot_of_le_jacobson_smul hQle
    have h1Q : L.mkQ (1 : A) = 0 := by
      have : L.mkQ (1 : A) ∈ (⊥ : Submodule Zm Q) := hQbot ▸ Submodule.mem_top
      exact this
    exact (Submodule.Quotient.mk_eq_zero L).mp h1Q
  have hright : ∃ w : A, u * w = 1 := by
    let L : Submodule Zm A :=
      { carrier := {w : A | ∃ x : A, u * x = w}
        add_mem' := fun {w₁ w₂} ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ => ⟨x₁ + x₂, by rw [mul_add, hx₁, hx₂]⟩
        zero_mem' := ⟨0, mul_zero u⟩
        smul_mem' := fun c {w} ⟨x, hx⟩ => ⟨c • x, by rw [← loc_smul_mul_right, hx]⟩ }
    let Q := A ⧸ L
    have hQfg : (⊤ : Submodule Zm Q).FG := Module.Finite.fg_top
    have hQle : (⊤ : Submodule Zm Q) ≤ Ring.jacobson Zm • (⊤ : Submodule Zm Q) := by
      intro q _
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L q
      have hcomm : y * LocalizedModule.mk (z : R) (1 : S) * x =
          (Localization.mk z (1 : S) : Zm) • (y * x) := by
        rw [hmul_z, loc_smul_mul_left]
      have hdecomp : x = u * x + (Localization.mk z (1 : S) : Zm) • (y * x) := by
        dsimp only [u]
        rw [sub_mul, one_mul, hcomm]
        abel
      have hq : L.mkQ x = (Localization.mk z (1 : S) : Zm) • L.mkQ (y * x) := by
        conv_lhs => rw [hdecomp]
        rw [map_add, map_smul]
        have h0 : L.mkQ (u * x) = 0 := (Submodule.Quotient.mk_eq_zero L).mpr ⟨x, rfl⟩
        rw [h0, zero_add]
      change L.mkQ x ∈ Ring.jacobson Zm • (⊤ : Submodule Zm Q)
      rw [hq]
      exact Submodule.smul_mem_smul hzJ Submodule.mem_top
    have hQbot : (⊤ : Submodule Zm Q) = ⊥ := hQfg.eq_bot_of_le_jacobson_smul hQle
    have h1Q : L.mkQ (1 : A) = 0 := by
      have : L.mkQ (1 : A) ∈ (⊥ : Submodule Zm Q) := hQbot ▸ Submodule.mem_top
      exact this
    exact (Submodule.Quotient.mk_eq_zero L).mp h1Q
  obtain ⟨v, hv⟩ := hleft
  obtain ⟨w, hw⟩ := hright
  have hvw : v = w := by
    calc v = v * 1 := (mul_one v).symm
      _ = v * (u * w) := by rw [hw]
      _ = (v * u) * w := (mul_assoc v u w).symm
      _ = 1 * w := by rw [hv]
      _ = w := one_mul w
  rw [← hvw] at hw
  exact ⟨⟨u, v, hw, hv⟩, rfl⟩

private lemma isSemisimpleRing_localized_quotient_jacobson {R : Type} [Ring R]
    (hfin : Module.Finite (Subring.center R) R)
    (m : Ideal (Subring.center R)) [m.IsMaximal] :
    IsSemisimpleRing (LocalizedModule m.primeCompl R ⧸ Ring.jacobson (LocalizedModule m.primeCompl R)) := by
  classical
  let Z := Subring.center R
  let S := m.primeCompl
  let A := LocalizedModule S R
  let J := Ring.jacobson A
  let Q := A ⧸ J
  let K := Z ⧸ m
  let : Field K := Ideal.Quotient.field m
  let φ : Z →+* Q :=
    { toFun := fun z => Ideal.Quotient.mk J (LocalizedModule.mk (z : R) 1)
      map_one' := by
        change Ideal.Quotient.mk J (LocalizedModule.mk (1 : R) (1 : S)) = 1
        rw [loc_mk_one S, map_one]
      map_mul' := fun z₁ z₂ => by
        change Ideal.Quotient.mk J (LocalizedModule.mk (z₁.1 * z₂.1) (1 : S)) =
          Ideal.Quotient.mk J (LocalizedModule.mk z₁.1 1) *
          Ideal.Quotient.mk J (LocalizedModule.mk z₂.1 1)
        rw [← map_mul, LocalizedModule.mk_mul_mk, mul_one]
      map_zero' := by
        change Ideal.Quotient.mk J (LocalizedModule.mk (0 : R) (1 : S)) = 0
        rw [LocalizedModule.zero_mk, map_zero]
      map_add' := fun z₁ z₂ => by
        change Ideal.Quotient.mk J (LocalizedModule.mk (z₁.1 + z₂.1) (1 : S)) =
          Ideal.Quotient.mk J (LocalizedModule.mk z₁.1 1) +
          Ideal.Quotient.mk J (LocalizedModule.mk z₂.1 1)
        rw [← map_add, LocalizedModule.mk_add_mk]
        simp }
  have hmker : m ≤ RingHom.ker φ := fun z hz =>
    (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_jacobson_of_mem_maximal hfin m hz)
  let ψ : K →+* Q := Ideal.Quotient.lift m φ hmker
  let : Module K Q := Module.compHom Q ψ
  have hfinKQ : Module.Finite K Q := by
    obtain ⟨sR, hsR⟩ := hfin.fg_top
    refine ⟨⟨sR.image (fun r => Ideal.Quotient.mk J (LocalizedModule.mk r (1 : S))), ?_⟩⟩
    rw [eq_top_iff]
    intro q _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    induction a using LocalizedModule.induction_on with
    | h r t =>
      obtain ⟨b, u, hu, hbu⟩ := (inferInstance : m.IsMaximal).exists_inv t.2
      have hdiff : (LocalizedModule.mk r t : A) - LocalizedModule.mk (b.1 * r) 1 ∈ J := by
        have h1 : (LocalizedModule.mk r t : A) - LocalizedModule.mk (b.1 * r) 1 =
            LocalizedModule.mk r t * LocalizedModule.mk (u : R) 1 := by
          rw [LocalizedModule.mk_mul_mk, mul_one, sub_eq_add_neg, ← LocalizedModule.mk_neg,
            LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [one_smul, mul_one, Submonoid.smul_def, Subring.smul_def]
          have hu_eq : (u : R) = 1 - b.1 * t.1.1 := by
            have h1' : (b * t.1 + u : Z) = 1 := hbu
            have h2' : (u : Z) = 1 - b * t.1 := eq_sub_of_add_eq' h1'
            exact congrArg Subtype.val h2'
          rw [hu_eq, mul_sub, mul_one]
          change t.1.1 * (r + t.1.1 * -(b.1 * r)) = t.1.1 * (r - r * (b.1 * t.1.1))
          congr 1
          rw [mul_neg, ← mul_assoc, ← Subring.mem_center_iff.mp t.1.2 b.1, mul_assoc,
            ← Subring.mem_center_iff.mp t.1.2 r, ← mul_assoc, ← Subring.mem_center_iff.mp b.2 r,
            mul_assoc, sub_eq_add_neg]
        rw [h1]
        exact J.smul_mem _ (mem_jacobson_of_mem_maximal hfin m hu)
      have hqeq : Ideal.Quotient.mk J (LocalizedModule.mk r t) =
          Ideal.Quotient.mk J (LocalizedModule.mk (b.1 * r) 1) :=
        Ideal.Quotient.eq.mpr hdiff
      rw [hqeq]
      have hmem : b.1 * r ∈ Submodule.span Z (sR : Set R) := hsR.symm ▸ Submodule.mem_top
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
      · intro x hx
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
      · rw [LocalizedModule.zero_mk, map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        have hadd : (LocalizedModule.mk (x + y) (1 : S) : A) =
            LocalizedModule.mk x 1 + LocalizedModule.mk y 1 := by
          rw [LocalizedModule.mk_add_mk]; simp
        rw [hadd, map_add]
        exact Submodule.add_mem _ hx hy
      · intro z x _ hx
        have hsmul : Ideal.Quotient.mk J (LocalizedModule.mk (z • x) (1 : S)) =
            (Ideal.Quotient.mk m z : K) • Ideal.Quotient.mk J (LocalizedModule.mk x 1) := by
          change Ideal.Quotient.mk J (LocalizedModule.mk (z.1 * x) 1) =
            Ideal.Quotient.mk J (LocalizedModule.mk z.1 1) * Ideal.Quotient.mk J (LocalizedModule.mk x 1)
          rw [← map_mul, LocalizedModule.mk_mul_mk, mul_one]
        rw [hsmul]
        exact Submodule.smul_mem _ _ hx
  have : IsArtinian K Q := inferInstance
  have hwfK : WellFoundedLT (Submodule K Q) := ⟨(isArtinian_iff K Q).mp inferInstance⟩
  let toK : Submodule Q Q → Submodule K Q := fun I =>
    { carrier := I
      add_mem' := I.add_mem
      zero_mem' := I.zero_mem
      smul_mem' := fun k _ hx => I.smul_mem (ψ k) hx }
  have hstrict : StrictMono toK := by
    intro I₁ I₂ hI
    refine lt_of_le_of_ne (fun x hx => hI.le hx) fun heq => hI.ne ?_
    ext x
    exact SetLike.ext_iff.mp heq x
  have hwfQ : WellFoundedLT (Submodule Q Q) := hstrict.wellFoundedLT
  have : IsArtinianRing Q := (isArtinian_iff Q Q).mpr hwfQ.wf
  exact IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson A)

private structure RestMod (R : Type) [Ring R] (S : Submonoid (Subring.center R))
    (V : Type) [AddCommGroup V] [Module (LocalizedModule S R) V] : Type where
  val : V

namespace RestMod

variable {R : Type} [Ring R] {S : Submonoid (Subring.center R)}
  {V : Type} [AddCommGroup V] [Module (LocalizedModule S R) V]

private lemma ext {x y : RestMod R S V} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : AddCommGroup (RestMod R S V) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  add_assoc a b c := ext (add_assoc _ _ _)
  zero_add a := ext (zero_add _)
  add_zero a := ext (add_zero _)
  nsmul_zero a := ext (zero_smul ℕ a.val)
  nsmul_succ n a := ext (by change (n + 1) • a.val = n • a.val + a.val; rw [succ_nsmul])
  zsmul_zero' a := ext (zero_smul ℤ a.val)
  zsmul_succ' n a := ext (by
    change (Int.ofNat n.succ) • a.val = (Int.ofNat n) • a.val + a.val
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl)
  zsmul_neg' n a := ext (by
    change (Int.negSucc n) • a.val = -((Int.ofNat n.succ) • a.val)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ])
  neg_add_cancel a := ext (neg_add_cancel _)
  add_comm a b := ext (add_comm _ _)

private instance : Module R (RestMod R S V) where
  smul r x := ⟨(LocalizedModule.mk r (1 : S) : LocalizedModule S R) • x.val⟩
  one_smul x := ext (by
    change (LocalizedModule.mk (1 : R) (1 : S) : LocalizedModule S R) • x.val = x.val
    rw [loc_mk_one S, one_smul])
  mul_smul r₁ r₂ x := ext (by
    change (LocalizedModule.mk (r₁ * r₂) (1 : S) : LocalizedModule S R) • x.val =
      (LocalizedModule.mk r₁ 1 : LocalizedModule S R) •
        ((LocalizedModule.mk r₂ 1 : LocalizedModule S R) • x.val)
    rw [← mul_smul, LocalizedModule.mk_mul_mk, mul_one])
  smul_zero r := ext (smul_zero _)
  smul_add r x y := ext (smul_add _ x.val y.val)
  add_smul r₁ r₂ x := ext (by
    change (LocalizedModule.mk (r₁ + r₂) (1 : S) : LocalizedModule S R) • x.val =
      (LocalizedModule.mk r₁ 1 : LocalizedModule S R) • x.val +
      (LocalizedModule.mk r₂ 1 : LocalizedModule S R) • x.val
    rw [← add_smul, LocalizedModule.mk_add_mk]
    simp)
  zero_smul x := ext (by
    change (LocalizedModule.mk (0 : R) (1 : S) : LocalizedModule S R) • x.val = 0
    rw [LocalizedModule.zero_mk, zero_smul])

end RestMod

private lemma simple_annihilated_by_jacobson {A V : Type} [Ring A] [AddCommGroup V] [Module A V]
    [IsSimpleModule A V] {x : A} (hx : x ∈ Ring.jacobson A) (v : V) : x • v = 0 := by
  by_cases hv : v = 0
  · rw [hv, smul_zero]
  · let f : A →ₗ[A] V := LinearMap.toSpanSingleton A V v
    have hrange : LinearMap.range f = ⊤ := by
      rcases (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.range f)) with hbot | htop
      · exfalso
        have hmem : v ∈ LinearMap.range f := ⟨1, by simp [f]⟩
        rw [hbot] at hmem
        exact hv hmem
      · exact htop
    have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp hrange
    let K : Ideal A := LinearMap.ker f
    have hmax : K.IsMaximal := by
      let e : (A ⧸ K) ≃ₗ[A] V := LinearMap.quotKerEquivOfSurjective f hsurj
      have : IsSimpleModule A (A ⧸ K) := IsSimpleModule.congr e
      exact Ideal.isMaximal_def.mpr (isSimpleModule_iff_isCoatom.mp inferInstance)
    have : K.IsMaximal := hmax
    have hmem : x ∈ K := Ring.jacobson_le_of_isMaximal K hx
    exact hmem

private lemma simple_localized_projDim_le {R : Type} [Ring R]
    (hfin : Module.Finite (Subring.center R) R)
    (m : Ideal (Subring.center R)) [m.IsMaximal] (n : ℕ)
    (hsimp : ∀ (S : Type) [AddCommGroup S] [Module R S] [IsSimpleModule R S],
      projDim R (ModuleCat.of R S) ≤ (n : ℕ∞))
    (V : Type) [AddCommGroup V] [Module (LocalizedModule m.primeCompl R) V]
    [IsSimpleModule (LocalizedModule m.primeCompl R) V] :
    projDim (LocalizedModule m.primeCompl R) (ModuleCat.of (LocalizedModule m.primeCompl R) V) ≤ (n : ℕ∞) := by
  let Z := Subring.center R
  let S := m.primeCompl
  let A := LocalizedModule S R
  have hvan : ∀ z ∈ m, ∀ v : V, (LocalizedModule.mk (z : R) (1 : S) : A) • v = 0 := fun z hz v =>
    simple_annihilated_by_jacobson (mem_jacobson_of_mem_maximal hfin m hz) v
  have hact_eq : ∀ (r : R) (t : S), ∃ r' : R, ∀ v : V,
      (LocalizedModule.mk r t : A) • v = (LocalizedModule.mk r' 1 : A) • v := by
    intro r t
    obtain ⟨b, u, hu, hbu⟩ := (inferInstance : m.IsMaximal).exists_inv t.2
    refine ⟨b.1 * r, fun v => ?_⟩
    have hdiff : (LocalizedModule.mk r t : A) - LocalizedModule.mk (b.1 * r) 1 =
        LocalizedModule.mk r t * LocalizedModule.mk (u : R) 1 := by
      rw [LocalizedModule.mk_mul_mk, mul_one, sub_eq_add_neg, ← LocalizedModule.mk_neg,
        LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, mul_one, Submonoid.smul_def, Subring.smul_def]
      have hu_eq : (u : R) = 1 - b.1 * t.1.1 := by
        have h2' : (u : Z) = 1 - b * t.1 := eq_sub_of_add_eq' hbu
        exact congrArg Subtype.val h2'
      rw [hu_eq, mul_sub, mul_one]
      change t.1.1 * (r + t.1.1 * -(b.1 * r)) = t.1.1 * (r - r * (b.1 * t.1.1))
      congr 1
      rw [mul_neg, ← mul_assoc, ← Subring.mem_center_iff.mp t.1.2 b.1, mul_assoc,
        ← Subring.mem_center_iff.mp t.1.2 r, ← mul_assoc, ← Subring.mem_center_iff.mp b.2 r,
        mul_assoc, sub_eq_add_neg]
    apply sub_eq_zero.mp
    rw [← sub_smul, hdiff, mul_smul, hvan u hu v, smul_zero]
  have hSimpleR : IsSimpleModule R (RestMod R S V) := by
    have : Nontrivial (Submodule R (RestMod R S V)) := by
      have : Nontrivial V := IsSimpleModule.nontrivial A V
      obtain ⟨v₁, v₂, hne⟩ := (inferInstance : Nontrivial V)
      refine ⟨⟨⊥, ⊤, fun hbot => ?_⟩⟩
      have h1 : (⟨v₁⟩ : RestMod R S V) = ⟨v₂⟩ := by
        have h1' : (⟨v₁⟩ : RestMod R S V) ∈ (⊥ : Submodule R (RestMod R S V)) := hbot ▸ Submodule.mem_top
        have h2' : (⟨v₂⟩ : RestMod R S V) ∈ (⊥ : Submodule R (RestMod R S V)) := hbot ▸ Submodule.mem_top
        exact h1'.trans h2'.symm
      exact hne (congrArg RestMod.val h1)
    refine { eq_bot_or_eq_top := fun N => ?_ }
    let NA : Submodule A V :=
      { carrier := {v : V | (⟨v⟩ : RestMod R S V) ∈ N}
        add_mem' := fun {v₁ v₂} h₁ h₂ => N.add_mem h₁ h₂
        zero_mem' := N.zero_mem
        smul_mem' := fun a {v} hv => by
          induction a using LocalizedModule.induction_on with
          | h r t =>
            obtain ⟨r', hr'⟩ := hact_eq r t
            change (⟨(LocalizedModule.mk r t : A) • v⟩ : RestMod R S V) ∈ N
            rw [hr' v]
            exact N.smul_mem r' hv }
    rcases IsSimpleOrder.eq_bot_or_eq_top NA with hbot | htop
    · left
      rw [eq_bot_iff]
      intro ⟨v⟩ hv
      have hv0 : v ∈ (⊥ : Submodule A V) := hbot ▸ hv
      exact RestMod.ext hv0
    · right
      rw [eq_top_iff]
      intro ⟨v⟩ _
      have hv' : v ∈ NA := htop.symm ▸ Submodule.mem_top
      exact hv'
  have hpdR : HasProjectiveDimensionLE (ModuleCat.of R (RestMod R S V)) n :=
    (projDim_le_iff _ n).mp (hsimp (RestMod R S V))
  have hpdLoc : HasProjectiveDimensionLE (ModuleCat.of A (LocL R S (RestMod R S V))) n :=
    locL_hasProjectiveDimensionLE S n (ModuleCat.of R (RestMod R S V)) hpdR
  let toV : LocL R S (RestMod R S V) →ₗ[A] V :=
    { toFun := fun x => LocalizedModule.liftOn x
        (fun p => (LocalizedModule.mk (1 : R) p.2 : A) • p.1.val.val) (by
          rintro ⟨⟨⟨v₁⟩⟩, s₁⟩ ⟨⟨⟨v₂⟩⟩, s₂⟩ ⟨u, hu⟩
          have hval : (LocalizedModule.mk (u.1.1 : R) 1 : A) •
              ((LocalizedModule.mk (s₂.1.1 : R) 1 : A) • v₁) =
              (LocalizedModule.mk (u.1.1 : R) 1 : A) •
              ((LocalizedModule.mk (s₁.1.1 : R) 1 : A) • v₂) :=
            congrArg (fun c : CenterMod R (RestMod R S V) => c.val.val) hu
          have hmul := congrArg (fun v : V => (LocalizedModule.mk (1 : R) (u * s₁ * s₂) : A) • v) hval
          have hsimpL : (LocalizedModule.mk (1 : R) (u * s₁ * s₂) : A) •
              ((LocalizedModule.mk (u.1.1 : R) 1 : A) • ((LocalizedModule.mk (s₂.1.1 : R) 1 : A) • v₁)) =
              (LocalizedModule.mk (1 : R) s₁ : A) • v₁ := by
            rw [← mul_smul, ← mul_smul, LocalizedModule.mk_mul_mk, LocalizedModule.mk_mul_mk]
            congr 1
            rw [LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp only [one_smul, one_mul, mul_one, Submonoid.smul_def, Subring.smul_def,
              Submonoid.coe_mul, Subring.coe_mul, smul_eq_mul]
            change ((s₁ * (u * s₂) : Z) : R) = ((u * s₁ * s₂ : Z) : R)
            congr 1; ring
          have hsimpR : (LocalizedModule.mk (1 : R) (u * s₁ * s₂) : A) •
              ((LocalizedModule.mk (u.1.1 : R) 1 : A) • ((LocalizedModule.mk (s₁.1.1 : R) 1 : A) • v₂)) =
              (LocalizedModule.mk (1 : R) s₂ : A) • v₂ := by
            rw [← mul_smul, ← mul_smul, LocalizedModule.mk_mul_mk, LocalizedModule.mk_mul_mk]
            congr 1
            rw [LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp only [one_smul, one_mul, mul_one, Submonoid.smul_def, Subring.smul_def,
              Submonoid.coe_mul, Subring.coe_mul, smul_eq_mul]
            change ((s₂ * (u * s₁) : Z) : R) = ((u * s₁ * s₂ : Z) : R)
            congr 1; ring
          rw [hsimpL, hsimpR] at hmul
          exact hmul)
      map_add' := fun x y => by
        induction x, y using LocalizedModule.induction_on₂ with
        | h v₁ v₂ s₁ s₂ =>
          change LocalizedModule.liftOn (LocalizedModule.mk v₁ s₁ + LocalizedModule.mk v₂ s₂) _ _ = _
          rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk]
          change (LocalizedModule.mk (1 : R) (s₁ * s₂) : A) •
            ((LocalizedModule.mk s₂.1.1 1 : A) • v₁.val.val +
             (LocalizedModule.mk s₁.1.1 1 : A) • v₂.val.val) =
            (LocalizedModule.mk (1 : R) s₁ : A) • v₁.val.val +
            (LocalizedModule.mk (1 : R) s₂ : A) • v₂.val.val
          rw [smul_add, ← mul_smul, ← mul_smul, LocalizedModule.mk_mul_mk, LocalizedModule.mk_mul_mk]
          congr 1
          · congr 1
            rw [LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp [Submonoid.coe_mul, Subring.coe_mul, Submonoid.smul_def, Subring.smul_def]
          · congr 1
            rw [LocalizedModule.mk_eq]
            refine ⟨1, ?_⟩
            simp only [one_smul, one_mul, mul_one, Submonoid.smul_def, Subring.smul_def,
              Submonoid.coe_mul, Subring.coe_mul, smul_eq_mul]
            change ((s₂ * s₁ : Z) : R) = ((s₁ * s₂ : Z) : R)
            congr 1; ring
      map_smul' := fun a x => by
        induction a using LocalizedModule.induction_on with
        | h r s₁ =>
          induction x using LocalizedModule.induction_on with
          | h v s₂ =>
            change LocalizedModule.liftOn
              (locLSmulAux S (LocalizedModule.mk r s₁) (LocalizedModule.mk v s₂)) _ _ =
              (LocalizedModule.mk r s₁ : A) • ((LocalizedModule.mk (1 : R) s₂ : A) • v.val.val)
            rw [locLSmulAux_mk, LocalizedModule.liftOn_mk]
            change (LocalizedModule.mk (1 : R) (s₁ * s₂) : A) •
              ((LocalizedModule.mk r 1 : A) • v.val.val) =
              (LocalizedModule.mk r s₁ : A) • ((LocalizedModule.mk (1 : R) s₂ : A) • v.val.val)
            rw [← mul_smul, ← mul_smul, LocalizedModule.mk_mul_mk, LocalizedModule.mk_mul_mk,
              one_mul, mul_one, mul_one] }
  let ofV : V →ₗ[A] LocL R S (RestMod R S V) :=
    { toFun := fun v => LocalizedModule.mk ⟨⟨v⟩⟩ 1
      map_add' := fun v₁ v₂ => by
        change LocalizedModule.mk (⟨⟨v₁ + v₂⟩⟩ : CenterMod R (RestMod R S V)) 1 =
          LocalizedModule.mk (⟨⟨v₁⟩⟩ : CenterMod R (RestMod R S V)) 1 +
          LocalizedModule.mk (⟨⟨v₂⟩⟩ : CenterMod R (RestMod R S V)) 1
        rw [LocalizedModule.mk_add_mk, mul_one]
        congr 1
        apply CenterMod.ext; apply RestMod.ext
        change v₁ + v₂ = (LocalizedModule.mk (1 : R) (1 : S) : A) • v₁ +
          (LocalizedModule.mk (1 : R) (1 : S) : A) • v₂
        rw [loc_mk_one S, one_smul, one_smul]
      map_smul' := fun a v => by
        induction a using LocalizedModule.induction_on with
        | h r t =>
          change LocalizedModule.mk (⟨⟨(LocalizedModule.mk r t : A) • v⟩⟩ : CenterMod R (RestMod R S V)) 1 =
            locLSmulAux S (LocalizedModule.mk r t) (LocalizedModule.mk (⟨⟨v⟩⟩ : CenterMod R (RestMod R S V)) 1)
          rw [locLSmulAux_mk, mul_one, LocalizedModule.mk_eq]
          refine ⟨1, CenterMod.ext (RestMod.ext ?_)⟩
          change (LocalizedModule.mk (1 : R) 1 : A) •
            ((LocalizedModule.mk t.1.1 1 : A) • ((LocalizedModule.mk r t : A) • v)) =
            (LocalizedModule.mk (1 : R) 1 : A) •
            ((LocalizedModule.mk (1 : R) 1 : A) • ((LocalizedModule.mk r 1 : A) • v))
          rw [← mul_smul, ← mul_smul, ← mul_smul, ← mul_smul,
            LocalizedModule.mk_mul_mk, LocalizedModule.mk_mul_mk,
            LocalizedModule.mk_mul_mk, LocalizedModule.mk_mul_mk]
          congr 1
          rw [LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp [Submonoid.smul_def, Subring.smul_def] }
  have hret : ModuleCat.ofHom ofV ≫ ModuleCat.ofHom toV = 𝟙 (ModuleCat.of A V) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change (LocalizedModule.mk (1 : R) (1 : S) : A) • v = v
    rw [loc_mk_one S, one_smul]
  have hpdV : HasProjectiveDimensionLE (ModuleCat.of A V) n :=
    hasProjectiveDimensionLE_of_retract (ModuleCat.ofHom ofV) (ModuleCat.ofHom toV) hret n
  exact (projDim_le_iff _ n).mpr hpdV

end LocalizedRingProperties

section LocalToGlobalDescent

private lemma projective_of_locOp_projective {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M] [Module.Finite Rᵐᵒᵖ M]
    (hloc : ∀ (m : Ideal (Subring.center R)) [m.IsMaximal],
      CategoryTheory.Projective (ModuleCat.of (LocalizedModule m.primeCompl R)ᵐᵒᵖ (LocOp R m.primeCompl M))) :
    CategoryTheory.Projective (ModuleCat.of Rᵐᵒᵖ M) := by
  classical
  let Z := Subring.center R
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
  let L := LinearMap.ker f
  have hLfin : Module.Finite Rᵐᵒᵖ L := inferInstance
  obtain ⟨q, pL, hpL⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ L
  let I : Ideal Z :=
    { carrier := {z : Z | ∃ g : M →ₗ[Rᵐᵒᵖ] (Fin r → Rᵐᵒᵖ),
        ∀ x : M, f (g x) = MulOpposite.op (z : R) • x}
      add_mem' := fun {z₁ z₂} ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ =>
        ⟨g₁ + g₂, fun x => by
          change f (g₁ x + g₂ x) = MulOpposite.op (z₁.1 + z₂.1) • x
          rw [map_add, hg₁ x, hg₂ x, MulOpposite.op_add, add_smul]⟩
      zero_mem' := ⟨0, fun x => by simp⟩
      smul_mem' := fun a {z} ⟨g, hg⟩ =>
        ⟨{ toFun := fun x => MulOpposite.op (a : R) • g x
           map_add' := fun x₁ x₂ => by rw [map_add, smul_add]
           map_smul' := fun b x => by
             simp only [RingHom.id_apply]
             rw [map_smul, ← mul_smul, ← mul_smul, ← MulOpposite.op_unop b,
               ← MulOpposite.op_mul, ← MulOpposite.op_mul, Subring.mem_center_iff.mp a.2 b.unop] },
        fun x => by
          change f (MulOpposite.op a.1 • g x) = MulOpposite.op (a.1 * z.1) • x
          rw [map_smul, hg x, ← mul_smul, ← MulOpposite.op_mul,
            Subring.mem_center_iff.mp a.2 z.1]⟩ }
  have h1mem : (1 : Z) ∈ I := by
    by_contra h1not
    have hItop : I ≠ ⊤ := fun htop => h1not (htop.symm ▸ Submodule.mem_top)
    obtain ⟨m, hm, hIle⟩ := Ideal.exists_le_maximal I hItop
    let S := m.primeCompl
    let A := LocalizedModule S R
    have hModPm : Module.Projective Aᵐᵒᵖ (LocOp R S M) :=
      (IsProjective.iff_projective (LocOp R S M)).mpr (hloc m)
    have hfS : Function.Surjective (locOpMap S f) := locOpMap_surjective S f hf
    obtain ⟨σ, hσ⟩ := Module.projective_lifting_property (locOpMap S f) LinearMap.id hfS
    have hpick : ∀ j : Fin r, ∃ (v : Fin r → Rᵐᵒᵖ) (s : S),
        σ (LocalizedModule.mk ⟨f (Pi.single j 1)⟩ 1) = LocalizedModule.mk ⟨v⟩ s := by
      intro j
      induction h : σ (LocalizedModule.mk ⟨f (Pi.single j 1)⟩ 1) using LocalizedModule.induction_on with
      | h v s => exact ⟨v.val, s, rfl⟩
    choose vvec svec hsvec using hpick
    let s₁ : S := ∏ j : Fin r, svec j
    let s1div : Fin r → S := fun j => ∏ k ∈ Finset.univ.erase j, svec k
    have hs1_eq : ∀ j : Fin r, s1div j * svec j = s₁ := fun j =>
      Finset.prod_erase_mul Finset.univ svec (Finset.mem_univ j)
    let g₀ : (Fin r → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin r → Rᵐᵒᵖ) :=
      { toFun := fun w => ∑ j : Fin r, w j • (MulOpposite.op (s1div j).1.1 • vvec j)
        map_add' := fun w₁ w₂ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun a w => by
          simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [smul_eq_mul, mul_smul] }
    have hg₀_loc : ∀ w : Fin r → Rᵐᵒᵖ,
        (LocalizedModule.mk ⟨g₀ w⟩ (1 : S) : LocOp R S (Fin r → Rᵐᵒᵖ)) =
          (MulOpposite.op (LocalizedModule.mk (s₁ : R) (1 : S) : A)) •
            σ (LocalizedModule.mk ⟨f w⟩ (1 : S)) := by
      intro w
      have hw : w = ∑ j : Fin r, w j • Pi.single j (1 : Rᵐᵒᵖ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      have hsingle : ∀ j : Fin r,
          (LocalizedModule.mk ⟨MulOpposite.op (s1div j).1.1 • vvec j⟩ (1 : S) : LocOp R S (Fin r → Rᵐᵒᵖ)) =
            (MulOpposite.op (LocalizedModule.mk (s₁ : R) (1 : S) : A)) •
              σ (LocalizedModule.mk ⟨f (Pi.single j 1)⟩ (1 : S)) := by
        intro j
        rw [hsvec j, locOp_smul_mk, one_mul, LocalizedModule.mk_eq]
        refine ⟨1, CenterOpMod.ext ?_⟩
        change MulOpposite.op (1 : Z).1 • (MulOpposite.op (svec j).1.1 • (MulOpposite.op (s1div j).1.1 • vvec j)) =
          MulOpposite.op (1 : Z).1 • (MulOpposite.op (1 : Z).1 • (MulOpposite.op s₁.1.1 • vvec j))
        simp only [← mul_smul, ← MulOpposite.op_mul]
        congr 2
        have := congrArg (fun x : S => x.1.1) (hs1_eq j)
        simpa [Submonoid.coe_mul, Subring.coe_mul] using this
      have hsum_mk : ∀ (t : Finset (Fin r)),
          (LocalizedModule.mk ⟨∑ j ∈ t, w j • (MulOpposite.op (s1div j).1.1 • vvec j)⟩ (1 : S) :
            LocOp R S (Fin r → Rᵐᵒᵖ)) =
          ∑ j ∈ t, (MulOpposite.op (LocalizedModule.mk (w j).unop (1 : S) : A)) •
            (LocalizedModule.mk ⟨MulOpposite.op (s1div j).1.1 • vvec j⟩ (1 : S) : LocOp R S (Fin r → Rᵐᵒᵖ)) := by
        intro t
        induction t using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          change LocalizedModule.mk (0 : CenterOpMod R (Fin r → Rᵐᵒᵖ)) 1 = 0
          rw [LocalizedModule.zero_mk]
        | @insert j t hjt ih =>
          rw [Finset.sum_insert hjt, Finset.sum_insert hjt, ← ih]
          have hadd : (LocalizedModule.mk ⟨w j • (MulOpposite.op (s1div j).1.1 • vvec j) +
              ∑ k ∈ t, w k • (MulOpposite.op (s1div k).1.1 • vvec k)⟩ 1 :
              LocOp R S (Fin r → Rᵐᵒᵖ)) =
              LocalizedModule.mk ⟨w j • (MulOpposite.op (s1div j).1.1 • vvec j)⟩ 1 +
              LocalizedModule.mk ⟨∑ k ∈ t, w k • (MulOpposite.op (s1div k).1.1 • vvec k)⟩ 1 := by
            rw [LocalizedModule.mk_add_mk]; simp; rfl
          rw [hadd]
          congr 1
          rw [locOp_smul_mk, mul_one, MulOpposite.op_unop]
      have hsum_fw : (LocalizedModule.mk ⟨f w⟩ (1 : S) : LocOp R S M) =
          ∑ j : Fin r, (MulOpposite.op (LocalizedModule.mk (w j).unop (1 : S) : A)) •
            (LocalizedModule.mk ⟨f (Pi.single j 1)⟩ (1 : S) : LocOp R S M) := by
        conv_lhs => rw [hw, map_sum]
        have haux : ∀ (t : Finset (Fin r)),
            (LocalizedModule.mk ⟨∑ j ∈ t, f (w j • Pi.single j (1 : Rᵐᵒᵖ))⟩ (1 : S) : LocOp R S M) =
            ∑ j ∈ t, (MulOpposite.op (LocalizedModule.mk (w j).unop (1 : S) : A)) •
              (LocalizedModule.mk ⟨f (Pi.single j 1)⟩ (1 : S) : LocOp R S M) := by
          intro t
          induction t using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            change LocalizedModule.mk (0 : CenterOpMod R M) 1 = 0
            rw [LocalizedModule.zero_mk]
          | @insert j t hjt ih =>
            rw [Finset.sum_insert hjt, Finset.sum_insert hjt, ← ih]
            have hadd : (LocalizedModule.mk ⟨f (w j • Pi.single j 1) +
                ∑ k ∈ t, f (w k • Pi.single k 1)⟩ 1 : LocOp R S M) =
                LocalizedModule.mk ⟨f (w j • Pi.single j 1)⟩ 1 +
                LocalizedModule.mk ⟨∑ k ∈ t, f (w k • Pi.single k 1)⟩ 1 := by
              rw [LocalizedModule.mk_add_mk]; simp; rfl
            rw [hadd]
            congr 1
            rw [map_smul, locOp_smul_mk, mul_one, MulOpposite.op_unop]
        exact haux Finset.univ
      change (LocalizedModule.mk (⟨∑ j : Fin r, w j • (MulOpposite.op (s1div j).1.1 • vvec j)⟩ :
        CenterOpMod R (Fin r → Rᵐᵒᵖ)) (1 : S) : LocOp R S (Fin r → Rᵐᵒᵖ)) = _
      rw [hsum_mk Finset.univ, hsum_fw, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsingle j, map_smul, ← mul_smul, ← mul_smul, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
        LocalizedModule.mk_mul_mk, LocalizedModule.mk_mul_mk, mul_one,
        ← Subring.mem_center_iff.mp s₁.1.2 (w j).unop]
    have hker_kill : ∀ k : Fin q, ∃ t : S, MulOpposite.op (t : R) • g₀ (pL (Pi.single k 1)).1 = 0 := by
      intro k
      let u := (pL (Pi.single k 1))
      have hfu : f u.1 = 0 := u.2
      have hloc0 : (LocalizedModule.mk ⟨g₀ u.1⟩ 1 : LocOp R S (Fin r → Rᵐᵒᵖ)) = 0 := by
        rw [hg₀_loc u.1, hfu]
        have h0 : (LocalizedModule.mk ⟨(0 : M)⟩ 1 : LocOp R S M) = 0 := LocalizedModule.zero_mk 1
        rw [h0, map_zero, smul_zero]
      rw [← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hloc0
      obtain ⟨t, ht⟩ := hloc0
      refine ⟨t, ?_⟩
      have := congrArg CenterOpMod.val ht
      simp only [one_smul, smul_zero] at this
      exact this
    choose tvec htvec using hker_kill
    let s₂ : S := ∏ k : Fin q, tvec k
    let g₁0 : (Fin r → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin r → Rᵐᵒᵖ) :=
      { toFun := fun w => MulOpposite.op (s₂ : R) • g₀ w
        map_add' := fun w₁ w₂ => by rw [map_add, smul_add]
        map_smul' := fun a w => by
          simp only [RingHom.id_apply]
          rw [map_smul, ← mul_smul, ← mul_smul, ← MulOpposite.op_unop a,
            ← MulOpposite.op_mul, ← MulOpposite.op_mul, Subring.mem_center_iff.mp s₂.1.2 a.unop] }
    have hg₁0_ker : L ≤ LinearMap.ker g₁0 := by
      intro w hw
      obtain ⟨c, hc⟩ := hpL ⟨w, hw⟩
      have hw_eq : w = ∑ k : Fin q, c k • (pL (Pi.single k 1)).1 := by
        have hc' : c = ∑ k : Fin q, c k • Pi.single k (1 : Rᵐᵒᵖ) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        have h1 : (⟨w, hw⟩ : L) = ∑ k : Fin q, c k • pL (Pi.single k 1) := by
          rw [← hc]
          conv_lhs => rw [hc']
          rw [map_sum]
          refine Finset.sum_congr rfl fun k _ => map_smul pL _ _
        simpa [AddSubmonoidClass.coe_finsetSum] using congrArg Subtype.val h1
      rw [LinearMap.mem_ker, hw_eq, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [map_smul]
      change c k • (MulOpposite.op (s₂ : R) • g₀ (pL (Pi.single k 1)).1) = 0
      have hs₂ : s₂ = (∏ j ∈ Finset.univ.erase k, tvec j) * tvec k :=
        (Finset.prod_erase_mul Finset.univ tvec (Finset.mem_univ k)).symm
      rw [hs₂]
      simp only [Submonoid.coe_mul, Subring.coe_mul, MulOpposite.op_mul, mul_smul]
      rw [center_op_smul_comm (tvec k).1, htvec k, smul_zero, smul_zero]
    let g₁ : M →ₗ[Rᵐᵒᵖ] (Fin r → Rᵐᵒᵖ) :=
      (L.liftQ g₁0 hg₁0_ker).comp (LinearMap.quotKerEquivOfSurjective f hf).symm.toLinearMap
    have hg₁_apply : ∀ w : Fin r → Rᵐᵒᵖ, g₁ (f w) = MulOpposite.op (s₂ : R) • g₀ w := by
      intro w
      have h1 : (LinearMap.quotKerEquivOfSurjective f hf).symm (f w) = Submodule.Quotient.mk w := by
        apply (LinearMap.quotKerEquivOfSurjective f hf).injective
        simp [LinearMap.quotKerEquivOfSurjective]
      change L.liftQ g₁0 hg₁0_ker ((LinearMap.quotKerEquivOfSurjective f hf).symm (f w)) = _
      rw [h1, Submodule.liftQ_apply]
      rfl
    have hsec_kill : ∀ j : Fin r, ∃ w : S,
        MulOpposite.op (w : R) • (f (g₁ (f (Pi.single j 1))) -
          MulOpposite.op ((s₂ * s₁ : S) : R) • f (Pi.single j 1)) = 0 := by
      intro j
      let y := f (Pi.single j 1)
      have hloc_eq : (LocalizedModule.mk ⟨f (g₁ y)⟩ 1 : LocOp R S M) =
          LocalizedModule.mk ⟨MulOpposite.op ((s₂ * s₁ : S) : R) • y⟩ 1 := by
        rw [hg₁_apply]
        have h1 : (LocalizedModule.mk ⟨f (MulOpposite.op (s₂ : R) • g₀ (Pi.single j 1))⟩ (1 : S) : LocOp R S M) =
            locOpMap S f ((MulOpposite.op (LocalizedModule.mk (s₂ : R) (1 : S) : A)) •
              (LocalizedModule.mk (⟨g₀ (Pi.single j 1)⟩ : CenterOpMod R (Fin r → Rᵐᵒᵖ)) (1 : S) :
                LocOp R S (Fin r → Rᵐᵒᵖ))) := by
          rw [locOp_smul_mk, mul_one, locOpMap_mk]
        rw [h1, hg₀_loc, map_smul, map_smul]
        have hσy : locOpMap S f (σ (LocalizedModule.mk ⟨y⟩ 1)) = LocalizedModule.mk ⟨y⟩ 1 :=
          LinearMap.congr_fun hσ (LocalizedModule.mk ⟨y⟩ 1)
        rw [hσy, ← mul_smul, ← MulOpposite.op_mul, LocalizedModule.mk_mul_mk, mul_one,
          locOp_smul_mk, mul_one]
        congr 1
        apply CenterOpMod.ext
        change MulOpposite.op (s₁.1.1 * s₂.1.1) • y = MulOpposite.op (s₂.1.1 * s₁.1.1) • y
        rw [Subring.mem_center_iff.mp s₁.1.2 s₂.1.1]
      rw [LocalizedModule.mk_eq] at hloc_eq
      obtain ⟨w, hw⟩ := hloc_eq
      refine ⟨w, ?_⟩
      have hval := congrArg CenterOpMod.val hw
      simp only [one_smul] at hval
      rw [smul_sub, sub_eq_zero]
      exact hval
    choose wvec hwvec using hsec_kill
    let s₃ : S := ∏ j : Fin r, wvec j
    let s : S := s₃ * (s₂ * s₁)
    have hs_mem : (s : Z) ∈ I := by
      refine ⟨{ toFun := fun x => MulOpposite.op (s₃ : R) • g₁ x
                map_add' := fun x₁ x₂ => by rw [map_add, smul_add]
                map_smul' := fun a x => by
                  simp only [RingHom.id_apply]
                  rw [map_smul, ← mul_smul, ← mul_smul, ← MulOpposite.op_unop a,
                    ← MulOpposite.op_mul, ← MulOpposite.op_mul,
                    Subring.mem_center_iff.mp s₃.1.2 a.unop] }, fun x => ?_⟩
      obtain ⟨v, rfl⟩ := hf x
      have hv : v = ∑ j : Fin r, v j • Pi.single j (1 : Rᵐᵒᵖ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv, map_sum, map_sum, map_sum]
      conv_rhs => rw [hv, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change f (MulOpposite.op (s₃ : R) • g₁ (f (v j • Pi.single j 1))) =
        MulOpposite.op (s : R) • f (v j • Pi.single j 1)
      rw [map_smul, map_smul, map_smul, map_smul, ← mul_smul, ← mul_smul, ← MulOpposite.op_unop (v j),
        ← MulOpposite.op_mul, ← MulOpposite.op_mul, Subring.mem_center_iff.mp s₃.1.2 (v j).unop,
        MulOpposite.op_mul, MulOpposite.op_unop, mul_smul]
      have hs₃ : s₃ = (∏ k ∈ Finset.univ.erase j, wvec k) * wvec j :=
        (Finset.prod_erase_mul Finset.univ wvec (Finset.mem_univ j)).symm
      have h0 : MulOpposite.op (s₃ : R) • (f (g₁ (f (Pi.single j 1))) -
          MulOpposite.op ((s₂ * s₁ : S) : R) • f (Pi.single j 1)) = 0 := by
        rw [hs₃, Submonoid.coe_mul, Subring.coe_mul, MulOpposite.op_mul, mul_smul,
          center_op_smul_comm (wvec j).1, hwvec j, smul_zero]
      rw [smul_sub, sub_eq_zero] at h0
      rw [h0]
      have hcomm : MulOpposite.op ((v j).unop * (s : R)) • f (Pi.single j 1) =
          v j • (MulOpposite.op (s₃ : R) • (MulOpposite.op ((s₂ * s₁ : S) : R) • f (Pi.single j 1))) := by
        rw [← mul_smul, ← mul_smul, ← MulOpposite.op_unop (v j),
          ← MulOpposite.op_mul, ← MulOpposite.op_mul]
        congr 2
        change (v j).unop * (s : Z).1 = (s₂ * s₁ : S).1.1 * (s₃.1.1 * (v j).unop)
        rw [Subring.mem_center_iff.mp s.1.2 (v j).unop, ← mul_assoc]
        congr 1
        change ((s₃ * (s₂ * s₁) : Z) : R) = (((s₂ * s₁) * s₃ : Z) : R)
        congr 1; ring
      exact hcomm.symm
    exact s.2 (hIle hs_mem)
  obtain ⟨g, hg⟩ := h1mem
  have hsec : f.comp g = LinearMap.id := by
    ext x
    simpa using hg x
  have hModProj : Module.Projective Rᵐᵒᵖ M := Module.Projective.of_split g f hsec
  exact ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of Rᵐᵒᵖ M)

private lemma hasProjectiveDimensionLE_of_locOp_all {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ] :
    ∀ (d : ℕ) (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M],
      (∀ (m : Ideal (Subring.center R)) [m.IsMaximal],
        HasProjectiveDimensionLE (ModuleCat.of (LocalizedModule m.primeCompl R)ᵐᵒᵖ
          (LocOp R m.primeCompl M)) d) →
      HasProjectiveDimensionLE M d := by
  intro d
  induction d with
  | zero =>
    intro M _ hloc
    have hP : CategoryTheory.Projective M := projective_of_locOp_projective M fun m _ =>
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr (hloc m)
    exact (projective_iff_hasProjectiveDimensionLE_zero M).mp hP
  | succ d ih =>
    intro M _ hloc
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
    let T := f.shortComplexKer
    have hT : T.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have hKfin : Module.Finite Rᵐᵒᵖ T.X₁ := inferInstance
    have hP2 : CategoryTheory.Projective T.X₂ := ModuleCat.projective_of_categoryTheory_projective T.X₂
    have hKloc : ∀ (m : Ideal (Subring.center R)) [m.IsMaximal],
        HasProjectiveDimensionLE (ModuleCat.of (LocalizedModule m.primeCompl R)ᵐᵒᵖ
          (LocOp R m.primeCompl T.X₁)) d := by
      intro m _
      let S := m.primeCompl
      let A := LocalizedModule S R
      have hexT : Function.Exact T.f.hom T.g.hom :=
        (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact
      let TL : ShortComplex (ModuleCat.{0} Aᵐᵒᵖ) :=
        ShortComplex.moduleCatMk (locOpMap S T.f.hom) (locOpMap S T.g.hom) (by
          rw [← locOpMap_comp]
          apply LinearMap.ext
          intro x
          induction x using LocalizedModule.induction_on with
          | h v s =>
            rw [locOpMap_mk]
            have h0 : (T.g.hom.comp T.f.hom) v.val = 0 := T.moduleCat_zero_apply v.val
            have h0' : (⟨(T.g.hom.comp T.f.hom) v.val⟩ : CenterOpMod R T.X₃) = 0 := CenterOpMod.ext h0
            rw [h0', LocalizedModule.zero_mk]
            rfl)
      have hTL : TL.ShortExact := ModuleCat.shortComplex_shortExact TL
        (locOpMap_exact S T.f.hom T.g.hom hexT)
        (locOpMap_injective S T.f.hom hT.moduleCat_injective_f)
        (locOpMap_surjective S T.g.hom hT.moduleCat_surjective_g)
      let e : LocOp R S (Fin r → Rᵐᵒᵖ) ≃ₗ[Aᵐᵒᵖ] (Fin r → Aᵐᵒᵖ) := locOpFinEquiv S r
      have hPL2 : CategoryTheory.Projective TL.X₂ :=
        (IsProjective.iff_projective (LocOp R S (Fin r → Rᵐᵒᵖ))).mp (Module.Projective.of_equiv e.symm)
      exact (hTL.hasProjectiveDimensionLT_X₃_iff d hPL2).mp (hloc m)
    have hKpd : HasProjectiveDimensionLE T.X₁ d := ih T.X₁ hKloc
    exact (hT.hasProjectiveDimensionLT_X₃_iff d hP2).mpr hKpd

end LocalToGlobalDescent

theorem h1_proof : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro R _ _ _ n _ hfin hsimp J
  have hpdJ : HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) n := by
    refine hasProjectiveDimensionLE_of_locOp_all n (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) fun m _ => ?_
    let S := m.primeCompl
    let A := LocalizedModule S R
    have : IsNoetherianRing A := isNoetherianRing_localized S
    have : IsNoetherianRing Aᵐᵒᵖ := isNoetherianRing_localized_op S
    have : IsSemisimpleRing (A ⧸ Ring.jacobson A) :=
      isSemisimpleRing_localized_quotient_jacobson hfin m
    have : Module.Finite Aᵐᵒᵖ (LocOp R S (Rᵐᵒᵖ ⧸ J)) := locOp_finite S (Rᵐᵒᵖ ⧸ J)
    exact semilocal_op_hasProjectiveDimensionLE n
      (fun V _ _ _ => simple_localized_projDim_le hfin m n hsimp V)
      (ModuleCat.of Aᵐᵒᵖ (LocOp R S (Rᵐᵒᵖ ⧸ J)))
  exact lt_of_le_of_lt ((projDim_le_iff (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) n).mpr hpdJ)
    (WithTop.coe_lt_top n)

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1.H1 :=
  OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1.h1_proof
