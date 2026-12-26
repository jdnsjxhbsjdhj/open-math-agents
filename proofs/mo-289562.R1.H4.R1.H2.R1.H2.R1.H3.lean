import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1.H3`:
over a left and right Noetherian ring `R`, if every simple left `R`-module has projective
dimension at most `n` and every cyclic right `R`-module `Rᵐᵒᵖ ⧸ J` has finite projective
dimension (without assuming a uniform bound), then `leftGlobalDim R < ⊤`.
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H3


open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

section ProjDimBridge

lemma projDim_le_iff {R : Type} [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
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
    have ha : a = 0 := h k hlt a
    have hb : b = 0 := h k hlt b
    exact hab (ha.trans hb.symm)

lemma leftGlobalDim_le_iff_forall_hasInjectiveDimensionLE {R : Type} [Ring R] (d : ℕ) :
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

end ProjDimBridge

section CharDual

/-- Noncommutative character dual of a left `R`-module `M`, equipped with its canonical
left `Rᵐᵒᵖ`-module structure `(op r • c) m = c (r • m)`. -/
structure CharDual (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] : Type where
  toChar : CharacterModule M

namespace CharDual

variable {R : Type} [Ring R] {M N P : Type}
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

lemma ext {c₁ c₂ : CharDual R M} (h : ∀ m, c₁.toChar m = c₂.toChar m) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := M) h

instance : AddCommGroup (CharDual R M) where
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

instance : Module Rᵐᵒᵖ (CharDual R M) where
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
  smul_zero a := ext fun m => rfl
  smul_add a c₁ c₂ := ext fun m => rfl
  add_smul a b c := ext fun m => by
    change c.toChar ((a + b).unop • m) = c.toChar (a.unop • m) + c.toChar (b.unop • m)
    rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul c := ext fun m => by
    change c.toChar ((0 : Rᵐᵒᵖ).unop • m) = 0
    simp

@[simp] lemma zero_apply (m : M) : (0 : CharDual R M).toChar m = 0 := rfl
@[simp] lemma add_apply (c₁ c₂ : CharDual R M) (m : M) :
    (c₁ + c₂).toChar m = c₁.toChar m + c₂.toChar m := rfl
@[simp] lemma neg_apply (c : CharDual R M) (m : M) : (-c).toChar m = -(c.toChar m) := rfl
@[simp] lemma smul_apply (a : Rᵐᵒᵖ) (c : CharDual R M) (m : M) :
    (a • c).toChar m = c.toChar (a.unop • m) := rfl

lemma finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → CharDual R M) (m : M) :
    (∑ i ∈ s, g i).toChar m = ∑ i ∈ s, (g i).toChar m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

def map (f : M →ₗ[R] N) : CharDual R N →ₗ[Rᵐᵒᵖ] CharDual R M where
  toFun c := ⟨c.toChar.comp f.toAddMonoidHom⟩
  map_add' c₁ c₂ := ext fun m => rfl
  map_smul' a c := ext fun m => by
    change c.toChar (a.unop • f m) = c.toChar (f (a.unop • m))
    rw [LinearMap.map_smul]

@[simp] lemma map_apply (f : M →ₗ[R] N) (c : CharDual R N) (m : M) :
    (map f c).toChar m = c.toChar (f m) := rfl

lemma map_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    map (g.comp f) = (map f).comp (map g) := by
  apply LinearMap.ext
  intro c
  exact ext fun m => rfl

lemma map_injective_of_surjective (f : M →ₗ[R] N) (hf : Function.Surjective f) :
    Function.Injective (map f) := by
  intro c₁ c₂ h
  refine ext fun n => ?_
  obtain ⟨m, rfl⟩ := hf n
  exact congrArg (fun d : CharDual R M => d.toChar m) h

lemma map_surjective_of_injective (f : M →ₗ[R] N) (hf : Function.Injective f) :
    Function.Surjective (map f) := by
  intro c
  obtain ⟨d, hd⟩ := (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
    f.toAddMonoidHom hf c.toChar
  exact ⟨⟨d⟩, ext fun m => congrArg (fun g : M →+ AddCircle (1 : ℚ) => g m) hd⟩

lemma map_exact_of_shortExact (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Function.Exact (map g) (map f) := by
  intro c
  constructor
  · intro hfc
    have hvan : ∀ n, g n = 0 → c.toChar n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ := hex n |>.mp hn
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

def obj (M : ModuleCat.{0} R) : ModuleCat.{0} Rᵐᵒᵖ :=
  ModuleCat.of Rᵐᵒᵖ (CharDual R M)

lemma shortExact_dual (S : ShortComplex (ModuleCat.{0} R)) (hS : S.ShortExact) :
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

/-- Helper left `R`-module structure on `CharacterModule Q` for a left `Rᵐᵒᵖ`-module `Q`. -/
structure OpDual (R : Type) [Ring R] (Q : Type) [AddCommGroup Q] [Module Rᵐᵒᵖ Q] : Type where
  toChar : CharacterModule Q

lemma OpDual.ext {Q : Type} [AddCommGroup Q] [Module Rᵐᵒᵖ Q] {c₁ c₂ : OpDual R Q}
    (h : ∀ q, c₁.toChar q = c₂.toChar q) : c₁ = c₂ := by
  cases c₁; cases c₂; congr; exact CharacterModule.ext (A := Q) h

instance {Q : Type} [AddCommGroup Q] [Module Rᵐᵒᵖ Q] : AddCommGroup (OpDual R Q) where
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

instance {Q : Type} [AddCommGroup Q] [Module Rᵐᵒᵖ Q] : Module R (OpDual R Q) where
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
  smul_zero r := OpDual.ext fun q => rfl
  smul_add r c₁ c₂ := OpDual.ext fun q => rfl
  add_smul r₁ r₂ c := OpDual.ext fun q => by
    change c.toChar (MulOpposite.op (r₁ + r₂) • q) =
      c.toChar (MulOpposite.op r₁ • q) + c.toChar (MulOpposite.op r₂ • q)
    rw [MulOpposite.op_add, add_smul, map_add]
  zero_smul c := OpDual.ext fun q => by
    change c.toChar (MulOpposite.op (0 : R) • q) = 0
    simp

lemma injective_of_projective (P : ModuleCat.{0} R) [Projective P] :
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

lemma hasInjectiveDimensionLE_of_hasProjectiveDimensionLE (M : ModuleCat.{0} R) (n : ℕ)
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

end CharDual

section FiniteNoetherianCharDual

lemma eq_sum_single {A : Type} [Ring A] {m : ℕ} (v : Fin m → A) :
    ∑ j : Fin m, v j • Pi.single j (1 : A) = v := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

lemma exists_retract_one_of_injective_charDual {A : Type} [Ring A]
    {M : Type} [AddCommGroup M] [Module A M] {m : ℕ}
    (π : (Fin m → A) →ₗ[A] M) (hπ : Function.Surjective π)
    (hInj : Injective (CharDual.obj (ModuleCat.of A M)))
    (y : LinearMap.ker π) :
    ∃ u : (Fin m → A) →ₗ[A] LinearMap.ker π, u y.1 = y := by
  let L := LinearMap.ker π
  have hBaer : Module.Baer Aᵐᵒᵖ (CharDual A M) :=
    Module.Baer.iff_injective.mpr ((Module.injective_iff_injective_object Aᵐᵒᵖ _).mpr hInj)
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
  let φtilde : CharDual A (Fin m → A) := ⟨φext⟩
  have hφtilde_L : ∀ z : L, φtilde.toChar z.1 = φ z := fun z =>
    congrArg (fun g : L →+ AddCircle (1 : ℚ) => g z) hφext
  let I : Ideal Aᵐᵒᵖ := Ideal.span (Set.range fun j : Fin m => MulOpposite.op (y.1 j))
  have hI_van : ∀ (a : Aᵐᵒᵖ), a ∈ I → ∀ z : L, φtilde.toChar (a.unop • z.1) = 0 := by
    intro a ha z
    rw [Submodule.mem_span_range_iff_exists_fun] at ha
    obtain ⟨c, rfl⟩ := ha
    have hmem : (∑ j : Fin m, c j • MulOpposite.op (y.1 j)).unop • z ∈ Φ.range := by
      refine ⟨fun j => (c j).unop • z, ?_⟩
      change ∑ j : Fin m, y.1 j • ((c j).unop • z) = _
      have hunop : (∑ j : Fin m, c j • MulOpposite.op (y.1 j)).unop =
          ∑ j : Fin m, (c j • MulOpposite.op (y.1 j)).unop :=
        map_sum MulOpposite.opAddEquiv.symm _ _
      rw [hunop, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_eq_mul, MulOpposite.unop_mul, MulOpposite.unop_op, mul_smul]
    have hsub : ((∑ j : Fin m, c j • MulOpposite.op (y.1 j)).unop • z).1 =
        (∑ j : Fin m, c j • MulOpposite.op (y.1 j)).unop • z.1 := rfl
    rw [← hsub, hφtilde_L]
    exact hφvan _ hmem
  have hα_exists : ∀ a : I, ∃ d : CharDual A M, CharDual.map π d = a.1 • φtilde := by
    intro a
    have hex := CharDual.map_exact_of_shortExact L.subtype π hπ (fun v => by
      simp [L, LinearMap.mem_ker])
    refine (hex (a.1 • φtilde)).mp ?_
    refine CharDual.ext fun z => ?_
    change φtilde.toChar (a.1.unop • z.1) = 0
    exact hI_van a.1 a.2 z
  let αFun : I → CharDual A M := fun a => Classical.choose (hα_exists a)
  have hα_spec : ∀ a : I, CharDual.map π (αFun a) = a.1 • φtilde := fun a =>
    Classical.choose_spec (hα_exists a)
  have hmap_inj := CharDual.map_injective_of_surjective π hπ
  let α : I →ₗ[Aᵐᵒᵖ] CharDual A M :=
    { toFun := αFun
      map_add' := fun a₁ a₂ => hmap_inj (by
        rw [map_add, hα_spec, hα_spec, hα_spec]; exact add_smul a₁.1 a₂.1 φtilde)
      map_smul' := fun r a => hmap_inj (by
        rw [map_smul, hα_spec, hα_spec]; exact mul_smul r a.1 φtilde) }
  obtain ⟨β, hβ⟩ := hBaer I α
  let χ : CharDual A (Fin m → A) := CharDual.map π (β 1)
  have hχ_y : χ.toChar y.1 = 0 := by
    change (β 1).toChar (π y.1) = 0
    have hy0 : π y.1 = 0 := y.2
    rw [hy0, map_zero]
  have hχ_eq : ∀ j : Fin m,
      χ.toChar (y.1 j • Pi.single j (1 : A)) = φtilde.toChar (y.1 j • Pi.single j (1 : A)) := by
    intro j
    have hjI : MulOpposite.op (y.1 j) ∈ I := Ideal.subset_span ⟨j, rfl⟩
    have h1 : MulOpposite.op (y.1 j) • χ = MulOpposite.op (y.1 j) • φtilde := by
      calc MulOpposite.op (y.1 j) • χ
          = CharDual.map π (MulOpposite.op (y.1 j) • β 1) := by rw [map_smul]
        _ = CharDual.map π (β (MulOpposite.op (y.1 j) • 1)) := by rw [← map_smul]
        _ = CharDual.map π (β (MulOpposite.op (y.1 j))) := by rw [smul_eq_mul, mul_one]
        _ = CharDual.map π (α ⟨MulOpposite.op (y.1 j), hjI⟩) := by
            rw [hβ (MulOpposite.op (y.1 j)) hjI]
        _ = MulOpposite.op (y.1 j) • φtilde := hα_spec ⟨MulOpposite.op (y.1 j), hjI⟩
    have h2 := congrArg (fun d : CharDual A (Fin m → A) => d.toChar (Pi.single j (1 : A))) h1
    simpa only [CharDual.smul_apply, MulOpposite.unop_op] using h2
  have hsum : χ.toChar y.1 = φtilde.toChar y.1 := by
    conv_lhs => rw [← eq_sum_single y.1]
    conv_rhs => rw [← eq_sum_single y.1]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => hχ_eq j
  rw [hχ_y, hφtilde_L] at hsum
  exact hφy hsum.symm

lemma projective_of_injective_charDual_of_finite {A : Type} [Ring A] [IsNoetherianRing A]
    (M : ModuleCat.{0} A) [Module.Finite A M]
    (hInj : Injective (CharDual.obj M)) : Projective M := by
  classical
  obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' A M
  let L := LinearMap.ker f
  have hLfin : Module.Finite A L := inferInstance
  obtain ⟨s, hs⟩ := hLfin.fg_top
  have hind : ∀ t : Finset L, ∃ u : (Fin m → A) →ₗ[A] L, ∀ x ∈ t, u x.1 = x := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert y t _ ih =>
      obtain ⟨u', hu'⟩ := ih
      obtain ⟨v, hv⟩ := exists_retract_one_of_injective_charDual f hf hInj (y - u' y.1)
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
    have hx : x ∈ Submodule.span A (s : Set L) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction (fun y hy => hu y hy) (by simp)
      (fun a b _ _ ha hb => by simp [ha, hb])
      (fun r a _ ha => by simp [ha]) hx
  let p : (Fin m → A) →ₗ[A] (Fin m → A) := LinearMap.id - L.subtype.comp u
  have hp_ker : LinearMap.ker f ≤ LinearMap.ker p := by
    intro v hv
    rw [LinearMap.mem_ker]
    change v - (u v).1 = 0
    have h1 := hu_all ⟨v, hv⟩
    rw [h1]
    exact sub_self v
  let σ : M →ₗ[A] (Fin m → A) :=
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
  have hModProj : Module.Projective A M := Module.Projective.of_split σ f hsec
  exact ModuleCat.projective_of_categoryTheory_projective M

lemma hasProjectiveDimensionLE_of_hasInjectiveDimensionLE_charDual {A : Type} [Ring A]
    [IsNoetherianRing A] (M : ModuleCat.{0} A) [Module.Finite A M] (n : ℕ)
    [HasInjectiveDimensionLE (CharDual.obj M) n] : HasProjectiveDimensionLE M n := by
  induction n generalizing M with
  | zero =>
    have hI : Injective (CharDual.obj M) :=
      injective_iff_hasInjectiveDimensionLT_one.mpr ‹_›
    have hP : Projective M := projective_of_injective_charDual_of_finite M hI
    exact (projective_iff_hasProjectiveDimensionLE_zero M).mp hP
  | succ n ih =>
    obtain ⟨m, f, hf⟩ := Module.Finite.exists_fin' A M
    let S := f.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hf
    have hKfin : Module.Finite A S.X₁ := inferInstance
    have hP2 : Projective S.X₂ := ModuleCat.projective_of_categoryTheory_projective S.X₂
    have hIP2 : Injective (CharDual.obj S.X₂) := CharDual.injective_of_projective S.X₂
    have hSd := CharDual.shortExact_dual S hS
    have hIK : HasInjectiveDimensionLE (CharDual.obj S.X₁) n :=
      (hSd.hasInjectiveDimensionLT_X₃_iff n hIP2).mpr ‹_›
    have hPK : HasProjectiveDimensionLE S.X₁ n := ih S.X₁
    exact (hS.hasProjectiveDimensionLT_X₃_iff n hP2).mpr hPK

end FiniteNoetherianCharDual

section BaerInjectiveDim

lemma hasInjectiveDimensionLE_of_forall_cyclic {A : Type} [Ring A] (Y : ModuleCat.{0} A) (k : ℕ)
    (h : ∀ J : Submodule A A, Subsingleton (Ext.{0} (ModuleCat.of A (A ⧸ J)) Y (k + 1))) :
    HasInjectiveDimensionLE Y k := by
  induction k generalizing Y with
  | zero =>
    suffices hInj : Injective Y from inferInstance
    rw [← Module.injective_iff_injective_object, ← Module.Baer.iff_injective]
    intro J g
    let S := J.mkQ.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer J.mkQ_surjective
    have hker : LinearMap.ker J.mkQ = J := Submodule.ker_mkQ J
    let eJ : J ≃ₗ[A] LinearMap.ker J.mkQ := LinearEquiv.ofEq J (LinearMap.ker J.mkQ) hker.symm
    let g' : S.X₁ ⟶ Y := ModuleCat.ofHom (g.comp eJ.symm.toLinearMap)
    have hsub : Subsingleton (Ext.{0} S.X₃ Y 1) := h J
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS Y (Ext.mk₀ g') (zero_add 1)
      (Subsingleton.elim _ _)
    obtain ⟨φ, rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
    have hcomp : S.f ≫ φ = g' := by
      apply Ext.homEquiv₀.symm.injective
      rw [Ext.homEquiv₀_symm_apply, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀]
      exact hx₂
    refine ⟨φ.hom, fun x hx => ?_⟩
    have hval := congrArg (fun u : S.X₁ ⟶ Y => u.hom ⟨x, hker.symm ▸ hx⟩) hcomp
    exact hval
  | succ k ih =>
    let ⟨E, _, i, _⟩ := EnoughInjectives.presentation Y
    have hinj : Function.Injective i.hom := (ModuleCat.mono_iff_injective i).mp ‹_›
    let S : ShortComplex (ModuleCat.{0} A) :=
      ModuleCat.shortComplexOfCompEqZero i.hom (LinearMap.range i.hom).mkQ
        i.hom.exact_map_mkQ_range.linearMap_comp_eq_zero
    have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
      i.hom.exact_map_mkQ_range hinj (Submodule.mkQ_surjective _)
    have hC : HasInjectiveDimensionLE S.X₃ k := by
      refine ih S.X₃ fun J => ⟨fun a b => ?_⟩
      suffices ∀ x : Ext.{0} (ModuleCat.of A (A ⧸ J)) S.X₃ (k + 1), x = 0 from
        (this a).trans (this b).symm
      intro x
      have hsub : Subsingleton (Ext.{0} (ModuleCat.of A (A ⧸ J)) Y (k + 2)) := h J
      obtain ⟨x₂, hx₂⟩ := Ext.covariant_sequence_exact₃ (ModuleCat.of A (A ⧸ J)) hS x rfl
        (Subsingleton.elim _ _)
      have hx₂0 : x₂ = 0 := Ext.eq_zero_of_injective x₂
      rw [← hx₂, hx₂0, Ext.zero_comp]
    exact (hS.hasInjectiveDimensionLT_X₃_iff k inferInstance).mp hC

end BaerInjectiveDim

section SimpleExtWitness

/-- Left `R`-module structure on the dual `P →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ` of a left `Rᵐᵒᵖ`-module `P`,
given by `(r • f) p = f p * op r`. -/
structure LeftDual (R : Type) [Ring R] (P : Type) [AddCommGroup P] [Module Rᵐᵒᵖ P] : Type where
  toLin : P →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ

namespace LeftDual

variable {R : Type} [Ring R] {P : Type} [AddCommGroup P] [Module Rᵐᵒᵖ P]

lemma ext {f₁ f₂ : LeftDual R P} (h : ∀ p, f₁.toLin p = f₂.toLin p) : f₁ = f₂ := by
  cases f₁; cases f₂; congr; exact LinearMap.ext h

instance : AddCommGroup (LeftDual R P) where
  add f₁ f₂ := ⟨f₁.toLin + f₂.toLin⟩
  zero := ⟨0⟩
  neg f := ⟨-f.toLin⟩
  nsmul n f := ⟨n • f.toLin⟩
  zsmul n f := ⟨n • f.toLin⟩
  add_assoc a b c := ext fun p => add_assoc _ _ _
  zero_add a := ext fun p => zero_add _
  add_zero a := ext fun p => add_zero _
  nsmul_zero a := ext fun p => by
    change ((0 : ℕ) • a.toLin) p = (0 : P →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) p
    rw [zero_smul]
  nsmul_succ n a := ext fun p => by
    change ((n + 1) • a.toLin) p = (n • a.toLin) p + a.toLin p
    rw [add_smul, one_smul]; rfl
  zsmul_zero' a := ext fun p => by
    change ((0 : ℤ) • a.toLin) p = (0 : P →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) p
    rw [zero_smul]
  zsmul_succ' n a := ext fun p => by
    change ((Int.ofNat n.succ) • a.toLin) p = ((Int.ofNat n) • a.toLin) p + a.toLin p
    rw [Int.ofNat_eq_natCast, Nat.cast_succ, add_smul, one_smul]; rfl
  zsmul_neg' n a := ext fun p => by
    change ((Int.negSucc n) • a.toLin) p = -(((Int.ofNat n.succ) • a.toLin) p)
    rw [Int.negSucc_eq, neg_smul, Int.ofNat_eq_natCast, Nat.cast_succ]; rfl
  neg_add_cancel a := ext fun p => neg_add_cancel _
  add_comm a b := ext fun p => add_comm _ _

instance : Module R (LeftDual R P) where
  smul r f :=
    ⟨{ toFun := fun p => f.toLin p * MulOpposite.op r
       map_add' := fun x y => by rw [map_add, add_mul]
       map_smul' := fun a p => by
         simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc] }⟩
  one_smul f := ext fun p => by
    change f.toLin p * MulOpposite.op (1 : R) = f.toLin p
    simp
  mul_smul r₁ r₂ f := ext fun p => by
    change f.toLin p * MulOpposite.op (r₁ * r₂) = (f.toLin p * MulOpposite.op r₂) * MulOpposite.op r₁
    rw [MulOpposite.op_mul, mul_assoc]
  smul_zero r := ext fun p => by
    change (0 : Rᵐᵒᵖ) * MulOpposite.op r = 0
    rw [zero_mul]
  smul_add r f₁ f₂ := ext fun p => by
    change (f₁.toLin p + f₂.toLin p) * MulOpposite.op r =
      f₁.toLin p * MulOpposite.op r + f₂.toLin p * MulOpposite.op r
    rw [add_mul]
  add_smul r₁ r₂ f := ext fun p => by
    change f.toLin p * MulOpposite.op (r₁ + r₂) =
      f.toLin p * MulOpposite.op r₁ + f.toLin p * MulOpposite.op r₂
    rw [MulOpposite.op_add, mul_add]
  zero_smul f := ext fun p => by
    change f.toLin p * MulOpposite.op (0 : R) = 0
    simp

@[simp] lemma smul_apply (r : R) (f : LeftDual R P) (p : P) :
    (r • f).toLin p = f.toLin p * MulOpposite.op r := rfl
@[simp] lemma add_apply (f₁ f₂ : LeftDual R P) (p : P) :
    (f₁ + f₂).toLin p = f₁.toLin p + f₂.toLin p := rfl
@[simp] lemma zero_apply (p : P) : (0 : LeftDual R P).toLin p = 0 := rfl

lemma finset_sum_apply {ι : Type*} (s : Finset ι) (g : ι → LeftDual R P) (p : P) :
    (∑ i ∈ s, g i).toLin p = ∑ i ∈ s, (g i).toLin p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [Finset.sum_insert hi, ih]

def precomp {Q : Type} [AddCommGroup Q] [Module Rᵐᵒᵖ Q] (ι : P →ₗ[Rᵐᵒᵖ] Q) :
    LeftDual R Q →ₗ[R] LeftDual R P where
  toFun g := ⟨g.toLin.comp ι⟩
  map_add' _ _ := ext fun _ => rfl
  map_smul' _ _ := ext fun _ => rfl

end LeftDual

lemma exists_simple_not_subsingleton_ext_one {R : Type} [Ring R] [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M]
    (h1 : HasProjectiveDimensionLE M 1) (h0 : ¬ HasProjectiveDimensionLE M 0) :
    ∃ (S : Type) (_ : AddCommGroup S) (_ : Module R S) (_ : IsSimpleModule R S),
      ¬ Subsingleton (Ext.{0} M (CharDual.obj (ModuleCat.of R S)) 1) := by
  classical
  obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
  let S_ex := π.shortComplexKer
  have hS_ex : S_ex.ShortExact := LinearMap.shortExact_shortComplexKer hπ
  have hFproj : Projective S_ex.X₂ := ModuleCat.projective_of_categoryTheory_projective S_ex.X₂
  have hPproj_cat : Projective S_ex.X₁ := by
    have hlt : HasProjectiveDimensionLT S_ex.X₁ 1 :=
      (hS_ex.hasProjectiveDimensionLT_X₃_iff 0 hFproj).mp h1
    exact projective_iff_hasProjectiveDimensionLT_one.mpr hlt
  have hPproj : Module.Projective Rᵐᵒᵖ S_ex.X₁ :=
    ModuleCat.projective_of_module_projective S_ex.X₁
  have hPfin : Module.Finite Rᵐᵒᵖ S_ex.X₁ := inferInstance
  obtain ⟨r, q, hq⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ S_ex.X₁
  obtain ⟨sec, hsec⟩ := Module.projective_lifting_property q LinearMap.id hq
  let pBasis : Fin r → S_ex.X₁ := fun i => q (Pi.single i (1 : Rᵐᵒᵖ))
  let fBasis : Fin r → LeftDual R S_ex.X₁ := fun i => ⟨(LinearMap.proj i).comp sec⟩
  have hdual_recon : ∀ p : S_ex.X₁, ∑ i : Fin r, (fBasis i).toLin p • pBasis i = p := by
    intro p
    have h1 : q (sec p) = p := LinearMap.congr_fun hsec p
    conv_rhs => rw [← h1, ← eq_sum_single (sec p)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]; rfl
  have hdual_gen : ∀ h : LeftDual R S_ex.X₁,
      ∑ i : Fin r, MulOpposite.unop (h.toLin (pBasis i)) • fBasis i = h := by
    intro h
    refine LeftDual.ext fun p => ?_
    rw [LeftDual.finset_sum_apply]
    conv_rhs => rw [← hdual_recon p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LeftDual.smul_apply, MulOpposite.op_unop, map_smul, smul_eq_mul]
  let ι : S_ex.X₁ →ₗ[Rᵐᵒᵖ] (Fin m → Rᵐᵒᵖ) := (LinearMap.ker π).subtype
  have hnot_surj : ¬ Function.Surjective (LeftDual.precomp (R := R) ι) := by
    intro hsurj
    have hex : ∀ i : Fin r, ∃ g : LeftDual R (Fin m → Rᵐᵒᵖ), LeftDual.precomp ι g = fBasis i :=
      fun i => hsurj (fBasis i)
    let gLift : Fin r → LeftDual R (Fin m → Rᵐᵒᵖ) := fun i => Classical.choose (hex i)
    have hgLift : ∀ i : Fin r, ∀ p : S_ex.X₁, (gLift i).toLin (ι p) = (fBasis i).toLin p :=
      fun i p => congrArg (fun d : LeftDual R S_ex.X₁ => d.toLin p) (Classical.choose_spec (hex i))
    let ret : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] S_ex.X₁ :=
      { toFun := fun x => ∑ i : Fin r, (gLift i).toLin x • pBasis i
        map_add' := fun x y => by simp [map_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun a x => by simp [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum] }
    have hret : ret.comp ι = LinearMap.id := by
      apply LinearMap.ext
      intro p
      change ∑ i : Fin r, (gLift i).toLin (ι p) • pBasis i = p
      simp_rw [hgLift]
      exact hdual_recon p
    let projF : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin m → Rᵐᵒᵖ) := LinearMap.id - ι.comp ret
    have hproj_ker : LinearMap.ker π ≤ LinearMap.ker projF := by
      intro v hv
      rw [LinearMap.mem_ker]
      change v - ι (ret v) = 0
      have h1 : ret (ι ⟨v, hv⟩) = ⟨v, hv⟩ := LinearMap.congr_fun hret ⟨v, hv⟩
      have h2 : ι (ret v) = v := congrArg Subtype.val h1
      rw [h2, sub_self]
    let σM : M →ₗ[Rᵐᵒᵖ] (Fin m → Rᵐᵒᵖ) :=
      ((LinearMap.ker π).liftQ projF hproj_ker).comp
        (LinearMap.quotKerEquivOfSurjective π hπ).symm.toLinearMap
    have hsecM : π.comp σM = LinearMap.id := by
      ext x
      obtain ⟨v, rfl⟩ := hπ x
      have h1 : (LinearMap.quotKerEquivOfSurjective π hπ).symm (π v) = Submodule.Quotient.mk v := by
        apply (LinearMap.quotKerEquivOfSurjective π hπ).injective
        simp [LinearMap.quotKerEquivOfSurjective]
      change π ((LinearMap.ker π).liftQ projF hproj_ker
        ((LinearMap.quotKerEquivOfSurjective π hπ).symm (π v))) = π v
      rw [h1, Submodule.liftQ_apply]
      change π (v - (ret v).1) = π v
      rw [map_sub, (ret v).2, sub_zero]
    have hMproj : Projective M :=
      @ModuleCat.projective_of_categoryTheory_projective Rᵐᵒᵖ _ M
        (Module.Projective.of_split σM π hsecM)
    exact h0 ((projective_iff_hasProjectiveDimensionLE_zero M).mp hMproj)
  have hLDfin : Module.Finite R (LeftDual R S_ex.X₁) := by
    refine ⟨⟨Finset.univ.image fBasis, ?_⟩⟩
    rw [eq_top_iff]
    intro h _
    rw [← hdual_gen h]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (Finset.mem_image_of_mem fBasis (Finset.mem_univ i))
  let E := LeftDual R S_ex.X₁ ⧸ LinearMap.range (LeftDual.precomp (R := R) ι)
  have hEfin : Module.Finite R E := inferInstance
  have hEnoeth : IsNoetherian R E := isNoetherian_of_isNoetherianRing_of_finite R E
  have hEnt : Nontrivial E := by
    rw [Submodule.Quotient.nontrivial_iff]
    intro htop
    exact hnot_surj (LinearMap.range_eq_top.mp htop)
  have hmax : ∃ U : Submodule R E, IsCoatom U := by
    have hne : ({U : Submodule R E | U ≠ ⊤} : Set (Submodule R E)).Nonempty :=
      ⟨⊥, bot_ne_top⟩
    obtain ⟨U, hUtop, hUmax⟩ := (set_has_maximal_iff_noetherian.mpr hEnoeth) _ hne
    refine ⟨U, hUtop, fun V hUV => ?_⟩
    by_contra hVtop
    exact hUmax V hVtop hUV
  obtain ⟨U, hU⟩ := hmax
  let S := E ⧸ U
  have hSsimp : IsSimpleModule R S := (isSimpleModule_iff_isCoatom).mpr hU
  refine ⟨S, inferInstance, inferInstance, hSsimp, ?_⟩
  let φ : LeftDual R S_ex.X₁ →ₗ[R] S :=
    U.mkQ.comp (LinearMap.range (LeftDual.precomp (R := R) ι)).mkQ
  have hφ_surj : Function.Surjective φ := U.mkQ_surjective.comp (Submodule.mkQ_surjective _)
  have hφ_van : ∀ g : LeftDual R (Fin m → Rᵐᵒᵖ), φ (LeftDual.precomp ι g) = 0 := by
    intro g
    change U.mkQ ((LinearMap.range (LeftDual.precomp (R := R) ι)).mkQ (LeftDual.precomp ι g)) = 0
    have h0 : (LinearMap.range (LeftDual.precomp (R := R) ι)).mkQ (LeftDual.precomp ι g) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨g, rfl⟩
    rw [h0, map_zero]
  have hSnt : Nontrivial S := (Submodule.Quotient.nontrivial_iff).mpr hU.1
  obtain ⟨s₀, hs₀⟩ := exists_ne (0 : S)
  obtain ⟨f₀, hf₀⟩ := hφ_surj s₀
  have hφf₀ : φ f₀ ≠ 0 := hf₀.symm ▸ hs₀
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hφf₀
  let γ₀ : S_ex.X₁ →ₗ[Rᵐᵒᵖ] CharDual R S :=
    { toFun := fun p =>
        ⟨{ toFun := fun s => χ (MulOpposite.unop (f₀.toLin p) • s)
           map_zero' := by simp
           map_add' := fun s₁ s₂ => by rw [smul_add, map_add] }⟩
      map_add' := fun p₁ p₂ => CharDual.ext fun s => by
        change χ (MulOpposite.unop (f₀.toLin (p₁ + p₂)) • s) =
          χ (MulOpposite.unop (f₀.toLin p₁) • s) + χ (MulOpposite.unop (f₀.toLin p₂) • s)
        rw [map_add, MulOpposite.unop_add, add_smul, map_add]
      map_smul' := fun a p => CharDual.ext fun s => by
        change χ (MulOpposite.unop (f₀.toLin (a • p)) • s) =
          χ (MulOpposite.unop (f₀.toLin p) • (a.unop • s))
        rw [LinearMap.map_smul, smul_eq_mul, MulOpposite.unop_mul, mul_smul] }
  intro hsub
  let γ₀Hom : S_ex.X₁ ⟶ CharDual.obj (ModuleCat.of R S) := ModuleCat.ofHom γ₀
  obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS_ex (CharDual.obj (ModuleCat.of R S))
    (Ext.mk₀ γ₀Hom) (zero_add 1) (Subsingleton.elim _ _)
  obtain ⟨η, rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
  have hη : S_ex.f ≫ η = γ₀Hom := by
    apply Ext.homEquiv₀.symm.injective
    rw [Ext.homEquiv₀_symm_apply, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀]
    exact hx₂
  let ηFun : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] CharDual R S := η.hom
  have hη_app : ∀ p : S_ex.X₁, ηFun (ι p) = γ₀ p := fun p =>
    congrArg (fun u : S_ex.X₁ ⟶ CharDual.obj (ModuleCat.of R S) => u.hom p) hη
  have hLHS : ∑ i : Fin r, (γ₀ (pBasis i)).toChar (φ (fBasis i)) = χ (φ f₀) := by
    calc ∑ i : Fin r, (γ₀ (pBasis i)).toChar (φ (fBasis i))
        = ∑ i : Fin r, χ (MulOpposite.unop (f₀.toLin (pBasis i)) • φ (fBasis i)) := rfl
      _ = ∑ i : Fin r, χ (φ (MulOpposite.unop (f₀.toLin (pBasis i)) • fBasis i)) := by
          refine Finset.sum_congr rfl fun i _ => congrArg χ (map_smul φ _ _).symm
      _ = χ (φ (∑ i : Fin r, MulOpposite.unop (f₀.toLin (pBasis i)) • fBasis i)) := by
          rw [← map_sum, ← map_sum]
      _ = χ (φ f₀) := by rw [hdual_gen f₀]
  have hRHS : ∑ i : Fin r, (γ₀ (pBasis i)).toChar (φ (fBasis i)) = 0 := by
    calc ∑ i : Fin r, (γ₀ (pBasis i)).toChar (φ (fBasis i))
        = ∑ i : Fin r, (ηFun (ι (pBasis i))).toChar (φ (fBasis i)) := by
          refine Finset.sum_congr rfl fun i _ => by rw [hη_app]
      _ = ∑ i : Fin r, (ηFun (∑ j : Fin m, (ι (pBasis i) j) • Pi.single j (1 : Rᵐᵒᵖ))).toChar
            (φ (fBasis i)) := by
          refine Finset.sum_congr rfl fun i _ => by rw [eq_sum_single (ι (pBasis i))]
      _ = ∑ i : Fin r, ∑ j : Fin m,
            (ηFun (Pi.single j (1 : Rᵐᵒᵖ))).toChar
              (MulOpposite.unop (ι (pBasis i) j) • φ (fBasis i)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_sum, CharDual.finset_sum_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, CharDual.smul_apply]
      _ = ∑ j : Fin m, (ηFun (Pi.single j (1 : Rᵐᵒᵖ))).toChar
            (φ (∑ i : Fin r, MulOpposite.unop (ι (pBasis i) j) • fBasis i)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun i _ =>
            congrArg (ηFun (Pi.single j (1 : Rᵐᵒᵖ))).toChar (map_smul φ _ _).symm
      _ = ∑ j : Fin m, (ηFun (Pi.single j (1 : Rᵐᵒᵖ))).toChar
            (φ (LeftDual.precomp ι ⟨LinearMap.proj j⟩)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 2
          exact hdual_gen (LeftDual.precomp ι ⟨LinearMap.proj j⟩)
      _ = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [hφ_van ⟨LinearMap.proj j⟩, map_zero]
  exact hχ (hLHS.symm.trans hRHS)

lemma exists_simple_not_subsingleton_ext {R : Type} [Ring R] [IsNoetherianRing R]
    [IsNoetherianRing Rᵐᵒᵖ] (d : ℕ) (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M]
    (hle : HasProjectiveDimensionLE M (d + 1)) (hgt : ¬ HasProjectiveDimensionLE M d) :
    ∃ (S : Type) (_ : AddCommGroup S) (_ : Module R S) (_ : IsSimpleModule R S),
      ¬ Subsingleton (Ext.{0} M (CharDual.obj (ModuleCat.of R S)) (d + 1)) := by
  induction d generalizing M with
  | zero =>
    exact exists_simple_not_subsingleton_ext_one M hle hgt
  | succ d ih =>
    obtain ⟨m, π, hπ⟩ := Module.Finite.exists_fin' Rᵐᵒᵖ M
    let S_ex := π.shortComplexKer
    have hS_ex : S_ex.ShortExact := LinearMap.shortExact_shortComplexKer hπ
    have hFproj : Projective S_ex.X₂ := ModuleCat.projective_of_categoryTheory_projective S_ex.X₂
    have hKfin : Module.Finite Rᵐᵒᵖ S_ex.X₁ := inferInstance
    have hKle : HasProjectiveDimensionLE S_ex.X₁ (d + 1) :=
      (hS_ex.hasProjectiveDimensionLT_X₃_iff (d + 1) hFproj).mp hle
    have hKgt : ¬ HasProjectiveDimensionLE S_ex.X₁ d := fun h =>
      hgt ((hS_ex.hasProjectiveDimensionLT_X₃_iff d hFproj).mpr h)
    obtain ⟨S, hAdd, hMod, hSimp, hExt⟩ := ih S_ex.X₁ hKle hKgt
    refine ⟨S, hAdd, hMod, hSimp, fun hsub => hExt ⟨fun a b => ?_⟩⟩
    suffices ∀ x : Ext.{0} S_ex.X₁ (CharDual.obj (ModuleCat.of R S)) (d + 1), x = 0 from
      (this a).trans (this b).symm
    intro x
    obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hS_ex
      (CharDual.obj (ModuleCat.of R S)) x (add_comm 1 (d + 1)) (Subsingleton.elim _ _)
    have hx₂0 : x₂ = 0 := Ext.eq_zero_of_projective x₂
    rw [← hx₂, hx₂0, Ext.comp_zero]

end SimpleExtWitness

section Auslander

private lemma shortExact_submodule_aux (R : Type) [Ring R] (I : Submodule R R) :
    (ShortComplex.moduleCatMk I.subtype I.mkQ (by ext x; simp)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (Submodule.injective_subtype I)
    (Submodule.mkQ_surjective I)
  change Function.Exact I.subtype I.mkQ
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]

private lemma injective_of_cyclic_ext1 (R : Type) [Ring R] (N : ModuleCat.{0} R)
    (h : ∀ I : Submodule R R,
      letI : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      Subsingleton (Ext.{0} (ModuleCat.of R (R ⧸ I)) N 1)) :
    CategoryTheory.Injective N := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  have hBaer : Module.Baer R N := by
    intro I g
    let S := ShortComplex.moduleCatMk I.subtype I.mkQ (by ext x; simp)
    have hS : S.ShortExact := shortExact_submodule_aux R I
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
      haveI := hcyc I
      let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of R (R ⧸ I)) (n + 1) j hj N)
    M k hnk
  exact not_subsingleton_iff_nontrivial.mpr hnt hsub

end Auslander

theorem h3_proof : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro R _ _ _ n _ hsimp hreg
  have hcyc : ∀ I : Submodule R R, HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n := by
    intro I
    by_contra hnot
    have hIChar : ¬ HasInjectiveDimensionLE (CharDual.obj (ModuleCat.of R (R ⧸ I))) n := fun h =>
      hnot (hasProjectiveDimensionLE_of_hasInjectiveDimensionLE_charDual (ModuleCat.of R (R ⧸ I)) n)
    have hexJ : ∃ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ,
        ¬ Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J))
          (CharDual.obj (ModuleCat.of R (R ⧸ I))) (n + 1)) := by
      by_contra hall
      push Not at hall
      exact hIChar (hasInjectiveDimensionLE_of_forall_cyclic _ n hall)
    obtain ⟨J, hJ⟩ := hexJ
    let M : ModuleCat.{0} Rᵐᵒᵖ := ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)
    have hMgt : ¬ HasProjectiveDimensionLE M n := by
      intro hMle
      exact hJ (HasProjectiveDimensionLT.subsingleton M (n + 1) (n + 1) le_rfl _)
    obtain ⟨D, hD⟩ : ∃ D : ℕ, projDim Rᵐᵒᵖ M ≤ (D : ℕ∞) := by
      cases h : projDim Rᵐᵒᵖ M with
      | top => exact absurd h (ne_of_lt (hreg J))
      | coe D => exact ⟨D, le_rfl⟩
    have hMD : HasProjectiveDimensionLE M D := (projDim_le_iff M D).mp hD
    have hex_exact : ∃ k : ℕ, n + 1 ≤ k ∧ HasProjectiveDimensionLE M k ∧
        ¬ HasProjectiveDimensionLE M (k - 1) := by
      classical
      let P : ℕ → Prop := fun k => HasProjectiveDimensionLE M k
      have hexP : ∃ k, P k := ⟨D, hMD⟩
      let k := Nat.find hexP
      have hk : HasProjectiveDimensionLE M k := Nat.find_spec hexP
      have hkn : n < k := by
        by_contra hle
        have h1 : k ≤ n := Nat.le_of_not_lt hle
        exact hMgt (hasProjectiveDimensionLT_of_ge M (k + 1) (n + 1) (Nat.add_le_add_right h1 1))
      have hk_pred : ¬ HasProjectiveDimensionLE M (k - 1) :=
        Nat.find_min hexP (by omega)
      exact ⟨k, by omega, hk, hk_pred⟩
    obtain ⟨k, hkn, hkle, hkgt⟩ := hex_exact
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hkgt
    obtain ⟨S, hAdd, hMod, hSimp, hExt⟩ := exists_simple_not_subsingleton_ext d M hkle hkgt
    have hSle : HasProjectiveDimensionLE (ModuleCat.of R S) n :=
      (projDim_le_iff (ModuleCat.of R S) n).mp (hsimp S)
    have hSChar : HasInjectiveDimensionLE (CharDual.obj (ModuleCat.of R S)) n :=
      CharDual.hasInjectiveDimensionLE_of_hasProjectiveDimensionLE (ModuleCat.of R S) n
    exact hExt (HasInjectiveDimensionLT.subsingleton _ (n + 1) (d + 1) hkn M)
  exact lt_of_le_of_lt (leftGlobalDim_le_of_cyclic n hcyc) (WithTop.coe_lt_top n)

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1.H3 :=
  OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H3.h3_proof
