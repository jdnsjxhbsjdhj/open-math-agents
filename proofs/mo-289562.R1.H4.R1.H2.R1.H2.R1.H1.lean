import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1.H1` (Semilocal Noetherian theorem):
over a semilocal left and right Noetherian ring `R` (`IsSemisimpleRing (R ⧸ Ring.jacobson R)`),
if `1 ≤ n` and every simple left `R`-module has projective dimension at most `n`,
then `leftGlobalDim R < ⊤` (in fact `leftGlobalDim R ≤ n`).
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H1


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

section AuslanderAndFiniteLength

private lemma shortExact_submodule_aux (R : Type) [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    (N : Submodule R M) :
    (ShortComplex.moduleCatMk N.subtype N.mkQ (by ext x; simp)).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ (Submodule.injective_subtype N)
    (Submodule.mkQ_surjective N)
  change Function.Exact N.subtype N.mkQ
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
      have := hcyc I
      let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
      exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of R (R ⧸ I)) (n + 1) j hj N)
    M k hnk
  exact not_subsingleton_iff_nontrivial.mpr hnt hsub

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
      shortExact_submodule_aux R N
    have hQ : HasProjectiveDimensionLE (ModuleCat.of R (M ⧸ N)) n :=
      (projDim_le_iff (ModuleCat.of R (M ⧸ N)) n).mp (hsimp (M ⧸ N))
    exact hS.hasProjectiveDimensionLT_X₂ (n + 1) ih hQ

end AuslanderAndFiniteLength

section JacobsonSymmetry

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
    have hxr : IsUnit (1 - x * r) := (isUnit_op_iff _).mp hop
    exact isUnit_one_sub_mul_comm x r hxr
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
      map_mul' := fun a b => by simp [MulOpposite.op_mul]
      map_zero' := by simp
      map_add' := fun a b => by simp [MulOpposite.op_add] }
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

end JacobsonSymmetry

section SemilocalProjectivity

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
      map_zero' := by simp
      map_add' := fun x₁ x₂ => by simp }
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
    rw [map_add, CharDual.add_apply, hy₁, hy₂, add_zero]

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

private lemma mapModJ_mk {R : Type} [Ring R] {L F : Type} [AddCommGroup L] [Module Rᵐᵒᵖ L]
    [AddCommGroup F] [Module Rᵐᵒᵖ F] (ι : L →ₗ[Rᵐᵒᵖ] F) (x : L) :
    mapModJ ι (Submodule.Quotient.mk x) = Submodule.Quotient.mk (ι x) := rfl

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
  have hret : ∀ x : L, ret (ι x) = x := by
    intro x
    change e.symm (g x) = x
    exact e.symm_apply_apply x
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

end SemilocalProjectivity

theorem h1_proof : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro R _ _ _ n _ hsemi hsimp
  have : IsSemisimpleRing (R ⧸ Ring.jacobson R) := hsemi
  have hfl : IsFiniteLength R (R ⧸ Ring.jacobson R) := isFiniteLength_quotient_jacobson R
  have hpdJ : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ Ring.jacobson R)) n :=
    hasProjectiveDimensionLE_of_isFiniteLength n hsimp hfl
  have hidJ : HasInjectiveDimensionLE (CharDual.obj (ModuleCat.of R (R ⧸ Ring.jacobson R))) n :=
    CharDual.hasInjectiveDimensionLE_of_hasProjectiveDimensionLE (ModuleCat.of R (R ⧸ Ring.jacobson R)) n
  have hcyc_op : ∀ K : Submodule Rᵐᵒᵖ Rᵐᵒᵖ,
      HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ K)) n := by
    intro K
    refine hasProjectiveDimensionLE_of_ext_charDual_jacobson n
      (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ K)) fun k hk => ?_
    let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} Rᵐᵒᵖ)
    exact HasInjectiveDimensionLT.subsingleton _ (n + 1) k hk (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ K))
  have hgd_op : leftGlobalDim Rᵐᵒᵖ ≤ (n : ℕ∞) := leftGlobalDim_le_of_cyclic n hcyc_op
  have hcyc_R : ∀ I : Submodule R R, HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) n := by
    intro I
    have hCharI : HasInjectiveDimensionLE (CharDual.obj (ModuleCat.of R (R ⧸ I))) n :=
      (leftGlobalDim_le_iff_forall_hasInjectiveDimensionLE n).mp hgd_op
        (CharDual.obj (ModuleCat.of R (R ⧸ I)))
    exact hasProjectiveDimensionLE_of_hasInjectiveDimensionLE_charDual (ModuleCat.of R (R ⧸ I)) n
  exact lt_of_le_of_lt (leftGlobalDim_le_of_cyclic n hcyc_R) (WithTop.coe_lt_top n)

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H1.h1_proof
