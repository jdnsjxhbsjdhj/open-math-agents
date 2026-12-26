import OMAReductions.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3

open CategoryTheory CategoryTheory.Abelian


private theorem hasExtMC (R : Type) [Ring R] : HasExt.{0} (ModuleCat.{0} R) :=
  hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)

local instance instHasExtMC (R : Type) [Ring R] : HasExt.{0} (ModuleCat.{0} R) := hasExtMC R

section delta

variable {A B : Type} [Ring A] [Ring B] (φ : B →+* Aᵐᵒᵖ)

/-- `Ext^i(M, A)`, with the action of `B` through `φ`. -/
def EX (_ : B →+* Aᵐᵒᵖ) (M : Type) [AddCommGroup M] [Module A M] (i : ℕ) : Type :=
  Ext.{0} (ModuleCat.of A M) (ModuleCat.of A A) i

variable {M N K : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
  [AddCommGroup K] [Module A K]

noncomputable instance (i : ℕ) : AddCommGroup (EX φ M i) :=
  inferInstanceAs (AddCommGroup (Ext.{0} (ModuleCat.of A M) (ModuleCat.of A A) i))

/-- Right multiplication as a morphism. -/
def rm (a : A) : ModuleCat.of A A ⟶ ModuleCat.of A A := ModuleCat.ofHom (LinearMap.mulRight A a)

theorem rm_one : rm (1 : A) = 𝟙 _ := by
  ext; simp [rm]

theorem rm_mul (a b : A) : rm (a * b) = rm a ≫ rm b := by
  ext; simp [rm]

theorem rm_zero : rm (0 : A) = 0 := by
  ext; simp [rm]

theorem rm_add (a b : A) : rm (a + b) = rm a + rm b := by
  ext; simp [rm, mul_add]

theorem act_one {X : ModuleCat.{0} A} {i : ℕ} (x : Ext.{0} X (ModuleCat.of A A) i) :
    x.comp (Ext.mk₀ (rm 1)) (add_zero i) = x := by
  rw [rm_one]; exact Ext.comp_mk₀_id x

theorem act_mul {X : ModuleCat.{0} A} {i : ℕ} (x : Ext.{0} X (ModuleCat.of A A) i) (a b : A) :
    x.comp (Ext.mk₀ (rm (a * b))) (add_zero i) =
      (x.comp (Ext.mk₀ (rm a)) (add_zero i)).comp (Ext.mk₀ (rm b)) (add_zero i) := by
  rw [rm_mul, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

theorem act_add {X : ModuleCat.{0} A} {i : ℕ} (x : Ext.{0} X (ModuleCat.of A A) i) (a b : A) :
    x.comp (Ext.mk₀ (rm (a + b))) (add_zero i) =
      x.comp (Ext.mk₀ (rm a)) (add_zero i) + x.comp (Ext.mk₀ (rm b)) (add_zero i) := by
  rw [rm_add, Ext.mk₀_add, Ext.comp_add]

theorem act_zero {X : ModuleCat.{0} A} {i : ℕ} (x : Ext.{0} X (ModuleCat.of A A) i) :
    x.comp (Ext.mk₀ (rm 0)) (add_zero i) = 0 := by
  rw [rm_zero, Ext.mk₀_zero, Ext.comp_zero]

theorem zero_act (X : ModuleCat.{0} A) {Y : ModuleCat.{0} A} {i : ℕ}
    (x : Ext.{0} Y (ModuleCat.of A A) i) :
    (Ext.mk₀ (0 : X ⟶ Y)).comp x (zero_add i) = 0 := by
  rw [Ext.mk₀_zero, Ext.zero_comp]

noncomputable instance (i : ℕ) : Module B (EX φ M i) where
  smul b x := Ext.comp x (Ext.mk₀ (rm (φ b).unop)) (add_zero i)
  one_smul x := by
    change Ext.comp x (Ext.mk₀ (rm (φ 1).unop)) (add_zero i) = x
    rw [map_one, MulOpposite.unop_one]
    exact act_one x
  mul_smul b c x := by
    change Ext.comp x (Ext.mk₀ (rm (φ (b * c)).unop)) (add_zero i) =
      Ext.comp (Ext.comp x (Ext.mk₀ (rm (φ c).unop)) (add_zero i))
        (Ext.mk₀ (rm (φ b).unop)) (add_zero i)
    rw [map_mul, MulOpposite.unop_mul]
    exact act_mul x _ _
  smul_zero b := Ext.zero_comp (ModuleCat.of A M) i (Ext.mk₀ (rm (φ b).unop)) i (add_zero i)
  smul_add b x y := Ext.add_comp _ _ _ _
  add_smul b c x := by
    change Ext.comp x (Ext.mk₀ (rm (φ (b + c)).unop)) (add_zero i) =
      Ext.comp x (Ext.mk₀ (rm (φ b).unop)) (add_zero i) +
        Ext.comp x (Ext.mk₀ (rm (φ c).unop)) (add_zero i)
    rw [map_add, MulOpposite.unop_add]
    exact act_add x _ _
  zero_smul x := by
    change Ext.comp x (Ext.mk₀ (rm (φ 0).unop)) (add_zero i) = 0
    rw [map_zero, MulOpposite.unop_zero]
    exact act_zero x

/-- Functoriality. -/
noncomputable def Emap (f : M →ₗ[A] N) (i : ℕ) : EX φ N i →ₗ[B] EX φ M i where
  toFun x := Ext.comp (Ext.mk₀ (ModuleCat.ofHom f)) x (zero_add i)
  map_add' x y := Ext.comp_add _ _ _ _
  map_smul' b x := (Ext.comp_assoc_of_third_deg_zero (Ext.mk₀ (ModuleCat.ofHom f)) x
    (Ext.mk₀ (rm (φ b).unop)) (zero_add i)).symm

theorem Emap_comp (f : M →ₗ[A] N) (g : N →ₗ[A] K) (i : ℕ) (x : EX φ K i) :
    Emap φ f i (Emap φ g i x) = Emap φ (g ∘ₗ f) i x :=
  Ext.mk₀_comp_mk₀_assoc (ModuleCat.ofHom f) (ModuleCat.ofHom g) x

theorem Emap_id (i : ℕ) (x : EX φ M i) : Emap φ (LinearMap.id : M →ₗ[A] M) i x = x :=
  Ext.mk₀_id_comp x

theorem Emap_zero (i : ℕ) (x : EX φ N i) : Emap φ (0 : M →ₗ[A] N) i x = 0 := by
  exact zero_act (ModuleCat.of A M) x

theorem se {f : M →ₗ[A] N} {g : N →ₗ[A] K} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) :
    (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (by ext x; exact hfg.apply_apply_eq_zero x)).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hfg
  mono_f := (ModuleCat.mono_iff_injective _).2 hf
  epi_g := (ModuleCat.epi_iff_surjective _).2 hg

/-- The connecting map. -/
noncomputable def Edel {f : M →ₗ[A] N} {g : N →ₗ[A] K} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : ℕ) :
    EX φ M i →ₗ[B] EX φ K (i + 1) where
  toFun x := Ext.comp (se hf hfg hg).extClass x (add_comm 1 i)
  map_add' x y := Ext.comp_add _ _ _ _
  map_smul' b x := (Ext.comp_assoc_of_third_deg_zero (se hf hfg hg).extClass x
    (Ext.mk₀ (rm (φ b).unop)) (add_comm 1 i)).symm

variable {f : M →ₗ[A] N} {g : N →ₗ[A] K} (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g)

include hf hfg hg

theorem ex2 (i : ℕ) (x : EX φ N i) (hx : Emap φ f i x = 0) : ∃ y, Emap φ g i y = x :=
  Ext.contravariant_sequence_exact₂ (se hf hfg hg) _ x hx

theorem ex1 (i : ℕ) (x : EX φ M i) (hx : Edel φ hf hfg hg i x = 0) : ∃ y, Emap φ f i y = x :=
  Ext.contravariant_sequence_exact₁ (se hf hfg hg) _ x (add_comm 1 i) hx

theorem ex3 (i : ℕ) (x : EX φ K (i + 1)) (hx : Emap φ g (i + 1) x = 0) :
    ∃ y, Edel φ hf hfg hg i y = x :=
  Ext.contravariant_sequence_exact₃ (se hf hfg hg) _ x hx (add_comm 1 i)

theorem Edel_Emap (i : ℕ) (x : EX φ N i) : Edel φ hf hfg hg i (Emap φ f i x) = 0 :=
  ShortComplex.ShortExact.extClass_comp_assoc (se hf hfg hg) (h := add_comm 1 i) x

omit hf hfg in
theorem Emap_inj0 : Function.Injective (Emap φ g 0) := by
  have : Epi (ModuleCat.ofHom g) := (ModuleCat.epi_iff_surjective _).2 hg
  exact Ext.precomp_mk₀_injective_of_epi (ModuleCat.of A A) (ModuleCat.ofHom g)

theorem sub_mid (i : ℕ) [Subsingleton (EX φ M i)] [Subsingleton (EX φ K i)] :
    Subsingleton (EX φ N i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := ex2 φ hf hfg hg i x (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero]

theorem sub_right (i : ℕ) [Subsingleton (EX φ M i)] [Subsingleton (EX φ N (i + 1))] :
    Subsingleton (EX φ K (i + 1)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := ex3 φ hf hfg hg i x (Subsingleton.elim _ _)
  rw [Subsingleton.elim y 0, map_zero]

theorem Edel_inj (i : ℕ) [Subsingleton (EX φ N i)] :
    Function.Injective (Edel φ hf hfg hg i) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := ex1 φ hf hfg hg i x hx
  rw [Subsingleton.elim y 0, map_zero]

theorem Edel_surj (i : ℕ) [Subsingleton (EX φ N (i + 1))] :
    Function.Surjective (Edel φ hf hfg hg i) := fun x =>
  ex3 φ hf hfg hg i x (Subsingleton.elim _ _)

theorem Emap_inj_succ (i : ℕ) [Subsingleton (EX φ M i)] :
    Function.Injective (Emap φ g (i + 1)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := ex3 φ hf hfg hg i x hx
  rw [Subsingleton.elim y 0, map_zero]

theorem Emap_inj (i : ℕ) (h : ∀ k < i, Subsingleton (EX φ M k)) :
    Function.Injective (Emap φ g i) := by
  cases i with
  | zero => exact Emap_inj0 φ hg
  | succ i =>
    have := h i (by omega)
    exact Emap_inj_succ φ hf hfg hg i

omit hf hfg hg

theorem sub_iso (e : M ≃ₗ[A] N) (i : ℕ) [h : Subsingleton (EX φ M i)] :
    Subsingleton (EX φ N i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have h1 : Emap φ (e.symm : N →ₗ[A] M) i (Emap φ (e : M →ₗ[A] N) i x) = x := by
    rw [Emap_comp]
    convert Emap_id φ i x
    ext; simp
  rw [← h1, Subsingleton.elim (Emap φ (e : M →ₗ[A] N) i x) 0, map_zero]

theorem sub_zero' [Subsingleton M] (i : ℕ) : Subsingleton (EX φ M i) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  rw [← Emap_id φ i x, show (LinearMap.id : M →ₗ[A] M) = 0 from
    LinearMap.ext fun _ => Subsingleton.elim _ _, Emap_zero]

theorem sub_proj [Module.Projective A M] (i : ℕ) : Subsingleton (EX φ M (i + 1)) := by
  have : Projective (ModuleCat.of A M) := (IsProjective.iff_projective (R := A) M).1 inferInstance
  exact Ext.subsingleton_of_projective _ _ i

/-- Linear map underlying a degree zero class. -/
noncomputable def lin (x : EX φ M 0) : M →ₗ[A] A := (Ext.addEquiv₀ x).hom

/-- Degree zero class of a linear map. -/
noncomputable def cls (u : M →ₗ[A] A) : EX φ M 0 := Ext.mk₀ (ModuleCat.ofHom u)

theorem lin_cls (u : M →ₗ[A] A) : lin φ (cls φ u) = u := by
  have : Ext.addEquiv₀ (Ext.addEquiv₀.symm (ModuleCat.ofHom u)) = ModuleCat.ofHom u :=
    AddEquiv.apply_symm_apply _ _
  exact congrArg ModuleCat.Hom.hom this

theorem cls_lin (x : EX φ M 0) : cls φ (lin φ x) = x := Ext.mk₀_addEquiv₀_apply x

theorem lin_inj {x y : EX φ M 0} (h : lin φ x = lin φ y) : x = y := by
  rw [← cls_lin φ x, h, cls_lin]

theorem lin_add (x y : EX φ M 0) : lin φ (x + y) = lin φ x + lin φ y := by
  have : Ext.addEquiv₀ (x + y : Ext _ _ 0) = Ext.addEquiv₀ x + Ext.addEquiv₀ y := map_add _ _ _
  exact congrArg ModuleCat.Hom.hom this

theorem lin_zero : lin φ (0 : EX φ M 0) = 0 := by
  have := lin_add φ (0 : EX φ M 0) 0
  simpa using this

theorem lin_smul (b : B) (x : EX φ M 0) (m : M) :
    lin φ (b • x) m = lin φ x m * (φ b).unop := by
  have : b • x = cls φ (LinearMap.mulRight A (φ b).unop ∘ₗ lin φ x) := by
    conv_lhs => rw [← cls_lin φ x]
    exact Ext.mk₀_comp_mk₀ _ _
  rw [this, lin_cls]; rfl

theorem lin_Emap (f : M →ₗ[A] N) (x : EX φ N 0) (m : M) :
    lin φ (Emap φ f 0 x) m = lin φ x (f m) := by
  have : Emap φ f 0 x = cls φ (lin φ x ∘ₗ f) := by
    conv_lhs => rw [← cls_lin φ x]
    exact Ext.mk₀_comp_mk₀ _ _
  rw [this, lin_cls]; rfl

end delta

section dual

variable (R : Type) [Ring R]

/-- Structure map for left modules. -/
abbrev f1 : Rᵐᵒᵖ →+* Rᵐᵒᵖ := RingHom.id Rᵐᵒᵖ

/-- Structure map for right modules. -/
abbrev f2 : R →+* Rᵐᵒᵖᵐᵒᵖ := (RingEquiv.opOp R : R →+* Rᵐᵒᵖᵐᵒᵖ)

variable {R}
variable {M N K : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup K] [Module R K]

/-- Evaluation functional at `m`. -/
noncomputable def evl (m : M) : EX (f1 R) M 0 →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ where
  toFun x := MulOpposite.op (lin (f1 R) x m)
  map_add' x y := by rw [lin_add]; rfl
  map_smul' b x := by rw [lin_smul]; rfl

/-- Evaluation map to the double dual. -/
noncomputable def ev : M →ₗ[R] EX (f2 R) (EX (f1 R) M 0) 0 where
  toFun m := cls (f2 R) (evl m)
  map_add' m m' := by
    apply lin_inj
    rw [lin_add, lin_cls, lin_cls, lin_cls]
    ext x
    simp [evl]
  map_smul' r m := by
    apply lin_inj
    rw [lin_cls]
    ext x
    rw [RingHom.id_apply, lin_smul, lin_cls]
    simp [evl]

theorem lin_ev (m : M) (x : EX (f1 R) M 0) :
    lin (f2 R) (ev m) x = MulOpposite.op (lin (f1 R) x m) := by
  change lin (f2 R) (cls (f2 R) (evl m)) x = _
  rw [lin_cls]; rfl

theorem ev_nat (f : M →ₗ[R] N) (m : M) :
    Emap (f2 R) (Emap (f1 R) f 0) 0 (ev m) = ev (f m) := by
  apply lin_inj
  ext x
  rw [lin_Emap, lin_ev, lin_ev, lin_Emap]

theorem ev_free_inj (n : ℕ) : Function.Injective (ev (R := R) (M := Fin n → R)) := by
  rw [injective_iff_map_eq_zero]
  intro m hm
  ext i
  have h := lin_ev m (cls (f1 R) (LinearMap.proj i))
  rw [hm, lin_zero, lin_cls] at h
  exact (MulOpposite.op_injective h).symm

theorem free_expand (n : ℕ) (x : EX (f1 R) (Fin n → R) 0) :
    x = ∑ i, MulOpposite.op (lin (f1 R) x (Pi.single i 1)) •
      cls (f1 R) (LinearMap.proj i : (Fin n → R) →ₗ[R] R) := by
  have hsum : ∀ (s : Finset (Fin n)) (F : Fin n → EX (f1 R) (Fin n → R) 0) (m : Fin n → R),
      lin (f1 R) (∑ i ∈ s, F i) m = ∑ i ∈ s, lin (f1 R) (F i) m := by
    intro s F m
    classical
    induction s using Finset.induction_on with
    | empty => simp [lin_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lin_add,
        LinearMap.add_apply, ih]
  apply lin_inj
  refine LinearMap.ext fun m => ?_
  rw [hsum]
  conv_lhs => rw [← Finset.univ_sum_single m]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lin_smul, lin_cls]
  have : (Pi.single i (m i) : Fin n → R) = m i • Pi.single i 1 := by
    rw [← Pi.single_smul]; simp
  rw [this, map_smul]; rfl

theorem ev_free_surj (n : ℕ) : Function.Surjective (ev (R := R) (M := Fin n → R)) := by
  intro g
  refine ⟨fun i => (lin (f2 R) g (cls (f1 R) (LinearMap.proj i))).unop, ?_⟩
  apply lin_inj
  refine LinearMap.ext fun x => ?_
  rw [free_expand n x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, lin_ev, lin_cls]
  rfl

/-- The dual of a free module is free. -/
noncomputable def dualFree (n : ℕ) : EX (f1 R) (Fin n → R) 0 ≃ₗ[Rᵐᵒᵖ] (Fin n → Rᵐᵒᵖ) :=
  LinearEquiv.ofBijective
    ({ toFun := fun x i => MulOpposite.op (lin (f1 R) x (Pi.single i 1))
       map_add' := fun x y => by ext i; simp [lin_add]
       map_smul' := fun b x => by
        ext i
        rw [lin_smul]; rfl } : EX (f1 R) (Fin n → R) 0 →ₗ[Rᵐᵒᵖ] (Fin n → Rᵐᵒᵖ)) (by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro x hx
      rw [free_expand n x]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun hx i
      change MulOpposite.op (lin (f1 R) x (Pi.single i 1)) = 0 at this
      rw [this, zero_smul]
    · intro v
      refine ⟨cls (f1 R) (∑ i, (LinearMap.mulRight R (v i).unop) ∘ₗ LinearMap.proj i), ?_⟩
      ext i
      change MulOpposite.op (lin (f1 R) _ (Pi.single i 1)) = _
      rw [lin_cls]
      simp [LinearMap.sum_apply, Pi.single_apply, ite_mul])

instance (n : ℕ) : Module.Projective Rᵐᵒᵖ (EX (f1 R) (Fin n → R) 0) :=
  Module.Projective.of_equiv (dualFree n).symm

instance (n : ℕ) : Module.Finite Rᵐᵒᵖ (EX (f1 R) (Fin n → R) 0) :=
  Module.Finite.equiv (dualFree n).symm

/-- Left exactness of the dual. -/
theorem dual_exact {f : M →ₗ[R] N} {g : N →ₗ[R] K} (hfg : Function.Exact f g)
    (hg : Function.Surjective g) (x : EX (f1 R) N 0) (hx : Emap (f1 R) f 0 x = 0) :
    ∃ y, Emap (f1 R) g 0 y = x := by
  have h : LinearMap.ker g ≤ LinearMap.ker (lin (f1 R) x) := by
    intro n hn
    obtain ⟨m, rfl⟩ := (hfg n).1 hn
    rw [LinearMap.mem_ker, ← lin_Emap, hx, lin_zero]; rfl
  refine ⟨cls (f1 R) ((LinearMap.ker g).liftQ _ h ∘ₗ
    (g.quotKerEquivOfSurjective hg).symm.toLinearMap), ?_⟩
  apply lin_inj
  refine LinearMap.ext fun n => ?_
  rw [lin_Emap, lin_cls]
  have : (g.quotKerEquivOfSurjective hg).symm (g n) = (LinearMap.ker g).mkQ n := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  change (LinearMap.ker g).liftQ _ h ((g.quotKerEquivOfSurjective hg).symm (g n)) = _
  rw [this]; rfl

/-- The transpose of a map of modules. -/
abbrev Tr (d : M →ₗ[R] N) : Type := EX (f1 R) M 0 ⧸ LinearMap.range (Emap (f1 R) d 0)

theorem exact_sub {S : Type} [Ring S] {V : Type} [AddCommGroup V] [Module S V]
    (I : Submodule S V) : Function.Exact I.subtype I.mkQ := by
  rw [LinearMap.exact_iff]; simp

/-- Biduality step: a module with zero double dual is `Ext^1` of its transpose. -/
theorem bidual {a b : ℕ} (d : (Fin a → R) →ₗ[R] (Fin b → R)) (π : (Fin b → R) →ₗ[R] K)
    (hd : Function.Exact d π) (hπ : Function.Surjective π)
    [h0 : Subsingleton (EX (f2 R) (EX (f1 R) K 0) 0)] :
    Nonempty (K ≃ₗ[R] EX (f2 R) (Tr d) 1) := by
  set ds := Emap (f1 R) d 0 with hds
  let I := LinearMap.range ds
  let q : EX (f1 R) (Fin b → R) 0 →ₗ[Rᵐᵒᵖ] I := ds.rangeRestrict
  have hq : Function.Surjective q := ds.surjective_rangeRestrict
  have hπi : Function.Injective (Emap (f1 R) π 0) := Emap_inj0 (f1 R) hπ
  have hex : Function.Exact (Emap (f1 R) π 0) q := by
    intro x
    constructor
    · intro hx
      exact dual_exact hd hπ x (congrArg Subtype.val hx)
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      change Emap (f1 R) d 0 (Emap (f1 R) π 0 y) = 0
      rw [Emap_comp, hd.linearMap_comp_eq_zero, Emap_zero]
  have hqi : Function.Injective (Emap (f2 R) q 0) := Emap_inj0 (f2 R) hq
  have hqs : Function.Surjective (Emap (f2 R) q 0) := fun x =>
    ex2 (f2 R) hπi hex hq 0 x (Subsingleton.elim _ _)
  let Q := LinearEquiv.ofBijective _ ⟨hqi, hqs⟩
  have hI := exact_sub I
  have : Subsingleton (EX (f2 R) (EX (f1 R) (Fin a → R) 0) (0 + 1)) := sub_proj (f2 R) 0
  let δ := Edel (f2 R) I.injective_subtype hI I.mkQ_surjective 0
  have hδ : Function.Surjective δ := Edel_surj (f2 R) I.injective_subtype hI I.mkQ_surjective 0
  let θ : (Fin b → R) →ₗ[R] EX (f2 R) (Tr d) 1 := δ ∘ₗ Q.symm.toLinearMap ∘ₗ ev
  have hθ : Function.Surjective θ :=
    hδ.comp (Q.symm.surjective.comp (ev_free_surj b))
  have key : ∀ p1, Emap (f2 R) q 0 (Emap (f2 R) I.subtype 0 (ev p1)) = ev (d p1) := by
    intro p1
    rw [Emap_comp]
    exact ev_nat d p1
  have hker : LinearMap.ker π = LinearMap.ker θ := by
    ext p
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hp
      obtain ⟨p1, rfl⟩ := (hd p).1 hp
      change δ (Q.symm (ev (d p1))) = 0
      have : Q.symm (ev (d p1)) = Emap (f2 R) I.subtype 0 (ev p1) := by
        rw [LinearEquiv.symm_apply_eq]; exact (key p1).symm
      rw [this]
      exact Edel_Emap (f2 R) I.injective_subtype hI I.mkQ_surjective 0 _
    · intro hp
      obtain ⟨v, hv⟩ := ex1 (f2 R) I.injective_subtype hI I.mkQ_surjective 0 (Q.symm (ev p)) hp
      obtain ⟨p1, rfl⟩ := ev_free_surj a v
      have h1 : Q (Q.symm (ev p)) = ev (d p1) := by rw [← hv]; exact key p1
      rw [LinearEquiv.apply_symm_apply] at h1
      rw [ev_free_inj b h1]
      exact hd.apply_apply_eq_zero p1
  exact ⟨(π.quotKerEquivOfSurjective hπ).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans (θ.quotKerEquivOfSurjective hθ))⟩

end dual

section core

variable {R : Type} [Ring R]

/-- Classes of left modules closed under extensions and containing the zero modules. -/
structure Good (G : ∀ (M : Type) [AddCommGroup M] [Module R M], Prop) : Prop where
  zero : ∀ (M : Type) [AddCommGroup M] [Module R M], Subsingleton M → G M
  ext : ∀ (M N K : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup K] [Module R K] (f : M →ₗ[R] N) (g : N →ₗ[R] K), Function.Injective f →
    Function.Exact f g → Function.Surjective g → G M → G K → G N

theorem Good.iso {G : ∀ (M : Type) [AddCommGroup M] [Module R M], Prop} (hG : Good G)
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N)
    (h : G M) : G N := by
  refine hG.ext PUnit N M (0 : PUnit →ₗ[R] N) e.symm.toLinearMap
    (Function.injective_of_subsingleton _) ?_ e.symm.surjective (hG.zero _ inferInstance) h
  intro x
  constructor
  · intro hx
    have : e.symm x = 0 := hx
    exact ⟨0, ((LinearEquiv.map_eq_zero_iff _).1 this).symm⟩
  · rintro ⟨y, rfl⟩
    exact map_zero e.symm

theorem tr_proj {a b : ℕ} (d : (Fin a → R) →ₗ[R] (Fin b → R))
    [Module.Projective R ((Fin b → R) ⧸ LinearMap.range d)] : Module.Projective Rᵐᵒᵖ (Tr d) := by
  let I := LinearMap.range d
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property I.mkQ LinearMap.id I.mkQ_surjective
  let p : (Fin b → R) →ₗ[R] (Fin b → R) := LinearMap.id - σ ∘ₗ I.mkQ
  have hp : ∀ x, p x ∈ I := by
    intro x
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    have : I.mkQ (σ (I.mkQ x)) = I.mkQ x := LinearMap.congr_fun hσ (I.mkQ x)
    simp only [p, LinearMap.sub_apply, map_sub, LinearMap.id_apply, LinearMap.comp_apply, this,
      sub_self]
  obtain ⟨u, hu⟩ := Module.projective_lifting_property d.rangeRestrict (p.codRestrict I hp)
    d.surjective_rangeRestrict
  have hu' : ∀ x, d (u x) = p x := fun x => congrArg Subtype.val (LinearMap.congr_fun hu x)
  have hdud : d ∘ₗ u ∘ₗ d = d := by
    refine LinearMap.ext fun x => ?_
    change d (u (d x)) = d x
    rw [hu']
    have : I.mkQ (d x) = 0 := (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
    simp only [p, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, this, map_zero,
      sub_zero]
  let ds := Emap (f1 R) d 0
  let us := Emap (f1 R) u 0
  have h1 : ∀ x, ds (us (ds x)) = ds x := by
    intro x
    change Emap _ d 0 (Emap _ u 0 (Emap _ d 0 x)) = _
    rw [Emap_comp, Emap_comp, hdud]
  let r : EX (f1 R) (Fin a → R) 0 →ₗ[Rᵐᵒᵖ] EX (f1 R) (Fin a → R) 0 := LinearMap.id - ds ∘ₗ us
  have hr : LinearMap.range ds ≤ LinearMap.ker r := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    change ds x - ds (us (ds x)) = 0
    rw [h1, sub_self]
  refine Module.Projective.of_split ((LinearMap.range ds).liftQ r hr) (LinearMap.range ds).mkQ ?_
  refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
  change (LinearMap.range ds).mkQ (x - ds (us x)) = (LinearMap.range ds).mkQ x
  rw [map_sub, sub_eq_self]
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨_, rfl⟩

theorem exists_free [IsNoetherianRing R] (M : Type) [AddCommGroup M] [Module R M]
    [Module.Finite R M] : ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] M), Function.Surjective f :=
  Module.Finite.exists_fin' R M

theorem exact_mk {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (d : M →ₗ[R] N) : Function.Exact d (LinearMap.range d).mkQ := by
  rw [LinearMap.exact_iff]; simp

theorem mainInd [IsNoetherianRing R] {G : ∀ (M : Type) [AddCommGroup M] [Module R M], Prop}
    (hG : Good G) (m : ℕ) : ∀ (s a b : ℕ) (d : (Fin a → R) →ₗ[R] (Fin b → R)),
    HasProjectiveDimensionLT (ModuleCat.of R ((Fin b → R) ⧸ LinearMap.range d)) (m + 1) →
    (∀ (i : ℕ) (H : Type) [AddCommGroup H] [Module Rᵐᵒᵖ H],
      (H ≃ₗ[Rᵐᵒᵖ] EX (f1 R) ((Fin b → R) ⧸ LinearMap.range d) (i + 1)) →
      Subsingleton (EX (f2 R) H (i + s)) ∧ ∀ N : Submodule R (EX (f2 R) H (i + s + 1)), G N) →
    G (EX (f2 R) (Tr d) (s + 1)) := by
  induction m with
  | zero =>
    intro s a b d hpd _
    have h1 : Projective (ModuleCat.of R ((Fin b → R) ⧸ LinearMap.range d)) :=
      projective_iff_hasProjectiveDimensionLT_one.2 hpd
    have h2 : Module.Projective R ((Fin b → R) ⧸ LinearMap.range d) :=
      (IsProjective.iff_projective (R := R) _).2 h1
    have h3 := tr_proj d
    exact hG.zero _ (sub_proj (f2 R) s)
  | succ m ih =>
    intro s a b d hpd hyp
    obtain ⟨c, e0, he0⟩ := exists_free (R := R) (LinearMap.ker d)
    let e : (Fin c → R) →ₗ[R] (Fin a → R) := (LinearMap.ker d).subtype ∘ₗ e0
    have hre : LinearMap.range e = LinearMap.ker d := by
      rw [LinearMap.range_comp, LinearMap.range_eq_top.2 he0, Submodule.map_top,
        Submodule.range_subtype]
    have hed : Function.Exact e d := LinearMap.exact_iff.2 hre.symm
    let j : ((Fin a → R) ⧸ LinearMap.range e) →ₗ[R] (Fin b → R) :=
      (LinearMap.range e).liftQ d hre.le
    have hj : Function.Injective j := by
      rw [← LinearMap.ker_eq_bot]
      exact Submodule.ker_liftQ_eq_bot _ _ _ hre.ge
    have hrj : LinearMap.range j = LinearMap.range d := Submodule.range_liftQ _ _ _
    have hje : Function.Exact j (LinearMap.range d).mkQ := by
      rw [LinearMap.exact_iff, hrj]; simp
    have hmk := (LinearMap.range d).mkQ_surjective
    have hPb : Projective (ModuleCat.of R (Fin b → R)) :=
      (IsProjective.iff_projective (R := R) _).1 inferInstance
    have hpd' : HasProjectiveDimensionLT (ModuleCat.of R ((Fin a → R) ⧸ LinearMap.range e))
        (m + 1) :=
      (se hj hje hmk).hasProjectiveDimensionLT_X₁ (m + 1)
        (hasProjectiveDimensionLT_of_ge (ModuleCat.of R (Fin b → R)) 1 (m + 1) (by omega)) hpd
    have hPbs : ∀ i, Subsingleton (EX (f1 R) (Fin b → R) (i + 1)) := fun i => sub_proj (f1 R) i
    have key := ih (s + 1) c a e hpd' (by
      intro i H _ _ E
      have := hyp (i + 1) H (E.trans (LinearEquiv.ofBijective (Edel (f1 R) hj hje hmk (i + 1))
        ⟨Edel_inj (f1 R) hj hje hmk (i + 1), Edel_surj (f1 R) hj hje hmk (i + 1)⟩))
      rwa [show i + 1 + s = i + (s + 1) by omega] at this)
    set ds := Emap (f1 R) d 0 with hds
    set es := Emap (f1 R) e 0 with hes
    have hdes : ∀ x, es (ds x) = 0 := by
      intro x
      rw [hes, hds, Emap_comp, hed.linearMap_comp_eq_zero, Emap_zero]
    let t : Tr d →ₗ[Rᵐᵒᵖ] LinearMap.range es := (LinearMap.range ds).liftQ es.rangeRestrict (by
      rintro _ ⟨x, rfl⟩
      exact Subtype.ext (hdes x))
    have ht : Function.Surjective t := by
      intro y
      obtain ⟨x, rfl⟩ := es.surjective_rangeRestrict y
      exact ⟨(LinearMap.range ds).mkQ x, rfl⟩
    -- the kernel of `t` is `Ext^1`
    let ps := Emap (f1 R) (LinearMap.range e).mkQ 0
    have hmke := (LinearMap.range e).mkQ_surjective
    have hpsi : Function.Injective ps := Emap_inj0 (f1 R) hmke
    let ω : EX (f1 R) ((Fin a → R) ⧸ LinearMap.range e) 0 →ₗ[Rᵐᵒᵖ] Tr d :=
      (LinearMap.range ds).mkQ ∘ₗ ps
    have hpj : ∀ x, ps (Emap (f1 R) j 0 x) = ds x := by
      intro x
      change Emap _ _ 0 (Emap _ _ 0 x) = _
      rw [Emap_comp]
      rfl
    have hωr : LinearMap.range ω = LinearMap.ker t := by
      ext z
      obtain ⟨x, rfl⟩ := (LinearMap.range ds).mkQ_surjective z
      constructor
      · rintro ⟨y, hy⟩
        rw [← hy, LinearMap.mem_ker]
        apply Subtype.ext
        change Emap (f1 R) e 0 (Emap (f1 R) (LinearMap.range e).mkQ 0 y) = 0
        rw [Emap_comp, (exact_mk e).linearMap_comp_eq_zero, Emap_zero]
      · intro hx
        obtain ⟨y, hy⟩ := dual_exact (exact_mk e) hmke x (congrArg Subtype.val hx)
        exact ⟨y, congrArg (LinearMap.range ds).mkQ hy⟩
    let D := Edel (f1 R) hj hje hmk 0
    have hD : Function.Surjective D := Edel_surj (f1 R) hj hje hmk 0
    have hωk : LinearMap.ker ω = LinearMap.ker D := by
      ext y
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      constructor
      · intro hy
        obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 hy
        have : y = Emap (f1 R) j 0 x := hpsi (by rw [hpj]; exact hx.symm)
        rw [this]
        exact Edel_Emap (f1 R) hj hje hmk 0 x
      · intro hy
        obtain ⟨x, rfl⟩ := ex1 (f1 R) hj hje hmk 0 y hy
        change (LinearMap.range ds).mkQ (ps (Emap (f1 R) j 0 x)) = 0
        rw [hpj]
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
    let E : LinearMap.ker t ≃ₗ[Rᵐᵒᵖ] EX (f1 R) ((Fin b → R) ⧸ LinearMap.range d) (0 + 1) :=
      (LinearEquiv.ofEq _ _ hωr.symm).trans (ω.quotKerEquivRange.symm.trans
        ((Submodule.quotEquivOfEq _ _ hωk).trans (D.quotKerEquivOfSurjective hD)))
    obtain ⟨hs0, hs1⟩ := hyp 0 (LinearMap.ker t) E
    rw [Nat.zero_add] at hs0 hs1
    have ht1 : Function.Exact (LinearMap.ker t).subtype t := by
      rw [LinearMap.exact_iff]; simp
    -- `Ext` of the image
    have hI := exact_sub (LinearMap.range es)
    have hPc : ∀ i, Subsingleton (EX (f2 R) (EX (f1 R) (Fin c → R) 0) (i + 1)) :=
      fun i => sub_proj (f2 R) i
    have hJ : G (EX (f2 R) (LinearMap.range es) (s + 1)) :=
      hG.iso (LinearEquiv.ofBijective
        (Edel (f2 R) (LinearMap.range es).injective_subtype hI
          (LinearMap.range es).mkQ_surjective (s + 1))
        ⟨Edel_inj (f2 R) _ _ _ (s + 1), Edel_surj (f2 R) _ _ _ (s + 1)⟩).symm key
    let u := Emap (f2 R) (LinearMap.ker t).subtype (s + 1)
    refine hG.ext _ _ _ (Emap (f2 R) t (s + 1)) u.rangeRestrict
      (Emap_inj_succ (f2 R) (LinearMap.ker t).injective_subtype ht1 ht s) ?_
      u.surjective_rangeRestrict hJ (hs1 _)
    intro x
    constructor
    · intro hx
      exact ex2 (f2 R) (LinearMap.ker t).injective_subtype ht1 ht (s + 1) x
        (congrArg Subtype.val hx)
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      change Emap (f2 R) _ _ (Emap (f2 R) _ _ y) = 0
      rw [Emap_comp, ht1.linearMap_comp_eq_zero, Emap_zero]

/-- Core step. -/
theorem core [IsNoetherianRing R] {G : ∀ (M : Type) [AddCommGroup M] [Module R M], Prop}
    (hG : Good G) (m : ℕ) (X : Type) [AddCommGroup X] [Module R X] [Module.Finite R X]
    (hpd : HasProjectiveDimensionLT (ModuleCat.of R X) (m + 1))
    (h0 : Subsingleton (EX (f2 R) (EX (f1 R) X 0) 0))
    (hyp : ∀ (i : ℕ) (H : Type) [AddCommGroup H] [Module Rᵐᵒᵖ H],
      (H ≃ₗ[Rᵐᵒᵖ] EX (f1 R) X (i + 1)) →
      Subsingleton (EX (f2 R) H i) ∧ ∀ N : Submodule R (EX (f2 R) H (i + 1)), G N) : G X := by
  obtain ⟨b, π, hπ⟩ := exists_free (R := R) X
  obtain ⟨a, d0, hd0⟩ := exists_free (R := R) (LinearMap.ker π)
  let d : (Fin a → R) →ₗ[R] (Fin b → R) := (LinearMap.ker π).subtype ∘ₗ d0
  have hrd : LinearMap.range d = LinearMap.ker π := by
    rw [LinearMap.range_comp, LinearMap.range_eq_top.2 hd0, Submodule.map_top,
      Submodule.range_subtype]
  have hd : Function.Exact d π := LinearMap.exact_iff.2 hrd.symm
  let e : ((Fin b → R) ⧸ LinearMap.range d) ≃ₗ[R] X :=
    (Submodule.quotEquivOfEq _ _ hrd).trans (π.quotKerEquivOfSurjective hπ)
  obtain ⟨B⟩ := bidual d π hd hπ
  refine hG.iso B.symm ?_
  refine mainInd hG m 0 a b d (hasProjectiveDimensionLT_of_iso e.symm.toModuleIso (m + 1)) ?_
  intro i H _ _ E
  refine hyp i H (E.trans (LinearEquiv.ofBijective (Emap (f1 R) e.symm.toLinearMap (i + 1)) ?_))
  constructor
  · intro x y hxy
    have := congrArg (Emap (f1 R) e.toLinearMap (i + 1)) hxy
    rwa [Emap_comp, Emap_comp, show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id by
      ext; simp, Emap_id, Emap_id] at this
  · intro x
    refine ⟨Emap (f1 R) e.toLinearMap (i + 1) x, ?_⟩
    rw [Emap_comp, show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id by ext; simp, Emap_id]

end core


section auslander

open OMA.S_mo_289562

variable {R : Type} [Ring R]

/-- Auslander condition for finite left modules. -/
def A1 (R : Type) [Ring R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M], Module.Finite R M → ∀ (i : ℕ)
    (N : Submodule Rᵐᵒᵖ (EX (f1 R) M i)) (k : ℕ), k < i → Subsingleton (EX (f2 R) N k)

/-- Auslander condition for finite right modules. -/
def A2 (R : Type) [Ring R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module Rᵐᵒᵖ M], Module.Finite Rᵐᵒᵖ M → ∀ (i : ℕ)
    (N : Submodule R (EX (f2 R) M i)) (k : ℕ), k < i → Subsingleton (EX (f1 R) N k)

theorem fin_EX [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] (i : ℕ) :
    ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      Module.Finite Rᵐᵒᵖ (EX (f1 R) M i) := by
  induction i with
  | zero =>
    intro M _ _ _
    obtain ⟨b, π, hπ⟩ := exists_free (R := R) M
    exact Module.Finite.of_injective (Emap (f1 R) π 0) (Emap_inj0 (f1 R) hπ)
  | succ i ih =>
    intro M _ _ _
    obtain ⟨b, π, hπ⟩ := exists_free (R := R) M
    have := ih (LinearMap.ker π)
    have h1 : Function.Exact (LinearMap.ker π).subtype π := by
      rw [LinearMap.exact_iff]; simp
    have h2 : Subsingleton (EX (f1 R) (Fin b → R) (i + 1)) := sub_proj (f1 R) i
    exact Module.Finite.of_surjective _
      (Edel_surj (f1 R) (LinearMap.ker π).injective_subtype h1 hπ i)

/-- Grade at least `j`. -/
def Gr (M : Type) [AddCommGroup M] [Module R M] (j : ℕ) : Prop :=
  ∀ k < j, Subsingleton (EX (f1 R) M k)

theorem good_Gr (j : ℕ) : Good (R := R) (fun M i1 i2 => @Gr R _ M i1 i2 j) where
  zero M _ _ h k _ := sub_zero' (f1 R) k
  ext M N K _ _ _ _ _ _ f g hf hfg hg h1 h2 k hk := by
    have := h1 k hk
    have := h2 k hk
    exact sub_mid (f1 R) hf hfg hg k

theorem good_sub : Good (R := R) (fun M _ _ => Subsingleton M) where
  zero M _ _ h := h
  ext M N K _ _ _ _ _ _ f g hf hfg hg h1 h2 := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨y, rfl⟩ := (hfg x).1 (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0, map_zero]

theorem topEX (h1 : A1 R) (M : Type) [AddCommGroup M] [Module R M] [hf : Module.Finite R M]
    (i k : ℕ) (hk : k < i) : Subsingleton (EX (f2 R) (EX (f1 R) M i) k) := by
  have := h1 M hf i ⊤ k hk
  exact sub_iso (f2 R) Submodule.topEquiv k

variable [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ]

/-- Step B: raise the grade by one. -/
theorem raise (h1 : A1 R) (h2 : A2 R) (n j : ℕ) (X : Type) [AddCommGroup X] [Module R X]
    [Module.Finite R X] (hpd : HasProjectiveDimensionLT (ModuleCat.of R X) (n + 1))
    (hg : Gr (R := R) X j) (hs : Subsingleton (EX (f2 R) (EX (f1 R) X j) j)) :
    Gr (R := R) X (j + 1) := by
  refine core (good_Gr (R := R) (j + 1)) n X hpd ?_ ?_
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact hs
    · have := hg 0 hj
      exact sub_zero' (f2 R) 0
  · intro i H _ _ E
    have hfin : Module.Finite Rᵐᵒᵖ H := by
      have := fin_EX (R := R) (i + 1) X
      exact Module.Finite.equiv E.symm
    constructor
    · have := topEX h1 X (i + 1) i (by omega)
      exact sub_iso (f2 R) E.symm i
    · intro N k hk
      by_cases hki : k < i + 1
      · exact h2 H hfin (i + 1) N k hki
      · have hH : Subsingleton (EX (f2 R) H (i + 1)) := by
          rcases Nat.lt_or_ge (i + 1) j with h | h
          · have := hg (i + 1) h
            have : Subsingleton H := E.toEquiv.subsingleton
            exact sub_zero' (f2 R) _
          · obtain rfl : j = i + 1 := by omega
            exact sub_iso (f2 R) E.symm _
        exact sub_zero' (f1 R) k

theorem vanish (n : ℕ) (X : Type) [AddCommGroup X] [Module R X]
    [Module.Finite R X] (hpd : HasProjectiveDimensionLT (ModuleCat.of R X) (n + 1))
    (hg : Gr (R := R) X (n + 1)) : Subsingleton X := by
  have hall : ∀ k, Subsingleton (EX (f1 R) X k) := by
    intro k
    by_cases hk : k < n + 1
    · exact hg k hk
    · exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of R X) (n + 1) k (by omega) _
  refine core (good_sub (R := R)) n X hpd ?_ ?_
  · have := hall 0
    exact sub_zero' (f2 R) 0
  · intro i H _ _ E
    have := hall (i + 1)
    have : Subsingleton H := E.toEquiv.subsingleton
    have h3 : ∀ k, Subsingleton (EX (f2 R) H k) := fun k => sub_zero' (f2 R) k
    exact ⟨h3 i, fun N => inferInstance⟩

/-- `Ext^i(X)` embedded in `Ext^{i+1}(K)` has vanishing `Ext^i`. -/
theorem emb_sub (h1 : A1 R) (X K : Type) [AddCommGroup X] [Module R X]
    [AddCommGroup K] [Module R K] [hK : Module.Finite R K] (i : ℕ)
    (δ : EX (f1 R) X i →ₗ[Rᵐᵒᵖ] EX (f1 R) K (i + 1)) (hδ : Function.Injective δ) :
    Subsingleton (EX (f2 R) (EX (f1 R) X i) i) := by
  have := h1 K hK (i + 1) (LinearMap.range δ) i (by omega)
  exact sub_iso (f2 R) (LinearEquiv.ofInjective δ hδ).symm i

variable {M N K : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup K] [Module R K] {f : M →ₗ[R] N} {g : N →ₗ[R] K}

theorem gr_sub (h1 : A1 R) (h2 : A2 R) (n : ℕ)
    (hgl : ∀ (X : Type) [AddCommGroup X] [Module R X],
      HasProjectiveDimensionLT (ModuleCat.of R X) (n + 1))
    [Module.Finite R M] [Module.Finite R K]
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (j : ℕ) (hN : Gr (R := R) N j) : Gr (R := R) M j := by
  have : ∀ i ≤ j, Gr (R := R) M i := by
    intro i
    induction i with
    | zero => intro _ k hk; omega
    | succ i ih =>
      intro hi
      have := hN i (by omega)
      exact raise h1 h2 n i M (hgl M) (ih (by omega))
        (emb_sub h1 M K i _ (Edel_inj (f1 R) hf hfg hg i))
  exact this j le_rfl

omit [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] in
theorem gr_quot (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g)
    (j : ℕ) (hN : Gr (R := R) N j) (hM : Gr (R := R) M j) : Gr (R := R) K j := by
  intro k hk
  cases k with
  | zero =>
    have := hN 0 hk
    exact (Emap_inj0 (f1 R) hg).subsingleton
  | succ k =>
    have := hN (k + 1) hk
    have := hM k (by omega)
    exact sub_right (f1 R) hf hfg hg k

/-- Subquotient of `R`. -/
abbrev Q (U V : Submodule R R) : Type := V ⧸ U.submoduleOf V

/-- Inclusion of subquotients. -/
def qi (U : Submodule R R) {V W : Submodule R R} (h : V ≤ W) : Q U V →ₗ[R] Q U W :=
  Submodule.mapQ _ _ (Submodule.inclusion h) (fun _ hx => hx)

/-- Projection of subquotients. -/
def qp {U V : Submodule R R} (h : U ≤ V) (W : Submodule R R) : Q U W →ₗ[R] Q V W :=
  Submodule.mapQ _ _ LinearMap.id (fun _ hx => h hx)

omit [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] in
theorem qi_inj (U : Submodule R R) {V W : Submodule R R} (h : V ≤ W) :
    Function.Injective (qi U h) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have : Submodule.inclusion h x ∈ U.submoduleOf W := (Submodule.Quotient.mk_eq_zero _).1 hx
  exact (Submodule.Quotient.mk_eq_zero _).2 this

omit [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] in
theorem qp_surj {U V : Submodule R R} (h : U ≤ V) (W : Submodule R R) :
    Function.Surjective (qp h W) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨Submodule.Quotient.mk x, rfl⟩

omit [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] in
theorem q_exact {U V W : Submodule R R} (h : U ≤ V) (h' : V ≤ W) :
    Function.Exact (qi U h') (qp h W) := by
  intro x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  constructor
  · intro hx
    have : x ∈ V.submoduleOf W := (Submodule.Quotient.mk_eq_zero _).1 hx
    exact ⟨Submodule.Quotient.mk ⟨x.1, this⟩, rfl⟩
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← hy]
    exact (Submodule.Quotient.mk_eq_zero _).2 y.2

omit [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] in
theorem qp_qp {U V W : Submodule R R} (h : U ≤ V) (h' : V ≤ W) (Z : Submodule R R) :
    qp h' Z ∘ₗ qp h Z = qp (h.trans h') Z := by
  refine Submodule.linearMap_qext _ ?_
  rfl

/-- Along a descending chain the grade of the factors eventually goes up. -/
theorem chain (h1 : A1 R) (h2 : A2 R) (n : ℕ)
    (hgl : ∀ (X : Type) [AddCommGroup X] [Module R X],
      HasProjectiveDimensionLT (ModuleCat.of R X) (n + 1))
    (U V : Submodule R R) (j : ℕ) (hj : Gr (R := R) (Q U V) j) (a : ℕ → Submodule R R)
    (ha : ∀ i, a (i + 1) ≤ a i) (hU : ∀ i, U ≤ a i) (hV : ∀ i, a i ≤ V) :
    ∃ N, ∀ i, N ≤ i → Gr (R := R) (Q (a (i + 1)) (a i)) (j + 1) := by
  have hsub : ∀ i, Gr (R := R) (Q U (a i)) j := fun i =>
    gr_sub h1 h2 n hgl (qi_inj U (hV i)) (q_exact (hU i) (hV i)) (qp_surj (hU i) V) j hj
  have hquo : ∀ i, Gr (R := R) (Q (a i) V) j := fun i =>
    gr_quot (qi_inj U (hV i)) (q_exact (hU i) (hV i)) (qp_surj (hU i) V) j hj (hsub i)
  have hfac : ∀ i, Gr (R := R) (Q (a (i + 1)) (a i)) j := fun i =>
    gr_sub h1 h2 n hgl (qi_inj _ (hV i)) (q_exact (ha i) (hV i)) (qp_surj (ha i) V) j (hquo (i + 1))
  let W : ℕ → Submodule Rᵐᵒᵖ (EX (f1 R) (Q U V) j) := fun i =>
    LinearMap.range (Emap (f1 R) (qp (hU i) V) j)
  have hcomp : ∀ i x, Emap (f1 R) (qp (hU (i + 1)) V) j (Emap (f1 R) (qp (ha i) V) j x) =
      Emap (f1 R) (qp (hU i) V) j x := by
    intro i x
    rw [Emap_comp, qp_qp]
  have hW : Monotone W := by
    refine monotone_nat_of_le_succ fun i => ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, hcomp i x⟩
  have := fin_EX (R := R) j (Q U V)
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2
    (inferInstance : IsNoetherian Rᵐᵒᵖ (EX (f1 R) (Q U V) j)) ⟨W, hW⟩
  refine ⟨N, fun i hi => ?_⟩
  have hWi : W (i + 1) = W i := by
    have e1 : W N = W i := hN i hi
    have e2 : W N = W (i + 1) := hN (i + 1) (by omega)
    rw [← e1, ← e2]
  have hinj : Function.Injective (Emap (f1 R) (qp (hU (i + 1)) V) j) :=
    Emap_inj (f1 R) (qi_inj U (hV (i + 1))) (q_exact (hU (i + 1)) (hV (i + 1)))
      (qp_surj (hU (i + 1)) V) j (hsub (i + 1))
  have hsurj : Function.Surjective (Emap (f1 R) (qp (ha i) V) j) := by
    intro x
    have hx : Emap (f1 R) (qp (hU (i + 1)) V) j x ∈ W i := hWi ▸ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hinj (by rw [hcomp, hy])⟩
  have E1 := qi_inj (a (i + 1)) (hV i)
  have E2 := q_exact (ha i) (hV i)
  have E3 := qp_surj (ha i) V
  refine raise h1 h2 n j _ (hgl _) (hfac i)
    (emb_sub h1 _ (Q (a i) V) j (Edel (f1 R) E1 E2 E3 j) ?_)
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := ex1 (f1 R) E1 E2 E3 j x hx
  obtain ⟨z, rfl⟩ := hsurj y
  rw [Emap_comp, E2.linearMap_comp_eq_zero, Emap_zero]

theorem krull (h1 : A1 R) (h2 : A2 R) (n : ℕ)
    (hgl : ∀ (X : Type) [AddCommGroup X] [Module R X],
      HasProjectiveDimensionLT (ModuleCat.of R X) (n + 1)) (k : ℕ) :
    ∀ (j : ℕ), j + k = n → ∀ (U V : Submodule R R), Gr (R := R) (Q U V) j →
      ∀ S : Set (Submodule R R), (∀ x ∈ S, U ≤ x ∧ x ≤ V) → HasKrullDevLe k S := by
  induction k with
  | zero =>
    intro j hj U V hG S hS a haS ha
    obtain ⟨N, hN⟩ := chain h1 h2 n hgl U V j hG a ha (fun i => (hS _ (haS i)).1)
      (fun i => (hS _ (haS i)).2)
    refine ⟨N, fun i hi => le_antisymm (ha i) ?_⟩
    have h3 := hN i hi
    obtain rfl : j = n := by omega
    have h4 := vanish j _ (hgl _) h3
    intro x hx
    have : (Submodule.Quotient.mk ⟨x, hx⟩ : Q (a (i + 1)) (a i)) = 0 := Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero ((a (i + 1)).submoduleOf (a i))).1 this
  | succ k ih =>
    intro j hj U V hG S hS a haS ha
    obtain ⟨N, hN⟩ := chain h1 h2 n hgl U V j hG a ha (fun i => (hS _ (haS i)).1)
      (fun i => (hS _ (haS i)).2)
    exact ⟨N, fun i hi => ih (j + 1) (by omega) (a (i + 1)) (a i) (hN i hi) _
      (fun x hx => hx.2)⟩

omit [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ] in
theorem gl_pd (n : ℕ) (h : leftGlobalDim R ≤ (n : ℕ∞)) (X : Type) [AddCommGroup X] [Module R X] :
    HasProjectiveDimensionLT (ModuleCat.of R X) (n + 1) := by
  refine HasProjectiveDimensionLT.mk fun i hi Y e => ?_
  by_contra hne
  have hnt : Nontrivial (Ext.{0} (ModuleCat.of R X) Y i) := ⟨⟨e, 0, hne⟩⟩
  have h3 : (i : ℕ∞) ≤ projDim R (ModuleCat.of R X) :=
    le_iSup_of_le Y (le_iSup_of_le i (le_iSup_of_le hnt le_rfl))
  have h4 : (i : ℕ∞) ≤ n := h3.trans ((le_iSup (projDim R) (ModuleCat.of R X)).trans h)
  have : i ≤ n := by exact_mod_cast h4
  omega

end auslander

end OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3

open OMA.P_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_mo_289562_R1_H2_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro R _ _ _ n hgd haus
  obtain ⟨hl, hr⟩ := haus
  have h1 : A1 R := fun M _ _ hM i N k hk =>
    hl (ModuleCat.of R M) hM i (inferInstance : Module Rᵐᵒᵖ (EX (f1 R) M i))
      (fun _ _ => rfl) N k hk
  have h2 : A2 R := fun M _ _ hM i N k hk =>
    hr (ModuleCat.of Rᵐᵒᵖ M) hM i (inferInstance : Module R (EX (f2 R) M i))
      (fun _ _ => rfl) N k hk
  exact krull h1 h2 n (gl_pd n hgd) n 0 (Nat.zero_add n) ⊥ ⊤
    (fun k hk => absurd hk (Nat.not_lt_zero k)) _ (fun x _ => ⟨bot_le, le_top⟩)
