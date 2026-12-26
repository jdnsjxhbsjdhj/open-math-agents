import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2`:
If a left and right Noetherian ring `R` is isomorphic to `Polynomial S` for a ring `S` of finite
left global dimension, then every cyclic right `R`-module has finite projective dimension.

Structure of the proof:
1. Bridge `OMA.S_mo_289562.projDim R M ≤ n` with Mathlib's `HasProjectiveDimensionLE M n`.
2. Noncommutative Hilbert's Syzygy Theorem: for any ring `S` and `d : ℕ`,
   `leftGlobalDim S ≤ d → leftGlobalDim (Polynomial S) ≤ d + 1`, via the exact functor
   `M ↦ (ℕ →₀ M)` and the canonical short exact sequence `0 → E(M) → E(M) → M → 0`.
3. Left-to-right dimension transfer for right Noetherian rings:
   `leftGlobalDim R ≤ d → ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J) ≤ d`,
   via Pontryagin/character duality into `AddCircle (1 : ℚ)` and Villamayor's splitting lemma
   (every finitely presented flat right module is projective).
-/

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

/-! ### Part 1: Bridge between `projDim` and `HasProjectiveDimensionLE` -/

lemma hasProjectiveDimensionLE_iff_projDim_le (R : Type) [Ring R]
    (M : ModuleCat.{0} R) (n : ℕ) :
    HasProjectiveDimensionLE M n ↔ projDim R M ≤ (n : ℕ∞) := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  constructor
  · intro hM
    unfold projDim
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hlt
    have hk : n + 1 ≤ k := by
      have : ¬ (k ≤ n) := fun h => hlt (Nat.cast_le.mpr h)
      omega
    have hsub : Subsingleton (Ext.{0} M N k) :=
      HasProjectiveDimensionLT.subsingleton M (n + 1) k hk N
    exact not_subsingleton_iff_nontrivial.mpr hnt hsub
  · intro hle
    refine HasProjectiveDimensionLT.mk fun i hi Y e => ?_
    by_contra he
    have hnt : Nontrivial (Ext.{0} M Y i) := ⟨⟨e, 0, he⟩⟩
    have hi_le : (i : ℕ∞) ≤ projDim R M :=
      le_iSup_of_le Y (le_iSup_of_le i (le_iSup_of_le hnt le_rfl))
    have : (i : ℕ∞) ≤ (n : ℕ∞) := hi_le.trans hle
    have : i ≤ n := Nat.cast_le.mp this
    omega

lemma hasProjectiveDimensionLE_of_leftGlobalDim_le (R : Type) [Ring R] (d : ℕ)
    (hgd : leftGlobalDim R ≤ (d : ℕ∞)) (M : ModuleCat.{0} R) :
    HasProjectiveDimensionLE M d := by
  rw [hasProjectiveDimensionLE_iff_projDim_le]
  exact (le_iSup (projDim R) M).trans hgd

lemma leftGlobalDim_le_of_forall_hasProjectiveDimensionLE (R : Type) [Ring R] (d : ℕ)
    (h : ∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M d) :
    leftGlobalDim R ≤ (d : ℕ∞) :=
  iSup_le fun M => (hasProjectiveDimensionLE_iff_projDim_le R M d).mp (h M)

lemma leftGlobalDim_of_ringEquiv {R S : Type} [Ring R] [Ring S] (e : R ≃+* S) (d : ℕ)
    (h : leftGlobalDim S ≤ (d : ℕ∞)) : leftGlobalDim R ≤ (d : ℕ∞) := by
  apply leftGlobalDim_le_of_forall_hasProjectiveDimensionLE
  intro M
  let _ : Module S M := Module.compHom M (RingHomClass.toRingHom e.symm)
  have hM : HasProjectiveDimensionLE (ModuleCat.of S M) d :=
    hasProjectiveDimensionLE_of_leftGlobalDim_le S d h (ModuleCat.of S M)
  let _ : RingHomInvPair (RingHomClass.toRingHom e.symm) (RingHomClass.toRingHom e) :=
    RingHomInvPair.of_ringEquiv e.symm
  let _ : RingHomInvPair (RingHomClass.toRingHom e) (RingHomClass.toRingHom e.symm) :=
    RingHomInvPair.of_ringEquiv e
  let eqv : ModuleCat.of S M ≃ₛₗ[RingHomClass.toRingHom e.symm] M :=
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv e.symm eqv d

/-! ### Part 2: Noncommutative Hilbert's Syzygy Theorem -/

/-- The scalar-extension module `S[X] ⊗_S M` realized concretely as `ℕ →₀ M`. -/
structure PolyMod (S M : Type) [AddCommGroup M] where
  val : ℕ →₀ M

namespace PolyMod

section Basic

variable {S M N : Type} [Ring S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]

instance : Zero (PolyMod S M) := ⟨⟨0⟩⟩
noncomputable instance : Add (PolyMod S M) := ⟨fun a b => ⟨a.val + b.val⟩⟩
noncomputable instance : Neg (PolyMod S M) := ⟨fun a => ⟨-a.val⟩⟩
noncomputable instance : Sub (PolyMod S M) := ⟨fun a b => ⟨a.val - b.val⟩⟩

omit [Ring S] [Module S M] in
lemma ext {a b : PolyMod S M} (h : a.val = b.val) : a = b := by
  cases a; cases b; congr

noncomputable instance : AddCommGroup (PolyMod S M) where
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val)
  add_zero a := ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext (neg_add_cancel a.val)
  add_comm a b := ext (add_comm a.val b.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)

noncomputable def smulVal (p : Polynomial S) (f : ℕ →₀ M) : ℕ →₀ M :=
  p.sum fun b s => f.sum fun a m => Finsupp.single (a + b) (s • m)

lemma smulVal_single (b : ℕ) (s : S) (a : ℕ) (m : M) :
    smulVal (Polynomial.monomial b s) (Finsupp.single a m) =
      Finsupp.single (a + b) (s • m) := by
  unfold smulVal
  rw [Polynomial.sum_monomial_index s _ (by simp)]
  rw [Finsupp.sum_single_index (by simp)]

lemma smulVal_add_left (p q : Polynomial S) (f : ℕ →₀ M) :
    smulVal (p + q) f = smulVal p f + smulVal q f := by
  unfold smulVal
  rw [Polynomial.sum_add_index p q _ (fun b => by simp)]
  intro b s₁ s₂
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [add_smul, Finsupp.single_add]

lemma smulVal_add_right (p : Polynomial S) (f g : ℕ →₀ M) :
    smulVal p (f + g) = smulVal p f + smulVal p g := by
  unfold smulVal
  rw [← Polynomial.sum_add]
  have heq : (fun (b : ℕ) (s : S) => (f + g).sum fun a m => Finsupp.single (a + b) (s • m)) =
      (fun (b : ℕ) (s : S) => (f.sum fun a m => Finsupp.single (a + b) (s • m)) +
        (g.sum fun a m => Finsupp.single (a + b) (s • m))) := by
    funext b s
    rw [Finsupp.sum_add_index']
    · intro a; simp
    · intro a m₁ m₂; rw [smul_add, Finsupp.single_add]
  rw [heq]

lemma smulVal_zero_left (f : ℕ →₀ M) : smulVal (0 : Polynomial S) f = 0 := by
  unfold smulVal; simp

lemma smulVal_zero_right (p : Polynomial S) : smulVal p (0 : ℕ →₀ M) = 0 := by
  unfold smulVal; simp [Polynomial.sum_def]

lemma smulVal_one (f : ℕ →₀ M) : smulVal (1 : Polynomial S) f = f := by
  induction f using Finsupp.induction_linear with
  | zero => exact smulVal_zero_right 1
  | add f g hf hg => rw [smulVal_add_right, hf, hg]
  | single a m =>
    rw [show (1 : Polynomial S) = Polynomial.monomial 0 1 by simp, smulVal_single, add_zero,
      one_smul]

lemma smulVal_mul (p q : Polynomial S) (f : ℕ →₀ M) :
    smulVal (p * q) f = smulVal p (smulVal q f) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ =>
    rw [add_mul, smulVal_add_left, smulVal_add_left, h₁, h₂]
  | monomial b s =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      rw [mul_add, smulVal_add_left, smulVal_add_left, smulVal_add_right, h₁, h₂]
    | monomial c t =>
      induction f using Finsupp.induction_linear with
      | zero => simp [smulVal_zero_right]
      | add f₁ f₂ h₁ h₂ =>
        rw [smulVal_add_right, smulVal_add_right, smulVal_add_right, h₁, h₂]
      | single a m =>
        rw [Polynomial.monomial_mul_monomial, smulVal_single, smulVal_single, smulVal_single,
          mul_smul, show a + (b + c) = a + c + b by omega]

noncomputable instance : Module (Polynomial S) (PolyMod S M) where
  smul p x := ⟨smulVal p x.val⟩
  one_smul x := ext (smulVal_one (S := S) x.val)
  mul_smul p q x := ext (smulVal_mul p q x.val)
  smul_zero p := ext (smulVal_zero_right p)
  smul_add p x y := ext (smulVal_add_right p x.val y.val)
  add_smul p q x := ext (smulVal_add_left p q x.val)
  zero_smul x := ext (smulVal_zero_left (S := S) x.val)

omit [Ring S] [Module S M] in
@[simp]
lemma add_val (x y : PolyMod S M) : (x + y).val = x.val + y.val := rfl

@[simp]
lemma smul_val (p : Polynomial S) (x : PolyMod S M) : (p • x).val = smulVal p x.val := rfl

noncomputable def map (f : M →ₗ[S] N) : PolyMod S M →ₗ[Polynomial S] PolyMod S N where
  toFun x := ⟨x.val.mapRange f (map_zero f)⟩
  map_add' x y := ext (by ext k; simp [Finsupp.mapRange_apply, map_add])
  map_smul' p x := by
    rcases x with ⟨v⟩
    apply ext
    simp only [RingHom.id_apply]
    change (smulVal p v).mapRange f (map_zero f) = smulVal p (v.mapRange f (map_zero f))
    have hmr_add : ∀ u w : ℕ →₀ M,
        (u + w).mapRange f (map_zero f) =
          u.mapRange f (map_zero f) + w.mapRange f (map_zero f) := fun u w => by
      ext k; simp [Finsupp.mapRange_apply, map_add]
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [smulVal_add_left, smulVal_add_left, hmr_add, h₁, h₂]
    | monomial b s =>
      induction v using Finsupp.induction_linear with
      | zero => simp [smulVal_zero_right]
      | add v₁ v₂ h₁ h₂ =>
        rw [smulVal_add_right, hmr_add, hmr_add, smulVal_add_right, h₁, h₂]
      | single a m =>
        rw [smulVal_single, Finsupp.mapRange_single, Finsupp.mapRange_single,
          smulVal_single, f.map_smul]

lemma map_id : map (LinearMap.id : M →ₗ[S] M) = LinearMap.id := by
  apply LinearMap.ext; intro x; apply ext; ext a; simp [map]

lemma map_comp {P : Type} [AddCommGroup P] [Module S P] (g : N →ₗ[S] P) (f : M →ₗ[S] N) :
    map (g.comp f) = (map g).comp (map f) := by
  apply LinearMap.ext; intro x; apply ext; ext a; simp [map]

lemma map_zero_hom : map (0 : M →ₗ[S] N) = 0 := by
  apply LinearMap.ext; intro x; apply ext; ext a; simp [map]; rfl

end Basic

variable {S : Type} [Ring S]

/-- `PolyMod S (ι →₀ S) ≃ₗ[S[X]] (ι →₀ S[X])`, showing `PolyMod S` preserves free modules. -/
noncomputable def freeEquiv (ι : Type) :
    PolyMod S (ι →₀ S) ≃ₗ[Polynomial S] (ι →₀ Polynomial S) := by
  let toF : PolyMod S (ι →₀ S) →ₗ[Polynomial S] (ι →₀ Polynomial S) :=
    { toFun := fun x => x.val.sum fun a g => g.sum fun i s => Finsupp.single i (Polynomial.monomial a s)
      map_add' := fun x y => by
        change (x.val + y.val).sum (fun a g => g.sum fun i s => Finsupp.single i (Polynomial.monomial a s)) =
          (x.val.sum fun a g => g.sum fun i s => Finsupp.single i (Polynomial.monomial a s)) +
          (y.val.sum fun a g => g.sum fun i s => Finsupp.single i (Polynomial.monomial a s))
        rw [Finsupp.sum_add_index']
        · intro a; simp
        · intro a g₁ g₂
          rw [Finsupp.sum_add_index']
          · intro i; simp
          · intro i s₁ s₂; rw [map_add (Polynomial.monomial _), Finsupp.single_add]
      map_smul' := fun p x => by
        rcases x with ⟨v⟩
        simp only [RingHom.id_apply]
        change (smulVal p v).sum (fun a g => g.sum fun i s => Finsupp.single i (Polynomial.monomial a s)) =
          p • (v.sum fun a g => g.sum fun i s => Finsupp.single i (Polynomial.monomial a s))
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ =>
          rw [smulVal_add_left, add_smul, ← h₁, ← h₂]
          rw [Finsupp.sum_add_index']
          · intro a; simp
          · intro a g₁ g₂
            rw [Finsupp.sum_add_index']
            · intro i; simp
            · intro i s₁ s₂; rw [map_add (Polynomial.monomial _), Finsupp.single_add]
        | monomial b s =>
          induction v using Finsupp.induction_linear with
          | zero => simp [smulVal_zero_right]
          | add v₁ v₂ h₁ h₂ =>
            rw [smulVal_add_right]
            have hadd : ∀ u w : ℕ →₀ (ι →₀ S),
                (u + w).sum (fun a g => g.sum fun i t => Finsupp.single i (Polynomial.monomial a t)) =
                u.sum (fun a g => g.sum fun i t => Finsupp.single i (Polynomial.monomial a t)) +
                w.sum (fun a g => g.sum fun i t => Finsupp.single i (Polynomial.monomial a t)) := by
              intro u w
              rw [Finsupp.sum_add_index']
              · intro a; simp
              · intro a g₁ g₂
                rw [Finsupp.sum_add_index']
                · intro i; simp
                · intro i s₁ s₂; rw [map_add (Polynomial.monomial _), Finsupp.single_add]
            rw [hadd, hadd, smul_add, h₁, h₂]
          | single a g =>
            rw [smulVal_single, Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp)]
            induction g using Finsupp.induction_linear with
            | zero => simp
            | add g₁ g₂ h₁ h₂ =>
              rw [smul_add]
              have hadd' : ∀ (c : ℕ) (u w : ι →₀ S),
                  (u + w).sum (fun i t => Finsupp.single i (Polynomial.monomial c t)) =
                  u.sum (fun i t => Finsupp.single i (Polynomial.monomial c t)) +
                  w.sum (fun i t => Finsupp.single i (Polynomial.monomial c t)) := by
                intro c u w
                rw [Finsupp.sum_add_index']
                · intro i; simp
                · intro i s₁ s₂; rw [map_add (Polynomial.monomial _), Finsupp.single_add]
              rw [hadd' (a + b), hadd' a, smul_add, h₁, h₂]
            | single i t =>
              rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp),
                Finsupp.sum_single_index (by simp), Finsupp.smul_single,
                smul_eq_mul, smul_eq_mul, Polynomial.monomial_mul_monomial, add_comm b a] }
  let invF : (ι →₀ Polynomial S) →ₗ[Polynomial S] PolyMod S (ι →₀ S) :=
    { toFun := fun f => ⟨f.sum fun i p => p.sum fun a s => Finsupp.single a (Finsupp.single i s)⟩
      map_add' := fun f g => by
        apply ext
        change (f + g).sum (fun i p => p.sum fun a s => Finsupp.single a (Finsupp.single i s)) =
          (f.sum fun i p => p.sum fun a s => Finsupp.single a (Finsupp.single i s)) +
          (g.sum fun i p => p.sum fun a s => Finsupp.single a (Finsupp.single i s))
        rw [Finsupp.sum_add_index']
        · intro i; simp
        · intro i p₁ p₂
          rw [Polynomial.sum_add_index p₁ p₂ _ (fun a => by simp)]
          intro a s₁ s₂; rw [Finsupp.single_add, Finsupp.single_add]
      map_smul' := fun p f => by
        apply ext
        simp only [RingHom.id_apply]
        change (p • f).sum (fun i q => q.sum fun a s => Finsupp.single a (Finsupp.single i s)) =
          smulVal p (f.sum fun i q => q.sum fun a s => Finsupp.single a (Finsupp.single i s))
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ h₁ h₂ =>
          rw [add_smul, smulVal_add_left, ← h₁, ← h₂]
          rw [Finsupp.sum_add_index']
          · intro i; simp
          · intro i q₁ q₂
            rw [Polynomial.sum_add_index q₁ q₂ _ (fun a => by simp)]
            intro a s₁ s₂; rw [Finsupp.single_add, Finsupp.single_add]
        | monomial b s =>
          induction f using Finsupp.induction_linear with
          | zero => simp [smulVal_zero_right]
          | add f₁ f₂ h₁ h₂ =>
            rw [smul_add]
            have hadd : ∀ u w : ι →₀ Polynomial S,
                (u + w).sum (fun i q => q.sum fun a t => Finsupp.single a (Finsupp.single i t)) =
                u.sum (fun i q => q.sum fun a t => Finsupp.single a (Finsupp.single i t)) +
                w.sum (fun i q => q.sum fun a t => Finsupp.single a (Finsupp.single i t)) := by
              intro u w
              rw [Finsupp.sum_add_index']
              · intro i; simp
              · intro i q₁ q₂
                rw [Polynomial.sum_add_index q₁ q₂ _ (fun a => by simp)]
                intro a s₁ s₂; rw [Finsupp.single_add, Finsupp.single_add]
            rw [hadd, hadd, smulVal_add_right, h₁, h₂]
          | single i q =>
            rw [Finsupp.smul_single, Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), smul_eq_mul]
            induction q using Polynomial.induction_on' with
            | add q₁ q₂ h₁ h₂ =>
              rw [mul_add]
              have hadd' : ∀ u w : Polynomial S,
                  (u + w).sum (fun a t => Finsupp.single a (Finsupp.single i t)) =
                  u.sum (fun a t => Finsupp.single a (Finsupp.single i t)) +
                  w.sum (fun a t => Finsupp.single a (Finsupp.single i t)) := by
                intro u w
                rw [Polynomial.sum_add_index u w _ (fun a => by simp)]
                intro a s₁ s₂; rw [Finsupp.single_add, Finsupp.single_add]
              rw [hadd', hadd', smulVal_add_right, h₁, h₂]
            | monomial a t =>
              rw [Polynomial.monomial_mul_monomial,
                Polynomial.sum_monomial_index (s * t) _ (by simp),
                Polynomial.sum_monomial_index t _ (by simp), smulVal_single,
                Finsupp.smul_single, smul_eq_mul, add_comm b a] }
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · apply LinearMap.ext; intro f
    change toF (invF f) = f
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | single j q =>
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ h₁ h₂ => rw [Finsupp.single_add, map_add, map_add, h₁, h₂]
      | monomial a t =>
        change ((Finsupp.single j (Polynomial.monomial a t)).sum
          (fun i p => p.sum fun a s => Finsupp.single a (Finsupp.single i s))).sum
          (fun a g => g.sum fun i s => Finsupp.single i (Polynomial.monomial a s)) = _
        rw [Finsupp.sum_single_index (by simp),
          Polynomial.sum_monomial_index t _ (by simp),
          Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  · apply LinearMap.ext; rintro ⟨v⟩
    change invF (toF ⟨v⟩) = ⟨v⟩
    induction v using Finsupp.induction_linear with
    | zero =>
      change invF (toF 0) = 0; simp
    | add v₁ v₂ h₁ h₂ =>
      have : (⟨v₁ + v₂⟩ : PolyMod S (ι →₀ S)) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
      rw [this, map_add, map_add, h₁, h₂]
    | single b g =>
      induction g using Finsupp.induction_linear with
      | zero =>
        simp only [Finsupp.single_zero]
        change invF (toF 0) = 0; simp
      | add g₁ g₂ h₁ h₂ =>
        have : (⟨Finsupp.single b (g₁ + g₂)⟩ : PolyMod S (ι →₀ S)) =
            ⟨Finsupp.single b g₁⟩ + ⟨Finsupp.single b g₂⟩ := by
          apply ext; exact Finsupp.single_add b g₁ g₂
        rw [this, map_add, map_add, h₁, h₂]
      | single j t =>
        apply ext
        change ((Finsupp.single b (Finsupp.single j t)).sum
          (fun a g => g.sum fun i s => Finsupp.single i (Polynomial.monomial a s))).sum
          (fun i p => p.sum fun a s => Finsupp.single a (Finsupp.single i s)) = _
        rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp),
          Polynomial.sum_monomial_index t _ (by simp)]

lemma projective_of_projective (P : ModuleCat.{0} S) [Projective P] :
    Projective (ModuleCat.of (Polynomial S) (PolyMod S P)) := by
  have hS := P.shortExact_projectiveShortComplex
  have : Epi P.projectiveShortComplex.g := hS.epi_g
  let s : P ⟶ P.projectiveShortComplex.X₂ := Projective.factorThru (𝟙 P) P.projectiveShortComplex.g
  have hs : s ≫ P.projectiveShortComplex.g = 𝟙 P := Projective.factorThru_comp _ _
  have hret : Retract (ModuleCat.of (Polynomial S) (PolyMod S P))
      (ModuleCat.of (Polynomial S) (PolyMod S P.projectiveShortComplex.X₂)) :=
    { i := ModuleCat.ofHom (map s.hom)
      r := ModuleCat.ofHom (map P.projectiveShortComplex.g.hom)
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext; intro x
        change map P.projectiveShortComplex.g.hom (map s.hom x) = x
        rw [← LinearMap.comp_apply, ← map_comp]
        have hcomp : P.projectiveShortComplex.g.hom.comp s.hom = LinearMap.id := by
          ext m
          exact congrArg (fun f : P ⟶ P => f m) hs
        rw [hcomp, map_id, LinearMap.id_apply] }
  have hfree : Projective (ModuleCat.of (Polynomial S) (PolyMod S P.projectiveShortComplex.X₂)) := by
    let e1 : P.projectiveShortComplex.X₂ ≃ₗ[S] (P →₀ S) :=
      Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{0} S S)
    let e1' : PolyMod S P.projectiveShortComplex.X₂ ≃ₗ[Polynomial S] PolyMod S (P →₀ S) :=
      LinearEquiv.ofLinearMap (map e1.toLinearMap) (map e1.symm.toLinearMap)
        (by rw [← map_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]; exact map_id)
        (by rw [← map_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]; exact map_id)
    let e2 : PolyMod S P.projectiveShortComplex.X₂ ≃ₗ[Polynomial S] (P →₀ Polynomial S) :=
      e1'.trans (freeEquiv P)
    have : Module.Projective (Polynomial S) (PolyMod S P.projectiveShortComplex.X₂) :=
      Module.Projective.of_equiv e2.symm
    exact (IsProjective.iff_projective _).mp inferInstance
  exact hret.projective

lemma shortExact_map (C : ShortComplex (ModuleCat.{0} S)) (hC : C.ShortExact) :
    (ShortComplex.moduleCatMk (map C.f.hom) (map C.g.hom) (by
      rw [← map_comp]
      have h0 : C.g.hom.comp C.f.hom = 0 := by
        ext x; exact C.moduleCat_zero_apply x
      rw [h0, map_zero_hom])).ShortExact := by
  have hfinj : Function.Injective C.f.hom := hC.moduleCat_injective_f
  have hgsurj : Function.Surjective C.g.hom := hC.moduleCat_surjective_g
  have hex : ∀ y : C.X₂, C.g.hom y = 0 → ∃ x : C.X₁, C.f.hom x = y :=
    (C.moduleCat_exact_iff).mp hC.exact
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro y hy
    have hy' : ∀ k : ℕ, C.g.hom (y.val k) = 0 := fun k => by
      have h := congrArg (fun z : PolyMod S C.X₃ => z.val k) hy
      change C.g.hom (y.val k) = 0 at h
      exact h
    classical
    let lift : C.X₂ → C.X₁ := fun m =>
      if h : C.g.hom m = 0 then (hex m h).choose else 0
    have hlift0 : lift 0 = 0 := by
      simp only [lift, map_zero, ↓reduceDIte]
      apply hfinj
      rw [(hex 0 (map_zero _)).choose_spec, map_zero]
    refine ⟨⟨y.val.mapRange lift hlift0⟩, ?_⟩
    apply ext
    ext k
    change C.f.hom (lift (y.val k)) = y.val k
    simp only [lift, hy' k, ↓reduceDIte]
    exact (hex (y.val k) (hy' k)).choose_spec
  · rw [ModuleCat.mono_iff_injective]
    intro x₁ x₂ h
    apply ext; ext k
    apply hfinj
    have h' := congrArg (fun z : PolyMod S C.X₂ => z.val k) h
    change C.f.hom (x₁.val k) = C.f.hom (x₂.val k) at h'
    exact h'
  · rw [ModuleCat.epi_iff_surjective]
    intro z
    classical
    let lift : C.X₃ → C.X₂ := fun m => if m = 0 then 0 else (hgsurj m).choose
    have hlift0 : lift 0 = 0 := by simp [lift]
    refine ⟨⟨z.val.mapRange lift hlift0⟩, ?_⟩
    apply ext; ext k
    change C.g.hom (lift (z.val k)) = z.val k
    dsimp only [lift]
    split_ifs with hk
    · rw [hk, map_zero]
    · exact (hgsurj (z.val k)).choose_spec

lemma hasProjectiveDimensionLE_polyMod (d : ℕ) (M : ModuleCat.{0} S)
    [HasProjectiveDimensionLE M d] :
    HasProjectiveDimensionLE (ModuleCat.of (Polynomial S) (PolyMod S M)) d := by
  induction d generalizing M with
  | zero =>
    have : Projective M := projective_iff_hasProjectiveDimensionLT_one.mpr inferInstance
    have : Projective (ModuleCat.of (Polynomial S) (PolyMod S M)) := projective_of_projective M
    exact projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  | succ d ih =>
    let C := M.projectiveShortComplex
    have hC := M.shortExact_projectiveShortComplex
    have hX₁ : HasProjectiveDimensionLE C.X₁ d :=
      (hC.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp inferInstance
    have hPX₁ : HasProjectiveDimensionLE (ModuleCat.of (Polynomial S) (PolyMod S C.X₁)) d :=
      ih C.X₁
    have hPX₂ : Projective (ModuleCat.of (Polynomial S) (PolyMod S C.X₂)) :=
      projective_of_projective C.X₂
    have hPC := shortExact_map C hC
    exact (hPC.hasProjectiveDimensionLT_X₃_iff d hPX₂).mpr hPX₁

end PolyMod

/-- Canonical surjection `ε : PolyMod S M →ₗ[S[X]] M`, `∑ X^a ⊗ m_a ↦ ∑ X^a • m_a`. -/
noncomputable def polyEps (S : Type) [Ring S] (M : Type) [AddCommGroup M]
    [Module (Polynomial S) M] [Module S M]
    (hsmulC : ∀ (s : S) (m : M), s • m = (Polynomial.C s) • m) :
    PolyMod S M →ₗ[Polynomial S] M where
  toFun x := x.val.sum fun a m => (Polynomial.X ^ a : Polynomial S) • m
  map_add' x y := by
    change (x.val + y.val).sum (fun a m => (Polynomial.X ^ a : Polynomial S) • m) =
      (x.val.sum fun a m => (Polynomial.X ^ a : Polynomial S) • m) +
      (y.val.sum fun a m => (Polynomial.X ^ a : Polynomial S) • m)
    rw [Finsupp.sum_add_index']
    · intro a; simp
    · intro a m₁ m₂; rw [smul_add]
  map_smul' p x := by
    rcases x with ⟨v⟩
    simp only [RingHom.id_apply]
    change (PolyMod.smulVal p v).sum (fun a m => (Polynomial.X ^ a : Polynomial S) • m) =
      p • (v.sum fun a m => (Polynomial.X ^ a : Polynomial S) • m)
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [PolyMod.smulVal_add_left, add_smul, ← h₁, ← h₂]
      rw [Finsupp.sum_add_index']
      · intro a; simp
      · intro a m₁ m₂; rw [smul_add]
    | monomial b s =>
      induction v using Finsupp.induction_linear with
      | zero => simp [PolyMod.smulVal_zero_right]
      | add v₁ v₂ h₁ h₂ =>
        rw [PolyMod.smulVal_add_right]
        have hadd : ∀ u w : ℕ →₀ M,
            (u + w).sum (fun a m => (Polynomial.X ^ a : Polynomial S) • m) =
            u.sum (fun a m => (Polynomial.X ^ a : Polynomial S) • m) +
            w.sum (fun a m => (Polynomial.X ^ a : Polynomial S) • m) := by
          intro u w
          rw [Finsupp.sum_add_index']
          · intro a; simp
          · intro a m₁ m₂; rw [smul_add]
        rw [hadd, hadd, smul_add, h₁, h₂]
      | single a m =>
        rw [PolyMod.smulVal_single, Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp), hsmulC, ← mul_smul, ← mul_smul]
        congr 1
        rw [(Polynomial.commute_X_pow (Polynomial.C s) (a + b)).eq, add_comm a b, pow_add,
          ← mul_assoc, Polynomial.C_mul_X_pow_eq_monomial]

/-- Canonical injection `δ : PolyMod S M →ₗ[S[X]] PolyMod S M`,
`single a m ↦ single a (X • m) - single (a + 1) m`. -/
noncomputable def polyDelta (S : Type) [Ring S] (M : Type) [AddCommGroup M]
    [Module (Polynomial S) M] [Module S M]
    (hsmulC : ∀ (s : S) (m : M), s • m = (Polynomial.C s) • m) :
    PolyMod S M →ₗ[Polynomial S] PolyMod S M where
  toFun x := ⟨x.val.sum fun a m =>
    Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m⟩
  map_add' x y := by
    apply PolyMod.ext
    change (x.val + y.val).sum
      (fun a m => Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m) =
      (x.val.sum fun a m => Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m) +
      (y.val.sum fun a m => Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m)
    rw [Finsupp.sum_add_index']
    · intro a; simp
    · intro a m₁ m₂
      rw [smul_add, Finsupp.single_add, Finsupp.single_add]
      abel
  map_smul' p x := by
    rcases x with ⟨v⟩
    apply PolyMod.ext
    simp only [RingHom.id_apply]
    change (PolyMod.smulVal p v).sum
        (fun a m => Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m) =
      PolyMod.smulVal p (v.sum
        fun a m => Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m)
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rw [PolyMod.smulVal_add_left, PolyMod.smulVal_add_left, ← h₁, ← h₂]
      rw [Finsupp.sum_add_index']
      · intro a; simp
      · intro a m₁ m₂
        rw [smul_add, Finsupp.single_add, Finsupp.single_add]
        abel
    | monomial b s =>
      induction v using Finsupp.induction_linear with
      | zero => simp [PolyMod.smulVal_zero_right]
      | add v₁ v₂ h₁ h₂ =>
        rw [PolyMod.smulVal_add_right]
        have hadd : ∀ u w : ℕ →₀ M,
            (u + w).sum (fun a m =>
              Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m) =
            u.sum (fun a m =>
              Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m) +
            w.sum (fun a m =>
              Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m) := by
          intro u w
          rw [Finsupp.sum_add_index']
          · intro a; simp
          · intro a m₁ m₂
            rw [smul_add, Finsupp.single_add, Finsupp.single_add]
            abel
        rw [hadd, hadd, PolyMod.smulVal_add_right, h₁, h₂]
      | single a m =>
        rw [PolyMod.smulVal_single, Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (by simp)]
        have hsub : ∀ u w : ℕ →₀ M,
            PolyMod.smulVal (Polynomial.monomial b s) (u - w) =
            PolyMod.smulVal (Polynomial.monomial b s) u -
            PolyMod.smulVal (Polynomial.monomial b s) w := fun u w => by
          have := PolyMod.smulVal_add_right (Polynomial.monomial b s) (u - w) w
          rw [sub_add_cancel] at this
          exact eq_sub_of_add_eq this.symm
        rw [hsub, PolyMod.smulVal_single, PolyMod.smulVal_single]
        have hcomm : (Polynomial.X : Polynomial S) • (s • m) =
            s • ((Polynomial.X : Polynomial S) • m) := by
          rw [hsmulC, hsmulC, ← mul_smul, ← mul_smul, (Polynomial.commute_X (Polynomial.C s)).symm.eq]
        rw [hcomm, show a + b + 1 = a + 1 + b by omega]

lemma polyEps_comp_polyDelta (S : Type) [Ring S] (M : Type) [AddCommGroup M]
    [Module (Polynomial S) M] [Module S M]
    (hsmulC : ∀ (s : S) (m : M), s • m = (Polynomial.C s) • m) :
    (polyEps S M hsmulC).comp (polyDelta S M hsmulC) = 0 := by
  apply LinearMap.ext; rintro ⟨v⟩
  change polyEps S M hsmulC (polyDelta S M hsmulC ⟨v⟩) = 0
  induction v using Finsupp.induction_linear with
  | zero =>
    change polyEps S M hsmulC (polyDelta S M hsmulC 0) = 0; simp
  | add v₁ v₂ h₁ h₂ =>
    have : (⟨v₁ + v₂⟩ : PolyMod S M) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
    rw [this, map_add, map_add, h₁, h₂, add_zero]
  | single a m =>
    have h1 : polyDelta S M hsmulC ⟨Finsupp.single a m⟩ =
        ⟨Finsupp.single a ((Polynomial.X : Polynomial S) • m)⟩ - ⟨Finsupp.single (a + 1) m⟩ := by
      apply PolyMod.ext
      change (Finsupp.single a m).sum (fun a m =>
        Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m) = _
      rw [Finsupp.sum_single_index (by simp)]
      rfl
    rw [h1, map_sub]
    change (Finsupp.single a ((Polynomial.X : Polynomial S) • m)).sum
        (fun a m => (Polynomial.X ^ a : Polynomial S) • m) -
      (Finsupp.single (a + 1) m).sum
        (fun a m => (Polynomial.X ^ a : Polynomial S) • m) = 0
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      ← mul_smul, ← pow_succ, sub_self]

lemma polyDelta_apply (S : Type) [Ring S] (M : Type) [AddCommGroup M]
    [Module (Polynomial S) M] [Module S M]
    (hsmulC : ∀ (s : S) (m : M), s • m = (Polynomial.C s) • m)
    (v : ℕ →₀ M) (k : ℕ) :
    (polyDelta S M hsmulC ⟨v⟩).val k = (Polynomial.X : Polynomial S) • (v k) -
      if 0 < k then v (k - 1) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero =>
    change (polyDelta S M hsmulC 0).val k = _
    rw [map_zero]
    change (0 : ℕ →₀ M) k = _
    simp
  | add v₁ v₂ h₁ h₂ =>
    have hadd : (polyDelta S M hsmulC ⟨v₁ + v₂⟩).val k =
        (polyDelta S M hsmulC ⟨v₁⟩).val k + (polyDelta S M hsmulC ⟨v₂⟩).val k := by
      have : (⟨v₁ + v₂⟩ : PolyMod S M) = ⟨v₁⟩ + ⟨v₂⟩ := rfl
      rw [this, map_add]; rfl
    rw [hadd, h₁, h₂, Finsupp.add_apply, smul_add]
    split_ifs
    · rw [Finsupp.add_apply]; abel
    · simp
  | single a m =>
    have h1 : (polyDelta S M hsmulC ⟨Finsupp.single a m⟩).val k =
        (Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m) k := by
      have hsum : (polyDelta S M hsmulC ⟨Finsupp.single a m⟩).val =
          Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m := by
        change (Finsupp.single a m).sum (fun a m =>
          Finsupp.single a ((Polynomial.X : Polynomial S) • m) - Finsupp.single (a + 1) m) = _
        rw [Finsupp.sum_single_index (by simp)]
      rw [hsum]
    rw [h1, Finsupp.sub_apply]
    by_cases hk : k = 0
    · subst hk
      simp only [lt_self_iff_false, ↓reduceIte, sub_zero, Finsupp.single_apply]
      have hne : a + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceIte, sub_zero]
      split_ifs <;> simp
    · have hpos : 0 < k := Nat.pos_of_ne_zero hk
      simp only [hpos, ↓reduceIte, Finsupp.single_apply]
      have hiff : (a + 1 = k) ↔ (a = k - 1) := by omega
      simp only [hiff]
      split_ifs <;> simp

/-- Hilbert's Syzygy Theorem for any ring `S`: `leftGlobalDim S ≤ d → leftGlobalDim S[X] ≤ d + 1`. -/
theorem leftGlobalDim_polynomial_le (S : Type) [Ring S] (d : ℕ)
    (hgd : leftGlobalDim S ≤ (d : ℕ∞)) :
    leftGlobalDim (Polynomial S) ≤ ((d + 1 : ℕ) : ℕ∞) := by
  apply leftGlobalDim_le_of_forall_hasProjectiveDimensionLE
  intro M
  let _ : Module S M := Module.compHom M Polynomial.C
  have hsmulC : ∀ (s : S) (m : M), s • m = (Polynomial.C s) • m := fun _ _ => rfl
  have hMS : HasProjectiveDimensionLE (ModuleCat.of S M) d :=
    hasProjectiveDimensionLE_of_leftGlobalDim_le S d hgd (ModuleCat.of S M)
  have hPM : HasProjectiveDimensionLE (ModuleCat.of (Polynomial S) (PolyMod S M)) d :=
    PolyMod.hasProjectiveDimensionLE_polyMod d (ModuleCat.of S M)
  let SC := ShortComplex.moduleCatMk (polyDelta S M hsmulC) (polyEps S M hsmulC)
    (polyEps_comp_polyDelta S M hsmulC)
  have hSC : SC.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro y hy
      suffices ∀ (N : ℕ) (v : ℕ →₀ M),
          (∀ k, N < k → v k = 0) → polyEps S M hsmulC ⟨v⟩ = 0 →
            ∃ w : PolyMod S M, polyDelta S M hsmulC w = ⟨v⟩ by
        classical
        let N := y.val.support.sup id
        have hN : ∀ k, N < k → y.val k = 0 := by
          intro k hk
          by_contra hne
          have hmem : k ∈ y.val.support := Finsupp.mem_support_iff.mpr hne
          have hle : k ≤ N := Finset.le_sup (f := id) hmem
          omega
        exact this N y.val hN hy
      intro N
      induction N with
      | zero =>
        intro v hv heps
        have hv0 : v = Finsupp.single 0 (v 0) := by
          ext k
          cases k with
          | zero => simp
          | succ k =>
            rw [Finsupp.single_eq_of_ne (by omega), hv (k + 1) (by omega)]
        have hval0 : v 0 = 0 := by
          have : polyEps S M hsmulC ⟨v⟩ = v 0 := by
            conv_lhs => rw [hv0]
            change (Finsupp.single 0 (v 0)).sum
              (fun a m => (Polynomial.X ^ a : Polynomial S) • m) = v 0
            rw [Finsupp.sum_single_index (by simp), pow_zero, one_smul]
          rw [← this, heps]
        refine ⟨0, ?_⟩
        rw [map_zero]
        apply PolyMod.ext
        rw [hv0, hval0, Finsupp.single_zero]
        rfl
      | succ N ih =>
        intro v hv heps
        let m := v (N + 1)
        let v' : ℕ →₀ M := v + (polyDelta S M hsmulC ⟨Finsupp.single N m⟩).val
        have hv' : ∀ k, N < k → v' k = 0 := by
          intro k hk
          simp only [v', Finsupp.add_apply, polyDelta_apply]
          have hpos : 0 < k := by omega
          simp only [hpos, ↓reduceIte]
          by_cases hkn : k = N + 1
          · subst hkn
            rw [Finsupp.single_eq_of_ne (by omega), smul_zero, zero_sub]
            simp [m]
          · have hgt : N + 1 < k := by omega
            rw [hv k hgt, Finsupp.single_eq_of_ne (by omega),
              Finsupp.single_eq_of_ne (by omega), smul_zero, sub_zero, add_zero]
        have heps' : polyEps S M hsmulC ⟨v'⟩ = 0 := by
          have : (⟨v'⟩ : PolyMod S M) = ⟨v⟩ + polyDelta S M hsmulC ⟨Finsupp.single N m⟩ := rfl
          rw [this, map_add, heps, zero_add]
          exact congrArg (fun f : PolyMod S M →ₗ[Polynomial S] M => f ⟨Finsupp.single N m⟩)
            (polyEps_comp_polyDelta S M hsmulC)
        obtain ⟨w', hw'⟩ := ih v' hv' heps'
        refine ⟨w' - ⟨Finsupp.single N m⟩, ?_⟩
        rw [map_sub, hw']
        apply PolyMod.ext
        change v' - (polyDelta S M hsmulC ⟨Finsupp.single N m⟩).val = v
        simp [v']
    · rw [ModuleCat.mono_iff_injective]
      intro x₁ x₂ h
      let y₁ : PolyMod S M := x₁
      let y₂ : PolyMod S M := x₂
      have h' : polyDelta S M hsmulC y₁ = polyDelta S M hsmulC y₂ := h
      suffices ∀ x : PolyMod S M, polyDelta S M hsmulC x = 0 → x = 0 by
        exact sub_eq_zero.mp (this (y₁ - y₂) (by rw [map_sub, h', sub_self]))
      intro x hx
      by_contra hne
      have hvne : x.val ≠ 0 := fun h0 => hne (PolyMod.ext h0)
      classical
      have hsupp : x.val.support.Nonempty := Finsupp.support_nonempty_iff.mpr hvne
      let k := x.val.support.max' hsupp
      have hk_mem : k ∈ x.val.support := Finset.max'_mem _ hsupp
      have hk_ne : x.val k ≠ 0 := Finsupp.mem_support_iff.mp hk_mem
      have hk1 : x.val (k + 1) = 0 := by
        by_contra h1
        have hle : k + 1 ≤ k := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr h1)
        omega
      have h0 : (polyDelta S M hsmulC x).val (k + 1) = 0 := by rw [hx]; rfl
      rw [polyDelta_apply S M hsmulC x.val (k + 1)] at h0
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, hk1, smul_zero, zero_sub,
        neg_eq_zero] at h0
      exact hk_ne h0
    · rw [ModuleCat.epi_iff_surjective]
      intro m
      refine ⟨⟨Finsupp.single 0 m⟩, ?_⟩
      change (Finsupp.single 0 m).sum (fun a m => (Polynomial.X ^ a : Polynomial S) • m) = m
      rw [Finsupp.sum_single_index (by simp), pow_zero, one_smul]
  have hPM2 : HasProjectiveDimensionLT SC.X₂ (d + 2) :=
    @hasProjectiveDimensionLT_of_ge _ _ _ (ModuleCat.of (Polynomial S) (PolyMod S M))
      (d + 1) (d + 2) (by omega) hPM
  exact hSC.hasProjectiveDimensionLT_X₃ (d + 1) hPM hPM2

/-! ### Part 3: Character Duality and Villamayor's Splitting Lemma -/

/-- Character dual `M →+ AddCircle (1 : ℚ)` equipped with the right `R`-module (`Rᵐᵒᵖ`-module)
action `(op r • c) m = c (r • m)`. -/
structure OpChar (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] where
  toFun : M →+ AddCircle (1 : ℚ)

namespace OpChar

variable {R : Type} [Ring R]

section Instances

variable {M : Type} [AddCommGroup M] [Module R M]

instance : Zero (OpChar R M) := ⟨⟨0⟩⟩
instance : Add (OpChar R M) := ⟨fun a b => ⟨a.toFun + b.toFun⟩⟩
instance : Neg (OpChar R M) := ⟨fun a => ⟨-a.toFun⟩⟩
instance : Sub (OpChar R M) := ⟨fun a b => ⟨a.toFun - b.toFun⟩⟩

lemma ext {a b : OpChar R M} (h : ∀ m, a.toFun m = b.toFun m) : a = b := by
  cases a; cases b; congr; ext m; exact h m

instance : AddCommGroup (OpChar R M) where
  add_assoc a b c := ext fun m => add_assoc _ _ _
  zero_add a := ext fun m => zero_add _
  add_zero a := ext fun m => add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := ext fun m => neg_add_cancel _
  add_comm a b := ext fun m => add_comm _ _
  sub_eq_add_neg a b := ext fun m => sub_eq_add_neg _ _

instance : Module Rᵐᵒᵖ (OpChar R M) where
  smul r c := ⟨c.toFun.comp (DistribSMul.toAddMonoidHom M r.unop)⟩
  one_smul c := ext fun m => congrArg c.toFun (one_smul R m)
  mul_smul r s c := ext fun m => by
    change c.toFun ((r * s).unop • m) = c.toFun (s.unop • (r.unop • m))
    rw [MulOpposite.unop_mul, mul_smul]
  smul_zero r := ext fun _ => rfl
  smul_add r c₁ c₂ := ext fun _ => rfl
  add_smul r s c := ext fun m => by
    change c.toFun ((r + s).unop • m) = c.toFun (r.unop • m) + c.toFun (s.unop • m)
    rw [MulOpposite.unop_add, add_smul, map_add]
  zero_smul c := ext fun m => by
    change c.toFun ((0 : Rᵐᵒᵖ).unop • m) = 0
    simp

@[simp]
lemma smul_apply (r : Rᵐᵒᵖ) (c : OpChar R M) (m : M) :
    (r • c).toFun m = c.toFun (r.unop • m) := rfl

end Instances

def dual {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : OpChar R N →ₗ[Rᵐᵒᵖ] OpChar R M where
  toFun c := ⟨c.toFun.comp f.toAddMonoidHom⟩
  map_add' _ _ := ext fun _ => rfl
  map_smul' r c := ext fun m => by
    change c.toFun (r.unop • f m) = c.toFun (f (r.unop • m))
    rw [f.map_smul]

lemma dual_comp {M N P : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    dual (g.comp f) = (dual f).comp (dual g) := by
  apply LinearMap.ext; intro c; apply ext; intro m; rfl

lemma dual_id {M : Type} [AddCommGroup M] [Module R M] :
    dual (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply LinearMap.ext; intro c; apply ext; intro m; rfl

lemma dual_zero {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] :
    dual (0 : M →ₗ[R] N) = 0 := by
  apply LinearMap.ext; intro c; apply ext; intro m
  change c.toFun 0 = 0
  exact map_zero c.toFun

lemma shortExact_dual (C : ShortComplex (ModuleCat.{0} R)) (hC : C.ShortExact) :
    (ShortComplex.moduleCatMk (dual C.g.hom) (dual C.f.hom) (by
      rw [← dual_comp]
      have h0 : C.g.hom.comp C.f.hom = 0 := by ext x; exact C.moduleCat_zero_apply x
      rw [h0, dual_zero])).ShortExact := by
  have hfinj : Function.Injective C.f.hom := hC.moduleCat_injective_f
  have hgsurj : Function.Surjective C.g.hom := hC.moduleCat_surjective_g
  have hex : ∀ y : C.X₂, C.g.hom y = 0 → ∃ x : C.X₁, C.f.hom x = y :=
    (C.moduleCat_exact_iff).mp hC.exact
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro c hc
    have hker : ∀ y : C.X₂, C.g.hom y = 0 → c.toFun y = 0 := by
      intro y hy
      obtain ⟨x, rfl⟩ := hex y hy
      have := congrArg (fun d : OpChar R C.X₁ => d.toFun x) hc
      exact this
    let g_inv : C.X₃ → C.X₂ := fun z => (hgsurj z).choose
    have hg_inv : ∀ z, C.g.hom (g_inv z) = z := fun z => (hgsurj z).choose_spec
    let c' : OpChar R C.X₃ :=
      ⟨{ toFun := fun z => c.toFun (g_inv z)
         map_zero' := hker (g_inv 0) (hg_inv 0)
         map_add' := fun z₁ z₂ => by
           have hdiff : C.g.hom (g_inv (z₁ + z₂) - (g_inv z₁ + g_inv z₂)) = 0 := by
             rw [map_sub, map_add, hg_inv, hg_inv, hg_inv, sub_self]
           have h0 := hker _ hdiff
           rw [map_sub, map_add] at h0
           exact sub_eq_zero.mp h0 }⟩
    refine ⟨c', ext fun y => ?_⟩
    change c.toFun (g_inv (C.g.hom y)) = c.toFun y
    have hdiff : C.g.hom (g_inv (C.g.hom y) - y) = 0 := by
      rw [map_sub, hg_inv, sub_self]
    exact sub_eq_zero.mp (by rw [← map_sub]; exact hker _ hdiff)
  · rw [ModuleCat.mono_iff_injective]
    intro c₁ c₂ h
    apply ext; intro z
    obtain ⟨y, rfl⟩ := hgsurj z
    have := congrArg (fun d : OpChar R C.X₂ => d.toFun y) h
    exact this
  · rw [ModuleCat.epi_iff_surjective]
    intro c
    obtain ⟨h, hh⟩ :=
      (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
        C.f.hom.toAddMonoidHom hfinj c.toFun
    exact ⟨⟨h⟩, ext fun x => DFunLike.congr_fun hh x⟩

lemma injective_free (ι : Type) :
    Injective (ModuleCat.of Rᵐᵒᵖ (OpChar R (ι →₀ R))) := by
  have hbaer : Module.Baer Rᵐᵒᵖ (OpChar R (ι →₀ R)) := by
    intro J g
    have hext : ∀ i : ι, ∃ h : Rᵐᵒᵖ →+ AddCircle (1 : ℚ),
        ∀ a : J, h a.1 = (g a).toFun (Finsupp.single i 1) := fun i => by
      let θ : J →+ AddCircle (1 : ℚ) :=
        { toFun := fun a => (g a).toFun (Finsupp.single i 1)
          map_zero' := by rw [map_zero]; rfl
          map_add' := fun a b => by rw [map_add]; rfl }
      obtain ⟨h, hh⟩ :=
        (Module.Baer.of_divisible (AddCircle (1 : ℚ))).extension_property_addMonoidHom
          J.subtype.toAddMonoidHom Subtype.val_injective θ
      exact ⟨h, fun a => DFunLike.congr_fun hh a⟩
    choose h hh using hext
    let F : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] OpChar R (ι →₀ R) :=
      { toFun := fun x =>
          ⟨{ toFun := fun v => v.sum fun i r => h i (MulOpposite.op r * x)
             map_zero' := by simp
             map_add' := fun v₁ v₂ => by
               rw [Finsupp.sum_add_index']
               · intro i; simp
               · intro i r₁ r₂
                 rw [MulOpposite.op_add, add_mul, map_add] }⟩
        map_add' := fun x₁ x₂ => ext fun v => by
          change v.sum (fun i r => h i (MulOpposite.op r * (x₁ + x₂))) =
            v.sum (fun i r => h i (MulOpposite.op r * x₁)) +
            v.sum (fun i r => h i (MulOpposite.op r * x₂))
          rw [← Finsupp.sum_add]
          refine Finsupp.sum_congr fun i _ => ?_
          rw [mul_add, map_add]
        map_smul' := fun s x => ext fun v => by
          change v.sum (fun i r => h i (MulOpposite.op r * (s * x))) =
            (s.unop • v).sum (fun i r => h i (MulOpposite.op r * x))
          induction v using Finsupp.induction_linear with
          | zero => simp
          | add v₁ v₂ h₁ h₂ =>
            rw [smul_add]
            have hsum : ∀ (y : Rᵐᵒᵖ) (u w : ι →₀ R),
                (u + w).sum (fun i r => h i (MulOpposite.op r * y)) =
                u.sum (fun i r => h i (MulOpposite.op r * y)) +
                w.sum (fun i r => h i (MulOpposite.op r * y)) := by
              intro y u w
              rw [Finsupp.sum_add_index']
              · intro i; simp
              · intro i r₁ r₂; rw [MulOpposite.op_add, add_mul, map_add]
            rw [hsum, hsum, h₁, h₂]
          | single i r =>
            rw [Finsupp.smul_single, smul_eq_mul, Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp), MulOpposite.op_mul,
              MulOpposite.op_unop, mul_assoc] }
    refine ⟨F, fun a ha => ext fun v => ?_⟩
    change v.sum (fun i r => h i (MulOpposite.op r * a)) = (g ⟨a, ha⟩).toFun v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ =>
      rw [map_add, ← h₁, ← h₂]
      rw [Finsupp.sum_add_index']
      · intro i; simp
      · intro i r₁ r₂; rw [MulOpposite.op_add, add_mul, map_add]
    | single i r =>
      rw [Finsupp.sum_single_index (by simp)]
      have hmem : MulOpposite.op r * a ∈ J := J.smul_mem (MulOpposite.op r) ha
      rw [hh i ⟨MulOpposite.op r * a, hmem⟩]
      have heq : (⟨MulOpposite.op r * a, hmem⟩ : J) = MulOpposite.op r • (⟨a, ha⟩ : J) := rfl
      rw [heq, map_smul, smul_apply, MulOpposite.unop_op, Finsupp.smul_single,
        smul_eq_mul, mul_one]
  exact Module.injective_object_of_injective_module (inj := hbaer.injective)

lemma injective_of_projective (P : ModuleCat.{0} R) [Projective P] :
    Injective (ModuleCat.of Rᵐᵒᵖ (OpChar R P)) := by
  have hS := P.shortExact_projectiveShortComplex
  have : Epi P.projectiveShortComplex.g := hS.epi_g
  let s : P ⟶ P.projectiveShortComplex.X₂ := Projective.factorThru (𝟙 P) P.projectiveShortComplex.g
  have hs : s ≫ P.projectiveShortComplex.g = 𝟙 P := Projective.factorThru_comp _ _
  have hret : Retract (ModuleCat.of Rᵐᵒᵖ (OpChar R P))
      (ModuleCat.of Rᵐᵒᵖ (OpChar R P.projectiveShortComplex.X₂)) :=
    { i := ModuleCat.ofHom (dual P.projectiveShortComplex.g.hom)
      r := ModuleCat.ofHom (dual s.hom)
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext; intro c
        apply ext; intro m
        change c.toFun (P.projectiveShortComplex.g (s m)) = c.toFun m
        exact congrArg c.toFun (congrArg (fun f : P ⟶ P => f m) hs) }
  let e1 : P.projectiveShortComplex.X₂ ≃ₗ[R] (P →₀ R) :=
    Finsupp.mapRange.linearEquiv (Shrink.linearEquiv.{0} R R)
  let e2 : ModuleCat.of Rᵐᵒᵖ (OpChar R P.projectiveShortComplex.X₂) ≅
      ModuleCat.of Rᵐᵒᵖ (OpChar R (P →₀ R)) :=
    LinearEquiv.toModuleIso
      (LinearEquiv.ofLinearMap (dual e1.symm.toLinearMap) (dual e1.toLinearMap)
        (by rw [← dual_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]; exact dual_id)
        (by rw [← dual_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm]; exact dual_id))
  have : Injective (ModuleCat.of Rᵐᵒᵖ (OpChar R (P →₀ R))) := injective_free P
  have : Injective (ModuleCat.of Rᵐᵒᵖ (OpChar R P.projectiveShortComplex.X₂)) :=
    Injective.of_iso e2.symm inferInstance
  exact hret.injective

lemma hasInjectiveDimensionLE_of_hasProjectiveDimensionLE (d : ℕ) (M : ModuleCat.{0} R)
    [HasProjectiveDimensionLE M d] :
    HasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (OpChar R M)) d := by
  induction d generalizing M with
  | zero =>
    have : Projective M := projective_iff_hasProjectiveDimensionLT_one.mpr inferInstance
    have : Injective (ModuleCat.of Rᵐᵒᵖ (OpChar R M)) := injective_of_projective M
    exact injective_iff_hasInjectiveDimensionLT_one.mp inferInstance
  | succ d ih =>
    let C := M.projectiveShortComplex
    have hC := M.shortExact_projectiveShortComplex
    have hX₁ : HasProjectiveDimensionLE C.X₁ d :=
      (hC.hasProjectiveDimensionLT_X₃_iff d inferInstance).mp inferInstance
    have hIX₁ : HasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (OpChar R C.X₁)) d := ih C.X₁
    have hIX₂ : Injective (ModuleCat.of Rᵐᵒᵖ (OpChar R C.X₂)) := injective_of_projective C.X₂
    have hDC := shortExact_dual C hC
    exact (hDC.hasInjectiveDimensionLT_X₃_iff d hIX₂).mp hIX₁

end OpChar

/-- Villamayor's splitting lemma: if `K` is a finitely generated `Rᵐᵒᵖ`-module over a right
Noetherian ring `R` such that `Ext¹(K, (R/I)⋆) = 0` for every left ideal `I : Ideal R`,
then `K` is projective. -/
lemma projective_of_subsingleton_ext_one_opChar {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (K : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ K]
    (hext : let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} _
            ∀ I : Ideal R, Subsingleton (Ext.{0} K (ModuleCat.of Rᵐᵒᵖ (OpChar R (R ⧸ I))) 1)) :
    Projective K := by
  let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} _
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := Rᵐᵒᵖ) (M := K)
  let pi : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] K :=
    { toFun := fun v => ∑ i : Fin m, (v i) • g i
      map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum, mul_smul] }
  have hpi_surj : Function.Surjective pi := by
    intro k
    have hk : k ∈ Submodule.span Rᵐᵒᵖ (Set.range g) := hg.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_range_iff_exists_fun] at hk
    obtain ⟨v, rfl⟩ := hk
    exact ⟨v, rfl⟩
  let L : Submodule Rᵐᵒᵖ (Fin m → Rᵐᵒᵖ) := LinearMap.ker pi
  have hLFG : L.FG := IsNoetherian.noetherian L
  let SC := ShortComplex.moduleCatMk L.subtype pi (by ext x; exact x.2)
  have hSC : SC.ShortExact := by
    refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
    · rw [ShortComplex.moduleCat_exact_iff]
      intro v hv
      exact ⟨⟨v, hv⟩, rfl⟩
    · rw [ModuleCat.mono_iff_injective]; exact Subtype.val_injective
    · rw [ModuleCat.epi_iff_surjective]; exact hpi_surj
  -- Key step: for every single element l ∈ L, there is α : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] L fixing l.
  have hfix_one : ∀ l : L, ∃ α : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] L, α l.1 = l := by
    intro l
    let a : Fin m → R := fun i => (l.1 i).unop
    let I : Ideal R := Ideal.span (Set.range a)
    let LI : AddSubgroup L :=
      AddSubgroup.closure {y : L | ∃ (b : R) (_ : b ∈ I) (x : L), y = (MulOpposite.op b) • x}
    have hl_mem : l ∈ LI := by
      by_contra hnot
      have hne : (QuotientAddGroup.mk l : L ⧸ LI) ≠ 0 := by
        rwa [ne_eq, QuotientAddGroup.eq_zero_iff]
      have hex_char : ∃ θ : (L ⧸ LI) →+ AddCircle (1 : ℚ), θ (QuotientAddGroup.mk l) ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (CharacterModule.eq_zero_of_character_apply hall)
      obtain ⟨θ, hθ⟩ := hex_char
      let φ : L →+ AddCircle (1 : ℚ) := θ.comp (QuotientAddGroup.mk' LI)
      have hφ_l : φ l ≠ 0 := hθ
      have hφ_I : ∀ (b : R), b ∈ I → ∀ (x : L), φ ((MulOpposite.op b) • x) = 0 := by
        intro b hb x
        change θ (QuotientAddGroup.mk ((MulOpposite.op b) • x)) = 0
        have hmem : (MulOpposite.op b) • x ∈ LI :=
          AddSubgroup.subset_closure ⟨b, hb, x, rfl⟩
        have hq0 : (QuotientAddGroup.mk ((MulOpposite.op b) • x) : L ⧸ LI) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr hmem
        rw [hq0, map_zero]
      let ψ : L →ₗ[Rᵐᵒᵖ] OpChar R (R ⧸ I) :=
        { toFun := fun x =>
            ⟨QuotientAddGroup.lift I.toAddSubgroup
              { toFun := fun r => φ ((MulOpposite.op r) • x)
                map_zero' := by simp
                map_add' := fun r₁ r₂ => by rw [MulOpposite.op_add, add_smul, map_add] }
              (fun b hb => hφ_I b hb x)⟩
          map_add' := fun x₁ x₂ => OpChar.ext fun q => by
            induction q using Submodule.Quotient.induction_on with
            | H r =>
              change φ ((MulOpposite.op r) • (x₁ + x₂)) =
                φ ((MulOpposite.op r) • x₁) + φ ((MulOpposite.op r) • x₂)
              rw [smul_add, map_add]
          map_smul' := fun s x => OpChar.ext fun q => by
            induction q using Submodule.Quotient.induction_on with
            | H r =>
              change φ ((MulOpposite.op r) • (s • x)) =
                φ ((MulOpposite.op (s.unop * r)) • x)
              rw [← mul_smul, MulOpposite.op_mul, MulOpposite.op_unop] }
      let ψ_hom : SC.X₁ ⟶ ModuleCat.of Rᵐᵒᵖ (OpChar R (R ⧸ I)) := ModuleCat.ofHom ψ
      have hsub : Subsingleton (Ext.{0} SC.X₃ (ModuleCat.of Rᵐᵒᵖ (OpChar R (R ⧸ I))) 1) :=
        hext I
      obtain ⟨x₂, hx₂⟩ := Ext.contravariant_sequence_exact₁ hSC _ (Ext.mk₀ ψ_hom)
        (by rfl : 1 + 0 = 1) (hsub.elim _ _)
      obtain ⟨Ψ, rfl⟩ := Ext.homEquiv₀.symm.surjective x₂
      have hΨ_ext : SC.f ≫ Ψ = ψ_hom := by
        apply Ext.homEquiv₀.symm.injective
        rw [Ext.homEquiv₀_symm_apply, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀]
        exact hx₂
      let Ψlin : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] OpChar R (R ⧸ I) := Ψ.hom
      have h1 : (Ψlin l.1).toFun (Submodule.Quotient.mk 1) = φ l := by
        have hval := congrArg
          (fun f : SC.X₁ ⟶ ModuleCat.of Rᵐᵒᵖ (OpChar R (R ⧸ I)) =>
            (f.hom l).toFun (Submodule.Quotient.mk 1)) hΨ_ext
        change (Ψlin l.1).toFun (Submodule.Quotient.mk 1) = φ ((MulOpposite.op (1 : R)) • l) at hval
        simpa using hval
      have h2 : (Ψlin l.1).toFun (Submodule.Quotient.mk 1) = 0 := by
        have hl_sum : l.1 = ∑ i : Fin m, (l.1 i) • Pi.single i (1 : Rᵐᵒᵖ) := by
          ext j
          simp [Finset.sum_apply, Pi.single_apply]
        rw [hl_sum, map_sum]
        have hsum_apply : ∀ (f : Fin m → OpChar R (R ⧸ I)) (q : R ⧸ I),
            (∑ i : Fin m, f i).toFun q = ∑ i : Fin m, (f i).toFun q := by
          intro f q
          induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
          | empty => rfl
          | cons i s hi ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            change (f i).toFun q + (∑ j ∈ s, f j).toFun q = _
            rw [ih]
        rw [hsum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [map_smul, OpChar.smul_apply]
        have hzero : (l.1 i).unop • (Submodule.Quotient.mk (1 : R) : R ⧸ I) = 0 := by
          rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
          exact Ideal.subset_span ⟨i, rfl⟩
        rw [hzero, map_zero]
      exact hφ_l (h1.symm.trans h2)
    have hl_repr : ∀ y : L, y ∈ LI → ∃ u : Fin m → L, ∑ i : Fin m, (l.1 i) • u i = y := by
      intro y hy
      refine AddSubgroup.closure_induction (p := fun y _ => ∃ u : Fin m → L, ∑ i, (l.1 i) • u i = y)
        ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨b, hb, x, rfl⟩
        have hb' : b ∈ Submodule.span R (Set.range a) := hb
        rw [Submodule.mem_span_range_iff_exists_fun] at hb'
        obtain ⟨c, rfl⟩ := hb'
        refine ⟨fun i => (MulOpposite.op (c i)) • x, ?_⟩
        have hsum : MulOpposite.op (∑ i : Fin m, c i • a i) =
            ∑ i : Fin m, (l.1 i) * MulOpposite.op (c i) := by
          change MulOpposite.opAddEquiv (∑ i : Fin m, c i • a i) = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          change MulOpposite.op (c i • a i) = _
          rw [smul_eq_mul, MulOpposite.op_mul]
          simp [a]
        rw [hsum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_smul]
      · exact ⟨0, by simp⟩
      · rintro y₁ y₂ _ _ ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
        exact ⟨u₁ + u₂, by simp [smul_add, Finset.sum_add_distrib, hu₁, hu₂]⟩
      · rintro y _ ⟨u, hu⟩
        exact ⟨-u, by simp [Finset.sum_neg_distrib, hu]⟩
    obtain ⟨u, hu⟩ := hl_repr l hl_mem
    refine ⟨{ toFun := fun v => ∑ i : Fin m, (v i) • u i
              map_add' := fun v₁ v₂ => by simp [add_smul, Finset.sum_add_distrib]
              map_smul' := fun r v => by simp [Finset.smul_sum, mul_smul] }, hu⟩
  -- Villamayor's induction
  have hfix_finset : ∀ (k : ℕ) (s : Finset L), s.card ≤ k →
      ∃ β : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] L, ∀ x ∈ s, β x.1 = x := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
      exact ⟨0, fun x hx => by simp [hs0] at hx⟩
    | succ k ih =>
      intro s hs
      classical
      by_cases hne : s.Nonempty
      · obtain ⟨x, hx⟩ := hne
        obtain ⟨α, hα⟩ := hfix_one x
        let s₀ := s.erase x
        have hs₀ : s₀.card ≤ k := by
          have hlt := Finset.card_erase_lt_of_mem hx
          change (s.erase x).card ≤ k
          omega
        let s' : Finset L := s₀.image fun y => y - α y.1
        have hs' : s'.card ≤ k := (Finset.card_image_le).trans hs₀
        obtain ⟨γ, hγ⟩ := ih s' hs'
        let β : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] L := α + γ - γ.comp (L.subtype.comp α)
        refine ⟨β, fun y hy => ?_⟩
        by_cases hyx : y = x
        · subst hyx
          simp [β, hα]
        · have hy0 : y ∈ s₀ := Finset.mem_erase.mpr ⟨hyx, hy⟩
          have hy' : y - α y.1 ∈ s' := Finset.mem_image_of_mem _ hy0
          have hγy : γ (y - α y.1).1 = y - α y.1 := hγ _ hy'
          change α y.1 + γ y.1 - γ (α y.1).1 = y
          have : γ (y - α y.1).1 = γ y.1 - γ (α y.1).1 := by
            rw [Submodule.coe_sub, map_sub]
          rw [this] at hγy
          rw [add_sub_assoc, hγy, add_sub_cancel]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ⟨0, fun x hx => by simp [hne] at hx⟩
  classical
  obtain ⟨Sgen, hSgen⟩ := hLFG
  let s : Finset L := Sgen.attach.image fun x =>
    ⟨x.1, hSgen ▸ Submodule.subset_span x.2⟩
  obtain ⟨β, hβ⟩ := hfix_finset s.card s le_rfl
  have hβ_id : ∀ x : L, β x.1 = x := by
    intro x
    have hx : x.1 ∈ Submodule.span Rᵐᵒᵖ (Sgen : Set (Fin m → Rᵐᵒᵖ)) := hSgen.symm ▸ x.2
    have hker : ∀ y : (Fin m → Rᵐᵒᵖ), (hy : y ∈ L) →
        y ∈ Submodule.span Rᵐᵒᵖ (Sgen : Set (Fin m → Rᵐᵒᵖ)) → β y = ⟨y, hy⟩ := by
      intro y hy hspan
      refine Submodule.span_induction
        (p := fun z hz => β z = ⟨z, hSgen ▸ hz⟩)
        ?_ ?_ ?_ ?_ hspan
      · intro z hz
        have hmem : (⟨z, hSgen ▸ Submodule.subset_span hz⟩ : L) ∈ s := by
          exact Finset.mem_image.mpr ⟨⟨z, hz⟩, Finset.mem_attach Sgen ⟨z, hz⟩, rfl⟩
        exact hβ _ hmem
      · rw [map_zero]; rfl
      · intro z₁ z₂ hz₁ hz₂ h₁ h₂
        rw [map_add, h₁, h₂]; rfl
      · intro r z hz h1
        rw [map_smul, h1]; rfl
    exact hker x.1 x.2 hx
  let projL : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin m → Rᵐᵒᵖ) := LinearMap.id - L.subtype.comp β
  have hproj_ker : ∀ v, v ∈ L → projL v = 0 := fun v hv => by
    simp only [projL, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
      Submodule.coe_subtype]
    have := hβ_id ⟨v, hv⟩
    rw [this, sub_self]
  let sec : K →ₗ[Rᵐᵒᵖ] (Fin m → Rᵐᵒᵖ) :=
    { toFun := fun k => projL (hpi_surj k).choose
      map_add' := fun k₁ k₂ => by
        have hdiff : (hpi_surj (k₁ + k₂)).choose - ((hpi_surj k₁).choose + (hpi_surj k₂).choose) ∈ L := by
          change pi _ = 0
          rw [map_sub, map_add, (hpi_surj _).choose_spec, (hpi_surj _).choose_spec,
            (hpi_surj _).choose_spec, sub_self]
        have h0 := hproj_ker _ hdiff
        rw [map_sub, map_add] at h0
        exact sub_eq_zero.mp h0
      map_smul' := fun r k => by
        have hdiff : (hpi_surj (r • k)).choose - r • (hpi_surj k).choose ∈ L := by
          change pi _ = 0
          rw [map_sub, map_smul, (hpi_surj _).choose_spec, (hpi_surj _).choose_spec, sub_self]
        have h0 := hproj_ker _ hdiff
        rw [map_sub, map_smul] at h0
        exact sub_eq_zero.mp h0 }
  have hsec : ∀ k : K, pi (sec k) = k := fun k => by
    change pi ((hpi_surj k).choose - (β (hpi_surj k).choose).1) = k
    rw [map_sub, (hpi_surj k).choose_spec, (β (hpi_surj k).choose).2, sub_zero]
  have hret : Retract K (ModuleCat.of Rᵐᵒᵖ (Fin m → Rᵐᵒᵖ)) :=
    { i := ModuleCat.ofHom sec
      r := ModuleCat.ofHom pi
      retract := by ext k; exact hsec k }
  have : Projective (ModuleCat.of Rᵐᵒᵖ (Fin m → Rᵐᵒᵖ)) :=
    (IsProjective.iff_projective _).mp inferInstance
  exact hret.projective

/-- Left-to-right dimension transfer: if `R` is right Noetherian and `leftGlobalDim R ≤ d`,
then every finitely generated right `R`-module has projective dimension `≤ d`. -/
lemma hasProjectiveDimensionLE_of_leftGlobalDim_le_op {R : Type} [Ring R] [IsNoetherianRing Rᵐᵒᵖ]
    (d : ℕ) (hgd : leftGlobalDim R ≤ (d : ℕ∞)) :
    ∀ (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M], HasProjectiveDimensionLE M d := by
  let _ : HasExt.{0} (ModuleCat.{0} Rᵐᵒᵖ) := hasExt_of_enoughProjectives.{0} _
  have hIinj : ∀ I : Ideal R,
      HasInjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (OpChar R (R ⧸ I))) d := by
    intro I
    have : HasProjectiveDimensionLE (ModuleCat.of R (R ⧸ I)) d :=
      hasProjectiveDimensionLE_of_leftGlobalDim_le R d hgd (ModuleCat.of R (R ⧸ I))
    exact OpChar.hasInjectiveDimensionLE_of_hasProjectiveDimensionLE d (ModuleCat.of R (R ⧸ I))
  suffices ∀ (k : ℕ) (M : ModuleCat.{0} Rᵐᵒᵖ) [Module.Finite Rᵐᵒᵖ M],
      (∀ (I : Ideal R) (i : ℕ), k + 1 ≤ i →
        Subsingleton (Ext.{0} M (ModuleCat.of Rᵐᵒᵖ (OpChar R (R ⧸ I))) i)) →
      HasProjectiveDimensionLE M k by
    intro M _
    refine this d M fun I i hi => ?_
    have := hIinj I
    exact HasInjectiveDimensionLT.subsingleton _ (d + 1) i hi M
  intro k
  induction k with
  | zero =>
    intro M _ hM
    have : Projective M := projective_of_subsingleton_ext_one_opChar M (fun I => hM I 1 le_rfl)
    exact projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  | succ k ih =>
    intro M _ hM
    obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin (R := Rᵐᵒᵖ) (M := M)
    let pi : (Fin m → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] M :=
      { toFun := fun v => ∑ i : Fin m, (v i) • g i
        map_add' := fun u v => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r v => by simp [Finset.smul_sum, mul_smul] }
    have hpi_surj : Function.Surjective pi := by
      intro x
      have hx : x ∈ Submodule.span Rᵐᵒᵖ (Set.range g) := hg.symm ▸ Submodule.mem_top
      rw [Submodule.mem_span_range_iff_exists_fun] at hx
      obtain ⟨v, rfl⟩ := hx
      exact ⟨v, rfl⟩
    let L : Submodule Rᵐᵒᵖ (Fin m → Rᵐᵒᵖ) := LinearMap.ker pi
    have hLfin : Module.Finite Rᵐᵒᵖ L :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian L)
    let SC := ShortComplex.moduleCatMk L.subtype pi (by ext x; exact x.2)
    have hSC : SC.ShortExact := by
      refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
      · rw [ShortComplex.moduleCat_exact_iff]
        intro v hv; exact ⟨⟨v, hv⟩, rfl⟩
      · rw [ModuleCat.mono_iff_injective]; exact Subtype.val_injective
      · rw [ModuleCat.epi_iff_surjective]; exact hpi_surj
    have hFproj : Projective SC.X₂ :=
      (IsProjective.iff_projective _).mp inferInstance
    have hLext : ∀ (I : Ideal R) (i : ℕ), k + 1 ≤ i →
        Subsingleton (Ext.{0} (ModuleCat.of Rᵐᵒᵖ L) (ModuleCat.of Rᵐᵒᵖ (OpChar R (R ⧸ I))) i) := by
      intro I i hi
      refine ⟨fun e₁ e₂ => ?_⟩
      suffices ∀ e : Ext.{0} (ModuleCat.of Rᵐᵒᵖ L) (ModuleCat.of Rᵐᵒᵖ (OpChar R (R ⧸ I))) i, e = 0 by
        rw [this e₁, this e₂]
      intro e
      have hsub : Subsingleton (Ext.{0} SC.X₃ (ModuleCat.of Rᵐᵒᵖ (OpChar R (R ⧸ I))) (1 + i)) :=
        hM I (1 + i) (by omega)
      have h0 : hSC.extClass.comp e rfl = 0 := hsub.elim _ _
      obtain ⟨e₂, he₂⟩ := Ext.contravariant_sequence_exact₁ hSC _ e rfl h0
      have he₂0 : e₂ = 0 := by
        cases i with
        | zero => omega
        | succ j => exact Ext.eq_zero_of_projective e₂
      rw [← he₂, he₂0, Ext.comp_zero]
      rfl
    have hLpd : HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ L) k := ih (ModuleCat.of Rᵐᵒᵖ L) hLext
    exact (hSC.hasProjectiveDimensionLT_X₃_iff k hFproj).mpr hLpd

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  open CategoryTheory OMA.S_mo_289562 OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2 in
  intro R _ _ _ ⟨S, _, ⟨e⟩, hS⟩ J
  cases hgd : leftGlobalDim S with
  | top => exact absurd hgd hS.ne
  | coe d =>
    have hpoly : leftGlobalDim (Polynomial S) ≤ ((d + 1 : ℕ) : ℕ∞) :=
      leftGlobalDim_polynomial_le S d hgd.le
    have hR : leftGlobalDim R ≤ ((d + 1 : ℕ) : ℕ∞) :=
      leftGlobalDim_of_ringEquiv e (d + 1) hpoly
    have : Module.Finite Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J) :=
      Module.Finite.of_surjective (Submodule.mkQ J) (Submodule.mkQ_surjective J)
    have hpd : HasProjectiveDimensionLE (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) (d + 1) :=
      hasProjectiveDimensionLE_of_leftGlobalDim_le_op (d + 1) hR (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J))
    have hle : projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) ≤ ((d + 1 : ℕ) : ℕ∞) :=
      (hasProjectiveDimensionLE_iff_projDim_le Rᵐᵒᵖ _ (d + 1)).mp hpd
    exact lt_of_le_of_lt hle (WithTop.coe_lt_top _)
