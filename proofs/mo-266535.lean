import OMAStatements.S_mo_266535
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Pigeonhole

namespace OMA.P_mo_266535

open CategoryTheory Opposite AlgebraicGeometry TensorProduct

private structure DualAlg (k W : Type) where
  fst : k
  snd : W

private lemma DualAlg.ext {k W : Type} {x y : DualAlg k W}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

private instance DualAlg.instCommRing (k W : Type) [Field k] [AddCommGroup W] [Module k W] :
    CommRing (DualAlg k W) where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc a b c := DualAlg.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := DualAlg.ext (zero_add _) (zero_add _)
  add_zero a := DualAlg.ext (add_zero _) (add_zero _)
  nsmul_zero a := DualAlg.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := DualAlg.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' a := DualAlg.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := DualAlg.ext
    (by change ((n.succ : ℤ)) • a.fst = (n : ℤ) • a.fst + a.fst; rw [Nat.cast_succ, add_zsmul, one_zsmul])
    (by change ((n.succ : ℤ)) • a.snd = (n : ℤ) • a.snd + a.snd; rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := DualAlg.ext
    (by change Int.negSucc n • a.fst = -(((n.succ : ℕ) : ℤ) • a.fst); rw [negSucc_zsmul, natCast_zsmul])
    (by change Int.negSucc n • a.snd = -(((n.succ : ℕ) : ℤ) • a.snd); rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel a := DualAlg.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := DualAlg.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  add_comm a b := DualAlg.ext (add_comm _ _) (add_comm _ _)
  mul_assoc a b c := DualAlg.ext (mul_assoc _ _ _) (by
    change (a.fst * b.fst) • c.snd + c.fst • (a.fst • b.snd + b.fst • a.snd) =
      a.fst • (b.fst • c.snd + c.fst • b.snd) + (b.fst * c.fst) • a.snd
    rw [smul_add, smul_add, mul_smul, mul_smul]
    rw [smul_comm c.fst a.fst b.snd, smul_comm c.fst b.fst a.snd]
    abel)
  one_mul a := DualAlg.ext (one_mul _) (by
    change (1 : k) • a.snd + a.fst • (0 : W) = a.snd
    simp)
  mul_one a := DualAlg.ext (mul_one _) (by
    change a.fst • (0 : W) + (1 : k) • a.snd = a.snd
    simp)
  left_distrib a b c := DualAlg.ext (left_distrib _ _ _) (by
    change a.fst • (b.snd + c.snd) + (b.fst + c.fst) • a.snd =
      (a.fst • b.snd + b.fst • a.snd) + (a.fst • c.snd + c.fst • a.snd)
    rw [smul_add, add_smul]
    abel)
  right_distrib a b c := DualAlg.ext (right_distrib _ _ _) (by
    change (a.fst + b.fst) • c.snd + c.fst • (a.snd + b.snd) =
      (a.fst • c.snd + c.fst • a.snd) + (b.fst • c.snd + c.fst • b.snd)
    rw [add_smul, smul_add]
    abel)
  zero_mul a := DualAlg.ext (zero_mul _) (by
    change (0 : k) • a.snd + a.fst • (0 : W) = 0
    simp)
  mul_zero a := DualAlg.ext (mul_zero _) (by
    change a.fst • (0 : W) + (0 : k) • a.snd = 0
    simp)
  mul_comm a b := DualAlg.ext (mul_comm _ _) (by
    change a.fst • b.snd + b.fst • a.snd = b.fst • a.snd + a.fst • b.snd
    exact add_comm _ _)

private instance DualAlg.instAlgebra (k W : Type) [Field k] [AddCommGroup W] [Module k W] :
    Algebra k (DualAlg k W) where
  algebraMap :=
    { toFun := fun c => ⟨c, 0⟩
      map_one' := rfl
      map_mul' := fun a b => DualAlg.ext rfl (by
        change (0 : W) = a • (0 : W) + b • (0 : W)
        simp)
      map_zero' := rfl
      map_add' := fun a b => DualAlg.ext rfl (by change (0 : W) = 0 + 0; simp) }
  smul := fun c x => ⟨c * x.fst, c • x.snd⟩
  commutes' := fun _ _ => mul_comm _ _
  smul_def' := fun c x => DualAlg.ext rfl (by
    change c • x.snd = c • x.snd + x.fst • (0 : W)
    simp)

private def DualAlg.aug (k W : Type) [Field k] [AddCommGroup W] [Module k W] :
    DualAlg k W →ₐ[k] k where
  toFun := DualAlg.fst
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  commutes' := fun _ => rfl

private def DualAlg.proj (k : Type) [Field k] (m : ℕ) :
    DualAlg k (ℕ → k) →ₐ[k] DualAlg k k where
  toFun := fun x => ⟨x.fst, x.snd m⟩
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  commutes' := fun _ => rfl

private lemma DualAlg.primeSpectrum_subsingleton (k W : Type) [Field k] [AddCommGroup W] [Module k W] :
    Subsingleton (PrimeSpectrum (DualAlg k W)) := by
  refine ⟨fun P Q => ?_⟩
  have hker : ∀ R : PrimeSpectrum (DualAlg k W),
      R.asIdeal = RingHom.ker (DualAlg.aug k W).toRingHom := by
    intro R
    ext x
    simp only [RingHom.mem_ker]
    constructor
    · intro hx
      by_contra hne
      have hne' : x.fst ≠ 0 := hne
      let y : DualAlg k W := ⟨x.fst⁻¹, -(x.fst⁻¹ * x.fst⁻¹) • x.snd⟩
      have hxy : x * y = 1 := DualAlg.ext (mul_inv_cancel₀ hne') (by
        change x.fst • (-(x.fst⁻¹ * x.fst⁻¹) • x.snd) + x.fst⁻¹ • x.snd = 0
        rw [smul_smul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hne', one_mul, neg_smul, neg_add_cancel])
      have h1 : (1 : DualAlg k W) ∈ R.asIdeal := by
        rw [← hxy]
        exact R.asIdeal.mul_mem_right y hx
      exact R.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem R.asIdeal h1 isUnit_one)
    · intro hx
      have hx0 : x.fst = 0 := hx
      have hsq : x * x = 0 := DualAlg.ext (by change x.fst * x.fst = 0; rw [hx0, mul_zero]) (by
        change x.fst • x.snd + x.fst • x.snd = 0
        rw [hx0, zero_smul, add_zero])
      have hmem : x * x ∈ R.asIdeal := by rw [hsq]; exact R.asIdeal.zero_mem
      rcases R.isPrime.mem_or_mem hmem with h | h <;> exact h
  exact PrimeSpectrum.ext (by rw [hker P, hker Q])

private noncomputable def extractSnd (k V : Type) [Field k] [AddCommGroup V] [Module k V] :
    TensorProduct k V (DualAlg k k) →ₗ[k] V :=
  TensorProduct.lift
    { toFun := fun v =>
        { toFun := fun x => x.snd • v
          map_add' := fun x y => add_smul x.snd y.snd v
          map_smul' := fun c x => mul_smul c x.snd v }
      map_add' := fun v₁ v₂ => by
        apply LinearMap.ext
        intro x
        exact smul_add x.snd v₁ v₂
      map_smul' := fun c v => by
        apply LinearMap.ext
        intro x
        exact smul_comm x.snd c v }

private lemma exists_extract_finite_span {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (z : TensorProduct k V (DualAlg k (ℕ → k))) :
    ∃ S : Finset V, ∀ m : ℕ,
      extractSnd k V (TensorProduct.map LinearMap.id (DualAlg.proj k m).toLinearMap z) ∈
        Submodule.span k (S : Set V) := by
  classical
  induction z using TensorProduct.induction_on with
  | zero =>
    exact ⟨∅, fun m => by simp⟩
  | tmul v x =>
    refine ⟨{v}, fun m => ?_⟩
    have hval : extractSnd k V
        (TensorProduct.map LinearMap.id (DualAlg.proj k m).toLinearMap (v ⊗ₜ[k] x)) =
        (x.snd m) • v := by
      simp [extractSnd, DualAlg.proj]
    rw [hval]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | add z₁ z₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨S₁, hS₁⟩
    rcases ih₂ with ⟨S₂, hS₂⟩
    refine ⟨S₁ ∪ S₂, fun m => ?_⟩
    rw [map_add, map_add]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.span_mono (by simp) (hS₁ m)
    · exact Submodule.span_mono (by simp) (hS₂ m)

private lemma not_exists_surj_to_seq_of_not_finite {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] (hinf : ¬ Module.Finite k V) :
    ¬ (∀ y : ℕ → TensorProduct k V (DualAlg k k),
      (∀ m, TensorProduct.map LinearMap.id (DualAlg.aug k k).toLinearMap (y m) = 0) →
      ∃ z : TensorProduct k V (DualAlg k (ℕ → k)),
        ∀ m, TensorProduct.map LinearMap.id (DualAlg.proj k m).toLinearMap z = y m) := by
  intro hsurj
  let B := Module.Basis.ofVectorSpace k V
  have hinf_idx : Infinite (Module.Basis.ofVectorSpaceIndex k V) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    exact hinf (Module.Finite.of_basis B)
  let emb := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex k V)
  let v : ℕ → V := fun m => B (emb m)
  have hv_li : LinearIndependent k v := B.linearIndependent.comp emb emb.injective
  let y : ℕ → TensorProduct k V (DualAlg k k) := fun m => v m ⊗ₜ[k] (⟨0, 1⟩ : DualAlg k k)
  have hy_aug : ∀ m, TensorProduct.map LinearMap.id (DualAlg.aug k k).toLinearMap (y m) = 0 := by
    intro m
    change v m ⊗ₜ[k] (0 : k) = 0
    exact TensorProduct.tmul_zero k (v m)
  obtain ⟨z, hz⟩ := hsurj y hy_aug
  obtain ⟨S, hS⟩ := exists_extract_finite_span z
  have hv_in : ∀ m : ℕ, v m ∈ Submodule.span k (S : Set V) := by
    intro m
    have hm := hS m
    rw [hz m] at hm
    have heq : extractSnd k V (y m) = v m := by
      simp [extractSnd, y]
    rwa [heq] at hm
  let W := Submodule.span k (S : Set V)
  have hW_fin : Module.Finite k W := Module.Finite.span_of_finite k (Finset.finite_toSet S)
  let N := S.card + 1
  let u : Fin N → W := fun i => ⟨v i.val, hv_in i.val⟩
  have hu_li : LinearIndependent k u := by
    have hcomp : (W.subtype ∘ u) = (v ∘ Fin.val) := rfl
    have hli_v : LinearIndependent k (v ∘ Fin.val : Fin N → V) :=
      hv_li.comp Fin.val Fin.val_injective
    rw [← hcomp] at hli_v
    exact LinearIndependent.of_comp W.subtype hli_v
  have hcard_le : N ≤ Module.finrank k W := by
    simpa [Fintype.card_fin] using hu_li.fintype_card_le_finrank
  have hfin_le : Module.finrank k W ≤ S.card := by
    simpa using finrank_span_le_card (R := k) (s := (S : Set V))
  omega

private lemma primeSpectrum_field_subsingleton (k : Type) [Field k] :
    Subsingleton (PrimeSpectrum k) := by
  refine ⟨fun P Q => ?_⟩
  have hbot : ∀ R : PrimeSpectrum k, R.asIdeal = ⊥ := by
    intro R
    ext x
    simp only [Ideal.mem_bot]
    constructor
    · intro hx
      by_contra hne
      exact R.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem R.asIdeal hx (isUnit_iff_ne_zero.mpr hne))
    · rintro rfl
      exact R.asIdeal.zero_mem
  exact PrimeSpectrum.ext (by rw [hbot P, hbot Q])

private def DualAlg.glueHom {k A : Type} [Field k] [CommRing A]
    (φ₀ : A →+* k) (φM : ℕ → A →+* DualAlg k k)
    (haug : ∀ m, (DualAlg.aug k k).toRingHom.comp (φM m) = φ₀) :
    A →+* DualAlg k (ℕ → k) where
  toFun a := ⟨φ₀ a, fun m => (φM m a).snd⟩
  map_one' := DualAlg.ext (map_one φ₀) (by ext m; exact congrArg DualAlg.snd (map_one (φM m)))
  map_zero' := DualAlg.ext (map_zero φ₀) (by ext m; exact congrArg DualAlg.snd (map_zero (φM m)))
  map_add' a b := DualAlg.ext (map_add φ₀ a b) (by
    ext m; exact congrArg DualAlg.snd (map_add (φM m) a b))
  map_mul' a b := DualAlg.ext (map_mul φ₀ a b) (by
    ext m
    have ha : (φM m a).fst = φ₀ a := RingHom.congr_fun (haug m) a
    have hb : (φM m b).fst = φ₀ b := RingHom.congr_fun (haug m) b
    have hmul := congrArg DualAlg.snd (map_mul (φM m) a b)
    change (φM m (a * b)).snd = φ₀ a * (φM m b).snd + φ₀ b * (φM m a).snd
    rw [hmul, ← ha, ← hb]
    rfl)

private lemma DualAlg.glueHom_comp_eq_algebraMap {k A : Type} [Field k] [CommRing A]
    (φ₀ : A →+* k) (φM : ℕ → A →+* DualAlg k k)
    (haug : ∀ m, (DualAlg.aug k k).toRingHom.comp (φM m) = φ₀)
    (α : k →+* A) (hφ₀ : φ₀.comp α = RingHom.id k)
    (hφM : ∀ m, (φM m).comp α = algebraMap k (DualAlg k k)) :
    (DualAlg.glueHom φ₀ φM haug).comp α = algebraMap k (DualAlg k (ℕ → k)) := by
  ext c
  apply DualAlg.ext
  · change (φ₀.comp α) c = c
    rw [hφ₀]
    rfl
  · ext m
    exact congrArg DualAlg.snd (RingHom.congr_fun (hφM m) c)

private lemma DualAlg.proj_comp_glueHom {k A : Type} [Field k] [CommRing A]
    (φ₀ : A →+* k) (φM : ℕ → A →+* DualAlg k k)
    (haug : ∀ m, (DualAlg.aug k k).toRingHom.comp (φM m) = φ₀) (m : ℕ) :
    (DualAlg.proj k m).toRingHom.comp (DualAlg.glueHom φ₀ φM haug) = φM m := by
  ext a
  apply DualAlg.ext
  · exact (RingHom.congr_fun (haug m) a).symm
  · rfl

end OMA.P_mo_266535

open CategoryTheory Opposite AlgebraicGeometry TensorProduct OMA.S_mo_266535 OMA.P_mo_266535 in
theorem OMA.solution : type_of% @OMA.S_mo_266535.main := by
  intro k V _ _ _ hinf
  rintro ⟨X, s, ⟨iso⟩⟩
  let R₀ : CommAlgCat.{0} k := CommAlgCat.of k k
  let R₁ : CommAlgCat.{0} k := CommAlgCat.of k (DualAlg k k)
  let Rinf : CommAlgCat.{0} k := CommAlgCat.of k (DualAlg k (ℕ → k))
  let aug1 : R₁ ⟶ R₀ := CommAlgCat.ofHom (DualAlg.aug k k)
  let projM : ℕ → (Rinf ⟶ R₁) := fun m => CommAlgCat.ofHom (DualAlg.proj k m)
  let f₀ : (kSchemeFunctor k X s).obj R₀ := (iso.inv.app R₀) (0 : TensorProduct k V k)
  let p₀ : PrimeSpectrum k := ⟨⊥, Ideal.isPrime_bot⟩
  let x₀ : X := f₀.1 p₀
  obtain ⟨U, A, ⟨e⟩⟩ := X.local_affine x₀
  let j_iso : Scheme.Spec.obj (op A) ⟶ X.restrict U.1.isOpenEmbedding := ⟨e.inv⟩
  have : IsIso j_iso :=
    ⟨⟨⟨e.hom⟩, by apply Scheme.Hom.ext'; exact e.inv_hom_id,
      by apply Scheme.Hom.ext'; exact e.hom_inv_id⟩⟩
  have : IsOpenImmersion j_iso := IsOpenImmersion.of_isIso j_iso
  let j : Scheme.Spec.obj (op A) ⟶ X := j_iso ≫ X.ofRestrict U.1.isOpenEmbedding
  have : IsOpenImmersion j := IsOpenImmersion.comp j_iso (X.ofRestrict U.1.isOpenEmbedding)
  have hx₀_range : x₀ ∈ Set.range j := by
    refine ⟨e.hom.base ⟨x₀, U.2⟩, ?_⟩
    change (X.ofRestrict U.1.isOpenEmbedding) (j_iso (e.hom.base ⟨x₀, U.2⟩)) = x₀
    have h1 : j_iso (e.hom.base ⟨x₀, U.2⟩) = ⟨x₀, U.2⟩ := by
      change (e.hom ≫ e.inv).base ⟨x₀, U.2⟩ = ⟨x₀, U.2⟩
      simp
      rfl
    rw [h1]
    rfl
  have hf₀_range : Set.range f₀.1 ⊆ Set.range j := by
    rintro _ ⟨p, rfl⟩
    have hp : p = p₀ := (primeSpectrum_field_subsingleton k).elim p p₀
    rw [hp]
    exact hx₀_range
  let g₀ : Scheme.Spec.obj (op (CommRingCat.of k)) ⟶ Scheme.Spec.obj (op A) :=
    IsOpenImmersion.lift j f₀.1 hf₀_range
  let φ₀ : A →+* k := (Spec.preimage g₀).hom
  have hg₀_eq : Scheme.Spec.map (CommRingCat.ofHom φ₀).op ≫ j = f₀.1 := by
    have hpre : Scheme.Spec.map (CommRingCat.ofHom φ₀).op = g₀ := by
      exact Spec.map_preimage g₀
    rw [hpre]
    exact IsOpenImmersion.lift_fac j f₀.1 hf₀_range
  let α : k →+* A := (Spec.preimage (j ≫ s)).hom
  have hjs_eq : j ≫ s = Scheme.Spec.map (CommRingCat.ofHom α).op := by
    exact (Spec.map_preimage (j ≫ s)).symm
  have hφ₀_α : φ₀.comp α = RingHom.id k := by
    have h1 : Scheme.Spec.map (CommRingCat.ofHom (φ₀.comp α)).op =
        Scheme.Spec.map (CommRingCat.ofHom (RingHom.id k)).op := by
      calc Scheme.Spec.map (CommRingCat.ofHom (φ₀.comp α)).op
          = Scheme.Spec.map (CommRingCat.ofHom φ₀).op ≫ Scheme.Spec.map (CommRingCat.ofHom α).op := by
            rw [← Scheme.Spec.map_comp, ← op_comp, ← CommRingCat.ofHom_comp]
        _ = Scheme.Spec.map (CommRingCat.ofHom φ₀).op ≫ (j ≫ s) := by rw [← hjs_eq]
        _ = (Scheme.Spec.map (CommRingCat.ofHom φ₀).op ≫ j) ≫ s := by simp only [Category.assoc]
        _ = f₀.1 ≫ s := by rw [hg₀_eq]
        _ = Scheme.Spec.map (CommRingCat.ofHom (algebraMap k k)).op := f₀.2
        _ = Scheme.Spec.map (CommRingCat.ofHom (RingHom.id k)).op := rfl
    have h2 : (CommRingCat.ofHom (φ₀.comp α)).op = (CommRingCat.ofHom (RingHom.id k)).op :=
      Scheme.Spec.map_injective h1
    exact congrArg CommRingCat.Hom.hom (op_injective h2)
  refine not_exists_surj_to_seq_of_not_finite hinf fun y hy_aug => ?_
  let fM : ℕ → (kSchemeFunctor k X s).obj R₁ := fun m => (iso.inv.app R₁) (y m)
  have hfM_aug : ∀ m, (kSchemeFunctor k X s).map aug1 (fM m) = f₀ := by
    intro m
    have hnat := congrArg (fun f => f (y m)) (iso.inv.naturality aug1)
    change ((kSchemeFunctor k X s).map aug1) ((iso.inv.app R₁) (y m)) = (iso.inv.app R₀) (0 : TensorProduct k V k)
    have hnat' : (iso.inv.app R₀) (((tensorFunctor k V).map aug1) (y m)) =
        ((kSchemeFunctor k X s).map aug1) ((iso.inv.app R₁) (y m)) := hnat
    rw [← hnat']
    congr 1
    exact hy_aug m
  have hliftM : ∀ m, ∃ φ : A →+* DualAlg k k,
      Scheme.Spec.map (CommRingCat.ofHom φ).op ≫ j = (fM m).1 ∧
      (DualAlg.aug k k).toRingHom.comp φ = φ₀ ∧
      φ.comp α = algebraMap k (DualAlg k k) := by
    intro m
    have hrange : Set.range (fM m).1 ⊆ Set.range j := by
      rintro _ ⟨p, rfl⟩
      let q : PrimeSpectrum (DualAlg k k) :=
        (Scheme.Spec.map (CommRingCat.ofHom (DualAlg.aug k k).toRingHom).op) p₀
      have hpq : p = q := (DualAlg.primeSpectrum_subsingleton k k).elim p q
      rw [hpq]
      have hcomp : Scheme.Spec.map (CommRingCat.ofHom (DualAlg.aug k k).toRingHom).op ≫ (fM m).1 = f₀.1 :=
        congrArg Subtype.val (hfM_aug m)
      have heval : (fM m).1 q = f₀.1 p₀ := by
        change (Scheme.Spec.map (CommRingCat.ofHom (DualAlg.aug k k).toRingHom).op ≫ (fM m).1) p₀ = f₀.1 p₀
        rw [hcomp]
      rw [heval]
      exact hx₀_range
    let gm : Scheme.Spec.obj (op (CommRingCat.of (DualAlg k k))) ⟶ Scheme.Spec.obj (op A) :=
      IsOpenImmersion.lift j (fM m).1 hrange
    let φ : A →+* DualAlg k k := (Spec.preimage gm).hom
    have hgm_eq : Scheme.Spec.map (CommRingCat.ofHom φ).op ≫ j = (fM m).1 := by
      have hpre : Scheme.Spec.map (CommRingCat.ofHom φ).op = gm := by
        exact Spec.map_preimage gm
      rw [hpre]
      exact IsOpenImmersion.lift_fac j (fM m).1 hrange
    have haug_eq : (DualAlg.aug k k).toRingHom.comp φ = φ₀ := by
      have h1 : Scheme.Spec.map (CommRingCat.ofHom ((DualAlg.aug k k).toRingHom.comp φ)).op ≫ j =
          Scheme.Spec.map (CommRingCat.ofHom φ₀).op ≫ j := by
        rw [CommRingCat.ofHom_comp, op_comp, Scheme.Spec.map_comp, Category.assoc, hgm_eq, hg₀_eq]
        exact congrArg Subtype.val (hfM_aug m)
      have h2 : Scheme.Spec.map (CommRingCat.ofHom ((DualAlg.aug k k).toRingHom.comp φ)).op =
          Scheme.Spec.map (CommRingCat.ofHom φ₀).op := (cancel_mono j).mp h1
      exact congrArg CommRingCat.Hom.hom (op_injective (Scheme.Spec.map_injective h2))
    have hα_eq : φ.comp α = algebraMap k (DualAlg k k) := by
      have h1 : Scheme.Spec.map (CommRingCat.ofHom (φ.comp α)).op =
          Scheme.Spec.map (CommRingCat.ofHom (algebraMap k (DualAlg k k))).op := by
        calc Scheme.Spec.map (CommRingCat.ofHom (φ.comp α)).op
            = Scheme.Spec.map (CommRingCat.ofHom φ).op ≫ Scheme.Spec.map (CommRingCat.ofHom α).op := by
              rw [← Scheme.Spec.map_comp, ← op_comp, ← CommRingCat.ofHom_comp]
          _ = Scheme.Spec.map (CommRingCat.ofHom φ).op ≫ (j ≫ s) := by rw [← hjs_eq]
          _ = (Scheme.Spec.map (CommRingCat.ofHom φ).op ≫ j) ≫ s := by simp only [Category.assoc]
          _ = (fM m).1 ≫ s := by rw [hgm_eq]
          _ = Scheme.Spec.map (CommRingCat.ofHom (algebraMap k (DualAlg k k))).op := (fM m).2
      exact congrArg CommRingCat.Hom.hom (op_injective (Scheme.Spec.map_injective h1))
    exact ⟨φ, hgm_eq, haug_eq, hα_eq⟩
  choose φM hφM_eq hφM_aug hφM_α using hliftM
  let Φ : A →+* DualAlg k (ℕ → k) := DualAlg.glueHom φ₀ φM hφM_aug
  have hΦ_α : Φ.comp α = algebraMap k (DualAlg k (ℕ → k)) :=
    DualAlg.glueHom_comp_eq_algebraMap φ₀ φM hφM_aug α hφ₀_α hφM_α
  have hΦ_proj : ∀ m, (DualAlg.proj k m).toRingHom.comp Φ = φM m :=
    DualAlg.proj_comp_glueHom φ₀ φM hφM_aug
  let F_inf : (kSchemeFunctor k X s).obj Rinf :=
    ⟨Scheme.Spec.map (CommRingCat.ofHom Φ).op ≫ j, by
      rw [Category.assoc, hjs_eq, ← Scheme.Spec.map_comp, ← op_comp, ← CommRingCat.ofHom_comp, hΦ_α]⟩
  have hF_proj : ∀ m, (kSchemeFunctor k X s).map (projM m) F_inf = fM m := by
    intro m
    apply Subtype.ext
    change Scheme.Spec.map (CommRingCat.ofHom (DualAlg.proj k m).toRingHom).op ≫
      (Scheme.Spec.map (CommRingCat.ofHom Φ).op ≫ j) = (fM m).1
    rw [← Category.assoc, ← Scheme.Spec.map_comp, ← op_comp, ← CommRingCat.ofHom_comp]
    have hEq : CommRingCat.ofHom ((DualAlg.proj k m).toRingHom.comp Φ) =
        CommRingCat.ofHom (φM m) := by
      rw [hΦ_proj m]
    rw [hEq]
    exact hφM_eq m
  refine ⟨(iso.hom.app Rinf) F_inf, fun m => ?_⟩
  have hnat : ((iso.hom.app R₁) (((kSchemeFunctor k X s).map (projM m)) F_inf)) =
      (((tensorFunctor k V).map (projM m)) ((iso.hom.app Rinf) F_inf)) :=
    congrArg (fun f => f F_inf) (iso.hom.naturality (projM m))
  change (((tensorFunctor k V).map (projM m)) ((iso.hom.app Rinf) F_inf)) = y m
  rw [← hnat, hF_proj m]
  exact congrArg (fun η => (η.app R₁) (y m)) iso.inv_hom_id
