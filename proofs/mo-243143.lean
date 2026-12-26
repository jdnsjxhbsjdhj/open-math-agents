import OMAStatements.S_mo_243143
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Disproof of MO 243143: Dynkin D and E preprojective algebras are never F(Delta)/T

We prove that for every field `K`, every simply laced Dynkin graph `G` of type `D_n` (`n >= 4`),
`E_6`, `E_7`, or `E_8`, and every orientation `(src, tgt)` of `G`, the finite-dimensional module
category `FGModuleCat (PreprojectiveAlgebra K src tgt)` cannot be realised as the quotient
category `F(Delta) / T` of standardly filtered modules modulo the characteristic tilting module
`T` over any finite-dimensional quasi-hereditary `K`-algebra `(A, I, <=)`:

1. (`exists_proj_divisionRing_end`) If `FGModuleCat B` (for a nontrivial ring `B`) is equivalent
   to `F(Delta) / T` over a finite-dimensional quasi-hereditary `K`-algebra `(A, I, <=)`, pick an
   element `i_0` maximal among `{i : I | Nabla(i) is not isomorphic to S(i)}` (nonempty since
   `B` is nontrivial). By `(QH1^op)` and Ringel's left `add(T)`-approximation sequence, `P(i_0)`
   stays nonzero and projective in `F(Delta) / T`, while maximality of `i_0` and
   `Ext^1(Delta(i_0), Nabla(j)) = 0` force `P(i_0) = Delta(i_0)`, whose endomorphism ring is a
   division ring. Hence `B` admits a nontrivial finitely generated projective module whose every
   nonzero `B`-linear endomorphism is bijective.
2. (`no_proj_divisionRing_end_preproj`) For any Dynkin orientation of `D_n` (`n >= 4`), `E_6`,
   `E_7`, or `E_8` over any field `K`, the augmentation ideal `J` of the preprojective algebra
   `B` is nilpotent (`J^N = 0` in all characteristics) and every vertex corner `e_v J e_v` is
   nonzero. Consequently every nontrivial projective `B`-module admits a nonzero nilpotent (hence
   non-bijective) `B`-linear endomorphism, contradicting (1).
-/

namespace Mo243143Disproof

open CategoryTheory OMA.S_mo_243143

/-! ### Part 1A: Filtration calculus -/

section Filtration

variable {A I : Type} [Ring A] {F : I → Type} [∀ i, AddCommGroup (F i)] [∀ i, Module A (F i)]

lemma isFilteredBy_of_subsingleton (s : Set I) (M : Type) [AddCommGroup M] [Module A M]
    [Subsingleton M] : IsFilteredBy A F s M :=
  ⟨0, fun _ => ⊥, rfl, Subsingleton.elim _ _, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩

lemma isFilteredBy_single {s : Set I} {i : I} (hi : i ∈ s) (M : Type) [AddCommGroup M]
    [Module A M] (e : M ≃ₗ[A] F i) : IsFilteredBy A F s M := by
  refine ⟨1, ![⊥, ⊤], rfl, rfl, fun t => ?_, fun t => ?_⟩
  · fin_cases t; exact bot_le
  · fin_cases t
    refine ⟨i, hi, ⟨?_⟩⟩
    have hbot : (⊥ : Submodule A M).submoduleOf ⊤ = ⊥ := by
      ext ⟨x, _⟩; simp [Submodule.submoduleOf]
    exact ((Submodule.quotEquivOfEqBot _ hbot).trans Submodule.topEquiv).trans e

lemma isFilteredBy_of_equiv {s : Set I} {M N : Type} [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] (e : M ≃ₗ[A] N) (h : IsFilteredBy A F s M) :
    IsFilteredBy A F s N := by
  rcases h with ⟨r, C, h0, hr, hmono, hstep⟩
  refine ⟨r, fun t => (C t).map e.toLinearMap, by simp [h0], by simp [hr],
    fun t => Submodule.map_mono (hmono t), fun t => ?_⟩
  rcases hstep t with ⟨i, hi, ⟨ei⟩⟩
  refine ⟨i, hi, ⟨?_⟩⟩
  let f : ↥(C t.succ) ≃ₗ[A] ↥((C t.succ).map e.toLinearMap) := e.submoduleMap (C t.succ)
  have hsub : ((C t.castSucc).submoduleOf (C t.succ)).map f.toLinearMap =
      ((C t.castSucc).map e.toLinearMap).submoduleOf ((C t.succ).map e.toLinearMap) := by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
      Submodule.coe_subtype, Subtype.exists]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, _, hx2, hfx⟩; exact ⟨x, hx2, congr_arg Subtype.val hfx⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hmono t hx, hx, rfl⟩
  exact (Submodule.Quotient.equiv _ _ f hsub).symm.trans ei

lemma isFilteredBy_mono {s₁ s₂ : Set I} (hs : s₁ ⊆ s₂) {M : Type} [AddCommGroup M] [Module A M]
    (h : IsFilteredBy A F s₁ M) : IsFilteredBy A F s₂ M := by
  rcases h with ⟨r, C, h0, hr, hmono, hstep⟩
  exact ⟨r, C, h0, hr, hmono, fun t => let ⟨i, hi, he⟩ := hstep t; ⟨i, hs hi, he⟩⟩

lemma isFilteredBy_congr {G : I → Type} [∀ i, AddCommGroup (G i)] [∀ i, Module A (G i)]
    {s : Set I} (he : ∀ i ∈ s, Nonempty (F i ≃ₗ[A] G i)) {M : Type} [AddCommGroup M] [Module A M]
    (h : IsFilteredBy A F s M) : IsFilteredBy A G s M := by
  rcases h with ⟨r, C, h0, hr, hmono, hstep⟩
  refine ⟨r, C, h0, hr, hmono, fun t => ?_⟩
  rcases hstep t with ⟨i, hi, ⟨ei⟩⟩
  rcases he i hi with ⟨eg⟩
  exact ⟨i, hi, ⟨ei.trans eg⟩⟩

lemma isFilteredBy_ext {s : Set I} {M : Type} [AddCommGroup M] [Module A M] (N : Submodule A M)
    (hN : IsFilteredBy A F s ↥N) (hQ : IsFilteredBy A F s (M ⧸ N)) : IsFilteredBy A F s M := by
  rcases hN with ⟨r₁, C₁, h10, h1r, h1m, h1s⟩
  rcases hQ with ⟨r₂, C₂, h20, h2r, h2m, h2s⟩
  let C : Fin (r₁ + r₂ + 1) → Submodule A M := fun k =>
    if h : k.1 ≤ r₁ then (C₁ ⟨k.1, Nat.lt_succ_of_le h⟩).map N.subtype
    else (C₂ ⟨k.1 - r₁, by omega⟩).comap N.mkQ
  have hC_glue : (C₁ (Fin.last r₁)).map N.subtype = (C₂ 0).comap N.mkQ := by
    rw [h1r, h20]; simp
  refine ⟨r₁ + r₂, C, by simp [C, h10], ?_, ?_, ?_⟩
  · by_cases hr2 : r₂ = 0
    · subst hr2; simp only [Nat.add_zero, Fin.last, C, le_refl, ↓reduceDIte]
      change (C₁ (Fin.last r₁)).map N.subtype = ⊤
      rw [hC_glue, show (0 : Fin 1) = Fin.last 0 from rfl, h2r, Submodule.comap_top]
    · have hnot : ¬ (r₁ + r₂ ≤ r₁) := by omega
      simp only [Fin.last, C, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      change (C₂ (Fin.last r₂)).comap N.mkQ = ⊤
      rw [h2r, Submodule.comap_top]
  · intro t
    by_cases ht : t.1 + 1 ≤ r₁
    · have ht0 : t.1 ≤ r₁ := by omega
      simp only [C, Fin.val_castSucc, Fin.val_succ, ht0, ht, ↓reduceDIte]
      exact Submodule.map_mono (h1m ⟨t.1, ht⟩)
    · by_cases ht0 : t.1 ≤ r₁
      · have hteq : t.1 = r₁ := by omega
        simp only [C, Fin.val_castSucc, Fin.val_succ, ht0, ht, ↓reduceDIte]
        rw [show (⟨t.1, Nat.lt_succ_of_le ht0⟩ : Fin (r₁ + 1)) = Fin.last r₁ from Fin.ext hteq,
          hC_glue, h20]
        exact Submodule.comap_mono bot_le
      · simp only [C, Fin.val_castSucc, Fin.val_succ, ht0, ht, ↓reduceDIte]
        rw [show (⟨t.1 + 1 - r₁, by omega⟩ : Fin (r₂ + 1)) =
            (⟨t.1 - r₁, by omega⟩ : Fin r₂).succ from Fin.ext (by simp; omega)]
        exact Submodule.comap_mono (h2m ⟨t.1 - r₁, by omega⟩)
  · intro t
    by_cases ht : t.1 + 1 ≤ r₁
    · have ht0 : t.1 ≤ r₁ := by omega
      let t₁ : Fin r₁ := ⟨t.1, ht⟩
      rcases h1s t₁ with ⟨i, hi, ⟨ei⟩⟩
      refine ⟨i, hi, ⟨?_⟩⟩
      have hcs : C t.castSucc = (C₁ t₁.castSucc).map N.subtype := by simp [C, ht0, t₁]
      have hsc : C t.succ = (C₁ t₁.succ).map N.subtype := by simp [C, ht, t₁]
      let f : ↥(C₁ t₁.succ) ≃ₗ[A] ↥(C t.succ) :=
        { toFun := fun x => ⟨x.1.1, by rw [hsc]; exact ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            have hy : y.1 ∈ (C₁ t₁.succ).map N.subtype := hsc ▸ y.2
            ⟨⟨y.1, by rcases hy with ⟨z, _, hzy⟩; exact hzy ▸ z.2⟩,
             by have hmem : ∀ (p : y.1 ∈ N), (⟨y.1, p⟩ : ↥N) ∈ C₁ t₁.succ := fun p => by
                  rcases hy with ⟨z, hz, hzy⟩
                  have he : (⟨y.1, p⟩ : ↥N) = z := Subtype.ext hzy.symm
                  rw [he]; exact hz
                exact hmem _⟩
          left_inv := fun x => by ext; rfl
          right_inv := fun y => by ext; rfl
          map_add' := fun _ _ => by ext; rfl
          map_smul' := fun _ _ => by ext; rfl }
      have hsub : ((C₁ t₁.castSucc).submoduleOf (C₁ t₁.succ)).map f.toLinearMap =
          (C t.castSucc).submoduleOf (C t.succ) := by
        ext ⟨x, hx⟩
        simp only [Submodule.mem_map, Submodule.submoduleOf, Submodule.mem_comap,
          Submodule.coe_subtype, f, LinearMap.coe_mk, AddHom.coe_mk, Subtype.ext_iff, hcs]
        constructor
        · rintro ⟨⟨⟨y, hyN⟩, _⟩, hy0, rfl⟩; exact ⟨⟨y, hyN⟩, hy0, rfl⟩
        · rintro ⟨⟨y, hyN⟩, hy0, rfl⟩; exact ⟨⟨⟨y, hyN⟩, h1m t₁ hy0⟩, hy0, rfl⟩
      exact (Submodule.Quotient.equiv _ _ f hsub).symm.trans ei
    · let t₂ : Fin r₂ := ⟨t.1 - r₁, by omega⟩
      rcases h2s t₂ with ⟨i, hi, ⟨ei⟩⟩
      refine ⟨i, hi, ⟨?_⟩⟩
      have hcs : C t.castSucc = (C₂ t₂.castSucc).comap N.mkQ := by
        by_cases ht0 : t.1 ≤ r₁
        · have hteq : t.1 = r₁ := by omega
          simp only [C, Fin.val_castSucc, ht0, ↓reduceDIte]
          rw [show (⟨t.1, Nat.lt_succ_of_le ht0⟩ : Fin (r₁ + 1)) = Fin.last r₁ from Fin.ext hteq,
            show t₂.castSucc = 0 from Fin.ext (by simp [t₂, hteq]), hC_glue]
        · simp [C, ht0, t₂]
      have hsc : C t.succ = (C₂ t₂.succ).comap N.mkQ := by
        simp only [C, Fin.val_succ, ht, ↓reduceDIte]
        exact congr_arg (fun j => (C₂ j).comap N.mkQ) (Fin.ext (by simp [t₂]; omega))
      let g0 : ↥(C t.succ) →ₗ[A] ↥(C₂ t₂.succ) :=
        { toFun := fun x => ⟨N.mkQ x.1, show x.1 ∈ (C₂ t₂.succ).comap N.mkQ from hsc ▸ x.2⟩
          map_add' := fun _ _ => by ext; simp
          map_smul' := fun _ _ => by ext; simp }
      let g := ((C₂ t₂.castSucc).submoduleOf (C₂ t₂.succ)).mkQ.comp g0
      have hgsurj : Function.Surjective g := by
        intro z
        obtain ⟨⟨q, hq⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective N q
        exact ⟨⟨m, by rw [hsc]; exact hq⟩, rfl⟩
      have hgker : LinearMap.ker g = (C t.castSucc).submoduleOf (C t.succ) := by
        ext ⟨m, hm⟩
        change Submodule.Quotient.mk (p := (C₂ t₂.castSucc).submoduleOf (C₂ t₂.succ))
          ⟨N.mkQ m, _⟩ = 0 ↔ m ∈ C t.castSucc
        rw [Submodule.Quotient.mk_eq_zero, hcs]; rfl
      exact (((Submodule.quotEquivOfEq _ _ hgker.symm).trans
        (g.quotKerEquivOfSurjective hgsurj)).trans ei)

lemma isFilteredBy_exact {s : Set I} {M₁ M M₂ : Type}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M] [Module A M] [AddCommGroup M₂] [Module A M₂]
    (f : M₁ →ₗ[A] M) (g : M →ₗ[A] M₂) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.ker g = LinearMap.range f)
    (h1 : IsFilteredBy A F s M₁) (h2 : IsFilteredBy A F s M₂) : IsFilteredBy A F s M :=
  isFilteredBy_ext (LinearMap.range f)
    (isFilteredBy_of_equiv (LinearEquiv.ofInjective f hf) h1)
    (isFilteredBy_of_equiv
      ((g.quotKerEquivOfSurjective hg).symm.trans
        (Submodule.quotEquivOfEq _ _ hfg)) h2)

lemma isFilteredBy_pi {s : Set I} {n : ℕ} {M : Type} [AddCommGroup M] [Module A M]
    (hM : IsFilteredBy A F s M) : IsFilteredBy A F s (Fin n → M) := by
  induction n with
  | zero => exact isFilteredBy_of_subsingleton s _
  | succ n ih =>
      let f : (Fin n → M) →ₗ[A] (Fin (n + 1) → M) :=
        { toFun := fun v => Fin.snoc v 0
          map_add' := fun _ _ => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp
          map_smul' := fun _ _ => by ext i; refine Fin.lastCases ?_ ?_ i <;> simp }
      let g : (Fin (n + 1) → M) →ₗ[A] M := LinearMap.proj (Fin.last n)
      refine isFilteredBy_exact f g
        (fun u v huv => funext fun i => by simpa [f] using congr_fun huv i.castSucc)
        (fun m => ⟨fun _ => m, rfl⟩) ?_ ih hM
      ext w
      simp only [LinearMap.mem_ker, LinearMap.mem_range, f, g, LinearMap.proj_apply,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun hw => ⟨Fin.init w, funext fun i =>
        Fin.lastCases (by simp [hw]) (fun j => by simp [Fin.init]) i⟩,
        by rintro ⟨u, rfl⟩; simp⟩

lemma isFilteredBy_induction {s : Set I}
    (P : ∀ (M : Type) [AddCommGroup M] [Module A M], Prop)
    (hzero : ∀ (M : Type) [AddCommGroup M] [Module A M] [Subsingleton M], P M)
    (hsingle : ∀ i ∈ s, ∀ (M : Type) [AddCommGroup M] [Module A M], Nonempty (M ≃ₗ[A] F i) → P M)
    (hext : ∀ (M : Type) [AddCommGroup M] [Module A M] (N : Submodule A M),
      P ↥N → P (M ⧸ N) → P M)
    (hequiv : ∀ (M N : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N],
      (M ≃ₗ[A] N) → P M → P N)
    {M : Type} [AddCommGroup M] [Module A M] (h : IsFilteredBy A F s M) : P M := by
  rcases h with ⟨r, C, h0, hr, hmono, hstep⟩
  have hsub : ∀ k : Fin (r + 1), P ↥(C k) := fun k =>
    Fin.induction
      (by have : Subsingleton ↥(C 0) := by rw [h0]; infer_instance
          exact hzero _)
      (fun t ih => by
        refine hext ↥(C t.succ) ((C t.castSucc).submoduleOf (C t.succ)) ?_ ?_
        · exact hequiv _ _
            { toFun := fun x => ⟨⟨x.1, hmono t x.2⟩, x.2⟩
              invFun := fun x => ⟨x.1.1, x.2⟩
              left_inv := fun _ => rfl, right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } ih
        · rcases hstep t with ⟨i, hi, hei⟩; exact hsingle i hi _ hei) k
  exact hequiv _ _ ((LinearEquiv.ofEq _ _ hr).trans Submodule.topEquiv) (hsub (Fin.last r))

lemma isFilteredBy_exists_surj {s : Set I} {M : Type} [AddCommGroup M] [Module A M] [Nontrivial M]
    (h : IsFilteredBy A F s M) :
    ∃ i ∈ s, ∃ q : M →ₗ[A] F i, Function.Surjective q ∧ Nontrivial (F i) :=
  isFilteredBy_induction
    (fun N _ _ => Nontrivial N →
      ∃ i ∈ s, ∃ q : N →ₗ[A] F i, Function.Surjective q ∧ Nontrivial (F i))
    (fun N _ _ _ _ => False.elim (not_subsingleton N inferInstance))
    (fun i hi N _ _ ⟨e⟩ _ => ⟨i, hi, e.toLinearMap, e.surjective, e.symm.toEquiv.nontrivial⟩)
    (fun N _ _ L ihL ihQ _ => by
      by_cases hL : L = ⊤
      · let eL : N ≃ₗ[A] ↥L := Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ hL.symm)
        rcases ihL eL.symm.toEquiv.nontrivial with ⟨i, hi, q, hq, hFi⟩
        exact ⟨i, hi, q.comp eL.toLinearMap, hq.comp eL.surjective, hFi⟩
      · rcases ihQ (Submodule.Quotient.nontrivial_iff.mpr hL) with ⟨i, hi, q, hq, hFi⟩
        exact ⟨i, hi, q.comp L.mkQ, hq.comp (Submodule.Quotient.mk_surjective L), hFi⟩)
    (fun _ _ _ _ _ _ e ih _ => by
      rcases ih e.toEquiv.nontrivial with ⟨i, hi, q, hq, hFi⟩
      exact ⟨i, hi, q.comp e.symm.toLinearMap, hq.comp e.symm.surjective, hFi⟩)
    h inferInstance

end Filtration

/-! ### Part 1B: Quasi-hereditary structure, `(QH1°)`, and Ringel approximation -/

section QH

variable (K : Type) [Field K] {A I : Type} [Ring A] [Algebra K A] [Module.Finite K A]
  [Fintype I] [PartialOrder I] (Q : QuasiHereditaryData A I)

abbrev withKMod (A : Type) [Ring A] [Algebra K A] (M : Type) [AddCommGroup M] [Module A M] :
    Module K M :=
  Module.compHom M (algebraMap K A)

def kSub {A : Type} [Ring A] [Algebra K A] (M : Type) [AddCommGroup M] [Module A M]
    (L : Submodule A M) : @Submodule K M _ _ (withKMod K A M) :=
  letI : Module K M := withKMod K A M
  { carrier := L
    add_mem' := L.add_mem'
    zero_mem' := L.zero_mem'
    smul_mem' := fun c _ hx => L.smul_mem (algebraMap K A c) hx }

noncomputable def kRank (A : Type) [Ring A] [Algebra K A] (M : Type) [AddCommGroup M]
    [Module A M] : ℕ :=
  @Module.finrank K M _ _ (withKMod K A M)

lemma kRank_finite {A : Type} [Ring A] [Algebra K A] [Module.Finite K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    @Module.Finite K M _ _ (withKMod K A M) := by
  let _ : Module K M := withKMod K A M
  have : IsScalarTower K A M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.Finite.trans A M

lemma finite_sub {A : Type} [Ring A] [Algebra K A] [Module.Finite K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (L : Submodule A M) : Module.Finite A ↥L := by
  let _ : Module K M := withKMod K A M
  have : Module.Finite K M := kRank_finite K (A := A) M
  let LK : Submodule K M := kSub K M L
  let _ : Module K ↥L := withKMod K A ↥L
  have : IsScalarTower K A ↥L := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : Module.Finite K ↥L := FiniteDimensional.of_injective
    ({ toFun := fun x => (⟨x.1, x.2⟩ : ↥LK), map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : ↥L →ₗ[K] ↥LK)
    (fun _ _ h => Subtype.ext (congr_arg Subtype.val h))
  exact Module.Finite.of_restrictScalars_finite K A ↥L

lemma kRank_add {A : Type} [Ring A] [Algebra K A] [Module.Finite K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (L : Submodule A M) : kRank K A (M ⧸ L) + kRank K A ↥L = kRank K A M := by
  let _ : Module K M := withKMod K A M
  have : Module.Finite K M := kRank_finite K (A := A) M
  exact Submodule.finrank_quotient_add_finrank (kSub K M L)

lemma kRank_pos {A : Type} [Ring A] [Algebra K A] [Module.Finite K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] [Nontrivial M] :
    0 < kRank K A M := by
  let _ : Module K M := withKMod K A M
  have : Module.Finite K M := kRank_finite K (A := A) M
  exact Module.finrank_pos

lemma kRank_sub_lt {A : Type} [Ring A] [Algebra K A] [Module.Finite K A]
    {M : Type} [AddCommGroup M] [Module A M] [Module.Finite A M]
    {L₁ L₂ : Submodule A M} (h : L₁ < L₂) : kRank K A ↥L₁ < kRank K A ↥L₂ := by
  let _ : Module K M := withKMod K A M
  have : Module.Finite K M := kRank_finite K (A := A) M
  exact Submodule.finrank_lt_finrank_of_lt (show kSub K M L₁ < kSub K M L₂ from h)

abbrev mkHomK {A : Type} [Ring A] [Algebra K A]
    (X Y : Type) [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y] :
    Module K (X →ₗ[A] Y) where
  smul c f :=
    { toFun := fun x => algebraMap K A c • f x
      map_add' := fun _ _ => by simp [smul_add]
      map_smul' := fun r x => by
        rw [f.map_smul, RingHom.id_apply, ← mul_smul, ← mul_smul, Algebra.commutes] }
  one_smul f := by ext x; change algebraMap K A 1 • f x = f x; simp
  mul_smul c₁ c₂ f := by
    ext x; change algebraMap K A (c₁ * c₂) • f x = algebraMap K A c₁ • (algebraMap K A c₂ • f x)
    rw [map_mul, mul_smul]
  smul_zero c := by ext x; change algebraMap K A c • (0 : Y) = 0; simp
  smul_add c f g := by
    ext x; change algebraMap K A c • (f x + g x) = algebraMap K A c • f x + algebraMap K A c • g x
    rw [smul_add]
  add_smul c₁ c₂ f := by
    ext x; change algebraMap K A (c₁ + c₂) • f x = algebraMap K A c₁ • f x + algebraMap K A c₂ • f x
    rw [map_add, add_smul]
  zero_smul f := by ext x; change algebraMap K A 0 • f x = 0; simp

lemma homK_finite {A : Type} [Ring A] [Algebra K A] [Module.Finite K A]
    (X Y : Type) [AddCommGroup X] [Module A X] [Module.Finite A X]
    [AddCommGroup Y] [Module A Y] [Module.Finite A Y] :
    @Module.Finite K (X →ₗ[A] Y) _ _ (mkHomK K X Y) := by
  let _ : Module K X := withKMod K A X
  have : Module.Finite K X := kRank_finite K (A := A) X
  let _ : Module K Y := withKMod K A Y
  have : Module.Finite K Y := kRank_finite K (A := A) Y
  let _ : Module K (X →ₗ[A] Y) := mkHomK K X Y
  exact FiniteDimensional.of_injective
    ({ toFun := fun f =>
         { toFun := f, map_add' := f.map_add',
           map_smul' := fun c x => f.map_smul (algebraMap K A c) x }
       map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      (X →ₗ[A] Y) →ₗ[K] (X →ₗ[K] Y))
    (fun _ _ h => LinearMap.ext fun x => congr_arg (· x) h)

def mkFG (A : Type) [Ring A] (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    FGModuleCat.{0} A :=
  ⟨ModuleCat.of A M, by change Module.Finite A M; infer_instance⟩

lemma isSimple_of_equiv {A X Y : Type} [Ring A] [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] [IsSimpleModule A X] (e : X ≃ₗ[A] Y) :
    IsSimpleModule A Y :=
  IsSimpleModule.congr e.symm

lemma simple_nontrivial (i : I) : Nontrivial (Q.simple i : Type) := by
  have := Q.simple_isSimple i
  have hne : (⊤ : Submodule A (Q.simple i : Type)) ≠ ⊥ := top_ne_bot
  rcases (Submodule.ne_bot_iff _).mp hne with ⟨x, _, hx⟩
  exact ⟨x, 0, hx⟩

variable {K}

lemma simple_hom_eq_zero {i j : I} (hij : i ≠ j)
    (f : (Q.simple i : Type) →ₗ[A] (Q.simple j : Type)) : f = 0 := by
  have := Q.simple_isSimple i
  have := Q.simple_isSimple j
  by_contra hf
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    exact (eq_bot_or_eq_top (LinearMap.ker f)).resolve_right fun h => hf (LinearMap.ker_eq_top.mp h)
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    exact (eq_bot_or_eq_top (LinearMap.range f)).resolve_left fun h =>
      hf (LinearMap.range_eq_bot.mp h)
  exact hij (Q.simple_inj i j ⟨LinearEquiv.ofBijective f ⟨hinj, hsurj⟩⟩)

lemma isFilteredBy_simple_sub_quot {s : Set I} {M : Type} [AddCommGroup M] [Module A M]
    (hM : IsFilteredBy A (fun j => (Q.simple j : Type)) s M) (N : Submodule A M) :
    IsFilteredBy A (fun j => (Q.simple j : Type)) s ↥N ∧
      IsFilteredBy A (fun j => (Q.simple j : Type)) s (M ⧸ N) :=
  isFilteredBy_induction
    (fun X _ _ => ∀ L : Submodule A X,
      IsFilteredBy A (fun j => (Q.simple j : Type)) s ↥L ∧
        IsFilteredBy A (fun j => (Q.simple j : Type)) s (X ⧸ L))
    (fun _ _ _ _ _ => ⟨isFilteredBy_of_subsingleton s _, isFilteredBy_of_subsingleton s _⟩)
    (fun i hi X _ _ ⟨e⟩ L => by
      have := Q.simple_isSimple i
      have : IsSimpleModule A X := isSimple_of_equiv e.symm
      rcases eq_bot_or_eq_top L with rfl | rfl
      · exact ⟨isFilteredBy_of_subsingleton s _,
          isFilteredBy_single hi _ ((Submodule.quotEquivOfEqBot ⊥ rfl).trans e)⟩
      · have : Subsingleton (X ⧸ (⊤ : Submodule A X)) :=
          Submodule.Quotient.subsingleton_iff.mpr rfl
        exact ⟨isFilteredBy_single hi _ (Submodule.topEquiv.trans e),
          isFilteredBy_of_subsingleton s _⟩)
    (fun X _ _ N₀ ihK ihQ L => by
      refine ⟨?_, ?_⟩
      · let f : ↥(L.comap N₀.subtype) →ₗ[A] ↥L :=
          { toFun := fun x => ⟨x.1.1, x.2⟩, map_add' := fun _ _ => rfl,
            map_smul' := fun _ _ => rfl }
        let g : ↥L →ₗ[A] ↥(L.map N₀.mkQ) :=
          { toFun := fun x => ⟨N₀.mkQ x.1, Submodule.mem_map_of_mem x.2⟩
            map_add' := fun _ _ => by ext; simp
            map_smul' := fun _ _ => by ext; simp }
        refine isFilteredBy_exact f g
          (fun x₁ x₂ h => Subtype.ext (Subtype.ext (congr_arg (fun z : ↥L => z.1) h)))
          (fun ⟨_, hy⟩ => by rcases hy with ⟨x, hx, hxy⟩; exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩) ?_
          (ihK (L.comap N₀.subtype)).1 (ihQ (L.map N₀.mkQ)).1
        ext ⟨x, hx⟩
        simp only [LinearMap.mem_ker, LinearMap.mem_range, f, g, LinearMap.coe_mk, AddHom.coe_mk,
          Subtype.ext_iff]
        refine ⟨fun h0 => ⟨⟨⟨x, (Submodule.Quotient.mk_eq_zero _).mp h0⟩, hx⟩, rfl⟩, ?_⟩
        rintro ⟨⟨⟨y, hyK⟩, _⟩, hy⟩
        dsimp only at hy
        rw [← hy]; exact (Submodule.Quotient.mk_eq_zero N₀).mpr hyK
      · let f0 : ↥N₀ →ₗ[A] X ⧸ L := L.mkQ.comp N₀.subtype
        have hf0ker : LinearMap.ker f0 = L.comap N₀.subtype := by ext ⟨x, _⟩; simp [f0]
        let f : (↥N₀ ⧸ L.comap N₀.subtype) →ₗ[A] X ⧸ L :=
          (L.comap N₀.subtype).liftQ f0 (le_of_eq hf0ker.symm)
        have hfinj : Function.Injective f := by
          rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hf0ker, Submodule.mkQ_map_self]
        let g : (X ⧸ L) →ₗ[A] (X ⧸ N₀) ⧸ L.map N₀.mkQ :=
          L.liftQ ((L.map N₀.mkQ).mkQ.comp N₀.mkQ) fun x hx =>
            (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_map_of_mem hx)
        have hgsurj : Function.Surjective g := fun z => by
          obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          exact ⟨L.mkQ x, rfl⟩
        refine isFilteredBy_exact f g hfinj hgsurj ?_
          (ihK (L.comap N₀.subtype)).2 (ihQ (L.map N₀.mkQ)).2
        ext z; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L z
        refine ⟨fun hz => ?_, fun hz => ?_⟩
        · have hm : N₀.mkQ x ∈ L.map N₀.mkQ := (Submodule.Quotient.mk_eq_zero _).mp hz
          rcases hm with ⟨l, hl, hlk⟩
          have hxK : x - l ∈ N₀ := by
            rw [← N₀.ker_mkQ, LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hlk.symm
          refine ⟨(L.comap N₀.subtype).mkQ ⟨x - l, hxK⟩, ?_⟩
          change L.mkQ (x - l) = L.mkQ x
          rw [map_sub, show L.mkQ l = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hl, sub_zero]
        · rcases hz with ⟨w, hw⟩
          obtain ⟨⟨k, hk⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
          have hxk : x - k ∈ L := by
            rw [← L.ker_mkQ, LinearMap.mem_ker, map_sub, sub_eq_zero]; exact hw.symm
          exact (Submodule.Quotient.mk_eq_zero (L.map N₀.mkQ)).mpr ⟨x - k, hxk, by
            rw [map_sub, show N₀.mkQ k = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hk,
              sub_zero]⟩)
    (fun _ _ _ _ _ _ e ih L => by
      rcases ih (L.comap e.toLinearMap) with ⟨h1, h2⟩
      refine ⟨isFilteredBy_of_equiv
        { toFun := fun x => ⟨e x.1, x.2⟩
          invFun := fun y => ⟨e.symm y.1, by simp [y.2]⟩
          left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
          map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp } h1,
        isFilteredBy_of_equiv (Submodule.Quotient.equiv _ _ e (by
          ext y; simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
          exact ⟨fun ⟨_, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨e.symm y, by simp [hy], by simp⟩⟩)) h2⟩)
    hM N

lemma isFilteredBy_simple_univ (K : Type) [Field K] [Algebra K A] [Module.Finite K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    IsFilteredBy A (fun j => (Q.simple j : Type)) Set.univ M := by
  suffices ∀ (n : ℕ) (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X],
      kRank K A X = n → IsFilteredBy A (fun j => (Q.simple j : Type)) Set.univ X from
    this (kRank K A M) M rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro X _ _ _ hn
      by_cases hsub : Subsingleton X
      · exact isFilteredBy_of_subsingleton _ X
      · rw [not_subsingleton_iff_nontrivial] at hsub
        classical
        have hex : ∃ d : ℕ, ∃ L : Submodule A X, L ≠ ⊥ ∧ kRank K A ↥L = d :=
          ⟨kRank K A ↥(⊤ : Submodule A X), ⊤, top_ne_bot, rfl⟩
        obtain ⟨L, hL0, hLd⟩ := Nat.find_spec hex
        have : Module.Finite A ↥L := finite_sub K (A := A) X L
        have : Nontrivial ↥L := by
          rcases (Submodule.ne_bot_iff L).mp hL0 with ⟨x, hx, hx0⟩
          exact ⟨⟨x, hx⟩, 0, fun h => hx0 (congr_arg Subtype.val h)⟩
        have hLsimp_fn : ∀ N : Submodule A ↥L, N = ⊥ ∨ N = ⊤ := fun N => by
          by_cases hN0 : N = ⊥
          · exact Or.inl hN0
          · right; by_contra hNtop
            let N' : Submodule A X := N.map L.subtype
            have hN'0 : N' ≠ ⊥ := by
              rcases (Submodule.ne_bot_iff N).mp hN0 with ⟨⟨x, hx⟩, hxN, hx0⟩
              exact (Submodule.ne_bot_iff N').mpr ⟨x, ⟨⟨x, hx⟩, hxN, rfl⟩,
                fun h => hx0 (Subtype.ext h)⟩
            have hN'lt : N' < L := lt_of_le_of_ne (by rintro _ ⟨⟨x, hx⟩, _, rfl⟩; exact hx)
              fun h => hNtop (eq_top_iff.mpr fun ⟨x, hx⟩ _ => by
                rcases (show x ∈ N' from h ▸ hx) with ⟨⟨_, _⟩, hyN, hyx⟩
                cases hyx; exact hyN)
            have hlt := kRank_sub_lt K hN'lt
            rw [hLd] at hlt
            exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (Nat.find_min' hex ⟨N', hN'0, rfl⟩))
        have hLsimp : IsSimpleModule A ↥L :=
          { toNontrivial := ⟨⟨⊥, ⊤, bot_ne_top⟩⟩, eq_bot_or_eq_top := hLsimp_fn }
        rcases Q.simple_complete (mkFG A ↥L) hLsimp with ⟨i, ⟨ei⟩⟩
        have hadd := kRank_add K X L
        have hpos := kRank_pos K (A := A) ↥L
        exact isFilteredBy_ext L (isFilteredBy_single (Set.mem_univ i) ↥L ei)
          (ih (kRank K A (X ⧸ L)) (by omega) (X ⧸ L) rfl)

lemma mem_of_simple_filtered {s : Set I} {i : I}
    (h : IsFilteredBy A (fun j => (Q.simple j : Type)) s (Q.simple i)) : i ∈ s := by
  have := simple_nontrivial Q i
  rcases isFilteredBy_exists_surj h with ⟨j, hj, q, hq, _⟩
  by_contra hij
  have h0 := simple_hom_eq_zero Q (fun e : i = j => hij (e ▸ hj)) q
  have := simple_nontrivial Q j; rcases exists_ne (0 : (Q.simple j : Type)) with ⟨y, hy⟩
  rcases hq y with ⟨x, hx⟩
  rw [h0, LinearMap.zero_apply] at hx; exact hy hx.symm

lemma hom_to_simple_eq_zero {s : Set I} {i : I} (hi : i ∉ s) {M : Type} [AddCommGroup M]
    [Module A M] (hM : IsFilteredBy A (fun j => (Q.simple j : Type)) s M)
    (f : M →ₗ[A] (Q.simple i : Type)) : f = 0 := by
  have := Q.simple_isSimple i
  by_contra hf
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    exact (eq_bot_or_eq_top (LinearMap.range f)).resolve_left fun h =>
      hf (LinearMap.range_eq_bot.mp h)
  exact hi (mem_of_simple_filtered Q (isFilteredBy_of_equiv (f.quotKerEquivOfSurjective hsurj)
    (isFilteredBy_simple_sub_quot Q hM (LinearMap.ker f)).2))

lemma hom_from_simple_eq_zero {s : Set I} {i : I} (hi : i ∉ s) {M : Type} [AddCommGroup M]
    [Module A M] (hM : IsFilteredBy A (fun j => (Q.simple j : Type)) s M)
    (f : (Q.simple i : Type) →ₗ[A] M) : f = 0 := by
  have := Q.simple_isSimple i
  by_contra hf
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    exact (eq_bot_or_eq_top (LinearMap.ker f)).resolve_right fun h =>
      hf (LinearMap.ker_eq_top.mp h)
  exact hi (mem_of_simple_filtered Q (isFilteredBy_of_equiv (LinearEquiv.ofInjective f hinj).symm
    (isFilteredBy_simple_sub_quot Q hM (LinearMap.range f)).1))

/-- Set of composition-factor indices of `M`. -/
def compSupp {M : Type} [AddCommGroup M] [Module A M]
    (_ : IsFilteredBy A (fun j => (Q.simple j : Type)) Set.univ M) :
    Set I :=
  {i : I | ∃ L₁ L₂ : Submodule A M, L₁ ≤ L₂ ∧
    Nonempty ((↥L₂ ⧸ L₁.submoduleOf L₂) ≃ₗ[A] (Q.simple i : Type))}

lemma isFilteredBy_compSupp {M : Type} [AddCommGroup M] [Module A M]
    (hM : IsFilteredBy A (fun j => (Q.simple j : Type)) Set.univ M) :
    IsFilteredBy A (fun j => (Q.simple j : Type)) (compSupp Q hM) M := by
  rcases hM with ⟨r, C, h0, hr, hmono, hstep⟩
  exact ⟨r, C, h0, hr, hmono, fun t =>
    let ⟨i, _, hei⟩ := hstep t; ⟨i, ⟨C t.castSucc, C t.succ, hmono t, hei⟩, hei⟩⟩

lemma range_injMap_le (i : I) {N : Submodule A (Q.injHull i)} (hN : N ≠ ⊥) :
    LinearMap.range (Q.injMap i).hom.hom ≤ N := by
  have := Q.simple_isSimple i
  have hne := Q.injMap_essential i N hN
  let e := LinearEquiv.ofInjective _ (Q.injMap_inj i)
  have : IsSimpleModule A ↥(LinearMap.range (Q.injMap i).hom.hom) := isSimple_of_equiv e
  let L := N.comap (LinearMap.range (Q.injMap i).hom.hom).subtype
  rcases eq_bot_or_eq_top L with hL | hL
  · exfalso; apply hne; ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    exact ⟨fun ⟨hxN, hxR⟩ => by
      have : (⟨x, hxR⟩ : ↥(LinearMap.range (Q.injMap i).hom.hom)) ∈ (⊥ : Submodule A _) :=
        hL ▸ hxN
      simpa using this, fun h => by simp [h]⟩
  · intro x hx
    exact show (⟨x, hx⟩ : ↥(LinearMap.range (Q.injMap i).hom.hom)) ∈ L from hL ▸ trivial

lemma le_ker_projMap_of_ne_top (i : I) {N : Submodule A (Q.projCover i)} (hN : N ≠ ⊤) :
    N ≤ LinearMap.ker (Q.projMap i).hom.hom := by
  have := Q.simple_isSimple i
  by_contra hnot
  have hne : LinearMap.range ((Q.projMap i).hom.hom.comp N.subtype) ≠ ⊥ := fun h =>
    hnot fun x hx => show (Q.projMap i).hom.hom x = 0 from
      congr_arg (· ⟨x, hx⟩) (LinearMap.range_eq_bot.mp h)
  have htop : LinearMap.range ((Q.projMap i).hom.hom.comp N.subtype) = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left hne
  refine hN (Q.projMap_superfluous i N (eq_top_iff.mpr fun p _ => ?_))
  obtain ⟨⟨n, hn⟩, hnp⟩ : ∃ x : ↥N, (Q.projMap i).hom.hom x.1 = (Q.projMap i).hom.hom p :=
    LinearMap.range_eq_top.mp htop ((Q.projMap i).hom.hom p)
  have hpk : p - n ∈ LinearMap.ker (Q.projMap i).hom.hom := by
    simp [LinearMap.mem_ker, map_sub, hnp]
  have : p = n + (p - n) := by abel
  rw [this]; exact Submodule.add_mem_sup hn hpk

lemma rejectSub_le_ker (i : I) :
    rejectSub Q.simple Q.projCover i ≤ LinearMap.ker (Q.projMap i).hom.hom :=
  sInf_le (isFilteredBy_single (F := fun j => (Q.simple j : Type)) (s := {j | j ≤ i})
    (show i ∈ {j | j ≤ i} from le_refl i) _
    ((Q.projMap i).hom.hom.quotKerEquivOfSurjective (Q.projMap_surj i)))

def stdTop (i : I) : stdMod Q.simple Q.projCover i →ₗ[A] (Q.simple i : Type) :=
  (rejectSub Q.simple Q.projCover i).liftQ (Q.projMap i).hom.hom (rejectSub_le_ker Q i)

lemma stdTop_surj (i : I) : Function.Surjective (stdTop Q i) := fun y =>
  let ⟨x, hx⟩ := Q.projMap_surj i y; ⟨Submodule.Quotient.mk x, hx⟩

lemma ker_stdTop (i : I) :
    LinearMap.ker (stdTop Q i) = stdRad Q.simple Q.projCover Q.projMap i := by
  ext z; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  simp only [LinearMap.mem_ker, stdTop, Submodule.liftQ_apply, stdRad, Submodule.mem_map]
  refine ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ => ?_⟩
  have hsub : y - x ∈ LinearMap.ker (Q.projMap i).hom.hom :=
    rejectSub_le_ker Q i ((Submodule.Quotient.eq _).mp hyx)
  have hadd := (LinearMap.ker (Q.projMap i).hom.hom).sub_mem hy hsub
  rwa [show y - (y - x) = x by abel] at hadd

lemma stdRad_unique_max (i : I) {N : Submodule A (stdMod Q.simple Q.projCover i)} (hN : N ≠ ⊤) :
    N ≤ stdRad Q.simple Q.projCover Q.projMap i := by
  rw [← ker_stdTop Q i]
  have hpre : N.comap (rejectSub Q.simple Q.projCover i).mkQ ≠ ⊤ := fun h =>
    hN (eq_top_iff.mpr fun z _ => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      have hx : x ∈ N.comap (rejectSub Q.simple Q.projCover i).mkQ := by rw [h]; trivial
      exact hx)
  have hle := le_ker_projMap_of_ne_top Q i hpre
  intro z hz; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z; exact hle hz

lemma stdMod_factors (i : I) :
    IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j ≤ i} (stdMod Q.simple Q.projCover i) :=
  isFilteredBy_ext (stdRad Q.simple Q.projCover Q.projMap i)
    (isFilteredBy_mono (fun _ (hj : _ < i) => le_of_lt hj) (Q.std_rad_factors i))
    (isFilteredBy_single (F := fun j => (Q.simple j : Type)) (s := {j | j ≤ i})
      (show i ∈ {j | j ≤ i} from le_refl i) _
      ((Submodule.quotEquivOfEq _ _ (ker_stdTop Q i).symm).trans
        ((stdTop Q i).quotKerEquivOfSurjective (stdTop_surj Q i))))

lemma projCover_inFDelta (i : I) : Q.inFDelta (Q.projCover i) :=
  isFilteredBy_ext (rejectSub Q.simple Q.projCover i)
    (isFilteredBy_mono (Set.subset_univ _) (Q.reject_filtered i))
    (isFilteredBy_single (Set.mem_univ i) _ (LinearEquiv.refl A _))

lemma stdMod_nontrivial (i : I) : Nontrivial (stdMod Q.simple Q.projCover i) := by
  have := simple_nontrivial Q i
  rcases exists_ne (0 : (Q.simple i : Type)) with ⟨y, hy⟩
  rcases stdTop_surj Q i y with ⟨x, rfl⟩
  exact ⟨x, 0, fun h => hy (by rw [h, map_zero])⟩

lemma stdMod_end_bijective (K : Type) [Field K] [Algebra K A] [Module.Finite K A] (i : I)
    {f : stdMod Q.simple Q.projCover i →ₗ[A] stdMod Q.simple Q.projCover i} (hf : f ≠ 0) :
    Function.Bijective f := by
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top]
    by_contra hne
    have hle := stdRad_unique_max Q i hne
    let f' : stdMod Q.simple Q.projCover i →ₗ[A] ↥(stdRad Q.simple Q.projCover Q.projMap i) :=
      { toFun := fun x => ⟨f x, hle ⟨x, rfl⟩⟩
        map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp }
    have hker : LinearMap.ker f' ≤ LinearMap.ker (stdTop Q i) := by
      rw [ker_stdTop]
      exact stdRad_unique_max Q i fun h => hf (LinearMap.ext fun x =>
        congr_arg Subtype.val (show f' x = 0 from LinearMap.mem_ker.mp (h ▸ trivial)))
    have hR := (isFilteredBy_simple_sub_quot Q (Q.std_rad_factors i) (LinearMap.range f')).1
    let g : ↥(LinearMap.range f') →ₗ[A] (Q.simple i : Type) :=
      ((LinearMap.ker f').liftQ (stdTop Q i) hker).comp f'.quotKerEquivRange.symm.toLinearMap
    have hg0 := hom_to_simple_eq_zero Q (s := {j | j < i}) (lt_irrefl i) hR g
    have := simple_nontrivial Q i
    rcases exists_ne (0 : (Q.simple i : Type)) with ⟨y, hy⟩
    rcases stdTop_surj Q i y with ⟨x, rfl⟩
    have : g ⟨f' x, ⟨x, rfl⟩⟩ = stdTop Q i x := by
      have he : f'.quotKerEquivRange.symm ⟨f' x, ⟨x, rfl⟩⟩ = (LinearMap.ker f').mkQ x :=
        f'.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
      simp [g, he]
    rw [hg0, LinearMap.zero_apply] at this; exact hy this.symm
  let _ : Module K (stdMod Q.simple Q.projCover i) := withKMod K A _
  have : Module.Finite K (stdMod Q.simple Q.projCover i) := kRank_finite K (A := A) _
  let fK : stdMod Q.simple Q.projCover i →ₗ[K] stdMod Q.simple Q.projCover i :=
    { toFun := f, map_add' := f.map_add',
      map_smul' := fun c x => f.map_smul (algebraMap K A c) x }
  have : FiniteDimensional K (stdMod Q.simple Q.projCover i) := kRank_finite K (A := A) _
  exact ⟨(LinearMap.injective_iff_surjective (f := fK)).mpr hsurj, hsurj⟩

lemma hom_std_to_filtered_eq_zero {s : Set I} {i : I} (hi : i ∉ s)
    {M : Type} [AddCommGroup M] [Module A M]
    (hM : IsFilteredBy A (fun j => (Q.simple j : Type)) s M)
    (f : stdMod Q.simple Q.projCover i →ₗ[A] M) : f = 0 := by
  by_contra hf
  have hker : LinearMap.ker f ≤ LinearMap.ker (stdTop Q i) := by
    rw [ker_stdTop]
    exact stdRad_unique_max Q i fun h => hf (LinearMap.ker_eq_top.mp h)
  have hR := (isFilteredBy_simple_sub_quot Q hM (LinearMap.range f)).1
  let g : ↥(LinearMap.range f) →ₗ[A] (Q.simple i : Type) :=
    ((LinearMap.ker f).liftQ (stdTop Q i) hker).comp f.quotKerEquivRange.symm.toLinearMap
  have hg0 := hom_to_simple_eq_zero Q hi hR g
  have := simple_nontrivial Q i
  rcases exists_ne (0 : (Q.simple i : Type)) with ⟨y, hy⟩
  rcases stdTop_surj Q i y with ⟨x, rfl⟩
  have : g ⟨f x, ⟨x, rfl⟩⟩ = stdTop Q i x := by
    have he : f.quotKerEquivRange.symm ⟨f x, ⟨x, rfl⟩⟩ = (LinearMap.ker f).mkQ x :=
      f.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
    simp [g, he]
  rw [hg0, LinearMap.zero_apply] at this; exact hy this.symm

lemma hom_filtered_std_eq_zero {t s : Set I} (hts : Disjoint t s)
    {X M : Type} [AddCommGroup X] [Module A X] [AddCommGroup M] [Module A M]
    (hX : IsFilteredBy A (stdMod Q.simple Q.projCover) t X)
    (hM : IsFilteredBy A (fun j => (Q.simple j : Type)) s M)
    (f : X →ₗ[A] M) : f = 0 := by
  revert f
  exact isFilteredBy_induction (fun Y _ _ => ∀ f : Y →ₗ[A] M, f = 0)
    (fun _ _ _ _ _ => Subsingleton.elim _ _)
    (fun i hi _ _ _ ⟨e⟩ f => by
      have h0 := hom_std_to_filtered_eq_zero Q (Set.disjoint_left.mp hts hi) hM
        (f.comp e.symm.toLinearMap)
      ext y; simpa using congr_arg (· (e y)) h0)
    (fun _ _ _ L ihL ihQ f => by
      have hL : L ≤ LinearMap.ker f := fun x hx =>
        show (f.comp L.subtype) ⟨x, hx⟩ = 0 by rw [ihL (f.comp L.subtype)]; rfl
      have hQ := ihQ (L.liftQ f hL)
      ext y; exact show L.liftQ f hL (L.mkQ y) = 0 by rw [hQ]; rfl)
    (fun _ _ _ _ _ _ e ih f => by
      have h0 := ih (f.comp e.toLinearMap)
      ext y; simpa using congr_arg (· (e.symm y)) h0) hX

lemma range_injMap_le_costdSub (i : I) :
    LinearMap.range (Q.injMap i).hom.hom ≤ costdSub Q.simple Q.injHull i :=
  le_sSup (isFilteredBy_single (F := fun j => (Q.simple j : Type)) (s := {j | j ≤ i})
    (show i ∈ {j | j ≤ i} from le_refl i) _
    (LinearEquiv.ofInjective _ (Q.injMap_inj i)).symm)

lemma costdMod_factors (K : Type) [Field K] [Algebra K A] [Module.Finite K A] (i : I) :
    IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j ≤ i} (costdMod Q.simple Q.injHull i) := by
  let Sset : Set (Submodule A (Q.injHull i)) :=
    {N | IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j ≤ i} ↥N}
  have hbot : (⊥ : Submodule A (Q.injHull i)) ∈ Sset := isFilteredBy_of_subsingleton _ _
  have hsup : ∀ {N₁ N₂}, N₁ ∈ Sset → N₂ ∈ Sset → N₁ ⊔ N₂ ∈ Sset := by
    intro N₁ N₂ h1 h2
    let f : ↥N₁ →ₗ[A] ↥(N₁ ⊔ N₂) :=
      { toFun := fun x => ⟨x.1, Submodule.mem_sup_left x.2⟩, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl }
    have h2Q := (isFilteredBy_simple_sub_quot Q h2 (N₁.comap N₂.subtype)).2
    let g0 : ↥N₂ →ₗ[A] ↥(N₁ ⊔ N₂) ⧸ LinearMap.range f :=
      (LinearMap.range f).mkQ.comp
        ({ toFun := fun x => ⟨x.1, Submodule.mem_sup_right x.2⟩, map_add' := fun _ _ => rfl,
           map_smul' := fun _ _ => rfl } : ↥N₂ →ₗ[A] ↥(N₁ ⊔ N₂))
    have hg0ker : LinearMap.ker g0 = N₁.comap N₂.subtype := by
      ext ⟨x, hx2⟩
      refine (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).trans ?_
      exact ⟨fun ⟨⟨_, hy⟩, hyx⟩ => (show _ = x from congr_arg Subtype.val hyx) ▸ hy,
        fun hx1 => ⟨⟨x, hx1⟩, rfl⟩⟩
    have hg0surj : Function.Surjective g0 := fun z => by
      obtain ⟨⟨_, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rcases Submodule.mem_sup.mp hw with ⟨x, hx, y, hy, rfl⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      have : (⟨x + y, hw⟩ : ↥(N₁ ⊔ N₂)) = f ⟨x, hx⟩ + ⟨y, Submodule.mem_sup_right hy⟩ := by ext; simp [f]
      change (LinearMap.range f).mkQ ⟨y, Submodule.mem_sup_right hy⟩ =
        (LinearMap.range f).mkQ ⟨x + y, hw⟩
      have hf0 : (LinearMap.range f).mkQ (f ⟨x, hx⟩) = 0 :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range f)).mpr ⟨⟨x, hx⟩, rfl⟩
      rw [this, map_add, hf0, zero_add]
    exact isFilteredBy_ext (LinearMap.range f)
      (isFilteredBy_of_equiv (LinearEquiv.ofInjective f fun x₁ x₂ h =>
        Subtype.ext (congr_arg (fun z : ↥(N₁ ⊔ N₂) => z.1) h)) h1)
      (isFilteredBy_of_equiv
        ((Submodule.quotEquivOfEq _ _ hg0ker.symm).trans
          (g0.quotKerEquivOfSurjective hg0surj)) h2Q)
  have hbdd : ∀ N : Submodule A (Q.injHull i), kRank K A ↥N ≤ kRank K A (Q.injHull i) := fun N => by
    have := kRank_add K (Q.injHull i) N; omega
  classical
  let vals := (Finset.range (kRank K A (Q.injHull i) + 1)).filter fun d =>
    ∃ N ∈ Sset, kRank K A ↥N = d
  have hne : vals.Nonempty := ⟨kRank K A ↥(⊥ : Submodule A (Q.injHull i)),
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd ⊥)), ⊥, hbot, rfl⟩⟩
  obtain ⟨N₀, hN₀, hN₀rk⟩ := (Finset.mem_filter.mp (Finset.max'_mem vals hne)).2
  have heq : costdSub Q.simple Q.injHull i = N₀ := by
    refine le_antisymm (sSup_le fun N hN => ?_) (le_sSup hN₀)
    have hle : kRank K A ↥(N₀ ⊔ N) ≤ kRank K A ↥N₀ := by
      rw [hN₀rk]; exact Finset.le_max' vals _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd _)), N₀ ⊔ N, hsup hN₀ hN, rfl⟩)
    by_contra hnot
    have hlt : N₀ < N₀ ⊔ N := lt_of_le_of_ne le_sup_left fun h =>
      hnot (le_sup_right.trans h.symm.le)
    exact not_lt_of_ge hle (kRank_sub_lt K hlt)
  exact isFilteredBy_of_equiv (LinearEquiv.ofEq _ _ heq.symm) hN₀

def costdSoc (i : I) : Submodule A (costdMod Q.simple Q.injHull i) :=
  (LinearMap.range (Q.injMap i).hom.hom).submoduleOf (costdSub Q.simple Q.injHull i)

noncomputable def costdSocEquiv (i : I) : (Q.simple i : Type) ≃ₗ[A] ↥(costdSoc Q i) where
  toFun s := ⟨⟨(Q.injMap i).hom.hom s, range_injMap_le_costdSub Q i ⟨s, rfl⟩⟩, ⟨s, rfl⟩⟩
  invFun x := (LinearEquiv.ofInjective _ (Q.injMap_inj i)).symm ⟨x.1.1, x.2⟩
  left_inv s := Q.injMap_inj i (congr_arg Subtype.val
    ((LinearEquiv.ofInjective _ (Q.injMap_inj i)).apply_symm_apply
      ⟨(Q.injMap i).hom.hom s, ⟨s, rfl⟩⟩))
  right_inv x := by
    apply Subtype.ext; apply Subtype.ext
    exact congr_arg (fun z : ↥(LinearMap.range (Q.injMap i).hom.hom) => z.1)
      ((LinearEquiv.ofInjective _ (Q.injMap_inj i)).apply_symm_apply ⟨x.1.1, x.2⟩)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

lemma costdSoc_le_of_ne_bot (i : I) {N : Submodule A (costdMod Q.simple Q.injHull i)}
    (hN : N ≠ ⊥) : costdSoc Q i ≤ N := by
  let N' : Submodule A (Q.injHull i) := N.map (costdSub Q.simple Q.injHull i).subtype
  have hN' : N' ≠ ⊥ := by
    rcases (Submodule.ne_bot_iff N).mp hN with ⟨⟨x, hx⟩, hxN, hx0⟩
    exact (Submodule.ne_bot_iff N').mpr ⟨x, ⟨⟨x, hx⟩, hxN, rfl⟩, fun h => hx0 (Subtype.ext h)⟩
  have hle := range_injMap_le Q i hN'
  intro ⟨x, hx⟩ hxs
  have hx' : x ∈ LinearMap.range (Q.injMap i).hom.hom := hxs
  rcases hle hx' with ⟨⟨_, _⟩, hyN, hyx⟩
  cases hyx; exact hyN

lemma costd_nontrivial (i : I) : Nontrivial (costdMod Q.simple Q.injHull i) := by
  have := simple_nontrivial Q i
  rcases exists_ne (0 : (Q.simple i : Type)) with ⟨s, hs⟩
  exact ⟨⟨(Q.injMap i).hom.hom s, range_injMap_le_costdSub Q i ⟨s, rfl⟩⟩, 0,
    fun h => hs (Q.injMap_inj i (by simpa using congr_arg Subtype.val h))⟩

lemma hom_to_costd_eq_zero {s : Set I} {i : I} (hi : i ∉ s)
    {X : Type} [AddCommGroup X] [Module A X]
    (hX : IsFilteredBy A (fun j => (Q.simple j : Type)) s X)
    (f : X →ₗ[A] costdMod Q.simple Q.injHull i) : f = 0 := by
  by_contra hf
  have hle := costdSoc_le_of_ne_bot Q i (fun h => hf (LinearMap.range_eq_bot.mp h))
  have hR := isFilteredBy_of_equiv (LinearMap.quotKerEquivRange f)
    (isFilteredBy_simple_sub_quot Q hX (LinearMap.ker f)).2
  let jmap : (Q.simple i : Type) →ₗ[A] ↥(LinearMap.range f) :=
    { toFun := fun s => ⟨(costdSocEquiv Q i s).1, hle (costdSocEquiv Q i s).2⟩
      map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp }
  have hj0 := hom_from_simple_eq_zero Q hi hR jmap
  have := simple_nontrivial Q i
  rcases exists_ne (0 : (Q.simple i : Type)) with ⟨s, hs⟩
  have hts := congr_arg (fun t => (t s).1.1) hj0
  exact hs (Q.injMap_inj i (by simpa [jmap, costdSocEquiv] using hts))

/-- `(QH1°)`: `∇(i) / soc(∇(i))` has all composition factors in `{j | j < i}`. -/
lemma costd_quot_factors (K : Type) [Field K] [Algebra K A] [Module.Finite K A] (i : I) :
    IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j < i}
      (costdMod Q.simple Q.injHull i ⧸ costdSoc Q i) := by
  let dP := fun (Y : Type) [AddCommGroup Y] [Module A Y] =>
    @Module.finrank K ((Q.projCover i : Type) →ₗ[A] Y) _ _ (mkHomK K (A := A) (Q.projCover i) Y)
  let dE := fun (X : Type) [AddCommGroup X] [Module A X] =>
    @Module.finrank K (X →ₗ[A] (Q.injHull i : Type)) _ _ (mkHomK K (A := A) X (Q.injHull i))
  have exact_rk : ∀ {U V W : Type} [AddCommGroup U] [Module K U] [Module.Finite K U]
      [AddCommGroup V] [Module K V] [Module.Finite K V]
      [AddCommGroup W] [Module K W] [Module.Finite K W]
      (f : U →ₗ[K] V) (g : V →ₗ[K] W),
      Function.Injective f → Function.Surjective g → LinearMap.ker g = LinearMap.range f →
      Module.finrank K V = Module.finrank K U + Module.finrank K W := by
    intro U V W _ _ _ _ _ _ _ _ _ f g hf hg hfg
    have h1 := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr hg, finrank_top, hfg,
      LinearMap.finrank_range_of_inj hf, add_comm] at h1
    exact h1.symm
  have hdP_add : ∀ (Y : Type) [AddCommGroup Y] [Module A Y] [Module.Finite A Y]
      (L : Submodule A Y), dP Y = dP ↥L + dP (Y ⧸ L) := by
    intro Y _ _ _ L
    have : Module.Finite A ↥L := finite_sub K (A := A) Y L
    let _ := mkHomK K (A := A) (Q.projCover i) ↥L
    let _ := mkHomK K (A := A) (Q.projCover i) Y
    let _ := mkHomK K (A := A) (Q.projCover i) (Y ⧸ L)
    have := homK_finite K (A := A) (Q.projCover i) ↥L
    have := homK_finite K (A := A) (Q.projCover i) Y
    have := homK_finite K (A := A) (Q.projCover i) (Y ⧸ L)
    have := Q.projCover_proj i
    exact exact_rk
      ({ toFun := fun f => L.subtype.comp f, map_add' := fun _ _ => by ext; rfl,
         map_smul' := fun _ _ => by ext; rfl } :
        ((Q.projCover i : Type) →ₗ[A] ↥L) →ₗ[K] ((Q.projCover i : Type) →ₗ[A] Y))
      ({ toFun := fun f => L.mkQ.comp f, map_add' := fun _ _ => by ext; rfl,
         map_smul' := fun c f => LinearMap.ext fun x => L.mkQ.map_smul (algebraMap K A c) (f x) } :
        ((Q.projCover i : Type) →ₗ[A] Y) →ₗ[K] ((Q.projCover i : Type) →ₗ[A] (Y ⧸ L)))
      (fun _ _ h => LinearMap.ext fun x => Subtype.ext (congr_arg (· x) h))
      (fun g => Module.projective_lifting_property L.mkQ g (Submodule.Quotient.mk_surjective L))
      (by ext f; simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
          refine ⟨fun h => ?_, by rintro ⟨_, rfl⟩; ext; simp⟩
          exact ⟨{ toFun := fun x => ⟨f x,
                     (Submodule.Quotient.mk_eq_zero L).mp (congr_arg (· x) h)⟩
                   map_add' := fun _ _ => by ext; simp
                   map_smul' := fun _ _ => by ext; simp }, rfl⟩)
  have hdE_add : ∀ (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X]
      (L : Submodule A X), dE X = dE (X ⧸ L) + dE ↥L := by
    intro X _ _ _ L
    have : Module.Finite A ↥L := finite_sub K (A := A) X L
    let _ := mkHomK K (A := A) (X ⧸ L) (Q.injHull i)
    let _ := mkHomK K (A := A) X (Q.injHull i)
    let _ := mkHomK K (A := A) ↥L (Q.injHull i)
    have := homK_finite K (A := A) (X ⧸ L) (Q.injHull i)
    have := homK_finite K (A := A) X (Q.injHull i)
    have := homK_finite K (A := A) ↥L (Q.injHull i)
    have := Q.injHull_inj i
    exact exact_rk
      ({ toFun := fun f => f.comp L.mkQ, map_add' := fun _ _ => by ext; rfl,
         map_smul' := fun _ _ => by ext; rfl } :
        ((X ⧸ L) →ₗ[A] (Q.injHull i : Type)) →ₗ[K] (X →ₗ[A] (Q.injHull i : Type)))
      ({ toFun := fun f => f.comp L.subtype, map_add' := fun _ _ => by ext; rfl,
         map_smul' := fun _ _ => by ext; rfl } :
        (X →ₗ[A] (Q.injHull i : Type)) →ₗ[K] (↥L →ₗ[A] (Q.injHull i : Type)))
      (fun _ _ h => LinearMap.ext fun z => by
        obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L z; exact congr_arg (· x) h)
      (fun g => (Module.Baer.of_injective (Q.injHull_inj i)).extension_property L.subtype Subtype.val_injective g)
      (by ext f; simp only [LinearMap.mem_ker, LinearMap.mem_range, LinearMap.coe_mk, AddHom.coe_mk]
          refine ⟨fun h => ⟨L.liftQ f fun x hx =>
              show f x = 0 from congr_arg (· ⟨x, hx⟩) h, rfl⟩, ?_⟩
          rintro ⟨g, rfl⟩; exact LinearMap.ext fun ⟨x, hx⟩ => by
            change g (Submodule.Quotient.mk x) = 0
            rw [(Submodule.Quotient.mk_eq_zero L).mpr hx, map_zero])
  let dS : ℕ := @Module.finrank K ((Q.simple i : Type) →ₗ[A] (Q.simple i : Type)) _ _ (mkHomK K (Q.simple i) (Q.simple i))
  have hdP_S : dP (Q.simple i) = dS := by
    let _ := mkHomK K (A := A) (Q.projCover i) (Q.simple i)
    let _ := mkHomK K (A := A) (Q.simple i) (Q.simple i)
    have hker_le : ∀ f : (Q.projCover i : Type) →ₗ[A] (Q.simple i : Type),
        LinearMap.ker (Q.projMap i).hom.hom ≤ LinearMap.ker f := fun f => by
      by_cases hf : LinearMap.ker f = ⊤
      · rw [hf]; exact le_top
      · intro x hx
        by_contra hfx
        have := Q.simple_isSimple i
        have hsub : LinearMap.range
            (f.comp (LinearMap.ker (Q.projMap i).hom.hom).subtype) = ⊤ :=
          (eq_bot_or_eq_top _).resolve_left fun hb =>
            hfx ((Submodule.eq_bot_iff _).mp hb (f x) ⟨⟨x, hx⟩, rfl⟩)
        have hsup : LinearMap.ker f ⊔ LinearMap.ker (Q.projMap i).hom.hom = ⊤ :=
          Submodule.eq_top_iff'.mpr fun p => by
            have hmem : f p ∈ LinearMap.range
                (f.comp (LinearMap.ker (Q.projMap i).hom.hom).subtype) :=
              hsub ▸ Submodule.mem_top
            rcases hmem with ⟨⟨y, hy⟩, hfy⟩
            have hpk : p - y ∈ LinearMap.ker f := by
              change f (p - y) = 0; rw [map_sub, sub_eq_zero]; exact hfy.symm
            rw [show p = (p - y) + y by abel]
            exact Submodule.add_mem_sup hpk hy
        exact hf (Q.projMap_superfluous i (LinearMap.ker f) hsup)
    let eQP := (Q.projMap i).hom.hom.quotKerEquivOfSurjective (Q.projMap_surj i)
    have heQP : ∀ x, eQP.symm ((Q.projMap i).hom.hom x) = Submodule.Quotient.mk x := fun x =>
      eQP.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
    exact (LinearEquiv.finrank_eq
      ({ toFun := fun g => g.comp (Q.projMap i).hom.hom
         invFun := fun f => ((LinearMap.ker (Q.projMap i).hom.hom).liftQ f (hker_le f)).comp
           eQP.symm.toLinearMap
         left_inv := fun g => LinearMap.ext fun y => by
           obtain ⟨x, rfl⟩ := Q.projMap_surj i y
           exact congr_arg ((LinearMap.ker (Q.projMap i).hom.hom).liftQ
             (g.comp (Q.projMap i).hom.hom) (hker_le _)) (heQP x)
         right_inv := fun f => LinearMap.ext fun x =>
           congr_arg ((LinearMap.ker (Q.projMap i).hom.hom).liftQ f (hker_le f)) (heQP x)
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        ((Q.simple i : Type) →ₗ[A] (Q.simple i : Type)) ≃ₗ[K]
          ((Q.projCover i : Type) →ₗ[A] (Q.simple i : Type)))).symm
  have hdE_S : dE (Q.simple i) = dS := by
    let _ := mkHomK K (A := A) (Q.simple i) (Q.injHull i)
    let _ := mkHomK K (A := A) (Q.simple i) (Q.simple i)
    have hland : ∀ f : (Q.simple i : Type) →ₗ[A] (Q.injHull i : Type),
        LinearMap.range f ≤ LinearMap.range (Q.injMap i).hom.hom := fun f => by
      by_cases hf : LinearMap.range f = ⊥
      · rw [hf]; exact bot_le
      · have hle := range_injMap_le Q i hf
        have := Q.simple_isSimple i
        have hinj : Function.Injective f := by
          rw [← LinearMap.ker_eq_bot]
          exact (eq_bot_or_eq_top (LinearMap.ker f)).resolve_right fun h =>
            hf (by rw [LinearMap.range_eq_bot, LinearMap.ker_eq_top.mp h])
        have : IsSimpleModule A ↥(LinearMap.range f) :=
          isSimple_of_equiv (LinearEquiv.ofInjective f hinj)
        let Ksub := (LinearMap.range (Q.injMap i).hom.hom).comap (LinearMap.range f).subtype
        have hKne : Ksub ≠ ⊥ := by
          have := simple_nontrivial Q i; rcases exists_ne (0 : (Q.simple i : Type)) with ⟨s, hs⟩
          exact (Submodule.ne_bot_iff Ksub).mpr ⟨⟨(Q.injMap i).hom.hom s, hle ⟨s, rfl⟩⟩, ⟨s, rfl⟩,
            fun h => hs (Q.injMap_inj i (by simpa using congr_arg Subtype.val h))⟩
        have hKtop := (eq_bot_or_eq_top Ksub).resolve_left hKne
        intro y hy; exact show (⟨y, hy⟩ : ↥(LinearMap.range f)) ∈ Ksub from hKtop ▸ trivial
    let eR := LinearEquiv.ofInjective (Q.injMap i).hom.hom (Q.injMap_inj i)
    exact (LinearEquiv.finrank_eq
      ({ toFun := fun g => (Q.injMap i).hom.hom.comp g
         invFun := fun f => eR.symm.toLinearMap.comp
           ({ toFun := fun x => ⟨f x, hland f ⟨x, rfl⟩⟩
              map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp } :
             (Q.simple i : Type) →ₗ[A] ↥(LinearMap.range (Q.injMap i).hom.hom))
         left_inv := fun g => LinearMap.ext fun x => Q.injMap_inj i
           (congr_arg Subtype.val (eR.apply_symm_apply ⟨(Q.injMap i).hom.hom (g x), ⟨g x, rfl⟩⟩))
         right_inv := fun f => LinearMap.ext fun x =>
           congr_arg Subtype.val (eR.apply_symm_apply ⟨f x, hland f ⟨x, rfl⟩⟩)
         map_add' := fun g₁ g₂ => LinearMap.ext fun x => map_add (Q.injMap i).hom.hom (g₁ x) (g₂ x)
         map_smul' := fun c g => LinearMap.ext fun x =>
           (Q.injMap i).hom.hom.map_smul (algebraMap K A c) (g x) } :
        ((Q.simple i : Type) →ₗ[A] (Q.simple i : Type)) ≃ₗ[K]
          ((Q.simple i : Type) →ₗ[A] (Q.injHull i : Type)))).symm
  have hdE_rad : dE ↥(stdRad Q.simple Q.projCover Q.projMap i) = 0 := by
    let _ := mkHomK K (A := A) ↥(stdRad Q.simple Q.projCover Q.projMap i) (Q.injHull i)
    have : Subsingleton (↥(stdRad Q.simple Q.projCover Q.projMap i) →ₗ[A] (Q.injHull i : Type)) :=
      ⟨fun f g => eq_of_sub_eq_zero <| by
        set h := f - g
        by_contra hh
        have hle := range_injMap_le Q i fun hr => hh (LinearMap.range_eq_bot.mp hr)
        have hR := isFilteredBy_of_equiv (LinearMap.quotKerEquivRange h)
          (isFilteredBy_simple_sub_quot Q (Q.std_rad_factors i) (LinearMap.ker h)).2
        let jmap : (Q.simple i : Type) →ₗ[A] ↥(LinearMap.range h) :=
          { toFun := fun s => ⟨(Q.injMap i).hom.hom s, hle ⟨s, rfl⟩⟩
            map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp }
        have hj0 := hom_from_simple_eq_zero Q (s := {j | j < i}) (lt_irrefl i) hR jmap
        have := simple_nontrivial Q i
        rcases exists_ne (0 : (Q.simple i : Type)) with ⟨s, hs⟩
        exact hs (Q.injMap_inj i (by simpa [jmap] using congr_arg (fun t => (t s).1) hj0))⟩
    exact Module.finrank_zero_of_subsingleton
  have hdE_std : dE (stdMod Q.simple Q.projCover i) = dS := by
    rw [hdE_add _ (stdRad Q.simple Q.projCover Q.projMap i), hdE_rad, add_zero, ← hdE_S]
    let eQ := (Submodule.quotEquivOfEq _ _ (ker_stdTop Q i).symm).trans
      ((stdTop Q i).quotKerEquivOfSurjective (stdTop_surj Q i))
    let _ := mkHomK K (A := A) (stdMod Q.simple Q.projCover i ⧸ stdRad Q.simple Q.projCover Q.projMap i)
      (Q.injHull i)
    let _ := mkHomK K (A := A) (Q.simple i) (Q.injHull i)
    exact LinearEquiv.finrank_eq
      ({ toFun := fun f => f.comp eQ.symm.toLinearMap, invFun := fun g => g.comp eQ.toLinearMap
         left_inv := fun f => LinearMap.ext fun x => congr_arg f (eQ.symm_apply_apply x)
         right_inv := fun g => LinearMap.ext fun x => congr_arg g (eQ.apply_symm_apply x)
         map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } : _ ≃ₗ[K] _)
  have hdP_costd : dP (costdMod Q.simple Q.injHull i) = dS := by
    rw [← hdE_std]
    let _ := mkHomK K (A := A) (Q.projCover i) (costdMod Q.simple Q.injHull i)
    let _ := mkHomK K (A := A) (stdMod Q.simple Q.projCover i) (Q.injHull i)
    have hvan : ∀ f : (Q.projCover i : Type) →ₗ[A] costdMod Q.simple Q.injHull i,
        rejectSub Q.simple Q.projCover i ≤ LinearMap.ker f := fun f x hx => by
      have h0 : f.comp (rejectSub Q.simple Q.projCover i).subtype = 0 :=
        hom_filtered_std_eq_zero Q (t := {j | i < j}) (s := {j | j ≤ i})
          (Set.disjoint_left.mpr fun _ (hj : i < _) (hji : _ ≤ i) => not_lt_of_ge hji hj)
          (Q.reject_filtered i) (costdMod_factors Q K i) _
      exact congr_arg (· ⟨x, hx⟩) h0
    have hland : ∀ g : stdMod Q.simple Q.projCover i →ₗ[A] (Q.injHull i : Type),
        LinearMap.range g ≤ costdSub Q.simple Q.injHull i := fun g =>
      le_sSup (isFilteredBy_of_equiv g.quotKerEquivRange
        (isFilteredBy_simple_sub_quot Q (stdMod_factors Q i) (LinearMap.ker g)).2)
    exact LinearEquiv.finrank_eq
      ({ toFun := fun f => (costdSub Q.simple Q.injHull i).subtype.comp
           ((rejectSub Q.simple Q.projCover i).liftQ f (hvan f))
         invFun := fun g =>
           ({ toFun := fun z => ⟨g z, hland g ⟨z, rfl⟩⟩, map_add' := fun _ _ => by ext; simp,
              map_smul' := fun _ _ => by ext; simp } :
             stdMod Q.simple Q.projCover i →ₗ[A] costdMod Q.simple Q.injHull i).comp
             (rejectSub Q.simple Q.projCover i).mkQ
         left_inv := fun _ => LinearMap.ext fun _ => rfl
         right_inv := fun _ => LinearMap.ext fun z => by
           obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl
         map_add' := fun _ _ => LinearMap.ext fun z => by
           obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl
         map_smul' := fun _ _ => LinearMap.ext fun z => by
           obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl } : _ ≃ₗ[K] _)
  have : Module.Finite A (costdMod Q.simple Q.injHull i) :=
    finite_sub K (A := A) (Q.injHull i) (costdSub Q.simple Q.injHull i)
  have hdP_soc : dP ↥(costdSoc Q i) = dS := by
    rw [← hdP_S]
    let eSoc := costdSocEquiv Q i
    let _ := mkHomK K (A := A) (Q.projCover i) ↥(costdSoc Q i)
    let _ := mkHomK K (A := A) (Q.projCover i) (Q.simple i)
    exact LinearEquiv.finrank_eq
      ({ toFun := fun f => eSoc.symm.toLinearMap.comp f
         invFun := fun g => eSoc.toLinearMap.comp g
         left_inv := fun f => LinearMap.ext fun x => eSoc.apply_symm_apply (f x)
         right_inv := fun g => LinearMap.ext fun x => eSoc.symm_apply_apply (g x)
         map_add' := fun f₁ f₂ => LinearMap.ext fun x => map_add eSoc.symm (f₁ x) (f₂ x)
         map_smul' := fun c f => LinearMap.ext fun x =>
           eSoc.symm.map_smul (algebraMap K A c) (f x) } : _ ≃ₗ[K] _)
  have hdP_quot : dP (costdMod Q.simple Q.injHull i ⧸ costdSoc Q i) = 0 := by
    have h := hdP_add (costdMod Q.simple Q.injHull i) (costdSoc Q i)
    rw [hdP_costd, hdP_soc] at h; omega
  rcases (isFilteredBy_simple_sub_quot Q (costdMod_factors Q K i) (costdSoc Q i)).2 with
    ⟨r, C, h0, hr, hmono, hstep⟩
  refine ⟨r, C, h0, hr, hmono, fun t => ?_⟩
  rcases hstep t with ⟨j, hj, ⟨ej⟩⟩
  refine ⟨j, lt_of_le_of_ne hj fun hji => ?_, ⟨ej⟩⟩
  subst hji
  have hdS_pos : 0 < dS := by
    let _ := mkHomK K (A := A) (Q.simple j) (Q.simple j)
    have := homK_finite K (A := A) (Q.simple j) (Q.simple j)
    have := Q.simple_isSimple j
    have hntE : Nontrivial ((Q.simple j : Type) →ₗ[A] (Q.simple j : Type)) :=
      ⟨LinearMap.id, 0, fun h => by
        have := simple_nontrivial Q j
        rcases exists_ne (0 : (Q.simple j : Type)) with ⟨s, hs⟩
        exact hs (congr_arg (· s) h)⟩
    exact (@Module.finrank_pos_iff K _ _ _ (mkHomK K (A := A) (Q.simple j) (Q.simple j)) _
      (homK_finite K (A := A) (Q.simple j) (Q.simple j))).mpr hntE
  have h1 := hdP_add (costdMod Q.simple Q.injHull j ⧸ costdSoc Q j) (C t.succ)
  have : Module.Finite A ↥(C t.succ) :=
    finite_sub K (A := A) (costdMod Q.simple Q.injHull j ⧸ costdSoc Q j) (C t.succ)
  have h2 := hdP_add ↥(C t.succ) ((C t.castSucc).submoduleOf (C t.succ))
  have h3 : dP (↥(C t.succ) ⧸ (C t.castSucc).submoduleOf (C t.succ)) = dS := by
    rw [← hdP_S]
    let _ := mkHomK K (A := A) (Q.projCover j) (↥(C t.succ) ⧸ (C t.castSucc).submoduleOf (C t.succ))
    let _ := mkHomK K (A := A) (Q.projCover j) (Q.simple j)
    exact LinearEquiv.finrank_eq
      ({ toFun := fun f => ej.toLinearMap.comp f, invFun := fun g => ej.symm.toLinearMap.comp g
         left_inv := fun f => LinearMap.ext fun x => ej.symm_apply_apply (f x)
         right_inv := fun g => LinearMap.ext fun x => ej.apply_symm_apply (g x)
         map_add' := fun f₁ f₂ => LinearMap.ext fun x => map_add ej (f₁ x) (f₂ x)
         map_smul' := fun c f => LinearMap.ext fun x =>
           ej.map_smul (algebraMap K A c) (f x) } : _ ≃ₗ[K] _)
  omega

/-- Every nonzero endomorphism of `∇(i)` is bijective (division ring `End_A(∇(i))`). -/
lemma costd_end_bijective (K : Type) [Field K] [Algebra K A] [Module.Finite K A] (i : I)
    {f : costdMod Q.simple Q.injHull i →ₗ[A] costdMod Q.simple Q.injHull i} (hf : f ≠ 0) :
    Function.Bijective f := by
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hne
    have hle := costdSoc_le_of_ne_bot Q i hne
    let g : (costdMod Q.simple Q.injHull i ⧸ costdSoc Q i) →ₗ[A] costdMod Q.simple Q.injHull i :=
      (costdSoc Q i).liftQ f hle
    have hg0 := hom_to_costd_eq_zero Q (s := {j | j < i}) (lt_irrefl i) (costd_quot_factors Q K i) g
    exact hf (LinearMap.ext fun x => show g ((costdSoc Q i).mkQ x) = 0 by rw [hg0]; rfl)
  have : Module.Finite A (costdMod Q.simple Q.injHull i) :=
    finite_sub K (A := A) (Q.injHull i) (costdSub Q.simple Q.injHull i)
  let _ : Module K (costdMod Q.simple Q.injHull i) := withKMod K A _
  have := kRank_finite K (A := A) (costdMod Q.simple Q.injHull i)
  let fK : costdMod Q.simple Q.injHull i →ₗ[K] costdMod Q.simple Q.injHull i :=
    { toFun := f, map_add' := f.map_add',
      map_smul' := fun c x => f.map_smul (algebraMap K A c) x }
  have : FiniteDimensional K (costdMod Q.simple Q.injHull i) :=
    kRank_finite K (A := A) (costdMod Q.simple Q.injHull i)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := fK)).mp hinj⟩

/-- Elementary `Ext¹_A(Δ(r), N) = 0` predicate: every map `U(r) → N` extends to `P(r) → N`. -/
def ExtVanishes (r : I) (N : Type) [AddCommGroup N] [Module A N] : Prop :=
  ∀ f : ↥(rejectSub Q.simple Q.projCover r) →ₗ[A] N,
    ∃ g : (Q.projCover r : Type) →ₗ[A] N, g.comp (rejectSub Q.simple Q.projCover r).subtype = f

/-- Orthogonality `Ext¹_A(Δ(r), ∇(i)) = 0` for all `r, i : I`. -/
lemma extVanishes_costd (K : Type) [Field K] [Algebra K A] [Module.Finite K A] (r i : I) :
    ExtVanishes Q r (costdMod Q.simple Q.injHull i) := by
  intro f
  by_cases hri : r < i
  · obtain ⟨g, hg⟩ := (Module.Baer.of_injective (Q.injHull_inj i)).extension_property
      (rejectSub Q.simple Q.projCover r).subtype Subtype.val_injective
      ((costdSub Q.simple Q.injHull i).subtype.comp f)
    -- Show `range g ≤ costdSub i`!
    have hland : LinearMap.range g ≤ costdSub Q.simple Q.injHull i := by
      let S := costdSub Q.simple Q.injHull i
      let gbar : stdMod Q.simple Q.projCover r →ₗ[A] (Q.injHull i ⧸ S) :=
        (rejectSub Q.simple Q.projCover r).liftQ (S.mkQ.comp g) fun u hu => by
          have : g u = (S.subtype.comp f) ⟨u, hu⟩ := congr_arg (· ⟨u, hu⟩) hg
          simp [this]
      let M : Submodule A (Q.injHull i) := (LinearMap.range gbar).comap S.mkQ
      have hS_le : S ≤ M := fun x hx => by simp [M, (Submodule.Quotient.mk_eq_zero _).mpr hx]
      have hRfilt : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j ≤ i}
          ↥(LinearMap.range gbar) :=
        isFilteredBy_mono (fun _ (hj : _ ≤ r) => le_trans hj (le_of_lt hri))
          (isFilteredBy_of_equiv gbar.quotKerEquivRange
            (isFilteredBy_simple_sub_quot Q (stdMod_factors Q r) (LinearMap.ker gbar)).2)
      let inc : ↥S →ₗ[A] ↥M :=
        { toFun := fun x => ⟨x.1, hS_le x.2⟩, map_add' := fun _ _ => rfl,
          map_smul' := fun _ _ => rfl }
      let prj : ↥M →ₗ[A] ↥(LinearMap.range gbar) :=
        { toFun := fun x => ⟨S.mkQ x.1, x.2⟩, map_add' := fun _ _ => by ext; simp,
          map_smul' := fun _ _ => by ext; simp }
      have hMfilt : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j ≤ i} ↥M :=
        isFilteredBy_exact inc prj (fun x₁ x₂ h => Subtype.ext (congr_arg (fun z : ↥M => z.1) h))
          (fun ⟨q, hq⟩ => by obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective S q; exact ⟨⟨x, hq⟩, rfl⟩)
          (by ext ⟨x, hx⟩
              simp only [LinearMap.mem_ker, LinearMap.mem_range, inc, prj, LinearMap.coe_mk,
                AddHom.coe_mk, Subtype.ext_iff]
              exact ⟨fun h => ⟨⟨x, (Submodule.Quotient.mk_eq_zero S).mp h⟩, rfl⟩,
                fun ⟨⟨_, hy⟩, e⟩ => e ▸ (Submodule.Quotient.mk_eq_zero S).mpr hy⟩)
          (costdMod_factors Q K i) hRfilt
      have hMle : M ≤ S := le_sSup hMfilt
      rintro _ ⟨x, rfl⟩
      exact hMle (show S.mkQ (g x) ∈ LinearMap.range gbar from
        ⟨(rejectSub Q.simple Q.projCover r).mkQ x, rfl⟩)
    refine ⟨{ toFun := fun x => ⟨g x, hland ⟨x, rfl⟩⟩, map_add' := fun _ _ => by ext; simp,
              map_smul' := fun _ _ => by ext; simp }, ?_⟩
    ext u; exact congr_arg (· u) hg
  · have hf0 : f = 0 := hom_filtered_std_eq_zero Q
      (Set.disjoint_left.mpr fun _ (hj : r < _) (hji : _ ≤ i) => hri (lt_of_lt_of_le hj hji))
      (Q.reject_filtered r) (costdMod_factors Q K i) f
    exact ⟨0, hf0.symm⟩

/-- If `∀ r, ExtVanishes Q r N`, then every surjection `p : E ↠ M` with `ker p ≅ N` and
`X ∈ F(Δ)` lifts any map `h : X → M` to `X → E`. -/
lemma lift_of_extVanishes {N E M X : Type} [AddCommGroup N] [Module A N]
    [AddCommGroup E] [Module A E] [AddCommGroup M] [Module A M]
    [AddCommGroup X] [Module A X]
    (hExt : ∀ r : I, ExtVanishes Q r N)
    (ι : N →ₗ[A] E) (p : E →ₗ[A] M) (hι : Function.Injective ι) (hp : Function.Surjective p)
    (hex : LinearMap.ker p = LinearMap.range ι)
    (hX : IsFilteredBy A (stdMod Q.simple Q.projCover) Set.univ X)
    (h : X →ₗ[A] M) : ∃ l : X →ₗ[A] E, p.comp l = h := by
  have hsingle : ∀ {E' M' : Type} [AddCommGroup E'] [Module A E'] [AddCommGroup M'] [Module A M']
      (ι : N →ₗ[A] E') (p : E' →ₗ[A] M'), Function.Injective ι → Function.Surjective p →
      LinearMap.ker p = LinearMap.range ι →
      ∀ (r : I) (h₀ : stdMod Q.simple Q.projCover r →ₗ[A] M'),
      ∃ l : stdMod Q.simple Q.projCover r →ₗ[A] E', p.comp l = h₀ := by
    clear ι p hι hp hex h
    intro E' M' _ _ _ _ ι p hι hp hex r h₀
    have := Q.projCover_proj r
    let Ur := rejectSub Q.simple Q.projCover r
    obtain ⟨g, hg⟩ := Module.projective_lifting_property p (h₀.comp Ur.mkQ) hp
    have hu : ∀ u : ↥Ur, g u.1 ∈ LinearMap.range ι := fun u => by
      rw [← hex, LinearMap.mem_ker]
      have h1 : p (g u.1) = h₀ (Ur.mkQ u.1) := congr_arg (· u.1) hg
      have h2 : Ur.mkQ u.1 = 0 := (Submodule.Quotient.mk_eq_zero Ur).mpr u.2
      rw [h1, h2, map_zero]
    let eι := LinearEquiv.ofInjective ι hι
    let f₀ : ↥Ur →ₗ[A] N := eι.symm.toLinearMap.comp
      ({ toFun := fun u => ⟨g u.1, hu u⟩, map_add' := fun _ _ => by ext; simp,
         map_smul' := fun _ _ => by ext; simp } : ↥Ur →ₗ[A] ↥(LinearMap.range ι))
    obtain ⟨g₁, hg₁⟩ := hExt r f₀
    have hvan : Ur ≤ LinearMap.ker (g - ι.comp g₁) := fun u hu => by
      simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        sub_eq_zero]
      have : g₁ u = f₀ ⟨u, hu⟩ := congr_arg (· ⟨u, hu⟩) hg₁
      rw [this]
      exact (congr_arg Subtype.val (eι.apply_symm_apply ⟨g u, _⟩)).symm
    refine ⟨Ur.liftQ (g - ι.comp g₁) hvan, LinearMap.ext fun z => ?_⟩
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective Ur z
    have hpι : p (ι (g₁ x)) = 0 := LinearMap.mem_ker.mp (hex.symm ▸ ⟨g₁ x, rfl⟩)
    change p (g x - ι (g₁ x)) = h₀ (Ur.mkQ x)
    rw [map_sub, hpι, sub_zero]; exact congr_arg (· x) hg
  exact isFilteredBy_induction
    (fun Y _ _ => ∀ (E M : Type) [AddCommGroup E] [Module A E] [AddCommGroup M] [Module A M]
      (ι : N →ₗ[A] E) (p : E →ₗ[A] M), Function.Injective ι → Function.Surjective p →
      LinearMap.ker p = LinearMap.range ι → ∀ h : Y →ₗ[A] M, ∃ l : Y →ₗ[A] E, p.comp l = h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ⟨0, Subsingleton.elim _ _⟩)
    (fun r _ _ _ _ ⟨e⟩ _ _ _ _ _ _ ι p hι hp hex h => by
      obtain ⟨l, hl⟩ := hsingle ι p hι hp hex r (h.comp e.symm.toLinearMap)
      exact ⟨l.comp e.toLinearMap, LinearMap.ext fun y => by
        simpa using congr_arg (· (e y)) hl⟩)
    (fun Y _ _ L ihL ihQ E M _ _ _ _ ι p hι hp hex h => by
      obtain ⟨lL, hlL⟩ := ihL E M ι p hι hp hex (h.comp L.subtype)
      let PBsub : Submodule A (E × Y) :=
        { carrier := {q : E × Y | p q.1 = h q.2}
          add_mem' := fun {a b} ha hb => by change p (a.1 + b.1) = h (a.2 + b.2); rw [map_add, map_add, ha, hb]
          zero_mem' := by change p 0 = h 0; rw [map_zero, map_zero]
          smul_mem' := fun r {a} ha => by change p (r • a.1) = h (r • a.2); rw [map_smul, map_smul, ha] }
      let PB := ↥PBsub
      let p' : PB →ₗ[A] Y :=
        { toFun := fun q => q.1.2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let sL : ↥L →ₗ[A] PB :=
        { toFun := fun x => ⟨(lL x, x.1), show p (lL x) = h x.1 from congr_arg (· x) hlL⟩
          map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add lL _ _) rfl)
          map_smul' := fun r x => Subtype.ext (Prod.ext (lL.map_smul r x) rfl) }
      -- Quotient PB by range sL: exact sequence 0 → N → PB / range sL → Y / L → 0!
      let S := LinearMap.range sL
      let ιQ : N →ₗ[A] (PB ⧸ S) := S.mkQ.comp
        ({ toFun := fun n => ⟨(ι n, 0), by
             change p (ι n) = h 0
             rw [map_zero]; exact LinearMap.mem_ker.mp (hex.symm ▸ ⟨n, rfl⟩)⟩
           map_add' := fun _ _ => Subtype.ext (Prod.ext (map_add ι _ _) (add_zero 0).symm)
           map_smul' := fun r n => Subtype.ext (Prod.ext (ι.map_smul r n) (smul_zero r).symm) } :
          N →ₗ[A] PB)
      let pQ : (PB ⧸ S) →ₗ[A] (Y ⧸ L) := S.liftQ (L.mkQ.comp p') (by
        rintro _ ⟨x, rfl⟩; simp [p', sL])
      have hιQ : Function.Injective ιQ := fun n₁ n₂ hn => by
        have hsub : (⟨(ι (n₁ - n₂), 0), by
            change p (ι (n₁ - n₂)) = h 0
            rw [map_zero]; exact LinearMap.mem_ker.mp (hex.symm ▸ ⟨n₁ - n₂, rfl⟩)⟩ : PB) ∈ S :=
          (Submodule.Quotient.mk_eq_zero S).mp (by
            have : ιQ (n₁ - n₂) = 0 := by rw [map_sub, hn, sub_self]
            exact this)
        rcases hsub with ⟨x, hx⟩
        have hx0 : x = 0 := Subtype.ext (by simpa [sL] using (Prod.ext_iff.mp (congr_arg Subtype.val hx)).2)
        subst hx0
        exact sub_eq_zero.mp (hι (by simpa [sL] using (Prod.ext_iff.mp (congr_arg Subtype.val hx)).1.symm))
      have hpQ : Function.Surjective pQ := fun z => by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective L z
        obtain ⟨e, he⟩ := hp (h y)
        exact ⟨S.mkQ ⟨(e, y), he⟩, rfl⟩
      have hexQ : LinearMap.ker pQ = LinearMap.range ιQ := by
        ext w; obtain ⟨⟨⟨e, y⟩, hey⟩, rfl⟩ := Submodule.Quotient.mk_surjective S w
        refine ⟨fun hy0 => ?_, ?_⟩
        · have hyL : y ∈ L := (Submodule.Quotient.mk_eq_zero L).mp hy0
          have hpe : e - lL ⟨y, hyL⟩ ∈ LinearMap.range ι := by
            rw [← hex, LinearMap.mem_ker, map_sub]
            have h1 : p e = h y := hey
            have h2 : p (lL ⟨y, hyL⟩) = h y := congr_arg (· ⟨y, hyL⟩) hlL
            rw [h1, h2, sub_self]
          rcases hpe with ⟨n, hn⟩
          refine ⟨n, (Submodule.Quotient.eq S).mpr ?_⟩
          refine ⟨⟨-y, L.neg_mem hyL⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
          · change lL ⟨-y, L.neg_mem hyL⟩ = ι n - e
            have hneg : (⟨-y, L.neg_mem hyL⟩ : ↥L) = -⟨y, hyL⟩ := rfl
            rw [hneg, map_neg, hn]; abel
          · change -y = 0 - y; simp
        · rintro ⟨n, hn⟩
          rcases (Submodule.Quotient.eq S).mp hn with ⟨x, hx⟩
          have hyx : y = -x.1 := by
            have h2 : x.1 = 0 - y := (Prod.ext_iff.mp (congr_arg Subtype.val hx)).2
            rw [zero_sub] at h2; exact neg_eq_iff_eq_neg.mp h2.symm
          change L.mkQ y = 0
          rw [hyx]; exact (Submodule.Quotient.mk_eq_zero L).mpr (L.neg_mem x.2)
      obtain ⟨lQ, hlQ⟩ := ihQ (PB ⧸ S) (Y ⧸ L) ιQ pQ hιQ hpQ hexQ LinearMap.id
      have hsec : ∀ y : Y, ∃ (e : E) (he : p e = h y), S.mkQ ⟨(e, y), he⟩ = lQ (L.mkQ y) :=
        fun y => by
          obtain ⟨⟨⟨e₀, y₀⟩, he₀⟩, hq⟩ := Submodule.Quotient.mk_surjective S (lQ (L.mkQ y))
          have hyy : y - y₀ ∈ L := (Submodule.Quotient.eq L).mp (by
            have h1 : L.mkQ y₀ = pQ (lQ (L.mkQ y)) := congr_arg pQ hq
            have h2 : pQ (lQ (L.mkQ y)) = L.mkQ y := congr_arg (· (L.mkQ y)) hlQ
            exact (h1.trans h2).symm)
          have hpe : p (e₀ + lL ⟨y - y₀, hyy⟩) = h y := by
            have h1 : p e₀ = h y₀ := he₀
            have h2 : p (lL ⟨y - y₀, hyy⟩) = h (y - y₀) := congr_arg (· ⟨y - y₀, hyy⟩) hlL
            rw [map_add, h1, h2, ← map_add, add_sub_cancel]
          refine ⟨e₀ + lL ⟨y - y₀, hyy⟩, hpe, ?_⟩
          rw [← hq]
          exact (Submodule.Quotient.eq S).mpr
            ⟨⟨y - y₀, hyy⟩, Subtype.ext (Prod.ext
              (show lL ⟨y - y₀, hyy⟩ = e₀ + lL ⟨y - y₀, hyy⟩ - e₀ from
                (add_sub_cancel_left e₀ _).symm)
              rfl)⟩
      have huniq : ∀ (y : Y) (e₁ e₂ : E) (h1 : p e₁ = h y) (h2 : p e₂ = h y),
          S.mkQ ⟨(e₁, y), h1⟩ = S.mkQ ⟨(e₂, y), h2⟩ → e₁ = e₂ := by
        intro y e₁ e₂ h1 h2 heq
        rcases (Submodule.Quotient.eq S).mp heq with ⟨x, hx⟩
        have hx0 : x = 0 := Subtype.ext (by
          have h2 : x.1 = y - y := (Prod.ext_iff.mp (congr_arg Subtype.val hx)).2
          rwa [sub_self] at h2)
        subst hx0
        have h1 : lL 0 = e₁ - e₂ := (Prod.ext_iff.mp (congr_arg Subtype.val hx)).1
        rw [map_zero] at h1; exact sub_eq_zero.mp h1.symm
      refine ⟨{ toFun := fun y => Classical.choose (hsec y)
                map_add' := fun y₁ y₂ => by
                  let e₁ := Classical.choose (hsec y₁)
                  let e₂ := Classical.choose (hsec y₂)
                  let e₁₂ := Classical.choose (hsec (y₁ + y₂))
                  rcases Classical.choose_spec (hsec y₁) with ⟨h1, q1⟩
                  rcases Classical.choose_spec (hsec y₂) with ⟨h2, q2⟩
                  rcases Classical.choose_spec (hsec (y₁ + y₂)) with ⟨h12, q12⟩
                  change e₁₂ = e₁ + e₂
                  refine huniq (y₁ + y₂) e₁₂ (e₁ + e₂) h12 (by rw [map_add, h1, h2, map_add]) ?_
                  have qsum : S.mkQ (⟨(e₁, y₁), h1⟩ + ⟨(e₂, y₂), h2⟩) =
                      lQ (L.mkQ (y₁ + y₂)) := by rw [map_add, q1, q2, ← map_add, ← map_add]
                  exact q12.trans qsum.symm
                map_smul' := fun r y => by
                  let e₁ := Classical.choose (hsec y)
                  let er := Classical.choose (hsec (r • y))
                  rcases Classical.choose_spec (hsec y) with ⟨h1, q1⟩
                  rcases Classical.choose_spec (hsec (r • y)) with ⟨hr, qr⟩
                  change er = r • e₁
                  refine huniq (r • y) er (r • e₁) hr (by rw [map_smul, h1, map_smul]) ?_
                  have qsm : S.mkQ (r • (⟨(e₁, y), h1⟩ : PB)) = lQ (L.mkQ (r • y)) := by
                    rw [map_smul, q1, ← map_smul, ← map_smul]
                  exact qr.trans qsm.symm },
        LinearMap.ext fun y => (Classical.choose_spec (hsec y)).1⟩)
    (fun _ _ _ _ _ _ e ih E M _ _ _ _ ι p hι hp hex h => by
      obtain ⟨l, hl⟩ := ih E M ι p hι hp hex (h.comp e.toLinearMap)
      exact ⟨l.comp e.symm.toLinearMap, LinearMap.ext fun y => by
        simpa using congr_arg (· (e.symm y)) hl⟩) hX
    E M ι p hι hp hex h

/-- Submodule of `E(s)` with no composition factor `> s` lies in `∇(s)` (handles arbitrary finite
posets `(I, ≤)`). -/
lemma le_costdSub_of_not_lt (K : Type) [Field K] [Algebra K A] [Module.Finite K A] (s : I)
    (L : Submodule A (Q.injHull s))
    (hL : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | ¬ s < j} ↥L) :
    L ≤ costdSub Q.simple Q.injHull s := by
  refine le_sSup ?_
  by_contra hnot
  classical
  have hex : ∃ d : ℕ, ∃ L₀ : Submodule A (Q.injHull s), L₀ ≤ L ∧
      ¬ IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j ≤ s} ↥L₀ ∧ kRank K A ↥L₀ = d :=
    ⟨kRank K A ↥L, L, le_rfl, hnot, rfl⟩
  obtain ⟨L₀, hL₀L, hL₀not, hL₀d⟩ := Nat.find_spec hex
  have hL₀filt : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | ¬ s < j} ↥L₀ :=
    isFilteredBy_of_equiv
      { toFun := fun x => ⟨x.1.1, x.2⟩, invFun := fun x => ⟨⟨x.1, hL₀L x.2⟩, x.2⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (isFilteredBy_simple_sub_quot Q hL (L₀.comap L.subtype)).1
  have hL₀ne : L₀ ≠ ⊥ := fun h => hL₀not (by subst h; exact isFilteredBy_of_subsingleton _ _)
  have : Nontrivial ↥L₀ := by
    rcases (Submodule.ne_bot_iff L₀).mp hL₀ne with ⟨x, hx, hx0⟩
    exact ⟨⟨x, hx⟩, 0, fun h => hx0 (congr_arg Subtype.val h)⟩
  obtain ⟨t, ht_nlt, q, hq, _⟩ := isFilteredBy_exists_surj hL₀filt
  have := Q.simple_isSimple t
  let M₀ : Submodule A (Q.injHull s) := (LinearMap.ker q).map L₀.subtype
  have hM₀lt : M₀ < L₀ := lt_of_le_of_ne (by rintro _ ⟨x, _, rfl⟩; exact x.2) fun h => by
    have := simple_nontrivial Q t; rcases exists_ne (0 : (Q.simple t : Type)) with ⟨y, hy⟩
    rcases hq y with ⟨x, rfl⟩
    have hxM : x.1 ∈ M₀ := by rw [h]; exact x.2
    rcases hxM with ⟨z, hz, hzx⟩
    have hxz : x = z := Subtype.ext hzx.symm
    have hqx : q x = 0 := hxz.symm ▸ (show q z = 0 from hz)
    exact hy hqx
  have hM₀le : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j ≤ s} ↥M₀ := by
    by_contra hMnot
    have hlt := kRank_sub_lt K hM₀lt; rw [hL₀d] at hlt
    exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt
      (Nat.find_min' hex ⟨M₀, hM₀lt.le.trans hL₀L, hMnot, rfl⟩))
  have hts : ¬ t ≤ s := fun hts => hL₀not <|
    isFilteredBy_ext (LinearMap.ker q)
      (isFilteredBy_of_equiv
        { toFun := fun x => ⟨⟨x.1, hM₀lt.le x.2⟩, by
            rcases x.2 with ⟨z, hz, hzx⟩
            have he : (⟨x.1, hM₀lt.le x.2⟩ : ↥L₀) = z := Subtype.ext hzx.symm
            rw [he]; exact hz⟩
          invFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          left_inv := fun _ => by ext; rfl, right_inv := fun _ => by ext; rfl
          map_add' := fun _ _ => by ext; rfl, map_smul' := fun _ _ => by ext; rfl } hM₀le)
      (isFilteredBy_single (F := fun j => (Q.simple j : Type)) (s := {j | j ≤ s})
        (show t ∈ {j | j ≤ s} from hts) _ (q.quotKerEquivOfSurjective hq))
  have := Q.projCover_proj t
  obtain ⟨g, hg⟩ := Module.projective_lifting_property q (Q.projMap t).hom.hom hq
  -- `g` is surjective because `range g` not contained in `ker q` and `L₀` is minimal!
  have hgsurj : Function.Surjective g := by
    by_contra hns
    let R₀ : Submodule A (Q.injHull s) := (LinearMap.range g).map L₀.subtype
    have hRlt : R₀ < L₀ := lt_of_le_of_ne (by rintro _ ⟨x, _, rfl⟩; exact x.2) fun h =>
      hns fun x => by
        have hxR : x.1 ∈ R₀ := by rw [h]; exact x.2
        rcases hxR with ⟨_, ⟨p, rfl⟩, hpx⟩
        exact ⟨p, Subtype.ext hpx⟩
    have hRle : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j ≤ s} ↥R₀ := by
      by_contra hRnot
      have hlt := kRank_sub_lt K hRlt; rw [hL₀d] at hlt
      exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt
        (Nat.find_min' hex ⟨R₀, hRlt.le.trans hL₀L, hRnot, rfl⟩))
    have hRfilt : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j ≤ s} ↥(LinearMap.range g) :=
      isFilteredBy_of_equiv
        { toFun := fun x => ⟨⟨x.1, hRlt.le x.2⟩, by
            rcases x.2 with ⟨z, hz, hzx⟩
            have he : (⟨x.1, hRlt.le x.2⟩ : ↥L₀) = z := Subtype.ext hzx.symm
            rw [he]; exact hz⟩
          invFun := fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
          left_inv := fun _ => by ext; rfl, right_inv := fun _ => by ext; rfl
          map_add' := fun _ _ => by ext; rfl, map_smul' := fun _ _ => by ext; rfl } hRle
    have hq0 := hom_to_simple_eq_zero Q (s := {j | j ≤ s}) hts hRfilt (q.comp (LinearMap.range g).subtype)
    have := simple_nontrivial Q t; rcases exists_ne (0 : (Q.simple t : Type)) with ⟨y, hy⟩
    rcases Q.projMap_surj t y with ⟨p, rfl⟩
    have h1 : q (g p) = 0 := congr_arg (· ⟨g p, ⟨p, rfl⟩⟩) hq0
    have h2 : q (g p) = (Q.projMap t).hom.hom p := congr_arg (· p) hg
    exact hy (h2.symm.trans h1)
  -- Restrict `g` to `U(t)`: lands in `ker q ≃ M₀` (factors `≤ s`), while `U(t) ∈ F(Δ_{> t})`!
  have hgU : g.comp (rejectSub Q.simple Q.projCover t).subtype = 0 := by
    have hland : ∀ u : ↥(rejectSub Q.simple Q.projCover t), (g u.1).1 ∈ M₀ := fun u =>
      ⟨g u.1, show q (g u.1) = 0 from
        (show q (g u.1) = (Q.projMap t).hom.hom u.1 from congr_arg (· u.1) hg).trans
          (rejectSub_le_ker Q t u.2), rfl⟩
    let gU : ↥(rejectSub Q.simple Q.projCover t) →ₗ[A] ↥M₀ :=
      { toFun := fun u => ⟨(g u.1).1, hland u⟩, map_add' := fun _ _ => by ext; simp,
        map_smul' := fun _ _ => by ext; simp }
    have h0 := hom_filtered_std_eq_zero Q (t := {j | t < j}) (s := {j | j ≤ s})
      (Set.disjoint_left.mpr fun _ (hr : t < _) (hrs : _ ≤ s) => hts (le_trans (le_of_lt hr) hrs))
      (Q.reject_filtered t) hM₀le gU
    ext u; exact show (gU u).1 = 0 from congr_arg Subtype.val (congr_arg (· u) h0)
  -- Thus `L₀` is a quotient of `Δ(t)` (factors `≤ t`), yet contains `S(s)` — forcing `s ≤ t`, so `s < t`!
  let gbar : stdMod Q.simple Q.projCover t →ₗ[A] ↥L₀ :=
    (rejectSub Q.simple Q.projCover t).liftQ g fun u hu =>
      show g u = 0 from congr_arg (· ⟨u, hu⟩) hgU
  have hgbar_surj : Function.Surjective gbar := fun x =>
    let ⟨p, hp⟩ := hgsurj x; ⟨Submodule.Quotient.mk p, hp⟩
  have hL₀_le_t : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j ≤ t} ↥L₀ :=
    isFilteredBy_of_equiv (gbar.quotKerEquivOfSurjective hgbar_surj)
      (isFilteredBy_simple_sub_quot Q (stdMod_factors Q t) (LinearMap.ker gbar)).2
  have hsle := range_injMap_le Q s hL₀ne
  let js : (Q.simple s : Type) →ₗ[A] ↥L₀ :=
    { toFun := fun x => ⟨(Q.injMap s).hom.hom x, hsle ⟨x, rfl⟩⟩
      map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp }
  have hst : ¬ s ≤ t := fun h => ht_nlt (lt_of_le_of_ne h fun e => hts (e ▸ le_refl s))
  have hj0 := hom_from_simple_eq_zero Q (s := {j | j ≤ t}) hst hL₀_le_t js
  have := simple_nontrivial Q s
  rcases exists_ne (0 : (Q.simple s : Type)) with ⟨x, hx⟩
  exact hx (Q.injMap_inj s (by simpa [js] using congr_arg (fun f => (f x).1) hj0))

/-- Dlab-Ringel / Ringel criterion: if `ExtVanishes Q r N` for all `r : I`, then `N ∈ F(∇)`. -/
lemma inFNabla_of_extVanishes (K : Type) [Field K] [Algebra K A] [Module.Finite K A]
    (N : Type) [AddCommGroup N] [Module A N] [Module.Finite A N]
    (hExt : ∀ r : I, ExtVanishes Q r N) :
    IsFilteredBy A (costdMod Q.simple Q.injHull) Set.univ N := by
  suffices ∀ (n : ℕ) (X : Type) [AddCommGroup X] [Module A X] [Module.Finite A X],
      kRank K A X = n → (∀ r : I, ExtVanishes Q r X) →
      IsFilteredBy A (costdMod Q.simple Q.injHull) Set.univ X from
    this (kRank K A N) N rfl hExt
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro X _ _ _ hn hExtX
      by_cases hsub : Subsingleton X
      · exact isFilteredBy_of_subsingleton _ X
      rw [not_subsingleton_iff_nontrivial] at hsub
      classical
      have hXuniv := isFilteredBy_simple_univ Q K X
      let W : Finset I := Finset.univ.filter fun i => i ∈ compSupp Q hXuniv
      have hWne : W.Nonempty := by
        obtain ⟨i, hi, _, _, _⟩ := isFilteredBy_exists_surj (isFilteredBy_compSupp Q hXuniv)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      obtain ⟨s, hsmax⟩ := W.exists_maximal hWne
      have hsSupp : s ∈ compSupp Q hXuniv := (Finset.mem_filter.mp hsmax.prop).2
      have hXfilt : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | ¬ s < j} X :=
        isFilteredBy_mono (fun j hj hlt =>
          not_lt_of_ge (hsmax.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) (le_of_lt hlt)) hlt)
          (isFilteredBy_compSupp Q hXuniv)
      -- Extension property into `∇(s)` for any module with factors in `{j | ¬ s < j}`!
      let Nab := costdMod Q.simple Q.injHull s
      have hNab_ext : ∀ {Y : Type} [AddCommGroup Y] [Module A Y],
          IsFilteredBy A (fun j => (Q.simple j : Type)) {j | ¬ s < j} Y →
          ∀ (L : Submodule A Y) (f : ↥L →ₗ[A] Nab), ∃ g : Y →ₗ[A] Nab, g.comp L.subtype = f := by
        intro Y _ _ hY L f
        obtain ⟨g₀, hg₀⟩ := (Module.Baer.of_injective (Q.injHull_inj s)).extension_property L.subtype
          Subtype.val_injective ((costdSub Q.simple Q.injHull s).subtype.comp f)
        have hland : LinearMap.range g₀ ≤ costdSub Q.simple Q.injHull s :=
          le_costdSub_of_not_lt Q K s _
            (isFilteredBy_of_equiv g₀.quotKerEquivRange
              (isFilteredBy_simple_sub_quot Q hY (LinearMap.ker g₀)).2)
        exact ⟨{ toFun := fun y => ⟨g₀ y, hland ⟨y, rfl⟩⟩
                 map_add' := fun _ _ => Subtype.ext (map_add g₀ _ _)
                 map_smul' := fun r y => Subtype.ext (g₀.map_smul r y) },
          LinearMap.ext fun x => Subtype.ext (congr_arg (· x) hg₀)⟩
      -- Nonzero map `X → ∇(s)` exists since `s ∈ compSupp X`!
      have hHom_ne : ∃ φ : X →ₗ[A] Nab, φ ≠ 0 := by
        rcases hsSupp with ⟨L₁, L₂, h12, ⟨es⟩⟩
        let f₀ : ↥L₂ →ₗ[A] Nab :=
          (costdSoc Q s).subtype.comp ((costdSocEquiv Q s).toLinearMap.comp
            (es.toLinearMap.comp (L₁.submoduleOf L₂).mkQ))
        obtain ⟨g, hg⟩ := hNab_ext hXfilt L₂ f₀
        refine ⟨g, fun hg0 => ?_⟩
        have := simple_nontrivial Q s
        rcases exists_ne (0 : (Q.simple s : Type)) with ⟨y, hy⟩
        obtain ⟨x, hx_eq⟩ := Submodule.Quotient.mk_surjective (L₁.submoduleOf L₂) (es.symm y)
        have h1 : g x.1 = f₀ x := congr_arg (· x) hg
        rw [hg0, LinearMap.zero_apply] at h1
        have : (costdSocEquiv Q s) y = 0 := Subtype.ext (by
          have hf0x : f₀ x = ((costdSocEquiv Q s) y).1 := by
            simp only [f₀, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
              LinearEquiv.coe_coe]
            rw [show (L₁.submoduleOf L₂).mkQ x = es.symm y from hx_eq, LinearEquiv.apply_symm_apply]
          exact hf0x.symm.trans h1.symm)
        exact hy ((costdSocEquiv Q s).injective (this.trans (map_zero _).symm))
      -- Choose a minimal generating family `φ : Fin d → (X →ₗ[A] Nab)` under `End_A(Nab)`-combinations!
      let EndN := Nab →ₗ[A] Nab
      let spanEnd : ∀ {m : ℕ}, (Fin m → (X →ₗ[A] Nab)) → Set (X →ₗ[A] Nab) := fun φ =>
        {ψ | ∃ γ : Fin _ → EndN, ψ = ∑ a, (γ a).comp (φ a)}
      have : Module.Finite A Nab := finite_sub K (A := A) (Q.injHull s) _
      have hex_gen : ∃ d : ℕ, ∃ φ : Fin d → (X →ₗ[A] Nab), ∀ ψ, ψ ∈ spanEnd φ := by
        let _ : Module K (X →ₗ[A] Nab) := mkHomK K X Nab
        have := homK_finite K (A := A) X Nab
        let b := Module.finBasis K (X →ₗ[A] Nab)
        refine ⟨Module.finrank K (X →ₗ[A] Nab), fun a => b a, fun ψ => ?_⟩
        refine ⟨fun a =>
          { toFun := fun z => algebraMap K A (b.repr ψ a) • z
            map_add' := fun _ _ => by simp [smul_add]
            map_smul' := fun r z => by
              change algebraMap K A (b.repr ψ a) • (r • z) =
                r • (algebraMap K A (b.repr ψ a) • z)
              rw [← mul_smul, ← mul_smul, Algebra.commutes] }, ?_⟩
        have hsum := (b.sum_repr ψ).symm
        refine LinearMap.ext fun x => ?_
        rw [congr_arg (· x) hsum, LinearMap.sum_apply, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun a _ => rfl
      let d := Nat.find hex_gen
      obtain ⟨φ, hφ_span⟩ := Nat.find_spec hex_gen
      have hd_pos : 0 < d := by
        rcases hHom_ne with ⟨φ₀, hφ₀⟩
        by_contra hd0
        have hd_eq : d = 0 := by omega
        rcases hφ_span φ₀ with ⟨γ, hγ⟩
        refine hφ₀ (hγ.trans ?_)
        exact Finset.sum_eq_zero fun a _ => Fin.elim0 (Fin.cast hd_eq a)
      let Φ : X →ₗ[A] (Fin d → Nab) := LinearMap.pi φ
      let Ksub : Submodule A X := LinearMap.ker Φ
      let Msub : Submodule A (Fin d → Nab) := LinearMap.range Φ
      -- Show `∀ a, costdSoc s` at each coordinate lies in `Msub`!
      have hsoc_le : ∀ (a : Fin d) (z : Nab), z ∈ costdSoc Q s →
          LinearMap.single A (fun _ : Fin d => Nab) a z ∈ Msub := by
        intro a z hz
        let Φ' : X →ₗ[A] ({b : Fin d // b ≠ a} → Nab) := LinearMap.pi fun b => φ b.1
        let La : Submodule A Nab :=
          { carrier := {w | ∃ x ∈ LinearMap.ker Φ', φ a x = w}
            add_mem' := fun ⟨x₁, h1, e1⟩ ⟨x₂, h2, e2⟩ =>
              ⟨x₁ + x₂, Submodule.add_mem _ h1 h2, by rw [map_add, e1, e2]⟩
            zero_mem' := ⟨0, Submodule.zero_mem _, map_zero _⟩
            smul_mem' := fun r _ ⟨x, hx, ex⟩ =>
              ⟨r • x, Submodule.smul_mem _ r hx, by rw [map_smul, ex]⟩ }
        have hLne : La ≠ ⊥ := fun hbot => by
          have hker : LinearMap.ker Φ' ≤ LinearMap.ker (φ a) := fun x hx => by
            have : φ a x ∈ (⊥ : Submodule A Nab) := hbot ▸ ⟨x, hx, rfl⟩; simpa using this
          let f₀ : ↥(LinearMap.range Φ') →ₗ[A] Nab :=
            ((LinearMap.ker Φ').liftQ (φ a) hker).comp Φ'.quotKerEquivRange.symm.toLinearMap
          let eqv := Fintype.equivFin {b : Fin d // b ≠ a}
          let ePi : ({b : Fin d // b ≠ a} → Nab) ≃ₗ[A] (Fin (Fintype.card {b : Fin d // b ≠ a}) → Nab) :=
            LinearEquiv.funCongrLeft A Nab eqv.symm
          have hpi_filt : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | ¬ s < j}
              ({b : Fin d // b ≠ a} → Nab) :=
            isFilteredBy_of_equiv ePi.symm
              (isFilteredBy_pi (isFilteredBy_mono (fun _ (hj : _ ≤ s) => not_lt_of_ge hj)
                (costdMod_factors Q K s)))
          obtain ⟨g, hg⟩ := hNab_ext hpi_filt (LinearMap.range Φ') f₀
          -- Contradicts minimality of `d`!
          have hcard : Fintype.card {b : Fin d // b ≠ a} = d - 1 := by
            rw [Fintype.card_subtype, show (Finset.univ.filter fun b : Fin d => b ≠ a) =
              Finset.univ.erase a by ext b; simp, Finset.card_erase_of_mem (Finset.mem_univ a),
              Finset.card_fin]
          refine Nat.find_min hex_gen (show d - 1 < d by omega) ?_
          let idxE : Fin (d - 1) ≃ {b : Fin d // b ≠ a} :=
            (Fin.castOrderIso hcard.symm).toEquiv.trans eqv.symm
          let idx : Fin (d - 1) → {b : Fin d // b ≠ a} := idxE
          have hbij : Function.Bijective idx := idxE.bijective
          refine ⟨fun j => φ (idx j).1, fun ψ => ?_⟩
          rcases hφ_span ψ with ⟨δ, rfl⟩
          have ha_eq : φ a = ∑ j : Fin (d - 1),
              (g.comp (LinearMap.single A (fun _ => Nab) (idx j))).comp (φ (idx j).1) := by
            ext x
            have h1 : φ a x = g (Φ' x) := by
              have he : Φ'.quotKerEquivRange.symm ⟨Φ' x, ⟨x, rfl⟩⟩ = (LinearMap.ker Φ').mkQ x :=
                Φ'.quotKerEquivRange.injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
              have hg1 : g (Φ' x) = f₀ ⟨Φ' x, ⟨x, rfl⟩⟩ := congr_arg (· ⟨Φ' x, ⟨x, rfl⟩⟩) hg
              rw [hg1]; simp [f₀, he]
            rw [h1]
            have h2 : Φ' x = ∑ j : Fin (d - 1),
                LinearMap.single A (fun _ => Nab) (idx j) (φ (idx j).1 x) := by
              ext b
              rcases hbij.2 b with ⟨j₀, rfl⟩
              rw [Finset.sum_apply, Finset.sum_eq_single j₀]
              · simp [Φ']
              · intro j _ hj
                exact Pi.single_eq_of_ne (fun h : idx j₀ = idx j => hj (hbij.1 h.symm)) _
              · simp
            conv_lhs => rw [h2]
            simp [map_sum, LinearMap.sum_apply]
          refine ⟨fun j => (δ a).comp (g.comp (LinearMap.single A (fun _ => Nab) (idx j))) +
            δ (idx j).1, ?_⟩
          ext x
          rw [LinearMap.sum_apply, LinearMap.sum_apply,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          simp only [LinearMap.coe_comp, Function.comp_apply]
          have h1 : (δ a) ((φ a) x) = ∑ j : Fin (d - 1),
              δ a (g (LinearMap.single A (fun _ => Nab) (idx j) (φ (idx j).1 x))) := by
            rw [ha_eq, LinearMap.sum_apply, map_sum]
            exact Finset.sum_congr rfl fun _ _ => rfl
          have h2 : ∑ b ∈ Finset.univ.erase a, δ b (φ b x) =
              ∑ j : Fin (d - 1), δ (idx j).1 (φ (idx j).1 x) := by
            refine Finset.sum_bij (fun b hb => Classical.choose (hbij.2 ⟨b, by simpa using hb⟩))
              (fun _ _ => Finset.mem_univ _)
              (fun b₁ hb₁ b₂ hb₂ h => by
                have e1 := Classical.choose_spec (hbij.2 ⟨b₁, by simpa using hb₁⟩)
                have e2 := Classical.choose_spec (hbij.2 ⟨b₂, by simpa using hb₂⟩)
                exact congr_arg Subtype.val (e1.symm.trans (h ▸ e2)))
              (fun j _ => ⟨(idx j).1, Finset.mem_erase.mpr ⟨(idx j).2, Finset.mem_univ _⟩,
                hbij.1 (Classical.choose_spec (hbij.2 (idx j)))⟩)
              (fun b hb => by
                rw [Classical.choose_spec (hbij.2 ⟨b, by simpa using hb⟩)])
          rw [h1, h2, ← Finset.sum_add_distrib]; rfl
        obtain ⟨x, hxker, hxval⟩ := costdSoc_le_of_ne_bot Q s hLne hz
        refine ⟨x, funext fun b => ?_⟩
        by_cases hba : b = a
        · subst hba; simp [Φ, hxval]
        · have : φ b x = 0 := congr_fun hxker ⟨b, hba⟩
          simp [Φ, LinearMap.single_apply, hba, this]
      -- Step 1: `Ksub` has factors in `{j | ¬ s ≤ j}` (no `s` either)!
      have hKfilt : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | ¬ s ≤ j} ↥Ksub := by
        rcases (isFilteredBy_simple_sub_quot Q hXfilt Ksub).1 with ⟨r, C, h0, hr, hmono, hstep⟩
        refine ⟨r, C, h0, hr, hmono, fun t => ?_⟩
        rcases hstep t with ⟨j, hj, ⟨ej⟩⟩
        refine ⟨j, fun hsj => ?_, ⟨ej⟩⟩
        have hjs : j = s := (eq_of_le_of_not_lt hsj hj).symm
        subst j
        let f₀ : ↥(C t.succ) →ₗ[A] Nab :=
          (costdSoc Q s).subtype.comp ((costdSocEquiv Q s).toLinearMap.comp
            (ej.toLinearMap.comp ((C t.castSucc).submoduleOf (C t.succ)).mkQ))
        obtain ⟨g, hg⟩ := hNab_ext hXfilt ((C t.succ).map Ksub.subtype)
          (f₀.comp
            ({ toFun := fun x =>
                 have hxK : x.1 ∈ Ksub := by rcases x.2 with ⟨z, _, hzx⟩; exact hzx ▸ z.2
                 ⟨⟨x.1, hxK⟩, by
                   rcases x.2 with ⟨z, hz, hzx⟩
                   have he : (⟨x.1, hxK⟩ : ↥Ksub) = z := Subtype.ext hzx.symm
                   rw [he]; exact hz⟩
               map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
              ↥((C t.succ).map Ksub.subtype) →ₗ[A] ↥(C t.succ)))
        rcases hφ_span g with ⟨γ, hγ⟩
        have hgK : ∀ x : ↥Ksub, g x.1 = 0 := fun x => by
          rw [hγ]; simp only [LinearMap.sum_apply, LinearMap.coe_comp, Function.comp_apply]
          refine Finset.sum_eq_zero fun a _ => ?_
          have : φ a x.1 = 0 := congr_fun x.2 a
          rw [this, map_zero]
        have := simple_nontrivial Q s
        rcases exists_ne (0 : (Q.simple s : Type)) with ⟨y, hy⟩
        obtain ⟨z, hzeq⟩ := Submodule.Quotient.mk_surjective
          ((C t.castSucc).submoduleOf (C t.succ)) (ej.symm y)
        have h1 : g z.1.1 = f₀ z := congr_arg (· ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩) hg
        rw [hgK z.1] at h1
        have hf0z : f₀ z = ((costdSocEquiv Q s) y).1 := by
          change ((costdSocEquiv Q s) (ej (((C t.castSucc).submoduleOf (C t.succ)).mkQ z))).1 = _
          rw [show ((C t.castSucc).submoduleOf (C t.succ)).mkQ z = ej.symm y from hzeq,
            ej.apply_symm_apply]
        exact hy ((costdSocEquiv Q s).injective (Subtype.ext (by
          rw [map_zero]; exact hf0z.symm.trans h1.symm)))
      -- Step 2: `ExtVanishes Q r ↥Ksub` for all `r : I`!
      have hExtK : ∀ r : I, ExtVanishes Q r ↥Ksub := fun r f => by
        by_cases hsr : s ≤ r
        · have hf0 : f = 0 := hom_filtered_std_eq_zero Q
            (t := {j | r < j}) (s := {j | ¬ s ≤ j})
            (Set.disjoint_left.mpr fun _ (hl : r < _) (hnsl : ¬ s ≤ _) =>
              hnsl (le_trans hsr (le_of_lt hl)))
            (Q.reject_filtered r) hKfilt f
          exact ⟨0, hf0.symm⟩
        · obtain ⟨g, hg⟩ := hExtX r (Ksub.subtype.comp f)
          have hvan : rejectSub Q.simple Q.projCover r ≤ LinearMap.ker (Φ.comp g) := fun u hu => by
            have : g u = (f ⟨u, hu⟩).1 := congr_arg (· ⟨u, hu⟩) hg
            simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply, this]
            exact (f ⟨u, hu⟩).2
          let gbar := (rejectSub Q.simple Q.projCover r).liftQ (Φ.comp g) hvan
          have hgbar0 : gbar = 0 := by
            exact LinearMap.ext fun z => funext fun a =>
              congr_arg (· z) (hom_to_costd_eq_zero Q (s := {j | j ≤ r}) hsr (stdMod_factors Q r)
                ((LinearMap.proj a).comp gbar))
          have hgK : ∀ p, g p ∈ Ksub := fun p =>
            show gbar ((rejectSub Q.simple Q.projCover r).mkQ p) = 0 by rw [hgbar0]; rfl
          exact ⟨{ toFun := fun p => ⟨g p, hgK p⟩, map_add' := fun _ _ => by ext; simp,
                   map_smul' := fun _ _ => by ext; simp },
            LinearMap.ext fun u => Subtype.ext (congr_arg (· u) hg)⟩
      -- Step 3: `Msub = ⊤` (i.e. `Φ : X → (Fin d → Nab)` is surjective)!
      have hMtop : Msub = ⊤ := by
        by_contra hne
        let Cquot := (Fin d → Nab) ⧸ Msub
        have : Nontrivial Cquot := Submodule.Quotient.nontrivial_iff.mpr hne
        -- `Cquot` is a quotient of `(Fin d → Nab) ⧸ (Fin d → costdSoc s) ≃ Fin d → (Nab ⧸ costdSoc s)`,
        -- so `Cquot` has all factors in `{j | j < s}`!
        let piQ : (Fin d → Nab) →ₗ[A] (Fin d → (Nab ⧸ costdSoc Q s)) :=
          { toFun := fun v a => (costdSoc Q s).mkQ (v a)
            map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp }
        have hker_piQ : LinearMap.ker piQ ≤ Msub := fun v hv => by
          have hv_eq : v = ∑ a : Fin d, LinearMap.single A (fun _ => Nab) a (v a) := by
            ext b; simp [Finset.sum_apply, LinearMap.single_apply]
          rw [hv_eq]
          exact sum_mem fun a _ => hsoc_le a (v a)
            ((Submodule.Quotient.mk_eq_zero _).mp (congr_fun hv a))
        have hpiQ_surj : Function.Surjective piQ := fun w =>
          ⟨fun a => Classical.choose (Submodule.Quotient.mk_surjective _ (w a)),
           funext fun a => Classical.choose_spec (Submodule.Quotient.mk_surjective _ (w a))⟩
        have hCfilt : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j < s} Cquot := by
          have h1 : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | j < s}
              ((Fin d → Nab) ⧸ LinearMap.ker piQ) :=
            isFilteredBy_of_equiv (piQ.quotKerEquivOfSurjective hpiQ_surj).symm
              (isFilteredBy_pi (costd_quot_factors Q K s))
          let sur : ((Fin d → Nab) ⧸ LinearMap.ker piQ) →ₗ[A] Cquot :=
            (LinearMap.ker piQ).liftQ Msub.mkQ (by rwa [Submodule.ker_mkQ])
          have hsur : Function.Surjective sur := fun z => by
            obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
            exact ⟨Submodule.Quotient.mk v, rfl⟩
          exact isFilteredBy_of_equiv (sur.quotKerEquivOfSurjective hsur)
            (isFilteredBy_simple_sub_quot Q h1 (LinearMap.ker sur)).2
        have hCuniv := isFilteredBy_mono (Set.subset_univ _) hCfilt
        let WC : Finset I := Finset.univ.filter fun i => i ∈ compSupp Q hCuniv
        have hWCne : WC.Nonempty := by
          obtain ⟨i, hi, _, _, _⟩ := isFilteredBy_exists_surj (isFilteredBy_compSupp Q hCuniv)
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        obtain ⟨l, hlmax⟩ := WC.exists_maximal hWCne
        have hlSupp : l ∈ compSupp Q hCuniv := (Finset.mem_filter.mp hlmax.prop).2
        have hls : l < s := by
          rcases hlSupp with ⟨L₁, L₂, _, ⟨el⟩⟩
          exact mem_of_simple_filtered Q (s := {j | j < s}) (isFilteredBy_of_equiv el
            (isFilteredBy_simple_sub_quot Q
              (isFilteredBy_simple_sub_quot Q hCfilt L₂).1 (L₁.submoduleOf L₂)).2)
        have hCnlt : IsFilteredBy A (fun j => (Q.simple j : Type)) {j | ¬ l < j} Cquot :=
          isFilteredBy_mono (fun j hj hlt =>
            not_lt_of_ge (hlmax.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩) (le_of_lt hlt)) hlt)
            (isFilteredBy_compSupp Q hCuniv)
        -- Nonzero map `h₀ : P(l) → Cquot`!
        obtain ⟨h₀, hh₀⟩ : ∃ h₀ : (Q.projCover l : Type) →ₗ[A] Cquot, h₀ ≠ 0 := by
          rcases hlSupp with ⟨L₁, L₂, _, ⟨el⟩⟩
          have := Q.projCover_proj l
          obtain ⟨g₁, hg₁⟩ := Module.projective_lifting_property
            (el.toLinearMap.comp (L₁.submoduleOf L₂).mkQ) (Q.projMap l).hom.hom
            (el.surjective.comp (Submodule.Quotient.mk_surjective _))
          refine ⟨L₂.subtype.comp g₁, fun h0 => ?_⟩
          have := simple_nontrivial Q l
          rcases exists_ne (0 : (Q.simple l : Type)) with ⟨y, hy⟩
          rcases Q.projMap_surj l y with ⟨p, rfl⟩
          have hg10 : g₁ p = 0 := Subtype.ext (congr_arg (· p) h0)
          have := congr_arg (· p) hg₁
          simp [hg10] at this; exact hy this.symm
        have := Q.projCover_proj l
        obtain ⟨g, hg⟩ := Module.projective_lifting_property Msub.mkQ h₀
          (Submodule.Quotient.mk_surjective Msub)
        have hU0 : h₀.comp (rejectSub Q.simple Q.projCover l).subtype = 0 :=
          hom_filtered_std_eq_zero Q (t := {j | l < j}) (s := {j | ¬ l < j})
            (Set.disjoint_left.mpr fun _ (h1 : l < _) (h2 : ¬ l < _) => h2 h1)
            (Q.reject_filtered l) hCnlt _
        have hgM : ∀ u : ↥(rejectSub Q.simple Q.projCover l), g u.1 ∈ Msub := fun u => by
          rw [← Submodule.ker_mkQ Msub, LinearMap.mem_ker]
          exact (congr_arg (· u.1) hg).trans (congr_arg (· u) hU0)
        let g₁ : ↥(rejectSub Q.simple Q.projCover l) →ₗ[A] ↥Msub :=
          { toFun := fun u => ⟨g u.1, hgM u⟩, map_add' := fun _ _ => by ext; simp,
            map_smul' := fun _ _ => by ext; simp }
        let Φ' : X →ₗ[A] ↥Msub :=
          { toFun := fun x => ⟨Φ x, ⟨x, rfl⟩⟩, map_add' := fun _ _ => by ext; simp,
            map_smul' := fun _ _ => by ext; simp }
        obtain ⟨g₁_lift, hg₁_lift⟩ := lift_of_extVanishes Q hExtK Ksub.subtype Φ'
          Subtype.val_injective (fun ⟨_, hx⟩ => let ⟨x, hxx⟩ := hx; ⟨x, Subtype.ext hxx⟩)
          (by ext x; simp [Φ', Ksub, Subtype.ext_iff])
          (isFilteredBy_mono (Set.subset_univ _) (Q.reject_filtered l)) g₁
        obtain ⟨gtil, hgtil⟩ := hExtX l g₁_lift
        have hvan : rejectSub Q.simple Q.projCover l ≤ LinearMap.ker (g - Φ.comp gtil) :=
          fun u hu => by
            simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.coe_comp,
              Function.comp_apply, sub_eq_zero]
            have e1 : gtil u = g₁_lift ⟨u, hu⟩ := congr_arg (· ⟨u, hu⟩) hgtil
            have e2 : Φ (g₁_lift ⟨u, hu⟩) = g u :=
              congr_arg Subtype.val (congr_arg (· ⟨u, hu⟩) hg₁_lift)
            rw [e1, e2]
        let gbar := (rejectSub Q.simple Q.projCover l).liftQ (g - Φ.comp gtil) hvan
        have hgbar0 : gbar = 0 := by
          exact LinearMap.ext fun z => funext fun a =>
            congr_arg (· z) (hom_to_costd_eq_zero Q (s := {j | j ≤ l}) (not_le_of_gt hls)
              (stdMod_factors Q l) ((LinearMap.proj a).comp gbar))
        refine hh₀ (LinearMap.ext fun p => ?_)
        have hgp : g p = Φ (gtil p) := sub_eq_zero.mp
          (show gbar (Submodule.Quotient.mk p) = 0 by rw [hgbar0]; rfl)
        rw [← congr_arg (· p) hg]
        exact (Submodule.Quotient.mk_eq_zero Msub).mpr (hgp ▸ ⟨gtil p, rfl⟩)
      -- Step 4: Conclude by induction on `kRank K A ↥Ksub < kRank K A X`!
      have hΦsurj : Function.Surjective Φ := LinearMap.range_eq_top.mp hMtop
      have : Module.Finite A ↥Ksub := finite_sub K (A := A) X Ksub
      have hKlt : kRank K A ↥Ksub < n := by
        have hadd := kRank_add K X Ksub
        have eQ := Φ.quotKerEquivOfSurjective hΦsurj
        have : Nontrivial Nab := costd_nontrivial Q s
        have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
        have hntPi : Nontrivial (Fin d → Nab) := by
          have := costd_nontrivial Q s
          rcases exists_ne (0 : Nab) with ⟨z, hz⟩
          exact ⟨fun _ => z, 0, fun h => hz (congr_fun h ⟨0, hd_pos⟩)⟩
        have hntQ : Nontrivial (X ⧸ Ksub) := by
          rcases hntPi with ⟨v₁, v₂, hne⟩
          exact ⟨eQ.symm v₁, eQ.symm v₂, fun h => hne (eQ.symm.injective h)⟩
        have hpos : 0 < kRank K A (X ⧸ Ksub) :=
          @kRank_pos K _ A _ _ _ (X ⧸ Ksub) _ _ (Module.Finite.quotient A Ksub) hntQ
        omega
      exact isFilteredBy_exact Ksub.subtype Φ Subtype.val_injective hΦsurj
        (by simp [Ksub]) (ih _ hKlt ↥Ksub rfl hExtK)
        (isFilteredBy_pi (isFilteredBy_single (Set.mem_univ s) Nab (LinearEquiv.refl A Nab)))

/-- Universal extension step: kill `Ext¹(Δ(i), -)` while preserving `Ext¹(Δ(s), -) = 0` for all
`s` with `¬ s < i`. -/
lemma universal_ext_step (K : Type) [Field K] [Algebra K A] [Module.Finite K A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M]
    (hM : IsFilteredBy A (stdMod Q.simple Q.projCover) Set.univ M) (i : I) :
    ∃ (M' : Type) (_ : AddCommGroup M') (_ : Module A M') (_ : Module.Finite A M')
      (ι : M →ₗ[A] M') (d : ℕ) (π : M' →ₗ[A] (Fin d → stdMod Q.simple Q.projCover i)),
      Function.Injective ι ∧ Function.Surjective π ∧ LinearMap.ker π = LinearMap.range ι ∧
      IsFilteredBy A (stdMod Q.simple Q.projCover) Set.univ M' ∧
      ExtVanishes Q i M' ∧
      (∀ s : I, ¬ s < i → ExtVanishes Q s M → ExtVanishes Q s M') := by
  let Ui := rejectSub Q.simple Q.projCover i
  have : Module.Finite A ↥Ui := finite_sub K (A := A) (Q.projCover i) Ui
  let _ : Module K (↥Ui →ₗ[A] M) := mkHomK K ↥Ui M
  have : Module.Finite K (↥Ui →ₗ[A] M) := homK_finite K (A := A) ↥Ui M
  let b := Module.finBasis K (↥Ui →ₗ[A] M)
  let d := Module.finrank K (↥Ui →ₗ[A] M)
  let relMap : (Fin d → ↥Ui) →ₗ[A] M × (Fin d → (Q.projCover i : Type)) :=
    { toFun := fun u => (∑ a : Fin d, b a (u a), fun a => -(u a).1)
      map_add' := fun u v => by
        ext
        · simp [map_add, Finset.sum_add_distrib]
        · simp [add_comm]
      map_smul' := fun r u => by ext <;> simp [Finset.smul_sum] }
  let W := LinearMap.range relMap
  let M' := (M × (Fin d → (Q.projCover i : Type))) ⧸ W
  let ι : M →ₗ[A] M' := W.mkQ.comp (LinearMap.inl A M _)
  let π₀ : M × (Fin d → (Q.projCover i : Type)) →ₗ[A] (Fin d → stdMod Q.simple Q.projCover i) :=
    { toFun := fun p a => Ui.mkQ (p.2 a)
      map_add' := fun _ _ => by ext; simp, map_smul' := fun _ _ => by ext; simp }
  have hWker : W ≤ LinearMap.ker π₀ := by
    rintro _ ⟨u, rfl⟩; ext a; simp [π₀, relMap]
  let π : M' →ₗ[A] (Fin d → stdMod Q.simple Q.projCover i) := W.liftQ π₀ hWker
  have hι : Function.Injective ι := fun m₁ m₂ hm => by
    have : (m₁ - m₂, (0 : Fin d → (Q.projCover i : Type))) ∈ W :=
      (Submodule.Quotient.mk_eq_zero W).mp (by
        have h0 : ι (m₁ - m₂) = 0 := by rw [map_sub, hm, sub_self]
        exact h0)
    rcases this with ⟨u, hu⟩
    have hu0 : u = 0 := funext fun a => Subtype.ext (neg_eq_zero.mp
      (congr_fun (Prod.ext_iff.mp hu).2 a))
    subst hu0; exact sub_eq_zero.mp (by simpa [relMap] using (Prod.ext_iff.mp hu).1.symm)
  have hπ : Function.Surjective π := fun v =>
    ⟨W.mkQ (0, fun a => Classical.choose (Submodule.Quotient.mk_surjective Ui (v a))),
     funext fun a => Classical.choose_spec (Submodule.Quotient.mk_surjective Ui (v a))⟩
  have hex : LinearMap.ker π = LinearMap.range ι := by
    ext z; obtain ⟨⟨m, p⟩, rfl⟩ := Submodule.Quotient.mk_surjective W z
    simp only [LinearMap.mem_ker, LinearMap.mem_range, π, ι,
      LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply]
    refine ⟨fun hp => ?_, by rintro ⟨m₀, hm₀⟩; rw [← hm₀]; ext a; rfl⟩
    let u : Fin d → ↥Ui := fun a => ⟨p a, (Submodule.Quotient.mk_eq_zero _).mp (congr_fun hp a)⟩
    refine ⟨m + ∑ a : Fin d, b a (u a), (Submodule.Quotient.eq W).mpr ?_⟩
    exact ⟨u, by ext <;> simp [relMap, u]⟩
  have hM'filt : IsFilteredBy A (stdMod Q.simple Q.projCover) Set.univ M' :=
    isFilteredBy_exact ι π hι hπ hex hM
      (isFilteredBy_pi (isFilteredBy_single (Set.mem_univ i) _ (LinearEquiv.refl A _)))
  have hfactor : ∀ (s : I), ¬ s < i → ∀ h : ↥(rejectSub Q.simple Q.projCover s) →ₗ[A] M',
      ∃ h₀ : ↥(rejectSub Q.simple Q.projCover s) →ₗ[A] M, ι.comp h₀ = h := by
    intro s hnsi h
    have hπh : π.comp h = 0 := by
      ext u a
      exact congr_arg (· u) (hom_filtered_std_eq_zero Q
        (Set.disjoint_left.mpr fun _ (hl : s < _) (hli : _ ≤ i) => hnsi (lt_of_lt_of_le hl hli))
        (Q.reject_filtered s) (stdMod_factors Q i) ((LinearMap.proj a).comp (π.comp h)))
    have hmem : ∀ u, h u ∈ LinearMap.range ι := fun u => by
      rw [← hex, LinearMap.mem_ker]; exact congr_arg (· u) hπh
    let eι := LinearEquiv.ofInjective ι hι
    refine ⟨eι.symm.toLinearMap.comp
      ({ toFun := fun u => ⟨h u, hmem u⟩, map_add' := fun _ _ => by ext; simp,
         map_smul' := fun _ _ => by ext; simp } :
        ↥(rejectSub Q.simple Q.projCover s) →ₗ[A] ↥(LinearMap.range ι)), ?_⟩
    ext u; exact congr_arg Subtype.val (eι.apply_symm_apply ⟨h u, hmem u⟩)
  refine ⟨M', inferInstance, inferInstance, inferInstance, ι, d, π, hι, hπ, hex, hM'filt, ?_, ?_⟩
  · intro h
    obtain ⟨h₀, rfl⟩ := hfactor i (lt_irrefl i) h
    let c : Fin d → K := fun a => b.repr h₀ a
    let g : (Q.projCover i : Type) →ₗ[A] M' := W.mkQ.comp
      ({ toFun := fun x => (0, fun a => algebraMap K A (c a) • x)
         map_add' := fun _ _ => by ext <;> simp [smul_add]
         map_smul' := fun r x => by
           refine Prod.ext (by simp) (funext fun a => ?_)
           change algebraMap K A (c a) • (r • x) = r • (algebraMap K A (c a) • x)
           rw [← mul_smul, ← mul_smul, Algebra.commutes] } :
        (Q.projCover i : Type) →ₗ[A] M × (Fin d → (Q.projCover i : Type)))
    refine ⟨g, ?_⟩
    ext u
    have hsum : h₀ u = ∑ a : Fin d, algebraMap K A (c a) • b a u := by
      have h1 := congr_arg (· u) (b.sum_repr h₀).symm
      exact h1.trans (LinearMap.sum_apply _ _ _)
    change Submodule.Quotient.mk (p := W) (0, fun a => algebraMap K A (c a) • u.1) =
      Submodule.Quotient.mk (p := W) (h₀ u, 0)
    rw [eq_comm, Submodule.Quotient.eq]
    refine ⟨fun a => algebraMap K A (c a) • u, Prod.ext ?_ ?_⟩
    · simp [relMap, hsum]
    · ext a; simp [relMap]
  · intro s hnsi hExts h
    obtain ⟨h₀, rfl⟩ := hfactor s hnsi h
    obtain ⟨g₀, rfl⟩ := hExts h₀
    exact ⟨ι.comp g₀, rfl⟩

/-- Topological ordering of any finite poset `I` (maximal elements first). -/
lemma exists_topo_list :
    ∃ l : List I, (∀ i : I, i ∈ l) ∧
      ∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a < b → ¬ l[a] < l[b] := by
  classical
  suffices ∀ (S : Finset I), ∃ l : List I, (∀ i, i ∈ l ↔ i ∈ S) ∧
      ∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a < b → ¬ l[a] < l[b] by
    rcases this Finset.univ with ⟨l, hmem, hord⟩
    exact ⟨l, fun i => (hmem i).mpr (Finset.mem_univ i), hord⟩
  intro S
  induction hn : S.card generalizing S with
  | zero =>
      rw [Finset.card_eq_zero.mp hn]
      exact ⟨[], by simp, fun _ _ ha => by simp at ha⟩
  | succ k ih =>
      obtain ⟨m, hmmax⟩ := S.exists_maximal (Finset.card_pos.mp (by omega))
      have hmS : m ∈ S := hmmax.prop
      rcases ih (S.erase m) (by rw [Finset.card_erase_of_mem hmS]; omega) with ⟨l, hmem, hord⟩
      refine ⟨m :: l, fun i => by
          simp only [List.mem_cons, hmem, Finset.mem_erase]
          exact ⟨by rintro (rfl | ⟨_, h⟩) <;> assumption,
            fun h => if him : i = m then Or.inl him else Or.inr ⟨him, h⟩⟩, ?_⟩
      intro a b ha hb hab
      cases a with
      | zero =>
          cases b with
          | zero => omega
          | succ b =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              have hbl : l[b]'(by simp at hb; omega) ∈ S :=
                (Finset.mem_erase.mp ((hmem _).mp (List.getElem_mem _))).2
              exact fun hlt => not_lt_of_ge (hmmax.2 hbl (le_of_lt hlt)) hlt
      | succ a =>
          cases b with
          | zero => omega
          | succ b =>
              exact hord a b (by simp at ha; omega) (by simp at hb; omega) (by omega)

/-- Ringel's left `add(T)`-approximation in `F(Δ)`: every `Y ∈ F(Δ)` embeds into some
`T_Y ∈ F(Δ) ∩ F(∇)` with quotient `C_Y ∈ F(Δ)`. -/
lemma ringel_approx (K : Type) [Field K] [Algebra K A] [Module.Finite K A]
    (Y : FGModuleCat.{0} A) (hY : Q.inFDelta Y) :
    ∃ (TY : FGModuleCat.{0} A) (α : (Y : Type) →ₗ[A] (TY : Type)),
      Function.Injective α ∧ Q.inFDelta TY ∧ Q.inFNabla TY ∧
      IsFilteredBy A (stdMod Q.simple Q.projCover) Set.univ ((TY : Type) ⧸ LinearMap.range α) := by
  obtain ⟨l, hl_all, hl_ord⟩ := exists_topo_list (I := I)
  have hiter : ∀ (k : ℕ) (hk : k ≤ l.length),
      ∃ (Mk : Type) (_ : AddCommGroup Mk) (_ : Module A Mk) (_ : Module.Finite A Mk)
        (α : (Y : Type) →ₗ[A] Mk),
        Function.Injective α ∧
        IsFilteredBy A (stdMod Q.simple Q.projCover) Set.univ Mk ∧
        IsFilteredBy A (stdMod Q.simple Q.projCover) Set.univ (Mk ⧸ LinearMap.range α) ∧
        ∀ (a : ℕ) (ha : a < k), ExtVanishes Q (l[a]'(lt_of_lt_of_le ha hk)) Mk := by
    intro k
    induction k with
    | zero =>
        intro _
        refine ⟨(Y : Type), inferInstance, inferInstance, inferInstance, LinearMap.id,
          Function.injective_id, hY, ?_, fun _ ha => by omega⟩
        rw [LinearMap.range_id]
        have : Subsingleton ((Y : Type) ⧸ (⊤ : Submodule A (Y : Type))) :=
          Submodule.Quotient.subsingleton_iff.mpr rfl
        exact isFilteredBy_of_subsingleton _ _
    | succ k ih =>
        intro hk
        obtain ⟨Mk, _, _, _, α, hα, hMk, hCk, hExtk⟩ := ih (le_of_lt hk)
        obtain ⟨M', _, _, _, ι, d, π, hι, hπ, hex, hM', hExti, hExtpres⟩ :=
          universal_ext_step Q K Mk hMk (l[k]'hk)
        -- Quotient `M' ⧸ range (ι ∘ α)` sits in `0 → Mk ⧸ range α → M' ⧸ range (ι ∘ α) → Δ(l[k])^d → 0`!
        let R' := LinearMap.range (ι.comp α)
        let fQ : (Mk ⧸ LinearMap.range α) →ₗ[A] (M' ⧸ R') :=
          (LinearMap.range α).liftQ (R'.mkQ.comp ι) (by rintro _ ⟨y, rfl⟩; simp [R'])
        let gQ : (M' ⧸ R') →ₗ[A] (Fin d → stdMod Q.simple Q.projCover (l[k]'hk)) :=
          R'.liftQ π (by
            rintro _ ⟨y, rfl⟩
            exact LinearMap.mem_ker.mp (hex.symm ▸ ⟨α y, rfl⟩))
        have hfQ : Function.Injective fQ := fun z₁ z₂ hz => by
          obtain ⟨m₁, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
          obtain ⟨m₂, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
          rcases (Submodule.Quotient.eq _).mp hz with ⟨y, hy⟩
          rw [Submodule.Quotient.eq]
          exact ⟨y, hι (by simpa [map_sub] using hy)⟩
        have hgQ : Function.Surjective gQ := fun v =>
          let ⟨x, hx⟩ := hπ v; ⟨R'.mkQ x, hx⟩
        have hfgQ : LinearMap.ker gQ = LinearMap.range fQ := by
          ext z; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective R' z
          simp only [LinearMap.mem_ker, LinearMap.mem_range, gQ, Submodule.liftQ_apply]
          refine ⟨fun hx => ?_, ?_⟩
          · rcases (show x ∈ LinearMap.range ι from hex ▸ hx) with ⟨m, rfl⟩
            exact ⟨Submodule.Quotient.mk m, rfl⟩
          · rintro ⟨w, hw⟩
            obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ w
            change gQ (Submodule.Quotient.mk x) = 0
            rw [← hw]
            show π (ι m) = 0
            exact LinearMap.mem_ker.mp (hex.symm ▸ ⟨m, rfl⟩)
        have hC' : IsFilteredBy A (stdMod Q.simple Q.projCover) Set.univ (M' ⧸ R') :=
          isFilteredBy_exact fQ gQ hfQ hgQ hfgQ hCk
            (isFilteredBy_pi (isFilteredBy_single (Set.mem_univ _) _ (LinearEquiv.refl A _)))
        refine ⟨M', inferInstance, inferInstance, inferInstance, ι.comp α, hι.comp hα,
          hM', hC', fun a ha => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with halt | rfl
        · exact hExtpres _ (hl_ord a k (lt_trans halt hk) hk halt) (hExtk a halt)
        · exact hExti
  obtain ⟨TY, _, _, _, α, hα, hFd, hC, hExt⟩ := hiter l.length le_rfl
  have hExtAll : ∀ r : I, ExtVanishes Q r TY := fun r => by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (hl_all r)
    exact hExt a ha
  exact ⟨mkFG A TY, α, hα, hFd, inFNabla_of_extVanishes Q K TY hExtAll, hC⟩

/-! ### Part 1C: Quotient category `F(Δ) / T` exact congruence, additivity, and 4-lemma obstruction -/

lemma modTiltingRel_iff {T : FGModuleCat.{0} A} {X Y : Q.inFDelta.FullSubcategory}
    (f g : X ⟶ Y) :
    (Quotient.functor (Q.modTiltingRel T)).map f =
      (Quotient.functor (Q.modTiltingRel T)).map g ↔ Q.modTiltingRel T f g := by
  have hrefl : ∀ {U V} (h : U ⟶ V), Q.modTiltingRel T h h := fun h =>
    ⟨0, 0, 0, by simp⟩
  have hsymm : ∀ {U V} {h₁ h₂ : U ⟶ V}, Q.modTiltingRel T h₁ h₂ → Q.modTiltingRel T h₂ h₁ := by
    rintro U V h₁ h₂ ⟨m, u, v, huv⟩
    exact ⟨m, -u, v, by rw [LinearMap.comp_neg, ← huv, neg_sub]⟩
  have htrans : ∀ {U V} {h₁ h₂ h₃ : U ⟶ V},
      Q.modTiltingRel T h₁ h₂ → Q.modTiltingRel T h₂ h₃ → Q.modTiltingRel T h₁ h₃ := by
    rintro U V h₁ h₂ h₃ ⟨m₁, u₁, v₁, e₁⟩ ⟨m₂, u₂, v₂, e₂⟩
    refine ⟨m₁ + m₂,
      { toFun := fun x => Fin.addCases (u₁ x) (u₂ x)
        map_add' := fun x y => by ext j; refine Fin.addCases ?_ ?_ j <;> simp
        map_smul' := fun r x => by ext j; refine Fin.addCases ?_ ?_ j <;> simp },
      { toFun := fun w => v₁ (fun j => w (Fin.castAdd m₂ j)) + v₂ (fun j => w (Fin.natAdd m₁ j))
        map_add' := fun w₁ w₂ => by
          have e1 : (fun j => (w₁ + w₂) (Fin.castAdd m₂ j)) =
              (fun j => w₁ (Fin.castAdd m₂ j)) + (fun j => w₂ (Fin.castAdd m₂ j)) := rfl
          have e2 : (fun j => (w₁ + w₂) (Fin.natAdd m₁ j)) =
              (fun j => w₁ (Fin.natAdd m₁ j)) + (fun j => w₂ (Fin.natAdd m₁ j)) := rfl
          rw [e1, e2, map_add, map_add, add_add_add_comm]
        map_smul' := fun r w => by
          have e1 : (fun j => (r • w) (Fin.castAdd m₂ j)) =
              r • (fun j => w (Fin.castAdd m₂ j)) := rfl
          have e2 : (fun j => (r • w) (Fin.natAdd m₁ j)) =
              r • (fun j => w (Fin.natAdd m₁ j)) := rfl
          rw [e1, e2, map_smul, map_smul, RingHom.id_apply, smul_add] }, ?_⟩
    have hadd : h₁.hom.hom.hom - h₃.hom.hom.hom =
        (h₁.hom.hom.hom - h₂.hom.hom.hom) + (h₂.hom.hom.hom - h₃.hom.hom.hom) := by abel
    rw [hadd, e₁, e₂]; ext x; simp
  have hcomp : ∀ {U V W Z} (pre : U ⟶ V) {h₁ h₂ : V ⟶ W} (post : W ⟶ Z),
      Q.modTiltingRel T h₁ h₂ → Q.modTiltingRel T (pre ≫ h₁ ≫ post) (pre ≫ h₂ ≫ post) := by
    rintro U V W Z pre h₁ h₂ post ⟨m, u, v, huv⟩
    refine ⟨m, u.comp pre.hom.hom.hom, post.hom.hom.hom.comp v, ?_⟩
    ext x
    have := congr_arg (fun k => post.hom.hom.hom (k (pre.hom.hom.hom x))) huv
    simpa [map_sub] using this
  have : CategoryTheory.Congruence (Q.modTiltingRel T) :=
    { equivalence := ⟨hrefl, hsymm, htrans⟩
      comp_left := fun {_ _ _} pre {_ _} h => by simpa using hcomp pre (𝟙 _) h
      comp_right := fun {_ _ _ _ _} post h => by simpa using hcomp (𝟙 _) post h }
  exact Quotient.functor_map_eq_iff (Q.modTiltingRel T) f g

lemma modTiltingRel_of_inAdd {T : FGModuleCat.{0} A} {X Y : Q.inFDelta.FullSubcategory}
    (f : X ⟶ Y) (T₀ : FGModuleCat.{0} A) (hT₀ : InAdd T T₀)
    (u : (X.obj : Type) →ₗ[A] (T₀ : Type)) (v : (T₀ : Type) →ₗ[A] (Y.obj : Type))
    (hf : f.hom.hom.hom = v.comp u) :
    Q.modTiltingRel T f 0 := by
  rcases hT₀ with ⟨m, i, r, hir⟩
  refine ⟨m, i.comp u, v.comp r, ?_⟩
  ext x
  have h1 : f.hom.hom.hom x = v (u x) := congr_arg (· x) hf
  have h2 : r (i (u x)) = u x := congr_arg (· (u x)) hir
  change f.hom.hom.hom x - 0 = v (r (i (u x)))
  rw [sub_zero, h2, h1]

/-- Package an `A`-linear map between `F(Δ)` objects into a morphism of `F(Δ)`. -/
def mkFDeltaHom {X Y : Q.inFDelta.FullSubcategory} (f : (X.obj : Type) →ₗ[A] (Y.obj : Type)) :
    X ⟶ Y :=
  ObjectProperty.homMk (ObjectProperty.homMk (ModuleCat.ofHom f))

/-- Note: we don't even need `Functor.Additive`! Just preservation of zero morphisms!
Every equivalence `E : C ≌ D` between categories with zero objects preserves zero morphisms! -/
lemma fDeltaModTilting_hasZeroObject (T : FGModuleCat.{0} A) :
    Limits.HasZeroObject (Q.FDeltaModTilting T) := by
  have : Subsingleton (mkFG A PUnit : Type) := inferInstanceAs (Subsingleton PUnit)
  let Z0 : Q.inFDelta.FullSubcategory := ⟨mkFG A PUnit, isFilteredBy_of_subsingleton _ _⟩
  let F := Quotient.functor (Q.modTiltingRel T)
  refine ⟨F.obj Z0, fun Y => ⟨⟨⟨F.map (mkFDeltaHom Q 0)⟩, fun a => ?_⟩⟩,
    fun X => ⟨⟨⟨F.map (mkFDeltaHom Q 0)⟩, fun a => ?_⟩⟩⟩
  · obtain ⟨fa, rfl⟩ := F.map_surjective a
    exact (modTiltingRel_iff Q fa _).mpr ⟨0, 0, 0, by ext x; have h0 := fa.hom.hom.hom.map_zero; exact (sub_zero _).trans (show fa.hom.hom.hom x = 0 from Subsingleton.elim x 0 ▸ h0)⟩
  · obtain ⟨fa, rfl⟩ := F.map_surjective a
    exact (modTiltingRel_iff Q fa _).mpr ⟨0, 0, 0, by ext x; exact Subsingleton.elim _ _⟩

/-- **Main Universal Quasi-Hereditary Obstruction Theorem**:
If `FGModuleCat B` (for a nontrivial ring `B`) is equivalent to `F(Δ) / T` for a finite-dimensional
quasi-hereditary `K`-algebra `(A, I, ≤)` and characteristic tilting module `T`, then `B` admits a
nontrivial finitely generated projective module `M` every nonzero endomorphism of which is
bijective! -/
theorem exists_proj_divisionRing_end (K : Type) [Field K] (B : Type) [Ring B] [Nontrivial B]
    (h : IsRealisedAsFDeltaModTilting K B) :
    ∃ M : FGModuleCat.{0} B, Nontrivial M ∧ Module.Projective B M ∧
      ∀ f : (M : Type) →ₗ[B] (M : Type), f ≠ 0 → Function.Bijective f := by
  rcases h with ⟨A, hRA, hAlg, hFin, I, hFI, hPO, Q, T, hTilt, ⟨Eqv⟩⟩
  let _ := hRA; let _ := hAlg; have := hFin; let _ := hFI; let _ := hPO
  classical
  let F := Quotient.functor (Q.modTiltingRel T)
  have : Limits.HasZeroObject (Q.FDeltaModTilting T) := fDeltaModTilting_hasZeroObject Q T
  have : Subsingleton (mkFG A PUnit : Type) := inferInstanceAs (Subsingleton PUnit)
  let Z0 : Q.inFDelta.FullSubcategory := ⟨mkFG A PUnit, isFilteredBy_of_subsingleton _ _⟩
  -- Canonical zero morphism in `F(Δ) / T` agrees with `F.map (mkFDeltaHom Q 0)`!
  have hzero_isZero : Limits.IsZero (F.obj Z0) :=
    { unique_to := fun Y => ⟨⟨F.map (mkFDeltaHom Q 0)⟩, fun a => by
        obtain ⟨fa, rfl⟩ := F.map_surjective a
        exact (modTiltingRel_iff Q fa _).mpr ⟨0, 0, 0, by ext x; have h0 := fa.hom.hom.hom.map_zero; exact (sub_zero _).trans (show fa.hom.hom.hom x = 0 from Subsingleton.elim x 0 ▸ h0)⟩⟩
      unique_from := fun X => ⟨⟨F.map (mkFDeltaHom Q 0)⟩, fun a => by
        obtain ⟨fa, rfl⟩ := F.map_surjective a
        exact (modTiltingRel_iff Q fa _).mpr ⟨0, 0, 0, by ext; exact Subsingleton.elim _ _⟩⟩ }
  let zHom : ∀ X Y : Q.inFDelta.FullSubcategory, F.obj X ⟶ F.obj Y :=
    fun X Y => F.map (mkFDeltaHom Q 0)
  have hzHom_factor : ∀ X Y : Q.inFDelta.FullSubcategory,
      zHom X Y = F.map (mkFDeltaHom Q (X := X) (Y := Z0) 0) ≫
        F.map (mkFDeltaHom Q (X := Z0) (Y := Y) 0) := by
    intro X Y; rw [← F.map_comp]
    exact (modTiltingRel_iff Q _ _).mpr ⟨0, 0, 0, LinearMap.ext fun _ => sub_zero 0⟩
  have hEqv_zero : ∀ X Y : Q.inFDelta.FullSubcategory, Eqv.functor.map (zHom X Y) = 0 := by
    intro X Y
    rw [hzHom_factor, Functor.map_comp]
    have hinv0 : Limits.IsZero (Eqv.inverse.obj (Eqv.functor.obj (F.obj Z0))) :=
      hzero_isZero.of_iso (Eqv.unitIso.app (F.obj Z0)).symm
    have hZ : Limits.IsZero (Eqv.functor.obj (F.obj Z0)) :=
      { unique_to := fun W => ⟨⟨0⟩, fun a =>
          Eqv.inverse.map_injective (hinv0.eq_of_src _ _)⟩
        unique_from := fun W => ⟨⟨0⟩, fun a =>
          Eqv.inverse.map_injective (hinv0.eq_of_tgt _ _)⟩ }
    rw [hZ.eq_of_tgt (Eqv.functor.map (F.map (mkFDeltaHom Q (X := X) (Y := Z0) 0))) 0,
      Limits.zero_comp]
  -- **Lemma 1**: `J = {i : I | ¬ Nonempty (∇(i) ≃ₗ[A] S(i))}` is nonempty!
  let Jset : Finset I := Finset.univ.filter fun i =>
    ¬ Nonempty (costdMod Q.simple Q.injHull i ≃ₗ[A] (Q.simple i : Type))
  have hJne : Jset.Nonempty := by
    by_contra hJemp
    rw [Finset.not_nonempty_iff_eq_empty] at hJemp
    have hall : ∀ i : I, Nonempty ((Q.simple i : Type) ≃ₗ[A] costdMod Q.simple Q.injHull i) := by
      intro i
      have : ¬ (i ∈ Jset) := by rw [hJemp]; simp
      simp only [Jset, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at this
      exact let ⟨e⟩ := this; ⟨e.symm⟩
    -- Every `X ∈ F(Δ)` lies in `F(∇)`, hence in `add(T)`, so `𝟙 (F.obj X) = zHom X X`!
    have hkill : ∀ X : Q.inFDelta.FullSubcategory, 𝟙 (F.obj X) = zHom X X := fun X => by
      have hXnabla : Q.inFNabla X.obj :=
        isFilteredBy_congr (fun i _ => hall i) (isFilteredBy_simple_univ Q K X.obj)
      have hXadd : InAdd T X.obj := (hTilt X.obj).mpr ⟨X.property, hXnabla⟩
      rw [← F.map_id]
      exact (modTiltingRel_iff Q (𝟙 X) (mkFDeltaHom Q 0)).mpr
        (modTiltingRel_of_inAdd Q (𝟙 X) X.obj hXadd LinearMap.id LinearMap.id rfl)
    -- Contradicts `FGModuleCat B` having the nontrivial regular module `B`!
    let Bmod : FGModuleCat.{0} B := mkFG B B
    let X₀ : Q.inFDelta.FullSubcategory := (Eqv.inverse.obj Bmod).as
    have hFX₀ : F.obj X₀ = Eqv.inverse.obj Bmod := rfl
    let isoB : Eqv.functor.obj (F.obj X₀) ≅ Bmod :=
      Eqv.functor.mapIso (eqToIso hFX₀) ≪≫ Eqv.counitIso.app Bmod
    have hid0 : 𝟙 Bmod = 0 := by
      calc 𝟙 Bmod = isoB.inv ≫ 𝟙 (Eqv.functor.obj (F.obj X₀)) ≫ isoB.hom := by simp
        _ = isoB.inv ≫ Eqv.functor.map (zHom X₀ X₀) ≫ isoB.hom := by
            rw [← Eqv.functor.map_id, hkill X₀]
        _ = 0 := by rw [hEqv_zero, Limits.zero_comp, Limits.comp_zero]
    exact one_ne_zero (α := B) (congr_arg (fun f : Bmod ⟶ Bmod => f.hom.hom (1 : B)) hid0)
  -- Pick a maximal element `i₀ ∈ Jset`!
  obtain ⟨i₀, hi₀max⟩ := Jset.exists_maximal hJne
  have hi₀J : i₀ ∈ Jset := hi₀max.prop
  have hi₀_not : ¬ Nonempty (costdMod Q.simple Q.injHull i₀ ≃ₗ[A] (Q.simple i₀ : Type)) :=
    (Finset.mem_filter.mp hi₀J).2
  have hgt_iso : ∀ j : I, i₀ < j →
      Nonempty (costdMod Q.simple Q.injHull j ≃ₗ[A] (Q.simple j : Type)) := fun j hj => by
    by_contra hnot
    exact not_lt_of_ge (hi₀max.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩) (le_of_lt hj)) hj
  -- **Lemma 2**: `Hom_A(M, S(i₀)) = 0` for every `M ∈ F(∇)` (hence for `T^m`)!
  have hHom_costd_zero : ∀ (j : I) (φ : costdMod Q.simple Q.injHull j →ₗ[A] (Q.simple i₀ : Type)),
      φ = 0 := by
    intro j φ
    by_cases hij : i₀ ≤ j
    · rcases lt_or_eq_of_le hij with hlt | rfl
      · rcases hgt_iso j hlt with ⟨ej⟩
        have h0 := simple_hom_eq_zero Q (ne_of_gt hlt) (φ.comp ej.symm.toLinearMap)
        ext x; simpa using congr_arg (· (ej x)) h0
      · by_contra hφ
        have := Q.simple_isSimple i₀
        have hsurj : Function.Surjective φ := by
          rw [← LinearMap.range_eq_top]
          exact (eq_bot_or_eq_top (LinearMap.range φ)).resolve_left fun h =>
            hφ (LinearMap.range_eq_bot.mp h)
        have hinj : Function.Injective φ := by
          rw [← LinearMap.ker_eq_bot]
          by_contra hkne
          have hle := costdSoc_le_of_ne_bot Q i₀ hkne
          have h0 := hom_to_simple_eq_zero Q (s := {j | j < i₀}) (lt_irrefl i₀) (costd_quot_factors Q K i₀)
            ((costdSoc Q i₀).liftQ φ hle)
          exact hφ (LinearMap.ext fun x =>
            show (costdSoc Q i₀).liftQ φ hle (Submodule.Quotient.mk x) = 0 by rw [h0]; rfl)
        exact hi₀_not ⟨LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩
    · exact hom_to_simple_eq_zero Q (s := {j_1 | j_1 ≤ j}) hij (costdMod_factors Q K j) φ
  have hHom_FNabla_zero : ∀ (M : Type) [AddCommGroup M] [Module A M],
      IsFilteredBy A (costdMod Q.simple Q.injHull) Set.univ M →
      ∀ φ : M →ₗ[A] (Q.simple i₀ : Type), φ = 0 := fun M _ _ hM =>
    isFilteredBy_induction (fun X _ _ => ∀ φ : X →ₗ[A] (Q.simple i₀ : Type), φ = 0)
      (fun _ _ _ _ _ => Subsingleton.elim _ _)
      (fun j _ _ _ _ ⟨e⟩ φ => by
        have h0 := hHom_costd_zero j (φ.comp e.symm.toLinearMap)
        ext x; simpa using congr_arg (· (e x)) h0)
      (fun _ _ _ L ihL ihQ φ => by
        have hL : L ≤ LinearMap.ker φ := fun x hx =>
        show φ x = 0 from congr_arg (· ⟨x, hx⟩) (ihL (φ.comp L.subtype))
        have h0 := ihQ (L.liftQ φ hL)
        ext x; exact show L.liftQ φ hL (L.mkQ x) = 0 by rw [h0]; rfl)
      (fun _ _ _ _ _ _ e ih φ => by
        have h0 := ih (φ.comp e.toLinearMap)
        ext x; simpa using congr_arg (· (e.symm x)) h0) hM
  have hT_nabla : Q.inFNabla T :=
    ((hTilt T).mp ⟨1,
      { toFun := fun t _ => t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
      LinearMap.proj 0, rfl⟩).2
  have hHom_T_zero : ∀ (m : ℕ) (φ : (Fin m → (T : Type)) →ₗ[A] (Q.simple i₀ : Type)), φ = 0 :=
    fun m φ => hHom_FNabla_zero _ (isFilteredBy_pi hT_nabla) φ
  -- **Lemma 3**: `Pobj = P(i₀) ∈ F(Δ)` is nonzero and every epimorphism onto `F.obj Pobj` splits!
  let Pobj : Q.inFDelta.FullSubcategory := ⟨Q.projCover i₀, projCover_inFDelta Q i₀⟩
  have hP_ne_zero : 𝟙 (F.obj Pobj) ≠ zHom Pobj Pobj := by
    intro heq
    rw [← F.map_id] at heq
    rcases (modTiltingRel_iff Q _ _).mp heq with ⟨m, u, v, huv⟩
    have h0 := hHom_T_zero m ((Q.projMap i₀).hom.hom.comp v)
    have := simple_nontrivial Q i₀
    rcases exists_ne (0 : (Q.simple i₀ : Type)) with ⟨s, hs⟩
    rcases Q.projMap_surj i₀ s with ⟨p, rfl⟩
    have hp : p = v (u p) := by
      have h1 : p - 0 = v (u p) := congr_arg (· p) huv
      rwa [sub_zero] at h1
    have h2 : (Q.projMap i₀).hom.hom (v (u p)) = 0 := congr_arg (· (u p)) h0
    rw [hp, h2] at hs; exact hs rfl
  have hP_proj : ∀ (W : Q.FDeltaModTilting T) (g : W ⟶ F.obj Pobj), Epi g →
      ∃ sec : F.obj Pobj ⟶ W, sec ≫ g = 𝟙 (F.obj Pobj) := by
    intro W gbar hEpi
    rcases W with ⟨Y⟩
    change (F.obj Y ⟶ F.obj Pobj) at gbar
    obtain ⟨g, rfl⟩ := F.map_surjective gbar
    have hgsurj : Function.Surjective g.hom.hom.hom := by
      rw [← LinearMap.range_eq_top]
      by_contra hne
      have hle := le_ker_projMap_of_ne_top Q i₀ hne
      have hpg : ∀ y : (Y.obj : Type), (Q.projMap i₀).hom.hom (g.hom.hom.hom y) = 0 :=
        fun y => hle ⟨y, rfl⟩
      obtain ⟨TY, α, hα, hTYd, hTYn, hCY⟩ := ringel_approx Q K Y.obj Y.property
      have hTYadd : InAdd T TY := (hTilt TY).mpr ⟨hTYd, hTYn⟩
      -- Pushout `Z = (P(i₀) × TY) ⧸ {(g y, -α y)}`!
      let P0ty : Type := (Q.projCover i₀ : Type)
      let rel : (Y.obj : Type) →ₗ[A] P0ty × (TY : Type) :=
        { toFun := fun y => (g.hom.hom.hom y, -α y)
          map_add' := fun x₁ x₂ => Prod.ext (map_add _ x₁ x₂)
            (by change -α (x₁ + x₂) = -α x₁ + -α x₂; rw [map_add, neg_add])
          map_smul' := fun _ _ => by ext <;> simp }
      let R := LinearMap.range rel
      let Zty := (P0ty × (TY : Type)) ⧸ R
      let θ : P0ty →ₗ[A] Zty := R.mkQ.comp (LinearMap.inl A _ _)
      let θ' : (TY : Type) →ₗ[A] Zty := R.mkQ.comp (LinearMap.inr A _ _)
      let ρ : Zty →ₗ[A] ((TY : Type) ⧸ LinearMap.range α) :=
        R.liftQ ((LinearMap.range α).mkQ.comp (LinearMap.snd A _ _))
          (by rintro _ ⟨y, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨-y, map_neg α y⟩)
      have hθinj : Function.Injective θ := fun x₁ x₂ hx => by
        rcases (Submodule.Quotient.eq _).mp hx with ⟨y, hy⟩
        have hy0 : y = 0 := hα (by
          rw [map_zero]; exact neg_eq_zero.mp (by simpa [rel] using (Prod.ext_iff.mp hy).2))
        subst hy0; exact sub_eq_zero.mp (by simpa [rel] using (Prod.ext_iff.mp hy).1.symm)
      have hρsurj : Function.Surjective ρ := fun w => by
        obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ w
        exact ⟨R.mkQ (0, t), rfl⟩
      have hexZ : LinearMap.ker ρ = LinearMap.range θ := by
        ext z; obtain ⟨⟨x, t⟩, rfl⟩ := Submodule.Quotient.mk_surjective R z
        change Submodule.Quotient.mk (p := LinearMap.range α) t = 0 ↔
          ∃ x₀ : P0ty, Submodule.Quotient.mk (p := R) (x₀, 0) = Submodule.Quotient.mk (p := R) (x, t)
        rw [Submodule.Quotient.mk_eq_zero]
        refine ⟨?_, ?_⟩
        · rintro ⟨y, rfl⟩
          refine ⟨x + g.hom.hom.hom y, ?_⟩
          rw [Submodule.Quotient.eq]
          exact ⟨y, by ext <;> simp [rel]⟩
        · rintro ⟨x₀, hx₀⟩
          rcases (Submodule.Quotient.eq R).mp hx₀ with ⟨y, hy⟩
          exact ⟨y, neg_inj.mp (by simpa [rel] using (Prod.ext_iff.mp hy).2)⟩
      have hZd : IsFilteredBy A (stdMod Q.simple Q.projCover) Set.univ Zty :=
        isFilteredBy_exact θ ρ hθinj hρsurj hexZ (projCover_inFDelta Q i₀) hCY
      let Zobj : Q.inFDelta.FullSubcategory := ⟨mkFG A Zty, hZd⟩
      let toZ : Zty →ₗ[A] (Zobj.obj : Type) :=
        { toFun := fun z => z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let ofZ : (Zobj.obj : Type) →ₗ[A] Zty :=
        { toFun := fun z => z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      let θhom : Pobj ⟶ Zobj := mkFDeltaHom Q (toZ.comp θ)
      have hθg : F.map g ≫ F.map θhom = F.map g ≫ zHom Pobj Zobj := by
        rw [← F.map_comp, ← F.map_comp]
        refine (modTiltingRel_iff Q _ _).mpr ?_
        have hfac : (g ≫ θhom).hom.hom.hom = (toZ.comp θ').comp α := by
          ext y
          refine congr_arg toZ ((Submodule.Quotient.eq R).mpr ⟨y, Prod.ext ?_ ?_⟩)
          · change g.hom.hom.hom y = (g.hom.hom.hom y, (0 : (TY : Type))).1 - (0, α y).1
            exact (sub_zero _).symm
          · change -α y = ((g.hom.hom.hom y, (0 : (TY : Type))).2 - (0, α y).2)
            exact (zero_sub _).symm
        rcases modTiltingRel_of_inAdd Q (g ≫ θhom) TY hTYadd α (toZ.comp θ') hfac with
          ⟨m, u, v, huv⟩
        exact ⟨m, u, v, by simpa [mkFDeltaHom] using huv⟩
      have hθ0 : F.map θhom = zHom Pobj Zobj := (cancel_epi (F.map g)).mp hθg
      rcases (modTiltingRel_iff Q _ _).mp hθ0 with ⟨m, u, v, huv⟩
      let ψ : Zty →ₗ[A] (Q.simple i₀ : Type) :=
        R.liftQ ((Q.projMap i₀).hom.hom.comp (LinearMap.fst A _ _))
          (by rintro _ ⟨y, rfl⟩; simp [rel, hpg y])
      have hψv := hHom_T_zero m (ψ.comp (ofZ.comp v))
      have := simple_nontrivial Q i₀
      rcases exists_ne (0 : (Q.simple i₀ : Type)) with ⟨s, hs⟩
      rcases Q.projMap_surj i₀ s with ⟨p, rfl⟩
      have hp : θ p = ofZ (v (u p)) := by
        have h1 := congr_arg (fun f => ofZ (f p)) huv
        rw [LinearMap.sub_apply, map_sub] at h1
        have h2 : ofZ (θhom.hom.hom.hom p) = θ p := rfl
        have h3 : ofZ ((mkFDeltaHom Q (X := Pobj) (Y := Zobj) 0).hom.hom.hom p) = 0 := rfl
        rw [h2, h3, sub_zero] at h1
        exact h1
      have hps : (Q.projMap i₀).hom.hom p = ψ (θ p) := rfl
      exact hs (by rw [hps, hp]; exact congr_arg (· (u p)) hψv)
    have := Q.projCover_proj i₀
    obtain ⟨sec, hsec⟩ := Module.projective_lifting_property g.hom.hom.hom LinearMap.id hgsurj
    refine ⟨F.map (mkFDeltaHom Q sec), ?_⟩
    rw [← F.map_comp, ← F.map_id]
    refine (modTiltingRel_iff Q _ _).mpr ⟨0, 0, 0, ?_⟩
    ext x; simpa [mkFDeltaHom] using sub_eq_zero.mpr (congr_arg (· x) hsec)
  -- **Lemma 4**: `rejectSub i₀ = ⊥`, so `P(i₀) ≃ₗ[A] Δ(i₀)` and every nonzero endomorphism of
  -- `F.obj Pobj` is an isomorphism!
  have hU_bot : rejectSub Q.simple Q.projCover i₀ = ⊥ := by
    by_contra hne
    have : Nontrivial ↥(rejectSub Q.simple Q.projCover i₀) := by
      rcases (Submodule.ne_bot_iff _).mp hne with ⟨x, hx, hx0⟩
      exact ⟨⟨x, hx⟩, 0, fun h => hx0 (congr_arg Subtype.val h)⟩
    obtain ⟨j, (hj : i₀ < j), q, hq, _⟩ := isFilteredBy_exists_surj (Q.reject_filtered i₀)
    rcases hgt_iso j hj with ⟨ej⟩
    let η : ↥(rejectSub Q.simple Q.projCover i₀) →ₗ[A] costdMod Q.simple Q.injHull j :=
      ej.symm.toLinearMap.comp ((stdTop Q j).comp q)
    obtain ⟨gtil, hgtil⟩ := extVanishes_costd Q K i₀ j η
    let gS : (Q.projCover i₀ : Type) →ₗ[A] (Q.simple j : Type) := ej.toLinearMap.comp gtil
    have hgS0 : gS = 0 := by
      by_contra hneS
      have := Q.simple_isSimple j
      have hsurj : Function.Surjective gS := by
        rw [← LinearMap.range_eq_top]
        exact (eq_bot_or_eq_top (LinearMap.range gS)).resolve_left fun h =>
          hneS (LinearMap.range_eq_bot.mp h)
      have hkle : LinearMap.ker gS ≤ LinearMap.ker (Q.projMap i₀).hom.hom :=
        le_ker_projMap_of_ne_top Q i₀ fun h => hneS (LinearMap.ker_eq_top.mp h)
      let bar : (Q.simple j : Type) →ₗ[A] (Q.simple i₀ : Type) :=
        ((LinearMap.ker gS).liftQ (Q.projMap i₀).hom.hom hkle).comp
          (gS.quotKerEquivOfSurjective hsurj).symm.toLinearMap
      have hbar0 := simple_hom_eq_zero Q (ne_of_gt hj) bar
      have := simple_nontrivial Q i₀
      rcases exists_ne (0 : (Q.simple i₀ : Type)) with ⟨s, hs⟩
      rcases Q.projMap_surj i₀ s with ⟨p, rfl⟩
      have : bar (gS p) = (Q.projMap i₀).hom.hom p := by simp [bar]
      rw [hbar0, LinearMap.zero_apply] at this; exact hs this.symm
    have := simple_nontrivial Q j
    rcases exists_ne (0 : (Q.simple j : Type)) with ⟨s, hs⟩
    obtain ⟨u, hu⟩ := (stdTop_surj Q j).comp hq s
    have h1 : gS u.1 = s := by
      have hgt : gtil u.1 = η u := congr_arg (· u) hgtil
      change ej (gtil u.1) = s
      rw [hgt]; change ej (ej.symm (stdTop Q j (q u))) = s
      rw [ej.apply_symm_apply]; exact hu
    rw [hgS0, LinearMap.zero_apply] at h1; exact hs h1.symm
  have hP_div : ∀ α : F.obj Pobj ⟶ F.obj Pobj, α ≠ zHom Pobj Pobj → IsIso α := by
    intro α hα
    obtain ⟨f, rfl⟩ := F.map_surjective α
    have hf0 : f.hom.hom.hom ≠ 0 := fun h0 =>
      hα ((modTiltingRel_iff Q _ _).mpr ⟨0, 0, 0, by simp [h0, mkFDeltaHom]⟩)
    let eStd : (Q.projCover i₀ : Type) ≃ₗ[A] stdMod Q.simple Q.projCover i₀ :=
      (Submodule.quotEquivOfEqBot _ hU_bot).symm
    have hbij := stdMod_end_bijective Q K i₀ (f := eStd.toLinearMap.comp
      (f.hom.hom.hom.comp eStd.symm.toLinearMap)) fun h0 => hf0 (LinearMap.ext fun x =>
        eStd.injective (by simpa using congr_arg (· (eStd x)) h0))
    have hf_bij : Function.Bijective f.hom.hom.hom := by
      have : f.hom.hom.hom = eStd.symm.toLinearMap.comp
          ((eStd.toLinearMap.comp (f.hom.hom.hom.comp eStd.symm.toLinearMap)).comp
            eStd.toLinearMap) := by ext x; simp
      rw [this]; exact eStd.symm.bijective.comp (hbij.comp eStd.bijective)
    let finv := (LinearEquiv.ofBijective f.hom.hom.hom hf_bij).symm.toLinearMap
    refine ⟨F.map (mkFDeltaHom Q finv), ?_, ?_⟩
    · rw [← F.map_comp, ← F.map_id]
      refine (modTiltingRel_iff Q _ _).mpr ⟨0, 0, 0, ?_⟩
      exact LinearMap.ext fun x => sub_eq_zero.mpr
        ((LinearEquiv.ofBijective f.hom.hom.hom hf_bij).symm_apply_apply x)
    · rw [← F.map_comp, ← F.map_id]
      refine (modTiltingRel_iff Q _ _).mpr ⟨0, 0, 0, ?_⟩
      exact LinearMap.ext fun x => sub_eq_zero.mpr
        ((LinearEquiv.ofBijective f.hom.hom.hom hf_bij).apply_symm_apply x)
  -- Transport `F.obj Pobj` across `Eqv : F(Δ) / T ≌ FGModuleCat B`!
  let M : FGModuleCat.{0} B := Eqv.functor.obj (F.obj Pobj)
  have hMnt : Nontrivial M := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have hid0 : 𝟙 M = 0 := by ext x; exact Subsingleton.elim _ _
    rw [← Eqv.functor.map_id, ← hEqv_zero Pobj Pobj] at hid0
    exact hP_ne_zero (Eqv.functor.map_injective hid0)
  have hMproj : Module.Projective B M := by
    -- Pick a finite generating set of `M` to get a surjection `(Fin k → B) ↠ M` in `FGModuleCat B`!
    rcases (Module.Finite.fg_top (R := B) (M := M)) with ⟨S, hS⟩
    let eqvS := Fintype.equivFin ↥S
    let k := Fintype.card ↥S
    let freeM : FGModuleCat.{0} B := mkFG B (Fin k → B)
    let surjMap : (Fin k → B) →ₗ[B] (M : Type) :=
      { toFun := fun v => ∑ j : Fin k, v j • (eqvS.symm j).1
        map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun r _ => by simp [Finset.smul_sum, mul_smul] }
    have hsurj : Function.Surjective surjMap := fun m => by
      have hm : m ∈ Submodule.span B (S : Set M) := hS ▸ trivial
      refine Submodule.span_induction
        (fun s hs => ⟨fun j => if eqvS.symm j = ⟨s, hs⟩ then 1 else 0, by
          change (∑ j : Fin k, (if eqvS.symm j = ⟨s, hs⟩ then (1 : B) else 0) •
            (eqvS.symm j).1) = s
          rw [Finset.sum_eq_single (eqvS ⟨s, hs⟩)]
          · simp
          · intro j _ hj; rw [if_neg fun h => hj (eqvS.symm.injective (h.trans (eqvS.symm_apply_apply _).symm))]; simp
          · simp⟩)
        ⟨0, by simp [surjMap]⟩
        (fun _ _ _ _ ⟨v₁, h1⟩ ⟨v₂, h2⟩ => ⟨v₁ + v₂, by rw [map_add, h1, h2]⟩)
        (fun r _ _ ⟨v, hv⟩ => ⟨r • v, by rw [map_smul, hv]⟩) hm
    let πB : freeM ⟶ M := ObjectProperty.homMk (ModuleCat.ofHom surjMap)
    have hEpiB : Epi πB := ⟨fun {Z} a b hab => by
      ext m; obtain ⟨v, rfl⟩ := hsurj m
      exact congr_arg (fun t : freeM ⟶ Z => t.hom.hom v) hab⟩
    let gW : Eqv.inverse.obj freeM ⟶ F.obj Pobj :=
      Eqv.inverse.map πB ≫ (Eqv.unitIso.app (F.obj Pobj)).inv
    have : Epi (Eqv.inverse.map πB) := inferInstance
    have hEpiW : Epi gW := epi_comp _ _
    obtain ⟨secW, hsecW⟩ := hP_proj _ gW hEpiW
    let secB : M ⟶ freeM :=
      Eqv.functor.map secW ≫ Eqv.counitIso.hom.app freeM
    have hsecB : secB ≫ πB = 𝟙 M := by
      dsimp [secB]
      have hnat : Eqv.counitIso.hom.app freeM ≫ πB =
          Eqv.functor.map (Eqv.inverse.map πB) ≫ Eqv.counitIso.hom.app M :=
        (Eqv.counitIso.hom.naturality πB).symm
      have h1 : Eqv.inverse.map πB = gW ≫ (Eqv.unitIso.app (F.obj Pobj)).hom := by
        simp only [gW, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rw [Category.assoc, hnat, h1, Functor.map_comp, ← Category.assoc, ← Category.assoc,
        ← Functor.map_comp, hsecW, CategoryTheory.Functor.map_id, Category.id_comp]
      exact Eqv.functor_unitIso_comp (F.obj Pobj)
    have : Module.Projective B (freeM : Type) :=
      inferInstanceAs (Module.Projective B (Fin k → B))
    exact Module.Projective.of_split secB.hom.hom surjMap
      (LinearMap.ext fun m => congr_arg (fun t : M ⟶ M => t.hom.hom m) hsecB)
  refine ⟨M, hMnt, hMproj, fun f hf => ?_⟩
  let fB : M ⟶ M := ObjectProperty.homMk (ModuleCat.ofHom f)
  obtain ⟨α, hα⟩ : ∃ α : F.obj Pobj ⟶ F.obj Pobj, Eqv.functor.map α = fB :=
    ⟨Eqv.functor.preimage fB, Eqv.functor.map_preimage fB⟩
  have hα_ne : α ≠ zHom Pobj Pobj := fun h0 =>
    hf (LinearMap.ext fun m => by
      have : fB = 0 := hα.symm.trans (h0 ▸ hEqv_zero Pobj Pobj)
      exact congr_arg (fun t : M ⟶ M => t.hom.hom m) this)
  have : IsIso α := hP_div α hα_ne
  have : IsIso fB := hα ▸ inferInstance
  let gB := inv fB
  exact Function.bijective_iff_has_inverse.mpr ⟨gB.hom.hom,
    fun m => congr_arg (fun t : M ⟶ M => t.hom.hom m) (IsIso.hom_inv_id fB),
    fun m => congr_arg (fun t : M ⟶ M => t.hom.hom m) (IsIso.inv_hom_id fB)⟩

end QH

/-! ### Quiver basics, orientation flip, and nonzero corner elements -/

section QuiverBasics

variable (K : Type) [Field K] {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

noncomputable def pIdemp (src tgt : E → V) (v : V) : PreprojectiveAlgebra K src tgt :=
  RingQuot.mkAlgHom K (PreprojRel K src tgt) (FreeAlgebra.ι K (.idemp v))

noncomputable def pArr (src tgt : E → V) (x : E) : PreprojectiveAlgebra K src tgt :=
  RingQuot.mkAlgHom K (PreprojRel K src tgt) (FreeAlgebra.ι K (.arrow x))

noncomputable def pOp (src tgt : E → V) (x : E) : PreprojectiveAlgebra K src tgt :=
  RingQuot.mkAlgHom K (PreprojRel K src tgt) (FreeAlgebra.ι K (.opArrow x))

variable {K} {src tgt : E → V}

lemma pIdemp_sum : ∑ v : V, pIdemp K src tgt v = 1 := by
  simpa [pIdemp, map_sum] using
    RingQuot.mkAlgHom_rel K (PreprojRel.sum_idemp (K := K) (src := src) (tgt := tgt))

lemma pIdemp_mul (v w : V) :
    pIdemp K src tgt v * pIdemp K src tgt w = if v = w then pIdemp K src tgt v else 0 := by
  have h := RingQuot.mkAlgHom_rel K (PreprojRel.idemp_mul (K := K) (src := src) (tgt := tgt) v w)
  rw [map_mul] at h
  change (RingQuot.mkAlgHom K _) _ * (RingQuot.mkAlgHom K _) _ = _
  rw [h]; split_ifs <;> simp [pIdemp]

lemma pArr_tgt (x : E) : pIdemp K src tgt (tgt x) * pArr K src tgt x = pArr K src tgt x := by
  simpa [pIdemp, pArr, map_mul] using RingQuot.mkAlgHom_rel K (PreprojRel.arrow_tgt (K := K) x)

lemma pArr_src (x : E) : pArr K src tgt x * pIdemp K src tgt (src x) = pArr K src tgt x := by
  simpa [pIdemp, pArr, map_mul] using RingQuot.mkAlgHom_rel K (PreprojRel.arrow_src (K := K) x)

lemma pOp_src (x : E) : pIdemp K src tgt (src x) * pOp K src tgt x = pOp K src tgt x := by
  simpa [pIdemp, pOp, map_mul] using RingQuot.mkAlgHom_rel K (PreprojRel.opArrow_src (K := K) x)

lemma pOp_tgt (x : E) : pOp K src tgt x * pIdemp K src tgt (tgt x) = pOp K src tgt x := by
  simpa [pIdemp, pOp, map_mul] using RingQuot.mkAlgHom_rel K (PreprojRel.opArrow_tgt (K := K) x)

lemma pMesh :
    ∑ x : E, (pOp K src tgt x * pArr K src tgt x - pArr K src tgt x * pOp K src tgt x) = 0 := by
  simpa [pArr, pOp, map_sum, map_sub, map_mul] using
    RingQuot.mkAlgHom_rel K (PreprojRel.mesh (K := K) (src := src) (tgt := tgt))

lemma pIdemp_mul_pArr (v : V) (x : E) :
    pIdemp K src tgt v * pArr K src tgt x = if v = tgt x then pArr K src tgt x else 0 := by
  by_cases h : v = tgt x
  · subst h; simp [pArr_tgt]
  · rw [← pArr_tgt x, ← mul_assoc, pIdemp_mul, if_neg h, zero_mul, if_neg h]

lemma pIdemp_mul_pOp (v : V) (x : E) :
    pIdemp K src tgt v * pOp K src tgt x = if v = src x then pOp K src tgt x else 0 := by
  by_cases h : v = src x
  · subst h; simp [pOp_src]
  · rw [← pOp_src x, ← mul_assoc, pIdemp_mul, if_neg h, zero_mul, if_neg h]

lemma pMesh_at (v : V) :
    (∑ x : E, if src x = v then pOp K src tgt x * pArr K src tgt x else 0) =
    (∑ x : E, if tgt x = v then pArr K src tgt x * pOp K src tgt x else 0) := by
  have h : pIdemp K src tgt v *
      (∑ x : E, (pOp K src tgt x * pArr K src tgt x - pArr K src tgt x * pOp K src tgt x)) = 0 := by
    rw [pMesh, mul_zero]
  rw [Finset.mul_sum] at h
  have h2 : (∑ x : E, ((if src x = v then pOp K src tgt x * pArr K src tgt x else 0) -
      (if tgt x = v then pArr K src tgt x * pOp K src tgt x else 0))) = 0 := by
    refine (Finset.sum_congr rfl fun x _ => ?_).trans h
    rw [mul_sub, ← mul_assoc, ← mul_assoc, pIdemp_mul_pOp, pIdemp_mul_pArr]
    simp only [ite_mul, zero_mul, eq_comm]
  rw [Finset.sum_sub_distrib, sub_eq_zero] at h2
  exact h2

noncomputable def preprojLift {R : Type*} [Ring R] [Algebra K R]
    (fe : V → R) (fa fb : E → R)
    (hsum : ∑ v : V, fe v = 1)
    (hmul : ∀ v w, fe v * fe w = if v = w then fe v else 0)
    (hat : ∀ x, fe (tgt x) * fa x = fa x)
    (has : ∀ x, fa x * fe (src x) = fa x)
    (hbs : ∀ x, fe (src x) * fb x = fb x)
    (hbt : ∀ x, fb x * fe (tgt x) = fb x)
    (hmesh : ∑ x : E, (fb x * fa x - fa x * fb x) = 0) :
    PreprojectiveAlgebra K src tgt →ₐ[K] R :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (fun g => match g with
      | .idemp v => fe v
      | .arrow x => fa x
      | .opArrow x => fb x), by
      intro s t hr
      cases hr with
      | sum_idemp => simp [map_sum, hsum]
      | idemp_mul v w => simp only [map_mul, FreeAlgebra.lift_ι_apply, hmul]; split_ifs <;> simp
      | arrow_tgt x => simp [hat]
      | arrow_src x => simp [has]
      | opArrow_src x => simp [hbs]
      | opArrow_tgt x => simp [hbt]
      | mesh => simpa [map_sum, map_sub, map_mul] using hmesh⟩

@[simp] lemma preprojLift_idemp {R : Type*} [Ring R] [Algebra K R]
    (fe : V → R) (fa fb : E → R) (h1 h2 h3 h4 h5 h6 h7) (v : V) :
    preprojLift (K := K) (src := src) (tgt := tgt) fe fa fb h1 h2 h3 h4 h5 h6 h7
      (pIdemp K src tgt v) = fe v := by
  simp [preprojLift, pIdemp]

@[simp] lemma preprojLift_arr {R : Type*} [Ring R] [Algebra K R]
    (fe : V → R) (fa fb : E → R) (h1 h2 h3 h4 h5 h6 h7) (x : E) :
    preprojLift (K := K) (src := src) (tgt := tgt) fe fa fb h1 h2 h3 h4 h5 h6 h7
      (pArr K src tgt x) = fa x := by
  simp [preprojLift, pArr]

@[simp] lemma preprojLift_op {R : Type*} [Ring R] [Algebra K R]
    (fe : V → R) (fa fb : E → R) (h1 h2 h3 h4 h5 h6 h7) (x : E) :
    preprojLift (K := K) (src := src) (tgt := tgt) fe fa fb h1 h2 h3 h4 h5 h6 h7
      (pOp K src tgt x) = fb x := by
  simp [preprojLift, pOp]

noncomputable def augHom (K : Type) [Field K] (src tgt : E → V) :
    PreprojectiveAlgebra K src tgt →ₐ[K] (V → K) :=
  preprojLift (fun v w => if v = w then 1 else 0) (fun _ => 0) (fun _ => 0)
    (by ext w; simp [Finset.sum_ite_eq'])
    (by intro v w; ext u
        rcases eq_or_ne v w with rfl | hvw
        · by_cases hvu : v = u <;> simp [hvu]
        · rcases eq_or_ne v u with rfl | hvu
          · simp [hvw, Ne.symm hvw]
          · simp [hvw, hvu])
    (by simp) (by simp) (by simp) (by simp) (by simp)

lemma preproj_nontrivial [Nonempty V] : Nontrivial (PreprojectiveAlgebra K src tgt) := by
  rcases ‹Nonempty V› with ⟨v₀⟩
  refine ⟨1, 0, fun h => zero_ne_one (α := K) ?_⟩
  have := congr_arg (fun z => augHom K src tgt z v₀) h
  simpa using this.symm

lemma mem_ker_augHom_decomp (z : PreprojectiveAlgebra K src tgt) :
    augHom K src tgt
      (z - ∑ v : V, algebraMap K _ (augHom K src tgt z v) * pIdemp K src tgt v) = 0 := by
  ext w
  simp [augHom, map_sub, map_sum, Algebra.algebraMap_eq_smul_one, Finset.sum_ite_eq']

/-- Flipping any subset of edge orientations preserves `PreprojectiveAlgebra` up to `K`-algebra
isomorphism. -/
lemma preproj_algHom_ext {R : Type*} [Ring R] [Algebra K R]
    {f g : PreprojectiveAlgebra K src tgt →ₐ[K] R}
    (he : ∀ v, f (pIdemp K src tgt v) = g (pIdemp K src tgt v))
    (ha : ∀ x, f (pArr K src tgt x) = g (pArr K src tgt x))
    (hb : ∀ x, f (pOp K src tgt x) = g (pOp K src tgt x)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext gen
  cases gen with
  | idemp v => exact he v
  | arrow x => exact ha x
  | opArrow x => exact hb x

lemma preproj_mul_neg (a b : PreprojectiveAlgebra K src tgt) : a * (-b) = -(a * b) := mul_neg a b
lemma preproj_neg_mul (a b : PreprojectiveAlgebra K src tgt) : (-a) * b = -(a * b) := neg_mul a b

noncomputable def preprojFlipEquiv (src₁ tgt₁ src₂ tgt₂ : E → V)
    (h : ∀ x, (src₁ x = src₂ x ∧ tgt₁ x = tgt₂ x) ∨ (src₁ x = tgt₂ x ∧ tgt₁ x = src₂ x)) :
    PreprojectiveAlgebra K src₁ tgt₁ ≃ₐ[K] PreprojectiveAlgebra K src₂ tgt₂ := by
  classical
  let P : E → Prop := fun x => src₁ x = src₂ x ∧ tgt₁ x = tgt₂ x
  have hneg : ∀ x, ¬ P x → src₁ x = tgt₂ x ∧ tgt₁ x = src₂ x := fun x hx =>
    (h x).resolve_left hx
  let toFun : PreprojectiveAlgebra K src₁ tgt₁ →ₐ[K] PreprojectiveAlgebra K src₂ tgt₂ :=
    preprojLift (pIdemp K src₂ tgt₂)
      (fun x => if P x then pArr K src₂ tgt₂ x else pOp K src₂ tgt₂ x)
      (fun x => if P x then pOp K src₂ tgt₂ x else -pArr K src₂ tgt₂ x)
      pIdemp_sum pIdemp_mul
      (fun x => by by_cases hx : P x
                   · simp [hx, hx.2, pArr_tgt]
                   · simp [hx, (hneg x hx).2, pOp_src])
      (fun x => by by_cases hx : P x
                   · simp [hx, hx.1, pArr_src]
                   · simp [hx, (hneg x hx).1, pOp_tgt])
      (fun x => by by_cases hx : P x
                   · rw [if_pos hx, hx.1, pOp_src]
                   · rw [if_neg hx, preproj_mul_neg, (hneg x hx).1, pArr_tgt])
      (fun x => by by_cases hx : P x
                   · rw [if_pos hx, hx.2, pOp_tgt]
                   · rw [if_neg hx, preproj_neg_mul, (hneg x hx).2, pArr_src])
      (by refine (Finset.sum_congr rfl fun x _ => ?_).trans
            (pMesh (K := K) (src := src₂) (tgt := tgt₂))
          by_cases hx : P x
          · rw [if_pos hx, if_pos hx]
          · rw [if_neg hx, if_neg hx, preproj_neg_mul, preproj_mul_neg, sub_neg_eq_add]; abel)
  let invFun : PreprojectiveAlgebra K src₂ tgt₂ →ₐ[K] PreprojectiveAlgebra K src₁ tgt₁ :=
    preprojLift (pIdemp K src₁ tgt₁)
      (fun x => if P x then pArr K src₁ tgt₁ x else -pOp K src₁ tgt₁ x)
      (fun x => if P x then pOp K src₁ tgt₁ x else pArr K src₁ tgt₁ x)
      pIdemp_sum pIdemp_mul
      (fun x => by by_cases hx : P x
                   · rw [if_pos hx, ← hx.2, pArr_tgt]
                   · rw [if_neg hx, preproj_mul_neg, ← (hneg x hx).1, pOp_src])
      (fun x => by by_cases hx : P x
                   · rw [if_pos hx, ← hx.1, pArr_src]
                   · rw [if_neg hx, preproj_neg_mul, ← (hneg x hx).2, pOp_tgt])
      (fun x => by by_cases hx : P x
                   · simp [hx, ← hx.1, pOp_src]
                   · simp [hx, ← (hneg x hx).2, pArr_tgt])
      (fun x => by by_cases hx : P x
                   · simp [hx, ← hx.2, pOp_tgt]
                   · simp [hx, ← (hneg x hx).1, pArr_src])
      (by refine (Finset.sum_congr rfl fun x _ => ?_).trans
            (pMesh (K := K) (src := src₁) (tgt := tgt₁))
          by_cases hx : P x
          · rw [if_pos hx, if_pos hx]
          · rw [if_neg hx, if_neg hx, preproj_mul_neg, preproj_neg_mul, sub_neg_eq_add]; abel)
  refine AlgEquiv.ofAlgHom toFun invFun ?_ ?_
  · refine preproj_algHom_ext (fun v => by simp [toFun, invFun])
      (fun x => by by_cases hx : P x <;> simp [toFun, invFun, hx])
      (fun x => by by_cases hx : P x <;> simp [toFun, invFun, hx])
  · refine preproj_algHom_ext (fun v => by simp [toFun, invFun])
      (fun x => by by_cases hx : P x <;> simp [toFun, invFun, hx])
      (fun x => by by_cases hx : P x <;> simp [toFun, invFun, hx])

/-- Rank-1 block operator `V → K × K` moving from coordinate `u` to coordinate `w` via `L`. -/
def blockOp (K : Type) [Field K] {V : Type} [DecidableEq V] (u w : V)
    (L : K × K →ₗ[K] K × K) : Module.End K (V → K × K) where
  toFun f z := if z = w then L (f u) else 0
  map_add' f g := by ext z <;> by_cases h : z = w <;> simp [h]
  map_smul' c f := by ext z <;> by_cases h : z = w <;> simp [h]

lemma blockOp_mul {u₁ w₁ u₂ w₂ : V} (L₁ L₂ : K × K →ₗ[K] K × K) :
    blockOp K u₂ w₂ L₂ * blockOp K u₁ w₁ L₁ =
      if u₂ = w₁ then blockOp K u₁ w₂ (L₂.comp L₁) else 0 := by
  by_cases h : u₂ = w₁
  · subst h; ext f z <;> simp [blockOp, Module.End.mul_apply]
  · ext f z <;> simp [blockOp, Module.End.mul_apply, h]

lemma blockOp_id_sum : ∑ v : V, blockOp K v v LinearMap.id = 1 := by
  ext f z <;> simp [blockOp, Finset.sum_ite_eq]

/-- Linear maps on `K × K` used in the `A_3` and `D_m` representations. -/
def lm12 (K : Type) [Field K] : K × K →ₗ[K] K × K :=
  (LinearMap.inr K K K).comp (LinearMap.fst K K K)

def lm11 (K : Type) [Field K] : K × K →ₗ[K] K × K :=
  (LinearMap.inl K K K).comp (LinearMap.fst K K K)

def lm22 (K : Type) [Field K] : K × K →ₗ[K] K × K :=
  (LinearMap.inr K K K).comp (LinearMap.snd K K K)

/-- Criterion 1 (degree `≥ 2`): if two distinct edges `x₁ ≠ x₂` both touch `v`, then `e_v J e_v`
contains a nonzero element. -/
lemma exists_corner_deg2 [DecidableEq E] (v : V) (x₁ x₂ : E) (h12 : x₁ ≠ x₂)
    (h1 : src x₁ = v ∨ tgt x₁ = v) (h2 : src x₂ = v ∨ tgt x₂ = v) :
    ∃ z : PreprojectiveAlgebra K src tgt,
      augHom K src tgt z = 0 ∧ pIdemp K src tgt v * z = z ∧ z * pIdemp K src tgt v = z ∧ z ≠ 0 := by
  -- Orient x1 and x2 to have tgt = v (flipping if needed).
  let fa : E → Module.End K (V → K × K) := fun x =>
    if x = x₁ then
      if tgt x₁ = v then blockOp K (src x₁) (tgt x₁) (lm12 K)
      else blockOp K (src x₁) (tgt x₁) (lm11 K)
    else if x = x₂ then
      if tgt x₂ = v then blockOp K (src x₂) (tgt x₂) (-lm12 K)
      else blockOp K (src x₂) (tgt x₂) (lm11 K)
    else 0
  let fb : E → Module.End K (V → K × K) := fun x =>
    if x = x₁ then
      if tgt x₁ = v then blockOp K (tgt x₁) (src x₁) (lm11 K)
      else blockOp K (tgt x₁) (src x₁) (-lm12 K)
    else if x = x₂ then
      if tgt x₂ = v then blockOp K (tgt x₂) (src x₂) (lm11 K)
      else blockOp K (tgt x₂) (src x₂) (lm12 K)
    else 0
  have hbo0 : ∀ u w : V, blockOp K u w (0 : K × K →ₗ[K] K × K) = 0 := fun u w => by
    apply LinearMap.ext; intro f; ext z <;> simp [blockOp]
  have hbon : ∀ (u w : V) (L : K × K →ₗ[K] K × K), blockOp K u w (-L) = -blockOp K u w L :=
    fun u w L => by apply LinearMap.ext; intro f; ext z <;> by_cases h : z = w <;> simp [blockOp, h]
  have hc1 : (lm11 K).comp (lm12 K) = 0 := by
    apply LinearMap.ext; rintro ⟨a, b⟩; ext <;> simp [lm11, lm12]
  have hc2 : (lm12 K).comp (lm11 K) = lm12 K := by
    apply LinearMap.ext; rintro ⟨a, b⟩; ext <;> simp [lm11, lm12]
  have hfa1 : fa x₁ = if tgt x₁ = v then blockOp K (src x₁) (tgt x₁) (lm12 K)
      else blockOp K (src x₁) (tgt x₁) (lm11 K) := if_pos rfl
  have hfb1 : fb x₁ = if tgt x₁ = v then blockOp K (tgt x₁) (src x₁) (lm11 K)
      else blockOp K (tgt x₁) (src x₁) (-lm12 K) := if_pos rfl
  have hfa2 : fa x₂ = if tgt x₂ = v then blockOp K (src x₂) (tgt x₂) (-lm12 K)
      else blockOp K (src x₂) (tgt x₂) (lm11 K) := by dsimp [fa]; rw [if_neg h12.symm, if_pos rfl]
  have hfb2 : fb x₂ = if tgt x₂ = v then blockOp K (tgt x₂) (src x₂) (lm11 K)
      else blockOp K (tgt x₂) (src x₂) (lm12 K) := by dsimp [fb]; rw [if_neg h12.symm, if_pos rfl]
  have hterm : ∀ x : E, fb x * fa x - fa x * fb x =
      if x = x₁ then -blockOp K v v (lm12 K)
      else if x = x₂ then blockOp K v v (lm12 K)
      else 0 := by
    intro x
    by_cases hx1 : x = x₁
    · rw [hx1, if_pos rfl, hfa1, hfb1]
      by_cases ht1 : tgt x₁ = v
      · rw [if_pos ht1, if_pos ht1, blockOp_mul, if_pos rfl, blockOp_mul, if_pos rfl,
          hc1, hc2, hbo0, zero_sub, ht1]
      · have hs1 : src x₁ = v := h1.resolve_right ht1
        rw [if_neg ht1, if_neg ht1, blockOp_mul, if_pos rfl, blockOp_mul, if_pos rfl,
          LinearMap.neg_comp, LinearMap.comp_neg, hc2, hc1, neg_zero, hbo0, sub_zero, hbon, hs1]
    · rw [if_neg hx1]
      by_cases hx2 : x = x₂
      · rw [hx2, if_pos rfl, hfa2, hfb2]
        by_cases ht2 : tgt x₂ = v
        · rw [if_pos ht2, if_pos ht2, blockOp_mul, if_pos rfl, blockOp_mul, if_pos rfl,
            LinearMap.comp_neg, LinearMap.neg_comp, hc1, hc2, neg_zero, hbo0, hbon, zero_sub,
            neg_neg, ht2]
        · have hs2 : src x₂ = v := h2.resolve_right ht2
          rw [if_neg ht2, if_neg ht2, blockOp_mul, if_pos rfl, blockOp_mul, if_pos rfl,
            hc2, hc1, hbo0, sub_zero, hs2]
      · simp [fa, fb, hx1, hx2]
  have hfa_sp : ∀ x, ∃ L, fa x = blockOp K (src x) (tgt x) L := fun x => by
    dsimp only [fa]
    by_cases hx1 : x = x₁
    · rw [hx1, if_pos rfl]; split_ifs <;> exact ⟨_, rfl⟩
    · rw [if_neg hx1]
      by_cases hx2 : x = x₂
      · rw [hx2, if_pos rfl]; split_ifs <;> exact ⟨_, rfl⟩
      · rw [if_neg hx2]; exact ⟨0, (hbo0 _ _).symm⟩
  have hfb_sp : ∀ x, ∃ L, fb x = blockOp K (tgt x) (src x) L := fun x => by
    dsimp only [fb]
    by_cases hx1 : x = x₁
    · rw [hx1, if_pos rfl]; split_ifs <;> exact ⟨_, rfl⟩
    · rw [if_neg hx1]
      by_cases hx2 : x = x₂
      · rw [hx2, if_pos rfl]; split_ifs <;> exact ⟨_, rfl⟩
      · rw [if_neg hx2]; exact ⟨0, (hbo0 _ _).symm⟩
  let ρ : PreprojectiveAlgebra K src tgt →ₐ[K] Module.End K (V → K × K) :=
    preprojLift (fun w => blockOp K w w LinearMap.id) fa fb
      blockOp_id_sum
      (fun v₁ v₂ => by rw [blockOp_mul]; split_ifs with h <;> [simp [h]; rfl])
      (fun x => by rcases hfa_sp x with ⟨L, hL⟩; rw [hL, blockOp_mul, if_pos rfl]; rfl)
      (fun x => by rcases hfa_sp x with ⟨L, hL⟩; rw [hL, blockOp_mul, if_pos rfl]; rfl)
      (fun x => by rcases hfb_sp x with ⟨L, hL⟩; rw [hL, blockOp_mul, if_pos rfl]; rfl)
      (fun x => by rcases hfb_sp x with ⟨L, hL⟩; rw [hL, blockOp_mul, if_pos rfl]; rfl)
      (by
        let g : E → Module.End K (V → K × K) := fun x => fb x * fa x - fa x * fb x
        have : (∑ x : E, g x) = g x₁ + g x₂ := by
          rw [← Finset.sum_pair h12]
          refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          show fb x * fa x - fa x * fb x = 0
          rw [hterm, if_neg hx.1, if_neg hx.2]
        show (∑ x : E, g x) = 0
        rw [this]; dsimp only [g]
        rw [hterm, if_pos rfl, hterm, if_neg h12.symm, if_pos rfl, neg_add_cancel])
  by_cases ht1 : tgt x₁ = v
  · refine ⟨pArr K src tgt x₁ * pOp K src tgt x₁, ?_, ?_, ?_, ?_⟩
    · simp [augHom]
    · rw [← mul_assoc, ← ht1, pArr_tgt]
    · rw [mul_assoc, ← ht1, pOp_tgt]
    · intro hz
      have h0 := congr_arg (fun T => (T (fun _ => (1, 0)) v).2) (congr_arg ρ hz)
      simp only [ρ, map_mul, preprojLift_arr, preprojLift_op, map_zero] at h0
      rw [hfa1, hfb1, if_pos ht1, if_pos ht1, blockOp_mul, if_pos rfl, hc2, ht1] at h0
      simp [blockOp, lm12] at h0
  · have hs1 : src x₁ = v := h1.resolve_right ht1
    refine ⟨pOp K src tgt x₁ * pArr K src tgt x₁, ?_, ?_, ?_, ?_⟩
    · simp [augHom]
    · rw [← mul_assoc, ← hs1, pOp_src]
    · rw [mul_assoc, ← hs1, pArr_src]
    · intro hz
      have h0 := congr_arg (fun T => (T (fun _ => (1, 0)) v).2) (congr_arg ρ hz)
      simp only [ρ, map_mul, preprojLift_arr, preprojLift_op, map_zero] at h0
      rw [hfa1, hfb1, if_neg ht1, if_neg ht1, blockOp_mul, if_pos rfl, LinearMap.neg_comp, hc2,
        hbon, hs1] at h0
      simp [blockOp, lm12] at h0

/-- Criterion 2 (leaf connected to branch): given a path `v_0 - v_1 - ... - v_k` (`k ≥ 1`) along
edges `ep 0, ..., ep (k - 1)` with `src (ep t) = v t`, `tgt (ep t) = v (t + 1)`, plus two distinct
branch edges `e₁ ≠ e₂` with `src e₁ = v k`, `src e₂ = v k`, all pairwise distinct from `ep t`,
`e_{v 0} J e_{v 0}` contains a nonzero element. -/
lemma exists_corner_branch_path [DecidableEq E] {k : ℕ} (hk : 1 ≤ k)
    (v : Fin (k + 1) → V) (ep : Fin k → E) (e₁ e₂ : E)
    (hep_inj : Function.Injective ep)
    (hep_s : ∀ t : Fin k, src (ep t) = v t.castSucc)
    (hep_t : ∀ t : Fin k, tgt (ep t) = v t.succ)
    (he1_s : src e₁ = v (Fin.last k)) (he2_s : src e₂ = v (Fin.last k))
    (he12 : e₁ ≠ e₂) (he1p : ∀ t, ep t ≠ e₁) (he2p : ∀ t, ep t ≠ e₂) :
    ∃ z : PreprojectiveAlgebra K src tgt,
      augHom K src tgt z = 0 ∧ pIdemp K src tgt (v 0) * z = z ∧
        z * pIdemp K src tgt (v 0) = z ∧ z ≠ 0 := by
  classical
  let fa : E → Module.End K (V → K × K) := fun x =>
    if (∃ t, ep t = x) then blockOp K (src x) (tgt x) (lm11 K)
    else if x = e₁ then blockOp K (src e₁) (tgt e₁) (lm11 K)
    else if x = e₂ then blockOp K (src e₂) (tgt e₂) (lm11 K)
    else 0
  let fb : E → Module.End K (V → K × K) := fun x =>
    if (∃ t, ep t = x) then blockOp K (tgt x) (src x) (lm22 K)
    else if x = e₁ then blockOp K (tgt e₁) (src e₁) (lm12 K)
    else if x = e₂ then blockOp K (tgt e₂) (src e₂) (-lm12 K)
    else 0
  have c21 : (lm22 K).comp (lm11 K) = 0 := by
    apply LinearMap.ext; rintro ⟨a, b⟩; ext <;> simp [lm11, lm22]
  have c12 : (lm11 K).comp (lm22 K) = 0 := by
    apply LinearMap.ext; rintro ⟨a, b⟩; ext <;> simp [lm11, lm22]
  have c_a : (lm12 K).comp (lm11 K) = lm12 K := by
    apply LinearMap.ext; rintro ⟨a, b⟩; ext <;> simp [lm11, lm12]
  have c_b : (lm11 K).comp (lm12 K) = 0 := by
    apply LinearMap.ext; rintro ⟨a, b⟩; ext <;> simp [lm11, lm12]
  have hbo0 : ∀ u w : V, blockOp K u w (0 : K × K →ₗ[K] K × K) = 0 := fun u w => by
    apply LinearMap.ext; intro f; ext z <;> simp [blockOp]
  have hbon : ∀ (u w : V) (L : K × K →ₗ[K] K × K), blockOp K u w (-L) = -blockOp K u w L :=
    fun u w L => by apply LinearMap.ext; intro f; ext z <;> by_cases h : z = w <;> simp [blockOp, h]
  have _ := hep_inj
  have hne1 : ¬ ∃ t, ep t = e₁ := fun ⟨t, ht⟩ => he1p t ht
  have hne2 : ¬ ∃ t, ep t = e₂ := fun ⟨t, ht⟩ => he2p t ht
  have hterm : ∀ x : E, fb x * fa x - fa x * fb x =
      if x = e₁ then blockOp K (v (Fin.last k)) (v (Fin.last k)) (lm12 K)
      else if x = e₂ then -blockOp K (v (Fin.last k)) (v (Fin.last k)) (lm12 K)
      else 0 := by
    intro x
    by_cases hp : ∃ t, ep t = x
    · rcases hp with ⟨t, rfl⟩
      have hex : ∃ s, ep s = ep t := ⟨t, rfl⟩
      simp only [fa, fb, hex, he1p t, he2p t, ↓reduceIte, blockOp_mul, c21, c12, hbo0, sub_self]
    · by_cases h1 : x = e₁
      · rw [h1]
        simp only [fa, fb, hne1, ↓reduceIte, he1_s, blockOp_mul, c_a, c_b, hbo0, sub_zero]
      · by_cases h2 : x = e₂
        · rw [h2, if_neg he12.symm, if_pos rfl]
          have ea : fa e₂ = blockOp K (src e₂) (tgt e₂) (lm11 K) := by
            dsimp [fa]; rw [if_neg hne2, if_neg he12.symm, if_pos rfl]
          have eb : fb e₂ = blockOp K (tgt e₂) (src e₂) (-lm12 K) := by
            dsimp [fb]; rw [if_neg hne2, if_neg he12.symm, if_pos rfl]
          rw [ea, eb, blockOp_mul, if_pos rfl, blockOp_mul, if_pos rfl,
            LinearMap.neg_comp, LinearMap.comp_neg, c_a, c_b, neg_zero, hbo0, sub_zero,
            hbon, he2_s]
        · simp [fa, fb, hp, h1, h2]
  let ρ : PreprojectiveAlgebra K src tgt →ₐ[K] Module.End K (V → K × K) :=
    preprojLift (fun w => blockOp K w w LinearMap.id) fa fb
      blockOp_id_sum (fun _ _ => by rw [blockOp_mul]; split_ifs with h <;> [simp [h]; rfl])
      (fun x => by
        by_cases hp : ∃ t, ep t = x
        · simp [fa, hp, blockOp_mul]
        · by_cases h1 : x = e₁
          · subst h1; simp [fa, hp, blockOp_mul]
          · by_cases h2 : x = e₂
            · subst h2; simp [fa, hp, h1, blockOp_mul]
            · simp [fa, hp, h1, h2])
      (fun x => by
        by_cases hp : ∃ t, ep t = x
        · simp [fa, hp, blockOp_mul]
        · by_cases h1 : x = e₁
          · subst h1; simp [fa, hp, blockOp_mul]
          · by_cases h2 : x = e₂
            · subst h2; simp [fa, hp, h1, blockOp_mul]
            · simp [fa, hp, h1, h2])
      (fun x => by
        by_cases hp : ∃ t, ep t = x
        · simp [fb, hp, blockOp_mul]
        · by_cases h1 : x = e₁
          · subst h1; simp [fb, hp, blockOp_mul]
          · by_cases h2 : x = e₂
            · subst h2; simp [fb, hp, h1, blockOp_mul]
            · simp [fb, hp, h1, h2])
      (fun x => by
        by_cases hp : ∃ t, ep t = x
        · simp [fb, hp, blockOp_mul]
        · by_cases h1 : x = e₁
          · subst h1; simp [fb, hp, blockOp_mul]
          · by_cases h2 : x = e₂
            · subst h2; simp [fb, hp, h1, blockOp_mul]
            · simp [fb, hp, h1, h2])
      (by
        let g : E → Module.End K (V → K × K) := fun x => fb x * fa x - fa x * fb x
        have : (∑ x : E, g x) = g e₁ + g e₂ := by
          rw [← Finset.sum_pair he12]
          refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          show fb x * fa x - fa x * fb x = 0
          rw [hterm, if_neg hx.1, if_neg hx.2]
        show (∑ x : E, g x) = 0
        rw [this]; dsimp only [g]
        rw [hterm, if_pos rfl, hterm, if_neg he12.symm, if_pos rfl, add_neg_cancel])
  let mkLoop : ∀ m : ℕ, PreprojectiveAlgebra K src tgt := fun m =>
    Nat.rec (pOp K src tgt e₁ * pArr K src tgt e₁)
      (fun d acc =>
        if hd : d < k then
          pOp K src tgt (ep ⟨k - 1 - d, by omega⟩) * acc *
            pArr K src tgt (ep ⟨k - 1 - d, by omega⟩)
        else acc) m
  have hcomp : ((lm22 K).comp (lm12 K)).comp (lm11 K) = lm12 K := by
    apply LinearMap.ext; rintro ⟨a, b⟩; ext <;> simp [lm11, lm12, lm22]
  have hloop_rep : ∀ m : ℕ, (hm : m ≤ k) →
      ρ (mkLoop m) = blockOp K (v ⟨k - m, by omega⟩) (v ⟨k - m, by omega⟩) (lm12 K) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hlast : (⟨k - 0, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [Fin.last])
        rw [hlast]
        change ρ (pOp K src tgt e₁ * pArr K src tgt e₁) = _
        rw [map_mul]; dsimp only [ρ]; rw [preprojLift_op, preprojLift_arr]
        have ea : fa e₁ = blockOp K (src e₁) (tgt e₁) (lm11 K) := by
          dsimp [fa]; rw [if_neg hne1, if_pos rfl]
        have eb : fb e₁ = blockOp K (tgt e₁) (src e₁) (lm12 K) := by
          dsimp [fb]; rw [if_neg hne1, if_pos rfl]
        rw [ea, eb, blockOp_mul, if_pos rfl, c_a, he1_s]
    | succ d ih =>
        intro hm
        have hdk : d < k := by omega
        change ρ (if hd : d < k then
            pOp K src tgt (ep ⟨k - 1 - d, by omega⟩) * mkLoop d *
              pArr K src tgt (ep ⟨k - 1 - d, by omega⟩)
          else mkLoop d) = _
        rw [dif_pos hdk, map_mul, map_mul, ih (by omega)]
        let idx : Fin k := ⟨k - 1 - d, by omega⟩
        have hex : ∃ t, ep t = ep idx := ⟨idx, rfl⟩
        have hs : src (ep idx) = v ⟨k - (d + 1), by omega⟩ :=
          (hep_s idx).trans (congr_arg v (Fin.ext (by dsimp [idx]; omega)))
        have ht : tgt (ep idx) = v ⟨k - d, by omega⟩ :=
          (hep_t idx).trans (congr_arg v (Fin.ext (by dsimp [idx]; omega)))
        dsimp only [ρ]; rw [preprojLift_op, preprojLift_arr]
        dsimp only [fa, fb]
        rw [if_pos hex, if_pos hex, hs, ht, blockOp_mul, if_pos rfl, blockOp_mul, if_pos rfl,
          hcomp]
  have hdk0 : k - 1 < k := by omega
  have hmk_eq : mkLoop k =
      pOp K src tgt (ep ⟨0, hk⟩) * mkLoop (k - 1) * pArr K src tgt (ep ⟨0, hk⟩) := by
    obtain ⟨d, hd⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
    have hd_eq : d = k - 1 := by omega
    conv_lhs => rw [hd]
    change (if h : d < k then
        pOp K src tgt (ep ⟨k - 1 - d, by omega⟩) * mkLoop d *
          pArr K src tgt (ep ⟨k - 1 - d, by omega⟩)
      else mkLoop d) = _
    rw [dif_pos (by omega)]
    have hidx : (⟨k - 1 - d, by omega⟩ : Fin k) = ⟨0, hk⟩ := Fin.ext (by dsimp; omega)
    rw [hidx, hd_eq]
  have hs0 : src (ep ⟨0, hk⟩) = v 0 := hep_s ⟨0, hk⟩
  refine ⟨mkLoop k, ?_, ?_, ?_, ?_⟩
  · rw [hmk_eq]; simp [augHom]
  · rw [hmk_eq, mul_assoc, ← hs0, ← mul_assoc, pOp_src]
  · rw [hmk_eq, mul_assoc, ← hs0, pArr_src]
  · intro hz
    have h0 := congr_arg (fun T => (T (fun _ => (1, 0)) (v 0)).2) (congr_arg ρ hz)
    have hv0 : (⟨k - k, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext (by simp)
    rw [hloop_rep k le_rfl, hv0] at h0
    simp [blockOp, lm12] at h0

end QuiverBasics

/-! ### Noncommutative nilpotency for D_n, E_6, E_7, E_8 and 3-arm star trees T_{2, q, r} -/

section Nilpotency

def evalWord {R : Type*} [Ring R] (u v : R) : List Bool → R
  | [] => 1
  | false :: l => u * evalWord u v l
  | true :: l => v * evalWord u v l

lemma evalWord_append {R : Type*} [Ring R] (u v : R) (l₁ l₂ : List Bool) :
    evalWord u v (l₁ ++ l₂) = evalWord u v l₁ * evalWord u v l₂ := by
  induction l₁ with
  | nil => simp [evalWord]
  | cons b l ih => cases b <;> simp [evalWord, ih, mul_assoc]

def altWord : Bool → ℕ → List Bool
  | _, 0 => []
  | b, m + 1 => b :: altWord (!b) m

lemma evalWord_zero_D {R : Type*} [Ring R] (u v : R) (hu : u * u = 0) (hv : v * v = 0) :
    ∀ (m : ℕ), 1 ≤ m → (u + v) ^ m = 0 →
      ∀ l : List Bool, l.length ≥ m + 1 → evalWord u v l = 0 := by
  have hpow : ∀ k : ℕ, k ≥ 1 →
      (u + v) ^ k = evalWord u v (altWord false k) + evalWord u v (altWord true k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
        cases n with
        | zero => simp [altWord, evalWord]
        | succ n =>
            rw [pow_succ', ih (by omega), add_mul, mul_add, mul_add]
            simp only [altWord, Bool.not_false, Bool.not_true, evalWord, ← mul_assoc, hu, hv,
              zero_mul, zero_add, add_zero]
  intro m hm1 hm
  have hexp := (hpow m hm1).symm.trans hm
  have hfalse : evalWord u v (altWord false (m + 1)) = 0 := by
    have h1 := congr_arg (u * ·) hexp
    cases m with
    | zero => omega
    | succ m' => simpa [altWord, evalWord, mul_add, ← mul_assoc, hu] using h1
  have htrue : evalWord u v (altWord true (m + 1)) = 0 := by
    have h1 := congr_arg (v * ·) hexp
    cases m with
    | zero => omega
    | succ m' => simpa [altWord, evalWord, mul_add, ← mul_assoc, hv] using h1
  have hstep : ∀ (k : ℕ) (l : List Bool), l.length = k →
      (∃ b, l = altWord b k) ∨ evalWord u v l = 0 := by
    intro k
    induction k with
    | zero => intro l hl; cases l <;> [exact Or.inl ⟨false, rfl⟩; simp at hl]
    | succ k ih =>
        intro l hl
        rcases l with _ | ⟨b, l⟩; · simp at hl
        rcases ih l (by simpa using hl) with ⟨b', rfl⟩ | h0
        · cases k with
          | zero => exact Or.inl ⟨b, rfl⟩
          | succ k =>
              by_cases hb : b' = !b
              · subst hb; exact Or.inl ⟨b, rfl⟩
              · right
                cases b <;> cases b' <;> simp at hb <;>
                  simp [altWord, evalWord, ← mul_assoc, hu, hv]
        · right; cases b <;> simp [evalWord, h0]
  intro l hl
  rw [← List.take_append_drop (m + 1) l, evalWord_append]
  have hlen : (l.take (m + 1)).length = m + 1 := List.length_take_of_le hl
  rcases hstep (m + 1) (l.take (m + 1)) hlen with ⟨b, hb⟩ | h0
  · rw [hb]; cases b <;> simp [hfalse, htrue]
  · rw [h0, zero_mul]

def abWeight : List Bool → ℕ
  | [] => 0
  | false :: l => 2 + abWeight l
  | true :: l => 3 + abWeight l

lemma uv_to_ab {R : Type*} [Ring R] (u v : R) (hu : u * u = 0) (hv : v * v * v = 0)
    (K_wt : ℕ) (hab : ∀ w : List Bool, abWeight w ≥ K_wt → evalWord (u * v) (u * (v * v)) w = 0) :
    ∀ l : List Bool, l.length ≥ K_wt + 4 → evalWord u v l = 0 := by
  have hfromU : ∀ (n : ℕ) (l : List Bool), l.length = n → (∃ tl, l = false :: tl) →
      evalWord u v l = 0 ∨
      ∃ w : List Bool, abWeight w + 1 ≥ n ∧
        (evalWord u v l = evalWord (u * v) (u * (v * v)) w ∨
         evalWord u v l = evalWord (u * v) (u * (v * v)) w * u) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro l hlen ⟨tl, hl⟩; subst hl
        rcases tl with _ | ⟨b₁, tl₁⟩
        · exact Or.inr ⟨[], by simp [abWeight] at hlen ⊢; omega, Or.inr (by simp [evalWord])⟩
        cases b₁
        · exact Or.inl (by simp [evalWord, ← mul_assoc, hu])
        rcases tl₁ with _ | ⟨b₂, tl₂⟩
        · exact Or.inr ⟨[false], by simp [abWeight] at hlen ⊢; omega,
            Or.inl (by simp [evalWord])⟩
        cases b₂
        · have hlt : tl₂.length + 1 < n := by simp only [List.length_cons] at hlen; omega
          rcases ih (tl₂.length + 1) hlt (false :: tl₂) rfl ⟨tl₂, rfl⟩ with h0 | ⟨w, hw, heq⟩
          · left; change u * (v * evalWord u v (false :: tl₂)) = 0; rw [h0, mul_zero, mul_zero]
          · refine Or.inr ⟨false :: w,
              by simp only [List.length_cons] at hlen; simp only [abWeight]; omega, ?_⟩
            rcases heq with h1 | h1 <;> [left; right]
            · change u * (v * evalWord u v (false :: tl₂)) = (u * v) * _
              rw [h1, mul_assoc]
            · change u * (v * evalWord u v (false :: tl₂)) = ((u * v) * _) * u
              rw [h1]; simp only [mul_assoc]
        rcases tl₂ with _ | ⟨b₃, tl₃⟩
        · exact Or.inr ⟨[true], by simp only [List.length_cons, List.length_nil] at hlen; simp only [abWeight]; omega,
            Or.inl (by simp [evalWord])⟩
        cases b₃
        · have hlt : tl₃.length + 1 < n := by simp only [List.length_cons] at hlen; omega
          rcases ih (tl₃.length + 1) hlt (false :: tl₃) rfl ⟨tl₃, rfl⟩ with h0 | ⟨w, hw, heq⟩
          · left; change u * (v * (v * evalWord u v (false :: tl₃))) = 0
            rw [h0, mul_zero, mul_zero, mul_zero]
          · refine Or.inr ⟨true :: w,
              by simp only [List.length_cons] at hlen; simp only [abWeight]; omega, ?_⟩
            rcases heq with h1 | h1 <;> [left; right]
            · change u * (v * (v * evalWord u v (false :: tl₃))) = (u * (v * v)) * _
              rw [h1]; simp only [mul_assoc]
            · change u * (v * (v * evalWord u v (false :: tl₃))) = ((u * (v * v)) * _) * u
              rw [h1]; simp only [mul_assoc]
        · left
          have : v * (v * (v * evalWord u v tl₃)) = 0 := by
            rw [← mul_assoc, ← mul_assoc, hv, zero_mul]
          simp [evalWord, this]
  have finishU : ∀ l : List Bool, (∃ tl, l = false :: tl) → l.length ≥ K_wt + 1 →
      evalWord u v l = 0 := by
    intro l htl hlen
    rcases hfromU l.length l rfl htl with h0 | ⟨w, hw, h1 | h1⟩
    · exact h0
    · rw [h1, hab w (by omega)]
    · rw [h1, hab w (by omega), zero_mul]
  intro l hlen
  rcases l with _ | ⟨b₀, l₁⟩; · simp at hlen
  cases b₀
  · exact finishU _ ⟨l₁, rfl⟩ (by simp at hlen ⊢; omega)
  rcases l₁ with _ | ⟨b₁, l₂⟩; · simp at hlen
  cases b₁
  · change v * evalWord u v (false :: l₂) = 0
    rw [finishU _ ⟨l₂, rfl⟩ (by simp at hlen ⊢; omega), mul_zero]
  rcases l₂ with _ | ⟨b₂, l₃⟩; · simp at hlen
  cases b₂
  · change v * (v * evalWord u v (false :: l₃)) = 0
    rw [finishU _ ⟨l₃, rfl⟩ (by simp at hlen ⊢; omega), mul_zero, mul_zero]
  · simp only [evalWord, ← mul_assoc, hv, zero_mul]

/-- If `(u + v)^r = 0` for `r ∈ {3, 4, 5}` (so `(u + v)^5 = 0`), with `u^2 = 0` and `v^3 = 0`,
then every word in `{u, v}` of length `≥ 20` is `0`. (Handles `E_6`, `E_7`, and `E_8` at once!) -/
lemma evalWord_zero_E {R : Type*} [Ring R] (u v : R) (hu : u * u = 0) (hv : v * v * v = 0)
    (h5 : (u + v) ^ 5 = 0) :
    ∀ l : List Bool, l.length ≥ 20 → evalWord u v l = 0 := by
  let a := u * v
  let b := u * (v * v)
  have huu : ∀ x : R, u * (u * x) = 0 := fun x => by rw [← mul_assoc, hu, zero_mul]
  have hvv : ∀ x : R, v * (v * (v * x)) = 0 := fun x => by
    rw [← mul_assoc, ← mul_assoc, hv, zero_mul]
  have hvv0 : v * (v * v) = 0 := by rw [← mul_assoc, hv]
  have hR :
      u * (v * (u * (v * u))) + u * (v * (u * (v * v))) + u * (v * (v * (u * v))) +
      v * (u * (v * (u * v))) + v * (u * (v * (v * u))) + v * (v * (u * (v * u))) +
      v * (v * (u * (v * v))) = 0 := by
    have h := h5
    repeat (first | rw [pow_succ] at h | rw [pow_zero] at h | rw [one_mul] at h | rw [add_mul] at h | rw [mul_add] at h | rw [mul_assoc] at h | rw [hu] at h | rw [huu] at h | rw [hvv0] at h | rw [hvv] at h | rw [mul_zero] at h | rw [zero_mul] at h | rw [add_zero] at h | rw [zero_add] at h)
    rw [← h]; abel
  have hbaa : b * a * a = -(a * a * b) - a * b * a := by
    have h := congr_arg (fun z => u * (z * v)) hR
    repeat (first | rw [add_mul] at h | rw [mul_add] at h | rw [mul_assoc] at h | rw [hu] at h | rw [huu] at h | rw [hvv0] at h | rw [hvv] at h | rw [mul_zero] at h | rw [zero_mul] at h | rw [add_zero] at h | rw [zero_add] at h)
    rw [sub_eq_add_neg, ← neg_add]
    exact eq_neg_of_add_eq_zero_right (by simpa only [a, b, mul_assoc, add_assoc] using h)
  have hbab : b * a * b = -(a * b * b) := by
    have h := congr_arg (fun z => u * (z * (v * v))) hR
    repeat (first | rw [add_mul] at h | rw [mul_add] at h | rw [mul_assoc] at h | rw [hu] at h | rw [huu] at h | rw [hvv0] at h | rw [hvv] at h | rw [mul_zero] at h | rw [zero_mul] at h | rw [add_zero] at h | rw [zero_add] at h)
    exact eq_neg_of_add_eq_zero_right (by simpa only [a, b, mul_assoc] using h)
  have hbba : b * b * a = -(a * a * a * a) := by
    have h := congr_arg (fun z => u * (v * (z * v))) hR
    repeat (first | rw [add_mul] at h | rw [mul_add] at h | rw [mul_assoc] at h | rw [hu] at h | rw [huu] at h | rw [hvv0] at h | rw [hvv] at h | rw [mul_zero] at h | rw [zero_mul] at h | rw [add_zero] at h | rw [zero_add] at h)
    have h' : a * a * a * a + (a * b * b + b * a * b) + b * b * a = 0 := by
      simpa only [a, b, mul_assoc, add_assoc] using h
    rw [hbab, add_neg_cancel, add_zero] at h'
    exact eq_neg_of_add_eq_zero_right h'
  have hbbb : b * b * b = -(a * a * a * b) := by
    have h := congr_arg (fun z => u * (v * (z * (v * v)))) hR
    repeat (first | rw [add_mul] at h | rw [mul_add] at h | rw [mul_assoc] at h | rw [hu] at h | rw [huu] at h | rw [hvv0] at h | rw [hvv] at h | rw [mul_zero] at h | rw [zero_mul] at h | rw [add_zero] at h | rw [zero_add] at h)
    exact eq_neg_of_add_eq_zero_right (by simpa only [a, b, mul_assoc] using h)
  have hbab_r : ∀ x : R, b * (a * (b * x)) = -(a * (b * (b * x))) := fun x => by
    have := congr_arg (· * x) hbab; simpa only [mul_assoc, neg_mul] using this
  have ha5b : a * a * a * a * a * b = 0 := by
    have h1 : (b * a * b) * a * b = a * a * a * a * a * b := by
      calc (b * a * b) * a * b = -(a * (b * (b * (a * b)))) := by rw [hbab]; simp [mul_assoc]
        _ = a * (b * (a * (b * b))) := by
            have : b * (a * b) = -(a * (b * b)) := by simpa only [mul_assoc] using hbab
            rw [this, mul_neg, mul_neg, neg_neg]
        _ = -(a * a * (b * b * b)) := by rw [hbab_r]; simp [mul_assoc]
        _ = a * a * a * a * a * b := by rw [hbbb]; simp [mul_assoc]
    have h2 : b * a * (b * a * b) = 0 := by
      calc b * a * (b * a * b) = -((b * a * a) * b * b) := by rw [hbab, mul_neg]; simp [mul_assoc]
        _ = -((-(a * a * b) - a * b * a) * b * b) := by rw [hbaa]
        _ = a * a * (b * b * b) + a * (b * a * b) * b := by
            simp only [sub_eq_add_neg, add_mul, neg_mul, neg_add_rev, neg_neg, mul_assoc]
            exact add_comm _ _
        _ = a * a * (b * b * b) - a * a * (b * b * b) := by
            rw [hbab, sub_eq_add_neg]; simp [mul_assoc]
        _ = 0 := sub_self _
    rw [← h1, show (b * a * b) * a * b = b * a * (b * a * b) by simp [mul_assoc], h2]
  have ha8 : a * a * a * a * a * a * a * a = 0 := by
    have h1 : (b * a * b) * a * a = a * a * a * a * a * a := by
      calc (b * a * b) * a * a = -(a * (b * b * a) * a) := by rw [hbab]; simp [mul_assoc]
        _ = a * a * a * a * a * a := by rw [hbba]; simp [mul_assoc]
    have h2 : b * a * (b * a * a) = -(a * a * a * b * b) := by
      have hbaab : b * a * a * b = 0 := by
        have h := congr_arg (fun z => u * (v * (v * (z * (v * v))))) hR
        repeat (first | rw [add_mul] at h | rw [mul_add] at h | rw [mul_assoc] at h | rw [hu] at h | rw [huu] at h | rw [hvv0] at h | rw [hvv] at h | rw [mul_zero] at h | rw [zero_mul] at h | rw [add_zero] at h | rw [zero_add] at h)
        simpa only [a, b, mul_assoc] using h
      calc b * a * (b * a * a) = b * a * (-(a * a * b) - a * b * a) := by rw [hbaa]
        _ = -((b * a * a) * a * b) - (b * a * a) * b * a := by
            simp [sub_eq_add_neg, mul_add, mul_assoc]
        _ = -((-(a * a * b) - a * b * a) * a * b) - (b * a * a * b) * a := by rw [hbaa]
        _ = a * a * (b * a * b) + a * (b * a * a) * b := by
            rw [hbaab, zero_mul, sub_zero]; simp [sub_eq_add_neg, add_mul, mul_assoc, add_comm]
        _ = -(a * a * a * b * b) + a * (-(a * a * b) - a * b * a) * b := by
            rw [hbab, hbaa]; simp [mul_assoc]
        _ = -(a * a * a * b * b) - a * a * a * b * b - a * a * (b * a * b) := by
            simp [sub_eq_add_neg, mul_add, add_mul, mul_assoc, add_assoc]
        _ = -(a * a * a * b * b) := by
            rw [hbab]; simp [sub_eq_add_neg, mul_assoc]
    have ha6 : a * a * a * a * a * a = -(a * a * a * b * b) := by
      rw [← h1, show (b * a * b) * a * a = b * a * (b * a * a) by simp [mul_assoc], h2]
    calc a * a * a * a * a * a * a * a = a * a * (a * a * a * a * a * a) := by simp [mul_assoc]
      _ = -((a * a * a * a * a * b) * b) := by rw [ha6]; simp [mul_assoc]
      _ = 0 := by rw [ha5b, zero_mul, neg_zero]
  have hrep : ∀ k : ℕ, k ≥ 8 → evalWord a b (List.replicate k false) = 0 := by
    intro k hk
    obtain ⟨d, rfl⟩ : ∃ d, k = 8 + d := ⟨k - 8, by omega⟩
    rw [List.replicate_add, evalWord_append]
    have : evalWord a b (List.replicate 8 false) = a * a * a * a * a * a * a * a := by
      simp [List.replicate, evalWord, mul_assoc]
    rw [this, ha8, zero_mul]
  have ha5bX : ∀ (k : ℕ) (x : R), k ≥ 5 →
      evalWord a b (List.replicate k false) * (b * x) = 0 := by
    intro k x hk
    obtain ⟨d, rfl⟩ : ∃ d, k = d + 5 := ⟨k - 5, by omega⟩
    rw [List.replicate_add, evalWord_append, mul_assoc]
    have : evalWord a b (List.replicate 5 false) * (b * x) = (a * a * a * a * a * b) * x := by
      simp [List.replicate, evalWord, mul_assoc]
    rw [this, ha5b, zero_mul, mul_zero]
  have hbase : ∀ (k : ℕ) (s : List Bool), s.length ≤ 2 → 2 * k + abWeight s ≥ 16 →
      evalWord a b (List.replicate k false ++ s) = 0 := by
    intro k s hs hkw
    rw [evalWord_append]
    rcases s with _ | ⟨s₁, _ | ⟨s₂, _ | _⟩⟩
    · rw [hrep k (by simp [abWeight] at hkw; omega), zero_mul]
    · cases s₁
      · rw [← evalWord_append, ← List.replicate_succ',
          hrep (k + 1) (by simp [abWeight] at hkw; omega)]
      · exact ha5bX k 1 (by simp [abWeight] at hkw; omega)
    · rcases s₁ with _ | _ <;> rcases s₂ with _ | _
      · have : List.replicate k false ++ [false, false] = List.replicate (k + 2) false := by
          simp [List.replicate_succ']
        rw [← evalWord_append, this, hrep (k + 2) (by simp [abWeight] at hkw; omega)]
      · have : evalWord a b (List.replicate k false) * evalWord a b [false, true] =
            evalWord a b (List.replicate (k + 1) false) * (b * 1) := by
          simp [List.replicate_succ', evalWord_append, evalWord, mul_assoc]
        rw [this]; exact ha5bX (k + 1) 1 (by simp [abWeight] at hkw; omega)
      · exact ha5bX k (a * 1) (by simp [abWeight] at hkw; omega)
      · exact ha5bX k (b * 1) (by simp [abWeight] at hkw; omega)
    · simp at hs
  have hrec : ∀ (rem : ℕ) (k : ℕ) (t : List Bool), abWeight t ≤ rem →
      2 * k + abWeight t ≥ 16 → evalWord a b (List.replicate k false ++ t) = 0 := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
        intro k t hrem hkw
        rcases t with _ | ⟨t₁, t'⟩
        · exact hbase k [] (by simp) hkw
        cases t₁
        · rw [show List.replicate k false ++ false :: t' = List.replicate (k + 1) false ++ t' by
            simp [List.replicate_succ']]
          exact ih (abWeight t') (by simp [abWeight] at hrem; omega) (k + 1) t' le_rfl
            (by simp [abWeight] at hkw; omega)
        rcases t' with _ | ⟨t₂, _ | ⟨t₃, ts⟩⟩
        · exact hbase k [true] (by simp) hkw
        · exact hbase k [true, t₂] (by simp) hkw
        rw [evalWord_append]
        rcases t₂ with _ | _ <;> rcases t₃ with _ | _
        · have : evalWord a b (true :: false :: false :: ts) =
              -evalWord a b (false :: false :: true :: ts) -
                evalWord a b (false :: true :: false :: ts) := by
            simp only [evalWord, ← mul_assoc, hbaa, sub_mul, neg_mul]
          rw [this, mul_sub, mul_neg, ← evalWord_append, ← evalWord_append]
          have z1 : evalWord a b (List.replicate k false ++ false :: false :: true :: ts) = 0 := by
            rw [show List.replicate k false ++ false :: false :: true :: ts =
                List.replicate (k + 2) false ++ (true :: ts) by
              simp [List.replicate_succ']]
            exact ih (abWeight (true :: ts)) (by simp [abWeight] at hrem ⊢; omega) (k + 2) _
              le_rfl (by simp [abWeight] at hkw ⊢; omega)
          have z2 : evalWord a b (List.replicate k false ++ false :: true :: false :: ts) = 0 := by
            rw [show List.replicate k false ++ false :: true :: false :: ts =
                List.replicate (k + 1) false ++ (true :: false :: ts) by
              simp [List.replicate_succ']]
            exact ih (abWeight (true :: false :: ts)) (by simp [abWeight] at hrem ⊢; omega)
              (k + 1) _ le_rfl (by simp [abWeight] at hkw ⊢; omega)
          rw [z1, z2, neg_zero, sub_zero]
        · have : evalWord a b (true :: false :: true :: ts) =
              -evalWord a b (false :: true :: true :: ts) := by
            simp only [evalWord, ← mul_assoc, hbab, neg_mul]
          rw [this, mul_neg, neg_eq_zero, ← evalWord_append,
            show List.replicate k false ++ false :: true :: true :: ts =
              List.replicate (k + 1) false ++ (true :: true :: ts) by simp [List.replicate_succ']]
          exact ih (abWeight (true :: true :: ts)) (by simp [abWeight] at hrem ⊢; omega) (k + 1) _
            le_rfl (by simp [abWeight] at hkw ⊢; omega)
        · have : evalWord a b (true :: true :: false :: ts) =
              -evalWord a b (false :: false :: false :: false :: ts) := by
            simp only [evalWord, ← mul_assoc, hbba, neg_mul]
          rw [this, mul_neg, neg_eq_zero, ← evalWord_append,
            show List.replicate k false ++ false :: false :: false :: false :: ts =
              List.replicate (k + 4) false ++ ts by simp [List.replicate_succ']]
          exact ih (abWeight ts) (by simp [abWeight] at hrem ⊢; omega) (k + 4) ts le_rfl
            (by simp [abWeight] at hkw ⊢; omega)
        · have : evalWord a b (true :: true :: true :: ts) =
              -evalWord a b (false :: false :: false :: true :: ts) := by
            simp only [evalWord, ← mul_assoc, hbbb, neg_mul]
          rw [this, mul_neg, neg_eq_zero, ← evalWord_append,
            show List.replicate k false ++ false :: false :: false :: true :: ts =
              List.replicate (k + 3) false ++ (true :: ts) by
              simp [List.replicate_succ']]
          exact ih (abWeight (true :: ts)) (by simp [abWeight] at hrem ⊢; omega) (k + 3) _ le_rfl
            (by simp [abWeight] at hkw ⊢; omega)
  exact uv_to_ab u v hu hv 16 (fun w hw => by simpa using hrec (abWeight w) 0 w le_rfl (by simpa))

/-- From 2-letter nilpotency `(∀ l, |l| ≥ M → evalWord u v l = 0)` and `u + v + w = 0`, every
3-letter word in `{u, v, w}` of length `≥ M` vanishes. -/
lemma evalWord3_zero {R : Type*} [Ring R] (u v w : R) (hsum : u + v + w = 0) (M : ℕ)
    (h2 : ∀ l : List Bool, l.length ≥ M → evalWord u v l = 0) :
    ∀ (f : List (Fin 3)), f.length ≥ M →
      (f.map fun i => match i with | 0 => u | 1 => v | 2 => w).prod = 0 := by
  have hw : w = -u + -v := by
    have : w = -(u + v) := eq_neg_of_add_eq_zero_right hsum
    rw [this, neg_add]
  have hmem : ∀ f : List (Fin 3),
      (f.map fun i : Fin 3 => match i with | 0 => u | 1 => v | 2 => w).prod ∈
        AddSubgroup.closure {x : R | ∃ l : List Bool, l.length = f.length ∧ evalWord u v l = x} := by
    intro f
    induction f with
    | nil => exact AddSubgroup.subset_closure ⟨[], rfl, rfl⟩
    | cons i tl ih =>
        have hmul : ∀ (b : Bool) {y : R},
            y ∈ AddSubgroup.closure
              {x : R | ∃ l : List Bool, l.length = tl.length ∧ evalWord u v l = x} →
            (if b then v else u) * y ∈ AddSubgroup.closure
              {x : R | ∃ l : List Bool, l.length = tl.length + 1 ∧ evalWord u v l = x} := by
          intro b y hy
          refine AddSubgroup.closure_induction
            (fun x ⟨l, hl, hxl⟩ => AddSubgroup.subset_closure
              ⟨b :: l, by simp [hl], by cases b <;> simp [evalWord, hxl]⟩)
            (by rw [mul_zero]; exact zero_mem _)
            (fun x₁ x₂ _ _ h1 h2 => by rw [mul_add]; exact add_mem h1 h2)
            (fun x _ hx => by rw [mul_neg]; exact neg_mem hx) hy
        simp only [List.map_cons, List.prod_cons, List.length_cons]
        fin_cases i
        · exact hmul false ih
        · exact hmul true ih
        · set P := (tl.map fun i : Fin 3 => match i with | 0 => u | 1 => v | 2 => w).prod
          change w * P ∈ _
          rw [show w * P = (-u + -v) * P from congr_arg (· * P) hw, add_mul, neg_mul, neg_mul]
          exact add_mem (neg_mem (hmul false ih)) (neg_mem (hmul true ih))
  intro f hf
  refine AddSubgroup.closure_induction
    (fun x ⟨l, hl, hxl⟩ => hxl ▸ h2 l (hl ▸ hf)) rfl
    (fun _ _ _ _ h1 h2 => by rw [h1, h2, add_zero])
    (fun _ _ h1 => by rw [h1, neg_zero]) (hmem f)

/-! ### Star-tree path reduction for `T_{2, q, r}` (orienting every edge toward branch `c`) -/

/-- A 3-arm star-tree structure on `(src, tgt : E → V)` with center `c`: every edge points strictly
toward `c` (decreasing `dist`), each non-center vertex has a unique outgoing edge (toward `c`) and
at most one incoming edge, and `c` has three incoming edges `e₀, e₁, e₂` on arms of max depth
`1`, `q - 1`, `r - 1`. -/
lemma arrowIdeal_nilpotent_of_starTree {K : Type} [Field K] {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (src tgt : E → V)
    (c : V) (dist : V → ℕ) (D : ℕ)
    (hdist_zero : ∀ v, dist v = 0 ↔ v = c)
    (hdist_le : ∀ v, dist v ≤ D)
    (hedge_dist : ∀ x : E, dist (src x) = dist (tgt x) + 1)
    (hout_uniq : ∀ x y : E, src x = src y → x = y)
    (hin_uniq : ∀ x y : E, tgt x ≠ c → tgt x = tgt y → x = y)
    (hc_edges : ∃ e₀ e₁ e₂ : E, e₀ ≠ e₁ ∧ e₀ ≠ e₂ ∧ e₁ ≠ e₂ ∧
      (∀ x : E, tgt x = c ↔ x = e₀ ∨ x = e₁ ∨ x = e₂) ∧
      (pArr K src tgt e₀ * pOp K src tgt e₀) ^ 2 = 0 ∧
      ∃ M : ℕ, ∀ f : List (Fin 3), f.length ≥ M →
        (f.map fun i : Fin 3 => match i with
          | 0 => pArr K src tgt e₀ * pOp K src tgt e₀
          | 1 => pArr K src tgt e₁ * pOp K src tgt e₁
          | 2 => pArr K src tgt e₂ * pOp K src tgt e₂).prod = 0) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ l : List (PreprojectiveAlgebra K src tgt),
      (∀ z ∈ l, augHom K src tgt z = 0) → l.length = N → l.prod = 0 := by
  rcases hc_edges with ⟨e₀, e₁, e₂, h01, h02, h12, hce, _, M, hM⟩
  let A := PreprojectiveAlgebra K src tgt
  -- Step rule at non-center vertex `w ≠ c`: for `x` with `tgt x = w` and `y` with `src y = w`,
  -- `pArr x * pOp x = pOp y * pArr y`! And if `w` is a leaf (no `x` with `tgt x = w`), `pOp y * pArr y = 0`!

  have hdip : ∀ x : E, tgt x ≠ c →
      pArr K src tgt x * pOp K src tgt x = 0 ∨
      ∃ y : E, src y = tgt x ∧
        pArr K src tgt x * pOp K src tgt x = pOp K src tgt y * pArr K src tgt y := by
    intro x hxc
    have hmesh := pMesh_at (K := K) (src := src) (tgt := tgt) (tgt x)
    have hrhs : (∑ z : E, if tgt z = tgt x then pArr K src tgt z * pOp K src tgt z else 0) =
        pArr K src tgt x * pOp K src tgt x := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hzx; rw [if_neg (fun h => hzx (hin_uniq z x (by rwa [h]) h))]
      · simp
    rw [hrhs] at hmesh
    by_cases hex : ∃ y : E, src y = tgt x
    · rcases hex with ⟨y, hy⟩
      right; refine ⟨y, hy, ?_⟩
      rw [← hmesh, Finset.sum_eq_single y]
      · simp [hy]
      · intro z _ hzy; rw [if_neg (fun h => hzy (hout_uniq z y (h.trans hy.symm)))]
      · simp
    · push Not at hex; left
      rw [← hmesh]; exact Finset.sum_eq_zero fun z _ => if_neg (hex z)
  -- Signed arrow token: `(false, x)` = `pArr x` (`src x → tgt x`, inward),
  -- `(true, x)` = `pOp x` (`tgt x → src x`, outward).
  let tokVal : Bool × E → A := fun p => if p.1 then pOp K src tgt p.2 else pArr K src tgt p.2
  let tokSrc : Bool × E → V := fun p => if p.1 then tgt p.2 else src p.2
  let tokTgt : Bool × E → V := fun p => if p.1 then src p.2 else tgt p.2
  let wordVal : List (Bool × E) → A := fun l => (l.map tokVal).prod
  -- Note: in `p :: q :: tl`, `p * q` is nonzero only if `tokSrc p = tokTgt q`!
  have hcompat : ∀ p q : Bool × E, tokSrc p ≠ tokTgt q → tokVal p * tokVal q = 0 := by
    rintro ⟨_ | _, x⟩ ⟨_ | _, y⟩ hne <;>
      simp only [tokSrc, tokTgt, tokVal, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    · rw [← pArr_src x, ← pArr_tgt y, mul_assoc (pArr K src tgt x),
        ← mul_assoc (pIdemp K src tgt (src x)), pIdemp_mul, if_neg hne, zero_mul, mul_zero]
    · rw [← pArr_src x, ← pOp_src y, mul_assoc (pArr K src tgt x),
        ← mul_assoc (pIdemp K src tgt (src x)), pIdemp_mul, if_neg hne, zero_mul, mul_zero]
    · rw [← pOp_tgt x, ← pArr_tgt y, mul_assoc (pOp K src tgt x),
        ← mul_assoc (pIdemp K src tgt (tgt x)), pIdemp_mul, if_neg hne, zero_mul, mul_zero]
    · rw [← pOp_tgt x, ← pOp_src y, mul_assoc (pOp K src tgt x),
        ← mul_assoc (pIdemp K src tgt (tgt x)), pIdemp_mul, if_neg hne, zero_mul, mul_zero]
  -- Potential of a word: sum of `dist (tokSrc p) + dist (tokTgt p)` over tokens `p`!
  let pot : List (Bool × E) → ℕ := fun l => (l.map fun p => dist (tokSrc p) + dist (tokTgt p)).sum
  -- Dip-free words of length `≥ 2 * D + 2 * M + 2` vanish!
  let Lmax : ℕ := 2 * D + 2 * M + 2
  have hword_zero : ∀ (P : ℕ) (l : List (Bool × E)), pot l ≤ P → l.length ≥ Lmax →
      wordVal l = 0 := by
    intro P
    induction P using Nat.strongRecOn with
    | ind P ih =>
        intro l hP hlen
        -- Check incompatibility first
        by_cases hbad : ∃ l₁ p q l₂, l = l₁ ++ p :: q :: l₂ ∧ tokSrc p ≠ tokTgt q
        · rcases hbad with ⟨l₁, p, q, l₂, rfl, hne⟩
          simp only [wordVal, List.map_append, List.prod_append, List.map_cons, List.prod_cons]
          rw [← mul_assoc (tokVal p), hcompat p q hne, zero_mul, mul_zero]
        -- Check non-center dip: `l = l₁ ++ (false, x) :: (true, y) :: l₂` with `tgt x ≠ c`!
        by_cases hhasDip : ∃ l₁ x y l₂, l = l₁ ++ (false, x) :: (true, y) :: l₂ ∧ tgt x ≠ c
        · rcases hhasDip with ⟨l₁, x, y, l₂, rfl, hxc⟩
          have hxy_src : src x = src y := by
            by_contra hne
            exact hbad ⟨l₁, (false, x), (true, y), l₂, rfl, hne⟩
          have hxy : y = x := hout_uniq y x hxy_src.symm
          subst y
          rcases hdip x hxc with h0 | ⟨z, hz, heq⟩
          · simp only [wordVal, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
              tokVal, Bool.false_eq_true, ↓reduceIte]
            rw [← mul_assoc (pArr K src tgt x), h0, zero_mul, mul_zero]
          · have hval : wordVal (l₁ ++ (false, x) :: (true, x) :: l₂) =
                wordVal (l₁ ++ (true, z) :: (false, z) :: l₂) := by
              simp only [wordVal, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
                tokVal, Bool.false_eq_true, ↓reduceIte]
              rw [← mul_assoc (pArr K src tgt x), heq, mul_assoc]
            rw [hval]
            refine ih (pot (l₁ ++ (true, z) :: (false, z) :: l₂)) ?_ _ le_rfl (by simpa using hlen)
            have hx := hedge_dist x
            have hz' := hedge_dist z
            simp only [pot, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
              tokSrc, tokTgt, Bool.false_eq_true, ↓reduceIte] at hP ⊢
            rw [hz] at hz' ⊢
            omega
        -- Now `l` is compatible and has NO non-center dip!
        -- Strip any leading `true` tokens `l = pre ++ rest` where `pre` is all `true` and `rest`
        -- is empty or starts with `false`. Since compatible, `|pre| ≤ D`!
        have htrue_len : ∀ s : List (Bool × E), (∀ p ∈ s, p.1 = true) →
            (∀ s₁ p q s₂, s = s₁ ++ p :: q :: s₂ → tokSrc p = tokTgt q) → s.length ≤ D := by
          suffices ∀ s : List (Bool × E), (∀ p ∈ s, p.1 = true) →
              (∀ s₁ p q s₂, s = s₁ ++ p :: q :: s₂ → tokSrc p = tokTgt q) →
              ∀ p l', s = p :: l' → dist (tokTgt p) ≥ s.length by
            intro s h1 h2
            rcases s with _ | ⟨p, l'⟩; · exact Nat.zero_le D
            exact le_trans (this (p :: l') h1 h2 p l' rfl) (hdist_le _)
          intro s
          induction s with
          | nil => intro _ _ _ _ h; simp at h
          | cons p l' ihs =>
              intro h1 h2 _ _ heq; cases heq
              have hp : p.1 = true := h1 p (by simp)
              rcases l' with _ | ⟨q, l''⟩
              · rcases p with ⟨_ | _, x⟩; · simp at hp
                simp [tokTgt]; have := hedge_dist x; omega
              · have hq := ihs (fun r hr => h1 r (List.mem_cons_of_mem _ hr))
                  (fun s₁ a b s₂ hs => h2 (p :: s₁) a b s₂ (by simp [hs])) q l'' rfl
                have hconn := h2 [] p q l'' rfl
                rcases p with ⟨_ | _, x⟩; · simp at hp
                change tgt x = tokTgt q at hconn
                change dist (src x) ≥ (List.cons _ (q :: l'')).length
                rw [← hconn] at hq
                have := hedge_dist x; simp at hq ⊢; omega
        have hfalse_len : ∀ s : List (Bool × E), (∀ p ∈ s, p.1 = false) →
            (∀ s₁ p q s₂, s = s₁ ++ p :: q :: s₂ → tokSrc p = tokTgt q) → s.length ≤ D := by
          suffices ∀ s : List (Bool × E), (∀ p ∈ s, p.1 = false) →
              (∀ s₁ p q s₂, s = s₁ ++ p :: q :: s₂ → tokSrc p = tokTgt q) →
              ∀ p l', s = p :: l' → dist (tokTgt p) + s.length ≤ D by
            intro s h1 h2
            rcases s with _ | ⟨p, l'⟩; · exact Nat.zero_le D
            have := this (p :: l') h1 h2 p l' rfl; omega
          intro s
          induction s with
          | nil => intro _ _ _ _ h; simp at h
          | cons p l' ihs =>
              intro h1 h2 _ _ heq; cases heq
              have hp : p.1 = false := h1 p (by simp)
              rcases l' with _ | ⟨q, l''⟩
              · rcases p with ⟨_ | _, x⟩; · have := hedge_dist x; have := hdist_le (src x); simp [tokTgt]; omega
                · simp at hp
              · have hq := ihs (fun r hr => h1 r (List.mem_cons_of_mem _ hr))
                  (fun s₁ a b s₂ hs => h2 (p :: s₁) a b s₂ (by simp [hs])) q l'' rfl
                have hconn := h2 [] p q l'' rfl
                rcases p with ⟨_ | _, x⟩
                · change src x = tokTgt q at hconn
                  change dist (tgt x) + (List.cons _ (q :: l'')).length ≤ D
                  rw [← hconn] at hq
                  have := hedge_dist x; simp at hq ⊢; omega
                · simp at hp
        have hcomp_l : ∀ s₁ p q s₂, l = s₁ ++ p :: q :: s₂ → tokSrc p = tokTgt q := fun s₁ p q s₂ h =>
          Classical.byContradiction fun hne => hbad ⟨s₁, p, q, s₂, h, hne⟩
        have hnodip_l : ∀ s₁ x y s₂, l = s₁ ++ (false, x) :: (true, y) :: s₂ → tgt x = c :=
          fun s₁ x y s₂ h => Classical.byContradiction fun hne => hhasDip ⟨s₁, x, y, s₂, h, hne⟩
        -- Split `l = pre ++ mid` with `pre = takeWhile (·.1) l` (all `true`, `|pre| ≤ D`)!
        let pre := l.takeWhile (fun p => p.1)
        let mid := l.dropWhile (fun p => p.1)
        have hl_eq : l = pre ++ mid := (List.takeWhile_append_dropWhile).symm
        have hpre_len : pre.length ≤ D := htrue_len pre
          (fun p hp => (List.mem_takeWhile_imp hp))
          (fun s₁ a b s₂ hs => hcomp_l s₁ a b (s₂ ++ mid) (by rw [hl_eq, hs]; simp))
        -- Similarly in `mid`: every `(false, x) :: (true, y)` has `y = x` and `tgt x = c`, AND
        -- cannot be followed by `(true, z)` (since `tgt z = src x` has `dist ≥ 1` so `tgt z ≠ c`,
        -- actually `src y = src x`, `tokSrc (true, y) = tgt y = c`, so the next token `r` has
        -- `tokTgt r = c`, which forces `r = (false, w)` since `tokTgt (true, z) = src z` has `dist ≥ 1`!!)!
        have hmid_loops : ∀ (k : ℕ) (s : List (Bool × E)),
            (∀ s₁ p q s₂, s = s₁ ++ p :: q :: s₂ → tokSrc p = tokTgt q) →
            (∀ s₁ x y s₂, s = s₁ ++ (false, x) :: (true, y) :: s₂ → tgt x = c) →
            (∀ p s', s = p :: s' → p.1 = false) →
            s.length ≥ 2 * k + D + 1 →
            ∃ (f : List (Fin 3)) (suf : List (Bool × E)), f.length = k ∧
              wordVal s = (f.map fun i : Fin 3 => match i with
                | 0 => pArr K src tgt e₀ * pOp K src tgt e₀
                | 1 => pArr K src tgt e₁ * pOp K src tgt e₁
                | 2 => pArr K src tgt e₂ * pOp K src tgt e₂).prod * wordVal suf := by
          intro k
          induction k with
          | zero => intro s _ _ _ _; exact ⟨[], s, rfl, by simp⟩
          | succ k ihk =>
              intro s hc hd hf hslen
              rcases s with _ | ⟨⟨_ | _, x⟩, s₁⟩
              · simp at hslen
              · rcases s₁ with _ | ⟨⟨_ | _, y⟩, s₂⟩
                · simp at hslen
                · -- `(false, x) :: (false, y) :: s₂` is IMPOSSIBLE because if `tgt x = c`,
                  -- `src x = tgt y` works, wait: take maximal `false` prefix — if length ≥ 2,
                  -- `dist (tgt x) = 0`, `dist (src x) = 1 = dist (tgt y)`, ..., must hit `true`
                  -- within `≤ D` steps, AND `(false, x)` cannot precede `(false, y)` THEN `(true, y)`
                  -- because `tgt y` has `dist ≥ 1` so `tgt y ≠ c` (contradicting `hd`)!!
                  have hallF : ∀ p ∈ ((false, x) :: (false, y) :: s₂), p.1 = false := by
                    by_contra hnot; push Not at hnot
                    -- Find first `true` in `(false, x) :: (false, y) :: s₂`!
                    let fp := ((false, x) :: (false, y) :: s₂).takeWhile (fun p => !p.1)
                    let sp := ((false, x) :: (false, y) :: s₂).dropWhile (fun p => !p.1)
                    have hsp_eq : (false, x) :: (false, y) :: s₂ = fp ++ sp :=
                      (List.takeWhile_append_dropWhile).symm
                    have hfp_len : fp.length ≥ 2 := by
                      simp [fp]
                    rcases hsp : sp with _ | ⟨⟨_ | _, z⟩, sp'⟩
                    · rw [hsp, List.append_nil] at hsp_eq
                      rcases hnot with ⟨p, hp, hpt⟩
                      rw [hsp_eq] at hp
                      have htw := List.mem_takeWhile_imp hp
                      rcases p with ⟨_ | _, _⟩ <;> simp at hpt htw
                    · have hhd := List.head_dropWhile_not (fun p : Bool × E => !p.1)
                        (show sp ≠ [] by rw [hsp]; simp)
                      have hsp_hd : sp.head (by rw [hsp]; simp) = (false, z) := by simp [hsp]
                      change (! (sp.head (by rw [hsp]; simp)).1) = false at hhd
                      rw [hsp_hd] at hhd; simp at hhd
                    · have hfp_ne : fp ≠ [] := by intro h; simp [h] at hfp_len
                      let fp₀ := fp.dropLast
                      let last := fp.getLast hfp_ne
                      have hfp_eq : fp = fp₀ ++ [last] := (List.dropLast_append_getLast hfp_ne).symm
                      have hlastF : last.1 = false := by
                        have hmem : last ∈ fp := List.getLast_mem hfp_ne
                        simpa using List.mem_takeWhile_imp hmem
                      have hfp0_ne : fp₀ ≠ [] := by
                        intro h; rw [h] at hfp_eq; simp [hfp_eq] at hfp_len
                      let prev := fp₀.getLast hfp0_ne
                      have hprev_eq : fp₀ = fp₀.dropLast ++ [prev] :=
                        (List.dropLast_append_getLast hfp0_ne).symm
                      have hprevF : prev.1 = false := by
                        have hmem : prev ∈ fp := by
                          rw [hfp_eq, hprev_eq]; simp
                        simpa using List.mem_takeWhile_imp hmem
                      rcases hlast_mk : last with ⟨_ | _, w⟩
                      swap; · rw [hlast_mk] at hlastF; simp at hlastF
                      rcases hprev_mk : prev with ⟨_ | _, u⟩
                      swap; · rw [hprev_mk] at hprevF; simp at hprevF
                      have hfull : (false, x) :: (false, y) :: s₂ =
                          fp₀.dropLast ++ (false, u) :: (false, w) :: (true, z) :: sp' := by
                        rw [hsp_eq, hsp, hfp_eq, hprev_eq, hlast_mk, hprev_mk]; simp
                      have hwc : tgt w = c := hd (fp₀.dropLast ++ [(false, u)]) w z sp'
                        (by rw [hfull]; simp)
                      have huw : src u = tgt w := hc fp₀.dropLast (false, u) (false, w)
                        ((true, z) :: sp') hfull
                      have hd0 : dist (src u) = 0 := (hdist_zero _).mpr (huw.trans hwc)
                      have := hedge_dist u; omega
                  have hle := hfalse_len _ hallF hc
                  omega
                · -- `(false, x) :: (true, y) :: s₂`!!
                  have hxc : tgt x = c := hd [] x y s₂ rfl
                  have hxy : y = x := hout_uniq y x (hc [] (false, x) (true, y) s₂ rfl).symm
                  subst y
                  have hs2F : ∀ p s', s₂ = p :: s' → p.1 = false := by
                    rintro ⟨_ | _, z⟩ s' rfl
                    · rfl
                    · have hconn : tgt x = src z := hc [(false, x)] (true, x) (true, z) s' rfl
                      have hd0 : dist (src z) = 0 := (hdist_zero _).mpr (hconn.symm.trans hxc)
                      have := hedge_dist z; omega
                  rcases ihk s₂ (fun s₁ a b s₃ hs => hc ((false, x) :: (true, x) :: s₁) a b s₃
                      (by simp [hs]))
                    (fun s₁ a b s₃ hs => hd ((false, x) :: (true, x) :: s₁) a b s₃ (by simp [hs]))
                    hs2F (by simp at hslen; omega) with ⟨f, suf, hfl, hval⟩
                  let idx : Fin 3 := if x = e₀ then 0 else if x = e₁ then 1 else 2
                  have hidx : (match idx with
                      | 0 => pArr K src tgt e₀ * pOp K src tgt e₀
                      | 1 => pArr K src tgt e₁ * pOp K src tgt e₁
                      | 2 => pArr K src tgt e₂ * pOp K src tgt e₂) =
                      pArr K src tgt x * pOp K src tgt x := by
                    rcases (hce x).mp hxc with rfl | rfl | rfl
                    · simp [idx]
                    · simp [idx, h01.symm]
                    · simp [idx, h02.symm, h12.symm]
                  refine ⟨idx :: f, suf, by simp [hfl], ?_⟩
                  have hlhs : wordVal ((false, x) :: (true, x) :: s₂) =
                      (pArr K src tgt x * pOp K src tgt x) * wordVal s₂ := by
                    change pArr K src tgt x * (pOp K src tgt x * wordVal s₂) = _
                    rw [mul_assoc]
                  rw [hlhs, hval, List.map_cons, List.prod_cons, hidx, ← mul_assoc]
              · exfalso; exact Bool.false_ne_true (hf (true, x) s₁ rfl).symm
        have hmid_len : mid.length ≥ 2 * M + D + 1 := by
          have := congr_arg List.length hl_eq
          rw [List.length_append] at this; omega
        have hmid_F : ∀ p s', mid = p :: s' → p.1 = false := by
          intro p s' hm
          have hhd := List.head_dropWhile_not (fun p : Bool × E => p.1)
            (show mid ≠ [] by rw [hm]; simp)
          have hm_hd : mid.head (by rw [hm]; simp) = p := by simp [hm]
          change (mid.head (by rw [hm]; simp)).1 = false at hhd
          rwa [hm_hd] at hhd
        rcases hmid_loops M mid
          (fun s₁ a b s₂ hs => hcomp_l (pre ++ s₁) a b s₂ (by rw [hl_eq, hs]; simp))
          (fun s₁ a b s₂ hs => hnodip_l (pre ++ s₁) a b s₂ (by rw [hl_eq, hs]; simp))
          hmid_F hmid_len with ⟨f, suf, hfl, hmval⟩
        rw [hl_eq]
        simp only [wordVal, List.map_append, List.prod_append] at hmval ⊢
        rw [hmval, hM f (by omega), zero_mul, mul_zero]
  -- Finally, every `z` with `augHom z = 0` lies in the `K`-span of nonempty arrow words `wordVal l`
  -- (`l.length ≥ 1`), so `z ^ Lmax` lies in the `K`-span of `wordVal l` (`l.length ≥ Lmax`), hence `= 0`!
  let S_pos : Submodule K A := Submodule.span K {a : A | ∃ l : List (Bool × E), 1 ≤ l.length ∧ wordVal l = a}
  let S_all : Subalgebra K A :=
    { carrier := (Submodule.span K (Set.range (pIdemp K src tgt)) ⊔ S_pos : Submodule K A)
      mul_mem' := fun {x₀ y₀} hx₀ hy₀ => by
        have hmul_sub : ∀ x ∈ (Submodule.span K (Set.range (pIdemp K src tgt)) ⊔ S_pos : Submodule K A),
            ∀ y ∈ (Submodule.span K (Set.range (pIdemp K src tgt)) ⊔ S_pos : Submodule K A),
            x * y ∈ (Submodule.span K (Set.range (pIdemp K src tgt)) ⊔ S_pos : Submodule K A) := by
          have hgen : ∀ a ∈ Set.range (pIdemp K src tgt) ∪
              {a : A | ∃ l : List (Bool × E), 1 ≤ l.length ∧ wordVal l = a},
              ∀ b ∈ Set.range (pIdemp K src tgt) ∪
              {a : A | ∃ l : List (Bool × E), 1 ≤ l.length ∧ wordVal l = a},
              a * b ∈ (Submodule.span K (Set.range (pIdemp K src tgt)) ⊔ S_pos : Submodule K A) := by
            have hidL : ∀ (v : V) (l : List (Bool × E)), 1 ≤ l.length →
                pIdemp K src tgt v * wordVal l ∈ S_pos := by
              intro v l hl
              rcases l with _ | ⟨⟨_ | _, x⟩, tl⟩; · simp at hl
              · change pIdemp K src tgt v * (pArr K src tgt x * wordVal tl) ∈ S_pos
                rw [← mul_assoc, pIdemp_mul_pArr]
                split_ifs
                · exact Submodule.subset_span ⟨(false, x) :: tl, by simp, rfl⟩
                · rw [zero_mul]; exact zero_mem _
              · change pIdemp K src tgt v * (pOp K src tgt x * wordVal tl) ∈ S_pos
                rw [← mul_assoc, pIdemp_mul_pOp]
                split_ifs
                · exact Submodule.subset_span ⟨(true, x) :: tl, by simp, rfl⟩
                · rw [zero_mul]; exact zero_mem _
            have hidR : ∀ (l : List (Bool × E)) (v : V), 1 ≤ l.length →
                wordVal l * pIdemp K src tgt v ∈ S_pos := by
              intro l v hl
              have hne : l ≠ [] := by intro h; simp [h] at hl
              rw [← List.dropLast_append_getLast hne]
              rcases hlast : l.getLast hne with ⟨_ | _, x⟩
              · have hwv : wordVal (l.dropLast ++ [(false, x)]) =
                    wordVal l.dropLast * pArr K src tgt x := by
                  simp [wordVal, tokVal]
                rw [hwv, mul_assoc]
                by_cases hs : src x = v
                · subst hs; rw [pArr_src]
                  exact Submodule.subset_span ⟨l.dropLast ++ [(false, x)], by simp,
                    by simp [wordVal, tokVal]⟩
                · rw [← pArr_src x, mul_assoc, pIdemp_mul, if_neg hs, mul_zero, mul_zero]
                  exact zero_mem _
              · have hwv : wordVal (l.dropLast ++ [(true, x)]) =
                    wordVal l.dropLast * pOp K src tgt x := by
                  simp [wordVal, tokVal]
                rw [hwv, mul_assoc]
                by_cases ht : tgt x = v
                · subst ht; rw [pOp_tgt]
                  exact Submodule.subset_span ⟨l.dropLast ++ [(true, x)], by simp,
                    by simp [wordVal, tokVal]⟩
                · rw [← pOp_tgt x, mul_assoc, pIdemp_mul, if_neg ht, mul_zero, mul_zero]
                  exact zero_mem _
            rintro _ (⟨v, rfl⟩ | ⟨l₁, h1, rfl⟩) _ (⟨w, rfl⟩ | ⟨l₂, h2, rfl⟩)
            · rw [pIdemp_mul]; split_ifs
              · exact Submodule.mem_sup_left (Submodule.subset_span ⟨v, rfl⟩)
              · exact zero_mem _
            · exact Submodule.mem_sup_right (hidL v l₂ h2)
            · exact Submodule.mem_sup_right (hidR l₁ w h1)
            · refine Submodule.mem_sup_right (Submodule.subset_span ⟨l₁ ++ l₂, by simp; omega, ?_⟩)
              simp [wordVal]
          have hspan : (Submodule.span K (Set.range (pIdemp K src tgt)) ⊔ S_pos : Submodule K A) =
              Submodule.span K (Set.range (pIdemp K src tgt) ∪
                {a : A | ∃ l : List (Bool × E), 1 ≤ l.length ∧ wordVal l = a}) :=
            (Submodule.span_union _ _).symm
          intro x hx y hy
          rw [hspan] at hx hy ⊢
          refine Submodule.span_induction (fun a ha => ?_) (by simp)
            (fun a₁ a₂ _ _ h1 h2 => by rw [add_mul]; exact add_mem h1 h2)
            (fun c a _ ha => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha) hx
          refine Submodule.span_induction (fun b hb => hspan ▸ hgen a ha b hb) (by simp)
            (fun b₁ b₂ _ _ h1 h2 => by rw [mul_add]; exact add_mem h1 h2)
            (fun c b _ hb => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb) hy
        exact hmul_sub x₀ hx₀ y₀ hy₀
      one_mem' := by
        rw [← pIdemp_sum (K := K) (src := src) (tgt := tgt)]
        exact Submodule.mem_sup_left
          (sum_mem fun v _ => Submodule.subset_span ⟨v, rfl⟩)
      algebraMap_mem' := fun c => by
        rw [Algebra.algebraMap_eq_smul_one, ← pIdemp_sum (K := K) (src := src) (tgt := tgt)]
        exact Submodule.mem_sup_left (Submodule.smul_mem _ c
          (sum_mem fun v _ => Submodule.subset_span ⟨v, rfl⟩))
      add_mem' := Submodule.add_mem _
      zero_mem' := Submodule.zero_mem _ }
  have hS_all_top : ∀ z : A, z ∈ (Submodule.span K (Set.range (pIdemp K src tgt)) ⊔ S_pos : Submodule K A) := by
    have hsurj : Function.Surjective (RingQuot.mkAlgHom K (PreprojRel K src tgt)) :=
      RingQuot.mkAlgHom_surjective K _
    intro z; obtain ⟨fz, rfl⟩ := hsurj z
    change fz ∈ S_all.comap (RingQuot.mkAlgHom K (PreprojRel K src tgt))
    have : S_all.comap (RingQuot.mkAlgHom K (PreprojRel K src tgt)) = ⊤ := by
      rw [eq_top_iff]
      have hle : Algebra.adjoin K (Set.range (FreeAlgebra.ι K (X := DoubleQuiverGen V E))) ≤
          S_all.comap (RingQuot.mkAlgHom K (PreprojRel K src tgt)) := by
        rw [Algebra.adjoin_le_iff]
        rintro _ ⟨v | x | x, rfl⟩
        · exact Submodule.mem_sup_left (Submodule.subset_span ⟨v, rfl⟩)
        · exact Submodule.mem_sup_right (Submodule.subset_span
            ⟨[(false, x)], by simp, by
              change pArr K src tgt x * 1 = (RingQuot.mkAlgHom K (PreprojRel K src tgt)) _
              rw [mul_one]; rfl⟩)
        · exact Submodule.mem_sup_right (Submodule.subset_span
            ⟨[(true, x)], by simp, by
              change pOp K src tgt x * 1 = (RingQuot.mkAlgHom K (PreprojRel K src tgt)) _
              rw [mul_one]; rfl⟩)
      rwa [FreeAlgebra.adjoin_range_ι] at hle
    rw [this]; trivial
  have haug_pos : ∀ y ∈ S_pos, augHom K src tgt y = 0 := fun y hy =>
    Submodule.span_induction
      (fun _ ⟨l, hl, he⟩ => by
        subst he
        rcases l with _ | ⟨⟨_ | _, x⟩, tl⟩; · simp at hl
        · simp [wordVal, tokVal, augHom]
        · simp [wordVal, tokVal, augHom])
      (map_zero _) (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun c _ _ h1 => by rw [map_smul, h1, smul_zero]) hy
  have hker_in_pos : ∀ z : A, augHom K src tgt z = 0 → z ∈ S_pos := by
    intro z hz
    rcases Submodule.mem_sup.mp (hS_all_top z) with ⟨x, hx, y, hy, rfl⟩
    have hxy : augHom K src tgt x = 0 := by rw [map_add, haug_pos y hy, add_zero] at hz; exact hz
    have hx0 : x = 0 := by
      have hlin : x ∈ Submodule.span K (Set.range (pIdemp K src tgt)) := hx
      have heq : x = ∑ v : V, (augHom K src tgt x v) • pIdemp K src tgt v := by
        refine Submodule.span_induction (fun _ ⟨w, he⟩ => ?_) (by simp)
          (fun a b _ _ ha hb => by
            conv_lhs => rw [ha, hb]
            simp [add_smul, Finset.sum_add_distrib])
          (fun c a _ ha => by
            conv_lhs => rw [ha]
            simp [Finset.smul_sum, smul_smul]) hlin
        subst he; simp [augHom, Finset.sum_ite_eq]
      rw [heq, hxy]; simp
    simpa [hx0] using hy
  let S_deg : ℕ → Submodule K A := fun k =>
    Submodule.span K {a : A | ∃ l : List (Bool × E), k ≤ l.length ∧ wordVal l = a}
  have hlist_deg : ∀ (lz : List A), 1 ≤ lz.length → (∀ z ∈ lz, z ∈ S_pos) →
      lz.prod ∈ S_deg lz.length := by
    intro lz hlz hall
    induction lz with
    | nil => simp at hlz
    | cons z zs ih =>
        have hz : z ∈ S_pos := hall z (by simp)
        rcases zs with _ | ⟨z₂, zs'⟩
        · simpa [S_deg, S_pos] using hz
        · have ihz := ih (by simp) (fun w hw => hall w (List.mem_cons_of_mem _ hw))
          simp only [List.prod_cons, List.length_cons] at ihz ⊢
          refine Submodule.span_induction (fun a ⟨l₁, h1, he1⟩ => ?_) (by simp)
            (fun _ _ _ _ h1 h2 => by rw [add_mul]; exact add_mem h1 h2)
            (fun c _ _ h1 => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h1) hz
          subst he1
          refine Submodule.span_induction (fun b ⟨l₂, h2, he2⟩ => ?_) (by simp)
            (fun _ _ _ _ h1 h2 => by rw [mul_add]; exact add_mem h1 h2)
            (fun c _ _ h1 => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1) ihz
          subst he2
          exact Submodule.subset_span ⟨l₁ ++ l₂, by simp; omega, by simp [wordVal]⟩
  refine ⟨Lmax, by dsimp [Lmax]; omega, fun lz hall hlen => ?_⟩
  have hmem : lz.prod ∈ S_deg Lmax := by
    rw [← hlen]
    exact hlist_deg lz (by rw [hlen]; dsimp [Lmax]; omega) (fun z hz => hker_in_pos z (hall z hz))
  refine Submodule.span_induction (fun a ⟨l, hl, he⟩ => he ▸ hword_zero (pot l) l le_rfl hl) rfl
    (fun _ _ _ _ h1 h2 => by rw [h1, h2, add_zero])
    (fun c _ _ h1 => by rw [h1, smul_zero]) hmem

/-- Arm-loop nilpotency along a simple arm `v_0 → v_1 → ... → v_L = c` (`L ≥ 1`). -/
lemma arm_loop_pow_zero {K : Type} [Field K] {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] (src tgt : E → V)
    (c : V) (hout_uniq : ∀ x y : E, src x = src y → x = y)
    (hin_uniq : ∀ x y : E, tgt x ≠ c → tgt x = tgt y → x = y)
    {L : ℕ} (hL : 1 ≤ L) (v : Fin (L + 1) → V) (ep : Fin L → E)
    (hs : ∀ t : Fin L, src (ep t) = v t.castSucc)
    (ht : ∀ t : Fin L, tgt (ep t) = v t.succ)
    (hleaf : ∀ x : E, tgt x ≠ v 0)
    (hnc : ∀ t : Fin L, t.1 + 1 < L → v t.succ ≠ c) :
    (pArr K src tgt (ep ⟨L - 1, Nat.sub_lt (by omega) Nat.one_pos⟩) *
      pOp K src tgt (ep ⟨L - 1, Nat.sub_lt (by omega) Nat.one_pos⟩)) ^ (L + 1) = 0 := by
  have hba0 : pOp K src tgt (ep ⟨0, hL⟩) * pArr K src tgt (ep ⟨0, hL⟩) = 0 := by
    have hm := pMesh_at (K := K) (src := src) (tgt := tgt) (v 0)
    have hr : (∑ x : E, if tgt x = v 0 then pArr K src tgt x * pOp K src tgt x else 0) = 0 :=
      Finset.sum_eq_zero fun x _ => if_neg (hleaf x)
    rw [hr, Finset.sum_eq_single (ep ⟨0, hL⟩)] at hm
    · simpa [hs ⟨0, hL⟩] using hm
    · intro z _ hz; exact if_neg fun h => hz (hout_uniq z _ (h.trans (hs ⟨0, hL⟩).symm))
    · simp
  have hpow_comm : ∀ (p q : PreprojectiveAlgebra K src tgt) (m : ℕ),
      (p * q) ^ (m + 1) = p * (q * p) ^ m * q := by
    intro p q m
    induction m with
    | zero => simp
    | succ m ihm => rw [pow_succ, ihm, pow_succ]; simp [mul_assoc]
  have hstep : ∀ (t : ℕ) (htL : t < L),
      (pArr K src tgt (ep ⟨t, htL⟩) * pOp K src tgt (ep ⟨t, htL⟩)) ^ (t + 2) = 0 := by
    intro t
    induction t with
    | zero =>
        intro htL
        rw [show (0 + 2 : ℕ) = 1 + 1 from rfl, hpow_comm, pow_one, hba0, mul_zero, zero_mul]
    | succ t iht =>
        intro htL
        have hvc : v (⟨t, by omega⟩ : Fin L).succ ≠ c := hnc ⟨t, by omega⟩ (by simp; omega)
        have hm := pMesh_at (K := K) (src := src) (tgt := tgt) (v ⟨t + 1, by omega⟩)
        have hl : (∑ x : E, if src x = v ⟨t + 1, by omega⟩ then
            pOp K src tgt x * pArr K src tgt x else 0) =
            pOp K src tgt (ep ⟨t + 1, htL⟩) * pArr K src tgt (ep ⟨t + 1, htL⟩) := by
          rw [Finset.sum_eq_single (ep ⟨t + 1, htL⟩)]
          · have := hs ⟨t + 1, htL⟩; simp at this; simp [this]
          · intro z _ hz; refine if_neg fun h => hz (hout_uniq z _ ?_)
            have := hs ⟨t + 1, htL⟩; simp at this; exact h.trans this.symm
          · simp
        have hr : (∑ x : E, if tgt x = v ⟨t + 1, by omega⟩ then
            pArr K src tgt x * pOp K src tgt x else 0) =
            pArr K src tgt (ep ⟨t, by omega⟩) * pOp K src tgt (ep ⟨t, by omega⟩) := by
          rw [Finset.sum_eq_single (ep ⟨t, by omega⟩)]
          · have := ht ⟨t, by omega⟩; simp at this; simp [this]
          · intro z _ hz; refine if_neg fun h => hz (hin_uniq z _ ?_ ?_)
            · rw [h]; exact hvc
            · have := ht ⟨t, by omega⟩; simp at this; exact h.trans this.symm
          · simp
        rw [hl, hr] at hm
        rw [show t + 1 + 2 = (t + 2) + 1 by omega, hpow_comm, hm, iht (by omega),
          mul_zero, zero_mul]
  have := hstep (L - 1) (by omega)
  rwa [show L - 1 + 2 = L + 1 by omega] at this

end Nilpotency

/-! ### Instantiation on `DynkinDE` (`D_n` for `n ≥ 4`, `E_6`, `E_7`, `E_8`) and projective obstruction -/

section DynkinInst

/-- Inward-pointing standard orientation of `G : DynkinDE` (every edge points toward branch `c`). -/
def inCenter : (G : DynkinDE) → Fin G.rank
  | .D n h => ⟨n - 3, by dsimp [DynkinDE.rank]; omega⟩
  | .E6 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 3))⟩
  | .E7 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 4))⟩
  | .E8 => ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos 5))⟩

def inDist : (G : DynkinDE) → Fin G.rank → ℕ
  | .D n _, v => if v.1 ≤ n - 3 then (n - 3) - v.1 else 1
  | .E6, v => if v.1 ≤ 2 then 2 - v.1 else if v.1 ≤ 4 then v.1 - 2 else 1
  | .E7, v => if v.1 ≤ 2 then 2 - v.1 else if v.1 ≤ 5 then v.1 - 2 else 1
  | .E8, v => if v.1 ≤ 2 then 2 - v.1 else if v.1 ≤ 6 then v.1 - 2 else 1

def inSrc (G : DynkinDE) (e : Fin (G.rank - 1)) : Fin G.rank :=
  let p := G.edgeEndpoints e
  if inDist G p.1 > inDist G p.2 then p.1 else p.2

def inTgt (G : DynkinDE) (e : Fin (G.rank - 1)) : Fin G.rank :=
  let p := G.edgeEndpoints e
  if inDist G p.1 > inDist G p.2 then p.2 else p.1

lemma in_isOrientation (G : DynkinDE) : G.IsOrientation (inSrc G) (inTgt G) := by
  intro e; dsimp [inSrc, inTgt]; split_ifs <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]

lemma pull_corner_branch {K : Type} [Field K] {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (s t : E → V) (b₁ b₂ : E) {k : ℕ} (hk : 1 ≤ k)
    (vp : Fin (k + 1) → V) (ep : Fin k → E)
    (hinj : Function.Injective ep)
    (hs' : ∀ j, s (ep j) = vp j.castSucc) (ht' : ∀ j, t (ep j) = vp j.succ)
    (hb1 : t b₁ = vp (Fin.last k)) (hb2 : t b₂ = vp (Fin.last k))
    (hb12 : b₁ ≠ b₂) (hnb1 : ∀ j, ep j ≠ b₁) (hnb2 : ∀ j, ep j ≠ b₂) :
    ∃ z : PreprojectiveAlgebra K s t,
      augHom K s t z = 0 ∧ pIdemp K s t (vp 0) * z = z ∧
        z * pIdemp K s t (vp 0) = z ∧ z ≠ 0 := by
  let s' : E → V := fun x => if x = b₁ ∨ x = b₂ then t x else s x
  let t' : E → V := fun x => if x = b₁ ∨ x = b₂ then s x else t x
  let φ := preprojFlipEquiv (K := K) (V := V) s' t' s t (fun x => by
    by_cases hx : x = b₁ ∨ x = b₂
    · exact Or.inr ⟨if_pos hx, if_pos hx⟩
    · exact Or.inl ⟨if_neg hx, if_neg hx⟩)
  obtain ⟨z', hza, hzl, hzr, hz0⟩ :=
    exists_corner_branch_path (K := K) (V := V) (src := s') (tgt := t') hk vp ep b₁ b₂ hinj
      (fun j => by simp [s', hnb1 j, hnb2 j, hs' j])
      (fun j => by simp [t', hnb1 j, hnb2 j, ht' j])
      (by simp [s', hb1]) (by simp [s', hb2]) hb12 hnb1 hnb2
  have haug_comm : (augHom K s t).comp φ.toAlgHom = augHom K s' t' := by
    refine preproj_algHom_ext (fun w => by simp [φ, preprojFlipEquiv, augHom])
      (fun x => ?_) (fun x => ?_)
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, φ, preprojFlipEquiv,
        AlgEquiv.ofAlgHom_apply, preprojLift_arr]
      split_ifs <;> simp [augHom]
    · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, φ, preprojFlipEquiv,
        AlgEquiv.ofAlgHom_apply, preprojLift_op]
      split_ifs <;> simp [augHom]
  have hid_φ : φ (pIdemp K s' t' (vp 0)) = pIdemp K s t (vp 0) := by simp [φ, preprojFlipEquiv]
  refine ⟨φ z', (congr_arg (· z') haug_comm).trans hza, ?_, ?_,
    fun h => hz0 (φ.injective (h.trans (map_zero φ).symm))⟩
  · rw [← hid_φ, ← map_mul, hzl]
  · rw [← hid_φ, ← map_mul, hzr]

lemma preproj_neg_pow {K : Type} [Field K] {V E : Type}
    [Fintype V] [Fintype E] [DecidableEq V] {s t : E → V}
    (a : PreprojectiveAlgebra K s t) (m : ℕ) (ha : a ^ m = 0) : (-a) ^ m = 0 := by
  have h1 : (-a) ^ m = (-1) ^ m * a ^ m := neg_pow a m
  rw [h1, ha, mul_zero]

lemma preproj_nilpotent_and_corners_Er (K : Type) [Field K] (G : DynkinDE)
    (hG : G = .E6 ∨ G = .E7 ∨ G = .E8) :
    (∃ N : ℕ, 1 ≤ N ∧ ∀ l : List (PreprojectiveAlgebra K (inSrc G) (inTgt G)),
      (∀ z ∈ l, augHom K (inSrc G) (inTgt G) z = 0) → l.length = N → l.prod = 0) ∧
    (∀ v : Fin G.rank, ∃ z : PreprojectiveAlgebra K (inSrc G) (inTgt G),
      augHom K (inSrc G) (inTgt G) z = 0 ∧
        pIdemp K (inSrc G) (inTgt G) v * z = z ∧
        z * pIdemp K (inSrc G) (inTgt G) v = z ∧ z ≠ 0) := by
  let s := inSrc G; let t := inTgt G
  have hr_bd : 6 ≤ G.rank ∧ G.rank ≤ 8 := by rcases hG with rfl | rfl | rfl <;> simp [DynkinDE.rank]
  have hst : ∀ e : Fin (G.rank - 1),
      (e.1 < 2 → (s e).1 = e.1 ∧ (t e).1 = e.1 + 1) ∧
      (2 ≤ e.1 → e.1 < G.rank - 2 → (s e).1 = e.1 + 1 ∧ (t e).1 = e.1) ∧
      (e.1 = G.rank - 2 → (s e).1 = G.rank - 1 ∧ (t e).1 = 2) := by
    intro e
    rcases hG with rfl | rfl | rfl <;> fin_cases e <;>
      simp [s, t, inSrc, inTgt, DynkinDE.edgeEndpoints, DynkinDE.rank, inDist]
  have hc_val : (inCenter G).1 = 2 := by rcases hG with rfl | rfl | rfl <;> rfl
  have hout : ∀ x y : Fin (G.rank - 1), s x = s y → x = y := by
    intro x y hxy; have hv := congr_arg Fin.val hxy
    have hx := hst x; have hy := hst y; have := x.2; have := y.2; apply Fin.ext
    by_cases x1 : x.1 < 2 <;> by_cases x2 : x.1 < G.rank - 2 <;>
      by_cases y1 : y.1 < 2 <;> by_cases y2 : y.1 < G.rank - 2 <;> omega
  have hin : ∀ x y : Fin (G.rank - 1), t x ≠ inCenter G → t x = t y → x = y := by
    intro x y hxc hxy
    have hne2 : (t x).1 ≠ 2 := fun h => hxc (Fin.ext (h.trans hc_val.symm))
    have hv := congr_arg Fin.val hxy
    have hx := hst x; have hy := hst y; have := x.2; have := y.2; apply Fin.ext
    by_cases x1 : x.1 < 2 <;> by_cases x2 : x.1 < G.rank - 2 <;>
      by_cases y1 : y.1 < 2 <;> by_cases y2 : y.1 < G.rank - 2 <;> omega
  let e₀ : Fin (G.rank - 1) := ⟨G.rank - 2, by omega⟩
  let e₁ : Fin (G.rank - 1) := ⟨1, by omega⟩
  let e₂ : Fin (G.rank - 1) := ⟨2, by omega⟩
  have h01 : e₀ ≠ e₁ := fun h => by have := congr_arg Fin.val h; change G.rank - 2 = 1 at this; omega
  have h02 : e₀ ≠ e₂ := fun h => by have := congr_arg Fin.val h; change G.rank - 2 = 2 at this; omega
  have h12 : e₁ ≠ e₂ := fun h => by have := congr_arg Fin.val h; change 1 = 2 at this; omega
  have htc : ∀ x : Fin (G.rank - 1), t x = inCenter G ↔ x = e₀ ∨ x = e₁ ∨ x = e₂ := by
    intro x; simp only [Fin.ext_iff, hc_val]
    change (t x).1 = 2 ↔ x.1 = G.rank - 2 ∨ x.1 = 1 ∨ x.1 = 2
    have hx := hst x; have := x.2
    by_cases x1 : x.1 < 2 <;> by_cases x2 : x.1 < G.rank - 2 <;> omega
  have hsc : ∀ x : Fin (G.rank - 1), s x ≠ inCenter G := by
    intro x h; have hv := congr_arg Fin.val h; rw [hc_val] at hv
    have hx := hst x; have := x.2
    by_cases x1 : x.1 < 2 <;> by_cases x2 : x.1 < G.rank - 2 <;> omega
  have hleaf_ne : ∀ (w : Fin G.rank), w.1 = 0 ∨ w.1 = G.rank - 2 ∨ w.1 = G.rank - 1 →
      ∀ x : Fin (G.rank - 1), t x ≠ w := by
    intro w hw x h; have hv := congr_arg Fin.val h
    have hx := hst x; have := x.2
    by_cases x1 : x.1 < 2 <;> by_cases x2 : x.1 < G.rank - 2 <;> omega
  let u₀ := pArr K s t e₀ * pOp K s t e₀
  let u₁ := pArr K s t e₁ * pOp K s t e₁
  let u₂ := pArr K s t e₂ * pOp K s t e₂
  have hu₀ : u₀ ^ 2 = 0 :=
    arm_loop_pow_zero (K := K) s t (inCenter G) hout hin (L := 1) le_rfl
      ![⟨G.rank - 1, by omega⟩, inCenter G] ![e₀]
      (fun i => by fin_cases i; exact Fin.ext ((hst e₀).2.2 rfl).1)
      (fun i => by fin_cases i; exact Fin.ext (((hst e₀).2.2 rfl).2.trans hc_val.symm))
      (hleaf_ne _ (Or.inr (Or.inr rfl)))
      (fun i hi => by fin_cases i; simp at hi)
  have hu₁ : u₁ ^ 3 = 0 := by
    exact arm_loop_pow_zero (K := K) s t (inCenter G) hout hin (L := 2) (by omega)
      ![⟨0, by omega⟩, ⟨1, by omega⟩, inCenter G] ![⟨0, by omega⟩, e₁]
      (fun i => by fin_cases i <;> [exact Fin.ext ((hst ⟨0, by omega⟩).1 (show (0 : ℕ) < 2 by omega)).1;
        exact Fin.ext ((hst e₁).1 (show (1 : ℕ) < 2 by omega)).1])
      (fun i => by fin_cases i <;> [exact Fin.ext ((hst ⟨0, by omega⟩).1 (show (0 : ℕ) < 2 by omega)).2;
        exact Fin.ext (((hst e₁).1 (show (1 : ℕ) < 2 by omega)).2.trans hc_val.symm)])
      (hleaf_ne _ (Or.inl rfl))
      (fun i hi => by
        fin_cases i
        · intro h; have hv := congr_arg Fin.val h; rw [hc_val] at hv; change 1 = 2 at hv; omega
        · simp at hi)
  have hu₂ : u₂ ^ 5 = 0 := by
    have harm := arm_loop_pow_zero (K := K) s t (inCenter G) hout hin (L := G.rank - 4) (by omega)
      (fun j => ⟨G.rank - 2 - j.1, by omega⟩)
      (fun j => ⟨G.rank - 3 - j.1, by omega⟩)
      (fun j => Fin.ext (by
        have h1 := ((hst ⟨G.rank - 3 - j.1, by omega⟩).2.1
          (by change 2 ≤ G.rank - 3 - j.1; omega)
          (by change G.rank - 3 - j.1 < G.rank - 2; omega)).1
        change (s _).1 = G.rank - 3 - j.1 + 1 at h1
        change (s _).1 = G.rank - 2 - j.1; omega))
      (fun j => Fin.ext (by
        have h1 := ((hst ⟨G.rank - 3 - j.1, by omega⟩).2.1
          (by change 2 ≤ G.rank - 3 - j.1; omega)
          (by change G.rank - 3 - j.1 < G.rank - 2; omega)).2
        change (t _).1 = G.rank - 3 - j.1 at h1
        change (t _).1 = G.rank - 2 - (j.1 + 1); omega))
      (hleaf_ne _ (Or.inr (Or.inl rfl)))
      (fun j hj h => by
        have hv := congr_arg Fin.val h; rw [hc_val] at hv
        change G.rank - 2 - (j.1 + 1) = 2 at hv; omega)
    have hidx_e2 : (⟨G.rank - 3 - (⟨G.rank - 4 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ :
        Fin (G.rank - 4)).1, by omega⟩ : Fin (G.rank - 1)) = e₂ :=
      Fin.ext (show G.rank - 3 - (G.rank - 4 - 1) = 2 by omega)
    have harm' : (pArr K s t e₂ * pOp K s t e₂) ^ (G.rank - 4 + 1) = 0 := by
      simpa only [hidx_e2] using harm
    clear harm; rename' harm' => harm
    obtain ⟨d, hd⟩ : ∃ d, 5 = (G.rank - 4 + 1) + d := ⟨5 - (G.rank - 4 + 1), by omega⟩
    rw [hd, pow_add, harm, zero_mul]
  have hsum : u₀ + u₁ + u₂ = 0 := by
    have hm := (pMesh_at (K := K) (src := s) (tgt := t) (inCenter G)).symm
    rw [Finset.sum_eq_zero fun x _ => if_neg (hsc x)] at hm
    rw [← hm]
    rw [← Finset.sum_subset (Finset.subset_univ ({e₀, e₁, e₂} : Finset _)) fun x _ hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact if_neg fun h => by rcases (htc x).mp h with rfl | rfl | rfl <;> tauto]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp [(htc e₀).mpr (Or.inl rfl), (htc e₁).mpr (Or.inr (Or.inl rfl)),
      (htc e₂).mpr (Or.inr (Or.inr rfl)), u₀, u₁, u₂, add_assoc]
  have h5 : (u₀ + u₁) ^ 5 = 0 := by
    rw [eq_neg_of_add_eq_zero_left hsum]; exact preproj_neg_pow (K := K) (s := s) (t := t) u₂ 5 hu₂
  refine ⟨arrowIdeal_nilpotent_of_starTree s t (inCenter G) (inDist G) G.rank
    (fun v => by
      rcases hG with rfl | rfl | rfl <;> fin_cases v <;>
        simp [inDist, inCenter, Fin.ext_iff])
    (fun v => by rcases hG with rfl | rfl | rfl <;> fin_cases v <;> simp [inDist, DynkinDE.rank])
    (fun x => by
      rcases hG with rfl | rfl | rfl <;> fin_cases x <;>
        simp [s, t, inSrc, inTgt, DynkinDE.edgeEndpoints, DynkinDE.rank, inDist])
    hout hin
    ⟨e₀, e₁, e₂, h01, h02, h12, htc, hu₀, 20,
      evalWord3_zero u₀ u₁ u₂ hsum 20
        (evalWord_zero_E u₀ u₁ (by simpa [sq] using hu₀)
          (by simpa [pow_succ, pow_zero, mul_assoc] using hu₁) h5)⟩, ?_⟩
  intro v
  by_cases hv0 : v.1 = 0
  · rw [show v = ⟨0, by omega⟩ from Fin.ext hv0]
    exact pull_corner_branch s t e₀ e₂ (k := 2) (by omega)
      ![⟨0, by omega⟩, ⟨1, by omega⟩, inCenter G] ![⟨0, by omega⟩, e₁]
      (fun a b h => by
        fin_cases a <;> fin_cases b
        · rfl
        · exfalso; exact absurd (congr_arg Fin.val h) (by change 0 ≠ 1; omega)
        · exfalso; exact absurd (congr_arg Fin.val h) (by change 1 ≠ 0; omega)
        · rfl)
      (fun j => by fin_cases j <;> [exact Fin.ext ((hst ⟨0, by omega⟩).1 (show (0 : ℕ) < 2 by omega)).1;
        exact Fin.ext ((hst e₁).1 (show (1 : ℕ) < 2 by omega)).1])
      (fun j => by fin_cases j <;> [exact Fin.ext ((hst ⟨0, by omega⟩).1 (show (0 : ℕ) < 2 by omega)).2;
        exact Fin.ext (((hst e₁).1 (show (1 : ℕ) < 2 by omega)).2.trans hc_val.symm)])
      ((htc e₀).mpr (Or.inl rfl)) ((htc e₂).mpr (Or.inr (Or.inr rfl))) h02
      (fun j h => by
        have hv := congr_arg Fin.val h
        fin_cases j <;> [change 0 = G.rank - 2 at hv; change 1 = G.rank - 2 at hv] <;> omega)
      (fun j h => by
        have hv := congr_arg Fin.val h
        fin_cases j <;> [change 0 = 2 at hv; change 1 = 2 at hv] <;> omega)
  · by_cases hvm : v.1 < G.rank - 2
    · refine exists_corner_deg2 v ⟨v.1 - 1, by omega⟩ ⟨v.1, by omega⟩
        (fun h => by have hv := congr_arg Fin.val h; change v.1 - 1 = v.1 at hv; omega)
        (by by_cases hv2 : v.1 ≤ 2
            · refine Or.inr (Fin.ext ?_)
              have h1 : (t ⟨v.1 - 1, by omega⟩).1 = v.1 - 1 + 1 :=
                ((hst ⟨v.1 - 1, by omega⟩).1 (show v.1 - 1 < 2 by omega)).2
              exact h1.trans (Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0))
            · refine Or.inl (Fin.ext ?_)
              have h1 : (s ⟨v.1 - 1, by omega⟩).1 = v.1 - 1 + 1 :=
                ((hst ⟨v.1 - 1, by omega⟩).2.1
                  (show 2 ≤ v.1 - 1 by omega) (show v.1 - 1 < G.rank - 2 by omega)).1
              exact h1.trans (Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)))
        (by by_cases hv1 : v.1 = 1
            · exact Or.inl (Fin.ext (by
                have h1 := ((hst ⟨v.1, by omega⟩).1 (by change v.1 < 2; omega)).1
                change (s _).1 = v.1 at h1; exact h1))
            · exact Or.inr (Fin.ext (by
                have h1 := ((hst ⟨v.1, by omega⟩).2.1
                  (by change 2 ≤ v.1; omega) (by change v.1 < G.rank - 2; omega)).2
                change (t _).1 = v.1 at h1; exact h1)))
    · by_cases hvr2 : v.1 = G.rank - 2
      · rw [show v = ⟨G.rank - 2, by omega⟩ from Fin.ext hvr2]
        exact pull_corner_branch s t e₀ e₁ (k := G.rank - 4) (by omega)
          (fun j => ⟨G.rank - 2 - j.1, by omega⟩) (fun j => ⟨G.rank - 3 - j.1, by omega⟩)
          (fun a b h => by
            have hv := congr_arg Fin.val h
            change G.rank - 3 - a.1 = G.rank - 3 - b.1 at hv; exact Fin.ext (by omega))
          (fun j => Fin.ext (by
            have h1 := ((hst ⟨G.rank - 3 - j.1, by omega⟩).2.1
              (by change 2 ≤ G.rank - 3 - j.1; omega)
              (by change G.rank - 3 - j.1 < G.rank - 2; omega)).1
            change (s _).1 = G.rank - 3 - j.1 + 1 at h1
            change (s _).1 = G.rank - 2 - j.1; omega))
          (fun j => Fin.ext (by
            have h1 := ((hst ⟨G.rank - 3 - j.1, by omega⟩).2.1
              (by change 2 ≤ G.rank - 3 - j.1; omega)
              (by change G.rank - 3 - j.1 < G.rank - 2; omega)).2
            change (t _).1 = G.rank - 3 - j.1 at h1
            change (t _).1 = G.rank - 2 - (j.1 + 1); omega))
          (by rw [(htc e₀).mpr (Or.inl rfl)]; exact Fin.ext (by
                rw [hc_val]; change 2 = G.rank - 2 - (G.rank - 4); omega))
          (by rw [(htc e₁).mpr (Or.inr (Or.inl rfl))]; exact Fin.ext (by
                rw [hc_val]; change 2 = G.rank - 2 - (G.rank - 4); omega))
          h01
          (fun j h => by
            have hv := congr_arg Fin.val h; change G.rank - 3 - j.1 = G.rank - 2 at hv; omega)
          (fun j h => by
            have hv : G.rank - 3 - j.1 = 1 := congr_arg Fin.val h
            exact absurd hv (Nat.ne_of_gt (by have := j.2; omega)))
      · have hvlt : v.1 < G.rank := v.2
        have hv_eq : v.1 = G.rank - 1 := by omega
        rw [show v = ⟨G.rank - 1, by omega⟩ from Fin.ext hv_eq]
        exact pull_corner_branch s t e₁ e₂ (k := 1) le_rfl
          ![⟨G.rank - 1, by omega⟩, inCenter G] ![e₀]
          (fun a b _ => Subsingleton.elim a b)
          (fun j => by fin_cases j; exact Fin.ext ((hst e₀).2.2 rfl).1)
          (fun j => by fin_cases j; exact Fin.ext (((hst e₀).2.2 rfl).2.trans hc_val.symm))
          ((htc e₁).mpr (Or.inr (Or.inl rfl))) ((htc e₂).mpr (Or.inr (Or.inr rfl))) h12
          (fun j => by fin_cases j; exact h01) (fun j => by fin_cases j; exact h02)

lemma preproj_nilpotent_and_corners (K : Type) [Field K] (G : DynkinDE) :
    (∃ N : ℕ, 1 ≤ N ∧ ∀ l : List (PreprojectiveAlgebra K (inSrc G) (inTgt G)),
      (∀ z ∈ l, augHom K (inSrc G) (inTgt G) z = 0) → l.length = N → l.prod = 0) ∧
    (∀ v : Fin G.rank, ∃ z : PreprojectiveAlgebra K (inSrc G) (inTgt G),
      augHom K (inSrc G) (inTgt G) z = 0 ∧
        pIdemp K (inSrc G) (inTgt G) v * z = z ∧
        z * pIdemp K (inSrc G) (inTgt G) v = z ∧ z ≠ 0) := by
  have hsum_c : ∀ (c : Fin G.rank) (e₀ e₁ e₂ : Fin (G.rank - 1)),
      e₀ ≠ e₁ → e₀ ≠ e₂ → e₁ ≠ e₂ →
      (∀ x, inSrc G x ≠ c) →
      (∀ x, inTgt G x = c ↔ x = e₀ ∨ x = e₁ ∨ x = e₂) →
      pArr K (inSrc G) (inTgt G) e₀ * pOp K (inSrc G) (inTgt G) e₀ +
        pArr K (inSrc G) (inTgt G) e₁ * pOp K (inSrc G) (inTgt G) e₁ +
        pArr K (inSrc G) (inTgt G) e₂ * pOp K (inSrc G) (inTgt G) e₂ = 0 := by
    intro c e₀ e₁ e₂ h01 h02 h12 hsc htc
    have hm := (pMesh_at (K := K) (src := inSrc G) (tgt := inTgt G) c).symm
    rw [Finset.sum_eq_zero fun x _ => if_neg (hsc x)] at hm
    rw [← hm]
    have hset : ({e₀, e₁, e₂} : Finset (Fin (G.rank - 1))) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hset fun x _ hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact if_neg fun h => by rcases (htc x).mp h with rfl | rfl | rfl <;> tauto]
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    simp [(htc e₀).mpr (Or.inl rfl), (htc e₁).mpr (Or.inr (Or.inl rfl)),
      (htc e₂).mpr (Or.inr (Or.inr rfl)), add_assoc]
  cases G with
  | D n hn =>
      let s := inSrc (.D n hn); let t := inTgt (.D n hn)
      have hst : ∀ e : Fin (n - 1),
          (e.1 < n - 3 → (s e).1 = e.1 ∧ (t e).1 = e.1 + 1) ∧
          (e.1 = n - 3 → (s e).1 = n - 2 ∧ (t e).1 = n - 3) ∧
          (e.1 = n - 2 → (s e).1 = n - 1 ∧ (t e).1 = n - 3) := by
        intro e
        refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
        · have hc1 : e.1 + 1 < n - 1 := by omega
          have hd : inDist (.D n hn) ⟨e.1, by dsimp [DynkinDE.rank]; omega⟩ >
              inDist (.D n hn) ⟨e.1 + 1, by dsimp [DynkinDE.rank]; omega⟩ := by
            simp only [inDist]; split_ifs <;> omega
          simp [s, t, inSrc, inTgt, DynkinDE.edgeEndpoints, hc1, hd]
        · have hc1 : e.1 + 1 < n - 1 := by omega
          have hd : ¬ (inDist (.D n hn) ⟨e.1, by dsimp [DynkinDE.rank]; omega⟩ >
              inDist (.D n hn) ⟨e.1 + 1, by dsimp [DynkinDE.rank]; omega⟩) := by
            simp only [inDist]; split_ifs <;> omega
          simp [s, t, inSrc, inTgt, DynkinDE.edgeEndpoints, hc1, hd]; omega
        · have hc1 : ¬ (e.1 + 1 < n - 1) := by omega
          have hd : ¬ (inDist (.D n hn) ⟨n - 3, by dsimp [DynkinDE.rank]; omega⟩ >
              inDist (.D n hn) ⟨n - 1, by dsimp [DynkinDE.rank]; omega⟩) := by
            simp only [inDist]; split_ifs <;> omega
          simp [s, t, inSrc, inTgt, DynkinDE.edgeEndpoints, hc1, hd]
      have hout : ∀ x y : Fin (n - 1), s x = s y → x = y := by
        intro x y hxy; have hv := congr_arg Fin.val hxy
        have hx := hst x; have hy := hst y; apply Fin.ext
        by_cases hx1 : x.1 < n - 3 <;> by_cases hx2 : x.1 = n - 3 <;>
          by_cases hy1 : y.1 < n - 3 <;> by_cases hy2 : y.1 = n - 3 <;>
          have := x.2 <;> have := y.2 <;> dsimp [DynkinDE.rank] at * <;> omega
      have hin : ∀ x y : Fin (n - 1), t x ≠ inCenter (.D n hn) → t x = t y → x = y := by
        intro x y hxc hxy
        have hxv : (t x).1 ≠ n - 3 := fun h => hxc (Fin.ext h)
        have hv := congr_arg Fin.val hxy
        have hx := hst x; have hy := hst y; apply Fin.ext
        by_cases hx1 : x.1 < n - 3 <;> by_cases hx2 : x.1 = n - 3 <;>
          by_cases hy1 : y.1 < n - 3 <;> by_cases hy2 : y.1 = n - 3 <;>
          have := x.2 <;> have := y.2 <;> dsimp [DynkinDE.rank] at * <;> omega
      let e₀ : Fin ((DynkinDE.D n hn).rank - 1) := ⟨n - 3, by dsimp [DynkinDE.rank]; omega⟩
      let e₁ : Fin ((DynkinDE.D n hn).rank - 1) := ⟨n - 2, by dsimp [DynkinDE.rank]; omega⟩
      let e₂ : Fin ((DynkinDE.D n hn).rank - 1) := ⟨n - 4, by dsimp [DynkinDE.rank]; omega⟩
      have h01 : e₀ ≠ e₁ := fun h => by have := congr_arg Fin.val h; change n - 3 = n - 2 at this; omega
      have h02 : e₀ ≠ e₂ := fun h => by have := congr_arg Fin.val h; change n - 3 = n - 4 at this; omega
      have h12 : e₁ ≠ e₂ := fun h => by have := congr_arg Fin.val h; change n - 2 = n - 4 at this; omega
      have htc : ∀ x : Fin ((DynkinDE.D n hn).rank - 1),
          t x = inCenter (.D n hn) ↔ x = e₀ ∨ x = e₁ ∨ x = e₂ := by
        intro x; simp only [Fin.ext_iff]
        change (t x).1 = n - 3 ↔ x.1 = n - 3 ∨ x.1 = n - 2 ∨ x.1 = n - 4
        have hx := hst x; have hxl : x.1 < n - 1 := x.2
        by_cases h1 : x.1 < n - 3 <;> by_cases h2 : x.1 = n - 3 <;> omega
      have hsc : ∀ x : Fin (n - 1), s x ≠ inCenter (.D n hn) := by
        intro x h; have hv := congr_arg Fin.val h; dsimp [inCenter] at hv
        have hx := hst x; have := x.2; dsimp [DynkinDE.rank] at *
        by_cases h1 : x.1 < n - 3 <;> by_cases h2 : x.1 = n - 3 <;> omega
      let u₀ := pArr K s t e₀ * pOp K s t e₀
      let u₁ := pArr K s t e₁ * pOp K s t e₁
      let u₂ := pArr K s t e₂ * pOp K s t e₂
      have hu₀ : u₀ ^ 2 = 0 :=
        arm_loop_pow_zero (K := K) s t (inCenter (.D n hn)) hout hin (L := 1) le_rfl
          ![⟨n - 2, by dsimp [DynkinDE.rank]; omega⟩, inCenter (.D n hn)] ![e₀]
          (fun i => by fin_cases i; exact Fin.ext ((hst e₀).2.1 rfl).1)
          (fun i => by fin_cases i; exact Fin.ext ((hst e₀).2.1 rfl).2)
          (fun x h => by
            have hv := congr_arg Fin.val h; have hx := hst x; have := x.2
            dsimp [DynkinDE.rank] at *
            by_cases h1 : x.1 < n - 3 <;> by_cases h2 : x.1 = n - 3 <;> omega)
          (fun i hi => by fin_cases i; simp at hi)
      have hu₁ : u₁ ^ 2 = 0 :=
        arm_loop_pow_zero (K := K) s t (inCenter (.D n hn)) hout hin (L := 1) le_rfl
          ![⟨n - 1, by dsimp [DynkinDE.rank]; omega⟩, inCenter (.D n hn)] ![e₁]
          (fun i => by fin_cases i; exact Fin.ext ((hst e₁).2.2 rfl).1)
          (fun i => by fin_cases i; exact Fin.ext ((hst e₁).2.2 rfl).2)
          (fun x h => by
            have hv := congr_arg Fin.val h; have hx := hst x; have := x.2
            dsimp [DynkinDE.rank] at *
            by_cases h1 : x.1 < n - 3 <;> by_cases h2 : x.1 = n - 3 <;> omega)
          (fun i hi => by fin_cases i; simp at hi)
      have hu₂ : u₂ ^ (n - 2) = 0 := by
        have := arm_loop_pow_zero (K := K) s t (inCenter (.D n hn)) hout hin (L := n - 3) (by omega)
          (fun j => ⟨j.1, show j.1 < n by omega⟩)
          (fun j => ⟨j.1, show j.1 < n - 1 by omega⟩)
          (fun j => Fin.ext ((hst ⟨j.1, by omega⟩).1 j.2).1)
          (fun j => Fin.ext ((hst ⟨j.1, by omega⟩).1 j.2).2)
          (fun x h => by
            have hv := congr_arg Fin.val h; have hx := hst x; have := x.2
            dsimp [DynkinDE.rank] at *
            by_cases h1 : x.1 < n - 3 <;> by_cases h2 : x.1 = n - 3 <;> omega)
          (fun j hj => by intro h; have hv := congr_arg Fin.val h; simp [inCenter] at hv; omega)
        rw [show n - 3 + 1 = n - 2 by omega] at this
        have hidx_e2 : (⟨(⟨n - 3 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin (n - 3)).1,
            show (⟨n - 3 - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : Fin (n - 3)).1 < n - 1 by
              omega⟩ : Fin ((DynkinDE.D n hn).rank - 1)) = e₂ :=
          Fin.ext (show n - 3 - 1 = n - 4 by omega)
        simpa only [hidx_e2] using this
      have hsum : u₀ + u₁ + u₂ = 0 := hsum_c (inCenter (.D n hn)) e₀ e₁ e₂ h01 h02 h12 hsc htc
      have hsum_pow : (u₀ + u₁) ^ (n - 2) = 0 := by
        rw [eq_neg_of_add_eq_zero_left hsum]; exact preproj_neg_pow (K := K) (s := s) (t := t) u₂ (n - 2) hu₂
      refine ⟨arrowIdeal_nilpotent_of_starTree s t (inCenter (.D n hn)) (inDist (.D n hn)) n
        (fun v => by
          have hvl : v.1 < n := v.2
          rw [Fin.ext_iff]
          show (if v.1 ≤ n - 3 then (n - 3) - v.1 else 1) = 0 ↔ v.1 = n - 3
          by_cases hle : v.1 ≤ n - 3
          · rw [if_pos hle]; omega
          · rw [if_neg hle]; omega)
        (fun v => by simp only [inDist]; split_ifs <;> omega)
        (fun x => by
          have hx := hst x; have := x.2; dsimp [DynkinDE.rank] at *
          by_cases h1 : x.1 < n - 3
          · rcases hx.1 h1 with ⟨hs, ht⟩; simp only [inDist, hs, ht]; split_ifs <;> omega
          · by_cases h2 : x.1 = n - 3
            · rcases hx.2.1 h2 with ⟨hs, ht⟩; simp only [inDist, hs, ht]; split_ifs <;> omega
            · rcases hx.2.2 (by omega) with ⟨hs, ht⟩; simp only [inDist, hs, ht]; split_ifs <;> omega)
        hout hin
        ⟨e₀, e₁, e₂, h01, h02, h12, htc, hu₀, n - 2 + 1,
          evalWord3_zero u₀ u₁ u₂ hsum (n - 2 + 1)
            (evalWord_zero_D u₀ u₁ (by simpa [sq] using hu₀) (by simpa [sq] using hu₁)
              (n - 2) (by omega) hsum_pow)⟩, ?_⟩
      intro v
      have hv_lt : v.1 < n := v.2
      by_cases hv0 : v.1 = 0
      · rw [show v = ⟨0, by dsimp [DynkinDE.rank]; omega⟩ from Fin.ext hv0]
        exact pull_corner_branch s t e₀ e₁ (k := n - 3) (by omega)
          (fun j => ⟨j.1, by dsimp [DynkinDE.rank]; omega⟩)
          (fun j => ⟨j.1, by dsimp [DynkinDE.rank]; omega⟩)
          (fun a b h => Fin.ext (by
            have hv : (⟨a.1, _⟩ : Fin ((DynkinDE.D n hn).rank - 1)) = ⟨b.1, _⟩ := h
            exact Fin.mk.inj hv))
          (fun j => Fin.ext ((hst ⟨j.1, by omega⟩).1 j.2).1)
          (fun j => Fin.ext ((hst ⟨j.1, by omega⟩).1 j.2).2)
          (Fin.ext ((hst e₀).2.1 rfl).2)
          (Fin.ext ((hst e₁).2.2 rfl).2)
          h01
          (fun j h => by have hv := congr_arg Fin.val h; change j.1 = n - 3 at hv; omega)
          (fun j h => by have hv := congr_arg Fin.val h; change j.1 = n - 2 at hv; omega)
      · by_cases hvm : v.1 ≤ n - 3
        · let x₁ : Fin ((DynkinDE.D n hn).rank - 1) := ⟨v.1 - 1, by dsimp [DynkinDE.rank]; omega⟩
          let x₂ : Fin ((DynkinDE.D n hn).rank - 1) := ⟨v.1, by dsimp [DynkinDE.rank]; omega⟩
          refine exists_corner_deg2 v x₁ x₂
            (fun h => by have hv := congr_arg Fin.val h; change v.1 - 1 = v.1 at hv; omega)
            (Or.inr (Fin.ext ((((hst x₁).1 (show v.1 - 1 < n - 3 by omega)).2).trans
              (Nat.sub_add_cancel (Nat.pos_of_ne_zero hv0)))))
            ?_
          by_cases hvc : v.1 = n - 3
          · exact Or.inr (Fin.ext
              (((hst x₂).2.1 (show v.1 = n - 3 by omega)).2.trans hvc.symm))
          · exact Or.inl (Fin.ext (by
              have h1 := ((hst x₂).1 (by change v.1 < n - 3; omega)).1
              exact h1))
        · by_cases hvn2 : v.1 = n - 2
          · exact pull_corner_branch s t e₁ e₂ (k := 1) le_rfl
              ![v, inCenter (.D n hn)] ![e₀]
              (fun a b _ => Subsingleton.elim a b)
              (fun i => by fin_cases i; exact Fin.ext (((hst e₀).2.1 rfl).1.trans hvn2.symm))
              (fun i => by fin_cases i; exact (htc e₀).mpr (Or.inl rfl))
              ((htc e₁).mpr (Or.inr (Or.inl rfl))) ((htc e₂).mpr (Or.inr (Or.inr rfl))) h12
              (fun i => by fin_cases i; exact h01) (fun i => by fin_cases i; exact h02)
          · have hvn1 : v.1 = n - 1 := by omega
            exact pull_corner_branch s t e₀ e₂ (k := 1) le_rfl
              ![v, inCenter (.D n hn)] ![e₁]
              (fun a b _ => Subsingleton.elim a b)
              (fun i => by fin_cases i; exact Fin.ext (((hst e₁).2.2 rfl).1.trans hvn1.symm))
              (fun i => by fin_cases i; exact (htc e₁).mpr (Or.inr (Or.inl rfl)))
              ((htc e₀).mpr (Or.inl rfl)) ((htc e₂).mpr (Or.inr (Or.inr rfl))) h02
              (fun i => by fin_cases i; exact h01.symm) (fun i => by fin_cases i; exact h12)
  | E6 => exact preproj_nilpotent_and_corners_Er K .E6 (Or.inl rfl)
  | E7 => exact preproj_nilpotent_and_corners_Er K .E7 (Or.inr (Or.inl rfl))
  | E8 => exact preproj_nilpotent_and_corners_Er K .E8 (Or.inr (Or.inr rfl))

/-- No nonzero projective module over `PreprojectiveAlgebra K src tgt` (for `G : DynkinDE`) has
only bijective nonzero endomorphisms. -/
theorem no_proj_divisionRing_end_preproj (K : Type) [Field K] (G : DynkinDE)
    (src tgt : Fin (G.rank - 1) → Fin G.rank) (hori : G.IsOrientation src tgt) :
    Nontrivial (PreprojectiveAlgebra K src tgt) ∧
      ∀ (M : Type) [AddCommGroup M] [Module (PreprojectiveAlgebra K src tgt) M],
        Nontrivial M → Module.Projective (PreprojectiveAlgebra K src tgt) M →
        ∃ f : M →ₗ[PreprojectiveAlgebra K src tgt] M, f ≠ 0 ∧ ¬ Function.Bijective f := by
  have hpos : 0 < G.rank := by cases G with | D n hn => dsimp [DynkinDE.rank]; omega | _ => simp [DynkinDE.rank]
  have : Nonempty (Fin G.rank) := ⟨⟨0, hpos⟩⟩
  refine ⟨preproj_nontrivial, ?_⟩
  -- Transport from standard inward orientation `(inSrc G, inTgt G)` via `preprojFlipEquiv`!
  have hflip : ∀ x : Fin (G.rank - 1),
      (inSrc G x = src x ∧ inTgt G x = tgt x) ∨ (inSrc G x = tgt x ∧ inTgt G x = src x) := by
    intro x
    rcases in_isOrientation G x with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hori x with ⟨g1, g2⟩ | ⟨g1, g2⟩ <;> simp [h1, h2, g1, g2]
  let φ := preprojFlipEquiv (K := K) (inSrc G) (inTgt G) src tgt hflip
  have haug : ∀ z, augHom K src tgt (φ z) = augHom K (inSrc G) (inTgt G) z := by
    have : (augHom K src tgt).comp φ.toAlgHom = augHom K (inSrc G) (inTgt G) := by
      refine preproj_algHom_ext (fun w => ?_) (fun x => ?_) (fun x => ?_)
      · simp [φ, preprojFlipEquiv, augHom]
      · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, φ, preprojFlipEquiv,
          AlgEquiv.ofAlgHom_apply, preprojLift_arr]; split_ifs <;> simp [augHom]
      · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, φ, preprojFlipEquiv,
          AlgEquiv.ofAlgHom_apply, preprojLift_op]; split_ifs <;> simp [augHom]
    exact fun z => congr_arg (· z) this
  rcases preproj_nilpotent_and_corners K G with ⟨⟨N, hN1, hnil₀⟩, hcorn₀⟩
  let B := PreprojectiveAlgebra K src tgt
  have hnilL : ∀ l : List B, (∀ z ∈ l, augHom K src tgt z = 0) → l.length = N → l.prod = 0 :=
    fun l hl hlen => by
      have h0 := hnil₀ (l.map φ.symm)
        (fun w hw => by rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
                        rw [← haug, φ.apply_symm_apply, hl z hz])
        (by simp [hlen])
      have h1 := congr_arg φ h0
      rw [map_list_prod, List.map_map, map_zero] at h1
      simpa [Function.comp_def] using h1
  have hnil : ∀ z : B, augHom K src tgt z = 0 → z ^ N = 0 := fun z hz => by
    rw [← List.prod_replicate]
    exact hnilL (List.replicate N z) (fun w hw => (List.eq_of_mem_replicate hw) ▸ hz)
      List.length_replicate
  let J : Submodule B B :=
    { carrier := {z : B | augHom K src tgt z = 0}
      add_mem' := fun {a b} ha hb => by change augHom K src tgt (a + b) = 0; rw [map_add, ha, hb, add_zero]
      zero_mem' := map_zero _
      smul_mem' := fun a {b} hb => by change augHom K src tgt (a * b) = 0; rw [map_mul, hb, mul_zero] }
  -- Define `JM k` inductively: `JM 0 = ⊤`, `JM (k + 1) = J • JM k`; `JM N = ⊥` since `J^N = 0`!
  intro M _ _ hMnt hMproj
  obtain ⟨ι, hι⟩ : ∃ (g : M →ₗ[B] (M →₀ B)),
      (Finsupp.linearCombination B (id : M → M)).comp g = LinearMap.id :=
    ⟨Module.projective_lifting_property (Finsupp.linearCombination B id) LinearMap.id
      (fun m => ⟨Finsupp.single m 1, by simp⟩) |> Classical.choose,
     Module.projective_lifting_property (Finsupp.linearCombination B id) LinearMap.id
      (fun m => ⟨Finsupp.single m 1, by simp⟩) |> Classical.choose_spec⟩
  -- Note: `J` is a two-sided ideal with every element nilpotent of index `N` — in fact `J^N = 0`!
  have hex_notJ : ∃ (m : M) (x₀ : M), ι m x₀ ∉ J := by
    by_contra hall; push Not at hall
    -- Pick any nonzero `m₀ : M`! Define the operator `T(m) = ι m` — actually consider the finite
    -- support `S = (ι m₀).support`, still can grow! Let's prove `∀ m, ι m x₀ ∈ J` fails using
    -- finite support: take `S = ⋃`? No, just strengthen `hnil₀` to `∀ f : Fin N → B, (∀ i, augHom (f i) = 0) → (List.ofFn f).prod = 0`!
    rcases exists_ne (0 : M) with ⟨m₀, hm₀⟩
    have hexp : ∀ (k : ℕ) (m : M),
        ∃ (t : ℕ) (c : Fin t → List B) (y : Fin t → M),
          (∀ i, (c i).length = k ∧ ∀ a ∈ c i, a ∈ J) ∧ m = ∑ i : Fin t, (c i).prod • y i := by
      intro k
      induction k with
      | zero => intro m; exact ⟨1, fun _ => [], fun _ => m, fun _ => ⟨rfl, by simp⟩, by simp⟩
      | succ k ih =>
          intro m
          rcases ih m with ⟨t, c, y, hc, rfl⟩
          -- Expand each `y i = ∑_{x ∈ (ι (y i)).support} (ι (y i) x) • x`!
          have hstep1 : ∀ y₀ : M, y₀ = ∑ x ∈ (ι y₀).support, (ι y₀ x) • x := fun y₀ => by
            have := congr_arg (· y₀) hι
            simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this.symm
          let idx := Σ i : Fin t, ↥((ι (y i)).support)
          let eqv := Fintype.equivFin idx
          refine ⟨Fintype.card idx,
            fun j => c (eqv.symm j).1 ++ [ι (y (eqv.symm j).1) (eqv.symm j).2.1],
            fun j => (eqv.symm j).2.1,
            fun j => ⟨by simp [(hc _).1], fun a ha => by
              simp only [List.mem_append, List.mem_singleton] at ha
              exact ha.elim (fun h => (hc _).2 a h) (fun h => h ▸ hall _ _)⟩, ?_⟩
          have hsum_eq : (∑ j : Fin (Fintype.card idx),
              (c (eqv.symm j).1 ++ [ι (y (eqv.symm j).1) (eqv.symm j).2.1]).prod •
                ((eqv.symm j).2.1 : M)) =
              ∑ p : idx, (c p.1 ++ [ι (y p.1) p.2.1]).prod • (p.2.1 : M) :=
            Fintype.sum_equiv eqv.symm _ _ fun _ => rfl
          have hsig : (∑ p : idx, (c p.1 ++ [ι (y p.1) p.2.1]).prod • (p.2.1 : M)) =
              ∑ i : Fin t, ∑ x : ↥((ι (y i)).support), (c i ++ [ι (y i) x.1]).prod • (x.1 : M) :=
            Fintype.sum_sigma (f := fun p : idx => (c p.1 ++ [ι (y p.1) p.2.1]).prod • (p.2.1 : M))
          rw [hsum_eq, hsig]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_lhs => rw [hstep1 (y i)]
          rw [Finset.smul_sum, ← Finset.sum_coe_sort]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp [mul_smul]
    rcases hexp N m₀ with ⟨t, c, y, hc, hm0eq⟩
    refine hm₀ (hm0eq.trans (Finset.sum_eq_zero fun i _ => ?_))
    rw [hnilL (c i) (hc i).2 (hc i).1, zero_smul]
  rcases hex_notJ with ⟨m, x₀, hnotJ⟩
  -- Since `∑_v e_v = 1`, there is `v : Fin G.rank` with `e_v * ι m x₀ ∉ J`, i.e., `augHom (ι m x₀) v ≠ 0`!
  obtain ⟨v, hv⟩ : ∃ v : Fin G.rank, augHom K src tgt (ι m x₀) v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hnotJ (funext hall)
  let ev : B := pIdemp K src tgt v
  let c : K := augHom K src tgt (ι m x₀) v
  -- Define `β₀ : M →ₗ[B] B`, `y ↦ (ι y x₀) * (c⁻¹ • ev)`!
  let β₀ : M →ₗ[B] B :=
    { toFun := fun y => ι y x₀ * (algebraMap K B c⁻¹ * ev)
      map_add' := fun y₁ y₂ => by simp [add_mul]
      map_smul' := fun b y => by simp [mul_assoc] }
  -- Compute `u := β₀ (ev • m) = ev + w` where `w ∈ J` and `ev * w = w = w * ev`!
  let u : B := β₀ (ev • m)
  let w : B := u - ev
  have hu_val : u = ev * ι m x₀ * (algebraMap K B c⁻¹ * ev) := by
    change ι (ev • m) x₀ * (algebraMap K B c⁻¹ * ev) = _
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hwJ : w ∈ J := by
    change augHom K src tgt (u - ev) = 0
    rw [hu_val]; ext v'
    have hcm : augHom K src tgt (algebraMap K B c⁻¹) v' = c⁻¹ := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]; simp
    have hev_aug : augHom K src tgt ev v' = if v = v' then 1 else 0 := by simp [ev, augHom]
    simp only [map_sub, map_mul, Pi.sub_apply, Pi.mul_apply, hcm, hev_aug]
    by_cases hvv : v = v'
    · subst hvv; simp [c, mul_inv_cancel₀ hv]
    · simp [hvv]
  have hw_nil : w ^ N = 0 := hnil w hwJ
  have hev_idem : ev * ev = ev := (pIdemp_mul v v).trans (if_pos rfl)
  have hev_u : ev * u = u ∧ u * ev = u := by
    refine ⟨?_, ?_⟩
    · rw [hu_val, ← mul_assoc ev (ev * ι m x₀), ← mul_assoc ev ev, hev_idem]
    · rw [hu_val, mul_assoc, mul_assoc (algebraMap K B c⁻¹), hev_idem]
  have hev_w : ev * w = w ∧ w * ev = w :=
    ⟨by simp [w, mul_sub, hev_u.1, hev_idem], by simp [w, sub_mul, hev_u.2, hev_idem]⟩
  -- Geometric inverse `u' = ∑_{k < N} (-w)^k * ev`: `u * u' = ev`!
  let u' : B := (∑ k ∈ Finset.range N, (-w) ^ k) * ev
  have huu' : u * u' = ev := by
    have hu_eq : u = ev - (-w) := by simp [w]
    have hcomm : ∀ k : ℕ, ev * (-w) ^ k = (-w) ^ k * ev := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
          have hnw : ev * (-w) = (-w) * ev := by
            rw [preproj_mul_neg, preproj_neg_mul, hev_w.1, hev_w.2]
          calc ev * (-w) ^ (k + 1) = (ev * (-w)) * (-w) ^ k := by rw [pow_succ', mul_assoc]
            _ = (-w) * (ev * (-w) ^ k) := by rw [hnw, mul_assoc]
            _ = (-w) ^ (k + 1) * ev := by rw [ih, ← mul_assoc, ← pow_succ']
    have htel : (ev - (-w)) * (∑ k ∈ Finset.range N, (-w) ^ k) * ev =
        (ev - (-w) ^ N) * ev := by
      have : ∀ m : ℕ, (ev - (-w)) * (∑ k ∈ Finset.range m, (-w) ^ k) * ev =
          (ev - (-w) ^ m) * ev := by
        intro m; induction m with
        | zero => rw [Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul, pow_zero, sub_mul, hev_idem, one_mul, sub_self]
        | succ m ihm =>
            have hevm : ev * (-w) ^ m * ev = (-w) ^ m * ev := by
              rw [hcomm m, mul_assoc, hev_idem]
            have hstep : (ev - (-w)) * ((-w) ^ m) * ev =
                (-w) ^ m * ev - (-w) ^ (m + 1) * ev := by
              rw [sub_mul, sub_mul, hevm, ← pow_succ']
            rw [Finset.sum_range_succ, mul_add, add_mul, ihm, hstep, sub_mul, sub_mul]
            abel
      exact this N
    rw [hu_eq, ← mul_assoc, htel, preproj_neg_pow (K := K) (s := src) (t := tgt) w N hw_nil, sub_zero, hev_idem]
  -- Pick nonzero corner element `z ∈ ev * J * ev`!
  obtain ⟨z₀, hz₀a, hz₀l, hz₀r, hz₀ne⟩ := hcorn₀ v
  let z : B := φ z₀
  have hza : z ∈ J := (haug z₀).trans hz₀a
  have hpid : φ (pIdemp K (inSrc G) (inTgt G) v) = ev := by simp [φ, preprojFlipEquiv, ev]
  have hzl : ev * z = z := by rw [← hpid, ← map_mul, hz₀l]
  have hzr : z * ev = z := by rw [← hpid, ← map_mul, hz₀r]
  have hzne : z ≠ 0 := fun h => hz₀ne (φ.injective (h.trans (map_zero φ).symm))
  have hznil : z ^ N = 0 := hnil z hza
  -- Construct nonzero nilpotent endomorphism `f : M →ₗ[B] M`, `y ↦ (β₀ y * u' * z) • m`!
  let f : M →ₗ[B] M :=
    { toFun := fun y => (β₀ y * u' * z) • m
      map_add' := fun y₁ y₂ => by simp [add_mul, add_smul]
      map_smul' := fun b y => by simp [mul_assoc, mul_smul] }
  have hβu' : β₀ (ev • m) * u' = ev := huu'
  have hf_pow : ∀ k : ℕ, 1 ≤ k → ∀ y : M, (f ^ k) y = (β₀ y * u' * z ^ k) • m := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
        cases k with
        | zero => intro y; simp [f]
        | succ k =>
            intro y
            rw [pow_succ', Module.End.mul_apply, ih (by omega)]
            simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
            have : z ^ (k + 1) = z ^ (k + 1) * ev := by
              rw [pow_succ, mul_assoc, hzr, ← pow_succ]
            have hmid : (β₀ ((β₀ y * u' * z ^ (k + 1)) • m)) * u' =
                β₀ y * u' * z ^ (k + 1) := by
              calc β₀ ((β₀ y * u' * z ^ (k + 1)) • m) * u'
                  = β₀ (((β₀ y * u' * z ^ (k + 1)) * ev) • m) * u' := by
                      rw [mul_assoc (β₀ y * u'), ← this]
                _ = (β₀ y * u' * z ^ (k + 1)) * (β₀ (ev • m) * u') := by
                      rw [mul_smul, map_smul, smul_eq_mul, mul_assoc]
                _ = β₀ y * u' * z ^ (k + 1) := by rw [hβu', mul_assoc, ← this]
            rw [hmid, mul_assoc (β₀ y * u'), ← pow_succ]
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    have h1 : β₀ (f (ev • m)) * u' = z := by
      simp only [f, LinearMap.coe_mk, AddHom.coe_mk, hβu', hzl]
      rw [← hzr, mul_smul, map_smul, smul_eq_mul, mul_assoc, hβu', hzr]
    rw [hf0, LinearMap.zero_apply, map_zero, zero_mul] at h1
    exact hzne h1.symm
  · intro hbij
    have hpow_bij : Function.Bijective (f ^ N) := by
      have : ∀ k : ℕ, Function.Bijective (f ^ k) := fun k => by
        induction k with
        | zero => exact Function.bijective_id
        | succ k ih => rw [pow_succ']; exact hbij.comp ih
      exact this N
    have hfN : f ^ N = 0 := by ext y; rw [hf_pow N hN1 y, hznil, mul_zero, zero_smul]; rfl
    rw [hfN] at hpow_bij
    rcases exists_ne (0 : M) with ⟨y, hy⟩
    exact hy (hpow_bij.1 (show (0 : M →ₗ[B] M) y = (0 : M →ₗ[B] M) 0 by simp))

end DynkinInst

end Mo243143Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243143.main) := by
  rintro ⟨K, hFK, G, src, tgt, hori, hreal⟩
  let _ : Field K := hFK
  obtain ⟨hBnt, hno⟩ := Mo243143Disproof.no_proj_divisionRing_end_preproj K G src tgt hori
  obtain ⟨M, hMnt, hMproj, hMdiv⟩ :=
    @Mo243143Disproof.exists_proj_divisionRing_end K hFK
      (OMA.S_mo_243143.PreprojectiveAlgebra K src tgt) inferInstance hBnt hreal
  obtain ⟨f, hf0, hnotbij⟩ := hno M hMnt hMproj
  exact hnotbij (hMdiv f hf0)
