import OMAStatements.S_mo_387368
import Mathlib

open OMA.S_mo_387368
open scoped DirectSum

namespace OMAMo387368Proof

private lemma schur_ker_range {k : Type} [Field k] {n : ℕ}
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    {W1 W2 : Submodule k (Fin n → k)}
    (h1 : IsGammaIrred Γ W1) (h2 : IsGammaIrred Γ W2)
    (f : W1 →ₗ[k] W2)
    (hf : ∀ (g : Matrix.GeneralLinearGroup (Fin n) k) (hg : g ∈ Γ) (v : W1),
      (f ⟨g.val.mulVec v.val, h1.2.1 g hg v.val v.prop⟩).val = g.val.mulVec (f v).val) :
    f = 0 ∨ Function.Bijective f := by
  have hker_inv : IsGammaInv Γ (Submodule.map W1.subtype (LinearMap.ker f)) := by
    intro g hg v hv
    rcases hv with ⟨⟨u, hu⟩, hfu, rfl⟩
    refine ⟨⟨g.val.mulVec u, h1.2.1 g hg u hu⟩, ?_, rfl⟩
    change f ⟨g.val.mulVec u, h1.2.1 g hg u hu⟩ = 0
    apply Subtype.ext
    rw [hf g hg ⟨u, hu⟩, show f ⟨u, hu⟩ = 0 from hfu, Submodule.coe_zero, Matrix.mulVec_zero]
  have hker_le : Submodule.map W1.subtype (LinearMap.ker f) ≤ W1 := by
    rintro _ ⟨u, _, rfl⟩; exact u.prop
  rcases h1.2.2 _ hker_le hker_inv with hbot | htop
  · right
    have hinj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro u hu
      have hm : u.val ∈ Submodule.map W1.subtype (LinearMap.ker f) := ⟨u, hu, rfl⟩
      rw [hbot, Submodule.mem_bot] at hm
      exact Subtype.ext hm
    have hrange_inv : IsGammaInv Γ (Submodule.map W2.subtype (LinearMap.range f)) := by
      intro g hg v hv
      rcases hv with ⟨w, ⟨u, rfl⟩, rfl⟩
      refine ⟨f ⟨g.val.mulVec u.val, h1.2.1 g hg u.val u.prop⟩, ⟨_, rfl⟩, ?_⟩
      exact hf g hg u
    have hrange_le : Submodule.map W2.subtype (LinearMap.range f) ≤ W2 := by
      rintro _ ⟨w, _, rfl⟩; exact w.prop
    rcases h2.2.2 _ hrange_le hrange_inv with hrbot | hrtop
    · exfalso
      have hW1ne : ∃ u : W1, u ≠ 0 := by
        by_contra h; push Not at h; apply h1.1; ext x; simp only [Submodule.mem_bot]
        exact ⟨fun hx => congr_arg Subtype.val (h ⟨x, hx⟩), fun hx => hx ▸ W1.zero_mem⟩
      obtain ⟨u, hu⟩ := hW1ne
      have hm : (f u).val ∈ Submodule.map W2.subtype (LinearMap.range f) := ⟨f u, ⟨u, rfl⟩, rfl⟩
      rw [hrbot, Submodule.mem_bot] at hm
      exact hu (hinj (by rw [map_zero]; exact Subtype.ext hm))
    · refine ⟨hinj, fun w => ?_⟩
      have hm : w.val ∈ Submodule.map W2.subtype (LinearMap.range f) := by
        rw [hrtop]; exact w.prop
      rcases hm with ⟨w', ⟨u, rfl⟩, hval⟩
      exact ⟨u, Subtype.ext hval⟩
  · left
    apply LinearMap.ext; intro u
    have hm : u.val ∈ Submodule.map W1.subtype (LinearMap.ker f) := by
      rw [htop]; exact u.prop
    rcases hm with ⟨u', hu', hval⟩
    have : u = u' := Subtype.ext hval.symm
    rw [this]; exact hu'

private lemma schur_scalar {k : Type} [Field k] [IsAlgClosed k] {n : ℕ}
    {Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)}
    {W : Submodule k (Fin n → k)} (hW : IsGammaIrred Γ W)
    (f : W →ₗ[k] W)
    (hf : ∀ (g : Matrix.GeneralLinearGroup (Fin n) k) (hg : g ∈ Γ) (v : W),
      (f ⟨g.val.mulVec v.val, hW.2.1 g hg v.val v.prop⟩).val = g.val.mulVec (f v).val) :
    ∃ c : k, f = c • LinearMap.id := by
  haveI : Nontrivial W := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    apply hW.1; ext x; simp only [Submodule.mem_bot]
    exact ⟨fun hx => congr_arg Subtype.val (@Subsingleton.elim W h ⟨x, hx⟩ 0),
      fun hx => hx ▸ W.zero_mem⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f
  refine ⟨c, ?_⟩
  let f' : W →ₗ[k] W := f - c • LinearMap.id
  have hf' : ∀ (g : Matrix.GeneralLinearGroup (Fin n) k) (hg : g ∈ Γ) (v : W),
      (f' ⟨g.val.mulVec v.val, hW.2.1 g hg v.val v.prop⟩).val = g.val.mulVec (f' v).val := by
    intro g hg v
    change (f ⟨g.val.mulVec v.val, _⟩ - c • ⟨g.val.mulVec v.val, _⟩).val =
      g.val.mulVec (f v - c • v).val
    simp only [Submodule.coe_sub, Submodule.coe_smul_of_tower, hf g hg v,
      Matrix.mulVec_sub, Matrix.mulVec_smul]
  rcases schur_ker_range hW hW f' hf' with hz | hbij
  · exact sub_eq_zero.mp hz
  · exfalso
    obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
    have hvker : f' v = 0 := by
      change f v - c • v = 0
      exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hv.1)
    exact hv.2 (hbij.1 (by rw [map_zero, hvker]))

private lemma part1 (k : Type) [Field k] (n : ℕ)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k)) :
    Nonempty ((centAlg k Γ)ˣ ≃* centGrp k Γ) ∧
    (IsGammaIrred Γ ⊤ →
      (∀ A ∈ centAlg k Γ, A ≠ 0 → IsUnit A) ∧
      (IsAlgClosed k →
        (∀ A ∈ centAlg k Γ, ∃ c : k, A = c • 1) ∧
        Nonempty (centGrp k Γ ≃* kˣ))) := by
  let toG : (centAlg k Γ)ˣ →* centGrp k Γ :=
    { toFun := fun u =>
        ⟨{ val := u.val.val
           inv := u.inv.val
           val_inv := congr_arg Subtype.val u.val_inv
           inv_val := congr_arg Subtype.val u.inv_val },
         fun g hg => Units.ext (u.val.prop g hg)⟩
      map_one' := by apply Subtype.ext; apply Units.ext; rfl
      map_mul' := fun a b => by apply Subtype.ext; apply Units.ext; rfl }
  have htoG_bij : Function.Bijective toG := by
    constructor
    · intro a b hab
      apply Units.ext; apply Subtype.ext
      exact congr_arg (fun h : centGrp k Γ => h.val.val) hab
    · intro h
      have hinv : h.val⁻¹ ∈ centGrp k Γ := (centGrp k Γ).inv_mem h.prop
      refine ⟨{ val := ⟨h.val.val, fun g hg => congr_arg Units.val (h.prop g hg)⟩
                inv := ⟨h.val.inv, fun g hg => congr_arg Units.val (hinv g hg)⟩
                val_inv := Subtype.ext h.val.val_inv
                inv_val := Subtype.ext h.val.inv_val }, ?_⟩
      apply Subtype.ext; apply Units.ext; rfl
  refine ⟨⟨MulEquiv.ofBijective toG htoG_bij⟩, fun hirr => ?_⟩
  have hunit : ∀ A ∈ centAlg k Γ, A ≠ 0 → IsUnit A := by
    intro A hA hAne
    let f : (⊤ : Submodule k (Fin n → k)) →ₗ[k] (⊤ : Submodule k (Fin n → k)) :=
      { toFun := fun v => ⟨A.mulVec v.val, trivial⟩
        map_add' := fun u v => Subtype.ext (Matrix.mulVec_add A u.val v.val)
        map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul A c v.val) }
    have hf : ∀ (g : Matrix.GeneralLinearGroup (Fin n) k) (hg : g ∈ Γ)
        (v : (⊤ : Submodule k (Fin n → k))),
        (f ⟨g.val.mulVec v.val, hirr.2.1 g hg v.val v.prop⟩).val = g.val.mulVec (f v).val := by
      intro g hg v
      change A.mulVec (g.val.mulVec v.val) = g.val.mulVec (A.mulVec v.val)
      rw [Matrix.mulVec_mulVec, hA g hg, ← Matrix.mulVec_mulVec]
    rcases schur_ker_range hirr hirr f hf with hz | hbij
    · exfalso; apply hAne; ext r c
      have := congr_arg (fun L : (⊤ : Submodule k (Fin n → k)) →ₗ[k] _ =>
        (L ⟨Pi.single c 1, trivial⟩).val r) hz
      simpa [f, Matrix.mulVec, dotProduct, Pi.single_apply] using this
    · let e : (Fin n → k) ≃ₗ[k] (Fin n → k) :=
        (Submodule.topEquiv.symm).trans ((LinearEquiv.ofBijective f hbij).trans Submodule.topEquiv)
      let B : Matrix (Fin n) (Fin n) k := LinearMap.toMatrix' e.symm.toLinearMap
      have hAB : A * B = 1 := by
        apply LinearMap.toMatrix'.symm.injective
        apply LinearMap.ext; intro v; funext r
        rw [show (LinearMap.toMatrix'.symm (A * B)) v = (A * B).mulVec v from rfl,
          show (LinearMap.toMatrix'.symm 1) v = (1 : Matrix (Fin n) (Fin n) k).mulVec v from rfl,
          Matrix.one_mulVec, ← Matrix.mulVec_mulVec, show B.mulVec v = e.symm v by simp [B],
          show A.mulVec (e.symm v) = e (e.symm v) from rfl, e.apply_symm_apply]
      have hBA : B * A = 1 := by
        apply LinearMap.toMatrix'.symm.injective
        apply LinearMap.ext; intro v
        rw [show (LinearMap.toMatrix'.symm (B * A)) v = (B * A).mulVec v from rfl,
          show (LinearMap.toMatrix'.symm 1) v = (1 : Matrix (Fin n) (Fin n) k).mulVec v from rfl,
          Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
          show B.mulVec (A.mulVec v) = (LinearMap.toMatrix'.symm (LinearMap.toMatrix' e.symm.toLinearMap)) (e v) from rfl,
          LinearEquiv.symm_apply_apply]
        exact e.symm_apply_apply v
      exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩
  refine ⟨hunit, fun hclosed => ?_⟩
  letI := hclosed
  have hscalar : ∀ A ∈ centAlg k Γ, ∃ c : k, A = c • 1 := by
    intro A hA
    let f : (⊤ : Submodule k (Fin n → k)) →ₗ[k] (⊤ : Submodule k (Fin n → k)) :=
      { toFun := fun v => ⟨A.mulVec v.val, trivial⟩
        map_add' := fun u v => Subtype.ext (Matrix.mulVec_add A u.val v.val)
        map_smul' := fun c v => Subtype.ext (Matrix.mulVec_smul A c v.val) }
    have hf : ∀ (g : Matrix.GeneralLinearGroup (Fin n) k) (hg : g ∈ Γ)
        (v : (⊤ : Submodule k (Fin n → k))),
        (f ⟨g.val.mulVec v.val, hirr.2.1 g hg v.val v.prop⟩).val = g.val.mulVec (f v).val := by
      intro g hg v
      change A.mulVec (g.val.mulVec v.val) = g.val.mulVec (A.mulVec v.val)
      rw [Matrix.mulVec_mulVec, hA g hg, ← Matrix.mulVec_mulVec]
    obtain ⟨c, hc⟩ := schur_scalar hirr f hf
    refine ⟨c, ?_⟩
    ext r j
    have := congr_arg (fun L : (⊤ : Submodule k (Fin n → k)) →ₗ[k] _ =>
      (L ⟨Pi.single j 1, trivial⟩).val r) hc
    simpa [f, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using this
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := by omega
    subst hn0
    apply hirr.1; ext v; simp only [Submodule.mem_top, Submodule.mem_bot, true_iff]
    exact funext fun i => i.elim0
  let φ : kˣ →* centGrp k Γ :=
    { toFun := fun c =>
        ⟨{ val := (c : k) • 1
           inv := ((c⁻¹ : kˣ) : k) • 1
           val_inv := by rw [smul_mul_smul_comm, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
           inv_val := by rw [smul_mul_smul_comm, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] },
         fun g _ => Units.ext (by simp)⟩
      map_one' := by apply Subtype.ext; apply Units.ext; simp
      map_mul' := fun a b => by
        apply Subtype.ext; apply Units.ext
        change ((a * b : kˣ) : k) • (1 : Matrix (Fin n) (Fin n) k) =
          ((a : k) • 1) * ((b : k) • 1)
        rw [Units.val_mul, smul_mul_smul_comm, mul_one] }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro a b hab
      apply Units.ext
      have := congr_fun (congr_fun (congr_arg (fun h : centGrp k Γ => h.val.val) hab) ⟨0, hn_pos⟩) ⟨0, hn_pos⟩
      simpa [φ] using this
    · intro h
      obtain ⟨c, hc⟩ := hscalar h.val.val (fun g hg => congr_arg Units.val (h.prop g hg))
      have hc0 : c ≠ 0 := fun hz => by
        have h1 := congr_fun (congr_fun h.val.val_inv ⟨0, hn_pos⟩) ⟨0, hn_pos⟩
        rw [hc, hz, zero_smul, zero_mul] at h1
        exact zero_ne_one h1
      refine ⟨Units.mk0 c hc0, ?_⟩
      apply Subtype.ext; apply Units.ext
      exact hc.symm
  exact ⟨hscalar, ⟨(MulEquiv.ofBijective φ hφ_bij).symm⟩⟩

private lemma part2 (k : Type) [Field k] [IsAlgClosed k] (n m : ℕ)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin n) k))
    (W : Fin m → Submodule k (Fin n → k))
    (hW : ∀ i, IsGammaIrred Γ (W i))
    (hindep : iSupIndep W)
    (hspan : (⨆ i, W i) = ⊤)
    (hnoniso : ∀ i j, i ≠ j →
      ¬ ∃ f : W i ≃ₗ[k] W j,
        ∀ (g : Matrix.GeneralLinearGroup (Fin n) k) (hg : g ∈ Γ) (v : W i),
          (f ⟨g.val.mulVec v.val, (hW i).2.1 g hg v.val v.prop⟩).val = g.val.mulVec (f v).val) :
    Nonempty (centAlg k Γ ≃ₐ[k] (Fin m → k)) ∧
    Nonempty (centGrp k Γ ≃* (Fin m → kˣ)) := by
  let eDS : (⨁ i : Fin m, W i) ≃ₗ[k] (Fin n → k) :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap W)
      ((DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top W).mpr ⟨hindep, hspan⟩)
  let proj : ∀ j : Fin m, (Fin n → k) →ₗ[k] W j := fun j =>
    (DirectSum.component k (Fin m) (fun i => W i) j).comp eDS.symm.toLinearMap
  have hproj_self : ∀ (j : Fin m) (v : W j), proj j v.val = v := fun j v => by
    have hof : eDS (DirectSum.of (fun i => W i) j v) = v.val := by
      change DirectSum.coeLinearMap W (DirectSum.of (fun i => W i) j v) = v.val
      rw [← DirectSum.lof_eq_of k, DirectSum.coeLinearMap, DirectSum.toModule_lof]; rfl
    have hsymm : eDS.symm v.val = DirectSum.of (fun i => W i) j v := by
      rw [← hof, eDS.symm_apply_apply]
    change DirectSum.component k (Fin m) (fun i => W i) j (eDS.symm v.val) = v
    rw [hsymm, ← DirectSum.lof_eq_of k, DirectSum.component.lof_self]
  have hproj_ne : ∀ {i j : Fin m}, i ≠ j → ∀ (v : W i), proj j v.val = 0 := fun {i j} hij v => by
    have hof : eDS (DirectSum.of (fun i => W i) i v) = v.val := by
      change DirectSum.coeLinearMap W (DirectSum.of (fun i => W i) i v) = v.val
      rw [← DirectSum.lof_eq_of k, DirectSum.coeLinearMap, DirectSum.toModule_lof]; rfl
    have hsymm : eDS.symm v.val = DirectSum.of (fun i => W i) i v := by
      rw [← hof, eDS.symm_apply_apply]
    change DirectSum.component k (Fin m) (fun i => W i) j (eDS.symm v.val) = 0
    rw [hsymm, ← DirectSum.lof_eq_of k, DirectSum.component.of, dif_neg hij]
  have hsum_proj : ∀ v : Fin n → k, ∑ j : Fin m, (proj j v).val = v := fun v => by
    classical
    have h := eDS.apply_symm_apply v
    have hds : eDS (eDS.symm v) = ∑ j : Fin m, (proj j v).val := by
      change DirectSum.coeLinearMap W (eDS.symm v) = _
      rw [← DirectSum.sum_support_of (eDS.symm v), map_sum]
      rw [← Finset.sum_subset (s₁ := (eDS.symm v).support) (Finset.subset_univ _)]
      · exact Finset.sum_congr rfl fun j _ => by
          rw [← DirectSum.lof_eq_of k, DirectSum.coeLinearMap, DirectSum.toModule_lof]; rfl
      · intro j _ hj
        change ((eDS.symm v) j).val = 0
        rw [DFinsupp.notMem_support_iff.mp hj, Submodule.coe_zero]
    rw [← hds, h]
  have hproj_equiv : ∀ (j : Fin m) (g : Matrix.GeneralLinearGroup (Fin n) k) (hg : g ∈ Γ) (v : Fin n → k),
      (proj j (g.val.mulVec v)).val = g.val.mulVec (proj j v).val := by
    intro j g hg v
    have hv := hsum_proj v
    conv_lhs => rw [← hv]
    rw [Matrix.mulVec_sum, map_sum, AddSubmonoidClass.coe_finset_sum]
    rw [Finset.sum_eq_single j]
    · exact congr_arg Subtype.val (hproj_self j ⟨g.val.mulVec (proj j v).val, (hW j).2.1 g hg _ (proj j v).prop⟩)
    · intro i _ hij
      have := hproj_ne hij ⟨g.val.mulVec (proj i v).val, (hW i).2.1 g hg _ (proj i v).prop⟩
      rw [this, Submodule.coe_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hblock : ∀ A ∈ centAlg k Γ, ∀ i : Fin m, ∃ c : k, ∀ v ∈ W i, A.mulVec v = c • v := by
    intro A hA i
    have hoff : ∀ j : Fin m, j ≠ i → ∀ v : W i, proj j (A.mulVec v.val) = 0 := by
      intro j hji v
      let fji : W i →ₗ[k] W j :=
        { toFun := fun u => proj j (A.mulVec u.val)
          map_add' := fun u1 u2 => by simp [Matrix.mulVec_add, map_add]
          map_smul' := fun r u => by simp [Matrix.mulVec_smul, map_smul] }
      have hfji : ∀ (g : Matrix.GeneralLinearGroup (Fin n) k) (hg : g ∈ Γ) (u : W i),
          (fji ⟨g.val.mulVec u.val, (hW i).2.1 g hg u.val u.prop⟩).val = g.val.mulVec (fji u).val := by
        intro g hg u
        change (proj j (A.mulVec (g.val.mulVec u.val))).val = g.val.mulVec (proj j (A.mulVec u.val)).val
        rw [Matrix.mulVec_mulVec, hA g hg, ← Matrix.mulVec_mulVec, hproj_equiv j g hg]
      rcases schur_ker_range (hW i) (hW j) fji hfji with hz | hbij
      · exact congr_arg (fun L : W i →ₗ[k] W j => L v) hz
      · exfalso
        exact hnoniso i j hji.symm ⟨LinearEquiv.ofBijective fji hbij, hfji⟩
    have hdiag_mem : ∀ v ∈ W i, A.mulVec v ∈ W i := by
      intro v hv
      have h := hsum_proj (A.mulVec v)
      rw [Finset.sum_eq_single i] at h
      · rw [← h]; exact (proj i (A.mulVec v)).prop
      · intro j _ hji
        rw [hoff j hji ⟨v, hv⟩, Submodule.coe_zero]
      · intro h'; exact absurd (Finset.mem_univ i) h'
    let fii : W i →ₗ[k] W i :=
      { toFun := fun u => ⟨A.mulVec u.val, hdiag_mem u.val u.prop⟩
        map_add' := fun u1 u2 => Subtype.ext (Matrix.mulVec_add A u1.val u2.val)
        map_smul' := fun r u => Subtype.ext (Matrix.mulVec_smul A r u.val) }
    have hfii : ∀ (g : Matrix.GeneralLinearGroup (Fin n) k) (hg : g ∈ Γ) (u : W i),
        (fii ⟨g.val.mulVec u.val, (hW i).2.1 g hg u.val u.prop⟩).val = g.val.mulVec (fii u).val := by
      intro g hg u
      change A.mulVec (g.val.mulVec u.val) = g.val.mulVec (A.mulVec u.val)
      rw [Matrix.mulVec_mulVec, hA g hg, ← Matrix.mulVec_mulVec]
    obtain ⟨c, hc⟩ := schur_scalar (hW i) fii hfii
    exact ⟨c, fun v hv => congr_arg (fun L : W i →ₗ[k] W i => (L ⟨v, hv⟩).val) hc⟩
  let fromF : (Fin m → k) →ₐ[k] centAlg k Γ :=
    { toFun := fun c =>
        ⟨LinearMap.toMatrix'
          { toFun := fun v => ∑ i : Fin m, c i • (proj i v).val
            map_add' := fun u v => by
              simp only [map_add, Submodule.coe_add, smul_add, Finset.sum_add_distrib]
            map_smul' := fun r v => by
              simp only [map_smul, Submodule.coe_smul_of_tower, RingHom.id_apply, Finset.smul_sum]
              exact Finset.sum_congr rfl fun i _ => smul_comm (c i) r _ },
         fun g hg => by
           apply LinearMap.toMatrix'.symm.injective; apply LinearMap.ext; intro v
           simp only [LinearMap.toMatrix'_symm, Matrix.toLin'_mul, LinearMap.comp_apply,
             Matrix.toLin'_toMatrix', LinearMap.coe_mk, AddHom.coe_mk, Matrix.toLin'_apply]
           rw [Matrix.mulVec_sum]
           refine Finset.sum_congr rfl fun i _ => ?_
           rw [Matrix.mulVec_smul, hproj_equiv i g hg v]⟩
      map_one' := by
        apply Subtype.ext; apply LinearMap.toMatrix'.symm.injective; apply LinearMap.ext; intro v
        simp only [OneMemClass.coe_one, LinearMap.toMatrix'_symm, Matrix.toLin'_toMatrix',
          Matrix.toLin'_one, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.one_apply, one_smul]
        exact hsum_proj v
      map_mul' := fun a b => by
        apply Subtype.ext; apply LinearMap.toMatrix'.symm.injective; apply LinearMap.ext; intro v
        simp only [MulMemClass.coe_mul, LinearMap.toMatrix'_symm, Matrix.toLin'_toMatrix',
          Matrix.toLin'_mul, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum, AddSubmonoidClass.coe_finsetSum, Finset.sum_eq_single i]
        · rw [map_smul, Submodule.coe_smul_of_tower, hproj_self i (proj i v), smul_smul]
        · intro j _ hji
          rw [map_smul, hproj_ne hji (proj j v), smul_zero, Submodule.coe_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      map_zero' := by
        apply Subtype.ext; apply LinearMap.toMatrix'.symm.injective; apply LinearMap.ext; intro v
        simp only [ZeroMemClass.coe_zero, LinearMap.toMatrix'_symm, Matrix.toLin'_toMatrix',
          map_zero, LinearMap.zero_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, zero_smul,
          Finset.sum_const_zero]
      map_add' := fun a b => by
        apply Subtype.ext; apply LinearMap.toMatrix'.symm.injective; apply LinearMap.ext; intro v
        simp only [AddMemClass.coe_add, LinearMap.toMatrix'_symm, Matrix.toLin'_toMatrix',
          map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply,
          add_smul, Finset.sum_add_distrib]
      commutes' := fun r => by
        apply Subtype.ext; apply LinearMap.toMatrix'.symm.injective; apply LinearMap.ext; intro v
        simp only [Algebra.algebraMap_eq_smul_one, LinearMap.toMatrix'_symm,
          Matrix.toLin'_toMatrix', LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.one_apply,
          smul_eq_mul, mul_one]
        rw [← Finset.smul_sum, hsum_proj v, SetLike.val_smul, OneMemClass.coe_one,
          map_smul, Matrix.toLin'_one, LinearMap.smul_apply, LinearMap.id_apply] }
  have hbij : Function.Bijective fromF := by
    constructor
    · intro a b hab
      funext i
      have hne : ∃ v ∈ W i, v ≠ 0 := by
        by_contra h; push Not at h; apply (hW i).1; ext x; simp only [Submodule.mem_bot]
        exact ⟨fun hx => h x hx, fun hx => hx ▸ (W i).zero_mem⟩
      obtain ⟨v, hv, hvne⟩ := hne
      have heq := congr_arg (fun A : centAlg k Γ => A.val.mulVec v) hab
      have hL : (fromF a).val.mulVec v = a i • v := by
        show (Matrix.toLin' (fromF a).val) v = a i • v
        simp only [fromF, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          Matrix.toLin'_toMatrix', LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · rw [hproj_self i ⟨v, hv⟩]
        · intro j _ hji; rw [hproj_ne hji.symm ⟨v, hv⟩, Submodule.coe_zero, smul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      have hR : (fromF b).val.mulVec v = b i • v := by
        show (Matrix.toLin' (fromF b).val) v = b i • v
        simp only [fromF, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          Matrix.toLin'_toMatrix', LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single i]
        · rw [hproj_self i ⟨v, hv⟩]
        · intro j _ hji; rw [hproj_ne hji.symm ⟨v, hv⟩, Submodule.coe_zero, smul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hL, hR] at heq
      have hsub : (a i - b i) • v = 0 := by rw [sub_smul, heq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hvne)
    · intro A
      choose c hc using hblock A.val A.prop
      refine ⟨c, Subtype.ext ?_⟩
      apply LinearMap.toMatrix'.symm.injective; apply LinearMap.ext; intro v
      simp only [fromF, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        LinearMap.toMatrix'_symm, Matrix.toLin'_toMatrix', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.toLin'_apply]
      conv_rhs => rw [← hsum_proj v]
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun i _ => (hc i (proj i v).val (proj i v).prop).symm
  let eqvA : (Fin m → k) ≃ₐ[k] centAlg k Γ := AlgEquiv.ofBijective fromF hbij
  obtain ⟨uEqv⟩ := (part1 k n Γ).1
  let eUnits : (Fin m → kˣ) ≃* (Fin m → k)ˣ :=
    { toFun := fun f =>
        { val := fun i => (f i : k)
          inv := fun i => ((f i)⁻¹ : kˣ)
          val_inv := funext fun i => by simp
          inv_val := funext fun i => by simp }
      invFun := fun u i =>
        { val := u.val i
          inv := u.inv i
          val_inv := congr_fun u.val_inv i
          inv_val := congr_fun u.inv_val i }
      left_inv := fun f => funext fun i => Units.ext rfl
      right_inv := fun u => Units.ext rfl
      map_mul' := fun a b => Units.ext (funext fun i => rfl) }
  exact ⟨⟨eqvA.symm⟩, ⟨uEqv.symm.trans ((Units.mapEquiv eqvA.symm.toMulEquiv).trans eUnits.symm)⟩⟩

private lemma part3 (k : Type) [Field k] :
    (∃ L : Submodule k (Fin 2 → k), L ≠ ⊥ ∧ L ≠ ⊤ ∧ IsGammaInv (unipSubgrp k) L ∧
      ¬ ∃ M : Submodule k (Fin 2 → k), IsGammaInv (unipSubgrp k) M ∧ IsCompl L M) ∧
    (∀ h : Matrix.GeneralLinearGroup (Fin 2) k,
      h ∈ centGrp k (unipSubgrp k) ↔ h.val 0 0 = h.val 1 1 ∧ h.val 1 0 = 0) ∧
    (unipSubgrp k ≤ centGrp k (unipSubgrp k)) := by
  let shear : k → Matrix.GeneralLinearGroup (Fin 2) k := fun a =>
    { val := Matrix.of fun i j => match i, j with | 0, 0 => 1 | 0, 1 => a | 1, 0 => 0 | 1, 1 => 1
      inv := Matrix.of fun i j => match i, j with | 0, 0 => 1 | 0, 1 => -a | 1, 0 => 0 | 1, 1 => 1
      val_inv := by
        refine Matrix.ext fun i j => ?_
        rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
      inv_val := by
        refine Matrix.ext fun i j => ?_
        rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] }
  have hshear_mem : ∀ a : k, shear a ∈ unipSubgrp k := fun a => by
    simp [unipSubgrp, shear]
  let L : Submodule k (Fin 2 → k) := Submodule.span k {![(1 : k), 0]}
  refine ⟨⟨L, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro hbot
    have hm : ![(1 : k), 0] ∈ L := Submodule.subset_span (Set.mem_singleton _)
    rw [hbot, Submodule.mem_bot] at hm
    have := congr_fun hm 0; simp at this
  · intro htop
    have hm : ![(0 : k), 1] ∈ L := by rw [htop]; trivial
    rw [Submodule.mem_span_singleton] at hm
    rcases hm with ⟨c, hc⟩
    have := congr_fun hc 1; simp at this
  · intro g hg v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨c, rfl⟩
    refine ⟨c, funext fun i => ?_⟩
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hg.1, hg.2.1]
  · rintro ⟨M, hMinv, hcompl⟩
    have h1 : ∃ v ∈ M, v 1 ≠ 0 := by
      by_contra hall; push Not at hall
      have hMle : M ≤ L := fun v hv => by
        rw [Submodule.mem_span_singleton]
        refine ⟨v 0, funext fun i => ?_⟩
        fin_cases i <;> simp [hall v hv]
      have htop : (⊤ : Submodule k (Fin 2 → k)) ≤ L := by
        rw [← hcompl.sup_eq_top]; exact sup_le le_rfl hMle
      have hm : ![(0 : k), 1] ∈ L := htop trivial
      rw [Submodule.mem_span_singleton] at hm
      rcases hm with ⟨c, hc⟩
      have := congr_fun hc 1; simp at this
    obtain ⟨v, hvM, hv1⟩ := h1
    have hsv : (shear 1).val.mulVec v ∈ M := hMinv (shear 1) (hshear_mem 1) v hvM
    have hdiff : (shear 1).val.mulVec v - v ∈ M := M.sub_mem hsv hvM
    have hdiffL : (shear 1).val.mulVec v - v ∈ L := by
      rw [Submodule.mem_span_singleton]
      refine ⟨v 1, funext fun i => ?_⟩
      fin_cases i <;> simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hzero : (shear 1).val.mulVec v - v = 0 := by
      have hm : (shear 1).val.mulVec v - v ∈ L ⊓ M := ⟨hdiffL, hdiff⟩
      rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hm; exact hm
    have := congr_fun hzero 0
    simp [shear, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    exact hv1 this
  · intro h; constructor
    · intro hh
      have hc := congr_arg Units.val (hh (shear 1) (hshear_mem 1))
      have h01 : (h.val * (shear 1).val) 0 1 = ((shear 1).val * h.val) 0 1 :=
        congr_fun (congr_fun hc 0) 1
      have h00 : (h.val * (shear 1).val) 0 0 = ((shear 1).val * h.val) 0 0 :=
        congr_fun (congr_fun hc 0) 0
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00 h01
      simp only [shear, Matrix.of_apply, mul_one, mul_zero, one_mul, zero_mul, add_zero, zero_add] at h00 h01
      exact ⟨by linear_combination h01, by linear_combination -h00⟩
    · rintro ⟨hd, hl⟩ g hg
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hg.1, hg.2.1, hg.2.2, hd, hl] <;> ring
  · intro a ha b hb
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2] <;> ring

end OMAMo387368Proof

theorem OMA.solution : type_of% @OMA.S_mo_387368.main :=
  ⟨OMAMo387368Proof.part1, OMAMo387368Proof.part2, OMAMo387368Proof.part3⟩
