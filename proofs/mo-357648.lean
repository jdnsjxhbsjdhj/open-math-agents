import OMAStatements.S_mo_357648
import Mathlib

open CategoryTheory Simplicial Opposite BigOperators OMA.S_mo_357648

private theorem addHom_sum_apply {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (s : Finset ι) (g : ι → M →+ N) (x : M) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidHom.add_apply, ih]

private theorem simp_pair_cancel {M : Type*} [AddCommGroup M] (n : ℕ) (f : Fin (n + 2) → Fin (n + 3) → M)
    (hrel : ∀ (i : Fin (n + 2)) (j : Fin (n + 2)), i.val ≤ j.val → f i j.succ = f j i.castSucc) :
    ∑ i : Fin (n + 2), ∑ j : Fin (n + 3), (-1 : ℤ) ^ (i.val + j.val) • f i j = 0 := by
  let S := Fin (n + 2) × Fin (n + 3)
  let A : Finset S := Finset.univ.filter fun p => p.1.val < p.2.val
  let B : Finset S := Finset.univ.filter fun p => p.2.val ≤ p.1.val
  have hpart : (Finset.univ : Finset S) = A ∪ B := by
    ext p; simp only [A, B, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]; omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro p hA hB
    have := (Finset.mem_filter.mp hA).2; have := (Finset.mem_filter.mp hB).2; omega
  rw [show (∑ i : Fin (n + 2), ∑ j : Fin (n + 3), (-1 : ℤ) ^ (i.val + j.val) • f i j) =
      ∑ p : S, (-1 : ℤ) ^ (p.1.val + p.2.val) • f p.1 p.2 from
      (Fintype.sum_prod_type (fun p : S => (-1 : ℤ) ^ (p.1.val + p.2.val) • f p.1 p.2)).symm]
  rw [hpart, Finset.sum_union hdisj]
  have hAB : ∑ p ∈ A, (-1 : ℤ) ^ (p.1.val + p.2.val) • f p.1 p.2 =
      -(∑ p ∈ B, (-1 : ℤ) ^ (p.1.val + p.2.val) • f p.1 p.2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun p hp => (⟨p.2.val - 1, by
        have h1 := (Finset.mem_filter.mp hp).2; have h2 := p.2.isLt; omega⟩, p.1.castSucc)) ?_ ?_ ?_ ?_
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hf1 : p₁.1 = p₂.1 := Fin.ext (by simpa using congrArg (fun q : S => q.2.val) heq)
      have hf2 : p₁.2 = p₂.2 := Fin.ext (by
        have := congrArg (fun q : S => q.1.val) heq; dsimp at this; omega)
      exact Prod.ext hf1 hf2
    · intro q hq
      have hle := (Finset.mem_filter.mp hq).2
      let i : Fin (n + 2) := ⟨q.2.val, by have := q.1.isLt; omega⟩
      let j : Fin (n + 3) := q.1.succ
      refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i, j]; omega⟩, ?_⟩
      apply Prod.ext
      · apply Fin.ext; dsimp [j]
      · apply Fin.ext; dsimp [i]
    · intro p hp
      have hlt := (Finset.mem_filter.mp hp).2
      let j' : Fin (n + 2) := ⟨p.2.val - 1, by have := p.2.isLt; omega⟩
      have hle : p.1.val ≤ j'.val := by dsimp [j']; omega
      have hsucc : j'.succ = p.2 := Fin.ext (by dsimp [j']; omega)
      have hf : f p.1 p.2 = f j' p.1.castSucc := by
        simpa [hsucc] using hrel p.1 j' hle
      have hexp : p.1.val + p.2.val = (j'.val + p.1.val) + 1 := by dsimp [j']; omega
      rw [hf, hexp, pow_succ]
      simp only [mul_neg, mul_one, neg_smul, j', Fin.val_castSucc]
  rw [hAB, neg_add_cancel]

private theorem cosimpCohom_map_equiv (B C : CosimplicialObject AddCommGrpCat.{_}) (e : B ≅ C) (s : ℕ) :
    Nonempty (cosimpCohomObj B s ≃+ cosimpCohomObj C s) := by
  have hcomm : ∀ (k : ℕ) (x : B.obj (SimplexCategory.mk k)),
      (e.hom.app (SimplexCategory.mk (k + 1))).hom (cosimpDiff B k x) =
      cosimpDiff C k ((e.hom.app (SimplexCategory.mk k)).hom x) := by
    intro k x
    dsimp only [cosimpDiff]
    rw [addHom_sum_apply, addHom_sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [AddMonoidHom.smul_apply, map_zsmul]
    congr 1
    have hnat := e.hom.naturality (SimplexCategory.δ i)
    exact congrArg (fun φ : B.obj (SimplexCategory.mk k) ⟶ C.obj (SimplexCategory.mk (k + 1)) => φ.hom x) hnat
  have hcomm_inv : ∀ (k : ℕ) (y : C.obj (SimplexCategory.mk k)),
      (e.inv.app (SimplexCategory.mk (k + 1))).hom (cosimpDiff C k y) =
      cosimpDiff B k ((e.inv.app (SimplexCategory.mk k)).hom y) := by
    intro k y
    dsimp only [cosimpDiff]
    rw [addHom_sum_apply, addHom_sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [AddMonoidHom.smul_apply, map_zsmul]
    congr 1
    have hnat := e.inv.naturality (SimplexCategory.δ i)
    exact congrArg (fun φ : C.obj (SimplexCategory.mk k) ⟶ B.obj (SimplexCategory.mk (k + 1)) => φ.hom y) hnat
  have hhi : ∀ (k : ℕ) (x : B.obj (SimplexCategory.mk k)),
      (e.inv.app (SimplexCategory.mk k)).hom ((e.hom.app (SimplexCategory.mk k)).hom x) = x := by
    intro k x
    exact congrArg (fun η : B ⟶ B => (η.app (SimplexCategory.mk k)).hom x) e.hom_inv_id
  have hih : ∀ (k : ℕ) (y : C.obj (SimplexCategory.mk k)),
      (e.hom.app (SimplexCategory.mk k)).hom ((e.inv.app (SimplexCategory.mk k)).hom y) = y := by
    intro k y
    exact congrArg (fun η : C ⟶ C => (η.app (SimplexCategory.mk k)).hom y) e.inv_hom_id
  cases s with
  | zero =>
    refine ⟨{
      toFun := fun x => ⟨(e.hom.app (SimplexCategory.mk 0)).hom x.1, by
        rw [AddMonoidHom.mem_ker, ← hcomm 0 x.1, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩
      invFun := fun y => ⟨(e.inv.app (SimplexCategory.mk 0)).hom y.1, by
        rw [AddMonoidHom.mem_ker, ← hcomm_inv 0 y.1, AddMonoidHom.mem_ker.mp y.2, map_zero]⟩
      left_inv := fun x => Subtype.ext (hhi 0 x.1)
      right_inv := fun y => Subtype.ext (hih 0 y.1)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }⟩
  | succ k =>
    let ZB := (cosimpDiff B (k + 1)).ker
    let ZC := (cosimpDiff C (k + 1)).ker
    let BB := (cosimpDiff B k).range.comap ZB.subtype
    let BC := (cosimpDiff C k).range.comap ZC.subtype
    let fZ : ZB →+ ZC :=
      { toFun := fun x => ⟨(e.hom.app (SimplexCategory.mk (k + 1))).hom x.1, by
          rw [AddMonoidHom.mem_ker, ← hcomm (k + 1) x.1, AddMonoidHom.mem_ker.mp x.2, map_zero]⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
    let gZ : ZC →+ ZB :=
      { toFun := fun y => ⟨(e.inv.app (SimplexCategory.mk (k + 1))).hom y.1, by
          rw [AddMonoidHom.mem_ker, ← hcomm_inv (k + 1) y.1, AddMonoidHom.mem_ker.mp y.2, map_zero]⟩
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
    let toF : (ZB ⧸ BB) →+ (ZC ⧸ BC) :=
      QuotientAddGroup.lift BB ((QuotientAddGroup.mk' BC).comp fZ) (by
        intro x hx
        rcases hx with ⟨w, hw⟩
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff]
        refine ⟨(e.hom.app (SimplexCategory.mk k)).hom w, ?_⟩
        change cosimpDiff C k ((e.hom.app (SimplexCategory.mk k)).hom w) =
          (e.hom.app (SimplexCategory.mk (k + 1))).hom x.1
        rw [← hcomm k w, hw]; rfl)
    let invF : (ZC ⧸ BC) →+ (ZB ⧸ BB) :=
      QuotientAddGroup.lift BC ((QuotientAddGroup.mk' BB).comp gZ) (by
        intro y hy
        rcases hy with ⟨w, hw⟩
        rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
          QuotientAddGroup.eq_zero_iff]
        refine ⟨(e.inv.app (SimplexCategory.mk k)).hom w, ?_⟩
        change cosimpDiff B k ((e.inv.app (SimplexCategory.mk k)).hom w) =
          (e.inv.app (SimplexCategory.mk (k + 1))).hom y.1
        rw [← hcomm_inv k w, hw]; rfl)
    refine ⟨{
      toFun := toF
      invFun := invF
      left_inv := fun q => by
        refine QuotientAddGroup.induction_on q fun x => ?_
        change QuotientAddGroup.mk (gZ (fZ x)) = QuotientAddGroup.mk x
        exact congrArg QuotientAddGroup.mk (Subtype.ext (hhi (k + 1) x.1))
      right_inv := fun q => by
        refine QuotientAddGroup.induction_on q fun y => ?_
        change QuotientAddGroup.mk (fZ (gZ y)) = QuotientAddGroup.mk y
        exact congrArg QuotientAddGroup.mk (Subtype.ext (hih (k + 1) y.1))
      map_add' := toF.map_add }⟩

theorem OMA.solution : type_of% @OMA.S_mo_357648.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨freeForgetAdj.whiskerRight SimplexCategoryᵒᵖ⟩
  · intro A n x
    dsimp only [simpDiff]
    rw [addHom_sum_apply, addHom_sum_apply]
    simp only [AddMonoidHom.smul_apply]
    have hrew : ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (A.δ i).hom (∑ j : Fin (n + 3), (-1 : ℤ) ^ j.val • (A.δ j).hom x) =
        ∑ i : Fin (n + 2), ∑ j : Fin (n + 3), (-1 : ℤ) ^ (i.val + j.val) • (A.δ i).hom ((A.δ j).hom x) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, smul_smul, pow_add]
    rw [hrew]
    refine simp_pair_cancel n (fun i j => (A.δ i).hom ((A.δ j).hom x)) ?_
    intro i j hij
    have h := A.δ_comp_δ (i := i) (j := j) hij
    have hc := congrArg (fun φ : A.obj (op (SimplexCategory.mk (n + 2))) ⟶ A.obj (op (SimplexCategory.mk n)) => φ.hom x) h
    change (A.δ j.succ ≫ A.δ i).hom x = (A.δ i.castSucc ≫ A.δ j).hom x
    exact hc
  · intro B s x
    dsimp only [cosimpDiff]
    rw [addHom_sum_apply, addHom_sum_apply]
    simp only [AddMonoidHom.smul_apply]
    have hrew0 : ∑ j : Fin (s + 3), (-1 : ℤ) ^ j.val • (B.δ j).hom (∑ i : Fin (s + 2), (-1 : ℤ) ^ i.val • (B.δ i).hom x) =
        ∑ i : Fin (s + 2), ∑ j : Fin (s + 3), (-1 : ℤ) ^ (i.val + j.val) • (B.δ j).hom ((B.δ i).hom x) := by
      have : ∀ j : Fin (s + 3), (-1 : ℤ) ^ j.val • (B.δ j).hom (∑ i : Fin (s + 2), (-1 : ℤ) ^ i.val • (B.δ i).hom x) =
          ∑ i : Fin (s + 2), (-1 : ℤ) ^ (i.val + j.val) • (B.δ j).hom ((B.δ i).hom x) := fun j => by
        rw [map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_zsmul, smul_smul, ← pow_add, add_comm j.val i.val]
      rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_comm]
    rw [hrew0]
    refine simp_pair_cancel s (fun i j => (B.δ j).hom ((B.δ i).hom x)) ?_
    intro i j hij
    have h := B.δ_comp_δ (i := i) (j := j) hij
    have hc := congrArg (fun φ : B.obj (SimplexCategory.mk s) ⟶ B.obj (SimplexCategory.mk (s + 2)) => φ.hom x) h
    exact hc
  · intro X F G e s
    exact cosimpCohom_map_equiv (mapCosimp F X) (mapCosimp G X) (Functor.isoWhiskerLeft X e) s
