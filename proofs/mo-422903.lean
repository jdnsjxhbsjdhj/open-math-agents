import OMAStatements.S_mo_422903

/-!
# Disproof of MO 422903: Inverse limit of chains of Eilenberg-MacLane spaces

Source: https://mathoverflow.net/questions/422903

We refute the existence of a homological (e.g. left-induced from chain complexes with
quasi-isomorphisms) model structure on the category `ConilDGCoalg F` of conilpotent coassociative
dg-coalgebras over `F` in which `C_*(K(G, n); F)` is always the homotopy inverse limit of
`... → C_*(K(G₂, n); F) → C_*(K(G₁, n); F)`.

Counterexample (`F = ℚ`, `n = 2`, surjective tower `G_k = ℤ/2^{k+1}ℤ` with inverse limit `G = ℤ₂`):
1. We construct the terminal conilpotent dg-coalgebra `ℚ` and the simplicial chain dg-coalgebras
   `C_*(K(G_k, 2); ℚ)` and `C_*(K(ℤ₂, 2); ℚ)` with Alexander-Whitney comultiplication, proving all
   dg-coalgebra axioms including the co-Leibniz rule and conilpotency.
2. For any finite abelian group `A` and `n ≥ 1`, we prove `C_*(K(A, n); ℚ) → ℚ` is a
   quasi-isomorphism via an explicit finite-coset averaging contracting homotopy on the simplicial
   abelian group `K(A, n)`.
3. In any model category, any Reedy fibrant replacement `Y` of a tower of objects weakly equivalent
   to the terminal object `T` consists of trivial fibrations, and step-by-step RLP lifting shows
   its inverse limit `H → T` is a trivial fibration, hence a weak equivalence.
4. Hence `H_2(C_*(K(ℤ₂, 2); ℚ))` would vanish; yet the cycle `[g₀] - [0]` for the infinite-order
   element `g₀ = (1 mod 2^{k+1})_k ∈ ℤ₂` represents a nonzero class in `H_2(C_*(K(ℤ₂, 2); ℚ))`,
   proved by clearing rational denominators and applying the cocycle condition.
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open scoped TensorProduct

namespace OMA.P_mo_422903

open OMA.S_mo_422903

/-! ### Section 1: Terminal conilpotent dg-coalgebra -/

private lemma coalgHom_ext {F : Type} [Field F] {C D : ConilDGCoalg F}
    {f g : ConilDGCoalgHom C D} (h : ∀ k x, f.toFun k x = g.toFun k x) : f = g := by
  cases f with
  | mk tf _ _ _ _ =>
    cases g with
    | mk tg _ _ _ _ =>
      have hfun : tf = tg := funext fun k => LinearMap.ext (h k)
      cases hfun
      rfl

private noncomputable def terminalRaw (F : Type) [Field F] : RawDGCoalg F where
  carrier
    | 0 => ModuleCat.of F F
    | _ + 1 => ModuleCat.of F PUnit
  d
    | 0 => 0
    | _ + 1 => 0
  comul
    | 0, 0 => (TensorProduct.lid F F).symm.toLinearMap
    | 0, _ + 1 => 0
    | _ + 1, 0 => 0
    | _ + 1, _ + 1 => 0
  counit := LinearMap.id
  unit := (1 : F)

private lemma castCarrier_apply {F : Type} [Field F] (C : RawDGCoalg F) {a b : ℕ} (h : a = b)
    (x : C.carrier a) : castCarrier C h x = h ▸ x := by
  cases h
  rfl

private lemma terminalRaw_d_comp_d (F : Type) [Field F] (k : ℕ)
    (x : (terminalRaw F).carrier (k + 2)) :
    (terminalRaw F).d k ((terminalRaw F).d (k + 1) x) = 0 := by
  cases k <;> rfl

private lemma terminalRaw_counit_left (F : Type) [Field F] (k : ℕ)
    (x : (terminalRaw F).carrier k) :
    TensorProduct.lid F ((terminalRaw F).carrier k)
      ((terminalRaw F).counit.rTensor ((terminalRaw F).carrier k)
        ((terminalRaw F).comul 0 k
          (castCarrier (terminalRaw F) (Nat.zero_add k).symm x))) = x := by
  cases k with
  | zero =>
    rw [castCarrier_apply]
    let x' : F := x
    change TensorProduct.lid F F
      ((LinearMap.id : F →ₗ[F] F).rTensor F ((TensorProduct.lid F F).symm x')) = x'
    rw [LinearMap.rTensor_id, LinearMap.id_apply]
    exact (TensorProduct.lid F F).apply_symm_apply x'
  | succ k =>
    change (TensorProduct.lid F PUnit _ : PUnit) = (x : PUnit)
    exact PUnit.ext _ _

private lemma terminalRaw_counit_right (F : Type) [Field F] (k : ℕ)
    (x : (terminalRaw F).carrier k) :
    TensorProduct.rid F ((terminalRaw F).carrier k)
      ((terminalRaw F).counit.lTensor ((terminalRaw F).carrier k)
        ((terminalRaw F).comul k 0 x)) = x := by
  cases k with
  | zero =>
    let x' : F := x
    change TensorProduct.rid F F
      ((LinearMap.id : F →ₗ[F] F).lTensor F ((TensorProduct.lid F F).symm x')) = x'
    rw [LinearMap.lTensor_id, LinearMap.id_apply]
    simp [TensorProduct.lid_symm_apply]
  | succ k =>
    change (TensorProduct.rid F PUnit _ : PUnit) = (x : PUnit)
    exact PUnit.ext _ _

private lemma terminalRaw_coassoc (F : Type) [Field F] (p q r : ℕ)
    (x : (terminalRaw F).carrier ((p + q) + r)) :
    (TensorProduct.assoc F ((terminalRaw F).carrier p) ((terminalRaw F).carrier q)
        ((terminalRaw F).carrier r))
      (((terminalRaw F).comul p q).rTensor ((terminalRaw F).carrier r)
        ((terminalRaw F).comul (p + q) r x)) =
    ((terminalRaw F).comul q r).lTensor ((terminalRaw F).carrier p)
      ((terminalRaw F).comul p (q + r)
        (castCarrier (terminalRaw F) (Nat.add_assoc p q r) x)) := by
  cases p <;> cases q <;> cases r
  · rw [castCarrier_apply]
    let x' : F := x
    change (TensorProduct.assoc F F F F)
      ((TensorProduct.lid F F).symm.toLinearMap.rTensor F ((TensorProduct.lid F F).symm x')) =
      (TensorProduct.lid F F).symm.toLinearMap.lTensor F ((TensorProduct.lid F F).symm x')
    simp [TensorProduct.lid_symm_apply]
  all_goals
    have h0L : ((terminalRaw F).comul _ _ x) = 0 := rfl
    have h0R : ((terminalRaw F).comul _ _
        (castCarrier (terminalRaw F) (Nat.add_assoc _ _ _) x)) = 0 := rfl
    rw [h0L, h0R, map_zero, map_zero, map_zero]

private lemma terminalRaw_d_comul (F : Type) [Field F] (p q : ℕ)
    (x : (terminalRaw F).carrier (p + q + 1)) :
    (terminalRaw F).comul p q ((terminalRaw F).d (p + q) x) =
      ((terminalRaw F).d p).rTensor ((terminalRaw F).carrier q)
        ((terminalRaw F).comul (p + 1) q
          (castCarrier (terminalRaw F) (Nat.add_right_comm p 1 q).symm x)) +
      ((-1 : F) ^ p) • ((terminalRaw F).d q).lTensor ((terminalRaw F).carrier p)
        ((terminalRaw F).comul p (q + 1) x) := by
  have h1 : (terminalRaw F).d (p + q) x = 0 := by cases p + q <;> rfl
  have h2 : (terminalRaw F).comul (p + 1) q
      (castCarrier (terminalRaw F) (Nat.add_right_comm p 1 q).symm x) = 0 := by
    cases q <;> rfl
  have h3 : (terminalRaw F).comul p (q + 1) x = 0 := by cases p <;> rfl
  rw [h1, h2, h3, map_zero, map_zero, map_zero, smul_zero, add_zero]

private lemma terminalRaw_conilpotent (F : Type) [Field F] (k : ℕ)
    (x : (terminalRaw F).carrier k) :
    ∃ r, x ∈ coradical (terminalRaw F) r k := by
  cases k with
  | zero =>
    refine ⟨0, ?_⟩
    let x' : F := x
    change x' ∈ Submodule.span F {(1 : F)}
    rw [Submodule.mem_span_singleton]
    exact ⟨x', mul_one x'⟩
  | succ k =>
    refine ⟨0, ?_⟩
    have hx : x = 0 := by
      change (x : PUnit) = PUnit.unit
      exact PUnit.ext _ _
    rw [hx]
    exact Submodule.zero_mem _

private noncomputable def terminalCoalg (F : Type) [Field F] : ConilDGCoalg F where
  toRawDGCoalg := terminalRaw F
  d_comp_d := terminalRaw_d_comp_d F
  counit_unit := rfl
  comul_unit := rfl
  counit_d _ := rfl
  counit_left := terminalRaw_counit_left F
  counit_right := terminalRaw_counit_right F
  coassoc := terminalRaw_coassoc F
  d_comul := terminalRaw_d_comul F
  conilpotent := terminalRaw_conilpotent F

private noncomputable def toTerminalFun {F : Type} [Field F] (C : ConilDGCoalg F) (k : ℕ) :
    (C.carrier k : Type) →ₗ[F] ((terminalCoalg F).carrier k : Type) :=
  match k with
  | 0 => C.counit
  | _ + 1 => 0

private lemma toTerminal_comm_d {F : Type} [Field F] (C : ConilDGCoalg F)
    (k : ℕ) (x : C.carrier (k + 1)) :
    toTerminalFun C k (C.d k x) = (terminalCoalg F).d k (toTerminalFun C (k + 1) x) := by
  cases k with
  | zero => exact C.counit_d x
  | succ k => rfl

private lemma toTerminal_comm_comul {F : Type} [Field F] (C : ConilDGCoalg F)
    (p q : ℕ) (x : C.carrier (p + q)) :
    (terminalCoalg F).comul p q (toTerminalFun C (p + q) x) =
      TensorProduct.map (toTerminalFun C p) (toTerminalFun C q) (C.comul p q x) := by
  cases p with
  | zero =>
    cases q with
    | zero =>
      have hleft := C.counit_left 0 x
      have h0 : castCarrier C.toRawDGCoalg (Nat.zero_add 0).symm x = x := rfl
      rw [h0] at hleft
      have hc : C.counit (TensorProduct.lid F (C.carrier 0)
          (C.counit.rTensor (C.carrier 0) (C.comul 0 0 x))) = C.counit x :=
        congrArg C.counit hleft
      have hmap : TensorProduct.map C.counit C.counit (C.comul 0 0 x) =
          (C.counit x) ⊗ₜ[F] (1 : F) := by
        have h1 : ∀ z : (C.carrier 0 : Type) ⊗[F] (C.carrier 0 : Type),
            TensorProduct.map C.counit C.counit z =
              (C.counit (TensorProduct.lid F (C.carrier 0) (C.counit.rTensor (C.carrier 0) z)))
                ⊗ₜ[F] (1 : F) := by
          intro z
          induction z using TensorProduct.induction_on with
          | zero => simp
          | tmul a b =>
            simp only [TensorProduct.map_tmul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
              map_smul, smul_eq_mul]
            calc
              C.counit a ⊗ₜ[F] C.counit b = C.counit a ⊗ₜ[F] (C.counit b • (1 : F)) := by
                rw [smul_eq_mul, mul_one]
              _ = (C.counit b • C.counit a) ⊗ₜ[F] (1 : F) := (TensorProduct.smul_tmul _ _ _).symm
              _ = (C.counit a * C.counit b) ⊗ₜ[F] (1 : F) := by rw [smul_eq_mul, mul_comm]
          | add z₁ z₂ ih₁ ih₂ =>
            simp [ih₁, ih₂, TensorProduct.add_tmul]
        rw [h1, hc]
      change (TensorProduct.lid F F).symm (C.counit x) =
        TensorProduct.map C.counit C.counit (C.comul 0 0 x)
      rw [TensorProduct.lid_symm_apply, hmap]
      calc
        (1 : F) ⊗ₜ[F] C.counit x = (1 : F) ⊗ₜ[F] (C.counit x • (1 : F)) := by
          rw [smul_eq_mul, mul_one]
        _ = (C.counit x • (1 : F)) ⊗ₜ[F] (1 : F) := (TensorProduct.smul_tmul _ _ _).symm
        _ = C.counit x ⊗ₜ[F] (1 : F) := by rw [smul_eq_mul, mul_one]
    | succ q =>
      have hL : (terminalCoalg F).comul 0 (q + 1) (toTerminalFun C (0 + (q + 1)) x) = 0 := rfl
      have hR : toTerminalFun C (q + 1) = 0 := rfl
      rw [hL, hR, TensorProduct.map_zero_right]
      rfl
  | succ p =>
    have hL : (terminalCoalg F).comul (p + 1) q (toTerminalFun C ((p + 1) + q) x) = 0 := by
      cases q <;> rfl
    have hR : toTerminalFun C (p + 1) = 0 := rfl
    rw [hL, hR, TensorProduct.map_zero_left]
    rfl

private noncomputable def toTerminal {F : Type} [Field F] (C : ConilDGCoalg F) :
    C ⟶ terminalCoalg F where
  toFun := toTerminalFun C
  comm_d := toTerminal_comm_d C
  comm_comul := toTerminal_comm_comul C
  comm_counit _ := rfl
  map_unit := C.counit_unit

private lemma isTerminalCoalg_terminalCoalg (F : Type) [Field F] :
    IsTerminalCoalg (terminalCoalg F) := by
  refine ⟨fun C => ⟨⟨toTerminal C⟩, ⟨fun f g => ?_⟩⟩,
    fun k => by dsimp [terminalCoalg, terminalRaw]; infer_instance,
    ⟨LinearEquiv.refl F F⟩⟩
  apply coalgHom_ext
  intro k x
  cases k with
  | zero =>
    have hf := ConilDGCoalgHom.comm_counit f x
    have hg := ConilDGCoalgHom.comm_counit g x
    exact hf.trans hg.symm
  | succ k =>
    exact PUnit.ext _ _

/-! ### Section 2: Simplicial chains conilpotent dg-coalgebra -/

private noncomputable def chainsRaw (F : Type) [Field F] (X : SSet.{0}) (pt : X _⦋0⦌) :
    RawDGCoalg F where
  carrier k := ModuleCat.of F (X _⦋k⦌ →₀ F)
  d k := simplicialDiff F X k
  comul p q := alexanderWhitneyComul F X p q
  counit := simplicialCounit F X
  unit := Finsupp.single pt (1 : F)

private lemma simplicialDiff_single (F : Type) [Field F] (X : SSet.{0}) (k : ℕ)
    (σ : X _⦋k + 1⦌) :
    simplicialDiff F X k (Finsupp.single σ (1 : F)) =
      ∑ i : Fin (k + 2), ((-1 : F) ^ (i : ℕ)) • Finsupp.single (X.δ i σ) (1 : F) := by
  simp [simplicialDiff]

private lemma alexanderWhitneyComul_single (F : Type) [Field F] (X : SSet.{0}) (p q : ℕ)
    (σ : X _⦋p + q⦌) :
    alexanderWhitneyComul F X p q (Finsupp.single σ (1 : F)) =
      Finsupp.single (X.map (frontFace p q).op σ) (1 : F) ⊗ₜ[F]
      Finsupp.single (X.map (backFace p q).op σ) (1 : F) := by
  simp [alexanderWhitneyComul]

private lemma simplicialCounit_single (F : Type) [Field F] (X : SSet.{0}) (σ : X _⦋0⦌) :
    simplicialCounit F X (Finsupp.single σ (1 : F)) = 1 := by
  simp [simplicialCounit]

private lemma chains_δ_comp_δ (X : SSet.{0}) {k : ℕ} {i j : Fin (k + 2)} (hij : i ≤ j)
    (σ : X _⦋k + 2⦌) :
    X.δ j (X.δ i.castSucc σ) = X.δ i (X.δ j.succ σ) := by
  have h : SimplexCategory.δ j ≫ SimplexCategory.δ i.castSucc =
      SimplexCategory.δ i ≫ SimplexCategory.δ j.succ :=
    (SimplexCategory.δ_comp_δ hij).symm
  change (X.map (SimplexCategory.δ i.castSucc).op ≫ X.map (SimplexCategory.δ j).op) σ =
    (X.map (SimplexCategory.δ j.succ).op ≫ X.map (SimplexCategory.δ i).op) σ
  rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, h]

private lemma simplicialDiff_comp (F : Type) [Field F] (X : SSet.{0}) (k : ℕ)
    (x : X _⦋k + 2⦌ →₀ F) :
    simplicialDiff F X k (simplicialDiff F X (k + 1) x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single σ c =>
    have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : F) := by
      simp [Finsupp.smul_single]
    rw [hc, map_smul, map_smul, simplicialDiff_single]
    suffices h0 : simplicialDiff F X k
        (∑ i : Fin (k + 3), ((-1 : F) ^ (i : ℕ)) • Finsupp.single (X.δ i σ) (1 : F)) = 0 by
      rw [h0, smul_zero]
    rw [map_sum]
    simp_rw [map_smul, simplicialDiff_single, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_product']
    set f : Fin (k + 3) × Fin (k + 2) → (X _⦋k⦌ →₀ F) :=
      fun p => (((-1 : F) ^ (p.1 : ℕ)) * ((-1 : F) ^ (p.2 : ℕ))) •
        Finsupp.single (X.δ p.2 (X.δ p.1 σ)) (1 : F)
    change ∑ p ∈ (Finset.univ : Finset (Fin (k + 3) × Fin (k + 2))), f p = 0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p => (p.1 : ℕ) ≤ (p.2 : ℕ))]
    have hbij :
        ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => (p.1 : ℕ) ≤ (p.2 : ℕ)),
          f p =
        ∑ p ∈ Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ (p.1 : ℕ) ≤ (p.2 : ℕ)),
          (-f p) := by
      refine Finset.sum_nbij'
        (fun p => (p.2.succ, ⟨min p.1.val (k + 1), by omega⟩))
        (fun q => (q.2.castSucc, ⟨q.1.val - 1, by have := q.1.isLt; omega⟩))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢
        have := p.2.isLt
        change min p.1.val (k + 1) < p.2.val + 1
        omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq ⊢
        change q.2.val ≤ q.1.val - 1
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have := p.2.isLt
        apply Prod.ext
        · apply Fin.ext; simp only [Fin.val_castSucc]; omega
        · apply Fin.ext; simp only [Fin.val_succ]; omega
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hq
        have := q.1.isLt; have := q.2.isLt
        apply Prod.ext
        · apply Fin.ext; simp only [Fin.val_succ]; omega
        · apply Fin.ext; simp only [Fin.val_castSucc]; omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp2 := p.2.isLt
        let i' : Fin (k + 2) := ⟨min p.1.val (k + 1), by omega⟩
        have hi'val : i'.val = p.1.val := by dsimp [i']; omega
        have hi' : i'.castSucc = p.1 := Fin.ext hi'val
        have hle : i' ≤ p.2 := by rw [Fin.le_def, hi'val]; exact hp
        have hδ : X.δ p.2 (X.δ p.1 σ) = X.δ i' (X.δ p.2.succ σ) := by
          rw [← hi']
          exact chains_δ_comp_δ X hle σ
        dsimp [f]
        rw [hδ, ← neg_smul]
        congr 1
        change (-1 : F) ^ p.1.val * (-1 : F) ^ p.2.val =
          -((-1 : F) ^ (p.2.val + 1) * (-1 : F) ^ i'.val)
        rw [hi'val, pow_succ]
        ring
    rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]

private lemma chains_cast_eq {F : Type} [Field F] (X : SSet.{0}) (pt : X _⦋0⦌)
    {a b : ℕ} (h : a = b) (x : X _⦋a⦌ →₀ F) :
    (castCarrier (chainsRaw F X pt) h x : X _⦋b⦌ →₀ F) =
      Finsupp.lmapDomain F F (X.map (eqToHom (congrArg SimplexCategory.mk h.symm)).op) x := by
  cases h
  change x = Finsupp.lmapDomain F F (X.map (𝟙 (op ⦋a⦌))) x
  have hid : (X.map (𝟙 (op ⦋a⦌)) : X _⦋a⦌ → X _⦋a⦌) = id := by
    funext σ; rw [X.map_id]; rfl
  rw [hid, Finsupp.lmapDomain_apply, Finsupp.mapDomain_id]

private lemma chains_counit_d (F : Type) [Field F] (X : SSet.{0}) (x : X _⦋1⦌ →₀ F) :
    simplicialCounit F X (simplicialDiff F X 0 x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single σ c =>
    have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : F) := by
      simp [Finsupp.smul_single]
    rw [hc, map_smul, map_smul, simplicialDiff_single, map_sum, Fin.sum_univ_two]
    simp [simplicialCounit_single]

private lemma eqToHom_simplex_val {a b : ℕ} (h : a = b) (m : Fin (a + 1)) :
    (SimplexCategory.Hom.toOrderHom (eqToHom (congrArg SimplexCategory.mk h)) m).val = m.val := by
  cases h
  rfl

private lemma frontFace_val (p q : ℕ) (m : Fin (p + 1)) :
    ((frontFace p q).toOrderHom m).val = m.val := rfl

private lemma backFace_val (p q : ℕ) (m : Fin (q + 1)) :
    ((backFace p q).toOrderHom m).val = p + m.val := rfl

private lemma chains_counit_left (F : Type) [Field F] (X : SSet.{0}) (pt : X _⦋0⦌)
    (k : ℕ) (x : (chainsRaw F X pt).carrier k) :
    TensorProduct.lid F ((chainsRaw F X pt).carrier k)
      ((chainsRaw F X pt).counit.rTensor ((chainsRaw F X pt).carrier k)
        ((chainsRaw F X pt).comul 0 k
          (castCarrier (chainsRaw F X pt) (Nat.zero_add k).symm x))) = x := by
  let x' : X _⦋k⦌ →₀ F := x
  change TensorProduct.lid F (X _⦋k⦌ →₀ F)
    ((simplicialCounit F X).rTensor (X _⦋k⦌ →₀ F)
      (alexanderWhitneyComul F X 0 k
        (castCarrier (chainsRaw F X pt) (Nat.zero_add k).symm x'))) = x'
  rw [chains_cast_eq]
  induction x' using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp only [map_add, ihx, ihy]
  | single σ c =>
    have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : F) := by
      simp [Finsupp.smul_single]
    rw [hc, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, alexanderWhitneyComul_single]
    simp only [LinearMap.rTensor_tmul, simplicialCounit_single, TensorProduct.lid_tmul, one_smul]
    have hback : backFace 0 k ≫ eqToHom (congrArg SimplexCategory.mk (Nat.zero_add k)) =
        𝟙 ⦋k⦌ := by
      apply SimplexCategory.Hom.ext; ext j
      change (SimplexCategory.Hom.toOrderHom
        (eqToHom (congrArg SimplexCategory.mk (Nat.zero_add k)))
        ((backFace 0 k).toOrderHom j)).val = j.val
      rw [eqToHom_simplex_val (Nat.zero_add k)]
      simp [backFace]
    have hmap : X.map (backFace 0 k).op
        (X.map (eqToHom (congrArg SimplexCategory.mk (Nat.zero_add k))).op σ) = σ := by
      change (X.map (eqToHom (congrArg SimplexCategory.mk (Nat.zero_add k))).op ≫
        X.map (backFace 0 k).op) σ = σ
      rw [← X.map_comp, ← op_comp, hback, op_id, X.map_id]
      rfl
    rw [hmap]

private lemma chains_counit_right (F : Type) [Field F] (X : SSet.{0}) (pt : X _⦋0⦌)
    (k : ℕ) (x : (chainsRaw F X pt).carrier k) :
    TensorProduct.rid F ((chainsRaw F X pt).carrier k)
      ((chainsRaw F X pt).counit.lTensor ((chainsRaw F X pt).carrier k)
        ((chainsRaw F X pt).comul k 0 x)) = x := by
  let x' : X _⦋k⦌ →₀ F := x
  change TensorProduct.rid F (X _⦋k⦌ →₀ F)
    ((simplicialCounit F X).lTensor (X _⦋k⦌ →₀ F)
      (alexanderWhitneyComul F X k 0 x')) = x'
  induction x' using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp [ihx, ihy]
  | single σ c =>
    have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : F) := by
      simp [Finsupp.smul_single]
    rw [hc, map_smul, map_smul, map_smul]
    congr 1
    rw [alexanderWhitneyComul_single]
    simp only [LinearMap.lTensor_tmul, simplicialCounit_single, TensorProduct.rid_tmul, one_smul]
    have hfront : frontFace k 0 = 𝟙 ⦋k⦌ := by
      apply SimplexCategory.Hom.ext; ext j; rfl
    have hid : X.map (𝟙 (op ⦋k⦌)) σ = σ := by rw [X.map_id]; rfl
    rw [hfront, op_id, hid]

private lemma chains_coassoc (F : Type) [Field F] (X : SSet.{0}) (pt : X _⦋0⦌) (p q r : ℕ)
    (x : (chainsRaw F X pt).carrier ((p + q) + r)) :
    (TensorProduct.assoc F ((chainsRaw F X pt).carrier p) ((chainsRaw F X pt).carrier q)
        ((chainsRaw F X pt).carrier r))
      (((chainsRaw F X pt).comul p q).rTensor ((chainsRaw F X pt).carrier r)
        ((chainsRaw F X pt).comul (p + q) r x)) =
    ((chainsRaw F X pt).comul q r).lTensor ((chainsRaw F X pt).carrier p)
      ((chainsRaw F X pt).comul p (q + r)
        (castCarrier (chainsRaw F X pt) (Nat.add_assoc p q r) x)) := by
  let x' : X _⦋(p + q) + r⦌ →₀ F := x
  change (TensorProduct.assoc F (X _⦋p⦌ →₀ F) (X _⦋q⦌ →₀ F) (X _⦋r⦌ →₀ F))
      ((alexanderWhitneyComul F X p q).rTensor (X _⦋r⦌ →₀ F)
        (alexanderWhitneyComul F X (p + q) r x')) =
    (alexanderWhitneyComul F X q r).lTensor (X _⦋p⦌ →₀ F)
      (alexanderWhitneyComul F X p (q + r)
        (castCarrier (chainsRaw F X pt) (Nat.add_assoc p q r) x'))
  rw [chains_cast_eq]
  induction x' using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy => simp only [map_add, ihx, ihy]
  | single σ c =>
    have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : F) := by
      simp [Finsupp.smul_single]
    rw [hc, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    simp only [alexanderWhitneyComul_single, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      TensorProduct.assoc_tmul]
    set E := eqToHom (congrArg SimplexCategory.mk (Nat.add_assoc p q r).symm)
    have h1 : frontFace p q ≫ frontFace (p + q) r = frontFace p (q + r) ≫ E := by
      apply SimplexCategory.Hom.ext; ext i
      change ((frontFace (p + q) r).toOrderHom ((frontFace p q).toOrderHom i)).val =
        (SimplexCategory.Hom.toOrderHom E ((frontFace p (q + r)).toOrderHom i)).val
      rw [eqToHom_simplex_val (Nat.add_assoc p q r).symm]; rfl
    have h2 : backFace p q ≫ frontFace (p + q) r = frontFace q r ≫ backFace p (q + r) ≫ E := by
      apply SimplexCategory.Hom.ext; ext j
      change p + j.val = (SimplexCategory.Hom.toOrderHom E ((backFace p (q + r)).toOrderHom
        ((frontFace q r).toOrderHom j))).val
      rw [eqToHom_simplex_val (Nat.add_assoc p q r).symm]; rfl
    have h3 : backFace (p + q) r = backFace q r ≫ backFace p (q + r) ≫ E := by
      apply SimplexCategory.Hom.ext; ext m
      change (p + q) + m.val = (SimplexCategory.Hom.toOrderHom E ((backFace p (q + r)).toOrderHom
        ((backFace q r).toOrderHom m))).val
      rw [eqToHom_simplex_val (Nat.add_assoc p q r).symm]
      change (p + q) + m.val = p + (q + m.val)
      omega
    have hm1 : X.map (frontFace p q).op (X.map (frontFace (p + q) r).op σ) =
        X.map (frontFace p (q + r)).op (X.map E.op σ) := by
      change (X.map (frontFace (p + q) r).op ≫ X.map (frontFace p q).op) σ =
        (X.map E.op ≫ X.map (frontFace p (q + r)).op) σ
      rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, h1]
    have hm2 : X.map (backFace p q).op (X.map (frontFace (p + q) r).op σ) =
        X.map (frontFace q r).op (X.map (backFace p (q + r)).op (X.map E.op σ)) := by
      change (X.map (frontFace (p + q) r).op ≫ X.map (backFace p q).op) σ =
        ((X.map E.op ≫ X.map (backFace p (q + r)).op) ≫ X.map (frontFace q r).op) σ
      rw [← X.map_comp, ← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, ← op_comp, h2]
    have hm3 : X.map (backFace (p + q) r).op σ =
        X.map (backFace q r).op (X.map (backFace p (q + r)).op (X.map E.op σ)) := by
      change X.map (backFace (p + q) r).op σ =
        ((X.map E.op ≫ X.map (backFace p (q + r)).op) ≫ X.map (backFace q r).op) σ
      rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, h3]
    rw [hm1, hm2, hm3]

private lemma chains_d_comul (F : Type) [Field F] (X : SSet.{0}) (pt : X _⦋0⦌) (p q : ℕ)
    (x : (chainsRaw F X pt).carrier (p + q + 1)) :
    (chainsRaw F X pt).comul p q ((chainsRaw F X pt).d (p + q) x) =
      ((chainsRaw F X pt).d p).rTensor ((chainsRaw F X pt).carrier q)
        ((chainsRaw F X pt).comul (p + 1) q
          (castCarrier (chainsRaw F X pt) (Nat.add_right_comm p 1 q).symm x)) +
      ((-1 : F) ^ p) • ((chainsRaw F X pt).d q).lTensor ((chainsRaw F X pt).carrier p)
        ((chainsRaw F X pt).comul p (q + 1) x) := by
  let x' : X _⦋p + q + 1⦌ →₀ F := x
  change alexanderWhitneyComul F X p q (simplicialDiff F X (p + q) x') =
      (simplicialDiff F X p).rTensor (X _⦋q⦌ →₀ F)
        (alexanderWhitneyComul F X (p + 1) q
          (castCarrier (chainsRaw F X pt) (Nat.add_right_comm p 1 q).symm x')) +
      ((-1 : F) ^ p) • (simplicialDiff F X q).lTensor (X _⦋p⦌ →₀ F)
        (alexanderWhitneyComul F X p (q + 1) x')
  rw [chains_cast_eq]
  induction x' using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy =>
    simp only [map_add, smul_add, ihx, ihy]
    abel
  | single σ c =>
    have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : F) := by
      simp [Finsupp.smul_single]
    rw [hc]
    simp only [map_smul, smul_comm ((-1 : F) ^ p) c, ← smul_add]
    congr 1
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    simp only [simplicialDiff_single, alexanderWhitneyComul_single, map_sum, map_smul,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      Finset.smul_sum, smul_smul]
    set E := eqToHom (congrArg SimplexCategory.mk (Nat.add_right_comm p 1 q))
    have hsplit :
        (∑ i : Fin (p + q + 2), ((-1 : F) ^ (i : ℕ)) •
          (Finsupp.single (X.map (frontFace p q).op (X.δ i σ)) (1 : F) ⊗ₜ[F]
           Finsupp.single (X.map (backFace p q).op (X.δ i σ)) (1 : F))) =
        (∑ a : Fin (p + 1), ((-1 : F) ^ (a : ℕ)) •
          (Finsupp.single (X.map (frontFace p q).op (X.δ ⟨a.val, by omega⟩ σ)) (1 : F) ⊗ₜ[F]
           Finsupp.single (X.map (backFace p q).op (X.δ ⟨a.val, by omega⟩ σ)) (1 : F))) +
        (∑ b : Fin (q + 1), ((-1 : F) ^ (p + 1 + b.val)) •
          (Finsupp.single (X.map (frontFace p q).op (X.δ ⟨p + 1 + b.val, by omega⟩ σ)) (1 : F)
            ⊗ₜ[F]
           Finsupp.single (X.map (backFace p q).op (X.δ ⟨p + 1 + b.val, by omega⟩ σ))
            (1 : F))) := by
      let e : Fin ((p + 1) + (q + 1)) ≃ Fin (p + q + 2) := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_add]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine Finset.sum_congr rfl fun a _ => ?_
        have he : e (Fin.castAdd (q + 1) a) = ⟨a.val, by omega⟩ := Fin.ext rfl
        rw [he]
      · refine Finset.sum_congr rfl fun b _ => ?_
        have he : e (Fin.natAdd (p + 1) b) = ⟨p + 1 + b.val, by omega⟩ := Fin.ext rfl
        rw [he]
    rw [hsplit]
    conv_rhs =>
      arg 1
      rw [Fin.sum_univ_castSucc]
    conv_rhs =>
      arg 2
      rw [Fin.sum_univ_succ]
    have hL :
        (∑ a : Fin (p + 1), ((-1 : F) ^ (a : ℕ)) •
          (Finsupp.single (X.map (frontFace p q).op (X.δ ⟨a.val, by omega⟩ σ)) (1 : F) ⊗ₜ[F]
           Finsupp.single (X.map (backFace p q).op (X.δ ⟨a.val, by omega⟩ σ)) (1 : F))) =
        (∑ a : Fin (p + 1), ((-1 : F) ^ (a.castSucc : ℕ)) •
          (Finsupp.single (X.δ a.castSucc (X.map (frontFace (p + 1) q).op (X.map E.op σ))) (1 : F)
            ⊗ₜ[F]
           Finsupp.single (X.map (backFace (p + 1) q).op (X.map E.op σ)) (1 : F))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have hf : frontFace p q ≫ SimplexCategory.δ ⟨a.val, by omega⟩ =
          SimplexCategory.δ a.castSucc ≫ frontFace (p + 1) q ≫ E := by
        apply SimplexCategory.Hom.ext; ext m
        have hm := m.isLt; have ha := a.isLt
        change (Fin.succAbove ⟨a.val, by omega⟩ ⟨m.val, _⟩).val =
          (SimplexCategory.Hom.toOrderHom E
            ((frontFace (p + 1) q).toOrderHom (Fin.succAbove a.castSucc m))).val
        rw [eqToHom_simplex_val (Nat.add_right_comm p 1 q), frontFace_val]
        by_cases hma : m.val < a.val
        · rw [Fin.succAbove_of_castSucc_lt _ _
            (by simp only [Fin.lt_def, Fin.val_castSucc]; omega),
            Fin.succAbove_of_castSucc_lt _ _
            (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
          rfl
        · rw [Fin.succAbove_of_le_castSucc _ _
            (by simp only [Fin.le_def, Fin.val_castSucc]; omega),
            Fin.succAbove_of_le_castSucc _ _
            (by simp only [Fin.le_def, Fin.val_castSucc]; omega)]
          rfl
      have hb : backFace p q ≫ SimplexCategory.δ ⟨a.val, by omega⟩ =
          backFace (p + 1) q ≫ E := by
        apply SimplexCategory.Hom.ext; ext m
        have hm := m.isLt; have ha := a.isLt
        change (Fin.succAbove ⟨a.val, by omega⟩ ⟨p + m.val, _⟩).val =
          (SimplexCategory.Hom.toOrderHom E ((backFace (p + 1) q).toOrderHom m)).val
        rw [eqToHom_simplex_val (Nat.add_right_comm p 1 q), backFace_val,
          Fin.succAbove_of_le_castSucc _ _ (by simp only [Fin.le_def, Fin.val_castSucc]; omega)]
        simp only [Fin.val_succ]
        omega
      have hmf : X.map (frontFace p q).op (X.δ ⟨a.val, by omega⟩ σ) =
          X.δ a.castSucc (X.map (frontFace (p + 1) q).op (X.map E.op σ)) := by
        change (X.map (SimplexCategory.δ _).op ≫ X.map (frontFace p q).op) σ =
          ((X.map E.op ≫ X.map (frontFace (p + 1) q).op) ≫
            X.map (SimplexCategory.δ a.castSucc).op) σ
        rw [← X.map_comp, ← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, ← op_comp, hf]
      have hmb : X.map (backFace p q).op (X.δ ⟨a.val, by omega⟩ σ) =
          X.map (backFace (p + 1) q).op (X.map E.op σ) := by
        change (X.map (SimplexCategory.δ _).op ≫ X.map (backFace p q).op) σ =
          (X.map E.op ≫ X.map (backFace (p + 1) q).op) σ
        rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, hb]
      rw [hmf, hmb]; rfl
    have hR :
        (∑ b : Fin (q + 1), ((-1 : F) ^ (p + 1 + b.val)) •
          (Finsupp.single (X.map (frontFace p q).op (X.δ ⟨p + 1 + b.val, by omega⟩ σ)) (1 : F)
            ⊗ₜ[F]
           Finsupp.single (X.map (backFace p q).op (X.δ ⟨p + 1 + b.val, by omega⟩ σ)) (1 : F))) =
        (∑ b : Fin (q + 1), (((-1 : F) ^ p) * ((-1 : F) ^ (b.succ : ℕ))) •
          (Finsupp.single (X.map (frontFace p (q + 1)).op σ) (1 : F) ⊗ₜ[F]
           Finsupp.single (X.δ b.succ (X.map (backFace p (q + 1)).op σ)) (1 : F))) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hf : frontFace p q ≫ SimplexCategory.δ ⟨p + 1 + b.val, by omega⟩ =
          frontFace p (q + 1) := by
        apply SimplexCategory.Hom.ext; ext m
        have hm := m.isLt; have hb' := b.isLt
        change (Fin.succAbove ⟨p + 1 + b.val, by omega⟩ ⟨m.val, _⟩).val = m.val
        simp only [Fin.succAbove, Fin.lt_def, Fin.castSucc_mk, Fin.succ_mk, SimplexCategory.len_mk]
        split_ifs <;> simp_all <;> omega
      have hb : backFace p q ≫ SimplexCategory.δ ⟨p + 1 + b.val, by omega⟩ =
          SimplexCategory.δ b.succ ≫ backFace p (q + 1) := by
        apply SimplexCategory.Hom.ext; ext m
        have hm := m.isLt; have hb' := b.isLt
        change (Fin.succAbove ⟨p + 1 + b.val, by omega⟩ ⟨p + m.val, _⟩).val =
          p + (Fin.succAbove b.succ m).val
        simp only [Fin.succAbove, Fin.lt_def, Fin.castSucc_mk, Fin.succ_mk, SimplexCategory.len_mk]
        split_ifs <;> simp_all <;> omega
      have hmf : X.map (frontFace p q).op (X.δ ⟨p + 1 + b.val, by omega⟩ σ) =
          X.map (frontFace p (q + 1)).op σ := by
        change (X.map (SimplexCategory.δ _).op ≫ X.map (frontFace p q).op) σ = _
        rw [← X.map_comp, ← op_comp, hf]
      have hmb : X.map (backFace p q).op (X.δ ⟨p + 1 + b.val, by omega⟩ σ) =
          X.δ b.succ (X.map (backFace p (q + 1)).op σ) := by
        change (X.map (SimplexCategory.δ _).op ≫ X.map (backFace p q).op) σ =
          (X.map (backFace p (q + 1)).op ≫ X.map (SimplexCategory.δ b.succ).op) σ
        rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, hb]
      rw [hmf, hmb]
      congr 1
      have hexp : p + 1 + b.val = p + (b.succ : ℕ) := by simp; omega
      rw [hexp, pow_add]
    have hB :
        ((-1 : F) ^ (Fin.last (p + 1) : ℕ)) •
          (Finsupp.single (X.δ (Fin.last (p + 1)) (X.map (frontFace (p + 1) q).op (X.map E.op σ)))
            (1 : F) ⊗ₜ[F]
           Finsupp.single (X.map (backFace (p + 1) q).op (X.map E.op σ)) (1 : F)) +
        (((-1 : F) ^ p) * ((-1 : F) ^ ((0 : Fin (q + 2)) : ℕ))) •
          (Finsupp.single (X.map (frontFace p (q + 1)).op σ) (1 : F) ⊗ₜ[F]
           Finsupp.single (X.δ 0 (X.map (backFace p (q + 1)).op σ)) (1 : F)) = 0 := by
      have hf : SimplexCategory.δ (Fin.last (p + 1)) ≫ frontFace (p + 1) q ≫ E =
          frontFace p (q + 1) := by
        apply SimplexCategory.Hom.ext; ext m
        change (SimplexCategory.Hom.toOrderHom E ((frontFace (p + 1) q).toOrderHom
          (Fin.succAbove (Fin.last (p + 1)) m))).val = m.val
        rw [eqToHom_simplex_val (Nat.add_right_comm p 1 q), frontFace_val, Fin.succAbove_last]
        rfl
      have hb : backFace (p + 1) q ≫ E = SimplexCategory.δ 0 ≫ backFace p (q + 1) := by
        apply SimplexCategory.Hom.ext; ext m
        change (SimplexCategory.Hom.toOrderHom E ((backFace (p + 1) q).toOrderHom m)).val =
          p + (Fin.succAbove 0 m).val
        rw [eqToHom_simplex_val (Nat.add_right_comm p 1 q), backFace_val, Fin.succAbove_zero]
        simp only [Fin.val_succ]
        omega
      have hmf : X.δ (Fin.last (p + 1)) (X.map (frontFace (p + 1) q).op (X.map E.op σ)) =
          X.map (frontFace p (q + 1)).op σ := by
        change ((X.map E.op ≫ X.map (frontFace (p + 1) q).op) ≫
          X.map (SimplexCategory.δ (Fin.last (p + 1))).op) σ = _
        rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, hf]
      have hmb : X.map (backFace (p + 1) q).op (X.map E.op σ) =
          X.δ 0 (X.map (backFace p (q + 1)).op σ) := by
        change (X.map E.op ≫ X.map (backFace (p + 1) q).op) σ =
          (X.map (backFace p (q + 1)).op ≫ X.map (SimplexCategory.δ 0).op) σ
        rw [← X.map_comp, ← X.map_comp, ← op_comp, ← op_comp, hb]
      rw [hmf, hmb, ← add_smul]
      have hsign : (-1 : F) ^ (Fin.last (p + 1) : ℕ) +
          (-1 : F) ^ p * (-1 : F) ^ ((0 : Fin (q + 2)) : ℕ) = 0 := by
        simp [pow_succ]
      rw [hsign, zero_smul]
    rw [hL, hR]
    have h0 : ∀ a b c d : (X _⦋p⦌ →₀ F) ⊗[F] (X _⦋q⦌ →₀ F),
        c + d = 0 → a + b = (a + c) + (d + b) := fun a b c d hcd => by
      calc a + b = a + b + 0 := (add_zero _).symm
      _ = a + b + (c + d) := by rw [hcd]
      _ = (a + c) + (d + b) := by abel
    apply h0
    exact hB

private lemma tensor_map_range_mono {F : Type} [Field F] {V W : Type}
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {S₁ S₂ : Submodule F V} {T₁ T₂ : Submodule F W} (hS : S₁ ≤ S₂) (hT : T₁ ≤ T₂) :
    LinearMap.range (TensorProduct.map S₁.subtype T₁.subtype) ≤
      LinearMap.range (TensorProduct.map S₂.subtype T₂.subtype) := by
  rintro _ ⟨z, rfl⟩
  exact ⟨TensorProduct.map (Submodule.inclusion hS) (Submodule.inclusion hT) z, by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add z₁ z₂ ih₁ ih₂ => simp [ih₁, ih₂]⟩

private lemma coradical_succ_mono {F : Type} [Field F] (C : RawDGCoalg F)
    (hcu : C.counit C.unit = 1) (hmu : C.comul 0 0 C.unit = C.unit ⊗ₜ[F] C.unit) :
    ∀ r k, coradical C r k ≤ coradical C (r + 1) k := by
  intro r
  induction r with
  | zero =>
    intro k
    cases k with
    | zero =>
      intro x hx
      rw [coradical, Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      rw [coradical]
      simp only [Submodule.mem_iInf]
      intro p q h
      have hp : p = 0 := by omega
      have hq : q = 0 := by omega
      subst hp; subst hq
      simp only [Submodule.mem_comap, LinearMap.comp_apply, castCarrier_apply, reducedComul,
        LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        LinearMap.smulRight_apply, map_smul, hmu, hcu, one_smul]
      have hzero : C.unit ⊗ₜ[F] C.unit - C.unit ⊗ₜ[F] C.unit -
          C.unit ⊗ₜ[F] C.unit + C.unit ⊗ₜ[F] C.unit = 0 := by abel
      rw [hzero, smul_zero]
      exact Submodule.zero_mem _
    | succ k =>
      exact bot_le
  | succ r ih =>
    intro k x hx
    rw [coradical] at hx ⊢
    simp only [Submodule.mem_iInf] at hx ⊢
    intro p q h
    exact tensor_map_range_mono (ih p) (ih q) (hx p q h)

private lemma coradical_mono {F : Type} [Field F] (C : RawDGCoalg F)
    (hcu : C.counit C.unit = 1) (hmu : C.comul 0 0 C.unit = C.unit ⊗ₜ[F] C.unit)
    {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (k : ℕ) :
    coradical C r₁ k ≤ coradical C r₂ k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (coradical_succ_mono C hcu hmu _ k)

private lemma chains_conilpotent_aux (F : Type) [Field F] (X : SSet.{0}) (pt : X _⦋0⦌)
    (hpt : ∀ y : X _⦋0⦌, y = pt) :
    ∀ k : ℕ, coradical (chainsRaw F X pt) k k = ⊤ := by
  have hcu : (chainsRaw F X pt).counit (chainsRaw F X pt).unit = 1 :=
    simplicialCounit_single F X pt
  have hmu : (chainsRaw F X pt).comul 0 0 (chainsRaw F X pt).unit =
      (chainsRaw F X pt).unit ⊗ₜ[F] (chainsRaw F X pt).unit := by
    change alexanderWhitneyComul F X 0 0 (Finsupp.single pt (1 : F)) = _
    rw [alexanderWhitneyComul_single, hpt (X.map (frontFace 0 0).op pt),
      hpt (X.map (backFace 0 0).op pt)]
    rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [eq_top_iff]
      intro x _
      show x ∈ Submodule.span F {(chainsRaw F X pt).unit}
      rw [Submodule.mem_span_singleton]
      let x' : X _⦋0⦌ →₀ F := x
      refine ⟨x' pt, ?_⟩
      change x' pt • Finsupp.single pt (1 : F) = x'
      ext y
      rw [hpt y]
      simp
    | succ k =>
      rw [eq_top_iff]
      intro x _
      rw [coradical]
      simp only [Submodule.mem_iInf]
      intro p q h
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q' =>
          have hred : reducedComul (chainsRaw F X pt) 0 (q' + 1)
              (castCarrier (chainsRaw F X pt) h.symm x) = 0 := by
            let y : X _⦋0 + (q' + 1)⦌ →₀ F := castCarrier (chainsRaw F X pt) h.symm x
            change reducedComul (chainsRaw F X pt) 0 (q' + 1) y = 0
            induction y using Finsupp.induction_linear with
            | zero => exact LinearMap.map_zero _
            | add a b iha ihb =>
              have hma : reducedComul (chainsRaw F X pt) 0 (q' + 1) (a + b) =
                  reducedComul (chainsRaw F X pt) 0 (q' + 1) a +
                  reducedComul (chainsRaw F X pt) 0 (q' + 1) b :=
                LinearMap.map_add _ _ _
              rw [hma, iha, ihb, add_zero]
            | single σ c =>
              have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : F) := by
                simp [Finsupp.smul_single]
              rw [hc]
              have hms : reducedComul (chainsRaw F X pt) 0 (q' + 1)
                  (c • Finsupp.single σ (1 : F)) =
                  c • reducedComul (chainsRaw F X pt) 0 (q' + 1) (Finsupp.single σ (1 : F)) :=
                LinearMap.map_smul _ _ _
              rw [hms]
              suffices hs : reducedComul (chainsRaw F X pt) 0 (q' + 1)
                  (Finsupp.single σ (1 : F)) = 0 by
                rw [hs, smul_zero]
              simp only [reducedComul]
              let t : X _⦋q' + 1⦌ →₀ F :=
                castCarrier (chainsRaw F X pt) (Nat.zero_add (q' + 1)) (Finsupp.single σ (1 : F))
              change alexanderWhitneyComul F X 0 (q' + 1) (Finsupp.single σ (1 : F)) -
                (Finsupp.single pt (1 : F)) ⊗ₜ[F] t = 0
              rw [alexanderWhitneyComul_single]
              dsimp only [t]
              rw [chains_cast_eq, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
              rw [hpt (X.map (frontFace 0 (q' + 1)).op σ)]
              have hbf : backFace 0 (q' + 1) =
                  eqToHom (congrArg SimplexCategory.mk (Nat.zero_add (q' + 1)).symm) := by
                apply SimplexCategory.Hom.ext; ext j
                change 0 + j.val = (SimplexCategory.Hom.toOrderHom
                  (eqToHom (congrArg SimplexCategory.mk (Nat.zero_add (q' + 1)).symm)) j).val
                rw [eqToHom_simplex_val (Nat.zero_add (q' + 1)).symm]; omega
              rw [hbf, sub_self]
          simp only [Submodule.mem_comap, LinearMap.comp_apply, hred]
          exact Submodule.zero_mem _
      | succ p' =>
        cases q with
        | zero =>
          have hred : reducedComul (chainsRaw F X pt) (p' + 1) 0
              (castCarrier (chainsRaw F X pt) h.symm x) = 0 := by
            let y : X _⦋(p' + 1) + 0⦌ →₀ F := castCarrier (chainsRaw F X pt) h.symm x
            change reducedComul (chainsRaw F X pt) (p' + 1) 0 y = 0
            induction y using Finsupp.induction_linear with
            | zero => exact LinearMap.map_zero _
            | add a b iha ihb =>
              have hma : reducedComul (chainsRaw F X pt) (p' + 1) 0 (a + b) =
                  reducedComul (chainsRaw F X pt) (p' + 1) 0 a +
                  reducedComul (chainsRaw F X pt) (p' + 1) 0 b :=
                LinearMap.map_add _ _ _
              rw [hma, iha, ihb, add_zero]
            | single σ c =>
              have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : F) := by
                simp [Finsupp.smul_single]
              rw [hc]
              have hms : reducedComul (chainsRaw F X pt) (p' + 1) 0
                  (c • Finsupp.single σ (1 : F)) =
                  c • reducedComul (chainsRaw F X pt) (p' + 1) 0 (Finsupp.single σ (1 : F)) :=
                LinearMap.map_smul _ _ _
              rw [hms]
              suffices hs : reducedComul (chainsRaw F X pt) (p' + 1) 0
                  (Finsupp.single σ (1 : F)) = 0 by
                rw [hs, smul_zero]
              change alexanderWhitneyComul F X (p' + 1) 0 (Finsupp.single σ (1 : F)) -
                (Finsupp.single σ (1 : F)) ⊗ₜ[F] (Finsupp.single pt (1 : F)) = 0
              rw [alexanderWhitneyComul_single]
              rw [hpt (X.map (backFace (p' + 1) 0).op σ)]
              have hff : frontFace (p' + 1) 0 = 𝟙 ⦋p' + 1⦌ := by
                apply SimplexCategory.Hom.ext; ext j; rfl
              rw [hff, op_id, X.map_id]
              exact sub_self _
          simp only [Submodule.mem_comap, LinearMap.comp_apply, hred]
          exact Submodule.zero_mem _
        | succ q' =>
          have hp_lt : p' + 1 < k + 1 := by omega
          have hq_lt : q' + 1 < k + 1 := by omega
          have htp : coradical (chainsRaw F X pt) k (p' + 1) = ⊤ :=
            eq_top_iff.mpr (le_trans (eq_top_iff.mp (ih (p' + 1) hp_lt))
              (coradical_mono (chainsRaw F X pt) hcu hmu (Nat.le_of_lt_succ hp_lt) (p' + 1)))
          have htq : coradical (chainsRaw F X pt) k (q' + 1) = ⊤ :=
            eq_top_iff.mpr (le_trans (eq_top_iff.mp (ih (q' + 1) hq_lt))
              (coradical_mono (chainsRaw F X pt) hcu hmu (Nat.le_of_lt_succ hq_lt) (q' + 1)))
          simp only [Submodule.mem_comap, LinearMap.comp_apply]
          set z := reducedComul (chainsRaw F X pt) (p' + 1) (q' + 1)
            (castCarrier (chainsRaw F X pt) h.symm x)
          induction z using TensorProduct.induction_on with
          | zero => exact Submodule.zero_mem _
          | tmul a b =>
            refine ⟨(⟨a, htp.symm ▸ trivial⟩ : coradical (chainsRaw F X pt) k (p' + 1)) ⊗ₜ[F]
              (⟨b, htq.symm ▸ trivial⟩ : coradical (chainsRaw F X pt) k (q' + 1)), rfl⟩
          | add z₁ z₂ ih₁ ih₂ => exact Submodule.add_mem _ ih₁ ih₂

private lemma chains_comul_unit (F : Type) [Field F] (X : SSet.{0}) (pt : X _⦋0⦌)
    (hpt : ∀ y : X _⦋0⦌, y = pt) :
    (chainsRaw F X pt).comul 0 0 (chainsRaw F X pt).unit =
      (chainsRaw F X pt).unit ⊗ₜ[F] (chainsRaw F X pt).unit := by
  change alexanderWhitneyComul F X 0 0 (Finsupp.single pt (1 : F)) = _
  rw [alexanderWhitneyComul_single, hpt (X.map (frontFace 0 0).op pt),
    hpt (X.map (backFace 0 0).op pt)]
  rfl

private noncomputable def chainsCoalg (F : Type) [Field F] (X : SSet.{0}) (pt : X _⦋0⦌)
    (hpt : ∀ y : X _⦋0⦌, y = pt) : ConilDGCoalg F where
  toRawDGCoalg := chainsRaw F X pt
  d_comp_d := simplicialDiff_comp F X
  counit_unit := simplicialCounit_single F X pt
  comul_unit := chains_comul_unit F X pt hpt
  counit_d := chains_counit_d F X
  counit_left := chains_counit_left F X pt
  counit_right := chains_counit_right F X pt
  coassoc := chains_coassoc F X pt
  d_comul := chains_d_comul F X pt
  conilpotent k _ := ⟨k, (chains_conilpotent_aux F X pt hpt k).symm ▸ trivial⟩

private lemma isChainsCoalg_chainsCoalg (F : Type) [Field F] (X : SSet.{0}) (pt : X _⦋0⦌)
    (hpt : ∀ y : X _⦋0⦌, y = pt) :
    IsChainsCoalg F X pt (chainsCoalg F X pt hpt) (fun _ => LinearEquiv.refl F _) :=
  ⟨hpt, fun _ _ => rfl, fun _ _ _ => by
    change TensorProduct.map LinearMap.id LinearMap.id _ = _
    rw [TensorProduct.map_id]; rfl, fun _ => rfl, rfl⟩

private lemma chainsMap_comm_d (F : Type) [Field F] {X Y : SSet.{0}} (f : X ⟶ Y)
    (k : ℕ) (x : X _⦋k + 1⦌ →₀ F) :
    Finsupp.lmapDomain F F (f.app (op ⦋k⦌)) (simplicialDiff F X k x) =
      simplicialDiff F Y k (Finsupp.lmapDomain F F (f.app (op ⦋k + 1⦌)) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | single σ c =>
    have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : F) := by
      simp [Finsupp.smul_single]
    rw [hc]
    simp only [map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      simplicialDiff_single, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have hnat : f.app (op ⦋k⦌) (X.δ i σ) = Y.δ i (f.app (op ⦋k + 1⦌) σ) :=
      congrArg (fun φ : X _⦋k + 1⦌ ⟶ Y _⦋k⦌ => φ σ) (f.naturality (SimplexCategory.δ i).op)
    rw [hnat]

private lemma chainsMap_comm_comul (F : Type) [Field F] {X Y : SSet.{0}} (f : X ⟶ Y)
    (p q : ℕ) (x : X _⦋p + q⦌ →₀ F) :
    alexanderWhitneyComul F Y p q (Finsupp.lmapDomain F F (f.app (op ⦋p + q⦌)) x) =
      TensorProduct.map
        (Finsupp.lmapDomain F F (f.app (op ⦋p⦌)))
        (Finsupp.lmapDomain F F (f.app (op ⦋q⦌)))
        (alexanderWhitneyComul F X p q x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | single σ c =>
    have hc : Finsupp.single σ c = c • Finsupp.single σ (1 : F) := by
      simp [Finsupp.smul_single]
    rw [hc]
    simp only [map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      alexanderWhitneyComul_single, TensorProduct.map_tmul]
    have hnf : Y.map (frontFace p q).op (f.app (op ⦋p + q⦌) σ) =
        f.app (op ⦋p⦌) (X.map (frontFace p q).op σ) :=
      (congrArg (fun φ : X _⦋p + q⦌ ⟶ Y _⦋p⦌ => φ σ) (f.naturality (frontFace p q).op)).symm
    have hnb : Y.map (backFace p q).op (f.app (op ⦋p + q⦌) σ) =
        f.app (op ⦋q⦌) (X.map (backFace p q).op σ) :=
      (congrArg (fun φ : X _⦋p + q⦌ ⟶ Y _⦋q⦌ => φ σ) (f.naturality (backFace p q).op)).symm
    rw [hnf, hnb]

private lemma chainsMap_comm_counit (F : Type) [Field F] {X Y : SSet.{0}} (f : X ⟶ Y)
    (x : X _⦋0⦌ →₀ F) :
    simplicialCounit F Y (Finsupp.lmapDomain F F (f.app (op ⦋0⦌)) x) =
      simplicialCounit F X x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b iha ihb => simp only [map_add, iha, ihb]
  | single σ c =>
    simp [simplicialCounit, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

private lemma chainsMap_map_unit (F : Type) [Field F] {X Y : SSet.{0}}
    {ptX : X _⦋0⦌} {ptY : Y _⦋0⦌} (hptY : ∀ y : Y _⦋0⦌, y = ptY) (f : X ⟶ Y) :
    Finsupp.lmapDomain F F (f.app (op ⦋0⦌)) (Finsupp.single ptX (1 : F)) =
      Finsupp.single ptY (1 : F) := by
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hptY (f.app (op ⦋0⦌) ptX)]

private noncomputable def chainsMap (F : Type) [Field F] {X Y : SSet.{0}}
    {ptX : X _⦋0⦌} {ptY : Y _⦋0⦌}
    (hptX : ∀ y : X _⦋0⦌, y = ptX) (hptY : ∀ y : Y _⦋0⦌, y = ptY) (f : X ⟶ Y) :
    chainsCoalg F X ptX hptX ⟶ chainsCoalg F Y ptY hptY where
  toFun k := Finsupp.lmapDomain F F (f.app (op ⦋k⦌))
  comm_d := chainsMap_comm_d F f
  comm_comul := chainsMap_comm_comul F f
  comm_counit := chainsMap_comm_counit F f
  map_unit := chainsMap_map_unit F hptY f

/-! ### Section 3: Acyclicity of `C_*(K(A, n); ℚ)` for finite abelian groups `A` -/

private lemma emSimplex_ext {G : Type} [AddCommGroup G] {n q : ℕ}
    {c₁ c₂ : EMSimplex G n q} (h : c₁.val = c₂.val) : c₁ = c₂ := by
  cases c₁; cases c₂; cases h; rfl

private lemma emSimplexAdd_degen {G : Type} [AddCommGroup G] {n q : ℕ}
    (c₁ c₂ : EMSimplex G n q) (a : ⦋n⦌ ⟶ ⦋q⦌)
    (ha : ∃ i j : Fin (n + 1), i < j ∧ a.toOrderHom i = a.toOrderHom j) :
    c₁.val a + c₂.val a = 0 := by
  rw [c₁.map_degen a ha, c₂.map_degen a ha, add_zero]

private lemma emSimplexAdd_cocycle {G : Type} [AddCommGroup G] {n q : ℕ}
    (c₁ c₂ : EMSimplex G n q) (b : ⦋n + 1⦌ ⟶ ⦋q⦌) :
    ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (c₁.val (SimplexCategory.δ j ≫ b) + c₂.val (SimplexCategory.δ j ≫ b)) = 0 := by
  simp_rw [smul_add, Finset.sum_add_distrib, c₁.cocycle b, c₂.cocycle b, add_zero]

private def emSimplexAdd {G : Type} [AddCommGroup G] {n q : ℕ}
    (c₁ c₂ : EMSimplex G n q) : EMSimplex G n q where
  val a := c₁.val a + c₂.val a
  map_degen := emSimplexAdd_degen c₁ c₂
  cocycle := emSimplexAdd_cocycle c₁ c₂

private lemma emSimplexZero_cocycle {G : Type} [AddCommGroup G] {n q : ℕ}
    (_ : ⦋n + 1⦌ ⟶ ⦋q⦌) :
    ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (0 : G) = 0 := by
  simp

private def emSimplexZero {G : Type} [AddCommGroup G] {n q : ℕ} : EMSimplex G n q where
  val _ := 0
  map_degen _ _ := rfl
  cocycle := emSimplexZero_cocycle

private lemma emSimplexNeg_degen {G : Type} [AddCommGroup G] {n q : ℕ}
    (c : EMSimplex G n q) (a : ⦋n⦌ ⟶ ⦋q⦌)
    (ha : ∃ i j : Fin (n + 1), i < j ∧ a.toOrderHom i = a.toOrderHom j) :
    -c.val a = 0 := by
  rw [c.map_degen a ha, neg_zero]

private lemma emSimplexNeg_cocycle {G : Type} [AddCommGroup G] {n q : ℕ}
    (c : EMSimplex G n q) (b : ⦋n + 1⦌ ⟶ ⦋q⦌) :
    ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (-c.val (SimplexCategory.δ j ≫ b)) = 0 := by
  simp_rw [smul_neg, Finset.sum_neg_distrib, c.cocycle b, neg_zero]

private def emSimplexNeg {G : Type} [AddCommGroup G] {n q : ℕ}
    (c : EMSimplex G n q) : EMSimplex G n q where
  val a := -c.val a
  map_degen := emSimplexNeg_degen c
  cocycle := emSimplexNeg_cocycle c

private lemma emSimplexNsmul_degen {G : Type} [AddCommGroup G] {n q : ℕ}
    (m : ℕ) (c : EMSimplex G n q) (a : ⦋n⦌ ⟶ ⦋q⦌)
    (ha : ∃ i j : Fin (n + 1), i < j ∧ a.toOrderHom i = a.toOrderHom j) :
    m • c.val a = 0 := by
  rw [c.map_degen a ha, smul_zero]

private lemma emSimplexNsmul_cocycle {G : Type} [AddCommGroup G] {n q : ℕ}
    (m : ℕ) (c : EMSimplex G n q) (b : ⦋n + 1⦌ ⟶ ⦋q⦌) :
    ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (m • c.val (SimplexCategory.δ j ≫ b)) = 0 := by
  have h : ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (m • c.val (SimplexCategory.δ j ≫ b)) =
      m • ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • c.val (SimplexCategory.δ j ≫ b) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => smul_comm _ m _
  rw [h, c.cocycle b, smul_zero]

private def emSimplexNsmul {G : Type} [AddCommGroup G] {n q : ℕ}
    (m : ℕ) (c : EMSimplex G n q) : EMSimplex G n q where
  val a := m • c.val a
  map_degen := emSimplexNsmul_degen m c
  cocycle := emSimplexNsmul_cocycle m c

private lemma emSimplexZsmul_degen {G : Type} [AddCommGroup G] {n q : ℕ}
    (m : ℤ) (c : EMSimplex G n q) (a : ⦋n⦌ ⟶ ⦋q⦌)
    (ha : ∃ i j : Fin (n + 1), i < j ∧ a.toOrderHom i = a.toOrderHom j) :
    m • c.val a = 0 := by
  rw [c.map_degen a ha, smul_zero]

private lemma emSimplexZsmul_cocycle {G : Type} [AddCommGroup G] {n q : ℕ}
    (m : ℤ) (c : EMSimplex G n q) (b : ⦋n + 1⦌ ⟶ ⦋q⦌) :
    ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (m • c.val (SimplexCategory.δ j ≫ b)) = 0 := by
  have h : ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • (m • c.val (SimplexCategory.δ j ≫ b)) =
      m • ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) • c.val (SimplexCategory.δ j ≫ b) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => smul_comm _ m _
  rw [h, c.cocycle b, smul_zero]

private def emSimplexZsmul {G : Type} [AddCommGroup G] {n q : ℕ}
    (m : ℤ) (c : EMSimplex G n q) : EMSimplex G n q where
  val a := m • c.val a
  map_degen := emSimplexZsmul_degen m c
  cocycle := emSimplexZsmul_cocycle m c

private lemma emSimplexZsmul_succ {G : Type} [AddCommGroup G] {n q : ℕ}
    (m : ℕ) (c : EMSimplex G n q) :
    emSimplexZsmul (↑m.succ) c = emSimplexAdd (emSimplexZsmul (↑m) c) c := by
  apply emSimplex_ext; funext a
  change ((m + 1 : ℕ) : ℤ) • c.val a = (m : ℤ) • c.val a + c.val a
  rw [natCast_zsmul, natCast_zsmul, succ_nsmul]

private lemma emSimplexZsmul_neg {G : Type} [AddCommGroup G] {n q : ℕ}
    (m : ℕ) (c : EMSimplex G n q) :
    emSimplexZsmul (Int.negSucc m) c = emSimplexNeg (emSimplexZsmul (↑(m + 1)) c) := by
  apply emSimplex_ext; funext a
  change (Int.negSucc m) • c.val a = -(((m + 1 : ℕ) : ℤ) • c.val a)
  rw [natCast_zsmul, negSucc_zsmul]

private instance instAddCommGroupEMSimplex (G : Type) [AddCommGroup G] (n q : ℕ) :
    AddCommGroup (EMSimplex G n q) where
  add := emSimplexAdd
  zero := emSimplexZero
  neg := emSimplexNeg
  nsmul := emSimplexNsmul
  zsmul := emSimplexZsmul
  add_assoc _ _ _ := emSimplex_ext (funext fun _ => add_assoc _ _ _)
  zero_add _ := emSimplex_ext (funext fun _ => zero_add _)
  add_zero _ := emSimplex_ext (funext fun _ => add_zero _)
  neg_add_cancel _ := emSimplex_ext (funext fun _ => neg_add_cancel _)
  add_comm _ _ := emSimplex_ext (funext fun _ => add_comm _ _)
  nsmul_zero _ := emSimplex_ext (funext fun _ => zero_nsmul _)
  nsmul_succ _ _ := emSimplex_ext (funext fun _ => succ_nsmul _ _)
  zsmul_zero' _ := emSimplex_ext (funext fun _ => zero_zsmul _)
  zsmul_succ' := emSimplexZsmul_succ
  zsmul_neg' := emSimplexZsmul_neg

private def pullbackAddHom {G : Type} [AddCommGroup G] {n p q : ℕ} (θ : ⦋p⦌ ⟶ ⦋q⦌) :
    EMSimplex G n q →+ EMSimplex G n p where
  toFun := EMSimplex.pullback θ
  map_zero' := emSimplex_ext rfl
  map_add' _ _ := emSimplex_ext rfl

private lemma emSimplex_zero_eq_zero {G : Type} [AddCommGroup G] {n : ℕ} (hn : 1 ≤ n)
    (c : EMSimplex G n 0) : c = 0 := by
  apply emSimplex_ext
  funext a
  apply c.map_degen a
  let i0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
  let i1 : Fin (n + 1) := ⟨1, Nat.succ_lt_succ hn⟩
  refine ⟨i0, i1, by simp [i0, i1, Fin.lt_def], ?_⟩
  apply Fin.ext
  have h1 : (a.toOrderHom i0).val < 1 := (a.toOrderHom i0).isLt
  have h2 : (a.toOrderHom i1).val < 1 := (a.toOrderHom i1).isLt
  omega

private lemma finite_emSimplex (A : Type) [AddCommGroup A] [Finite A] (n q : ℕ) :
    Finite (EMSimplex A n q) := by
  have hhom : Finite (⦋n⦌ ⟶ ⦋q⦌) :=
    Finite.of_injective (fun f : ⦋n⦌ ⟶ ⦋q⦌ => (f.toOrderHom : Fin (n + 1) → Fin (q + 1)))
      fun f g h => by apply SimplexCategory.Hom.ext; ext i; exact congrArg Fin.val (congrFun h i)
  exact Finite.of_injective EMSimplex.val fun _ _ h => emSimplex_ext h

private instance instFiniteEMSimplex (A : Type) [AddCommGroup A] [Finite A] (n q : ℕ) :
    Finite (EMSimplex A n q) :=
  finite_emSimplex A n q

private lemma avg_coset_transfer {H₁ H₂ K₁ K₂ V : Type}
    [AddCommGroup H₁] [Fintype H₁] [DecidableEq H₁]
    [AddCommGroup H₂] [Fintype H₂] [DecidableEq H₂]
    [AddCommGroup K₁] [DecidableEq K₁]
    [AddCommGroup K₂] [DecidableEq K₂]
    [AddCommGroup V] [Module ℚ V]
    (φ : H₁ →+ H₂) (ψ₁ : H₁ →+ K₁) (ψ₂ : H₂ →+ K₂) (θ : K₁ →+ K₂)
    (hcomm : ∀ e, ψ₂ (φ e) = θ (ψ₁ e))
    (c : K₁)
    (hsurj : ∀ e' : H₂, ψ₂ e' = θ c → ∃ e : H₁, ψ₁ e = c ∧ φ e = e')
    (f : H₂ → V) :
    ((Finset.univ.filter (fun e : H₁ => ψ₁ e = c)).card : ℚ)⁻¹ •
      (∑ e ∈ Finset.univ.filter (fun e : H₁ => ψ₁ e = c), f (φ e)) =
    ((Finset.univ.filter (fun e' : H₂ => ψ₂ e' = θ c)).card : ℚ)⁻¹ •
      (∑ e' ∈ Finset.univ.filter (fun e' : H₂ => ψ₂ e' = θ c), f e') := by
  set S₁ := Finset.univ.filter (fun e : H₁ => ψ₁ e = c)
  set S₂ := Finset.univ.filter (fun e' : H₂ => ψ₂ e' = θ c)
  set K := Finset.univ.filter (fun u : H₁ => ψ₁ u = 0 ∧ φ u = 0)
  have hmaps : ∀ e ∈ S₁, φ e ∈ S₂ := by
    intro e he
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    rw [hcomm e, he]
  have hfiber : ∀ e' ∈ S₂, (S₁.filter (fun e => φ e = e')).card = K.card := by
    intro e' he'
    simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at he'
    obtain ⟨e₀, he₀ψ, he₀φ⟩ := hsurj e' he'
    refine Finset.card_bij (fun e _ => e - e₀) ?_ ?_ ?_
    · intro e he
      simp only [S₁, K, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact ⟨by rw [map_sub, he.1, he₀ψ, sub_self], by rw [map_sub, he.2, he₀φ, sub_self]⟩
    · intro a _ b _ hab
      exact sub_left_inj.mp hab
    · intro u hu
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨e₀ + u, ?_, by abel⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨by rw [map_add, he₀ψ, hu.1, add_zero], by rw [map_add, he₀φ, hu.2, add_zero]⟩
  have hsum : ∑ e ∈ S₁, f (φ e) = (K.card : ℚ) • ∑ e' ∈ S₂, f e' := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun e => f (φ e))]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun e' he' => ?_
    have hconst : ∑ e ∈ S₁.filter (fun e => φ e = e'), f (φ e) =
        ∑ _e ∈ S₁.filter (fun e => φ e = e'), f e' :=
      Finset.sum_congr rfl fun e he => by
        rw [(Finset.mem_filter.mp he).2]
    rw [hconst, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, hfiber e' he']
  have hcard : S₁.card = S₂.card * K.card := by
    have h1 := Finset.sum_fiberwise_of_maps_to (g := φ) hmaps (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h1
    rw [← h1]
    have h2 : ∑ e' ∈ S₂, (S₁.filter (fun e => φ e = e')).card = ∑ _e' ∈ S₂, K.card :=
      Finset.sum_congr rfl hfiber
    rw [h2, Finset.sum_const, smul_eq_mul]
  have hKpos : (K.card : ℚ) ≠ 0 := by
    have h0 : (0 : H₁) ∈ K := by simp [K]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨0, h0⟩).ne'
  rw [hsum, hcard, Nat.cast_mul, mul_inv, smul_smul, mul_assoc, inv_mul_cancel₀ hKpos, mul_one]

private lemma δ_comp_σ_min (q : ℕ) (i : Fin (q + 2)) :
    SimplexCategory.δ i.succ ≫ SimplexCategory.σ ⟨min (i.val + 1) (q + 1), by omega⟩ =
      𝟙 ⦋q + 1⦌ := by
  by_cases hi : i.val + 1 ≤ q + 1
  · have hmin : (⟨min (i.val + 1) (q + 1), by omega⟩ : Fin (q + 2)) =
        ⟨i.val + 1, by omega⟩ := by
      apply Fin.ext; simp [Nat.min_eq_left hi]
    rw [hmin]
    have hcast : (i.succ : Fin (q + 3)) = (⟨i.val + 1, by omega⟩ : Fin (q + 2)).castSucc := by
      apply Fin.ext; rfl
    rw [hcast]
    exact SimplexCategory.δ_comp_σ_self
  · have hi' : i.val = q + 1 := by have := i.isLt; omega
    have hmin : (⟨min (i.val + 1) (q + 1), by omega⟩ : Fin (q + 2)) = Fin.last (q + 1) := by
      apply Fin.ext; simp [Fin.val_last]; omega
    have his : (i.succ : Fin (q + 3)) = (Fin.last (q + 1)).succ := by
      apply Fin.ext; simp [Fin.val_last, hi']
    rw [hmin, his]
    exact SimplexCategory.δ_comp_σ_succ

private lemma δ0_comp_σ_pos {q : ℕ} (r : Fin (q + 2)) (hr : 1 ≤ r.val) :
    SimplexCategory.δ 0 ≫ SimplexCategory.σ r =
      SimplexCategory.σ ⟨r.val - 1, by omega⟩ ≫ SimplexCategory.δ 0 := by
  have hle : (0 : Fin (q + 2)) ≤ ⟨r.val - 1, by omega⟩ := Fin.zero_le _
  have hr' : (⟨r.val - 1, by omega⟩ : Fin (q + 1)).succ = r := by
    apply Fin.ext; simp; omega
  have h := SimplexCategory.δ_comp_σ_of_le (i := (0 : Fin (q + 2)))
    (j := ⟨r.val - 1, by omega⟩) hle
  rw [hr'] at h
  exact h

private lemma δ0_comp_σ0 (q : ℕ) :
    SimplexCategory.δ (0 : Fin (q + 2)) ≫ SimplexCategory.σ (0 : Fin (q + 1)) = 𝟙 ⦋q⦌ :=
  SimplexCategory.δ_comp_σ_self (i := (0 : Fin (q + 1)))

private lemma em_face_surj_on_fiber (A : Type) [AddCommGroup A] (n q : ℕ) (i : Fin (q + 2))
    (c e' : EMSimplex A n (q + 1))
    (he' : EMSimplex.pullback (SimplexCategory.δ 0) e' =
      EMSimplex.pullback (SimplexCategory.δ i) c) :
    ∃ e : EMSimplex A n (q + 2),
      EMSimplex.pullback (SimplexCategory.δ 0) e = c ∧
      EMSimplex.pullback (SimplexCategory.δ i.succ) e = e' := by
  let e₀ : EMSimplex A n (q + 2) := EMSimplex.pullback (SimplexCategory.σ 0) c
  have he₀ : EMSimplex.pullback (SimplexCategory.δ 0) e₀ = c := by
    apply emSimplex_ext; funext a
    change c.val ((a ≫ SimplexCategory.δ 0) ≫ SimplexCategory.σ 0) = c.val a
    rw [Category.assoc, δ0_comp_σ0 (q + 1), Category.comp_id]
  let r : Fin (q + 2) := ⟨min (i.val + 1) (q + 1), by omega⟩
  have hr : 1 ≤ r.val := by dsimp [r]; omega
  let diff : EMSimplex A n (q + 1) :=
    e' - EMSimplex.pullback (SimplexCategory.δ i.succ) e₀
  have hdiff : EMSimplex.pullback (SimplexCategory.δ 0) diff = 0 := by
    change pullbackAddHom (SimplexCategory.δ 0)
      (e' - pullbackAddHom (SimplexCategory.δ i.succ) e₀) = 0
    rw [map_sub]
    have hcomm : pullbackAddHom (SimplexCategory.δ 0)
        (pullbackAddHom (SimplexCategory.δ i.succ) e₀) =
        pullbackAddHom (SimplexCategory.δ i) (pullbackAddHom (SimplexCategory.δ 0) e₀) := by
      apply emSimplex_ext; funext a
      change e₀.val ((a ≫ SimplexCategory.δ 0) ≫ SimplexCategory.δ i.succ) =
        e₀.val ((a ≫ SimplexCategory.δ i) ≫ SimplexCategory.δ 0)
      have h0i : (0 : Fin (q + 2)) ≤ i := Fin.zero_le i
      have hδ : SimplexCategory.δ (0 : Fin (q + 2)) ≫ SimplexCategory.δ i.succ =
          SimplexCategory.δ i ≫ SimplexCategory.δ (0 : Fin (q + 2)).castSucc :=
        SimplexCategory.δ_comp_δ h0i
      rw [Category.assoc, Category.assoc, hδ]
      rfl
    rw [hcomm]
    change EMSimplex.pullback (SimplexCategory.δ 0) e' -
      EMSimplex.pullback (SimplexCategory.δ i)
        (EMSimplex.pullback (SimplexCategory.δ 0) e₀) = 0
    rw [he₀, he', sub_self]
  refine ⟨e₀ + EMSimplex.pullback (SimplexCategory.σ r) diff, ?_, ?_⟩
  · change pullbackAddHom (SimplexCategory.δ 0)
      (e₀ + EMSimplex.pullback (SimplexCategory.σ r) diff) = c
    rw [map_add]
    have h0 : pullbackAddHom (SimplexCategory.δ 0)
        (EMSimplex.pullback (SimplexCategory.σ r) diff) = 0 := by
      have hcomm : pullbackAddHom (SimplexCategory.δ 0)
          (EMSimplex.pullback (SimplexCategory.σ r) diff) =
          EMSimplex.pullback (SimplexCategory.σ ⟨r.val - 1, by omega⟩)
            (EMSimplex.pullback (SimplexCategory.δ 0) diff) := by
        apply emSimplex_ext; funext a
        change diff.val ((a ≫ SimplexCategory.δ 0) ≫ SimplexCategory.σ r) =
          diff.val ((a ≫ SimplexCategory.σ ⟨r.val - 1, by omega⟩) ≫ SimplexCategory.δ 0)
        rw [Category.assoc, Category.assoc, δ0_comp_σ_pos r hr]
      rw [hcomm, hdiff]
      exact (pullbackAddHom _).map_zero
    rw [h0, add_zero]
    exact he₀
  · change pullbackAddHom (SimplexCategory.δ i.succ)
      (e₀ + EMSimplex.pullback (SimplexCategory.σ r) diff) = e'
    rw [map_add]
    have hsec : pullbackAddHom (SimplexCategory.δ i.succ)
        (EMSimplex.pullback (SimplexCategory.σ r) diff) = diff := by
      apply emSimplex_ext; funext a
      change diff.val ((a ≫ SimplexCategory.δ i.succ) ≫ SimplexCategory.σ r) = diff.val a
      rw [Category.assoc, δ_comp_σ_min q i, Category.comp_id]
    rw [hsec]
    dsimp [diff]
    exact add_sub_cancel _ _

private lemma em_d0_surj (A : Type) [AddCommGroup A] (n q : ℕ) (c : EMSimplex A n q) :
    ∃ e : EMSimplex A n (q + 1), EMSimplex.pullback (SimplexCategory.δ 0) e = c := by
  refine ⟨EMSimplex.pullback (SimplexCategory.σ 0) c, ?_⟩
  apply emSimplex_ext; funext a
  change c.val ((a ≫ SimplexCategory.δ 0) ≫ SimplexCategory.σ 0) = c.val a
  rw [Category.assoc, δ0_comp_σ0 q, Category.comp_id]

private instance instFiniteEMSimplexObj (A : Type) [AddCommGroup A] [Finite A] (n q : ℕ) :
    Finite ((eilenbergMacLane A n) _⦋q⦌) :=
  finite_emSimplex A n q

private noncomputable def avgHomotopy (A : Type) [AddCommGroup A] [Finite A] (n q : ℕ) :
    ((eilenbergMacLane A n) _⦋q⦌ →₀ ℚ) →ₗ[ℚ] ((eilenbergMacLane A n) _⦋q + 1⦌ →₀ ℚ) :=
  open Classical in
  letI : Fintype ((eilenbergMacLane A n) _⦋q + 1⦌) := Fintype.ofFinite _
  Finsupp.lsum ℚ fun c =>
    let S := Finset.univ.filter
      (fun e : (eilenbergMacLane A n) _⦋q + 1⦌ => (eilenbergMacLane A n).δ 0 e = c)
    LinearMap.smulRight (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
      ((S.card : ℚ)⁻¹ • ∑ e ∈ S, Finsupp.single e (1 : ℚ))

private lemma avgHomotopy_single (A : Type) [AddCommGroup A] [Finite A] (n q : ℕ)
    [ft : Fintype ((eilenbergMacLane A n) _⦋q + 1⦌)]
    [deq : DecidableEq ((eilenbergMacLane A n) _⦋q⦌)]
    (c : (eilenbergMacLane A n) _⦋q⦌) :
    avgHomotopy A n q (Finsupp.single c (1 : ℚ)) =
      ((Finset.univ.filter
        (fun e : (eilenbergMacLane A n) _⦋q + 1⦌ => (eilenbergMacLane A n).δ 0 e = c)).card :
        ℚ)⁻¹ •
        ∑ e ∈ Finset.univ.filter
          (fun e : (eilenbergMacLane A n) _⦋q + 1⦌ => (eilenbergMacLane A n).δ 0 e = c),
          Finsupp.single e (1 : ℚ) := by
  unfold avgHomotopy
  dsimp only
  simp only [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  have hS :
      @Finset.filter ((eilenbergMacLane A n) _⦋q + 1⦌)
        (fun e => (eilenbergMacLane A n).δ 0 e = c)
        (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite _)) =
      @Finset.filter ((eilenbergMacLane A n) _⦋q + 1⦌)
        (fun e => (eilenbergMacLane A n).δ 0 e = c)
        (fun e => deq _ c) (@Finset.univ _ ft) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hS]

private lemma avgHomotopy_contract (A : Type) [AddCommGroup A] [Finite A] {n : ℕ}
    (q : ℕ) (z : (eilenbergMacLane A n) _⦋q + 1⦌ →₀ ℚ) :
    simplicialDiff ℚ (eilenbergMacLane A n) (q + 1) (avgHomotopy A n (q + 1) z) +
      avgHomotopy A n q (simplicialDiff ℚ (eilenbergMacLane A n) q z) = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y ihx ihy =>
    simp only [map_add]
    calc
      _ = (simplicialDiff ℚ (eilenbergMacLane A n) (q + 1) (avgHomotopy A n (q + 1) x) +
            avgHomotopy A n q (simplicialDiff ℚ (eilenbergMacLane A n) q x)) +
          (simplicialDiff ℚ (eilenbergMacLane A n) (q + 1) (avgHomotopy A n (q + 1) y) +
            avgHomotopy A n q (simplicialDiff ℚ (eilenbergMacLane A n) q y)) := by abel
      _ = x + y := by rw [ihx, ihy]
  | single c r =>
    have hr : Finsupp.single c r = r • Finsupp.single c (1 : ℚ) := by
      simp [Finsupp.smul_single]
    rw [hr, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    classical
    let : Fintype ((eilenbergMacLane A n) _⦋q + 2⦌) := Fintype.ofFinite _
    let : Fintype ((eilenbergMacLane A n) _⦋q + 1⦌) := Fintype.ofFinite _
    let : Fintype (EMSimplex A n (q + 2)) := Fintype.ofFinite _
    let : Fintype (EMSimplex A n (q + 1)) := Fintype.ofFinite _
    set S₁ : Finset ((eilenbergMacLane A n) _⦋q + 2⦌) := Finset.univ.filter
      (fun e => (eilenbergMacLane A n).δ 0 e = c)
    rw [avgHomotopy_single A n (q + 1) c, map_smul, map_sum]
    simp_rw [simplicialDiff_single]
    rw [Finset.sum_comm, Finset.smul_sum, Fin.sum_univ_succ]
    have hi0 : (S₁.card : ℚ)⁻¹ • ∑ e ∈ S₁,
        ((-1 : ℚ) ^ ((0 : Fin (q + 3)) : ℕ)) •
          Finsupp.single ((eilenbergMacLane A n).δ 0 e) (1 : ℚ) =
        Finsupp.single c (1 : ℚ) := by
      have hne : S₁.Nonempty := by
        obtain ⟨e, he⟩ := em_d0_surj A n (q + 1) c
        let e' : (eilenbergMacLane A n) _⦋q + 2⦌ := e
        exact ⟨e', Finset.mem_filter.mpr ⟨Finset.mem_univ e', he⟩⟩
      have hcard : (S₁.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
      have hsum : ∑ e ∈ S₁, ((-1 : ℚ) ^ ((0 : Fin (q + 3)) : ℕ)) •
          Finsupp.single ((eilenbergMacLane A n).δ 0 e) (1 : ℚ) =
          ∑ _e ∈ S₁, Finsupp.single c (1 : ℚ) :=
        Finset.sum_congr rfl fun e he => by
          simp only [Fin.val_zero, pow_zero, one_smul]
          rw [(Finset.mem_filter.mp he).2]
      rw [hsum, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ hcard, one_smul]
    have hisucc :
        (∑ i : Fin (q + 2), (S₁.card : ℚ)⁻¹ • ∑ e ∈ S₁,
          ((-1 : ℚ) ^ (i.succ : ℕ)) •
            Finsupp.single ((eilenbergMacLane A n).δ i.succ e) (1 : ℚ)) =
        -(avgHomotopy A n q (simplicialDiff ℚ (eilenbergMacLane A n) q
          (Finsupp.single c (1 : ℚ)))) := by
      rw [simplicialDiff_single, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← Finset.smul_sum, smul_comm, ← neg_smul]
      have hsign : (-1 : ℚ) ^ (i.succ : ℕ) = -((-1 : ℚ) ^ (i : ℕ)) := by
        simp [pow_succ]
      rw [hsign]
      congr 1
      have htr := avg_coset_transfer
        (pullbackAddHom (SimplexCategory.δ i.succ) : EMSimplex A n (q + 2) →+ EMSimplex A n (q + 1))
        (pullbackAddHom (SimplexCategory.δ 0) : EMSimplex A n (q + 2) →+ EMSimplex A n (q + 1))
        (pullbackAddHom (SimplexCategory.δ 0) : EMSimplex A n (q + 1) →+ EMSimplex A n q)
        (pullbackAddHom (SimplexCategory.δ i) : EMSimplex A n (q + 1) →+ EMSimplex A n q)
        (fun e => by
          apply emSimplex_ext; funext a
          change e.val ((a ≫ SimplexCategory.δ 0) ≫ SimplexCategory.δ i.succ) =
            e.val ((a ≫ SimplexCategory.δ i) ≫ SimplexCategory.δ 0)
          have hδ : SimplexCategory.δ (0 : Fin (q + 2)) ≫ SimplexCategory.δ i.succ =
              SimplexCategory.δ i ≫ SimplexCategory.δ (0 : Fin (q + 2)).castSucc :=
            SimplexCategory.δ_comp_δ (Fin.zero_le i)
          rw [Category.assoc, Category.assoc, hδ]; rfl)
        c
        (fun e' he' => em_face_surj_on_fiber A n q i c e' he')
        (fun e' => Finsupp.single (e' : (eilenbergMacLane A n) _⦋q + 1⦌) (1 : ℚ))
      rw [avgHomotopy_single A n q]
      exact htr
    rw [← simplicialDiff_single, hi0, hisucc, add_assoc, neg_add_cancel, add_zero]

private lemma toTerminal_chains_isQuasiIso (A : Type) [AddCommGroup A] [Finite A]
    {n : ℕ} (hn : 1 ≤ n) :
    IsQuasiIso (toTerminal (chainsCoalg ℚ (eilenbergMacLane A n) (0 : EMSimplex A n 0)
      (emSimplex_zero_eq_zero hn))) := by
  set C := chainsCoalg ℚ (eilenbergMacLane A n) (0 : EMSimplex A n 0)
    (emSimplex_zero_eq_zero hn)
  intro k
  cases k with
  | zero =>
    constructor
    · intro x y hxy
      induction x using Submodule.Quotient.induction_on with
      | H xc =>
        induction y using Submodule.Quotient.induction_on with
        | H yc =>
          have heq : (C.counit xc.1 : ℚ) = (C.counit yc.1 : ℚ) := by
            have hq : Submodule.Quotient.mk (mapCycles (toTerminal C) 0 xc) =
                Submodule.Quotient.mk (mapCycles (toTerminal C) 0 yc) := hxy
            rw [Submodule.Quotient.eq] at hq
            rcases hq with ⟨b, hb⟩
            have hb0 : (terminalCoalg ℚ).d 0 b = 0 := rfl
            rw [hb0] at hb
            have hsub : (C.counit xc.1 : ℚ) - (C.counit yc.1 : ℚ) = 0 := hb.symm
            exact sub_eq_zero.mp hsub
          let x0 : (eilenbergMacLane A n) _⦋0⦌ →₀ ℚ := xc.1
          let y0 : (eilenbergMacLane A n) _⦋0⦌ →₀ ℚ := yc.1
          let pt0 : (eilenbergMacLane A n) _⦋0⦌ := (0 : EMSimplex A n 0)
          have hx1 : x0 = y0 := by
            ext σ
            have hσ : σ = pt0 := emSimplex_zero_eq_zero hn σ
            subst hσ
            have hcx : simplicialCounit ℚ (eilenbergMacLane A n) x0 = x0 pt0 := by
              have hx : x0 = x0 pt0 • Finsupp.single pt0 (1 : ℚ) := by
                ext τ
                have hτ : τ = pt0 := emSimplex_zero_eq_zero hn τ
                rw [hτ, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
              conv_lhs => rw [hx]
              rw [map_smul, simplicialCounit_single, smul_eq_mul, mul_one]
            have hcy : simplicialCounit ℚ (eilenbergMacLane A n) y0 = y0 pt0 := by
              have hy : y0 = y0 pt0 • Finsupp.single pt0 (1 : ℚ) := by
                ext τ
                have hτ : τ = pt0 := emSimplex_zero_eq_zero hn τ
                rw [hτ, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
              conv_lhs => rw [hy]
              rw [map_smul, simplicialCounit_single, smul_eq_mul, mul_one]
            rw [← hcx, ← hcy]
            exact heq
          exact congrArg Submodule.Quotient.mk (Subtype.ext hx1)
    · intro y
      induction y using Submodule.Quotient.induction_on with
      | H yc =>
        let r : ℚ := yc.1
        let pt0 : (eilenbergMacLane A n) _⦋0⦌ := (0 : EMSimplex A n 0)
        refine ⟨Submodule.Quotient.mk
          ⟨(r • Finsupp.single pt0 (1 : ℚ) : (eilenbergMacLane A n) _⦋0⦌ →₀ ℚ), trivial⟩,
          ?_⟩
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        change simplicialCounit ℚ (eilenbergMacLane A n)
          (r • Finsupp.single pt0 (1 : ℚ)) = r
        rw [map_smul, simplicialCounit_single, smul_eq_mul, mul_one]
  | succ k =>
    have hsubC : Subsingleton (Homology C (k + 1)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with
      | H xc =>
        induction y using Submodule.Quotient.induction_on with
        | H yc =>
          rw [Submodule.Quotient.eq]
          change (xc - yc).1 ∈ LinearMap.range (C.d (k + 1))
          let dxy : (eilenbergMacLane A n) _⦋k + 1⦌ →₀ ℚ := (xc - yc).1
          have hdz : simplicialDiff ℚ (eilenbergMacLane A n) k dxy = 0 := (xc - yc).2
          have hct := avgHomotopy_contract A k dxy
          rw [hdz, map_zero, add_zero] at hct
          exact ⟨avgHomotopy A n (k + 1) dxy, hct⟩
    have hsubT : Subsingleton (Homology (terminalCoalg ℚ) (k + 1)) := by
      refine ⟨fun x y => ?_⟩
      induction x using Submodule.Quotient.induction_on with
      | H xc =>
        induction y using Submodule.Quotient.induction_on with
        | H yc =>
          apply congrArg Submodule.Quotient.mk
          apply Subtype.ext
          exact PUnit.ext _ _
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun y => ⟨0, Subsingleton.elim _ y⟩⟩

/-! ### Section 4: Nonvanishing of `H_2(C_*(K(ℤ₂, 2); ℚ))` -/

private abbrev zmod2TowerObj (k : ℕ) : Type := ZMod (2 ^ (k + 1))

private lemma neZero_two_pow (k : ℕ) : NeZero (2 ^ (k + 1)) :=
  ⟨pow_ne_zero _ (by norm_num)⟩

private instance instFiniteZMod2Tower (k : ℕ) : Finite (zmod2TowerObj k) :=
  have := neZero_two_pow k
  inferInstanceAs (Finite (ZMod (2 ^ (k + 1))))

private def zmod2TowerTrans (k : ℕ) : zmod2TowerObj (k + 1) →+ zmod2TowerObj k :=
  (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 1))) (ZMod (2 ^ (k + 1)))).toAddMonoidHom

private def g0Z2 : InvLimit zmod2TowerObj zmod2TowerTrans :=
  ⟨fun _ => (1 : ZMod _), fun k =>
    map_one (ZMod.castHom (pow_dvd_pow 2 (Nat.le_succ (k + 1))) (ZMod (2 ^ (k + 1))))⟩

private lemma g0Z2_nsmul_ne_zero {N : ℕ} (hN : 0 < N) : N • g0Z2 ≠ 0 := by
  intro h
  have hk : ((N • g0Z2).1 N : ZMod (2 ^ (N + 1))) = 0 :=
    congrArg (fun s : InvLimit zmod2TowerObj zmod2TowerTrans => s.1 N) h
  have hcast : ((N • g0Z2).1 N : ZMod (2 ^ (N + 1))) = (N : ZMod (2 ^ (N + 1))) := by
    change N • (1 : ZMod (2 ^ (N + 1))) = (N : ZMod (2 ^ (N + 1)))
    simp
  rw [hcast, ZMod.natCast_eq_zero_iff] at hk
  have hlt : N < 2 ^ (N + 1) := lt_trans (Nat.lt_succ_self N) (Nat.lt_two_pow_self)
  exact (Nat.not_dvd_of_pos_of_lt hN hlt) hk

private lemma simplex_cocycle_single {G : Type} [AddCommGroup G] (n : ℕ) (g : G)
    (b : ⦋n + 1⦌ ⟶ ⦋n⦌) :
    ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
      (if SimplexCategory.δ j ≫ b = 𝟙 ⦋n⦌ then g else 0) = 0 := by
  let bf : Fin (n + 2) →o Fin (n + 1) := b.toOrderHom
  by_cases hex : ∃ j₀ : Fin (n + 2), SimplexCategory.δ j₀ ≫ b = 𝟙 ⦋n⦌
  · obtain ⟨j₀, hj₀⟩ := hex
    have hb_apply : ∀ m : Fin (n + 1), bf (j₀.succAbove m) = m := fun m =>
      congrArg (fun f : ⦋n⦌ ⟶ ⦋n⦌ => f.toOrderHom m) hj₀
    let r : Fin (n + 1) := bf j₀
    have hrlt : r.val < n + 1 := r.isLt
    have hj0lt : j₀.val < n + 2 := j₀.isLt
    have hj₀_cases : j₀ = r.castSucc ∨ j₀ = r.succ := by
      by_cases hlt : j₀.val < r.val
      · have h1 : j₀.succAbove ⟨j₀.val, by omega⟩ = ⟨j₀.val + 1, by omega⟩ := by
          apply Fin.ext
          simp only [Fin.succAbove, Fin.lt_def, Fin.castSucc_mk, Fin.succ_mk]
          split_ifs <;> simp_all
        have h2 : bf ⟨j₀.val + 1, by omega⟩ = ⟨j₀.val, by omega⟩ := by
          rw [← h1]; exact hb_apply ⟨j₀.val, by omega⟩
        have hmono : bf j₀ ≤ bf ⟨j₀.val + 1, by omega⟩ :=
          bf.monotone (by simp only [Fin.le_def]; omega)
        rw [h2] at hmono
        change r.val ≤ j₀.val at hmono
        omega
      · by_cases hgt : r.val + 1 < j₀.val
        · have h1 : j₀.succAbove ⟨j₀.val - 1, by omega⟩ = ⟨j₀.val - 1, by omega⟩ := by
            rw [Fin.succAbove_of_castSucc_lt _ _
              (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
            rfl
          have h2 : bf ⟨j₀.val - 1, by omega⟩ = ⟨j₀.val - 1, by omega⟩ := by
            rw [← h1]; exact hb_apply ⟨j₀.val - 1, by omega⟩
          have hmono : bf ⟨j₀.val - 1, by omega⟩ ≤ bf j₀ :=
            bf.monotone (by simp only [Fin.le_def]; omega)
          rw [h2] at hmono
          change j₀.val - 1 ≤ r.val at hmono
          omega
        · by_cases heq : j₀.val = r.val
          · left; exact Fin.ext heq
          · right; exact Fin.ext (by simp only [Fin.val_succ]; omega)
    have hpair : bf r.castSucc = r ∧ bf r.succ = r := by
      rcases hj₀_cases with hj0' | hj0'
      · refine ⟨by rw [← hj0'], ?_⟩
        have h1 : j₀.succAbove r = r.succ := by
          rw [hj0']
          apply Fin.ext
          simp only [Fin.succAbove, Fin.lt_def]
          split_ifs <;> simp_all
        rw [← h1]; exact hb_apply r
      · refine ⟨?_, by rw [← hj0']⟩
        have h1 : j₀.succAbove r = r.castSucc := by
          rw [hj0']
          apply Fin.ext
          simp only [Fin.succAbove, Fin.lt_def]
          split_ifs <;> simp_all
        rw [← h1]; exact hb_apply r
    have hiff : ∀ j : Fin (n + 2),
        SimplexCategory.δ j ≫ b = 𝟙 ⦋n⦌ ↔ j = r.castSucc ∨ j = r.succ := by
      intro j
      have hjlt : j.val < n + 2 := j.isLt
      constructor
      · intro hj
        have hbj : ∀ m : Fin (n + 1), bf (j.succAbove m) = m := fun m =>
          congrArg (fun f : ⦋n⦌ ⟶ ⦋n⦌ => f.toOrderHom m) hj
        by_contra hne
        push Not at hne
        have hneq1 : j.val ≠ r.val := fun h => hne.1 (Fin.ext h)
        have hneq2 : j.val ≠ r.val + 1 := fun h => hne.2 (Fin.ext h)
        by_cases hlt : j.val < r.val
        · have h2 : j.succAbove ⟨r.val - 1, by omega⟩ = r.castSucc := by
            apply Fin.ext
            simp only [Fin.succAbove, Fin.lt_def, Fin.castSucc_mk, Fin.succ_mk]
            split_ifs <;> simp_all <;> omega
          have h3 := hbj ⟨r.val - 1, by omega⟩
          rw [h2, hpair.1] at h3
          have h4 := congrArg Fin.val h3
          simp at h4
          omega
        · have h2 : j.succAbove ⟨r.val + 1, by omega⟩ = r.succ := by
            rw [Fin.succAbove_of_castSucc_lt _ _
              (by simp only [Fin.lt_def, Fin.val_castSucc]; omega)]
            apply Fin.ext; rfl
          have h3 := hbj ⟨r.val + 1, by omega⟩
          rw [h2, hpair.2] at h3
          have h4 := congrArg Fin.val h3
          simp at h4
      · intro hj
        apply SimplexCategory.Hom.ext
        apply OrderHom.ext
        funext m
        have hmlt : m.val < n + 1 := m.isLt
        change bf (j.succAbove m) = m
        rcases hj with rfl | rfl
        · rcases hj₀_cases with hj0' | hj0'
          · rw [← hj0']; exact hb_apply m
          · by_cases hm : m = r
            · subst hm
              have h1 : r.castSucc.succAbove r = r.succ := by
                apply Fin.ext
                simp only [Fin.succAbove, Fin.lt_def]
                split_ifs <;> simp_all
              rw [h1, hpair.2]
            · have h1 : r.castSucc.succAbove m = j₀.succAbove m := by
                rw [hj0']
                apply Fin.ext
                simp only [Fin.succAbove, Fin.lt_def]
                have hmv : m.val ≠ r.val := fun h => hm (Fin.ext h)
                split_ifs <;> simp_all <;> omega
              rw [h1]; exact hb_apply m
        · rcases hj₀_cases with hj0' | hj0'
          · by_cases hm : m = r
            · subst hm
              have h1 : r.succ.succAbove r = r.castSucc := by
                apply Fin.ext
                simp only [Fin.succAbove, Fin.lt_def]
                split_ifs <;> simp_all
              rw [h1, hpair.1]
            · have h1 : r.succ.succAbove m = j₀.succAbove m := by
                rw [hj0']
                apply Fin.ext
                simp only [Fin.succAbove, Fin.lt_def]
                have hmv : m.val ≠ r.val := fun h => hm (Fin.ext h)
                split_ifs <;> simp_all <;> omega
              rw [h1]; exact hb_apply m
          · rw [← hj0']; exact hb_apply m
    have hsum :
        (∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          (if SimplexCategory.δ j ≫ b = 𝟙 ⦋n⦌ then g else 0)) =
        ∑ j ∈ ({r.castSucc, r.succ} : Finset (Fin (n + 2))),
          ((-1 : ℤ) ^ (j : ℕ)) • g := by
      rw [← Finset.sum_subset (Finset.subset_univ {r.castSucc, r.succ})]
      · refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [if_pos ((hiff j).mpr hj)]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [if_neg (mt (hiff j).mp hj), smul_zero]
    rw [hsum, Finset.sum_pair (by intro heq; have := congrArg Fin.val heq; simp at this)]
    simp [pow_succ, neg_smul]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg (fun h => hex ⟨j, h⟩), smul_zero]

private lemma simplexOfElem_degen {G : Type} [AddCommGroup G] (n : ℕ) (g : G)
    (a : ⦋n⦌ ⟶ ⦋n⦌) (h : ∃ i j : Fin (n + 1), i < j ∧ a.toOrderHom i = a.toOrderHom j) :
    (if a = 𝟙 ⦋n⦌ then g else 0) = 0 := by
  rcases h with ⟨i, j, hij, heq⟩
  have hne : a ≠ 𝟙 ⦋n⦌ := by
    intro ha
    subst ha
    exact hij.ne heq
  exact if_neg hne

private noncomputable def simplexOfElem {G : Type} [AddCommGroup G] (n : ℕ) (g : G) :
    EMSimplex G n n where
  val a := if a = 𝟙 ⦋n⦌ then g else 0
  map_degen := simplexOfElem_degen n g
  cocycle := simplex_cocycle_single n g

private lemma emSimplex_subsingleton_lt {G : Type} [AddCommGroup G] {n q : ℕ} (hq : q < n)
    (c : EMSimplex G n q) : c = 0 := by
  apply emSimplex_ext
  funext a
  apply c.map_degen a
  have hnotinj : ¬ Function.Injective a.toOrderHom := fun hinj => by
    have hcard := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fin, SimplexCategory.len_mk] at hcard
    omega
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, heq, hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i, j, hlt, heq⟩
  · exact ⟨j, i, hgt, heq.symm⟩

private lemma homology_em_z2_nontrivial :
    ∃ x : Homology
      (chainsCoalg ℚ (eilenbergMacLane (InvLimit zmod2TowerObj zmod2TowerTrans) 2)
        (0 : EMSimplex (InvLimit zmod2TowerObj zmod2TowerTrans) 2 0)
        (emSimplex_zero_eq_zero (by omega))) 2, x ≠ 0 := by
  let G := InvLimit zmod2TowerObj zmod2TowerTrans
  let C := chainsCoalg ℚ (eilenbergMacLane G 2) (0 : EMSimplex G 2 0)
    (emSimplex_zero_eq_zero (by omega))
  let s1 : (eilenbergMacLane G 2) _⦋2⦌ := simplexOfElem 2 g0Z2
  let s0 : (eilenbergMacLane G 2) _⦋2⦌ := (0 : EMSimplex G 2 2)
  let z : (eilenbergMacLane G 2) _⦋2⦌ →₀ ℚ :=
    Finsupp.single s1 (1 : ℚ) - Finsupp.single s0 (1 : ℚ)
  have hz_cycle : C.d 1 z = 0 := by
    change simplicialDiff ℚ (eilenbergMacLane G 2) 1
      (Finsupp.single s1 (1 : ℚ) - Finsupp.single s0 (1 : ℚ)) = 0
    rw [map_sub, simplicialDiff_single, simplicialDiff_single]
    have hsub : ∀ c : (eilenbergMacLane G 2) _⦋1⦌,
        c = (0 : EMSimplex G 2 1) := emSimplex_subsingleton_lt (q := 1) (by omega)
    simp_rw [hsub ((eilenbergMacLane G 2).δ _ _)]
    exact sub_self _
  refine ⟨Submodule.Quotient.mk ⟨z, hz_cycle⟩, ?_⟩
  intro hzero
  rw [Submodule.Quotient.mk_eq_zero] at hzero
  rcases hzero with ⟨w0, hw⟩
  let w : (eilenbergMacLane G 2) _⦋3⦌ →₀ ℚ := w0
  change simplicialDiff ℚ (eilenbergMacLane G 2) 2 w = z at hw
  classical
  let N : ℕ := ∏ x ∈ w.support, (w x).den
  have hNpos : 0 < N := Finset.prod_pos fun x _ => (w x).pos
  have hden : ∀ x : (eilenbergMacLane G 2) _⦋3⦌, ∃ m : ℤ, (m : ℚ) = (N : ℚ) * w x := by
    intro x
    by_cases hx : x ∈ w.support
    · have hdvd : (w x).den ∣ N := Finset.dvd_prod_of_mem _ hx
      rcases hdvd with ⟨k, hk⟩
      refine ⟨(k : ℤ) * (w x).num, ?_⟩
      have hden0 : ((w x).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (w x).pos.ne'
      calc
        (((k : ℤ) * (w x).num : ℤ) : ℚ) = (k : ℚ) * ((w x).num : ℚ) := by push_cast; rfl
        _ = ((w x).den : ℚ) * (k : ℚ) * (((w x).num : ℚ) / ((w x).den : ℚ)) := by
          field_simp [hden0]
        _ = (N : ℚ) * w x := by
          rw [hk, Nat.cast_mul, Rat.num_div_den]
    · have hw0 : w x = 0 := Finsupp.notMem_support_iff.mp hx
      exact ⟨0, by simp [hw0]⟩
  choose m hm using hden
  have hNw : ∀ c : (eilenbergMacLane G 2) _⦋2⦌,
      (N : ℚ) * z c = ∑ x ∈ w.support, ∑ j : Fin 4,
        ((m x * (-1 : ℤ) ^ (j : ℕ)) : ℚ) *
          (if (eilenbergMacLane G 2).δ j x = c then (1 : ℚ) else 0) := by
    intro c
    have hwc : z c = (simplicialDiff ℚ (eilenbergMacLane G 2) 2 w) c := congrArg (· c) hw.symm
    rw [hwc]
    have hsumw : w = ∑ x ∈ w.support, w x • Finsupp.single x (1 : ℚ) := by
      conv_lhs => rw [← Finsupp.sum_single w]
      rw [Finsupp.sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp [Finsupp.smul_single]
    conv_lhs => rw [hsumw, map_sum]
    simp_rw [map_smul, simplicialDiff_single]
    simp only [Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum, Finsupp.single_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, ← mul_assoc, ← hm x]
    push_cast
    ring
  let S : Finset ((eilenbergMacLane G 2) _⦋2⦌) :=
    {s1, s0} ∪
      w.support.biUnion (fun x => Finset.univ.image (fun j : Fin 4 => (eilenbergMacLane G 2).δ j x))
  let coeff (c : (eilenbergMacLane G 2) _⦋2⦌) : ℤ :=
    ∑ x ∈ w.support, ∑ j : Fin 4,
      (if (eilenbergMacLane G 2).δ j x = c then m x * (-1 : ℤ) ^ (j : ℕ) else 0)
  have hcoeff_eq : ∀ c : (eilenbergMacLane G 2) _⦋2⦌, (coeff c : ℚ) = (N : ℚ) * z c := by
    intro c
    rw [hNw c]
    simp only [coeff]
    push_cast
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hne_simp : s1 ≠ s0 := by
    intro h
    have hval : g0Z2 = 0 := by
      have hv := congrArg (fun c : EMSimplex G 2 2 => c.val (𝟙 ⦋2⦌)) h
      have hv0 : s0.val (𝟙 ⦋2⦌) = 0 := rfl
      rw [hv0] at hv
      simpa [s1, simplexOfElem] using hv
    exact g0Z2_nsmul_ne_zero (by omega : 0 < 1) (by simpa using hval)
  have hway1 : ∑ c ∈ S, coeff c • EMSimplex.val c (𝟙 ⦋2⦌) = (N : ℤ) • g0Z2 := by
    have hsub_mem : ({s1, s0} : Finset _) ⊆ S := Finset.subset_union_left
    rw [← Finset.sum_subset hsub_mem]
    · rw [Finset.sum_pair hne_simp]
      have hc1 : coeff s1 = (N : ℤ) := by
        apply Int.cast_injective (α := ℚ)
        rw [hcoeff_eq]
        simp [z, hne_simp.symm]
      have hv0 : EMSimplex.val s0 (𝟙 ⦋2⦌) = 0 := rfl
      have hv1 : EMSimplex.val s1 (𝟙 ⦋2⦌) = g0Z2 := by simp [s1, simplexOfElem]
      rw [hc1, hv1, hv0, smul_zero, add_zero]
    · intro c _ hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      have hzc : coeff c = 0 := by
        apply Int.cast_injective (α := ℚ)
        rw [hcoeff_eq]
        simp [z, Ne.symm hc.1, Ne.symm hc.2]
      rw [hzc, zero_smul]
  have hway2 : ∑ c ∈ S, coeff c • EMSimplex.val c (𝟙 ⦋2⦌) = 0 := by
    simp_rw [coeff, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.sum_comm]
    have hinner :
        (∑ j : Fin 4, ∑ c ∈ S,
          (if (eilenbergMacLane G 2).δ j x = c then m x * (-1 : ℤ) ^ (j : ℕ) else 0) •
            EMSimplex.val c (𝟙 ⦋2⦌)) =
        m x • ∑ j : Fin 4, ((-1 : ℤ) ^ (j : ℕ)) •
          EMSimplex.val x (SimplexCategory.δ j ≫ 𝟙 ⦋3⦌) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hmem : (eilenbergMacLane G 2).δ j x ∈ S := by
        apply Finset.mem_union_right
        exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩⟩
      have hsing :
          (∑ c ∈ S,
            (if (eilenbergMacLane G 2).δ j x = c then m x * (-1 : ℤ) ^ (j : ℕ) else 0) •
              EMSimplex.val c (𝟙 ⦋2⦌)) =
          (m x * (-1 : ℤ) ^ (j : ℕ)) • EMSimplex.val ((eilenbergMacLane G 2).δ j x) (𝟙 ⦋2⦌) := by
        rw [Finset.sum_eq_single ((eilenbergMacLane G 2).δ j x)]
        · rw [if_pos rfl]
        · intro c _ hne
          rw [if_neg (Ne.symm hne), zero_smul]
        · intro hnot
          exact absurd hmem hnot
      rw [hsing, mul_smul]
      congr 2
    rw [hinner, EMSimplex.cocycle x (𝟙 ⦋3⦌), smul_zero]
  have hNg0 : (N : ℤ) • g0Z2 = 0 := hway1.symm.trans hway2
  rw [natCast_zsmul] at hNg0
  exact g0Z2_nsmul_ne_zero hNpos hNg0

/-! ### Section 5: Model category tower of trivial fibrations & main disproof -/

private lemma tower_trivialFibrations_limit_weq
    {C : Type*} [Category* C] [ModelCategory C]
    (T : C) (hT : ∀ X : C, Nonempty (X ⟶ T) ∧ Subsingleton (X ⟶ T))
    (Y : Tower C) (H : C) (π : TowerCone H Y) (hlim : IsTowerLimit Y H π)
    (hp₀ : ∀ p₀ : Y.obj 0 ⟶ T, Fibration p₀ ∧ WeakEquivalence p₀)
    (hmap : ∀ k, Fibration (Y.map k) ∧ WeakEquivalence (Y.map k))
    (pH : H ⟶ T) :
    WeakEquivalence pH := by
  have hrlp : (cofibrations C).rlp pH := by
    intro A B i hi
    have : Cofibration i := (cofibration_iff i).mpr hi
    refine ⟨fun {u v} _ => ?_⟩
    have hstep0 : ∃ l₀ : B ⟶ Y.obj 0, i ≫ l₀ = u ≫ π.app 0 := by
      obtain ⟨p₀⟩ := (hT (Y.obj 0)).1
      have := (hp₀ p₀).1
      have := (hp₀ p₀).2
      have hsq : CommSq (u ≫ π.app 0) i p₀ v := ⟨(hT A).2.elim _ _⟩
      exact ⟨hsq.lift, hsq.fac_left⟩
    have hstep : ∀ (k : ℕ) (lk : B ⟶ Y.obj k), i ≫ lk = u ≫ π.app k →
        ∃ lk1 : B ⟶ Y.obj (k + 1), i ≫ lk1 = u ≫ π.app (k + 1) ∧ lk1 ≫ Y.map k = lk := by
      intro k lk hlk
      have := (hmap k).1
      have := (hmap k).2
      have hsq : CommSq (u ≫ π.app (k + 1)) i (Y.map k) lk :=
        ⟨by rw [hlk, Category.assoc, π.comm k]⟩
      exact ⟨hsq.lift, hsq.fac_left, hsq.fac_right⟩
    let build : ∀ k : ℕ, { lk : B ⟶ Y.obj k // i ≫ lk = u ≫ π.app k } :=
      Nat.rec
        ⟨Classical.choose hstep0, Classical.choose_spec hstep0⟩
        (fun k prev =>
          ⟨Classical.choose (hstep k prev.1 prev.2),
            (Classical.choose_spec (hstep k prev.1 prev.2)).1⟩)
    have hbuild_comm : ∀ k, (build (k + 1)).1 ≫ Y.map k = (build k).1 := fun k =>
      (Classical.choose_spec (hstep k (build k).1 (build k).2)).2
    let lCone : TowerCone B Y := ⟨fun k => (build k).1, hbuild_comm⟩
    obtain ⟨L, hL, _⟩ := hlim B lCone
    have hiL : i ≫ L = u := by
      have h1 : ∀ k, (i ≫ L) ≫ π.app k = (u ≫ π.app k) := fun k => by
        rw [Category.assoc, hL k]
        exact (build k).2
      have h2 : ∀ k, u ≫ π.app k = (u ≫ π.app k) := fun _ => rfl
      let uCone : TowerCone A Y := ⟨fun k => u ≫ π.app k, fun k => by
        rw [Category.assoc, π.comm k]⟩
      obtain ⟨_, _, hUuniq⟩ := hlim A uCone
      exact (hUuniq (i ≫ L) h1).trans (hUuniq u h2).symm
    exact ⟨⟨{ l := L, fac_left := hiL, fac_right := (hT B).2.elim _ _ }⟩⟩
  rw [cofibrations_rlp, mem_trivialFibrations_iff] at hrlp
  exact hrlp.2

private lemma weaklyEquiv_homology_equiv {F : Type} [Field F]
    [ModelCategory (ConilDGCoalg F)]
    (hW : ∀ {C D : ConilDGCoalg F} (f : C ⟶ D), WeakEquivalence f → IsQuasiIso f)
    {A B : ConilDGCoalg F} (h : WeaklyEquiv A B) (k : ℕ) :
    Nonempty (Homology A k ≃ Homology B k) := by
  induction h with
  | rel X Y hXY =>
    rcases hXY with ⟨f, hf⟩
    exact ⟨Equiv.ofBijective _ (hW f hf k)⟩
  | refl _ => exact ⟨Equiv.refl _⟩
  | symm _ _ _ ih =>
    rcases ih with ⟨e⟩
    exact ⟨e.symm⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁⟩
    rcases ih₂ with ⟨e₂⟩
    exact ⟨e₁.trans e₂⟩

end OMA.P_mo_422903

open OMA.S_mo_422903 OMA.P_mo_422903

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_422903.main) := by
  intro hmain
  let G := InvLimit zmod2TowerObj zmod2TowerTrans
  let T := terminalCoalg ℚ
  have hT := isTerminalCoalg_terminalCoalg ℚ
  let Xobj : ℕ → ConilDGCoalg ℚ := fun k =>
    chainsCoalg ℚ (eilenbergMacLane (zmod2TowerObj k) 2)
      (0 : EMSimplex (zmod2TowerObj k) 2 0) (emSimplex_zero_eq_zero (by omega))
  let Xmap : ∀ k, Xobj (k + 1) ⟶ Xobj k := fun k =>
    chainsMap ℚ (emSimplex_zero_eq_zero (by omega)) (emSimplex_zero_eq_zero (by omega))
      (eilenbergMacLaneMap (zmod2TowerTrans k) 2)
  let X : Tower (ConilDGCoalg ℚ) := ⟨Xobj, Xmap⟩
  let L : ConilDGCoalg ℚ :=
    chainsCoalg ℚ (eilenbergMacLane G 2)
      (0 : EMSimplex G 2 0) (emSimplex_zero_eq_zero (by omega))
  have hres := hmain ℚ 2 (by omega) zmod2TowerObj zmod2TowerTrans T hT X
    (fun _ _ => LinearEquiv.refl ℚ _) (fun k => (0 : EMSimplex (zmod2TowerObj k) 2 0))
    (fun k => isChainsCoalg_chainsCoalg ℚ (eilenbergMacLane (zmod2TowerObj k) 2)
      (0 : EMSimplex (zmod2TowerObj k) 2 0) (emSimplex_zero_eq_zero (by omega)))
    (fun _ _ _ => rfl)
    L (fun _ => LinearEquiv.refl ℚ _) (0 : EMSimplex G 2 0)
    (isChainsCoalg_chainsCoalg ℚ (eilenbergMacLane G 2) (0 : EMSimplex G 2 0)
      (emSimplex_zero_eq_zero (by omega)))
  rcases hres with
    ⟨M, ⟨hW_to_qi, hqi_to_W⟩, Y, α, ⟨⟨p₀, hp₀_fib⟩, hY_fib⟩, hα_weq, H, π, hH_lim, hLH⟩
  let : ModelCategory (ConilDGCoalg ℚ) := M
  have hY_toT_weq : ∀ k (q : Y.obj k ⟶ T), WeakEquivalence q := by
    intro k q
    have hXqi : IsQuasiIso (toTerminal (X.obj k)) :=
      toTerminal_chains_isQuasiIso (zmod2TowerObj k) (by omega)
    have hXweq : WeakEquivalence (toTerminal (X.obj k)) := hqi_to_W _ hT hXqi
    have hfac : α.app k ≫ q = toTerminal (X.obj k) := (hT.1 (X.obj k)).2.elim _ _
    have := hα_weq k
    have := hXweq
    exact weakEquivalence_of_precomp_of_fac hfac
  have hY_map_tfib : ∀ k, Fibration (Y.map k) ∧ WeakEquivalence (Y.map k) := by
    intro k
    refine ⟨hY_fib k, ?_⟩
    obtain ⟨q₀⟩ := (hT.1 (Y.obj k)).1
    obtain ⟨q₁⟩ := (hT.1 (Y.obj (k + 1))).1
    have hfac : Y.map k ≫ q₀ = q₁ := (hT.1 (Y.obj (k + 1))).2.elim _ _
    have := hY_toT_weq k q₀
    have := hY_toT_weq (k + 1) q₁
    exact weakEquivalence_of_postcomp_of_fac hfac
  have hY0_tfib : ∀ p : Y.obj 0 ⟶ T, Fibration p ∧ WeakEquivalence p := by
    intro p
    have hp : p = p₀ := (hT.1 (Y.obj 0)).2.elim p p₀
    rw [hp]
    exact ⟨hp₀_fib, hY_toT_weq 0 p₀⟩
  obtain ⟨pH⟩ := (hT.1 H).1
  have hpH_weq : WeakEquivalence pH :=
    tower_trivialFibrations_limit_weq T hT.1 Y H π hH_lim hY0_tfib hY_map_tfib pH
  have hLT : WeaklyEquiv L T :=
    Relation.EqvGen.trans _ _ _ hLH (Relation.EqvGen.rel _ _ ⟨pH, hpH_weq⟩)
  obtain ⟨e2⟩ := weaklyEquiv_homology_equiv hW_to_qi hLT 2
  obtain ⟨x, hx⟩ := homology_em_z2_nontrivial
  have hsubT : Subsingleton (Homology T 2) := by
    refine ⟨fun a b => ?_⟩
    induction a using Submodule.Quotient.induction_on with
    | H ac =>
      induction b using Submodule.Quotient.induction_on with
      | H bc =>
        apply congrArg Submodule.Quotient.mk
        apply Subtype.ext
        exact PUnit.ext _ _
  exact hx (e2.injective (Subsingleton.elim (e2 x) (e2 0)))
