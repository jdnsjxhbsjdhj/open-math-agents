import OMAStatements.S_mo_263935

open OMA.S_mo_263935

private theorem kks_apply {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (x : L →ₗ[k] k) (X Y : L) : kksForm x X Y = x ⁅X, Y⁆ := rfl

private theorem stab_iff {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (x : L →ₗ[k] k) (X : L) :
    (∀ Y, kksForm x X Y = 0) ↔ X ∈ coadStab x := by
  change (∀ Y, x ⁅X, Y⁆ = 0) ↔ coad X x = 0
  rw [LinearMap.ext_iff]
  simp [coad]

private theorem kks_skew {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (x : L →ₗ[k] k) (X Y : L) : kksForm x X Y = -kksForm x Y X := by
  simp only [kks_apply, ← map_neg, lie_skew]

private def quotForm {k L : Type} [Field k] [LieRing L] [LieAlgebra k L]
    (x : L →ₗ[k] k) : (L ⧸ coadStab x) →ₗ[k] (L ⧸ coadStab x) →ₗ[k] k :=
  (coadStab x).liftQ
    { toFun X := (coadStab x).liftQ (kksForm x X) (by
        intro Y hY
        change kksForm x X Y = 0
        rw [kks_skew x X Y, (stab_iff x Y).2 hY X, neg_zero])
      map_add' X Y := by
        apply LinearMap.ext
        intro v
        obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        simp
      map_smul' c X := by
        apply LinearMap.ext
        intro v
        obtain ⟨Z, rfl⟩ := Submodule.Quotient.mk_surjective _ v
        simp }
    (by
      intro X hX
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro v
      obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact (stab_iff x X).2 hX Y)

private theorem general (k L : Type) [Field k] [LieRing L] [LieAlgebra k L]
    [Module.Finite k L] (b : LieSubalgebra k L) (x : L →ₗ[k] k)
    (hb : ∀ X ∈ b, ∀ Y ∈ b, x ⁅X, Y⁆ = 0) :
    let W := bPerpPull b x
    let Bq := Submodule.map (coadStab x).mkQ b.toSubmodule
    let Wq := Submodule.map (coadStab x).mkQ W
    coadStab x ≤ W ∧ b.toSubmodule ≤ W ∧
    (∀ v ∈ Bq, ∀ w ∈ Bq, ∀ X Y : L, Submodule.Quotient.mk X = v →
      Submodule.Quotient.mk Y = w → kksForm x X Y = 0) ∧
    (∀ X : L, Submodule.Quotient.mk X ∈ Wq ↔ ∀ Y ∈ b, kksForm x X Y = 0) ∧
    Module.finrank k Wq + Module.finrank k Bq = Module.finrank k (L ⧸ coadStab x) ∧
    ((∀ X ∈ W, ∀ Y ∈ W, kksForm x X Y = 0) ↔ W ≤ b.toSubmodule ⊔ coadStab x) ∧
    (W ≤ b.toSubmodule ⊔ coadStab x →
      2 * Module.finrank k Wq = Module.finrank k (L ⧸ coadStab x)) := by
  dsimp only
  let R := coadStab x
  let q := R.mkQ
  let W := bPerpPull b x
  let Bq := b.toSubmodule.map q
  let Wq := W.map q
  let F : LinearMap.BilinForm k (L ⧸ R) := quotForm x
  have hF (X Y : L) : F (q X) (q Y) = kksForm x X Y := rfl
  have hR : R ≤ W := fun X hX Y _ => (stab_iff x X).2 hX Y
  have hBW : b.toSubmodule ≤ W := fun X hX Y hY => hb X hX Y hY
  have hW (X : L) : q X ∈ Wq ↔ X ∈ W := by
    change X ∈ Wq.comap q ↔ X ∈ W
    rw [Submodule.comap_map_mkQ, sup_eq_right.mpr hR]
  have hr : F.IsRefl := by
    intro v w
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective R v
    obtain ⟨Y, rfl⟩ := Submodule.Quotient.mk_surjective R w
    change F (q X) (q Y) = 0 → F (q Y) (q X) = 0
    rw [hF, hF, kks_skew x Y X, neg_eq_zero]
    exact id
  have hn : F.Nondegenerate := by
    change LinearMap.Nondegenerate F
    rw [LinearMap.IsRefl.nondegenerate_iff_separatingLeft hr]
    intro v hv
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective R v
    exact (Submodule.Quotient.mk_eq_zero (p := R)).2
      ((stab_iff x X).1 (fun Y => hv (q Y)))
  have ho : Wq = F.orthogonal Bq := by
    apply Submodule.ext
    intro v
    obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective R v
    change q X ∈ Wq ↔ q X ∈ F.orthogonal Bq
    rw [hW, LinearMap.BilinForm.mem_orthogonal_iff]
    constructor
    · intro h w hw
      obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.mp hw
      exact hr _ _ ((hF X Y).trans (h Y hY))
    · intro h Y hY
      exact hF X Y ▸ hr _ _ (h (q Y) (Submodule.mem_map_of_mem hY))
  have hoo : F.orthogonal Wq = Bq := by
    rw [ho, LinearMap.BilinForm.orthogonal_orthogonal hn hr]
  have hd : Module.finrank k Wq + Module.finrank k Bq = Module.finrank k (L ⧸ R) := by
    rw [ho, add_comm]
    have hk : LinearMap.ker F = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro v hv
      exact (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hr).mp hn v
        (fun w => LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w)
    have hh := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := F) Bq
    rwa [hk, inf_bot_eq, finrank_bot, add_zero] at hh
  have hm : Wq ≤ Bq ↔ W ≤ b.toSubmodule ⊔ R := by
    change W.map q ≤ Bq ↔ _
    rw [Submodule.map_le_iff_le_comap, Submodule.comap_map_mkQ, sup_comm]
  refine ⟨hR, hBW, ?_, hW, hd, ?_, ?_⟩
  · rintro v hv w hw X Y rfl rfl
    have hx : q X ∈ F.orthogonal Bq := ho ▸ Submodule.map_mono hBW hv
    exact (hF X Y).symm.trans (hr _ _ (hx _ hw))
  · rw [← hm, ← hoo]
    constructor
    · intro hi v hv w hw
      obtain ⟨X, hX, rfl⟩ := Submodule.mem_map.mp hv
      obtain ⟨Y, hY, rfl⟩ := Submodule.mem_map.mp hw
      exact (hF Y X).trans (hi Y hY X hX)
    · intro hi X hX Y hY
      exact (hF X Y).symm.trans (hi (Submodule.mem_map_of_mem hY) _ (Submodule.mem_map_of_mem hX))
  · intro hi
    have he : Wq = Bq := le_antisymm (hm.mpr hi) (Submodule.map_mono hBW)
    rw [← he] at hd
    change 2 * Module.finrank k Wq = Module.finrank k (L ⧸ R)
    omega

theorem OMA.solution : type_of% @OMA.S_mo_263935.main := by
  refine ⟨?_, general, ?_, ?_⟩
  · intro k L _ _ _ x
    refine ⟨?_, fun X => by simp [kks_apply], stab_iff x, quotForm x,
      fun X Y => rfl, ?_, ?_⟩
    · intro X Y φ
      ext Z
      change -φ ⁅⁅X, Y⁆, Z⁆ = -(-φ ⁅Y, ⁅X, Z⁆⁆) - -(-φ ⁅X, ⁅Y, Z⁆⁆)
      rw [lie_lie, map_sub]
      ring
    · intro v
      obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      change kksForm x X X = 0
      simp [kks_apply]
    · intro v hv
      obtain ⟨X, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact (Submodule.Quotient.mk_eq_zero (p := coadStab x)).2 ((stab_iff x X).1 (fun Y => hv (Submodule.Quotient.mk Y)))
  · intro k _ n lam hlam
    letI : LieRing (Matrix (Fin n) (Fin n) k) := LieRing.ofAssociativeRing
    letI : LieAlgebra k (Matrix (Fin n) (Fin n) k) := LieAlgebra.ofAssociativeAlgebra
    let b := glBorel n k
    let x := diagFunc lam
    have hdiag (A B : Matrix (Fin n) (Fin n) k) (hA : A ∈ b) (hB : B ∈ b) (i : Fin n) :
        (A * B) i i = A i i * B i i := by
      rw [Matrix.mul_apply, Finset.sum_eq_single i]
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with h | h
        · rw [hA i j h, zero_mul]
        · rw [hB j i h, mul_zero]
      · simp
    have hb (A : Matrix (Fin n) (Fin n) k) (hA : A ∈ b)
        (B : Matrix (Fin n) (Fin n) k) (hB : B ∈ b) : x ⁅A, B⁆ = 0 := by
      change (∑ i, lam i * ((A * B - B * A) i i)) = 0
      apply Finset.sum_eq_zero
      intro i _
      rw [Matrix.sub_apply, hdiag A B hA hB, hdiag B A hB hA, mul_comm (B i i), sub_self, mul_zero]
    have hsingle (M : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
        x ⁅M, Matrix.single j i 1⁆ = (lam i - lam j) * M i j := by
      let U : Matrix (Fin n) (Fin n) k := Matrix.single j i 1
      change (∑ t, lam t * ((M * U - U * M) t t)) = _
      simp only [Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]
      have h1 : (∑ t : Fin n, lam t * (M * U) t t) = lam i * M i j := by
        rw [Finset.sum_eq_single i]
        · simp [U]
        · intro a _ ha
          have hz : (M * U) a a = 0 := Matrix.mul_single_apply_of_ne _ _ _ _ _ ha M
          rw [hz, mul_zero]
        · simp
      have h2 : (∑ t : Fin n, lam t * (U * M) t t) = lam j * M i j := by
        rw [Finset.sum_eq_single j]
        · simp [U]
        · intro a _ ha
          have hz : (U * M) a a = 0 := Matrix.single_mul_apply_of_ne _ _ _ _ _ ha M
          rw [hz, mul_zero]
        · simp
      rw [h1, h2, sub_mul]
    have he : bPerpPull b x = b.toSubmodule := by
      apply le_antisymm _ (fun M hM B hB => hb M hM B hB)
      intro M hM i j hij
      have hu : Matrix.single j i (1 : k) ∈ b := by
        intro r s hrs
        apply Matrix.single_apply_of_ne
        rintro ⟨rfl, rfl⟩
        exact (not_lt_of_gt hij) hrs
      have hh := hsingle M i j
      rw [show x ⁅M, Matrix.single j i 1⁆ = 0 from hM _ hu] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr (hlam.ne hij.ne.symm))
    let d := Matrix.diagonalLinearMap (Fin n) k k
    have hs (M : Matrix (Fin n) (Fin n) k) :
        M ∈ coadStab x ↔ ∀ i j : Fin n, i ≠ j → M i j = 0 := by
      rw [← stab_iff]
      constructor
      · intro h i j hij
        have hh := hsingle M i j
        rw [show x ⁅M, Matrix.single j i 1⁆ = 0 from h _] at hh
        exact (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr (hlam.ne hij))
      · intro h N
        have hM : Matrix.diagonal (fun i => M i i) = M := by
          ext i j
          by_cases hij : i = j
          · subst j; simp
          · simp [Matrix.diagonal, hij, h i j hij]
        rw [kks_apply]
        change (∑ i, lam i * ((M * N - N * M) i i)) = 0
        rw [← hM]
        apply Finset.sum_eq_zero
        intro i _
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
    have hd : coadStab x = LinearMap.range d := by
      ext M
      rw [hs]
      constructor
      · intro h
        refine ⟨fun i => M i i, ?_⟩
        ext i j
        by_cases hij : i = j
        · subst j; simp [d]
        · simp [d, Matrix.diagonal, hij, h i j hij]
      · rintro ⟨v, rfl⟩ i j hij
        simp [d, Matrix.diagonal, hij]
    obtain ⟨_, _, _, _, _, _, hhalf⟩ := general k _ b x hb
    refine ⟨hb, he, hs, hhalf (by rw [he]; exact le_sup_left), ?_⟩
    have hr := (coadStab x).finrank_quotient_add_finrank
    rw [hd, LinearMap.finrank_range_of_inj (f := d) Matrix.diagonal_injective,
      Module.finrank_fintype_fun_eq_card, Module.finrank_matrix] at hr
    simp only [Fintype.card_fin, Module.finrank_self, mul_one] at hr
    change Module.finrank k (Matrix (Fin n) (Fin n) k ⧸ coadStab x) = _
    rw [hd, Nat.mul_sub_left_distrib, Nat.mul_one]
    exact Nat.eq_sub_of_add_eq hr
  · intro k _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro A
      constructor
      · rintro ⟨hu, hz, hs⟩
        have he : A = !![0, A 0 1, A 0 2; 0, 0, A 1 2; 0, 0, 0] := by
          ext i j
          fin_cases i <;> fin_cases j <;> first | rfl | exact hu _ _ (by decide)
        rw [he] at hz hs
        refine ⟨A 0 1, A 1 2, A 0 2, he, ?_, ?_⟩
        · have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) k => M 0 2) hs
          simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] using h
        · by_contra! h
          apply hz
          ext i j
          fin_cases i <;> fin_cases j <;> simp [h.1, h.2.1, h.2.2]
      · rintro ⟨a, b, c, rfl, hab, hn⟩
        refine ⟨?_, ?_, ?_⟩
        · intro i j h
          fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)
        · intro hz
          have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k => M 0 1) hz
          have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k => M 1 2) hz
          have h3 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k => M 0 2) hz
          exact hn.elim (fun h => h h1) (fun h => h.elim (fun h => h h2) (fun h => h h3))
        · ext i j
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hab]
    · intro a c ha A X Y ⟨u, v, hX⟩ ⟨s, t, hY⟩
      have h (Z : Matrix (Fin 3) (Fin 3) k) (p q : k)
          (hZ : matBracket Z A = p • E3 0 1 + q • E3 0 2) : Z 1 0 = 0 ∧ Z 2 0 = 0 := by
        have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k => M 1 1) hZ
        have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k => M 2 1) hZ
        simp [A, matBracket, E3, Matrix.single_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h1 h2
        exact ⟨h1.resolve_right ha, h2.resolve_right ha⟩
      obtain ⟨hx1, hx2⟩ := h X u v hX
      obtain ⟨hy1, hy2⟩ := h Y s t hY
      simp [A, kksTrace3, matBracket, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hx1, hx2, hy1, hy2]
    · intro b c hb A X Y ⟨u, v, hX⟩ ⟨s, t, hY⟩
      have h (Z : Matrix (Fin 3) (Fin 3) k) (p q : k)
          (hZ : matBracket Z A = p • E3 1 2 + q • E3 0 2) : Z 2 0 = 0 ∧ Z 2 1 = 0 := by
        have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k => M 1 0) hZ
        have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) k => M 1 1) hZ
        simp [A, matBracket, E3, Matrix.single_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three] at h1 h2
        exact ⟨h1.resolve_left hb, h2.resolve_left hb⟩
      obtain ⟨hx1, hx2⟩ := h X u v hX
      obtain ⟨hy1, hy2⟩ := h Y s t hY
      simp [A, kksTrace3, matBracket, Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three, hx1, hx2, hy1, hy2]
    · intro X hx i j hij
      have h10 := hx 1 0 (by decide)
      have h20 := hx 2 0 (by decide)
      have h21 := hx 2 1 (by decide)
      fin_cases i <;> fin_cases j <;>
        simp_all [matBracket, E3, Matrix.single_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · simp [kksTrace3, matBracket, E3, Matrix.trace, Matrix.single_apply, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
