import OMAStatements.S_mo_179692

/-!
# Determinant obstruction to gluing local representations on a punctured elliptic curve

Source: https://mathoverflow.net/questions/179692
Credit: @Kay0k1

Proof of the genus-1 product-of-determinants obstruction for arbitrary rank representations and
construction of the surjective homomorphism on the reduced Grothendieck group of local
Z-representations vanishing on the image of every global representation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_179692.main := by
  intro k _ Γ _ a b n c hrel
  have hdet_prod : ∀ (d : ℕ) (ρ : Γ →* Matrix.GeneralLinearGroup (Fin d) k),
      (List.ofFn (fun i => Matrix.GeneralLinearGroup.det (ρ (c i)))).prod = 1 := by
    intro d ρ
    let detHom : Γ →* kˣ := Matrix.GeneralLinearGroup.det.comp ρ
    have hmap : detHom ((a * b * a⁻¹ * b⁻¹) * (List.ofFn c).prod) = 1 := by
      rw [hrel, map_one]
    have hcomm : detHom (a * b * a⁻¹ * b⁻¹) = 1 := by
      simp only [map_mul, map_inv]
      rw [mul_assoc (detHom a) (detHom b), mul_comm (detHom b) (detHom a)⁻¹, ← mul_assoc,
          mul_inv_cancel, one_mul, mul_inv_cancel]
    rw [map_mul, hcomm, one_mul, map_list_prod] at hmap
    simpa [List.map_ofFn, Function.comp_def, detHom] using hmap
  constructor
  · intro d ρ
    have h := hdet_prod d ρ
    have hval := congrArg (fun u : kˣ => (u : k)) h
    rw [Units.val_one] at hval
    have hlist : ∀ (m : ℕ) (f : Fin m → kˣ),
        (List.ofFn (fun i => (f i : k))).prod = ((List.ofFn f).prod : k) := by
      intro m f
      induction m with
      | zero => simp
      | succ m ih => simp [List.ofFn_succ, ih]
    rw [← hlist n (fun i => Matrix.GeneralLinearGroup.det (ρ (c i)))] at hval
    simpa [Matrix.GeneralLinearGroup.val_det_apply] using hval
  · dsimp only
    let RepLoc := Σ d : ℕ, (Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin d) k)
    let triv : RepLoc := ⟨1, 1⟩
    let K0 := FreeAbelianGroup RepLoc
    let K0_red := K0 ⧸ AddSubgroup.zmultiples (FreeAbelianGroup.of triv)
    let ev : RepLoc → Additive kˣ := fun r =>
      Additive.ofMul (Matrix.GeneralLinearGroup.det (r.2 (Multiplicative.ofAdd 1)))
    let Ψ0 : K0 →+ Additive kˣ := FreeAbelianGroup.lift ev
    have htriv : Ψ0 (FreeAbelianGroup.of triv) = 0 := by
      change (FreeAbelianGroup.lift ev) (FreeAbelianGroup.of triv) = 0
      rw [FreeAbelianGroup.lift_apply_of]
      simp [ev, triv]
    have hker : AddSubgroup.zmultiples (FreeAbelianGroup.of triv) ≤ Ψ0.ker := by
      rw [AddSubgroup.zmultiples_le]
      exact htriv
    let Ψ : K0_red →+ Additive kˣ := QuotientAddGroup.lift _ Ψ0 hker
    refine ⟨Ψ, ?_, ?_⟩
    · intro u
      let χ : Multiplicative ℤ →* Matrix.GeneralLinearGroup (Fin 1) k :=
        { toFun := fun m =>
            let scalar : kˣ := (Additive.toMul u) ^ (Multiplicative.toAdd m)
            ⟨Matrix.diagonal (fun _ => (scalar : k)),
             Matrix.diagonal (fun _ => (scalar⁻¹ : k)),
             by ext i j; fin_cases i; fin_cases j; simp,
             by ext i j; fin_cases i; fin_cases j; simp⟩
          map_one' := by
            ext i j; fin_cases i; fin_cases j; simp
          map_mul' := fun x y => by
            ext i j; fin_cases i; fin_cases j; simp [zpow_add] }
      refine ⟨QuotientAddGroup.mk (FreeAbelianGroup.of ⟨1, χ⟩), ?_⟩
      change Ψ0 (FreeAbelianGroup.of ⟨1, χ⟩) = u
      change (FreeAbelianGroup.lift ev) (FreeAbelianGroup.of ⟨1, χ⟩) = u
      rw [FreeAbelianGroup.lift_apply_of]
      apply Additive.toMul.injective
      ext
      simp [ev, χ]
    · intro d ρ
      change Ψ0 (∑ i : Fin n, FreeAbelianGroup.of
        ⟨d, { toFun := fun m => ρ (c i) ^ (Multiplicative.toAdd m)
              map_one' := by simp
              map_mul' := fun x y => by simp [zpow_add] }⟩) = 0
      rw [map_sum]
      have hterm : ∀ i : Fin n,
          Ψ0 (FreeAbelianGroup.of
            ⟨d, { toFun := fun m => ρ (c i) ^ (Multiplicative.toAdd m)
                  map_one' := by simp
                  map_mul' := fun x y => by simp [zpow_add] }⟩) =
          Additive.ofMul (Matrix.GeneralLinearGroup.det (ρ (c i))) := by
        intro i
        change (FreeAbelianGroup.lift ev) (FreeAbelianGroup.of _) = _
        rw [FreeAbelianGroup.lift_apply_of]
        simp [ev]
      simp_rw [hterm]
      have hsum : (∑ i : Fin n, Additive.ofMul (Matrix.GeneralLinearGroup.det (ρ (c i)))) =
          Additive.ofMul (∏ i : Fin n, Matrix.GeneralLinearGroup.det (ρ (c i))) := by
        simp [ofMul_prod]
      rw [hsum]
      have hprod_list : (∏ i : Fin n, Matrix.GeneralLinearGroup.det (ρ (c i))) =
          (List.ofFn (fun i => Matrix.GeneralLinearGroup.det (ρ (c i)))).prod := by
        simp [List.prod_ofFn]
      rw [hprod_list, hdet_prod d ρ, ofMul_one]
