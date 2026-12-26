import OMAStatements.S_mo_197796

/-!
# Harish-Chandra (g, K)-modules and the algebraic smash product R(K) # U(g)

Source: https://mathoverflow.net/questions/197796
Credit: @Kay0k1

Proof of the exact bijection between R-algebra homomorphisms from the algebraic smash product
quotient A ->ₐ[R] End_R(M) and compatible (g, K)-module structures on M.
-/

theorem OMA.solution : type_of% @OMA.S_mo_197796.main := by
  intro R K g _ _ _ _ σ M _ _
  dsimp only
  set Gen := Sum K g
  set Free := FreeAlgebra R Gen
  set iK : K → Free := fun k => FreeAlgebra.ι R (Sum.inl k)
  set iG : g → Free := fun X => FreeAlgebra.ι R (Sum.inr X)
  set rel : Free → Free → Prop := fun a b =>
    (a = iK 1 ∧ b = 1) ∨
    (∃ k₁ k₂ : K, a = iK (k₁ * k₂) ∧ b = iK k₁ * iK k₂) ∨
    (∃ X Y : g, a = iG (X + Y) ∧ b = iG X + iG Y) ∨
    (∃ (r : R) (X : g), a = iG (r • X) ∧ b = algebraMap R Free r * iG X) ∨
    (∃ X Y : g, a = iG ⁅X, Y⁆ ∧ b = iG X * iG Y - iG Y * iG X) ∨
    (∃ (k : K) (X : g), a = iK k * iG X ∧ b = iG (σ k X) * iK k)
  let A := RingQuot rel
  let q : Free →ₐ[R] A := RingQuot.mkAlgHom R rel
  let GKMod := { p : (K →* Module.End R M) × (g →ₗ[R] Module.End R M) //
    (∀ X Y : g, p.2 ⁅X, Y⁆ = p.2 X * p.2 Y - p.2 Y * p.2 X) ∧
    (∀ (k : K) (X : g), p.1 k * p.2 X = p.2 (σ k X) * p.1 k) }
  let toFun : (A →ₐ[R] Module.End R M) → GKMod := fun φ =>
    let ρK : K →* Module.End R M :=
      { toFun := fun k => φ (q (iK k))
        map_one' := by
          have h : q (iK 1) = q 1 := RingQuot.mkAlgHom_rel R (Or.inl ⟨rfl, rfl⟩)
          rw [h, map_one, map_one]
        map_mul' := fun k₁ k₂ => by
          have h : q (iK (k₁ * k₂)) = q (iK k₁ * iK k₂) :=
            RingQuot.mkAlgHom_rel R (Or.inr (Or.inl ⟨k₁, k₂, rfl, rfl⟩))
          rw [h, map_mul, map_mul] }
    let ρg : g →ₗ[R] Module.End R M :=
      { toFun := fun X => φ (q (iG X))
        map_add' := fun X Y => by
          have h : q (iG (X + Y)) = q (iG X + iG Y) :=
            RingQuot.mkAlgHom_rel R (Or.inr (Or.inr (Or.inl ⟨X, Y, rfl, rfl⟩)))
          rw [h, map_add, map_add]
        map_smul' := fun r X => by
          have h : q (iG (r • X)) = q (algebraMap R Free r * iG X) :=
            RingQuot.mkAlgHom_rel R (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, X, rfl, rfl⟩))))
          rw [h, map_mul, map_mul, AlgHom.commutes, AlgHom.commutes, Algebra.smul_def]
          rfl }
    ⟨(ρK, ρg),
      fun X Y => by
        have h : q (iG ⁅X, Y⁆) = q (iG X * iG Y - iG Y * iG X) :=
          RingQuot.mkAlgHom_rel R (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨X, Y, rfl, rfl⟩)))))
        change φ (q (iG ⁅X, Y⁆)) = φ (q (iG X)) * φ (q (iG Y)) - φ (q (iG Y)) * φ (q (iG X))
        rw [h, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul],
      fun k X => by
        have h : q (iK k * iG X) = q (iG (σ k X) * iK k) :=
          RingQuot.mkAlgHom_rel R (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, X, rfl, rfl⟩)))))
        change φ (q (iK k)) * φ (q (iG X)) = φ (q (iG (σ k X))) * φ (q (iK k))
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, h]⟩
  let invFun : GKMod → (A →ₐ[R] Module.End R M) := fun p =>
    let liftFree : Free →ₐ[R] Module.End R M :=
      FreeAlgebra.lift R (fun x => match x with | Sum.inl k => p.1.1 k | Sum.inr X => p.1.2 X)
    RingQuot.liftAlgHom R ⟨liftFree, by
      intro a b hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨k₁, k₂, rfl, rfl⟩ | ⟨X, Y, rfl, rfl⟩ |
        ⟨r, X, rfl, rfl⟩ | ⟨X, Y, rfl, rfl⟩ | ⟨k, X, rfl, rfl⟩
      · simp only [liftFree, iK, map_one]
        rw [FreeAlgebra.lift_ι_apply]
        exact map_one p.1.1
      · simp only [liftFree, iK, map_mul]
        repeat rw [FreeAlgebra.lift_ι_apply]
        exact map_mul p.1.1 k₁ k₂
      · simp only [liftFree, iG, map_add]
        repeat rw [FreeAlgebra.lift_ι_apply]
        exact map_add p.1.2 X Y
      · simp only [liftFree, iG, map_mul, AlgHom.commutes]
        repeat rw [FreeAlgebra.lift_ι_apply]
        change p.1.2 (r • X) = algebraMap R (Module.End R M) r * p.1.2 X
        rw [map_smul, Algebra.smul_def]
      · simp only [liftFree, iG, map_sub, map_mul]
        repeat rw [FreeAlgebra.lift_ι_apply]
        exact p.2.1 X Y
      · simp only [liftFree, iK, iG, map_mul]
        repeat rw [FreeAlgebra.lift_ι_apply]
        exact p.2.2 k X⟩
  refine ⟨{
    toFun := toFun
    invFun := invFun
    left_inv := by
      intro φ
      have hsurj : Function.Surjective q := RingQuot.mkAlgHom_surjective R rel
      have hcomp : (invFun (toFun φ)).comp q = φ.comp q := by
        apply FreeAlgebra.hom_ext
        funext x
        cases x with
        | inl k =>
          change (RingQuot.liftAlgHom R ⟨_, _⟩) (RingQuot.mkAlgHom R rel (iK k)) = φ (q (iK k))
          rw [RingQuot.liftAlgHom_mkAlgHom_apply]
          exact FreeAlgebra.lift_ι_apply _ (Sum.inl k)
        | inr X =>
          change (RingQuot.liftAlgHom R ⟨_, _⟩) (RingQuot.mkAlgHom R rel (iG X)) = φ (q (iG X))
          rw [RingQuot.liftAlgHom_mkAlgHom_apply]
          exact FreeAlgebra.lift_ι_apply _ (Sum.inr X)
      apply AlgHom.ext
      intro a
      rcases hsurj a with ⟨x, rfl⟩
      exact AlgHom.congr_fun hcomp x
    right_inv := by
      intro p
      apply Subtype.ext
      apply Prod.ext
      · apply MonoidHom.ext; intro k
        change (RingQuot.liftAlgHom R ⟨_, _⟩) (RingQuot.mkAlgHom R rel (iK k)) = p.1.1 k
        rw [RingQuot.liftAlgHom_mkAlgHom_apply]
        exact FreeAlgebra.lift_ι_apply _ (Sum.inl k)
      · apply LinearMap.ext; intro X
        change (RingQuot.liftAlgHom R ⟨_, _⟩) (RingQuot.mkAlgHom R rel (iG X)) = p.1.2 X
        rw [RingQuot.liftAlgHom_mkAlgHom_apply]
        exact FreeAlgebra.lift_ι_apply _ (Sum.inr X)
  }, fun _ _ => rfl, fun _ _ => rfl⟩
