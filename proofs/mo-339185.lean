import OMAStatements.S_mo_339185

open OMA.S_mo_339185

theorem q_map_trans {X : Type} [TopologicalSpace X] {a b c : X} (f : C(X, X))
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_trans, Path.map_trans]

theorem q_map_one {X : Type} [TopologicalSpace X] (H : Subgroup (X ≃ₜ X)) {a b : X}
    (p : Path.Homotopic.Quotient a b) :
    p.map ((((1 : H) : X ≃ₜ X)) : C(X, X)) = p := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  rfl

theorem q_map_mul {X : Type} [TopologicalSpace X] {H : Subgroup (X ≃ₜ X)} {a b : X} (h k : H)
    (p : Path.Homotopic.Quotient a b) :
    p.map ((((h * k : H) : X ≃ₜ X)) : C(X, X)) =
      (p.map (((k : H) : X ≃ₜ X) : C(X, X))).map (((h : H) : X ≃ₜ X) : C(X, X)) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  rfl

theorem loop_ext {X : Type} [TopologicalSpace X] {H : Subgroup (X ≃ₜ X)} {x : X} (g : H)
    (a b : Path.Homotopic.Quotient x ((g : X ≃ₜ X) x)) (h : a = b) :
    (⟨g, a⟩ : Loop H x) = ⟨g, b⟩ := by
  rw [h]

theorem q_map_refl {X : Type} [TopologicalSpace X] (a : X) (f : C(X, X)) :
    (Path.Homotopic.Quotient.refl a).map f = Path.Homotopic.Quotient.refl (f a) := rfl

theorem q_cast_trans {X : Type} [TopologicalSpace X] {a a' b c : X} (hx : a' = a)
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.cast hx rfl).trans q = (p.trans q).cast hx rfl := by
  subst hx
  simp

theorem q_heq_refl {X : Type} [TopologicalSpace X] {a b : X} (h : a = b) :
    HEq (Path.Homotopic.Quotient.refl a) (Path.Homotopic.Quotient.refl b) := by
  subst h; rfl

theorem trans_map_one {X : Type} [TopologicalSpace X] (H : Subgroup (X ≃ₜ X)) {a b c : X}
    (γ : Path.Homotopic.Quotient a b) (δ : Path.Homotopic.Quotient b c) :
    γ.trans (δ.map ((((1 : H) : X ≃ₜ X)) : C(X, X))) = γ.trans δ := by
  induction δ using Path.Homotopic.Quotient.ind with | mk δ =>
  rfl

theorem assoc_core {X : Type} [TopologicalSpace X] {H : Subgroup (X ≃ₜ X)} {x : X} (h k l : H)
    (a : Path.Homotopic.Quotient x ((h : X ≃ₜ X) x))
    (b : Path.Homotopic.Quotient x ((k : X ≃ₜ X) x))
    (c : Path.Homotopic.Quotient x ((l : X ≃ₜ X) x)) :
    (a.trans (b.map ((h : X ≃ₜ X) : C(X, X)))).trans
        (c.map (((h * k : H) : X ≃ₜ X) : C(X, X))) =
      a.trans ((b.trans (c.map ((k : X ≃ₜ X) : C(X, X)))).map ((h : X ≃ₜ X) : C(X, X))) := by
  induction a using Path.Homotopic.Quotient.ind with | mk α =>
  induction b using Path.Homotopic.Quotient.ind with | mk β =>
  induction c using Path.Homotopic.Quotient.ind with | mk γ =>
  show Path.Homotopic.Quotient.mk ((α.trans (β.map ((h : X ≃ₜ X) : C(X, X)).continuous)).trans
      (γ.map (((h * k : H) : X ≃ₜ X) : C(X, X)).continuous)) =
    Path.Homotopic.Quotient.mk (α.trans ((β.trans (γ.map ((k : X ≃ₜ X) : C(X, X)).continuous)).map
      ((h : X ≃ₜ X) : C(X, X)).continuous))
  rw [Path.map_trans]
  exact Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_assoc _ _ _)

theorem OMA.solution : type_of% @OMA.S_mo_339185.main := by
  intro X _ H x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h, a⟩ ⟨k, b⟩ ⟨l, c⟩
    exact loop_ext (h * k * l) _ _ (assoc_core h k l a b c)
  · rintro ⟨h, a⟩
    constructor
    · exact loop_ext h _ _ ((trans_map_one H _ a).trans (Path.Homotopic.Quotient.refl_trans a))
    · exact loop_ext h _ _ (Path.Homotopic.Quotient.trans_refl a)
  · rintro ⟨h, a⟩
    induction a using Path.Homotopic.Quotient.ind with | mk α =>
    have hx : x = ((h⁻¹ : H) : X ≃ₜ X) ((h : X ≃ₜ X) x) := by simp
    let P : Path (((h⁻¹ : H) : X ≃ₜ X) x) (((h⁻¹ : H) : X ≃ₜ X) ((h : X ≃ₜ X) x)) :=
      α.map (((h⁻¹ : H) : X ≃ₜ X) : C(X, X)).continuous
    refine ⟨⟨h⁻¹, Path.Homotopic.Quotient.mk (P.symm.cast hx rfl)⟩, ?_, ?_⟩
    · apply Sigma.ext (inv_mul_cancel h)
      show HEq ((Path.Homotopic.Quotient.mk (P.symm.cast hx rfl)).trans
        (Path.Homotopic.Quotient.mk P)) (Path.Homotopic.Quotient.refl x)
      rw [Path.Homotopic.Quotient.mk_cast, q_cast_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.symm_trans]
      exact (Path.Homotopic.Quotient.cast_heq _ _).trans (q_heq_refl hx.symm)
    · apply Sigma.ext (mul_inv_cancel h)
      show HEq (Path.Homotopic.Quotient.mk (α.trans ((P.symm.cast hx rfl).map
        ((h : X ≃ₜ X) : C(X, X)).continuous))) (Path.Homotopic.Quotient.refl x)
      have hpt : ∀ t, (α.trans ((P.symm.cast hx rfl).map
          ((h : X ≃ₜ X) : C(X, X)).continuous)) t = (α.trans α.symm) t := by
        intro t
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs
        · rfl
        · simp [P, Path.symm_apply, Path.cast_coe]
      refine (Path.Homotopic.hpath_hext hpt).trans (heq_of_eq ?_)
      show Path.Homotopic.Quotient.mk (α.trans α.symm) = Path.Homotopic.Quotient.refl x
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.trans_symm]
  · intro a b; rfl
  · intro γ δ
    exact loop_ext 1 _ _ (trans_map_one H γ δ)
  · intro γ δ h
    exact eq_of_heq (Sigma.mk.inj h).2
  · rintro ⟨h, a⟩
    constructor
    · intro hh
      simp only at hh
      subst hh
      exact ⟨a, rfl⟩
    · rintro ⟨γ, hγ⟩
      rw [← hγ]
      rfl
  · intro _ h
    exact ⟨⟨h, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)⟩, rfl⟩
  · intro _
    constructor
    · rintro ⟨h, a⟩ ⟨k, b⟩ hhk
      simp only at hhk
      subst hhk
      have : a = b := by
        induction a using Path.Homotopic.Quotient.ind with | mk α =>
        induction b using Path.Homotopic.Quotient.ind with | mk β =>
        exact Path.Homotopic.Quotient.eq.mpr (SimplyConnectedSpace.paths_homotopic α β)
      rw [this]
    · intro h
      exact ⟨⟨h, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)⟩, rfl⟩
