import OMAStatements.S_mo_407174

open OMA.S_mo_407174

private abbrev Upper (g : ℕ) := {p : Fin g × Fin g // p.1 ≤ p.2}
private abbrev Strict (g : ℕ) := {p : Fin g × Fin g // p.1 < p.2}

private def symCoords {F : Type} [Field F] {g : ℕ}
    (s : Submodule F (Matrix (Fin g) (Fin g) F))
    (hs : ∀ M, M ∈ s ↔ M.transpose = M) :
    s ≃ₗ[F] (Upper g → F) where
  toFun M p := M.val p.val.1 p.val.2
  invFun f := ⟨fun i j => if h : i ≤ j then f ⟨(i, j), h⟩
    else f ⟨(j, i), le_of_lt (lt_of_not_ge h)⟩, by
      apply (hs _).mpr
      ext i j
      change (if h : j ≤ i then f ⟨(j, i), h⟩ else
        f ⟨(i, j), le_of_lt (lt_of_not_ge h)⟩) = _
      by_cases hij : i ≤ j
      · by_cases hji : j ≤ i
        · obtain rfl := le_antisymm hij hji
          simp
        · simp [hij, hji]
      · simp [hij, le_of_lt (lt_of_not_ge hij)]⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    change (if h : i ≤ j then M.val i j else M.val j i) = M.val i j
    split
    · rfl
    · exact congrArg (fun N : Matrix (Fin g) (Fin g) F => N i j) ((hs _).mp M.property)
  right_inv f := by
    funext p
    exact dif_pos p.property
  map_add' M N := rfl
  map_smul' c M := rfl

private def altCoords {F : Type} [Field F] {g : ℕ} (htwo : (2 : F) ≠ 0)
    (a : Submodule F (Matrix (Fin g) (Fin g) F))
    (ha : ∀ M, M ∈ a ↔ M.transpose = -M) :
    a ≃ₗ[F] (Strict g → F) where
  toFun M p := M.val p.val.1 p.val.2
  invFun f := ⟨fun i j => if h : i < j then f ⟨(i, j), h⟩
    else if h : j < i then -f ⟨(j, i), h⟩ else 0, by
      apply (ha _).mpr
      ext i j
      change (if h : j < i then f ⟨(j, i), h⟩ else if h : i < j then
        -f ⟨(i, j), h⟩ else 0) =
        -(if h : i < j then f ⟨(i, j), h⟩ else if h : j < i then
          -f ⟨(j, i), h⟩ else 0)
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, not_lt_of_gt hij]
      · simp
      · simp [hji, not_lt_of_gt hji]⟩
  left_inv M := by
    apply Subtype.ext
    ext i j
    have h := congrArg (fun N : Matrix (Fin g) (Fin g) F => N i j) ((ha _).mp M.property)
    change M.val j i = -M.val i j at h
    change (if i < j then M.val i j else if j < i then -M.val j i else 0) = M.val i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · have hz : (2 : F) * M.val i i = 0 := by
        rw [two_mul]
        conv_lhs => congr; rw [h]
        exact neg_add_cancel _
      simp [(mul_eq_zero.mp hz).resolve_left htwo]
    · simp [hji, not_lt_of_gt hji, h]
  right_inv f := by
    funext p
    exact dif_pos p.property
  map_add' M N := rfl
  map_smul' c M := rfl

private def splitSquare (g : ℕ) : (Fin g × Fin g) ≃ Upper g ⊕ Strict g where
  toFun p := if h : p.1 ≤ p.2 then Sum.inl ⟨p, h⟩
    else Sum.inr ⟨(p.2, p.1), lt_of_not_ge h⟩
  invFun := Sum.elim Subtype.val (fun p => (p.val.2, p.val.1))
  left_inv := by
    rintro ⟨i, j⟩
    by_cases h : i ≤ j <;> simp [h]
  right_inv := by
    rintro (⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩)
    · simp [h]
    · simp [not_le_of_gt h]

private def splitUpper (g : ℕ) : Upper g ≃ Fin g ⊕ Strict g where
  toFun p := if h : p.val.1 < p.val.2 then Sum.inr ⟨p.val, h⟩ else Sum.inl p.val.1
  invFun := Sum.elim (fun i => ⟨(i, i), le_rfl⟩) (fun p => ⟨p.val, p.property.le⟩)
  left_inv := by
    rintro ⟨⟨i, j⟩, h⟩
    change i ≤ j at h
    by_cases hij : i < j
    · simp [hij]
    · obtain rfl := le_antisymm h (le_of_not_gt hij)
      simp
  right_inv := by
    rintro (i | ⟨⟨i, j⟩, h⟩)
    · simp
    · simp [h]

private theorem triangleRanks {F : Type} [Field F] {g : ℕ} (htwo : (2 : F) ≠ 0)
    (s a : Submodule F (Matrix (Fin g) (Fin g) F))
    (hs : ∀ M, M ∈ s ↔ M.transpose = M) (ha : ∀ M, M ∈ a ↔ M.transpose = -M) :
    Module.finrank F s + Module.finrank F a = g ^ 2 ∧
      2 * Module.finrank F s = g * (g + 1) := by
  rw [(symCoords s hs).finrank_eq, (altCoords htwo a ha).finrank_eq]
  simp only [Module.finrank_fintype_fun_eq_card]
  have h₁ := Fintype.card_congr (splitSquare g)
  have h₂ := Fintype.card_congr (splitUpper g)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at h₁
  rw [Fintype.card_sum, Fintype.card_fin] at h₂
  constructor <;> nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_407174.main := by
  constructor
  · intro F _ g htwo
    dsimp only
    apply triangleRanks htwo <;> intros <;> rfl
  · intro R _ g Z B A hz hb
    constructor
    · rw [Matrix.transpose_add, hz, hb]
    · simp [Matrix.transpose_mul, hz, Matrix.mul_assoc]
