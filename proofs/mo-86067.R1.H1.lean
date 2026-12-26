import OMAReductions.R_mo_86067_R1

-- Credit: @bigdegenenergy.

section
open OMA.S_mo_86067 Equiv

/-- The hook `(m - 1, 1)`. -/
private def Hook (shape : YoungDiagram) (m : ℕ) : Prop :=
  ∀ i j : ℕ, (i, j) ∈ shape.cells ↔ (i = 0 ∧ j < m - 1) ∨ (i = 1 ∧ j = 0)

variable {shape : YoungDiagram} {m : ℕ}

private def foot (h : Hook shape m) : shape.cells := ⟨(1, 0), (h 1 0).2 (by omega)⟩

private def corner (h : Hook shape m) (hm : 2 ≤ m) : shape.cells := ⟨(0, 0), (h 0 0).2 (by omega)⟩

/-- The two kinds of cells, stated with elaborated projections so that `omega` sees one atom. -/
private lemma K (h : Hook shape m) (x : shape.cells) :
    (x.1.1 = 0 ∧ x.1.2 < m - 1) ∨ (x.1.1 = 1 ∧ x.1.2 = 0) := (h _ _).1 x.2

/-- Two fillings give the same tabloid iff they put the same label in the foot. -/
private lemma same (h : Hook shape m) {n} (W U : Tableau shape n) :
    SameTabloid W U ↔ W (foot h) = U (foot h) := by
  have r (V : Tableau shape n) a : (V.symm a).1.1 = 1 ↔ a = V (foot h) := by
    rw [← V.symm_apply_eq]
    have := K h (V.symm a)
    simp [Subtype.ext_iff, Prod.ext_iff, foot]
    omega
  refine ⟨fun H => ?_, fun H a => ?_⟩
  · have := H (W (foot h)); have := r U (W (foot h)); have := r W (W (foot h)); omega
  · have := r U a; have := r W a; have := K h (W.symm a); have := K h (U.symm a)
    omega

/-- The polytabloid of a hook filling: only the identity and the swap of the first column count. -/
private lemma coeff (h : Hook shape m) (hm : 2 ≤ m) {n} {V : Tableau shape n} {a b : Fin n}
    (ha : V (corner h hm) = a) (hb : V (foot h) = b) (U : Tableau shape n) :
    polytabloidCoefficient V U = (if b = U (foot h) then 1 else 0) - if a = U (foot h) then 1 else 0 := by
  have hab : a ≠ b := by rintro rfl; simpa [corner, foot] using V.injective (ha.trans hb.symm)
  have ci (x y : Fin n) (e : (V.symm x).1.2 = (V.symm y).1.2) : x = y ∨ x = a ∨ x = b := by
    rw [← ha, ← hb, ← V.symm_apply_eq, ← V.symm_apply_eq, ← V.symm.injective.eq_iff]
    have := K h (V.symm x)
    have := K h (V.symm y)
    simp only [Subtype.ext_iff, Prod.ext_iff, corner, foot]
    omega
  have cl (σ : Perm (Fin n)) (p : ∀ x, (V.symm (σ x)).1.2 = (V.symm x).1.2) : σ = 1 ∨ σ = swap a b := by
    have fx (x) (e : x ≠ a) (e' : x ≠ b) : σ x = x :=
      ((ci _ _ (p x).symm).resolve_right (not_or.2 ⟨e, e'⟩)).symm
    have := σ.injective.ne hab.symm
    have := ci _ _ (p b)
    refine ((ci _ _ (p a)).elim .inl id).imp (fun _ => ?_) fun _ => ?_ <;> ext x <;>
      by_cases x = a <;> by_cases x = b <;> simp_all [swap_apply_of_ne_of_ne]
  have pτ (x) : (V.symm (swap a b x)).1.2 = (V.symm x).1.2 := by
    rw [swap_apply_def]
    split_ifs with e e <;> simp [e, ← ha, ← hb, corner, foot]
  rw [polytabloidCoefficient, Fintype.sum_eq_add (swap a b) 1 (mt swap_eq_one_iff.1 hab)]
  · simp [same h, hb, hab, pτ]
    omega
  · exact fun σ ⟨e, e'⟩ => if_neg fun ⟨p, _⟩ => (cl σ p).elim e' e

/-- A standard filling with a prescribed nonzero label in the foot. -/
private lemma std (h : Hook shape (m + 1)) (hm : 2 ≤ m + 1) (T : Tableau shape (m + 1))
    (b : Fin (m + 1)) (hb : b ≠ 0) :
    ∃ S : StandardTableau shape (m + 1), S.1 (foot h) = b ∧ S.1 (corner h hm) = 0 := by
  have := Fin.pos_iff_ne_zero.2 hb
  let f (x : shape.cells) : Fin (m + 1) :=
    ⟨if x.1.1 = 0 then x.1.2 + min 1 (x.1.2 + 1 - b) else b, by
      have := K h x; split_ifs <;> omega⟩
  have H (x y : shape.cells) : (f x = f y → x = y) ∧ (x.1.1 = y.1.1 → x.1.2 < y.1.2 → f x < f y) ∧
      (x.1.2 = y.1.2 → x.1.1 < y.1.1 → f x < f y) := by
    have := K h x
    have := K h y
    simp only [f, Fin.ext_iff, Fin.lt_def, Subtype.ext_iff, Prod.ext_iff]
    split_ifs <;> omega
  refine ⟨⟨.ofBijective f ⟨fun x y => (H x y).1,
    (Finite.injective_iff_surjective_of_equiv T).1 fun x y => (H x y).1⟩,
    fun x y => (H x y).2.1, fun x y => (H x y).2.2⟩, rfl,
    (Fin.ext (by simp [f, corner]; omega) : f (corner h hm) = 0)⟩

theorem OMA.solution : OMA.R_mo_86067_R1.H1 := by
  intro n hn shape h T
  rcases n with _ | m
  · omega
  classical
  let : Fintype (StandardTableau shape (m + 1)) := Fintype.ofFinite _
  choose S hS hS' using std h hn T
  let w (b : Fin (m + 1)) X : ℤ := if hb : b = 0 then 0 else if X = S b hb then 1 else 0
  have ws b (U : Tableau shape (m + 1)) : ∑ X, w b X * polytabloidCoefficient X.1 U =
      (if b = U (foot h) then 1 else 0) - if 0 = U (foot h) then 1 else 0 := by
    by_cases hb : b = 0
    · simp [w, hb]
    · simp [w, hb, coeff h hn (hS' b hb) (hS b hb)]
  refine ⟨fun X => w (T (foot h)) X - w (T (corner h hn)) X, fun U => ?_, fun X => ?_⟩
  · rw [coeff h hn rfl rfl, straightenedCoefficient]
    simp only [sub_mul, Finset.sum_sub_distrib, ws]
    ring
  · simp only [w]
    split_ifs <;> norm_num

end
