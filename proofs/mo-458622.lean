import OMAStatements.S_mo_458622

/-!
# Sheaves of sets do not embed localic `∞`-groupoids

Source: https://mathoverflow.net/questions/458622
Credit: @Kay0k1
-/

namespace Mo458622

open OMA.S_mo_458622 CategoryTheory Simplicial Opposite

/-- The edge of a simplex between two vertices. -/
def edge (n : SimplexCategory) (i j : Fin (n.len + 1)) (h : i ≤ j) : ⦋1⦌ ⟶ n :=
  SimplexCategory.Hom.mk ⟨fun k => if k = 0 then i else j, by
    intro k l hkl
    by_cases hk : k = 0
    · by_cases hl : l = 0
      · simp [hk, hl]
      · simp only [hk, hl, if_true, if_false]
        exact h
    · have hl : l ≠ 0 := by
        rintro rfl
        exact hk (le_antisymm hkl (Fin.zero_le _))
      simp [hk, hl]⟩

/-- The vertex of a simplex. -/
abbrev vert (n : SimplexCategory) (i : Fin (n.len + 1)) : ⦋0⦌ ⟶ n := SimplexCategory.const ⦋0⦌ n i

lemma edge_src (n : SimplexCategory) (i j : Fin (n.len + 1)) (h : i ≤ j) :
    SimplexCategory.δ 1 ≫ edge n i j h = vert n i := SimplexCategory.Hom.ext_zero_left _ _ rfl

lemma edge_tgt (n : SimplexCategory) (i j : Fin (n.len + 1)) (h : i ≤ j) :
    SimplexCategory.δ 0 ≫ edge n i j h = vert n j := SimplexCategory.Hom.ext_zero_left _ _ rfl

section

variable {X : SSet.{0}} (hX : OneEdge X) (F : Sh X)

include hX

/-- The two ends of an edge of a sheaf agree. -/
lemma ends_eq (z : F.obj.left _⦋1⦌) :
    F.obj.left.map (SimplexCategory.δ (n := 0) 0).op z = F.obj.left.map (SimplexCategory.δ (n := 0) 1).op z := by
  obtain ⟨⟨v, hv⟩, ⟨e, he⟩⟩ := hX
  let G := F.obj.left
  let y : G _⦋0⦌ := G.map (SimplexCategory.δ (n := 0) 1).op z
  let s : G _⦋1⦌ := G.map (SimplexCategory.σ (n := 0) 0).op y
  have hs : ∀ i : Fin 2, G.map (SimplexCategory.δ (n := 0) i).op s = y := by
    intro i
    have h1 : SimplexCategory.δ (n := 0) i ≫ SimplexCategory.σ 0 = 𝟙 _ :=
      SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)
    have h2 := G.map_comp_apply (SimplexCategory.σ (n := 0) 0).op (SimplexCategory.δ (n := 0) i).op y
    rw [← op_comp, h1, op_id, G.map_id_apply] at h2
    exact h2.symm
  obtain ⟨w, -, hw⟩ := F.property (op ⦋1⦌) (op ⦋0⦌) (SimplexCategory.δ (n := 0) 1).op
    (F.obj.hom.app _ z) y ((hv _).trans (hv _).symm)
  have h3 : z = s := (hw z ⟨rfl, rfl⟩).trans (hw s ⟨(he _).trans (he _).symm, hs 1⟩).symm
  change G.map (SimplexCategory.δ (n := 0) 0).op z = y
  rw [h3]
  exact hs 0

/-- All vertices of a simplex of a sheaf agree. -/
lemma vert_eq (n : SimplexCategory) (z : F.obj.left.obj (op n)) (i j : Fin (n.len + 1)) :
    F.obj.left.map (vert n i).op z = F.obj.left.map (vert n j).op z := by
  have key : ∀ i j : Fin (n.len + 1), i ≤ j →
      F.obj.left.map (vert n i).op z = F.obj.left.map (vert n j).op z := by
    intro i j h
    have h1 := ends_eq hX F (F.obj.left.map (edge n i j h).op z)
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, edge_src,
      edge_tgt] at h1
    exact h1.symm
  rcases le_total i j with h | h
  · exact key i j h
  · exact (key j i h).symm

lemma vert_any (n : SimplexCategory) (z : F.obj.left.obj (op n)) (f g : ⦋0⦌ ⟶ n) :
    F.obj.left.map f.op z = F.obj.left.map g.op z := by
  rw [SimplexCategory.eq_const_of_zero f, SimplexCategory.eq_const_of_zero g]
  exact vert_eq hX F n z _ _

/-- The comparison of a simplex with its vertex and its image in `X`. -/
lemma comparison_bij (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun z : F.obj.left.obj n =>
      ((F.obj.left.map (vert n.unop 0).op z, F.obj.hom.app n z) :
        F.obj.left _⦋0⦌ × X.obj n) := by
  constructor
  · intro z z' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    obtain ⟨w, -, hw⟩ := F.property n (op ⦋0⦌) (vert n.unop 0).op (F.obj.hom.app n z')
      (F.obj.left.map (vert n.unop 0).op z') (NatTrans.naturality_apply F.obj.hom _ z')
    exact (hw z ⟨h2, h1⟩).trans (hw z' ⟨rfl, rfl⟩).symm
  · rintro ⟨y, x⟩
    obtain ⟨⟨v, hv⟩, -⟩ := hX
    obtain ⟨w, ⟨h1, h2⟩, -⟩ := F.property n (op ⦋0⦌) (vert n.unop 0).op x y
      ((hv _).trans (hv _).symm)
    exact ⟨w, Prod.ext h2 h1⟩

/-- Every sheaf is constant. -/
lemma exists_iso : Nonempty ((constSheaf X).obj (F.obj.left _⦋0⦌) ≅ F) := by
  let i : F.obj.left ≅ prodSet (F.obj.left _⦋0⦌) X :=
    NatIso.ofComponents (fun n => (Equiv.ofBijective _ (comparison_bij hX F n)).toIso) (by
      intro n m α
      ext z
      have hz := NatTrans.naturality_apply F.obj.hom α z
      refine Prod.ext ?_ ?_
      swap
      · exact hz
      change F.obj.left.map (vert m.unop 0).op (F.obj.left.map α z) =
        F.obj.left.map (vert n.unop 0).op z
      have h := (F.obj.left.map_comp_apply α (vert m.unop 0).op z).symm
      exact h.trans (vert_any hX F n.unop z (vert m.unop 0 ≫ α.unop) (vert n.unop 0)))
  let j : F.obj ≅ (constOver X).obj (F.obj.left _⦋0⦌) := Over.isoMk i (by
    ext n z
    rfl)
  exact ⟨((IsSheaf X).isoMk j).symm⟩

omit hX in
/-- The components of a map of constant sheaves. -/
def comp {S T : Type} (h : (constSheaf X).obj S ⟶ (constSheaf X).obj T) (n : SimplexCategoryᵒᵖ)
    (z : S × X.obj n) : T × X.obj n :=
  (h.hom.left.app n : (prodSet S X).obj n ⟶ (prodSet T X).obj n) z

omit hX in
lemma const_naturality {S T : Type} (h : (constSheaf X).obj S ⟶ (constSheaf X).obj T)
    (n : SimplexCategoryᵒᵖ) (s : S) (x : X.obj n) :
    (comp h (op ⦋0⦌) (s, X.map (vert n.unop 0).op x)).1 = (comp h n (s, x)).1 := by
  let q : (prodSet S X).obj n := (s, x)
  have h1 := NatTrans.naturality_apply h.hom.left (vert n.unop 0).op q
  exact congrArg (fun k : T × X _⦋0⦌ => k.1) h1

omit hX in
lemma const_over {S T : Type} (h : (constSheaf X).obj S ⟶ (constSheaf X).obj T)
    (n : SimplexCategoryᵒᵖ) (s : S) (x : X.obj n) : (comp h n (s, x)).2 = x := by
  let q : (prodSet S X).obj n := (s, x)
  exact congrArg (fun k : prodSet S X ⟶ X => k.app n q) (Over.w h.hom)

lemma const_equiv : (constSheaf X).IsEquivalence := by
  obtain ⟨⟨v, hv⟩, ⟨e, he⟩⟩ := id hX
  have h1 : (constSheaf X).Faithful := ⟨fun {S T f g} h => by
    ext s
    have h2 := congrArg (fun k : (constSheaf X).obj S ⟶ (constSheaf X).obj T =>
      (comp k (op ⦋0⦌) (s, v)).1) h
    exact h2⟩
  have h2 : (constSheaf X).Full := ⟨fun {S T} h => ⟨↾fun s => (comp h (op ⦋0⦌) (s, v)).1, by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    ext n ⟨s, x⟩
    refine Prod.ext ?_ ?_
    · have h3 := const_naturality h n s x
      rw [hv (X.map (vert n.unop 0).op x)] at h3
      exact h3
    · exact (const_over h n s x).symm⟩⟩
  have h3 : (constSheaf X).EssSurj := ⟨fun F => ⟨_, exists_iso hX F⟩⟩
  exact {}

end

lemma point_trivial (X : SSet.{0}) (hX : ∀ n, ∃ v : X.obj n, ∀ w, w = v) (c : X _⦋2⦌ → ℤ) :
    IsCoboundary X c := by
  obtain ⟨v, hv⟩ := hX (op ⦋2⦌)
  refine ⟨fun _ => c v, fun t => ?_⟩
  rw [hv t]
  ring

/-! ### The example -/

/-- The face of a triple of vertices. -/
def face (n : ℕ) (u : Fin 4 →o Fin (n + 1)) (i : Fin 4) : Fin 3 →o Fin (n + 1) :=
  u.comp (Fin.succAboveOrderEmb i).toOrderHom

/-- Normalized 2-cocycles on the `n`-simplex. -/
def Cell (n : ℕ) : Type :=
  {c : (Fin 3 →o Fin (n + 1)) → ℤ // (∀ t, t 0 = t 1 ∨ t 1 = t 2 → c t = 0) ∧
    ∀ u : Fin 4 →o Fin (n + 1),
      c (face n u 0) - c (face n u 1) + c (face n u 2) - c (face n u 3) = 0}

/-- The simplicial set `K(ℤ, 2)`. -/
def K : SSet.{0} where
  obj n := Cell n.unop.len
  map {n m} α := ↾fun c => ⟨fun t => c.1 (α.unop.toOrderHom.comp t),
    fun t ht => c.2.1 _ (by
      rcases ht with h | h
      · exact Or.inl (congrArg α.unop.toOrderHom h)
      · exact Or.inr (congrArg α.unop.toOrderHom h)),
    fun u => c.2.2 (α.unop.toOrderHom.comp u)⟩
  map_id n := by
    ext c
    rfl
  map_comp α β := by
    ext c
    rfl

lemma cell_zero (n : ℕ) (hn : n < 2) (c c' : Cell n) : c = c' := by
  apply Subtype.ext
  funext t
  have h : t 0 = t 1 ∨ t 1 = t 2 := by
    have h1 : t 0 ≤ t 1 := t.monotone (by decide)
    have h2 : t 1 ≤ t 2 := t.monotone (by decide)
    have h3 := (t 2).isLt
    simp only [Fin.ext_iff, Fin.le_def] at *
    omega
  rw [c.2.1 t h, c'.2.1 t h]

/-- The zero cocycle. -/
def zeroCell (n : ℕ) : Cell n := ⟨fun _ => 0, fun _ _ => rfl, fun _ => by norm_num⟩

lemma oneEdge : OneEdge K :=
  ⟨⟨zeroCell 0, fun w => cell_zero 0 (by norm_num) w _⟩,
    ⟨zeroCell 1, fun w => cell_zero 1 (by norm_num) w _⟩⟩

lemma triangle_cocycle : ∀ a b c d : Fin 3, a ≤ b → b ≤ c → c ≤ d →
    (if b < c ∧ c < d then (1 : ℤ) else 0) - (if a < c ∧ c < d then 1 else 0) +
      (if a < b ∧ b < d then 1 else 0) - (if a < b ∧ b < c then 1 else 0) = 0 := by
  decide

/-- The generator on the triangle. -/
def oneCell : Cell 2 := ⟨fun t => if t 0 < t 1 ∧ t 1 < t 2 then 1 else 0, by
    intro t ht
    apply if_neg
    rintro ⟨h1, h2⟩
    rcases ht with h | h
    · exact h1.ne h
    · exact h2.ne h, by
    intro u
    exact triangle_cocycle (u 0) (u 1) (u 2) (u 3) (u.monotone (by decide)) (u.monotone (by decide))
      (u.monotone (by decide))⟩

/-- The fundamental class. -/
def fund (c : K _⦋2⦌) : ℤ := (show Cell 2 from c).1 OrderHom.id

lemma fund_cocycle : IsCocycle K fund := fun t => t.2.2 OrderHom.id

lemma fund_nontrivial : ¬ IsCoboundary K fund := by
  rintro ⟨b, hb⟩
  have h1 := hb (zeroCell 2)
  have h2 := hb oneCell
  have h3 : ∀ x y : K _⦋1⦌, b x = b y := fun x y => congrArg b (cell_zero 1 (by norm_num) x y)
  have h4 : fund (zeroCell 2) = 0 := rfl
  have h5 : fund oneCell = 1 := rfl
  rw [h4, h3 (K.δ 1 (zeroCell 2)) (K.δ 0 (zeroCell 2)), h3 (K.δ 2 (zeroCell 2)) (K.δ 0 (zeroCell 2))] at h1
  rw [h5, h3 (K.δ 1 oneCell) (K.δ 0 (zeroCell 2)), h3 (K.δ 2 oneCell) (K.δ 0 (zeroCell 2)),
    h3 (K.δ 0 oneCell) (K.δ 0 (zeroCell 2))] at h2
  omega

end Mo458622

open OMA.S_mo_458622 Mo458622 in
theorem OMA.solution : type_of% @OMA.S_mo_458622.main :=
  ⟨fun _ hX => const_equiv hX, fun X hX c _ => point_trivial X hX c,
    K, oneEdge, fund, fund_cocycle, fund_nontrivial⟩
