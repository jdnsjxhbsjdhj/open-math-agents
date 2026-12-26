import OMAStatements.S_mo_413366
import Mathlib

open CategoryTheory Simplicial SSet Limits Opposite OMA.S_mo_413366

universe u

lemma S413366homExt {A B : Strat.{u}} {f g : A ⟶ B} (h : Strat.Hom.f f = Strat.Hom.f g) : f = g := by
  obtain ⟨f, _⟩ := f
  obtain ⟨g, _⟩ := g
  obtain rfl : f = g := h
  rfl

namespace A413366

/-- A simplex of the standard simplex from a monotone map. -/
abbrev sm {k n : ℕ} (β : Fin (k + 1) →o Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋k⦌ :=
  SSet.stdSimplex.objMk (n := ⦋n⦌) (m := op ⦋k⦌) β

lemma edge_degenerate {a : ℕ} (x : (Δ[a] : SSet.{u}) _⦋1⦌) :
    x ∈ (Δ[a] : SSet.{u}).degenerate 1 ↔ x 0 = x 1 := by
  rw [← not_iff_not, ← mem_nonDegenerate_iff_notMem_degenerate,
    SSet.stdSimplex.mem_nonDegenerate_iff_strictMono]
  constructor
  · intro h
    exact (h (by decide : (0 : Fin 2) < 1)).ne
  · intro h i j hij
    have h0 : ∀ i j : Fin (1 + 1), i < j → i = 0 ∧ j = 1 := by decide
    obtain ⟨h1, h2⟩ := h0 i j hij
    subst h1 h2
    exact lt_of_le_of_ne (SSet.stdSimplex.monotone_apply x (by decide)) h

/-- The value of a map out of a horn at a vertex. -/
lemma horn_app {m a : ℕ} {k : Fin (m + 1)} (g : (Λ[m, k] : SSet.{u}) ⟶ Δ[a]) {r : ℕ}
    (t : (Λ[m, k] : SSet.{u}) _⦋r⦌) (i : Fin (r + 1)) (s : (Λ[m, k] : SSet.{u}) _⦋0⦌)
    (hs : s.1 0 = t.1 i) : (g.app _ t : (Δ[a] : SSet.{u}) _⦋r⦌) i =
      (g.app _ s : (Δ[a] : SSet.{u}) _⦋0⦌) 0 := by
  have h1 : s = (Λ[m, k] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋r⦌ i).op t := by
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun j => ?_)
    rw [show j = 0 from Subsingleton.elim (α := Fin 1) j 0, hs]
    rfl
  have h2 := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋r⦌ i).op) t
  have h3 := h2.symm.trans (congrArg (g.app _) h1.symm) |>.symm
  exact (DFunLike.congr_fun h3 0).symm

/-- A map between standard simplices is determined by its vertices. -/
lemma app_apply {m a : ℕ} (g : (Δ[m] : SSet.{u}) ⟶ Δ[a]) {r : ℕ} (t : (Δ[m] : SSet.{u}) _⦋r⦌)
    (i : Fin (r + 1)) : (g.app _ t : (Δ[a] : SSet.{u}) _⦋r⦌) i =
      (g.app _ (sm (OrderHom.const _ (t i))) : (Δ[a] : SSet.{u}) _⦋0⦌) 0 := by
  have h2 := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ ⦋r⦌ i).op) t
  exact (DFunLike.congr_fun h2 0).symm

/-- The lifting property for maps between standard simplices. -/
lemma lift_aux {m a b : ℕ} (hm : 1 ≤ m) (k : Fin (m + 1)) (p : (Δ[a] : SSet.{u}) ⟶ Δ[b])
    (g : complicialHorn.{u} m k ⟶ one.obj Δ[a]) (h : complicial.{u} m k ⟶ one.obj Δ[b])
    (hgh : g ≫ one.map p = hornInclusion m k ≫ h) :
    ∃ G : complicial.{u} m k ⟶ one.obj Δ[a], hornInclusion m k ≫ G = g ∧ G ≫ one.map p = h := by
  let g' : (Λ[m, k] : SSet.{u}) ⟶ Δ[a] := Strat.Hom.f g
  let h' : (Δ[m] : SSet.{u}) ⟶ Δ[b] := Strat.Hom.f h
  have hgh' : g' ≫ p = Λ[m, k].ι ≫ h' := congrArg Strat.Hom.f hgh
  -- it is enough to give the vertices
  suffices H : ∃ w : Fin (m + 1) →o Fin (a + 1),
      (∀ (r : ℕ) (t : (Λ[m, k] : SSet.{u}) _⦋r⦌) (i : Fin (r + 1)),
        (g'.app _ t : (Δ[a] : SSet.{u}) _⦋r⦌) i = w (t.1 i)) ∧
      (∀ j, (p.app _ (sm (OrderHom.const _ (w j))) : (Δ[b] : SSet.{u}) _⦋0⦌) 0 =
        (h'.app _ (sm (OrderHom.const _ j)) : (Δ[b] : SSet.{u}) _⦋0⦌) 0) ∧
      ∀ x : (Δ[m] : SSet.{u}) _⦋1⦌, x ∈ (complicial.{u} m k).marked 1 → w (x 0) = w (x 1) by
    obtain ⟨w, h1, h2, h3⟩ := H
    let G : (Δ[m] : SSet.{u}) ⟶ Δ[a] := SSet.stdSimplex.map (SimplexCategory.Hom.mk w)
    refine ⟨Strat.Hom.mk G ?_, ?_, ?_⟩
    · intro r x hx
      rcases Nat.lt_or_ge r 2 with hr | hr
      · interval_cases r
        · rw [(complicial.{u} m k).marked_zero] at hx
          exact hx.elim
        · exact Or.inr ((edge_degenerate _).2 (h3 x hx))
      · exact Or.inl hr
    · refine S413366homExt (NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun t => ?_))
      exact SSet.stdSimplex.ext _ _ fun i => (h1 r.unop.len t i).symm
    · refine S413366homExt (NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun t => ?_))
      refine SSet.stdSimplex.ext (n := b) (d := r.unop.len) _ _ fun i => ?_
      refine (app_apply p (r := r.unop.len) (G.app _ t) i).trans ?_
      refine Eq.trans ?_ (app_apply h' (r := r.unop.len) t i).symm
      exact h2 _
  have hv : ∀ s : (Λ[m, k] : SSet.{u}) _⦋0⦌,
      (p.app _ (g'.app _ s) : (Δ[b] : SSet.{u}) _⦋0⦌) 0 =
        (h'.app _ s.1 : (Δ[b] : SSet.{u}) _⦋0⦌) 0 := fun s =>
    congrArg (fun y : (Δ[b] : SSet.{u}) _⦋0⦌ => y 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hgh' (op ⦋0⦌)) s)
  have hc : ∀ (n : ℕ) (y : (Δ[n] : SSet.{u}) _⦋0⦌) (j : Fin (n + 1)), y 0 = j →
      y = sm (OrderHom.const _ j) := by
    intro n y j hj
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    rw [show i = 0 from Subsingleton.elim (α := Fin 1) i 0, hj]
    rfl
  rcases hm.lt_or_eq with hm | rfl
  · -- all vertices lie in the horn
    have hmem : ∀ j : Fin (m + 1), sm (OrderHom.const (Fin (0 + 1)) j) ∈
        (Λ[m, k] : (Δ[m] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      intro j
      rw [mem_horn_iff_notMem_range]
      obtain ⟨l, h1, h2, h3⟩ : ∃ l : ℕ, l ≤ m ∧ l ≠ k ∧ l ≠ j := by
        by_cases h0 : (0 : ℕ) ≠ k ∧ (0 : ℕ) ≠ j
        · exact ⟨0, by omega, h0⟩
        by_cases h1 : (1 : ℕ) ≠ k ∧ (1 : ℕ) ≠ j
        · exact ⟨1, by omega, h1⟩
        exact ⟨2, by omega, by omega, by omega⟩
      refine ⟨⟨l, by omega⟩, fun h => h2 (congrArg Fin.val h), ?_⟩
      rintro ⟨i, hi⟩
      exact h3 (congrArg Fin.val hi).symm
    let vx : Fin (m + 1) → (Λ[m, k] : SSet.{u}) _⦋0⦌ := fun j => ⟨_, hmem j⟩
    let w : Fin (m + 1) → Fin (a + 1) := fun j => (g'.app _ (vx j) : (Δ[a] : SSet.{u}) _⦋0⦌) 0
    have key : ∀ (r : ℕ) (t : (Λ[m, k] : SSet.{u}) _⦋r⦌) (i : Fin (r + 1)),
        (g'.app _ t : (Δ[a] : SSet.{u}) _⦋r⦌) i = w (t.1 i) :=
      fun r t i => horn_app g' t i (vx (t.1 i)) rfl
    have hedge : ∀ i j : Fin (m + 1), ∀ hij : i ≤ j, (∃ l : ℕ, l ≤ m ∧ l ≠ k ∧ l ≠ i ∧ l ≠ j) →
        SSet.stdSimplex.edge m i j hij ∈ (Λ[m, k] : (Δ[m] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
      rintro i j hij ⟨l, h1, h2, h3, h4⟩
      rw [mem_horn_iff_notMem_range]
      refine ⟨⟨l, by omega⟩, fun h => h2 (congrArg Fin.val h), ?_⟩
      rintro ⟨q, hq⟩
      fin_cases q
      · exact h3 (congrArg Fin.val hq).symm
      · exact h4 (congrArg Fin.val hq).symm
    have hle : ∀ i j : Fin (m + 1), i ≤ j → (∃ l : ℕ, l ≤ m ∧ l ≠ k ∧ l ≠ i ∧ l ≠ j) →
        w i ≤ w j := by
      intro i j hij hl
      let t : (Λ[m, k] : SSet.{u}) _⦋1⦌ := ⟨_, hedge i j hij hl⟩
      have h1 := key 1 t 0
      have h2 := key 1 t 1
      have h3 := SSet.stdSimplex.monotone_apply (g'.app _ t) (by decide : (0 : Fin 2) ≤ 1)
      exact (h1.symm.le.trans h3).trans h2.le
    have hmark : ∀ t : (Λ[m, k] : SSet.{u}) _⦋1⦌, t ∈ (complicialHorn.{u} m k).marked 1 →
        w (t.1 0) = w (t.1 1) := by
      intro t ht
      have h1 := (g.map_marked 1 t ht).resolve_left (by omega)
      have h2 := (edge_degenerate _).1 h1
      exact (key 1 t 0).symm.trans (h2.trans (key 1 t 1))
    have hw : Monotone w := by
      intro i j hij
      by_cases hl : ∃ l : ℕ, l ≤ m ∧ l ≠ k ∧ l ≠ i ∧ l ≠ j
      · exact hle i j hij hl
      push Not at hl
      have hij' := Fin.le_def.1 hij
      have h0 := hl 0; have h1 := hl 1; have h2 := hl 2; have h3 := hl 3
      have hm2 : m = 2 := by omega
      subst hm2
      by_cases hk0 : (k : ℕ) = 0
      · -- the edge `{0, 1}` is marked
        have hi : (i : ℕ) = 1 := by omega
        have hj : (j : ℕ) = 2 := by omega
        have h4 : w 0 = w 1 := by
          refine hmark ⟨_, hedge 0 1 (by decide) ⟨2, by omega, by omega, by decide, by decide⟩⟩
            (Or.inr ⟨le_rfl, fun q hq => ?_⟩)
          have : (q : ℕ) = 0 ∨ (q : ℕ) = 1 := by
            rcases hq with hq | hq | hq
            · omega
            · left; rw [hq]; exact hk0
            · omega
          rcases this with h | h
          · exact ⟨0, Fin.ext h.symm⟩
          · exact ⟨1, Fin.ext h.symm⟩
        have h5 := hle 0 2 (by decide) ⟨1, by omega, by omega, by decide, by decide⟩
        have hi' : i = 1 := Fin.ext hi
        have hj' : j = 2 := Fin.ext hj
        rw [hi', hj', ← h4]
        exact h5
      · by_cases hk1 : (k : ℕ) = 1
        · -- the edge `{0, 2}` is a composite
          have hi' : i = 0 := Fin.ext (by change (i : ℕ) = 0; omega)
          have hj' : j = 2 := Fin.ext (by change (j : ℕ) = 2; omega)
          rw [hi', hj']
          exact (hle 0 1 (by decide) ⟨2, by omega, by omega, by decide, by decide⟩).trans
            (hle 1 2 (by decide) ⟨0, by omega, by omega, by decide, by decide⟩)
        · -- the edge `{1, 2}` is marked
          have hk2 : (k : ℕ) = 2 := by omega
          have hi' : i = 0 := Fin.ext (by change (i : ℕ) = 0; omega)
          have hj' : j = 1 := Fin.ext (by change (j : ℕ) = 1; omega)
          have h4 : w 1 = w 2 := by
            refine hmark ⟨_, hedge 1 2 (by decide) ⟨0, by omega, by omega, by decide, by decide⟩⟩
              (Or.inr ⟨le_rfl, fun q hq => ?_⟩)
            have : (q : ℕ) = 1 ∨ (q : ℕ) = 2 := by
              rcases hq with hq | hq | hq
              · omega
              · right; rw [hq]; exact hk2
              · omega
            rcases this with h | h
            · exact ⟨0, Fin.ext h.symm⟩
            · exact ⟨1, Fin.ext h.symm⟩
          have h5 := hle 0 2 (by decide) ⟨1, by omega, by omega, by decide, by decide⟩
          rw [hi', hj', h4]
          exact h5
    refine ⟨⟨w, hw⟩, key, fun j => ?_, fun x hx => ?_⟩
    · have h1 := hv (vx j)
      rw [hc a (g'.app _ (vx j)) (w j) rfl] at h1
      exact h1
    · rcases hx with hx | ⟨-, hx⟩
      · exact congrArg w ((edge_degenerate _).1 hx)
      · have hk : ∃ i, x i = k := hx k (Or.inr (Or.inl rfl))
        have hxm : x ∈ (Λ[m, k] : (Δ[m] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := by
          rw [mem_horn_iff_notMem_range]
          obtain ⟨l, h1, h2, h3⟩ : ∃ l : ℕ, l ≤ m ∧ l ≠ (x 0 : ℕ) ∧ l ≠ (x 1 : ℕ) := by
            by_cases h0 : (0 : ℕ) ≠ (x 0 : ℕ) ∧ (0 : ℕ) ≠ (x 1 : ℕ)
            · exact ⟨0, by omega, h0⟩
            by_cases h1 : (1 : ℕ) ≠ (x 0 : ℕ) ∧ (1 : ℕ) ≠ (x 1 : ℕ)
            · exact ⟨1, by omega, h1⟩
            exact ⟨2, by omega, by omega, by omega⟩
          have hr : (⟨l, by omega⟩ : Fin (m + 1)) ∉ Set.range x := by
            rintro ⟨q, hq⟩
            fin_cases q
            · exact h2 (congrArg Fin.val hq).symm
            · exact h3 (congrArg Fin.val hq).symm
          exact ⟨_, fun h => hr (by rw [h]; exact hk), hr⟩
        exact hmark ⟨x, hxm⟩ (Or.inr ⟨le_rfl, hx⟩)
  · -- horns of dimension one: a vertex
    have hmem : sm (OrderHom.const (Fin (0 + 1)) k) ∈
        (Λ[1, k] : (Δ[1] : SSet.{u}).Subcomplex).obj (op ⦋0⦌) := by
      rw [mem_horn_iff_notMem_range]
      have h0 : ∀ k : Fin (1 + 1), k.rev ≠ k := by decide
      refine ⟨k.rev, h0 k, ?_⟩
      rintro ⟨i, hi⟩
      exact h0 k hi.symm
    let v0 : (Λ[1, k] : SSet.{u}) _⦋0⦌ := ⟨_, hmem⟩
    let w0 : Fin (a + 1) := (g'.app _ v0 : (Δ[a] : SSet.{u}) _⦋0⦌) 0
    have hh : ∀ j, (h'.app _ (sm (OrderHom.const _ j)) : (Δ[b] : SSet.{u}) _⦋0⦌) 0 =
        (h'.app _ (sm (OrderHom.const _ k)) : (Δ[b] : SSet.{u}) _⦋0⦌) 0 := by
      have h1 : (sm OrderHom.id : (Δ[1] : SSet.{u}) _⦋1⦌) ∈ (complicial.{u} 1 k).marked 1 :=
        Or.inr ⟨le_rfl, fun q _ => ⟨q, rfl⟩⟩
      have h2 := (edge_degenerate _).1 ((h.map_marked 1 _ h1).resolve_left (by omega))
      have h3 := app_apply h' (sm OrderHom.id : (Δ[1] : SSet.{u}) _⦋1⦌) 0
      have h4 := app_apply h' (sm OrderHom.id : (Δ[1] : SSet.{u}) _⦋1⦌) 1
      have h5 : (h'.app _ (sm (OrderHom.const _ 0)) : (Δ[b] : SSet.{u}) _⦋0⦌) 0 =
          (h'.app _ (sm (OrderHom.const _ 1)) : (Δ[b] : SSet.{u}) _⦋0⦌) 0 :=
        h3.symm.trans (h2.trans h4)
      have h6 : ∀ j : Fin (1 + 1), j = 0 ∨ j = 1 := by decide
      intro j
      rcases h6 j with rfl | rfl <;> rcases h6 k with rfl | rfl
      · rfl
      · exact h5
      · exact h5.symm
      · rfl
    refine ⟨OrderHom.const _ w0, fun r t i => ?_, fun j => ?_, fun _ _ => rfl⟩
    · refine horn_app g' t i v0 ?_
      obtain ⟨j, hj, hj'⟩ := (mem_horn_iff_notMem_range _ _).1 t.2
      have h6 : ∀ x j k : Fin (1 + 1), j ≠ k → x ≠ j → k = x := by decide
      exact h6 _ j k hj fun h => hj' ⟨i, h⟩
    · rw [hh]
      have h1 := hv v0
      rw [hc a (g'.app _ v0) w0 rfl] at h1
      exact h1

lemma one_fib {a b : ℕ} (p : (Δ[a] : SSet.{u}) ⟶ Δ[b]) : IsFibration (one.map p) := by
  intro m k hm
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨G, h1, h2⟩ := lift_aux hm k p f g sq.w
  exact ⟨⟨⟨G, h1, h2⟩⟩⟩

lemma one_complicial {n : ℕ} (hn : 1 ≤ n) (a : ℕ) : IsComplicial n (one.{u}.obj Δ[a]) where
  fill m k hm g := by
    let p : (Δ[a] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.map (SimplexCategory.const _ ⦋0⦌ 0)
    let q : (Δ[m] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.map (SimplexCategory.const _ ⦋0⦌ 0)
    have hsub : ∀ (r : ℕ) (x y : (Δ[0] : SSet.{u}) _⦋r⦌), x = y := fun r x y =>
      SSet.stdSimplex.ext _ _ fun i => Subsingleton.elim (α := Fin 1) _ _
    obtain ⟨G, h1, -⟩ := lift_aux hm k p g (Strat.Hom.mk q (by
      intro r x hx
      rcases Nat.lt_or_ge r 2 with hr | hr
      · interval_cases r
        · rw [(complicial.{u} m k).marked_zero] at hx
          exact hx.elim
        · exact Or.inr ((edge_degenerate _).2 (Subsingleton.elim (α := Fin 1) _ _))
      · exact Or.inl hr)) (S413366homExt (NatTrans.ext (funext fun r =>
        ConcreteCategory.hom_ext _ _ fun t => hsub r.unop.len _ _)))
    exact ⟨G, h1⟩
  thin m k g hg := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine Or.inr ((edge_degenerate _).2 ?_)
      let x : (Δ[a] : SSet.{u}) _⦋2⦌ := yonedaEquiv (Strat.Hom.f g)
      have key : ∀ j : Fin 3, (j : ℕ) + 1 = k ∨ (j : ℕ) = k + 1 →
          x (j.succAbove 0) = x (j.succAbove 1) := fun j hj =>
        (edge_degenerate _).1 ((hg j hj).resolve_left (by omega))
      change x (k.succAbove 0) = x (k.succAbove 1)
      have m1 := SSet.stdSimplex.monotone_apply x (by decide : (0 : Fin 3) ≤ 1)
      have m2 := SSet.stdSimplex.monotone_apply x (by decide : (1 : Fin 3) ≤ 2)
      clear hg
      fin_cases k
      · have h : x 0 = x 2 := key 1 (by decide)
        exact le_antisymm m2 (h.symm.le.trans m1)
      · have h : x 1 = x 2 := key 0 (by decide)
        have h' : x 0 = x 1 := key 2 (by decide)
        exact h'.trans h
      · have h : x 0 = x 2 := key 1 (by decide)
        exact le_antisymm m1 (m2.trans h.symm.le)
    · exact Or.inl (by omega)
  trivial r hr := Set.eq_univ_of_forall fun x => Or.inl (by omega)

end A413366

open CategoryTheory Simplicial SSet Limits Opposite OMA.S_mo_413366

namespace B413366

/-- A nondegenerate simplex with all vertices is the fundamental one. -/
lemma eq_top {m r : ℕ} (x : (Δ[m] : SSet.{u}) _⦋r⦌) (hx : x ∉ (Δ[m] : SSet.{u}).degenerate r)
    (h : ∀ j, ∃ i, x i = j) : r = m ∧ ∀ i : Fin (r + 1), (x i : ℕ) = i := by
  rw [← mem_nonDegenerate_iff_notMem_degenerate,
    SSet.stdSimplex.mem_nonDegenerate_iff_strictMono] at hx
  have h1 : Function.Bijective x := ⟨hx.injective, h⟩
  have h2 := Fintype.card_of_bijective h1
  simp only [Fintype.card_fin] at h2
  obtain rfl : r = m := by omega
  refine ⟨rfl, fun i => ?_⟩
  have h3 : StrictMono (id : Fin (r + 1) → Fin (r + 1)) := strictMono_id
  have h4 := (hx.range_inj h3).1 (by rw [h1.2.range_eq, Set.range_id])
  exact congrArg Fin.val (congrFun h4 i)

lemma top_marked (m : ℕ) (hm : 1 ≤ m) (k : Fin (m + 1)) :
    (yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))) ∈ (complicial.{u} m k).marked m :=
  Or.inr ⟨hm, fun j _ => ⟨j, rfl⟩⟩

lemma marked_of_map {m : ℕ} (hm : 1 ≤ m) {k : Fin (m + 1)} {A : Strat.{u}}
    (g : complicial.{u} m k ⟶ A) : yonedaEquiv (Strat.Hom.f g) ∈ A.marked m :=
  g.map_marked m _ (top_marked m hm k)

/-- A marked triangle is a map from the complicial triangle. -/
def ofMarked {A : Strat.{u}} (x : A.X _⦋2⦌) (hx : x ∈ A.marked 2) :
    complicial.{u} 2 1 ⟶ A :=
  Strat.Hom.mk (yonedaEquiv.symm x) (by
    intro r y hy
    by_cases hy' : y ∈ (Δ[2] : SSet.{u}).degenerate r
    · exact A.degenerate_subset r (degenerate_app_apply hy' _)
    · obtain ⟨-, h⟩ := hy.resolve_left hy'
      obtain ⟨rfl, h2⟩ := eq_top y hy' fun j => h j (by
        have : ∀ j : Fin 3, (j : ℕ) + 1 = (1 : Fin 3) ∨ j = 1 ∨ (j : ℕ) = (1 : Fin 3) + 1 := by
          decide
        exact this j)
      obtain rfl : y = yonedaEquiv (𝟙 Δ[2]) := SSet.stdSimplex.ext _ _ fun i => Fin.ext (h2 i)
      exact (yonedaEquiv_symm_app_id x).symm ▸ hx)

/-- Two composable edges define a map from the complicial horn. -/
lemma exists_horn {A : Strat.{u}} (a b : A.X _⦋1⦌) (hab : A.X.δ 0 a = A.X.δ 1 b) :
    ∃ g : complicialHorn.{u} 2 1 ⟶ A,
      horn₂₁.ι₀₁ ≫ Strat.Hom.f g = yonedaEquiv.symm a ∧
      horn₂₁.ι₁₂ ≫ Strat.Hom.f g = yonedaEquiv.symm b := by
  have hw : SSet.stdSimplex.δ (0 : Fin 2) ≫ yonedaEquiv.symm a =
      SSet.stdSimplex.δ (1 : Fin 2) ≫ yonedaEquiv.symm b := by
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hab]
  refine ⟨Strat.Hom.mk (horn₂₁.isPushout.desc _ _ hw) ?_, horn₂₁.isPushout.inl_desc _ _ _,
    horn₂₁.isPushout.inr_desc _ _ _⟩
  intro r x hx
  have hx' : x ∈ (Λ[2, 1] : SSet.{u}).degenerate r := by
    refine (degenerate_iff_of_mono Λ[2, 1].ι x).1 (hx.resolve_right fun h => ?_)
    obtain ⟨j, -, hj⟩ := (mem_horn_iff_notMem_range _ _).1 x.2
    refine hj (h.2 j ?_)
    have : ∀ j : Fin 3, (j : ℕ) + 1 = (1 : Fin 3) ∨ j = 1 ∨ (j : ℕ) = (1 : Fin 3) + 1 := by
      decide
    exact this j
  exact A.degenerate_subset r (degenerate_app_apply hx' _)

/-- The faces of a map from a triangle given on the horn. -/
lemma faces {Y : SSet.{u}} (G : (Δ[2] : SSet.{u}) ⟶ Y) (g : (Λ[2, 1] : SSet.{u}) ⟶ Y)
    (hG : Λ[2, 1].ι ≫ G = g) (a b : Y _⦋1⦌) (ha : horn₂₁.ι₀₁ ≫ g = yonedaEquiv.symm a)
    (hb : horn₂₁.ι₁₂ ≫ g = yonedaEquiv.symm b) :
    Y.δ 2 (yonedaEquiv G) = a ∧ Y.δ 0 (yonedaEquiv G) = b := by
  constructor
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 1 2 (by simp), Category.assoc, hG, ha,
      Equiv.apply_symm_apply]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 1 0 (by simp), Category.assoc, hG, hb,
      Equiv.apply_symm_apply]

/-- Two marked triangles with the same edges `01` and `12` have homotopic third edges. -/
lemma homotopy {n : ℕ} {A : Strat.{u}} (hA : IsComplicial n A) (s t : A.X _⦋2⦌)
    (hs : s ∈ A.marked 2) (ht : t ∈ A.marked 2) (h2 : A.X.δ 2 s = A.X.δ 2 t)
    (h0 : A.X.δ 0 s = A.X.δ 0 t) :
    ∃ r ∈ A.marked 2, A.X.δ 2 r = A.X.δ 1 s ∧ A.X.δ 1 r = A.X.δ 1 t ∧
      A.X.δ 0 r = A.X.σ 0 (A.X.δ 0 (A.X.δ 0 s)) := by
  let f₀ : (Δ[2] : SSet.{u}) ⟶ A.X := yonedaEquiv.symm (A.X.σ 1 (A.X.δ 0 s))
  let f₂ : (Δ[2] : SSet.{u}) ⟶ A.X := yonedaEquiv.symm t
  let f₃ : (Δ[2] : SSet.{u}) ⟶ A.X := yonedaEquiv.symm s
  obtain ⟨g, g0, g2, g3⟩ := horn₃₁.exists_desc f₀ f₂ f₃ (by
      simp only [f₀, f₃, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      congr 1
      exact A.X.δ_comp_σ_succ_apply (i := 1) _) (by
      simp only [f₀, f₂, SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      congr 1
      rw [← h0]
      exact A.X.δ_comp_σ_self_apply (i := 1) _) (by
      simp only [f₂, f₃, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, h2])
  let g' : complicialHorn.{u} 3 1 ⟶ A := Strat.Hom.mk g (by
    intro r x hx
    by_cases hx' : x ∈ (Λ[3, 1] : SSet.{u}).degenerate r
    · exact A.degenerate_subset r (degenerate_app_apply hx' _)
    have hx1 : x.1 ∉ (Δ[3] : SSet.{u}).degenerate r := fun h =>
      hx' ((degenerate_iff_of_mono Λ[3, 1].ι x).1 h)
    obtain ⟨-, h⟩ := hx.resolve_left hx1
    obtain ⟨j, hj1, hj⟩ := (mem_horn_iff_notMem_range _ _).1 x.2
    have hall : ∀ l : Fin 4, l ≠ 3 → ∃ i, x.1 i = l := by
      intro l hl
      refine h l ?_
      have : ∀ l : Fin 4, l ≠ 3 →
          ((l : ℕ) + 1 = (1 : Fin 4) ∨ l = 1 ∨ (l : ℕ) = (1 : Fin 4) + 1) := by decide
      exact this l hl
    obtain rfl : j = 3 := by
      by_contra hj3
      exact hj (hall j hj3)
    -- `x` is the image of a simplex of the face
    have hx3 : ∀ i, x.1 i ≠ 3 := fun i hi => hj ⟨i, hi⟩
    let y : (Δ[2] : SSet.{u}) _⦋r⦌ := SSet.stdSimplex.objMk (n := ⦋2⦌) (m := op ⦋r⦌)
      ⟨fun i => ⟨x.1 i, by
        have h1 := hx3 i; have h2 := (x.1 i).2
        have h3 : (x.1 i : ℕ) ≠ 3 := fun h => h1 (Fin.ext h)
        change (x.1 i : ℕ) < 3
        omega⟩, fun i j hij => SSet.stdSimplex.monotone_apply x.1 hij⟩
    have hyx : horn₃₁.ι₃.app (op ⦋r⦌) y = x := by
      refine Subtype.ext (SSet.stdSimplex.ext _ _ fun i => ?_)
      have h1 : ((horn₃₁.ι₃.app (op ⦋r⦌) y).1 : (Δ[3] : SSet.{u}) _⦋r⦌) i =
          (3 : Fin 4).succAbove (y i) := rfl
      rw [h1]
      ext
      rw [Fin.succAbove_of_castSucc_lt _ _ (by
        have h2 := (y i).2
        rw [Fin.lt_def]; change (y i : ℕ) < 3; exact h2)]
      rfl
    have hy' : y ∉ (Δ[2] : SSet.{u}).degenerate r := fun h =>
      hx' (hyx ▸ degenerate_app_apply h _)
    obtain ⟨rfl, hy2⟩ := eq_top y hy' fun l => by
      obtain ⟨i, hi⟩ := hall l.castSucc (by revert l; decide)
      have hi' : (x.1 i : ℕ) = l := congrArg Fin.val hi
      exact ⟨i, Fin.ext hi'⟩
    have hyx' : x = horn₃₁.ι₃.app (op ⦋2⦌) (SSet.yonedaEquiv (𝟙 Δ[2])) :=
      hyx.symm.trans (congrArg _ (SSet.stdSimplex.ext _ _ fun i => Fin.ext (hy2 i)))
    rw [hyx']
    have h5 := ConcreteCategory.congr_hom (NatTrans.congr_app g3 (op ⦋2⦌)) (SSet.yonedaEquiv (𝟙 Δ[2]))
    have h6 : g.app (op ⦋2⦌) (horn₃₁.ι₃.app (op ⦋2⦌) (SSet.yonedaEquiv (𝟙 Δ[2]))) = s := by
      refine h5.trans ?_
      exact yonedaEquiv_symm_app_id s
    exact Set.mem_of_eq_of_mem h6 hs)
  obtain ⟨G, hG⟩ := hA.fill 3 1 (by omega) g'
  let G' : (Δ[3] : SSet.{u}) ⟶ A.X := Strat.Hom.f G
  have hG' : Λ[3, 1].ι ≫ G' = g := congrArg Strat.Hom.f hG
  let w : A.X _⦋3⦌ := yonedaEquiv G'
  have w0 : A.X.δ 0 w = A.X.σ 1 (A.X.δ 0 s) := by
    change A.X.δ 0 (yonedaEquiv G') = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 1 0 (by simp), Category.assoc, hG', g0,
      Equiv.apply_symm_apply]
  have w2 : A.X.δ 2 w = t := by
    change A.X.δ 2 (yonedaEquiv G') = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 1 2 (by simp), Category.assoc, hG', g2,
      Equiv.apply_symm_apply]
  have w3 : A.X.δ 3 w = s := by
    change A.X.δ 3 (yonedaEquiv G') = _
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι 1 3 (by simp), Category.assoc, hG', g3,
      Equiv.apply_symm_apply]
  refine ⟨A.X.δ 1 w, ?_, ?_, ?_, ?_⟩
  · refine hA.thin 1 1 G fun j hj => ?_
    have : ∀ j : Fin 4, ((j : ℕ) + 1 = (1 : Fin 4) ∨ (j : ℕ) = (1 : Fin 4) + 1) →
        j = 0 ∨ j = 2 := by decide
    rcases this j hj with rfl | rfl
    · change A.X.δ 0 w ∈ _
      rw [w0]
      exact A.degenerate_subset 2 (A.X.σ_mem_degenerate _ _)
    · change A.X.δ 2 w ∈ _
      rw [w2]
      exact ht
  · rw [← w3]
    exact (A.X.δ_comp_δ_apply (i := 1) (j := 2) (by decide) w).symm
  · rw [← w2]
    exact (A.X.δ_comp_δ_apply (i := 1) (j := 1) (by decide) w).symm
  · have h1 : A.X.δ 0 (A.X.δ 1 w) = A.X.δ 0 (A.X.δ 0 w) :=
      A.X.δ_comp_δ_apply (i := 0) (j := 0) (by decide) w
    rw [h1, w0]
    exact A.X.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) _

/-- The main argument. -/
lemma no_functor {n : ℕ} (Q : SSet.{u} ⥤ Strat.{u}) (η : one.{u} ⟶ Q)
    (hQ : ∀ X, IsComplicial n (Q.obj X)) (hP : PreservesLimitsOfShape WalkingCospan Q)
    (hF : ∀ (a b : ℕ) (φ : ⦋a⦌ ⟶ ⦋b⦌), IsFibration (Q.map (SSet.stdSimplex.map φ)))
    (hC : ∀ (X : SSet.{u}) (x y : X _⦋0⦌),
      (∃ e : (Q.obj X).X _⦋1⦌, (Q.obj X).X.δ 1 e = (Strat.Hom.f (η.app X)).app _ x ∧
        (Q.obj X).X.δ 0 e = (Strat.Hom.f (η.app X)).app _ y) → SameComponent X x y) : False := by
  -- the pullback square
  let d : (Δ[1] : SSet.{u}) ⟶ Δ[2] := SSet.stdSimplex.map (SimplexCategory.δ 1)
  let i : (Λ[2, 1] : SSet.{u}) ⟶ Δ[2] := Λ[2, 1].ι
  let S : (Δ[1] : SSet.{u}).Subcomplex := Λ[2, 1].preimage d
  let j : (S : SSet.{u}) ⟶ Δ[1] := S.ι
  let l : (S : SSet.{u}) ⟶ Λ[2, 1] := Subcomplex.lift (S.ι ≫ d) (by
    rintro ⟨r⟩ _ ⟨x, rfl⟩
    exact x.2)
  have hsq : IsPullback j l d i := by
    refine ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => Subcomplex.lift s.fst (by
        rintro r _ ⟨x, rfl⟩
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition r) x
        change d.app r (s.fst.app r x) ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj r
        have h2 : d.app r (s.fst.app r x) = (s.snd.app r x).1 := h1
        rw [h2]
        exact (s.snd.app r x).2)) (fun s => rfl) (fun s => ?_) (fun s m h1 h2 => ?_)⟩⟩
    · refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition r) x
    · refine NatTrans.ext (funext fun r => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 r) x
  have hQsq := hsq.map Q
  let A := (Q.obj (S : SSet.{u}))
  -- names for the unit maps
  let e₂ : (Δ[2] : SSet.{u}) ⟶ (Q.obj Δ[2]).X := Strat.Hom.f (η.app Δ[2])
  let e₁ : (Δ[1] : SSet.{u}) ⟶ (Q.obj Δ[1]).X := Strat.Hom.f (η.app Δ[1])
  let eh : (Λ[2, 1] : SSet.{u}) ⟶ (Q.obj (Λ[2, 1] : SSet.{u})).X := Strat.Hom.f (η.app _)
  let es : (S : SSet.{u}) ⟶ (Q.obj (S : SSet.{u})).X := Strat.Hom.f (η.app _)
  let qd : (Q.obj Δ[1]).X ⟶ (Q.obj Δ[2]).X := Strat.Hom.f (Q.map d)
  let qi : (Q.obj (Λ[2, 1] : SSet.{u})).X ⟶ (Q.obj Δ[2]).X := Strat.Hom.f (Q.map i)
  let qj : (Q.obj (S : SSet.{u})).X ⟶ (Q.obj Δ[1]).X := Strat.Hom.f (Q.map j)
  let ql : (Q.obj (S : SSet.{u})).X ⟶ (Q.obj (Λ[2, 1] : SSet.{u})).X := Strat.Hom.f (Q.map l)
  have nd : d ≫ e₂ = e₁ ≫ qd := congrArg Strat.Hom.f (η.naturality d)
  have ni : i ≫ e₂ = eh ≫ qi := congrArg Strat.Hom.f (η.naturality i)
  have nj : j ≫ e₁ = es ≫ qj := congrArg Strat.Hom.f (η.naturality j)
  have nl : l ≫ eh = es ≫ ql := congrArg Strat.Hom.f (η.naturality l)
  -- the composite of the two edges in the horn
  let u₁ : (Λ[2, 1] : SSet.{u}) _⦋1⦌ := yonedaEquiv horn₂₁.ι₀₁
  let u₂ : (Λ[2, 1] : SSet.{u}) _⦋1⦌ := yonedaEquiv horn₂₁.ι₁₂
  have hu : (Λ[2, 1] : SSet.{u}).δ 0 u₁ = (Λ[2, 1] : SSet.{u}).δ 1 u₂ := by
    simp only [u₁, u₂, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg _ horn₂₁.isPushout.w
  obtain ⟨g, hg1, hg2⟩ := exists_horn (A := Q.obj (Λ[2, 1] : SSet.{u})) (eh.app _ u₁)
    (eh.app _ u₂) (by
      rw [← δ_naturality_apply, ← δ_naturality_apply, hu])
  obtain ⟨G, hG⟩ := (hQ (Λ[2, 1] : SSet.{u})).fill 2 1 (by omega) g
  let σ : (Q.obj (Λ[2, 1] : SSet.{u})).X _⦋2⦌ := yonedaEquiv (Strat.Hom.f G)
  have hσ : σ ∈ (Q.obj (Λ[2, 1] : SSet.{u})).marked 2 := marked_of_map (by omega) G
  obtain ⟨hσ2, hσ0⟩ := faces (Strat.Hom.f G) (Strat.Hom.f g) (congrArg Strat.Hom.f hG) _ _ hg1 hg2
  -- the image of the triangle
  let top : (Δ[2] : SSet.{u}) _⦋2⦌ := yonedaEquiv (𝟙 Δ[2])
  let τ : (Q.obj Δ[2]).X _⦋2⦌ := e₂.app _ top
  have hτ : τ ∈ (Q.obj Δ[2]).marked 2 :=
    Strat.Hom.map_marked (η.app Δ[2]) 2 top (Or.inl le_rfl)
  have ht2 : (Δ[2] : SSet.{u}).δ 2 top = i.app _ u₁ := by
    simp only [top, u₁, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg _ ((Category.comp_id _).trans (horn.ι_ι 1 2 (by simp)).symm)
  have ht0 : (Δ[2] : SSet.{u}).δ 0 top = i.app _ u₂ := by
    simp only [top, u₂, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    exact congrArg _ ((Category.comp_id _).trans (horn.ι_ι 1 0 (by simp)).symm)
  have ni' : ∀ (r : ℕ) (x : (Λ[2, 1] : SSet.{u}) _⦋r⦌),
      e₂.app _ (i.app _ x) = qi.app _ (eh.app _ x) := fun r x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app ni (op ⦋r⦌)) x
  have nd' : ∀ (r : ℕ) (x : (Δ[1] : SSet.{u}) _⦋r⦌),
      e₂.app _ (d.app _ x) = qd.app _ (e₁.app _ x) := fun r x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app nd (op ⦋r⦌)) x
  obtain ⟨ρ, hρ, hρ2, hρ1, hρ0⟩ := homotopy (hQ Δ[2]) τ (qi.app _ σ) hτ
    (Strat.Hom.map_marked (Q.map i) 2 σ hσ) (by
      rw [← δ_naturality_apply, ← δ_naturality_apply]
      exact (congrArg _ ht2).trans ((ni' _ _).trans (congrArg _ hσ2.symm))) (by
      rw [← δ_naturality_apply, ← δ_naturality_apply]
      exact (congrArg _ ht0).trans ((ni' _ _).trans (congrArg _ hσ0.symm)))
  -- lift the homotopy to `Q Δ[1]`
  let top1 : (Δ[1] : SSet.{u}) _⦋1⦌ := yonedaEquiv (𝟙 Δ[1])
  let f' : (Q.obj Δ[1]).X _⦋1⦌ := e₁.app _ top1
  have hf' : (Q.obj Δ[2]).X.δ 1 τ = qd.app _ f' := by
    rw [← nd', ← δ_naturality_apply]
    refine congrArg _ ?_
    simp only [top, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
    rfl
  obtain ⟨g₁, hg₁1, hg₁2⟩ := exists_horn (A := Q.obj Δ[1]) f'
    ((Q.obj Δ[1]).X.σ 0 ((Q.obj Δ[1]).X.δ 0 f'))
    (((Q.obj Δ[1]).X.δ_comp_σ_succ_apply (i := 0) _).symm)
  let g₁' : (Λ[2, 1] : SSet.{u}) ⟶ (Q.obj Δ[1]).X := Strat.Hom.f g₁
  have hg₁1' : horn₂₁.ι₀₁ ≫ g₁' = yonedaEquiv.symm f' := hg₁1
  have hg₁2' : horn₂₁.ι₁₂ ≫ g₁' =
    yonedaEquiv.symm ((Q.obj Δ[1]).X.σ 0 ((Q.obj Δ[1]).X.δ 0 f')) := hg₁2
  have hlift := hF 1 2 (SimplexCategory.δ 1) 2 1 (by omega)
  have hsq1 : CommSq g₁ (hornInclusion.{u} 2 1) (Q.map d) (ofMarked ρ hρ) := by
    refine ⟨S413366homExt (horn₂₁.isPushout.hom_ext ?_ ?_)⟩
    · change horn₂₁.ι₀₁ ≫ g₁' ≫ qd = horn₂₁.ι₀₁ ≫ Λ[2, 1].ι ≫ yonedaEquiv.symm ρ
      rw [← Category.assoc, hg₁1', ← Category.assoc, horn.ι_ι,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_comp, hρ2, hf']
    · change horn₂₁.ι₁₂ ≫ g₁' ≫ qd = horn₂₁.ι₁₂ ≫ Λ[2, 1].ι ≫ yonedaEquiv.symm ρ
      rw [← Category.assoc, hg₁2', ← Category.assoc, horn.ι_ι,
        SSet.stdSimplex.δ_comp_yonedaEquiv_symm, yonedaEquiv_symm_comp, hρ0]
      refine congrArg _ ?_
      rw [σ_naturality_apply, δ_naturality_apply, ← hf']
      refine congrArg _ ?_
      exact ((Q.obj Δ[2]).X.δ_comp_δ_apply (i := 0) (j := 0) (by decide) τ)
  obtain ⟨⟨L, hL1, hL2⟩⟩ := (hlift.sq_hasLift hsq1).exists_lift
  let ρ' : (Q.obj Δ[1]).X _⦋2⦌ := yonedaEquiv (Strat.Hom.f L)
  have hρ' : qd.app _ ρ' = ρ := by
    have h1 : (Strat.Hom.f L : (Δ[2] : SSet.{u}) ⟶ _) ≫ qd = yonedaEquiv.symm ρ :=
      congrArg Strat.Hom.f hL2
    have h2 := congrArg yonedaEquiv h1
    exact h2.trans (Equiv.apply_symm_apply _ _)
  obtain ⟨hρ'2, hρ'0⟩ := faces (Strat.Hom.f L) (Strat.Hom.f g₁) (congrArg Strat.Hom.f hL1) _ _
    hg₁1 hg₁2
  let e' : (Q.obj Δ[1]).X _⦋1⦌ := (Q.obj Δ[1]).X.δ 1 ρ'
  let e : (Q.obj (Λ[2, 1] : SSet.{u})).X _⦋1⦌ := (Q.obj (Λ[2, 1] : SSet.{u})).X.δ 1 σ
  have hee : qd.app _ e' = qi.app _ e := by
    change qd.app _ ((Q.obj Δ[1]).X.δ 1 ρ') = qi.app _ ((Q.obj (Λ[2, 1] : SSet.{u})).X.δ 1 σ)
    rw [δ_naturality_apply, hρ', hρ1, δ_naturality_apply]
  -- the pullback of the two edges
  obtain ⟨ε, hε1, hε2⟩ : ∃ ε : (Q.obj (S : SSet.{u})).X _⦋1⦌, qj.app _ ε = e' ∧ ql.app _ ε = e := by
    let W : Strat.{u} := ⟨Δ[1], fun r => (Δ[1] : SSet.{u}).degenerate r, fun _ _ h => h, by simp⟩
    let t₁ : W ⟶ Q.obj Δ[1] := Strat.Hom.mk (yonedaEquiv.symm e') fun r x hx =>
      Strat.degenerate_subset _ r (degenerate_app_apply hx _)
    let t₂ : W ⟶ Q.obj (Λ[2, 1] : SSet.{u}) := Strat.Hom.mk (yonedaEquiv.symm e) fun r x hx =>
      Strat.degenerate_subset _ r (degenerate_app_apply hx _)
    have ht : t₁ ≫ Q.map d = t₂ ≫ Q.map i := by
      refine S413366homExt ?_
      change yonedaEquiv.symm e' ≫ qd = yonedaEquiv.symm e ≫ qi
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, hee]
    let T : (Δ[1] : SSet.{u}) ⟶ (Q.obj (S : SSet.{u})).X := Strat.Hom.f (hQsq.lift t₁ t₂ ht)
    have hT1 : T ≫ qj = yonedaEquiv.symm e' := congrArg Strat.Hom.f (hQsq.lift_fst t₁ t₂ ht)
    have hT2 : T ≫ ql = yonedaEquiv.symm e := congrArg Strat.Hom.f (hQsq.lift_snd t₁ t₂ ht)
    refine ⟨yonedaEquiv T, ?_, ?_⟩
    · rw [← SSet.yonedaEquiv_comp, hT1, Equiv.apply_symm_apply]
    · rw [← SSet.yonedaEquiv_comp, hT2, Equiv.apply_symm_apply]
  have huniq : ∀ a b : (Q.obj (S : SSet.{u})).X _⦋0⦌, qj.app _ a = qj.app _ b →
      ql.app _ a = ql.app _ b → a = b := by
    intro a b h1 h2
    let W : Strat.{u} := ⟨Δ[0], fun r => (Δ[0] : SSet.{u}).degenerate r, fun _ _ h => h, by simp⟩
    let ta : W ⟶ Q.obj (S : SSet.{u}) := Strat.Hom.mk (yonedaEquiv.symm a) fun r x hx =>
      Strat.degenerate_subset _ r (degenerate_app_apply hx _)
    let tb : W ⟶ Q.obj (S : SSet.{u}) := Strat.Hom.mk (yonedaEquiv.symm b) fun r x hx =>
      Strat.degenerate_subset _ r (degenerate_app_apply hx _)
    have hab : ta = tb := by
      refine hQsq.hom_ext (S413366homExt ?_) (S413366homExt ?_)
      · exact (yonedaEquiv_symm_comp a qj).trans
          ((congrArg _ h1).trans (yonedaEquiv_symm_comp b qj).symm)
      · exact (yonedaEquiv_symm_comp a ql).trans
          ((congrArg _ h2).trans (yonedaEquiv_symm_comp b ql).symm)
    exact yonedaEquiv.symm.injective (congrArg Strat.Hom.f hab)
  have hS0 : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, x ∈ S.obj (op ⦋0⦌) := by
    intro x
    change d.app _ x ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋0⦌)
    rw [horn_obj_zero 0 1]
    trivial
  let x₀ : (S : SSet.{u}) _⦋0⦌ := ⟨(Δ[1] : SSet.{u}).δ 1 top1, hS0 _⟩
  let x₁ : (S : SSet.{u}) _⦋0⦌ := ⟨(Δ[1] : SSet.{u}).δ 0 top1, hS0 _⟩
  have nj' : ∀ x : (S : SSet.{u}) _⦋0⦌, e₁.app _ (j.app _ x) = qj.app _ (es.app _ x) := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app nj (op ⦋0⦌)) x
  have nl' : ∀ x : (S : SSet.{u}) _⦋0⦌, eh.app _ (l.app _ x) = ql.app _ (es.app _ x) := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app nl (op ⦋0⦌)) x
  have hl0 : l.app _ x₀ = (Λ[2, 1] : SSet.{u}).δ 1 u₁ := by
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun q => ?_)
    fin_cases q
    rfl
  have hl1 : l.app _ x₁ = (Λ[2, 1] : SSet.{u}).δ 0 u₂ := by
    refine Subtype.ext (SSet.stdSimplex.ext _ _ fun q => ?_)
    fin_cases q
    rfl
  have hE1 : (Q.obj (S : SSet.{u})).X.δ 1 ε = es.app _ x₀ := by
    refine huniq _ _ ?_ ?_
    · rw [δ_naturality_apply, hε1, ← nj']
      change (Q.obj Δ[1]).X.δ 1 ((Q.obj Δ[1]).X.δ 1 ρ') = e₁.app _ ((Δ[1] : SSet.{u}).δ 1 top1)
      rw [δ_naturality_apply]
      refine ((Q.obj Δ[1]).X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl ρ').symm.trans ?_
      exact congrArg _ hρ'2
    · rw [δ_naturality_apply, hε2, ← nl', hl0, δ_naturality_apply]
      refine ((Q.obj _).X.δ_comp_δ_apply (i := 1) (j := 1) le_rfl σ).symm.trans ?_
      exact congrArg _ hσ2
  have hE0 : (Q.obj (S : SSet.{u})).X.δ 0 ε = es.app _ x₁ := by
    refine huniq _ _ ?_ ?_
    · rw [δ_naturality_apply, hε1, ← nj']
      change (Q.obj Δ[1]).X.δ 0 ((Q.obj Δ[1]).X.δ 1 ρ') = e₁.app _ ((Δ[1] : SSet.{u}).δ 0 top1)
      rw [δ_naturality_apply]
      refine ((Q.obj Δ[1]).X.δ_comp_δ_apply (i := 0) (j := 0) le_rfl ρ').trans ?_
      refine (congrArg _ hρ'0).trans ?_
      exact (Q.obj Δ[1]).X.δ_comp_σ_self_apply (i := 0) _
    · rw [δ_naturality_apply, hε2, ← nl', hl1, δ_naturality_apply]
      refine ((Q.obj _).X.δ_comp_δ_apply (i := 0) (j := 0) le_rfl σ).trans ?_
      exact congrArg _ hσ0
  -- the two vertices lie in different components
  have hsame : SameComponent (S : SSet.{u}) x₀ x₁ := hC _ _ _ ⟨ε, hE1, hE0⟩
  have hinv : ∀ x y : (S : SSet.{u}) _⦋0⦌, SameComponent (S : SSet.{u}) x y →
      (x.1 : (Δ[1] : SSet.{u}) _⦋0⦌) 0 = (y.1 : (Δ[1] : SSet.{u}) _⦋0⦌) 0 := by
    intro x y h
    induction h with
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    | rel x y h =>
      obtain ⟨z, rfl, rfl⟩ := h
      let z' : (Δ[1] : SSet.{u}) _⦋1⦌ := z.1
      change z' ((1 : Fin 2).succAbove 0) = z' ((0 : Fin 2).succAbove 0)
      have hz : d.app _ z' ∈ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).obj (op ⦋1⦌) := z.2
      obtain ⟨q, hq1, hq⟩ := (mem_horn_iff_notMem_range _ _).1 hz
      have hq' : ∀ w : Fin (1 + 1), (1 : Fin 3).succAbove (z' w) ≠ q := fun w hw => hq ⟨w, hw⟩
      have h3 : ∀ (a b : Fin (1 + 1)) (q : Fin 3), q ≠ 1 → (1 : Fin 3).succAbove a ≠ q →
          (1 : Fin 3).succAbove b ≠ q → a = b := by decide
      exact h3 _ _ q hq1 (hq' _) (hq' _)
  have hfin := hinv _ _ hsame
  have h0 : ((x₀.1 : (Δ[1] : SSet.{u}) _⦋0⦌) 0 : ℕ) = 0 := rfl
  have h1 : ((x₁.1 : (Δ[1] : SSet.{u}) _⦋0⦌) 0 : ℕ) = 1 := rfl
  rw [hfin, h1] at h0
  exact one_ne_zero h0

end B413366

theorem OMA.solution : type_of% @OMA.S_mo_413366.main := by
  intro n hn
  refine ⟨fun a b φ => ⟨A413366.one_complicial hn a, A413366.one_fib _⟩, ?_⟩
  rintro ⟨Q, η, h1, h2, h3, h4⟩
  exact B413366.no_functor Q η h1 h2 h3 h4
