import OMAStatements.S_mo_258025

open OMA.S_mo_258025

namespace P258025

open FirstOrder FirstOrder.Language Ordinal

def memS : setLang.Relations 2 := MemSymb.mem

def vf {n k : ℕ} (i : Fin n) : setLang.Term (Fin n ⊕ Fin k) := Term.var (Sum.inl i)

def vb {n k : ℕ} (i : Fin k) : setLang.Term (Fin n ⊕ Fin k) := Term.var (Sum.inr i)

def m2 {n k : ℕ} (s t : setLang.Term (Fin n ⊕ Fin k)) : setLang.BoundedFormula (Fin n) k :=
  memS.boundedFormula₂ s t

/-- `x = {y, z}` for bound variables. -/
def twoB {n k : ℕ} (x y z : Fin k) : setLang.BoundedFormula (Fin n) k :=
  BoundedFormula.all (n := k) ((m2 (vb (Fin.last k)) (vb x.castSucc)).iff
    ((vb (Fin.last k)).bdEqual (vb y.castSucc) ⊔ (vb (Fin.last k)).bdEqual (vb z.castSucc)))

/-- `x = {y, z}` for free variables. -/
def fTwo : setLang.Formula (Fin 3) :=
  BoundedFormula.all (n := 0) ((m2 (vb (Fin.last 0)) (vf 0)).iff
    ((vb (Fin.last 0)).bdEqual (vf 1) ⊔ (vb (Fin.last 0)).bdEqual (vf 2)))

/-- `f` is single-valued; the bound variables are `p, p', s, t, t', a, b, b'`. -/
def fFun : setLang.Formula (Fin 1) :=
  BoundedFormula.all (BoundedFormula.all (BoundedFormula.all (BoundedFormula.all
    (BoundedFormula.all (BoundedFormula.all (BoundedFormula.all (BoundedFormula.all (n := 7)
      ((m2 (vb 0) (vf 0)).imp ((m2 (vb 1) (vf 0)).imp ((twoB 2 5 5).imp ((twoB 3 5 6).imp
        ((twoB 0 2 3).imp ((twoB 4 5 7).imp ((twoB 1 2 4).imp
          ((vb 6).bdEqual (vb 7))))))))))))))))

variable {N : Set ZFSet.{0}}

theorem r_m2 {n k : ℕ} (s t : setLang.Term (Fin n ⊕ Fin k)) (v : Fin n → N)
    (xs : Fin k → N) : (m2 s t).Realize v xs ↔
      (s.realize (Sum.elim v xs)).1 ∈ (t.realize (Sum.elim v xs)).1 := by
  unfold m2
  rw [BoundedFormula.realize_rel₂]
  exact Iff.rfl

theorem r_vf {n k : ℕ} (i : Fin n) (v : Fin n → N) (xs : Fin k → N) :
    (vf (k := k) i).realize (Sum.elim v xs) = v i := rfl

theorem r_vb {n k : ℕ} (i : Fin k) (v : Fin n → N) (xs : Fin k → N) :
    (vb (n := n) i).realize (Sum.elim v xs) = xs i := rfl

theorem r_eq {n k : ℕ} (s t : setLang.Term (Fin n ⊕ Fin k)) (v : Fin n → N)
    (xs : Fin k → N) : (s.bdEqual t).Realize v xs ↔
      s.realize (Sum.elim v xs) = t.realize (Sum.elim v xs) := Iff.rfl

theorem two_iff (hN : TransClass N) (x y z : N) :
    (∀ r : N, r.1 ∈ x.1 ↔ r = y ∨ r = z) ↔ x.1 = {y.1, z.1} := by
  constructor
  · intro h
    ext r
    rw [ZFSet.mem_pair]
    constructor
    · intro hr
      exact ((h ⟨r, hN _ x.2 _ hr⟩).1 hr).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact (h y).2 (Or.inl rfl)
      · exact (h z).2 (Or.inr rfl)
  · intro h r
    rw [h, ZFSet.mem_pair, Subtype.ext_iff, Subtype.ext_iff]

theorem r_twoB (hN : TransClass N) {n k : ℕ} (x y z : Fin k) (v : Fin n → N) (xs : Fin k → N) :
    (twoB x y z).Realize v xs ↔ (xs x).1 = {(xs y).1, (xs z).1} := by
  unfold twoB
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    r_m2, r_eq, r_vb, Fin.snoc_last, Fin.snoc_castSucc]
  exact two_iff hN _ _ _

theorem r_two (hN : TransClass N) (v : Fin 3 → N) :
    fTwo.Realize v ↔ (v 0).1 = {(v 1).1, (v 2).1} := by
  unfold fTwo Formula.Realize
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    r_m2, r_eq, r_vb, r_vf, Fin.snoc_last]
  exact two_iff hN _ _ _

theorem r_fun (hN : TransClass N) (v : Fin 1 → N) : fFun.Realize v ↔
    ∀ p p' s t t' a b b' : N, p.1 ∈ (v 0).1 → p'.1 ∈ (v 0).1 → s.1 = {a.1, a.1} →
      t.1 = {a.1, b.1} → p.1 = {s.1, t.1} → t'.1 = {a.1, b'.1} → p'.1 = {s.1, t'.1} → b = b' := by
  unfold fFun Formula.Realize
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, r_m2, r_eq, r_vb, r_vf,
    r_twoB hN]
  exact Iff.rfl

theorem pair_def (x y : ZFSet.{0}) : ZFSet.pair x y = {{x, x}, {x, y}} := by
  rw [ZFSet.pair_eq_singleton]
  rfl

theorem parts (hN : TransClass N) {x y : ZFSet.{0}} (h : ZFSet.pair x y ∈ N) :
    ({x, x} : ZFSet.{0}) ∈ N ∧ ({x, y} : ZFSet.{0}) ∈ N ∧ x ∈ N ∧ y ∈ N := by
  rw [pair_def] at h
  have h1 := hN _ h _ (ZFSet.mem_pair.2 (Or.inl rfl))
  have h2 := hN _ h _ (ZFSet.mem_pair.2 (Or.inr rfl))
  exact ⟨h1, h2, hN _ h2 _ (ZFSet.mem_pair.2 (Or.inl rfl)),
    hN _ h2 _ (ZFSet.mem_pair.2 (Or.inr rfl))⟩

theorem fun_iff (hN : TransClass N) (f : N) : fFun.Realize ![f] ↔
    ∀ x y y', ZFSet.pair x y ∈ f.1 → ZFSet.pair x y' ∈ f.1 → y = y' := by
  rw [r_fun hN]
  constructor
  · intro h x y y' h1 h2
    have hp := hN _ f.2 _ h1
    have hp' := hN _ f.2 _ h2
    obtain ⟨g1, g2, g3, g4⟩ := parts hN hp
    obtain ⟨-, g6, -, g8⟩ := parts hN hp'
    exact congrArg Subtype.val (h ⟨_, hp⟩ ⟨_, hp'⟩ ⟨_, g1⟩ ⟨_, g2⟩ ⟨_, g6⟩ ⟨_, g3⟩ ⟨_, g4⟩ ⟨_, g8⟩
      h1 h2 rfl rfl (pair_def _ _) rfl (pair_def _ _))
  · intro h p p' s t t' a b b' h1 h2 h3 h4 h5 h6 h7
    rw [h3, h4, ← pair_def] at h5
    rw [h3, h6, ← pair_def] at h7
    have h1' : p.1 ∈ f.1 := h1
    have h2' : p'.1 ∈ f.1 := h2
    rw [h5] at h1'
    rw [h7] at h2'
    exact Subtype.ext (h _ _ _ h1' h2')

section emb

variable {M : Set ZFSet.{0}} (j : N ↪ₑ[setLang] M)

theorem j_mem {x y : N} (h : x.1 ∈ y.1) : (j x).1 ∈ (j y).1 := by
  let φ : setLang.Formula (Fin 2) := m2 (vf 0) (vf 1)
  have h1 : φ.Realize ![x, y] := (r_m2 _ _ _ _).2 h
  exact (r_m2 _ _ _ _).1 ((j.map_formula φ ![x, y]).2 h1)

theorem j_two (hN : TransClass N) (hM : TransClass M) {x y z : N} (h : x.1 = {y.1, z.1}) :
    (j x).1 = {(j y).1, (j z).1} :=
  (r_two hM _).1 ((j.map_formula fTwo ![x, y, z]).2 ((r_two hN _).2 h))

theorem j_pair (hN : TransClass N) (hM : TransClass M) {x y : ZFSet.{0}}
    (h : ZFSet.pair x y ∈ N) : (j ⟨_, h⟩).1 =
      ZFSet.pair (j ⟨x, (parts hN h).2.2.1⟩).1 (j ⟨y, (parts hN h).2.2.2⟩).1 := by
  obtain ⟨g1, g2, g3, g4⟩ := parts hN h
  rw [pair_def (j ⟨x, g3⟩).1,
    j_two j hN hM (x := ⟨_, h⟩) (y := ⟨_, g1⟩) (z := ⟨_, g2⟩) (pair_def _ _),
    j_two j hN hM (x := ⟨_, g1⟩) (y := ⟨x, g3⟩) (z := ⟨x, g3⟩) rfl,
    j_two j hN hM (x := ⟨_, g2⟩) (y := ⟨x, g3⟩) (z := ⟨y, g4⟩) rfl]

theorem j_fun (hN : TransClass N) (hM : TransClass M) {f : N}
    (h : ∀ x y y', ZFSet.pair x y ∈ f.1 → ZFSet.pair x y' ∈ f.1 → y = y') :
    ∀ x y y', ZFSet.pair x y ∈ (j f).1 → ZFSet.pair x y' ∈ (j f).1 → y = y' := by
  rw [← fun_iff hM]
  have h1 := (j.map_formula fFun ![f]).2 ((fun_iff hN f).2 h)
  have h2 : (j ∘ ![f] : Fin 1 → M) = ![j f] := by
    funext i
    fin_cases i
    rfl
  rwa [h2] at h1

end emb

theorem rank_pair_lt (a b : Ordinal.{0}) :
    (ZFSet.pair a.toZFSet b.toZFSet).rank < max a b + 1 + 1 + 1 := by
  rw [pair_def]
  simp only [ZFSet.rank_pair, Ordinal.rank_toZFSet, Order.succ_eq_add_one]
  have h1 : a + 1 ≤ max a b + 1 := add_le_add (le_max_left _ _) le_rfl
  have h2 : b + 1 ≤ max a b + 1 := add_le_add (le_max_right _ _) le_rfl
  refine lt_of_le_of_lt (max_le ?_ ?_) (lt_add_one _)
  · exact add_le_add (max_le h1 h1) le_rfl
  · exact add_le_add (max_le h1 h2) le_rfl

theorem single {d : Ordinal.{0}} {f : N} (hf : IsFun N d f) :
    ∀ x y y', ZFSet.pair x y ∈ f.1 → ZFSet.pair x y' ∈ f.1 → y = y' := by
  intro x y y' h h'
  obtain ⟨a, ha, b, hb, e⟩ := hf.1 _ h
  obtain ⟨a', -, b', -, e'⟩ := hf.1 _ h'
  rw [ZFSet.pair_inj] at e e'
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨e1, rfl⟩ := e'
  rw [(hf.2 a ha).unique h h']

theorem local_witness (hN : TransClass N) (K : EmbClass N) {d : Ordinal.{0}}
    (hd : Order.IsSuccLimit d) (f : N) (hf : IsFun N d f) (k : Ordinal.{0}) (hk : k < d)
    (hs : StrongFor N K d f k) : Witness N K f k := by
  have hsucc : ∀ a < d, a + 1 < d := fun a ha => by
    have := hd.succ_lt ha
    rwa [Order.succ_eq_add_one] at this
  have hval : ∀ a b : Ordinal.{0}, ZFSet.pair a.toZFSet b.toZFSet ∈ f.1 → a < d ∧ b < d := by
    intro a b h
    obtain ⟨a', ha', b', hb', e⟩ := hf.1 _ h
    rw [ZFSet.pair_inj] at e
    rw [Ordinal.toZFSet_injective e.1, Ordinal.toZFSet_injective e.2]
    exact ⟨ha', hb'⟩
  constructor
  · intro a hak b hab
    by_contra hkb
    push Not at hkb
    obtain ⟨had, hbd⟩ := hval a b hab
    obtain ⟨M, j, -, hM, hcrit, ⟨hkN, hnk⟩, hA, -⟩ :=
      hs _ (hsucc _ (hsucc _ (hsucc _ (max_lt had hbd))))
    have hbn : b < max a b + 1 + 1 + 1 :=
      lt_of_le_of_lt (le_max_right a b) (((lt_add_one _).trans (lt_add_one _)).trans (lt_add_one _))
    have h1 := (hA _ (rank_pair_lt a b)).2 hab
    have hpN := hN _ f.2 _ hab
    have h2 := j_mem j (x := ⟨_, hpN⟩) (y := f) hab
    rw [j_pair j hN hM hpN, hcrit.2 a hak] at h2
    have h3 := j_fun j hN hM (single hf) _ _ _ h1 h2
    rcases hkb.eq_or_lt with e | hlt
    · subst e
      rw [← h3, Ordinal.toZFSet_mem_toZFSet_iff] at hnk
      exact absurd (hnk.trans hbn) (lt_irrefl _)
    · have h4 := j_mem j (x := ⟨_, hkN⟩) (y := ⟨_, (parts hN hpN).2.2.2⟩)
        (Ordinal.toZFSet_mem_toZFSet_iff.2 hlt)
      rw [← h3] at h4
      obtain ⟨c, hc, e⟩ := Ordinal.mem_toZFSet_iff.1 h4
      rw [← e, Ordinal.toZFSet_mem_toZFSet_iff] at hnk
      exact absurd ((hnk.trans hc).trans hbn) (lt_irrefl _)
  · obtain ⟨b, hb, -⟩ := hf.2 k hk
    obtain ⟨-, hbd⟩ := hval k b hb
    obtain ⟨M, j, hK, hM, hcrit, -, hA, hV⟩ :=
      hs _ (hsucc _ (hsucc _ (hsucc _ (max_lt hk hbd))))
    have hbn : b < max k b + 1 + 1 + 1 :=
      lt_of_le_of_lt (le_max_right k b) (((lt_add_one _).trans (lt_add_one _)).trans (lt_add_one _))
    have h1 := (hA _ (rank_pair_lt k b)).2 hb
    refine ⟨M, j, hK, hM, hcrit, b, fun y => ⟨fun hy => ?_, fun hy => hy ▸ h1⟩,
      fun x hx hr => hV x hx (hr.trans hbn)⟩
    exact j_fun j hN hM (single hf) _ _ _ hy h1

theorem woodin (hN : TransClass N) (K : EmbClass N) {d : Ordinal.{0}}
    (hd : Order.IsSuccLimit d) (h : WoodinSets N K d) : WoodinFunctions N K d := by
  intro f hf
  have hsucc : ∀ a < d, a + 1 < d := fun a ha => by
    have := hd.succ_lt ha
    rwa [Order.succ_eq_add_one] at this
  obtain ⟨k, hk, hs⟩ := h f (by
    intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := hf.1 p hp
    exact (rank_pair_lt a b).trans (hsucc _ (hsucc _ (hsucc _ (max_lt ha hb)))))
  exact ⟨k, hk, local_witness hN K hd f hf k hk hs⟩

end P258025

open P258025 in
theorem OMA.solution : type_of% @OMA.S_mo_258025.main := by
  intro N hN K d hd
  exact ⟨local_witness hN K hd, woodin hN K hd⟩
