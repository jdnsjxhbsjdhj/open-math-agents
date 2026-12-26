import OMAStatements.S_mo_439938

/-!
# The inclusion of an inner model such as L(R) into the universe, as a functor

Source: https://mathoverflow.net/questions/439938
Credit: @Kay0k1
-/

namespace Mo439938

open OMA.S_mo_439938 Function CategoryTheory

/-! ### Closure of `W` under identities and composition -/

/-- The relation `R` is defined over `W` by one formula. -/
def Def (W : Set ZFSet.{0}) (R : (ℕ → ZFSet.{0}) → Prop) : Prop :=
  ∃ φ, ∀ e : ℕ → ZFSet.{0}, (∀ n, e n ∈ W) → (Sat W φ e ↔ R e)

section closure

variable {W : Set ZFSet.{0}} {R Q : (ℕ → ZFSet.{0}) → Prop}

lemma upd {e : ℕ → ZFSet.{0}} (he : ∀ n, e n ∈ W) (i : ℕ) {x : ZFSet.{0}} (hx : x ∈ W) :
    ∀ n, update e i x n ∈ W := by
  intro n
  by_cases h : n = i
  · rw [h, update_self]
    exact hx
  · rw [update_of_ne h]
    exact he n

lemma dMem (i j : ℕ) : Def W fun e => e i ∈ e j := ⟨.mem i j, fun _ _ => Iff.rfl⟩
lemma dEq (i j : ℕ) : Def W fun e => e i = e j := ⟨.eq i j, fun _ _ => Iff.rfl⟩

lemma dNot (h : Def W R) : Def W fun e => ¬ R e := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.neg φ, fun e he => not_congr (hφ e he)⟩

lemma dAnd (h : Def W R) (h' : Def W Q) : Def W fun e => R e ∧ Q e := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨ψ, hψ⟩ := h'
  exact ⟨.and φ ψ, fun e he => and_congr (hφ e he) (hψ e he)⟩

lemma dCongr (h : Def W R) (h' : ∀ e, (∀ n, e n ∈ W) → (R e ↔ Q e)) : Def W Q := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun e he => (hφ e he).trans (h' e he)⟩

lemma dOr (h : Def W R) (h' : Def W Q) : Def W fun e => R e ∨ Q e :=
  dCongr (dNot (dAnd (dNot h) (dNot h'))) fun _ _ => by tauto

lemma dIff (h : Def W R) (h' : Def W Q) : Def W fun e => (R e ↔ Q e) :=
  dCongr (dOr (dAnd h h') (dAnd (dNot h) (dNot h'))) fun _ _ => by tauto

lemma dAll (i : ℕ) (h : Def W R) : Def W fun e => ∀ x ∈ W, R (update e i x) := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨.all i φ, fun e he => forall₂_congr fun x hx => hφ _ (upd he i hx)⟩

lemma dEx (i : ℕ) (h : Def W R) : Def W fun e => ∃ x ∈ W, R (update e i x) :=
  dCongr (dNot (dAll i (dNot h))) fun _ _ => by push Not; rfl

lemma pairing (hW : InnerModel W) {a b : ZFSet.{0}} (ha : a ∈ W) (hb : b ∈ W) :
    ({a, b} : ZFSet.{0}) ∈ W := by
  obtain ⟨z, hz, hz'⟩ := hW.cover {a, b} fun y hy => by
    rcases ZFSet.mem_pair.1 hy with rfl | rfl
    exacts [ha, hb]
  obtain ⟨φ, hφ⟩ := dOr (W := W) (dEq 0 1) (dEq 0 2)
  have he : ∀ n, (fun n : ℕ => if n = 1 then a else b) n ∈ W := fun n => by
    dsimp only
    split_ifs
    exacts [ha, hb]
  obtain ⟨c, hc, hc'⟩ := hW.sep φ _ he z hz
  have : c = {a, b} := by
    ext x
    rw [hc', ZFSet.mem_pair]
    constructor
    · rintro ⟨h1, h2⟩
      simpa using (hφ _ (upd he 0 (hW.trans z hz x h1))).1 h2
    · intro h
      have h1 : x ∈ z := hz' (ZFSet.mem_pair.2 h)
      exact ⟨h1, (hφ _ (upd he 0 (hW.trans z hz x h1))).2 (by simpa using h)⟩
  exact this ▸ hc

lemma single (hW : InnerModel W) {a : ZFSet.{0}} (ha : a ∈ W) : ({a} : ZFSet.{0}) ∈ W := by
  have : ({a} : ZFSet.{0}) = {a, a} := by
    ext x
    simp
  exact this ▸ pairing hW ha ha

lemma opair (hW : InnerModel W) {a b : ZFSet.{0}} (ha : a ∈ W) (hb : b ∈ W) :
    ZFSet.pair a b ∈ W := pairing hW (single hW ha) (pairing hW ha hb)

lemma ext_in (hW : InnerModel W) {a : ZFSet.{0}} (b : ZFSet.{0}) (ha : a ∈ W) (hb : b ∈ W) :
    (∀ w ∈ W, w ∈ a ↔ w ∈ b) ↔ a = b := by
  refine ⟨fun h => ZFSet.ext fun w => ⟨fun hw => ?_, fun hw => ?_⟩, fun h _ _ => h ▸ Iff.rfl⟩
  · exact (h w (hW.trans a ha w hw)).1 hw
  · exact (h w (hW.trans b hb w hw)).2 hw

/-- The relation saying that the ordered pair of `x_i` and `x_j` belongs to `x_k`. -/
lemma dPair (hW : InnerModel W) (i j k : ℕ) (hi : i < 100) (hj : j < 100) (hk : k < 100) :
    Def W fun e => ZFSet.pair (e i) (e j) ∈ e k := by
  have h1 := dAll (W := W) 102 (dIff (dMem 102 101) (dEq 102 i))
  have h2 := dAll (W := W) 102 (dIff (dMem 102 101) (dOr (dEq 102 i) (dEq 102 j)))
  have h3 := dEx 100 (dAnd (dMem 100 k) (dAll 101 (dIff (dMem 101 100) (dOr h1 h2))))
  refine dCongr h3 fun e he => ?_
  have n1 : i ≠ 100 := by omega
  have n2 : i ≠ 101 := by omega
  have n3 : i ≠ 102 := by omega
  have n4 : j ≠ 100 := by omega
  have n5 : j ≠ 101 := by omega
  have n6 : j ≠ 102 := by omega
  have n7 : k ≠ 100 := by omega
  simp only [update_apply, n1, n2, n3, n4, n5, n6, n7, if_true, if_false, Nat.reduceEqDiff]
  have k1 : ∀ z ∈ W, (∀ w ∈ W, w ∈ z ↔ w = e i) ↔ z = {e i} := fun z hz => by
    rw [← ext_in hW {e i} hz (single hW (he i))]
    simp only [ZFSet.mem_singleton]
  have k2 : ∀ z ∈ W, (∀ w ∈ W, w ∈ z ↔ w = e i ∨ w = e j) ↔ z = {e i, e j} := fun z hz => by
    rw [← ext_in hW {e i, e j} hz (pairing hW (he i) (he j))]
    simp only [ZFSet.mem_pair]
  have k3 : ∀ p ∈ W, (∀ z ∈ W, z ∈ p ↔ (∀ w ∈ W, w ∈ z ↔ w = e i) ∨
      ∀ w ∈ W, w ∈ z ↔ w = e i ∨ w = e j) ↔ p = ZFSet.pair (e i) (e j) := fun p hp => by
    rw [← ext_in hW _ hp (opair hW (he i) (he j))]
    refine forall₂_congr fun z hz => ?_
    rw [k1 z hz, k2 z hz, ZFSet.pair, ZFSet.mem_pair]
  constructor
  · rintro ⟨p, hp, h4, h5⟩
    rwa [← (k3 p hp).1 h5]
  · intro h
    exact ⟨_, opair hW (he i) (he j), h, (k3 _ (opair hW (he i) (he j))).2 rfl⟩

/-- A function between sets of `W` whose graph is definable over `W` belongs to `W`. The variables
`1` and `2` stand for the argument and the value, the others for parameters. -/
lemma graph_mem (hW : InnerModel W) {x y : ZFSet.{0}} (hx : x ∈ W) (hy : y ∈ W)
    (f : {a // a ∈ x} → {b // b ∈ y}) (hR : Def W R) (e : ℕ → ZFSet.{0}) (he : ∀ n, e n ∈ W)
    (h : ∀ a b, R (update (update e 1 a.1) 2 b.1) ↔ f a = b)
    (h0 : ∀ e e' : ℕ → ZFSet.{0}, (∀ n, n ≠ 0 → n ≠ 4 → n ≠ 5 → n ≠ 6 → e n = e' n) → (R e ↔ R e')) :
    graphSet f ∈ W := by
  have hm : ∀ p, p ∈ graphSet f ↔ ∃ a, ZFSet.pair a.1 (f a).1 = p := fun p => ZFSet.mem_range
  have hsub : ∀ p ∈ graphSet f, p ∈ W := fun p hp => by
    obtain ⟨a, rfl⟩ := (hm p).1 hp
    exact opair hW (hW.trans x hx _ a.2) (hW.trans y hy _ (f a).2)
  obtain ⟨z, hz, hz'⟩ := hW.cover _ hsub
  -- variable `0` is the pair, `4` its singleton, `5` and `6` are `x` and `y`
  obtain ⟨φ, hφ⟩ := dEx (W := W) 1 (dEx 2 (dEx 4 (dAnd (dAnd (dMem 1 5) (dMem 2 6))
    (dAnd (dAnd (dAll 7 (dIff (dMem 7 4) (dEq 7 0))) (dPair hW 1 2 4 (by omega) (by omega)
      (by omega))) hR))))
  let e' := update (update e 5 x) 6 y
  have he' : ∀ n, e' n ∈ W := upd (upd he 5 hx) 6 hy
  obtain ⟨c, hc, hc'⟩ := hW.sep φ e' he' z hz
  have : c = graphSet f := by
    ext p
    have key : p ∈ W → (Sat W φ (update e' 0 p) ↔ p ∈ graphSet f) := by
      intro hp
      rw [hφ _ (upd he' 0 hp), hm]
      simp only [e', update_apply, if_true, if_false, Nat.reduceEqDiff, OfNat.ofNat_ne_one,
        OfNat.one_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.zero_ne_ofNat, zero_ne_one]
      constructor
      · rintro ⟨a, ha, b, hb, s, hs, ⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
        refine ⟨⟨a, h1⟩, ?_⟩
        have h6 : f ⟨a, h1⟩ = ⟨b, h2⟩ := by
          rw [← h]
          refine (h0 _ _ fun n g0 g4 g5 g6 => ?_).1 h5
          by_cases g1 : n = 1
          · subst g1
            simp [update]
          · by_cases g2 : n = 2
            · subst g2
              simp [update]
            · simp [update, g0, g1, g2, g4, g5, g6]
        rw [h6]
        exact (h3 _ (opair hW ha hb)).1 h4
      · rintro ⟨a, rfl⟩
        have ha := hW.trans x hx _ a.2
        have hb := hW.trans y hy _ (f a).2
        refine ⟨a.1, ha, (f a).1, hb, {ZFSet.pair a.1 (f a).1}, single hW (opair hW ha hb),
          ⟨a.2, (f a).2⟩, ⟨⟨fun w _ => ZFSet.mem_singleton, ZFSet.mem_singleton.2 rfl⟩, ?_⟩⟩
        refine (h0 _ _ fun n g0 g4 g5 g6 => ?_).1 ((h a (f a)).2 rfl)
        by_cases g1 : n = 1
        · subst g1
          simp [update]
        · by_cases g2 : n = 2
          · subst g2
            simp [update]
          · simp [update, g0, g1, g2, g4, g5, g6]
    rw [hc']
    exact ⟨fun ⟨h1, h2⟩ => (key (hW.trans z hz p h1)).1 h2,
      fun h1 => ⟨hz' h1, (key (hsub p h1)).2 h1⟩⟩
  exact this ▸ hc

lemma pair_graph {x y : ZFSet.{0}} (f : {a // a ∈ x} → {b // b ∈ y}) (a b : ZFSet.{0}) :
    ZFSet.pair a b ∈ graphSet f ↔ ∃ h : a ∈ x, (f ⟨a, h⟩).1 = b := by
  refine ZFSet.mem_range.trans ⟨?_, fun ⟨h, h'⟩ => ⟨⟨a, h⟩, by rw [h']⟩⟩
  rintro ⟨c, hc⟩
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 hc
  exact ⟨c.2, rfl⟩

lemma id_mem (hW : InnerModel W) {x : ZFSet.{0}} (hx : x ∈ W) :
    graphSet (id : {a // a ∈ x} → {a // a ∈ x}) ∈ W := by
  refine graph_mem hW hx hx _ (dEq 1 2) (fun _ => x) (fun _ => hx) (fun a b => ?_)
    fun e e' h => by rw [h 1, h 2] <;> decide
  simp only [update_apply, if_true, if_false, OfNat.one_ne_ofNat, id, Subtype.ext_iff]

lemma ite_mem {p : Prop} [Decidable p] {a b : ZFSet.{0}} (ha : a ∈ W) (hb : b ∈ W) :
    (if p then a else b) ∈ W := by
  split_ifs
  exacts [ha, hb]

lemma comp_mem (hW : InnerModel W) {x y z : ZFSet.{0}} (hx : x ∈ W) (hy : y ∈ W) (hz : z ∈ W)
    (f : {a // a ∈ x} → {a // a ∈ y}) (g : {a // a ∈ y} → {a // a ∈ z}) (hf : graphSet f ∈ W)
    (hg : graphSet g ∈ W) : graphSet (g ∘ f) ∈ W := by
  refine graph_mem hW hx hz _ (dEx 3 (dAnd (dPair hW 1 3 8 (by omega) (by omega) (by omega))
    (dPair hW 3 2 9 (by omega) (by omega) (by omega))))
    (fun n => if n = 8 then graphSet f else graphSet g)
    (fun n => ite_mem hf hg) (fun a b => ?_) fun e e' h => ?_
  · simp only [update_apply, if_true, if_false, Nat.reduceEqDiff, OfNat.ofNat_ne_one,
      OfNat.one_ne_ofNat, pair_graph]
    constructor
    · rintro ⟨r, -, ⟨h1, rfl⟩, h2, h3⟩
      exact Subtype.ext h3
    · intro h1
      subst h1
      exact ⟨(f a).1, hW.trans y hy _ (f a).2, ⟨a.2, rfl⟩, (f a).2, rfl⟩
  · simp only [update_apply, if_true, if_false, Nat.reduceEqDiff,
      OfNat.one_ne_ofNat, h 1 (by decide) (by decide) (by decide) (by decide),
      h 2 (by decide) (by decide) (by decide) (by decide),
      h 8 (by decide) (by decide) (by decide) (by decide),
      h 9 (by decide) (by decide) (by decide) (by decide)]

end closure

section sets

variable {W : Set ZFSet.{0}} (hW : InnerModel W)

include hW

lemma empty_mem : (∅ : ZFSet.{0}) ∈ W := by
  obtain ⟨z, hz, -⟩ := hW.cover ∅ fun y hy => absurd hy (ZFSet.notMem_empty y)
  obtain ⟨b, hb, hb'⟩ := hW.sep (.neg (.eq 0 0)) (fun _ => z) (fun _ => hz) z hz
  have : b = ∅ := by
    rw [ZFSet.eq_empty]
    intro x hx
    exact ((hb' x).1 hx).2 rfl
  exact this ▸ hb

lemma one_mem : ({∅} : ZFSet.{0}) ∈ W := single hW (empty_mem hW)

lemma two_mem : ({∅, {∅}} : ZFSet.{0}) ∈ W := pairing hW (empty_mem hW) (one_mem hW)

lemma const_mem {x y : ZFSet.{0}} (hx : x ∈ W) (hy : y ∈ W) (c : {b // b ∈ y}) :
    graphSet (fun _ : {a // a ∈ x} => c) ∈ W := by
  refine graph_mem hW hx hy _ (dEq 2 8) (fun _ => c.1) (fun _ => hW.trans y hy _ c.2)
    (fun a b => ?_) fun e e' h => ?_
  · simp only [update_apply, if_true, if_false, Nat.reduceEqDiff, OfNat.ofNat_ne_one,
      Subtype.ext_iff]
    exact eq_comm
  · rw [h 2 (by decide) (by decide) (by decide) (by decide),
      h 8 (by decide) (by decide) (by decide) (by decide)]

omit hW in
lemma zero_ne : (∅ : ZFSet.{0}) ≠ {∅} := by
  intro h
  have h1 : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.2 rfl
  rw [← h] at h1
  exact ZFSet.notMem_empty ∅ h1

open Classical in
/-- The characteristic function of `s` on `x`. -/
noncomputable def chi (x s : ZFSet.{0}) :
    {a // a ∈ x} → {b // b ∈ ({∅, {∅}} : ZFSet.{0})} := fun a =>
  if a.1 ∈ s then ⟨{∅}, by simp⟩ else ⟨∅, by simp⟩

lemma chi_mem {x s : ZFSet.{0}} (hx : x ∈ W) (hs : s ∈ W) : graphSet (chi x s) ∈ W := by
  refine graph_mem hW hx (two_mem hW) _ (dOr (dAnd (dMem 1 8) (dEq 2 9))
    (dAnd (dNot (dMem 1 8)) (dEq 2 10)))
    (fun n => if n = 8 then s else if n = 9 then {∅} else ∅)
    (fun n => ite_mem hs (ite_mem (one_mem hW) (empty_mem hW))) (fun a b => ?_) fun e e' h => ?_
  · simp only [update_apply, if_true, if_false, Nat.reduceEqDiff, OfNat.ofNat_ne_one,
      OfNat.one_ne_ofNat, Subtype.ext_iff, chi]
    by_cases h : a.1 ∈ s
    · simp only [h, if_true, true_and, not_true, false_and, or_false]
      exact eq_comm
    · simp only [h, if_false, false_and, not_false_eq_true, true_and, false_or]
      exact eq_comm
  · rw [h 1 (by decide) (by decide) (by decide) (by decide),
      h 2 (by decide) (by decide) (by decide) (by decide),
      h 8 (by decide) (by decide) (by decide) (by decide),
      h 9 (by decide) (by decide) (by decide) (by decide),
      h 10 (by decide) (by decide) (by decide) (by decide)]

/-- A lift through an injective function of `W` belongs to `W`. -/
lemma lift_mem {x y r : ZFSet.{0}} (hx : x ∈ W) (hy : y ∈ W) (hr : r ∈ W)
    (h : {a // a ∈ x} → {a // a ∈ y}) (g : {a // a ∈ x} → {a // a ∈ r})
    (k : {a // a ∈ y} → {a // a ∈ r}) (hg : graphSet g ∈ W) (hk : graphSet k ∈ W)
    (H : ∀ a b, h a = b ↔ g a = k b) : graphSet h ∈ W := by
  refine graph_mem hW hx hy _ (dEx 3 (dAnd (dPair hW 1 3 8 (by omega) (by omega) (by omega))
    (dPair hW 2 3 9 (by omega) (by omega) (by omega))))
    (fun n => if n = 8 then graphSet g else graphSet k) (fun n => ite_mem hg hk)
    (fun a b => ?_) fun e e' h => ?_
  · simp only [update_apply, if_true, if_false, Nat.reduceEqDiff, OfNat.ofNat_ne_one,
      OfNat.one_ne_ofNat, pair_graph]
    rw [H]
    constructor
    · rintro ⟨s, -, ⟨h1, rfl⟩, h2, h3⟩
      exact Subtype.ext h3.symm
    · intro h1
      exact ⟨(g a).1, hW.trans r hr _ (g a).2, ⟨a.2, rfl⟩, b.2, by rw [h1]⟩
  · simp only [update_apply, if_true, if_false, Nat.reduceEqDiff,
      OfNat.one_ne_ofNat, h 1 (by decide) (by decide) (by decide) (by decide),
      h 2 (by decide) (by decide) (by decide) (by decide),
      h 8 (by decide) (by decide) (by decide) (by decide),
      h 9 (by decide) (by decide) (by decide) (by decide)]

/-- A factor through a surjective function of `W` belongs to `W`. -/
lemma factor_mem {x y r : ZFSet.{0}} (hx : x ∈ W) (hy : y ∈ W) (hr : r ∈ W)
    (h : {a // a ∈ x} → {a // a ∈ y}) (g : {a // a ∈ r} → {a // a ∈ x})
    (k : {a // a ∈ r} → {a // a ∈ y}) (hg : graphSet g ∈ W) (hk : graphSet k ∈ W)
    (H : ∀ a b, h a = b ↔ ∃ s, g s = a ∧ k s = b) : graphSet h ∈ W := by
  refine graph_mem hW hx hy _ (dEx 3 (dAnd (dPair hW 3 1 8 (by omega) (by omega) (by omega))
    (dPair hW 3 2 9 (by omega) (by omega) (by omega))))
    (fun n => if n = 8 then graphSet g else graphSet k) (fun n => ite_mem hg hk)
    (fun a b => ?_) fun e e' h => ?_
  · simp only [update_apply, if_true, if_false, Nat.reduceEqDiff, OfNat.ofNat_ne_one,
      OfNat.one_ne_ofNat, pair_graph]
    rw [H]
    constructor
    · rintro ⟨s, -, ⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨s, h1⟩, Subtype.ext h2, Subtype.ext h4⟩
    · rintro ⟨s, rfl, rfl⟩
      exact ⟨s.1, hW.trans r hr _ s.2, ⟨s.2, rfl⟩, s.2, rfl⟩
  · simp only [update_apply, if_true, if_false, Nat.reduceEqDiff,
      OfNat.one_ne_ofNat, h 1 (by decide) (by decide) (by decide) (by decide),
      h 2 (by decide) (by decide) (by decide) (by decide),
      h 8 (by decide) (by decide) (by decide) (by decide),
      h 9 (by decide) (by decide) (by decide) (by decide)]

/-- If the characteristic function of `y` belongs to `W`, then `y` belongs to `W`. -/
lemma of_chi {x y : ZFSet.{0}} (hx : x ∈ W) (hy : y ⊆ x) (h : graphSet (chi x y) ∈ W) : y ∈ W := by
  obtain ⟨φ, hφ⟩ := dPair hW 0 1 2 (by omega) (by omega) (by omega)
  have he : ∀ n : ℕ, (fun n : ℕ => if n = 1 then ({∅} : ZFSet.{0}) else graphSet (chi x y)) n ∈ W :=
    fun n => ite_mem (one_mem hW) h
  obtain ⟨b, hb, hb'⟩ := hW.sep φ _ he x hx
  have : b = y := by
    ext a
    rw [hb']
    have key : ∀ ha : a ∈ x, ((chi x y ⟨a, ha⟩).1 = {∅} ↔ a ∈ y) := by
      intro ha
      by_cases h : a ∈ y
      · simp [chi, h]
      · simp only [chi, h, if_false, iff_false]
        exact zero_ne
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (hφ _ (upd he 0 (hW.trans x hx a h1))).1 h2
      simp only [update_apply, if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, pair_graph] at h3
      obtain ⟨h4, h5⟩ := h3
      exact (key h4).1 h5
    · intro h1
      refine ⟨hy h1, (hφ _ (upd he 0 (hW.trans x hx a (hy h1)))).2 ?_⟩
      simp only [update_apply, if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero,
        OfNat.ofNat_ne_one, pair_graph]
      exact ⟨hy h1, (key (hy h1)).2 h1⟩
  exact this ▸ hb

lemma univ_of_power (h : ∀ x ∈ W, ∀ y, y ⊆ x → y ∈ W) : W = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    obtain ⟨z, hz, hz'⟩ := hW.cover x ih
    exact h z hz x hz'

end sets

lemma bounded_abs {W : Set ZFSet.{0}} (hW : InnerModel W) (φ : Fm) (h : Bounded φ) :
    ∀ e : ℕ → ZFSet.{0}, (∀ n, e n ∈ W) → (Sat W φ e ↔ Sat Set.univ φ e) := by
  induction φ with
  | mem i j => exact fun _ _ => Iff.rfl
  | eq i j => exact fun _ _ => Iff.rfl
  | neg φ ih => exact fun e he => not_congr (ih h e he)
  | and φ ψ ih ih' => exact fun e he => and_congr (ih h.1 e he) (ih' h.2 e he)
  | all i φ _ => exact h.elim
  | ball i j φ ih =>
    intro e he
    constructor
    · intro h1 x _ hx
      have hxW := hW.trans _ (he j) x hx
      exact (ih h _ (upd he i hxW)).1 (h1 x hxW hx)
    · intro h1 x hxW hx
      exact (ih h _ (upd he i hxW)).2 (h1 x trivial hx)

section functor

variable (M : {W : Set ZFSet.{0} // CatModel W})

lemma faithful : (incl M).Faithful := ⟨fun h => Subtype.ext h⟩

variable {M}

lemma full_iff : (incl M).Full ↔ ∀ (x y : SetsOf M)
    (h : {a // a ∈ x.carrier} → {b // b ∈ y.carrier}), graphSet h ∈ M.1 := by
  constructor
  · intro H x y h
    obtain ⟨f, hf⟩ := H.map_surjective (X := x) (Y := y) h
    have : f.1 = h := hf
    exact this ▸ f.2
  · intro H
    exact ⟨fun {x y} h => ⟨⟨h, H x y h⟩, rfl⟩⟩

lemma power_of_full (H : (incl M).Full) : ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1 := by
  intro x hx y hy
  exact of_chi M.2.toInnerModel hx hy (full_iff.1 H ⟨x, hx⟩ ⟨_, two_mem M.2.toInnerModel⟩ (chi x y))

lemma full_of_left (H : (incl M).IsLeftAdjoint) : (incl M).Full := by
  rw [full_iff]
  intro x y h
  let adj := Adjunction.ofIsLeftAdjoint (incl M)
  let R := (incl M).rightAdjoint
  let Y : SetsV := (incl M).obj y
  let r : SetsOf M := R.obj Y
  let ε : {a // a ∈ r.carrier} → {b // b ∈ y.carrier} := adj.counit.app Y
  let η : y ⟶ r := adj.unit.app y
  have h1 : ∀ b, ε (η.1 b) = b := fun b => congrFun (adj.left_triangle_components y) b
  have h2 : ∀ s, η.1 (ε s) = s := by
    intro s
    let p : SetsOf M := ⟨{∅}, one_mem M.2.toInnerModel⟩
    let g1 : p ⟶ r := ⟨fun _ => s, const_mem M.2.toInnerModel p.mem r.mem s⟩
    let g2 : p ⟶ r := ⟨fun _ => η.1 (ε s), const_mem M.2.toInnerModel p.mem r.mem _⟩
    have h3 : g2 = g1 := by
      apply (adj.homEquiv p Y).symm.injective
      rw [adj.homEquiv_counit, adj.homEquiv_counit]
      funext a
      exact h1 (ε s)
    exact congrFun (congrArg Subtype.val h3) ⟨∅, ZFSet.mem_singleton.2 rfl⟩
  let h' : (incl M).obj x ⟶ Y := h
  let g : x ⟶ r := adj.homEquiv x Y h'
  have h4 : ∀ a, ε (g.1 a) = h a := by
    intro a
    have : (adj.homEquiv x Y).symm g = h' := Equiv.symm_apply_apply _ _
    rw [adj.homEquiv_counit] at this
    exact congrFun this a
  refine lift_mem M.2.toInnerModel x.mem y.mem r.mem h g.1 η.1 g.2 η.2 fun a b => ⟨?_, fun h5 => ?_⟩
  · rintro rfl
    rw [← h4, h2]
  · rw [← h4, h5, h1]

lemma full_of_right (H : (incl M).IsRightAdjoint) : (incl M).Full := by
  rw [full_iff]
  intro x y h
  let adj := Adjunction.ofIsRightAdjoint (incl M)
  let L := (incl M).leftAdjoint
  let X : SetsV := (incl M).obj x
  let r : SetsOf M := L.obj X
  let η : {a // a ∈ x.carrier} → {b // b ∈ r.carrier} := adj.unit.app X
  have hη : ∀ (z : SetsOf M) (f : r ⟶ z) (a), (adj.homEquiv X z f : _ → _) a = f.1 (η a) := by
    intro z f a
    rw [adj.homEquiv_unit]
    rfl
  have hinj : ∀ (z : SetsOf M) (f g : r ⟶ z), (∀ a, f.1 (η a) = g.1 (η a)) → f = g := by
    intro z f g H
    apply (adj.homEquiv X z).injective
    funext a
    exact (hη z f a).trans ((H a).trans (hη z g a).symm)
  have hsurj : ∀ s, ∃ a, η a = s := by
    intro s
    by_contra hn
    push Not at hn
    let t : SetsOf M := ⟨_, two_mem M.2.toInnerModel⟩
    have hs : ({s.1} : ZFSet.{0}) ∈ M.1 := single M.2.toInnerModel (M.2.toInnerModel.trans _ r.mem _ s.2)
    let g1 : r ⟶ t := ⟨chi r.carrier {s.1}, chi_mem M.2.toInnerModel r.mem hs⟩
    let g2 : r ⟶ t := ⟨chi r.carrier ∅, chi_mem M.2.toInnerModel r.mem (empty_mem M.2.toInnerModel)⟩
    have h1 : g1 = g2 := hinj t g1 g2 fun a => by
      have h2 : ¬ (η a).1 = s.1 := fun h => hn a (Subtype.ext h)
      simp [g1, g2, chi, h2]
    have h2 := congrArg Subtype.val (congrFun (congrArg Subtype.val h1) s)
    simp only [g1, g2, chi, ZFSet.mem_singleton, if_true, ZFSet.notMem_empty, if_false] at h2
    exact zero_ne h2.symm
  let g : r ⟶ x := (adj.homEquiv X x).symm (𝟙 X)
  have hg : ∀ a, g.1 (η a) = a := by
    intro a
    exact (hη x g a).symm.trans (congrFun ((adj.homEquiv X x).apply_symm_apply (𝟙 X)) a)
  let h' : X ⟶ (incl M).obj y := h
  let k : r ⟶ y := (adj.homEquiv X y).symm h'
  have hk : ∀ a, k.1 (η a) = h a := by
    intro a
    exact (hη y k a).symm.trans (congrFun ((adj.homEquiv X y).apply_symm_apply h') a)
  refine factor_mem M.2.toInnerModel x.mem y.mem r.mem h g.1 k.1 g.2 k.2 fun a b => ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨η a, hg a, hk a⟩
  · rintro ⟨s, h1, h2⟩
    obtain ⟨a', rfl⟩ := hsurj s
    rw [hg] at h1
    rw [← h2, hk, h1]

lemma equiv_of_univ (h : M.1 = Set.univ) : (incl M).IsEquivalence := by
  have h1 := faithful M
  have h2 : (incl M).Full := full_iff.2 fun x y f => by
    rw [h]
    trivial
  have h3 : (incl M).EssSurj := ⟨fun A => ⟨⟨A.carrier, by rw [h]; trivial⟩, ⟨Iso.refl _⟩⟩⟩
  exact {}

lemma tfae : [(incl M).Full, (incl M).IsLeftAdjoint, (incl M).IsRightAdjoint,
      ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1, M.1 = Set.univ].TFAE := by
  tfae_have 1 → 4 := power_of_full
  tfae_have 4 → 5 := univ_of_power M.2.toInnerModel
  tfae_have 5 → 2 := fun h => by
    have := equiv_of_univ h
    infer_instance
  tfae_have 5 → 3 := fun h => by
    have := equiv_of_univ h
    infer_instance
  tfae_have 2 → 1 := full_of_left
  tfae_have 3 → 1 := full_of_right
  tfae_finish

lemma no_choice (H : ∃ (x y : SetsOf M) (f : x ⟶ y), Surjective f.1 ∧
    ∀ g : y ⟶ x, ∃ b, f.1 (g.1 b) ≠ b) : M.1 ≠ Set.univ := by
  obtain ⟨x, y, f, hf, h⟩ := H
  intro hu
  choose g hg using hf
  obtain ⟨b, hb⟩ := h ⟨g, by rw [hu]; trivial⟩
  exact hb (hg b)

end functor

end Mo439938

open OMA.S_mo_439938 Mo439938 in
theorem OMA.solution : type_of% @OMA.S_mo_439938.main := by
  refine ⟨fun W hW => { hW with
    id_mem := fun x hx => id_mem hW hx
    comp_mem := fun x hx y hy z hz f g hf hg => comp_mem hW hx hy hz f g hf hg }, fun M => ?_⟩
  have T := tfae (M := M)
  refine ⟨faithful M, T, fun H => ?_, fun φ h => bounded_abs M.2.toInnerModel φ h⟩
  have h := no_choice H
  refine ⟨h, fun h' => h ((T.out 0 4).1 h'), fun h' => h ((T.out 1 4).1 h'),
    fun h' => h ((T.out 2 4).1 h'), ?_⟩
  by_contra hn
  push Not at hn
  exact h ((T.out 3 4).1 hn)
