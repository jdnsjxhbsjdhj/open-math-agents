import OMAStatements.S_mo_468417

namespace OMA.P_mo_468417

open OMA.S_mo_468417 Set

abbrev Or : Type 1 := Ordinal.{0}

/-! ### Definability over a transitive model -/

section Def
variable {M : Set ZFSet.{0}}

/-- P is defined over M by a formula. -/
def D (M : Set ZFSet.{0}) (P : (ℕ → ZFSet.{0}) → Prop) : Prop :=
  ∃ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → (Sat M p v ↔ P v)

lemma cons_mem {x : ZFSet.{0}} {v : ℕ → ZFSet.{0}} (hx : x ∈ M) (hv : ∀ n, v n ∈ M) : ∀ n, cons x v n ∈ M
  | 0 => hx
  | n + 1 => hv n

lemma D.congr {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : ∀ v, (∀ n, v n ∈ M) → (P v ↔ Q v)) : D M Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun v hv => (hp v hv).trans (h' v hv)⟩

lemma D.mem (i j : ℕ) : D M fun v => v i ∈ v j := ⟨.mem i j, fun _ _ => Iff.rfl⟩
lemma D.eq (i j : ℕ) : D M fun v => v i = v j := ⟨.eq i j, fun _ _ => Iff.rfl⟩

lemma D.neg {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) : D M fun v => ¬ P v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.neg p, fun v hv => not_congr (hp v hv)⟩

lemma D.and {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => P v ∧ Q v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨.and p q, fun v hv => and_congr (hp v hv) (hq v hv)⟩

lemma D.all {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) : D M fun v => ∀ x ∈ M, P (cons x v) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.all p, fun v hv => forall₂_congr fun x hx => hp _ (cons_mem hx hv)⟩

lemma D.imp {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => P v → Q v :=
  (h.and h'.neg).neg.congr fun v _ => by tauto

lemma D.or {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => P v ∨ Q v :=
  (h.neg.and h'.neg).neg.congr fun v _ => by tauto

lemma D.iff {P Q : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (h' : D M Q) : D M fun v => (P v ↔ Q v) :=
  ((h.imp h').and (h'.imp h)).congr fun v _ => by tauto

lemma D.ex {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) : D M fun v => ∃ x ∈ M, P (cons x v) :=
  h.neg.all.neg.congr fun v _ => by push Not; rfl

/-- Renaming of variables. -/
def lift (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => s n + 1

def ren : Fm → (ℕ → ℕ) → Fm
  | .mem i j, s => .mem (s i) (s j)
  | .eq i j, s => .eq (s i) (s j)
  | .neg p, s => .neg (ren p s)
  | .and p q, s => .and (ren p s) (ren q s)
  | .all p, s => .all (ren p (lift s))

lemma sat_ren (p : Fm) : ∀ (s : ℕ → ℕ) (v : ℕ → ZFSet.{0}), Sat M (ren p s) v ↔ Sat M p fun n => v (s n) := by
  induction p with
  | mem i j => intro s v; rfl
  | eq i j => intro s v; rfl
  | neg p ih => intro s v; exact not_congr (ih s v)
  | and p q h1 h2 => intro s v; exact and_congr (h1 s v) (h2 s v)
  | all p ih =>
    intro s v
    refine forall₂_congr fun x _ => ?_
    rw [ih]
    have : (fun n => cons x v (lift s n)) = cons x fun n => v (s n) := by
      funext n; cases n <;> rfl
    rw [this]

lemma D.ren {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) (s : ℕ → ℕ) : D M fun v => P fun n => v (s n) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨OMA.P_mo_468417.ren p s, fun v hv => (sat_ren p s v).trans (hp _ fun n => hv _)⟩

variable (hM : InnerZF M)
include hM

lemma sing_mem {x : ZFSet.{0}} (hx : x ∈ M) : ({x} : ZFSet.{0}) ∈ M := by
  have := hM.pair x hx x hx
  rwa [show ({x, x} : ZFSet.{0}) = {x} by ext z; simp] at this

lemma pair_mem {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M :=
  hM.pair _ (sing_mem hM hx) _ (hM.pair _ hx _ hy)

lemma of_pair_mem {x y : ZFSet.{0}} (h : ZFSet.pair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  have h1 : ({x, y} : ZFSet.{0}) ∈ M := hM.trans _ h _ (by simp [ZFSet.pair])
  exact ⟨hM.trans _ h1 _ (by simp), hM.trans _ h1 _ (by simp)⟩

lemma ext_mem {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : x = y ↔ ∀ z ∈ M, (z ∈ x ↔ z ∈ y) := by
  constructor
  · rintro rfl z _; rfl
  · intro h
    ext z
    exact ⟨fun hz => (h z (hM.trans _ hx _ hz)).1 hz, fun hz => (h z (hM.trans _ hy _ hz)).2 hz⟩

lemma D.pair (i j k : ℕ) : D M fun v => v k = ZFSet.pair (v i) (v j) := by
  have h1 : D M fun v => ∃ s ∈ M, ∃ t ∈ M, (∀ z ∈ M, (z ∈ s ↔ z = v i)) ∧
      (∀ z ∈ M, (z ∈ t ↔ (z = v i ∨ z = v j))) ∧ ∀ z ∈ M, (z ∈ v k ↔ (z = s ∨ z = t)) :=
    (D.ex (D.ex (((D.mem 0 2).iff (D.eq 0 (i + 3))).all.and
      (((D.mem 0 1).iff ((D.eq 0 (i + 3)).or (D.eq 0 (j + 3)))).all.and
        ((D.mem 0 (k + 3)).iff ((D.eq 0 2).or (D.eq 0 1))).all))))
  refine h1.congr fun v hv => ?_
  constructor
  · rintro ⟨s, hs, t, ht, h1, h2, h3⟩
    have e1 : s = {v i} := (ext_mem hM hs (sing_mem hM (hv i))).2 fun z hz => by simpa using h1 z hz
    have e2 : t = {v i, v j} := (ext_mem hM ht (hM.pair _ (hv i) _ (hv j))).2 fun z hz => by simpa using h2 z hz
    refine (ext_mem hM (hv k) (pair_mem hM (hv i) (hv j))).2 fun z hz => ?_
    rw [h3 z hz, e1, e2]; simp [ZFSet.pair]
  · intro h
    refine ⟨{v i}, sing_mem hM (hv i), {v i, v j}, hM.pair _ (hv i) _ (hv j), ?_, ?_, ?_⟩
    · intro z _; simp
    · intro z _; simp
    · intro z _; rw [h]; simp [ZFSet.pair]

/-- The ordered pair of two variables belongs to a third one. -/
lemma D.pm (i j k : ℕ) : D M fun v => ZFSet.pair (v i) (v j) ∈ v k := by
  have h1 : D M fun v => ∃ p ∈ M, p = ZFSet.pair (v i) (v j) ∧ p ∈ v k :=
    D.ex ((D.pair hM (i + 1) (j + 1) 0).and (D.mem 0 (k + 1)))
  refine h1.congr fun v hv => ?_
  constructor
  · rintro ⟨p, _, rfl, h⟩; exact h
  · intro h; exact ⟨_, pair_mem hM (hv i) (hv j), rfl, h⟩

lemma sepD {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ M) {a : ZFSet.{0}}
    (ha : a ∈ M) : ∃ b ∈ M, ∀ x, x ∈ b ↔ x ∈ a ∧ P (cons x v) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨b, hb, h⟩ := hM.sep p v hv a ha
  refine ⟨b, hb, fun x => (h x).trans (and_congr_right fun hx => hp _ (cons_mem (hM.trans _ ha _ hx) hv))⟩

lemma collD {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ M) {a : ZFSet.{0}}
    (ha : a ∈ M) (h' : ∀ x ∈ a, ∃ y ∈ M, P (cons y (cons x v))) :
    ∃ b ∈ M, ∀ x ∈ a, ∃ y ∈ b, P (cons y (cons x v)) := by
  obtain ⟨p, hp⟩ := h
  have h1 : ∀ x ∈ a, ∀ y ∈ M, (Sat M p (cons y (cons x v)) ↔ P (cons y (cons x v))) := fun x hx y hy =>
    hp _ (cons_mem hy (cons_mem (hM.trans _ ha _ hx) hv))
  obtain ⟨b, hb, h2⟩ := hM.coll p v hv a ha fun x hx => by
    obtain ⟨y, hy, h3⟩ := h' x hx
    exact ⟨y, hy, (h1 x hx y hy).2 h3⟩
  refine ⟨b, hb, fun x hx => ?_⟩
  obtain ⟨y, hy, h3⟩ := h2 x hx
  exact ⟨y, hy, (h1 x hx y (hM.trans _ hb _ hy)).1 h3⟩

/-- The image of a set under a definable function. -/
lemma image_mem {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ M) {a : ZFSet.{0}}
    (ha : a ∈ M) (h' : ∀ x ∈ a, ∃ y ∈ M, ∀ z ∈ M, (P (cons z (cons x v)) ↔ z = y)) :
    ∃ b ∈ M, ∀ z, z ∈ b ↔ z ∈ M ∧ ∃ x ∈ a, P (cons z (cons x v)) := by
  obtain ⟨b, hb, h1⟩ := collD hM h hv ha fun x hx => by
    obtain ⟨y, hy, h2⟩ := h' x hx
    exact ⟨y, hy, (h2 y hy).2 rfl⟩
  -- variables: z, a, v
  have h2 : D M fun w => ∃ x ∈ M, x ∈ w 1 ∧ P (cons (w 0) (cons x fun n => w (n + 2))) := by
    refine D.congr (D.ex ((D.mem 0 2).and (h.ren fun n => match n with | 0 => 1 | 1 => 0 | n + 2 => n + 3))) ?_
    intro w _
    refine exists_congr fun x => and_congr_right fun _ => and_congr Iff.rfl ?_
    have : (fun n => cons x w (match n with | 0 => 1 | 1 => 0 | n + 2 => n + 3)) =
        cons (w 0) (cons x fun n => w (n + 2)) := by
      funext n; rcases n with _ | _ | n <;> rfl
    rw [← this]
  obtain ⟨c, hc, h3⟩ := sepD hM h2 (cons_mem ha hv) hb
  refine ⟨c, hc, fun z => (h3 z).trans ?_⟩
  constructor
  · rintro ⟨hz, x, _, hx, h4⟩
    exact ⟨hM.trans _ hb _ hz, x, hx, h4⟩
  · rintro ⟨hz, x, hx, h4⟩
    refine ⟨?_, x, hM.trans _ ha _ hx, hx, h4⟩
    obtain ⟨y, hy, h5⟩ := h' x hx
    obtain ⟨y', hy', h6⟩ := h1 x hx
    rw [(h5 z hz).1 h4, ← (h5 y' (hM.trans _ hb _ hy')).1 h6]
    exact hy'

/-- The graph of a definable function on a set. -/
lemma graph_mem {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ M) {a : ZFSet.{0}}
    (ha : a ∈ M) (h' : ∀ x ∈ a, ∃ y ∈ M, ∀ z ∈ M, (P (cons z (cons x v)) ↔ z = y)) :
    ∃ b ∈ M, ∀ z, z ∈ b ↔ ∃ x ∈ a, ∃ y ∈ M, P (cons y (cons x v)) ∧ z = ZFSet.pair x y := by
  have h2 : D M fun w => ∃ y ∈ M, P (cons y fun n => w (n + 1)) ∧ w 0 = ZFSet.pair (w 1) y := by
    refine D.congr (D.ex ((h.ren fun n => match n with | 0 => 0 | n + 1 => n + 2).and (D.pair hM 2 0 1))) ?_
    intro w _
    refine exists_congr fun x => and_congr_right fun _ => and_congr ?_ Iff.rfl
    have : (fun n => cons x w (match n with | 0 => 0 | n + 1 => n + 2)) = cons x fun n => w (n + 1) := by
      funext n; rcases n with _ | n <;> rfl
    rw [← this]
  obtain ⟨b, hb, h3⟩ := image_mem hM h2 hv ha fun x hx => by
    obtain ⟨y, hy, h4⟩ := h' x hx
    refine ⟨ZFSet.pair x y, pair_mem hM (hM.trans _ ha _ hx) hy, fun z _ => ?_⟩
    constructor
    · rintro ⟨y', hy', h5, h6⟩
      rw [← (h4 y' hy').1 h5]; exact h6
    · rintro rfl
      exact ⟨y, hy, (h4 y hy).2 rfl, rfl⟩
  refine ⟨b, hb, fun z => (h3 z).trans ?_⟩
  constructor
  · rintro ⟨_, x, hx, y, hy, h5, h6⟩; exact ⟨x, hx, y, hy, h5, h6⟩
  · rintro ⟨x, hx, y, hy, h5, rfl⟩
    exact ⟨pair_mem hM (hM.trans _ ha _ hx) hy, x, hx, y, hy, h5, rfl⟩

end Def

/-! ### Ordinals and relations in M -/

noncomputable abbrev o (x : Or) : ZFSet.{0} := x.toZFSet

lemma mem_o {x : ZFSet.{0}} {b : Or} : x ∈ o b ↔ ∃ a < b, x = o a := by
  rw [Ordinal.mem_toZFSet_iff]
  exact exists_congr fun a => and_congr_right fun _ => eq_comm

lemma o_mem {a b : Or} : o a ∈ o b ↔ a < b := Ordinal.toZFSet_mem_toZFSet_iff
lemma o_inj {a b : Or} (h : o a = o b) : a = b := Ordinal.toZFSet_injective h

lemma o_sub {a b : Or} (h : a ≤ b) : o a ⊆ o b := by
  intro z hz
  obtain ⟨c, hc, rfl⟩ := mem_o.1 hz
  exact o_mem.2 (hc.trans_le h)


lemma exists_least {S : Set Or} (h : S.Nonempty) : ∃ a ∈ S, ∀ b < a, b ∉ S := by
  obtain ⟨a, ha, h1⟩ := WellFounded.has_min (wellFounded_lt (α := Or)) S h
  exact ⟨a, ha, fun b hb hS => h1 b hS hb⟩

section Tools
variable {M : Set ZFSet.{0}} (hM : InnerZF M)
include hM

lemma union_mem {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : x ∪ y ∈ M := by
  have := hM.union _ (hM.pair x hx y hy)
  rwa [show ZFSet.sUnion {x, y} = x ∪ y by ext z; simp] at this

lemma prod_mem {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) :
    ∃ c ∈ M, ∀ u ∈ x, ∀ w ∈ y, ZFSet.pair u w ∈ c := by
  obtain ⟨p, hp, h1⟩ := hM.power _ (union_mem hM hx hy)
  obtain ⟨q, hq, h2⟩ := hM.power _ hp
  refine ⟨q, hq, fun u hu w hw => ?_⟩
  have huM := hM.trans _ hx _ hu
  have hwM := hM.trans _ hy _ hw
  refine h2 _ (pair_mem hM huM hwM) ?_
  intro z hz
  simp only [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
  rcases hz with rfl | rfl
  · refine h1 _ (sing_mem hM huM) ?_
    intro t ht
    rw [ZFSet.mem_singleton] at ht
    rw [ht]; exact ZFSet.mem_union.2 (Or.inl hu)
  · refine h1 _ (hM.pair _ huM _ hwM) ?_
    intro t ht
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ZFSet.mem_union.2 (Or.inl hu)
    · exact ZFSet.mem_union.2 (Or.inr hw)

lemma D.sub (i j : ℕ) : D M fun v => v i ⊆ v j := by
  refine D.congr (((D.mem 0 (i + 1)).imp (D.mem 0 (j + 1))).all) fun v hv => ?_
  exact ⟨fun h z hz => h z (hM.trans _ (hv i) _ hz) hz, fun h z _ hz => h hz⟩

/-- A definable relation between two sets in M is coded in M. -/
lemma rel_mem {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ M) {a b : ZFSet.{0}}
    (ha : a ∈ M) (hb : b ∈ M) :
    ∃ f ∈ M, ∀ x y, ZFSet.pair x y ∈ f ↔ x ∈ a ∧ y ∈ b ∧ P (cons y (cons x v)) := by
  obtain ⟨c, hc, h1⟩ := prod_mem hM ha hb
  have h2 : D M fun w => ∃ x ∈ M, ∃ y ∈ M, w 0 = ZFSet.pair x y ∧ x ∈ w 1 ∧ y ∈ w 2 ∧
      P (cons y (cons x fun n => w (n + 3))) := by
    refine D.congr (D.ex (D.ex ((D.pair hM 1 0 2).and ((D.mem 1 3).and ((D.mem 0 4).and
      (h.ren fun n => match n with | 0 => 0 | 1 => 1 | n + 2 => n + 5)))))) ?_
    intro w _
    refine exists_congr fun x => and_congr_right fun _ => exists_congr fun y => and_congr_right fun _ => ?_
    have : (fun n => cons y (cons x w) (match n with | 0 => 0 | 1 => 1 | n + 2 => n + 5)) =
        cons y (cons x fun n => w (n + 3)) := by
      funext n; rcases n with _ | _ | n <;> rfl
    rw [← this]
    exact Iff.rfl
  obtain ⟨f, hf, h3⟩ := sepD hM h2 (cons_mem ha (cons_mem hb hv)) hc
  refine ⟨f, hf, fun x y => (h3 _).trans ?_⟩
  constructor
  · rintro ⟨_, x', _, y', _, h4, h5, h6, h7⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h4
    exact ⟨h5, h6, h7⟩
  · rintro ⟨h5, h6, h7⟩
    exact ⟨h1 x h5 y h6, x, hM.trans _ ha _ h5, y, hM.trans _ hb _ h6, rfl, h5, h6, h7⟩

lemma o_lt {a b : Or} (h : a < b) (hb : o b ∈ M) : o a ∈ M := hM.trans _ hb _ (o_mem.2 h)

lemma o_le {a b : Or} (h : a ≤ b) (hb : o b ∈ M) : o a ∈ M := by
  rcases h.eq_or_lt with rfl | h
  · exact hb
  · exact o_lt hM h hb

lemma o_succ {a : Or} (h : o a ∈ M) : o (a + 1) ∈ M := by
  have h1 := union_mem hM h (sing_mem hM h)
  have h2 : o (a + 1) = o a ∪ {o a} := by
    ext z
    rw [ZFSet.mem_union, ZFSet.mem_singleton, mem_o, mem_o]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases (Order.lt_add_one_iff.1 hb).eq_or_lt with rfl | hb
      · exact Or.inr rfl
      · exact Or.inl ⟨b, hb, rfl⟩
    · rintro (⟨b, hb, rfl⟩ | rfl)
      · exact ⟨b, hb.trans (lt_add_one a), rfl⟩
      · exact ⟨a, lt_add_one a, rfl⟩
  rw [h2]; exact h1

lemma D.isOrd (i : ℕ) : D M fun v => IsOrd (v i) := by
  have h : D M fun v => (∀ y ∈ M, y ∈ v i → ∀ z ∈ M, z ∈ y → z ∈ v i) ∧
      ∀ y ∈ M, y ∈ v i → ∀ z ∈ M, z ∈ y → ∀ u ∈ M, u ∈ z → u ∈ y :=
    ((D.mem 0 (i + 1)).imp ((D.mem 0 1).imp (D.mem 0 (i + 2))).all).all.and
      ((D.mem 0 (i + 1)).imp ((D.mem 0 1).imp ((D.mem 0 1).imp (D.mem 0 2)).all).all).all
  refine h.congr fun v hv => ?_
  constructor
  · intro h
    have h1 : (v i).IsOrdinal := by
      refine ⟨fun y hy z hz => ?_, fun {u z y} hu hz hy => ?_⟩
      · have hyM := hM.trans _ (hv i) _ hy
        exact h.1 y hyM hy z (hM.trans _ hyM _ hz) hz
      · have hyM := hM.trans _ (hv i) _ hy
        have hzM := hM.trans _ hyM _ hz
        exact h.2 y hyM hy z hzM hz u (hM.trans _ hzM _ hu) hu
    exact ⟨(v i).rank, h1.toZFSet_rank_eq.symm⟩
  · rintro ⟨b, hb⟩
    rw [hb]
    constructor
    · intro y _ hy z _ hz
      obtain ⟨c, hc, rfl⟩ := mem_o.1 hy
      exact o_sub hc.le hz
    · intro y _ hy z _ hz u _ hu
      obtain ⟨c, hc, rfl⟩ := mem_o.1 hy
      obtain ⟨d, hd, rfl⟩ := mem_o.1 hz
      exact o_sub hd.le hu

/-- The ordinals in a set are bounded in M. -/
lemma sup_mem {b : ZFSet.{0}} (hb : b ∈ M) : ∃ l : Or, o l ∈ M ∧ ∀ a : Or, o a ∈ b → a ≤ l := by
  obtain ⟨c, hc, h⟩ := sepD hM (D.isOrd hM 0) (v := fun _ => b) (fun _ => hb) hb
  have hu := hM.union _ hc
  have h1 : (ZFSet.sUnion c).IsOrdinal := by
    refine ⟨fun y hy z hz => ?_, fun {u z y} hu hz hy => ?_⟩
    · obtain ⟨w, hw, hy⟩ := ZFSet.mem_sUnion.1 hy
      obtain ⟨_, d, hd⟩ := (h w).1 hw
      replace hd : w = o d := hd
      subst hd
      obtain ⟨e, he, rfl⟩ := mem_o.1 hy
      exact ZFSet.mem_sUnion.2 ⟨_, hw, o_sub he.le hz⟩
    · obtain ⟨w, hw, hy⟩ := ZFSet.mem_sUnion.1 hy
      obtain ⟨_, d, hd⟩ := (h w).1 hw
      replace hd : w = o d := hd
      subst hd
      obtain ⟨e, he, rfl⟩ := mem_o.1 hy
      obtain ⟨g, hg, rfl⟩ := mem_o.1 hz
      exact o_sub hg.le hu
  have h2 : ZFSet.sUnion c = o (ZFSet.sUnion c).rank := h1.toZFSet_rank_eq.symm
  refine ⟨(ZFSet.sUnion c).rank, by rw [← h2]; exact hu, fun a ha => ?_⟩
  by_contra h3
  have h4 : o (ZFSet.sUnion c).rank ∈ ZFSet.sUnion c :=
    ZFSet.mem_sUnion.2 ⟨o a, (h _).2 ⟨ha, a, rfl⟩, o_mem.2 (not_le.1 h3)⟩
  rw [← h2] at h4
  exact ZFSet.mem_irrefl _ h4

/-! ### The cumulative hierarchy in M -/

omit hM in
/-- w consists of the members of M of rank below r. -/
def VS (M : Set ZFSet.{0}) (w : ZFSet.{0}) (r : Or) : Prop := ∀ z, z ∈ w ↔ z ∈ M ∧ z.rank < r

omit hM in
def Below (M : Set ZFSet.{0}) (h g z : ZFSet.{0}) : Prop :=
  ∃ d ∈ M, d ∈ g ∧ ∃ u ∈ M, ZFSet.pair d u ∈ h ∧ z ⊆ u

omit hM in
def Hist (M : Set ZFSet.{0}) (h b : ZFSet.{0}) : Prop :=
  ∀ g ∈ M, (g ∈ b ∨ g = b) → ∀ w ∈ M, (ZFSet.pair g w ∈ h ↔ ∀ z ∈ M, (z ∈ w ↔ Below M h g z))

omit hM in
def Vr (M : Set ZFSet.{0}) (w g : ZFSet.{0}) : Prop := ∃ h ∈ M, Hist M h g ∧ ZFSet.pair g w ∈ h

lemma D.hist (h b : ℕ) : D M fun v => Hist M (v h) (v b) :=
  (((D.mem 0 (b + 1)).or (D.eq 0 (b + 1))).imp ((D.pm hM 1 0 (h + 2)).iff
    ((D.mem 0 1).iff (D.ex ((D.mem 0 3).and (D.ex ((D.pm hM 1 0 (h + 5)).and (D.sub hM 2 0)))))).all).all).all

lemma D.vr (w g : ℕ) : D M fun v => Vr M (v w) (v g) :=
  D.ex ((D.hist hM 0 (g + 1)).and (D.pm hM (g + 1) (w + 1) 0))

omit hM in
lemma vs_uniq {w w' : ZFSet.{0}} {r : Or} (h : VS M w r) (h' : VS M w' r) : w = w' := by
  ext z; rw [h, h']

lemma below_iff {h : ZFSet.{0}} {g : Or} (hg : o g ∈ M) (hA : ∀ d < g, ∃ w ∈ M, VS M w d)
    (h1 : ∀ d < g, ∀ u ∈ M, (ZFSet.pair (o d) u ∈ h ↔ VS M u d)) {z : ZFSet.{0}} (hz : z ∈ M) :
    Below M h (o g) z ↔ z.rank < g := by
  constructor
  · rintro ⟨d', _, hd, u, hu, h2, h3⟩
    obtain ⟨d, hhd, rfl⟩ := mem_o.1 hd; clear hd; have hd := hhd
    refine lt_of_le_of_lt (ZFSet.rank_le_iff.2 fun {y} hy => ?_) hd
    exact (((h1 d hd u hu).1 h2 y).1 (h3 hy)).2
  · intro h2
    obtain ⟨u, hu, h3⟩ := hA _ h2
    exact ⟨_, o_lt hM h2 hg, o_mem.2 h2, u, hu, (h1 _ h2 u hu).2 h3, fun y hy =>
      (h3 y).2 ⟨hM.trans _ hz _ hy, ZFSet.rank_lt_of_mem hy⟩⟩

lemma hist_iff {h : ZFSet.{0}} {b : Or} (hb : o b ∈ M) (hA : ∀ d < b, ∃ w ∈ M, VS M w d) :
    Hist M h (o b) ↔ ∀ g ≤ b, ∀ w ∈ M, (ZFSet.pair (o g) w ∈ h ↔ VS M w g) := by
  have key : ∀ g ≤ b, (∀ d < g, ∀ u ∈ M, (ZFSet.pair (o d) u ∈ h ↔ VS M u d)) → ∀ w ∈ M,
      ((∀ z ∈ M, (z ∈ w ↔ Below M h (o g) z)) ↔ VS M w g) := by
    intro g hg h1 w hw
    have h2 := fun z hz => below_iff hM (o_le hM hg hb) (fun d hd => hA d (hd.trans_le hg)) h1 (z := z) hz
    constructor
    · intro h3 z
      constructor
      · intro hz
        have hzM := hM.trans _ hw _ hz
        exact ⟨hzM, (h2 z hzM).1 ((h3 z hzM).1 hz)⟩
      · rintro ⟨hzM, hz⟩; exact (h3 z hzM).2 ((h2 z hzM).2 hz)
    · intro h3 z hz
      rw [h3 z, h2 z hz]; exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  constructor
  · intro h1 g
    induction g using WellFoundedLT.induction with
    | ind g ih =>
      intro hg w hw
      rw [← key g hg (fun d hd => ih d hd (hd.le.trans hg)) w hw]
      refine h1 _ (o_le hM hg hb) ?_ w hw
      rcases hg.eq_or_lt with rfl | hg
      · exact Or.inr rfl
      · exact Or.inl (o_mem.2 hg)
  · intro h1 g' _ hg w hw
    have : ∃ g ≤ b, g' = o g := by
      rcases hg with hg | rfl
      · obtain ⟨g, hhg, rfl⟩ := mem_o.1 hg; clear hg; have hg := hhg; exact ⟨g, hg.le, rfl⟩
      · exact ⟨b, le_rfl, rfl⟩
    obtain ⟨g, hgb, rfl⟩ := this
    rw [key g hgb (fun d hd => h1 d (hd.le.trans hgb)) w hw]
    exact h1 g hgb w hw

lemma q_of {b : Or} (hb : o b ∈ M) (hA : ∀ d < b, ∃ w ∈ M, VS M w d)
    (hB : ∃ h ∈ M, ∀ g ≤ b, ∀ w ∈ M, (ZFSet.pair (o g) w ∈ h ↔ VS M w g)) {w : ZFSet.{0}} (hw : w ∈ M) :
    Vr M w (o b) ↔ VS M w b := by
  constructor
  · rintro ⟨h, _, h1, h2⟩
    exact ((hist_iff hM hb hA).1 h1 b le_rfl w hw).1 h2
  · intro h1
    obtain ⟨h, hh, h2⟩ := hB
    exact ⟨h, hh, (hist_iff hM hb hA).2 h2, (h2 b le_rfl w hw).2 h1⟩

lemma hier (b : Or) : o b ∈ M → (∃ w ∈ M, VS M w b) ∧
    ∃ h ∈ M, ∀ g ≤ b, ∀ w ∈ M, (ZFSet.pair (o g) w ∈ h ↔ VS M w g) := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hb
    have hA : ∀ d < b, ∃ w ∈ M, VS M w d := fun d hd => (ih d hd (o_lt hM hd hb)).1
    have hq : ∀ d < b, ∀ w ∈ M, (Vr M w (o d) ↔ VS M w d) := fun d hd w hw =>
      q_of hM (o_lt hM hd hb) (fun e he => hA e (he.trans hd)) (ih d hd (o_lt hM hd hb)).2 hw
    -- the set of rank b
    have h1 : ∃ w ∈ M, VS M w b := by
      have hD : D M fun v => ∃ u ∈ M, Vr M u (v 1) ∧ ∀ z ∈ M, z ⊆ u → z ∈ v 0 :=
        D.ex ((D.vr hM 0 2).and ((D.sub hM 0 1).imp (D.mem 0 2)).all)
      obtain ⟨c, hc, h2⟩ := collD hM hD (v := fun _ => o b) (fun _ => hb) hb fun x hx => by
        obtain ⟨d, hd, rfl⟩ := mem_o.1 hx
        obtain ⟨u, hu, h3⟩ := hA d hd
        obtain ⟨y, hy, h4⟩ := hM.power u hu
        exact ⟨y, hy, u, hu, (hq d hd u hu).2 h3, h4⟩
      have hD2 : D M fun v => ∃ d ∈ M, d ∈ v 1 ∧ ∃ u ∈ M, Vr M u d ∧ v 0 ⊆ u :=
        D.ex ((D.mem 0 2).and (D.ex ((D.vr hM 0 1).and (D.sub hM 2 0))))
      obtain ⟨w, hw, h3⟩ := sepD hM hD2 (v := fun _ => o b) (fun _ => hb) (hM.union _ hc)
      refine ⟨w, hw, fun z => ?_⟩
      constructor
      · intro hz
        refine ⟨hM.trans _ hw _ hz, ?_⟩
        obtain ⟨_, d', _, hd, u, hu, h4, h5⟩ := (h3 z).1 hz
        obtain ⟨d, hhd, rfl⟩ := mem_o.1 hd; clear hd; have hd := hhd
        refine lt_of_le_of_lt (ZFSet.rank_le_iff.2 fun {y} hy => ?_) hd
        exact (((hq d hd u hu).1 h4 y).1 (h5 hy)).2
      · rintro ⟨hz, h4⟩
        obtain ⟨u, hu, h5⟩ := hA _ h4
        have h6 : z ⊆ u := fun y hy => (h5 y).2 ⟨hM.trans _ hz _ hy, ZFSet.rank_lt_of_mem hy⟩
        refine (h3 z).2 ⟨?_, o z.rank, o_lt hM h4 hb, o_mem.2 h4, u, hu, (hq _ h4 u hu).2 h5, h6⟩
        obtain ⟨y, hy, u', hu', h7, h8⟩ := h2 _ (o_mem.2 h4)
        have h9 : u' = u := vs_uniq ((hq _ h4 u' hu').1 h7) h5
        subst h9
        exact ZFSet.mem_sUnion.2 ⟨y, hy, h8 z hz h6⟩
    refine ⟨h1, ?_⟩
    obtain ⟨wb, hwb, h2⟩ := h1
    obtain ⟨h0, hh0, h3⟩ := graph_mem hM (D.vr hM 0 1) (v := fun _ => o b) (fun _ => hb) hb fun x hx => by
      obtain ⟨d, hd, rfl⟩ := mem_o.1 hx
      obtain ⟨u, hu, h3⟩ := hA d hd
      refine ⟨u, hu, fun z hz => ?_⟩
      refine (hq d hd z hz).trans ⟨fun h => vs_uniq h h3, ?_⟩
      rintro rfl; exact h3
    refine ⟨h0 ∪ {ZFSet.pair (o b) wb}, union_mem hM hh0 (sing_mem hM (pair_mem hM hb hwb)), fun g hg w hw => ?_⟩
    rw [ZFSet.mem_union, ZFSet.mem_singleton, h3]
    constructor
    · rintro (⟨x, hx, y, hy, h4, h5⟩ | h4)
      · obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h5
        have hg' := o_mem.1 hx
        exact (hq g hg' w hw).1 h4
      · obtain ⟨h5, rfl⟩ := ZFSet.pair_injective h4
        rw [o_inj h5]; exact h2
    · intro h4
      rcases hg.eq_or_lt with rfl | hg
      · right; rw [vs_uniq h4 h2]
      · left; exact ⟨o g, o_mem.2 hg, w, hw, (hq g hg w hw).2 h4, rfl⟩

lemma q_iff {b : Or} (hb : o b ∈ M) {w : ZFSet.{0}} (hw : w ∈ M) : Vr M w (o b) ↔ VS M w b :=
  q_of hM hb (fun d hd => (hier hM d (o_lt hM hd hb)).1) (hier hM b hb).2 hw

lemma rank_mem (x : ZFSet.{0}) : x ∈ M → o x.rank ∈ M := by
  induction x using ZFSet.inductionOn with
  | _ x ih =>
    intro hx
    have hD : D M fun v => IsOrd (v 0) ∧ ∃ w ∈ M, Vr M w (v 0) ∧ v 1 ∈ w :=
      (D.isOrd hM 0).and (D.ex ((D.vr hM 0 1).and (D.mem 2 0)))
    obtain ⟨b, hb, h⟩ := collD hM hD (v := fun _ => x) (fun _ => hx) hx fun y hy => by
      have hyM := hM.trans _ hx _ hy
      have h1 := o_succ hM (ih y hy hyM)
      obtain ⟨w, hw, h2⟩ := (hier hM _ h1).1
      exact ⟨_, h1, ⟨_, rfl⟩, w, hw, (q_iff hM h1 hw).2 h2, (h2 y).2 ⟨hyM, lt_add_one _⟩⟩
    obtain ⟨l, hl, h1⟩ := sup_mem hM hb
    refine o_le hM (ZFSet.rank_le_iff.2 fun {y} hy => ?_) hl
    obtain ⟨g, hg, ⟨d, hd⟩, w, hw, h2, h3⟩ := h y hy
    replace hd : g = o d := hd
    subst hd
    exact (((q_iff hM (hM.trans _ hb _ hg) hw).1 h2 y).1 h3).2.trans_le (h1 d hg)

lemma D.rle (i j : ℕ) : D M fun v => (v i).rank ≤ (v j).rank := by
  have h : D M fun v => ∀ g ∈ M, IsOrd g → ∀ w ∈ M, Vr M w g → v j ∈ w → v i ∈ w :=
    ((D.isOrd hM 0).imp ((D.vr hM 0 1).imp ((D.mem (j + 2) 0).imp (D.mem (i + 2) 0))).all).all
  refine h.congr fun v hv => ?_
  constructor
  · intro h1
    have h2 := o_succ hM (rank_mem hM _ (hv j))
    obtain ⟨w, hw, h3⟩ := (hier hM _ h2).1
    have h4 := h1 _ h2 ⟨_, rfl⟩ w hw ((q_iff hM h2 hw).2 h3) ((h3 _).2 ⟨hv j, lt_add_one _⟩)
    exact Order.lt_add_one_iff.1 ((h3 _).1 h4).2
  · rintro h1 g hg ⟨d, rfl⟩ w hw h2 h3
    have h4 := (q_iff hM hg hw).1 h2
    exact (h4 _).2 ⟨hv i, h1.trans_lt ((h4 _).1 h3).2⟩


/-! ### Mostowski collapse inside a model -/

omit hM in
/-- g is a partial collapse of the relation R. -/
def Att (M : Set ZFSet.{0}) (g R : ZFSet.{0}) : Prop :=
  ∀ x ∈ M, ∀ y ∈ M, ZFSet.pair x y ∈ g →
    (∀ z ∈ M, (z ∈ y ↔ ∃ w ∈ M, ZFSet.pair w x ∈ R ∧ ZFSet.pair w z ∈ g)) ∧
    ∀ w ∈ M, ZFSet.pair w x ∈ R → ∃ z ∈ M, ZFSet.pair w z ∈ g

omit hM in
def Val (M : Set ZFSet.{0}) (R x y : ZFSet.{0}) : Prop := ∃ g ∈ M, Att M g R ∧ ZFSet.pair x y ∈ g

lemma D.att (g R : ℕ) : D M fun v => Att M (v g) (v R) :=
  ((D.pm hM 1 0 (g + 2)).imp
    (((D.mem 0 1).iff (D.ex ((D.pm hM 0 3 (R + 4)).and (D.pm hM 0 1 (g + 4))))).all.and
      ((D.pm hM 0 2 (R + 3)).imp (D.ex (D.pm hM 1 0 (g + 4)))).all)).all.all

lemma D.val (R x y : ℕ) : D M fun v => Val M (v R) (v x) (v y) :=
  D.ex ((D.att hM 0 (R + 1)).and (D.pm hM (x + 1) (y + 1) 0))

lemma att_sub {R : ZFSet.{0}} (hR : R ∈ M) (wf : WellFounded fun x y => ZFSet.pair x y ∈ R) (x : ZFSet.{0}) :
    ∀ g ∈ M, ∀ g' ∈ M, ∀ y y', Att M g R → Att M g' R → ZFSet.pair x y ∈ g → ZFSet.pair x y' ∈ g' → y = y' := by
  induction x using wf.induction with
  | _ x ih =>
    have key : ∀ g ∈ M, ∀ g' ∈ M, ∀ y y', Att M g R → Att M g' R → ZFSet.pair x y ∈ g → ZFSet.pair x y' ∈ g' →
        ∀ z, z ∈ y → z ∈ y' := by
      intro g hg g' hg' y y' ha ha' h h' z hz
      have e := of_pair_mem hM (hM.trans _ hg _ h)
      have e' := of_pair_mem hM (hM.trans _ hg' _ h')
      have hzM := hM.trans _ e.2 _ hz
      obtain ⟨w, hw, h1, h2⟩ := ((ha x e.1 y e.2 h).1 z hzM).1 hz
      obtain ⟨z', hz', h3⟩ := (ha' x e'.1 y' e'.2 h').2 w hw h1
      rw [ih w h1 g hg g' hg' z z' ha ha' h2 h3]
      exact ((ha' x e'.1 y' e'.2 h').1 z' hz').2 ⟨w, hw, h1, h3⟩
    intro g hg g' hg' y y' ha ha' h h'
    ext z
    exact ⟨key g hg g' hg' y y' ha ha' h h' z, key g' hg' g hg y' y ha' ha h' h z⟩

lemma val_exists {R A : ZFSet.{0}} (hR : R ∈ M) (hA : A ∈ M) (wf : WellFounded fun x y => ZFSet.pair x y ∈ R)
    (hRA : ∀ x y, ZFSet.pair x y ∈ R → x ∈ A) (x : ZFSet.{0}) : x ∈ M → ∃ y ∈ M, Val M R x y := by
  induction x using wf.induction with
  | _ x ih =>
    intro hx
    have hu := fun x => att_sub hM hR wf x
    -- the predecessors of x
    obtain ⟨P, hP, h1⟩ := sepD hM (P := fun v => ZFSet.pair (v 0) (v 1) ∈ v 2) (D.pm hM 0 1 2) (v := cons x fun _ => R)
      (cons_mem hx fun _ => hR) hA
    replace h1 : ∀ w, w ∈ P ↔ w ∈ A ∧ ZFSet.pair w x ∈ R := h1
    -- a set of partial collapses
    obtain ⟨b, hb, h2⟩ := collD hM (P := fun v => Att M (v 0) (v 2) ∧ ∃ z ∈ M, ZFSet.pair (v 1) z ∈ v 0)
      ((D.att hM 0 2).and (D.ex (D.pm hM 2 0 1))) (v := fun _ => R) (fun _ => hR) hP fun w hw => by
        have hw' := (h1 w).1 hw
        obtain ⟨z, hz, g, hg, h3, h4⟩ := ih w hw'.2 (hM.trans _ hA _ hw'.1)
        exact ⟨g, hg, h3, z, hz, h4⟩
    replace h2 : ∀ w ∈ P, ∃ g ∈ b, Att M g R ∧ ∃ z ∈ M, ZFSet.pair w z ∈ g := h2
    obtain ⟨G, hG, h3⟩ := sepD hM (P := fun v => ∃ g ∈ M, g ∈ v 1 ∧ Att M g (v 2) ∧ v 0 ∈ g)
      (D.ex ((D.mem 0 2).and ((D.att hM 0 3).and (D.mem 1 0)))) (v := cons b fun _ => R)
      (cons_mem hb fun _ => hR) (hM.union _ hb)
    replace h3 : ∀ p, p ∈ G ↔ p ∈ ZFSet.sUnion b ∧ ∃ g ∈ M, g ∈ b ∧ Att M g R ∧ p ∈ g := h3
    have hGi : ∀ p g, g ∈ b → Att M g R → p ∈ g → p ∈ G := fun p g hg ha hp =>
      (h3 p).2 ⟨ZFSet.mem_sUnion.2 ⟨g, hg, hp⟩, g, hM.trans _ hb _ hg, hg, ha, hp⟩
    have hGa : Att M G R := by
      intro u hu' y hy h4
      obtain ⟨_, g, hg, hgb, ha, h5⟩ := (h3 _).1 h4
      obtain ⟨h6, h7⟩ := ha u hu' y hy h5
      refine ⟨fun z hz => ?_, fun w hw h8 => ?_⟩
      · rw [h6 z hz]
        constructor
        · rintro ⟨w, hw, h8, h9⟩; exact ⟨w, hw, h8, hGi _ g hgb ha h9⟩
        · rintro ⟨w, hw, h8, h9⟩
          obtain ⟨_, g', hg', _, ha', h10⟩ := (h3 _).1 h9
          obtain ⟨z', _, h11⟩ := h7 w hw h8
          rw [hu w g' hg' g hg z z' ha' ha h10 h11]
          exact ⟨w, hw, h8, h11⟩
      · obtain ⟨z, hz, h9⟩ := h7 w hw h8
        exact ⟨z, hz, hGi _ g hgb ha h9⟩
    have hGP : ∀ w, ZFSet.pair w x ∈ R → ∃ z ∈ M, ZFSet.pair w z ∈ G := by
      intro w hw
      obtain ⟨g, hg, ha, z, hz, h4⟩ := h2 w ((h1 w).2 ⟨hRA _ _ hw, hw⟩)
      exact ⟨z, hz, hGi _ g hg ha h4⟩
    by_cases hdom : ∃ y ∈ M, ZFSet.pair x y ∈ G
    · obtain ⟨y, hy, h4⟩ := hdom
      exact ⟨y, hy, G, hG, hGa, h4⟩
    push Not at hdom
    obtain ⟨y, hy, h4⟩ := image_mem hM (D.val hM 2 1 0) (v := fun _ => R) (fun _ => hR) hP fun w hw => by
      have hw' := (h1 w).1 hw
      obtain ⟨z, hz, h5⟩ := ih w hw'.2 (hM.trans _ hA _ hw'.1)
      refine ⟨z, hz, fun z' _ => ⟨?_, ?_⟩⟩
      · rintro ⟨g', hg', ha', h6⟩
        obtain ⟨g, hg, ha, h7⟩ := h5
        exact hu w g' hg' g hg _ _ ha' ha h6 h7
      · rintro rfl; exact h5
    replace h4 : ∀ z, z ∈ y ↔ z ∈ M ∧ ∃ w ∈ P, Val M R w z := h4
    have hirr : ∀ u, ¬ ZFSet.pair u u ∈ R := fun u h => (wf.irrefl.irrefl u) h
    refine ⟨y, hy, G ∪ {ZFSet.pair x y}, union_mem hM hG (sing_mem hM (pair_mem hM hx hy)), ?_,
      ZFSet.mem_union.2 (Or.inr (ZFSet.mem_singleton.2 rfl))⟩
    have hUi : ∀ w z, ZFSet.pair w z ∈ G ∪ {ZFSet.pair x y} ↔ ZFSet.pair w z ∈ G ∨ (w = x ∧ z = y) := by
      intro w z
      rw [ZFSet.mem_union, ZFSet.mem_singleton]
      refine or_congr_right ⟨fun h => ZFSet.pair_injective h, ?_⟩
      rintro ⟨rfl, rfl⟩; rfl
    intro u hu' y' hy' h5
    rcases (hUi _ _).1 h5 with h5 | ⟨rfl, rfl⟩
    · obtain ⟨h6, h7⟩ := hGa u hu' y' hy' h5
      refine ⟨fun z hz => ?_, fun w hw h8 => ?_⟩
      · rw [h6 z hz]
        refine exists_congr fun w => and_congr_right fun hw => and_congr_right fun h8 => ?_
        rw [hUi]
        constructor
        · exact Or.inl
        · rintro (h | ⟨rfl, _⟩)
          · exact h
          · obtain ⟨z', hz', h9⟩ := h7 w hw h8
            exact absurd h9 (hdom z' hz')
      · obtain ⟨z, hz, h9⟩ := h7 w hw h8
        exact ⟨z, hz, (hUi _ _).2 (Or.inl h9)⟩
    · refine ⟨fun z hz => ?_, fun w hw h8 => ?_⟩
      · rw [h4]
        constructor
        · rintro ⟨_, w, hw, g, hg, ha, h8⟩
          have hw' := (h1 w).1 hw
          obtain ⟨z', hz', h9⟩ := hGP w hw'.2
          rw [hu w g hg G hG z z' ha hGa h8 h9]
          exact ⟨w, hM.trans _ hA _ hw'.1, hw'.2, (hUi _ _).2 (Or.inl h9)⟩
        · rintro ⟨w, hw, h8, h9⟩
          rcases (hUi _ _).1 h9 with h9 | ⟨rfl, _⟩
          · exact ⟨hz, w, (h1 w).2 ⟨hRA _ _ h8, h8⟩, G, hG, hGa, h9⟩
          · exact absurd h8 (hirr _)
      · obtain ⟨z, hz, h9⟩ := hGP w h8
        exact ⟨z, hz, (hUi _ _).2 (Or.inl h9)⟩

/-- The collapse of a well-founded relation in M, with its graph. -/
lemma collapse {R A : ZFSet.{0}} (hR : R ∈ M) (hA : A ∈ M) (wf : WellFounded fun x y => ZFSet.pair x y ∈ R)
    (hRA : ∀ x y, ZFSet.pair x y ∈ R → x ∈ A) :
    ∃ c : ZFSet.{0} → ZFSet.{0}, ∃ g ∈ M, (∀ x ∈ A, c x ∈ M) ∧
      (∀ x ∈ A, ∀ z, z ∈ c x ↔ ∃ w, ZFSet.pair w x ∈ R ∧ z = c w) ∧
      ∀ p, p ∈ g ↔ ∃ x ∈ A, p = ZFSet.pair x (c x) := by
  have hu := fun x => att_sub hM hR wf x
  choose! c hc1 hc2 using val_exists hM hR hA wf hRA
  have hc3 : ∀ x ∈ M, ∀ y, Val M R x y → y = c x := by
    rintro x hx y ⟨g, hg, ha, h⟩
    obtain ⟨g', hg', ha', h'⟩ := hc2 x hx
    exact hu x g hg g' hg' _ _ ha ha' h h'
  obtain ⟨g, hg, h1⟩ := graph_mem hM (D.val hM 2 1 0) (v := fun _ => R) (fun _ => hR) hA fun x hx => by
    have hxM := hM.trans _ hA _ hx
    refine ⟨c x, hc1 x hxM, fun z _ => ⟨fun h => hc3 x hxM z h, ?_⟩⟩
    rintro rfl; exact hc2 x hxM
  replace h1 : ∀ p, p ∈ g ↔ ∃ x ∈ A, ∃ y ∈ M, Val M R x y ∧ p = ZFSet.pair x y := h1
  refine ⟨c, g, hg, fun x hx => hc1 x (hM.trans _ hA _ hx), ?_, ?_⟩
  · intro x hx z
    have hxM := hM.trans _ hA _ hx
    obtain ⟨g', hg', ha, h2⟩ := hc2 x hxM
    obtain ⟨h3, h4⟩ := ha x hxM _ (hc1 x hxM) h2
    constructor
    · intro hz
      obtain ⟨w, hw, h5, h6⟩ := (h3 z (hM.trans _ (hc1 x hxM) _ hz)).1 hz
      exact ⟨w, h5, hc3 w hw z ⟨g', hg', ha, h6⟩⟩
    · rintro ⟨w, h5, rfl⟩
      have hw := hM.trans _ hA _ (hRA _ _ h5)
      obtain ⟨z, hz, h6⟩ := h4 w hw h5
      rw [← hc3 w hw z ⟨g', hg', ha, h6⟩]
      exact (h3 z hz).2 ⟨w, hw, h5, h6⟩
  · intro p
    rw [h1]
    refine exists_congr fun x => and_congr_right fun hx => ?_
    have hxM := hM.trans _ hA _ hx
    constructor
    · rintro ⟨y, _, h2, rfl⟩; rw [hc3 x hxM y h2]
    · rintro rfl; exact ⟨_, hc1 x hxM, hc2 x hxM, rfl⟩

omit hM in
lemma ord_of {x : ZFSet.{0}} (h : ∀ y ∈ x, IsOrd y ∧ y ⊆ x) : IsOrd x := by
  have h1 : x.IsOrdinal := by
    refine ⟨fun y hy => (h y hy).2, fun {u z y} hu hz hy => ?_⟩
    obtain ⟨⟨b, hb⟩, _⟩ := h y hy
    replace hb : y = o b := hb
    subst hb
    obtain ⟨c, hc, rfl⟩ := mem_o.1 hz
    exact o_sub hc.le hu
  exact ⟨x.rank, h1.toZFSet_rank_eq.symm⟩

/-- A one-to-one function in M from the pairs of members of an ordinal k to ordinals. -/
lemma pairing {k : Or} (hk : o k ∈ M) : ∃ c : ZFSet.{0} → ZFSet.{0}, ∃ g ∈ M,
    (∀ b ∈ o k, ∀ d ∈ o k, IsOrd (c (ZFSet.pair b d))) ∧
    (∀ b ∈ o k, ∀ d ∈ o k, ∀ b' ∈ o k, ∀ d' ∈ o k, c (ZFSet.pair b d) = c (ZFSet.pair b' d') → b = b' ∧ d = d') ∧
    ∀ p, p ∈ g ↔ ∃ b ∈ o k, ∃ d ∈ o k, p = ZFSet.pair (ZFSet.pair b d) (c (ZFSet.pair b d)) := by
  obtain ⟨A', hA', h1⟩ := prod_mem hM hk hk
  obtain ⟨A, hA, h2⟩ := sepD hM (P := fun v => ∃ b ∈ M, ∃ d ∈ M, b ∈ v 1 ∧ d ∈ v 1 ∧ v 0 = ZFSet.pair b d)
    (D.ex (D.ex ((D.mem 1 3).and ((D.mem 0 3).and (D.pair hM 1 0 2))))) (v := fun _ => o k) (fun _ => hk) hA'
  replace h2 : ∀ p, p ∈ A ↔ p ∈ A' ∧ ∃ b ∈ M, ∃ d ∈ M, b ∈ o k ∧ d ∈ o k ∧ p = ZFSet.pair b d := h2
  have hAi : ∀ p, p ∈ A ↔ ∃ b ∈ o k, ∃ d ∈ o k, p = ZFSet.pair b d := by
    intro p
    rw [h2]
    constructor
    · rintro ⟨_, b, _, d, _, hb, hd, h⟩; exact ⟨b, hb, d, hd, h⟩
    · rintro ⟨b, hb, d, hd, rfl⟩
      exact ⟨h1 b hb d hd, b, hM.trans _ hk _ hb, d, hM.trans _ hk _ hd, hb, hd, rfl⟩
  -- the lexicographic order; variables: q, p
  obtain ⟨R, hR, h3⟩ := rel_mem hM (P := fun v => ∃ b ∈ M, ∃ d ∈ M, ∃ b' ∈ M, ∃ d' ∈ M, v 1 = ZFSet.pair b d ∧
      v 0 = ZFSet.pair b' d' ∧ (b ∈ b' ∨ (b = b' ∧ d ∈ d')))
    (D.ex (D.ex (D.ex (D.ex ((D.pair hM 3 2 5).and ((D.pair hM 1 0 4).and
      ((D.mem 3 1).or ((D.eq 3 1).and (D.mem 2 0))))))))) (v := fun _ => o k) (fun _ => hk) hA hA
  replace h3 : ∀ p q, ZFSet.pair p q ∈ R ↔ p ∈ A ∧ q ∈ A ∧ ∃ b ∈ M, ∃ d ∈ M, ∃ b' ∈ M, ∃ d' ∈ M, p = ZFSet.pair b d ∧
      q = ZFSet.pair b' d' ∧ (b ∈ b' ∨ (b = b' ∧ d ∈ d')) := h3
  have hRi : ∀ b d b' d', ZFSet.pair (ZFSet.pair b d) (ZFSet.pair b' d') ∈ R ↔ ZFSet.pair b d ∈ A ∧ ZFSet.pair b' d' ∈ A ∧
      (b ∈ b' ∨ (b = b' ∧ d ∈ d')) := by
    intro b d b' d'
    rw [h3]
    refine and_congr_right fun h4 => and_congr_right fun h5 => ?_
    constructor
    · rintro ⟨b1, _, d1, _, b2, _, d2, _, h6, h7, h8⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h6
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h7
      exact h8
    · intro h8
      have e1 := of_pair_mem hM (hM.trans _ hA _ h4)
      have e2 := of_pair_mem hM (hM.trans _ hA _ h5)
      exact ⟨b, e1.1, d, e1.2, b', e2.1, d', e2.2, rfl, rfl, h8⟩
  have wf : WellFounded fun x y => ZFSet.pair x y ∈ R := by
    let m : ZFSet.{0} → ZFSet.{0} × ZFSet.{0} := fun p => Classical.epsilon fun x => p = ZFSet.pair x.1 x.2
    have hm : ∀ b d, m (ZFSet.pair b d) = (b, d) := by
      intro b d
      have h4 : ZFSet.pair b d = ZFSet.pair (m (ZFSet.pair b d)).1 (m (ZFSet.pair b d)).2 :=
        Classical.epsilon_spec (p := fun x : ZFSet.{0} × ZFSet.{0} => ZFSet.pair b d = ZFSet.pair x.1 x.2) ⟨(b, d), rfl⟩
      obtain ⟨h5, h6⟩ := ZFSet.pair_injective h4
      exact Prod.ext h5.symm h6.symm
    have hw : WellFounded (Prod.Lex (fun x y : ZFSet.{0} => x ∈ y) (fun x y : ZFSet.{0} => x ∈ y)) :=
      ZFSet.mem_wf.prod_lex ZFSet.mem_wf
    refine Subrelation.wf (r := InvImage (Prod.Lex (fun x y : ZFSet.{0} => x ∈ y) (fun x y : ZFSet.{0} => x ∈ y)) m) ?_
      (InvImage.wf m hw)
    intro p q h4
    obtain ⟨_, _, b, _, d, _, b', _, d', _, rfl, rfl, h5⟩ := (h3 _ _).1 h4
    show Prod.Lex _ _ (m _) (m _)
    rw [hm, hm]
    rcases h5 with h5 | ⟨rfl, h5⟩
    · exact Prod.Lex.left _ _ h5
    · exact Prod.Lex.right _ h5
  obtain ⟨c, g, hg, _, hc, hgi⟩ := collapse hM hR hA wf fun x y h => ((h3 _ _).1 h).1
  have htr : ∀ {p q r}, ZFSet.pair p q ∈ R → ZFSet.pair q r ∈ R → ZFSet.pair p r ∈ R := by
    intro p q r h4 h5
    obtain ⟨hp, hq, b, _, d, _, b', _, d', _, rfl, rfl, h6⟩ := (h3 _ _).1 h4
    obtain ⟨_, hr, _, _, _, _, b2, _, d2, _, _, rfl, _⟩ := (h3 _ _).1 h5
    have h7 := ((hRi _ _ _ _).1 h5).2.2
    refine (hRi _ _ _ _).2 ⟨hp, hr, ?_⟩
    obtain ⟨x2, hx2, y2, hy2, h8⟩ := (hAi _).1 hr
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h8
    obtain ⟨e, _, rfl⟩ := mem_o.1 hx2
    obtain ⟨f, _, rfl⟩ := mem_o.1 hy2
    rcases h6 with h6 | ⟨rfl, h6⟩ <;> rcases h7 with h7 | ⟨rfl, h7⟩
    · obtain ⟨e', he', rfl⟩ := mem_o.1 h7
      exact Or.inl (o_sub he'.le h6)
    · exact Or.inl h6
    · exact Or.inl h7
    · obtain ⟨f', hf', rfl⟩ := mem_o.1 h7
      exact Or.inr ⟨rfl, o_sub hf'.le h6⟩
  have hord : ∀ p, p ∈ A → IsOrd (c p) := by
    intro p
    induction p using wf.induction with
    | _ p ih =>
      intro hp
      refine ord_of fun z hz => ?_
      obtain ⟨w, hw, rfl⟩ := (hc p hp z).1 hz
      have hwA := ((h3 _ _).1 hw).1
      refine ⟨ih w hw hwA, fun u hu => ?_⟩
      obtain ⟨w', hw', rfl⟩ := (hc w hwA u).1 hu
      exact (hc p hp _).2 ⟨w', htr hw' hw, rfl⟩
  refine ⟨c, g, hg, fun b hb d hd => hord _ ((hAi _).2 ⟨b, hb, d, hd, rfl⟩), ?_, fun p => ?_⟩
  · intro b hb d hd b' hb' d' hd' h4
    have h5 := (hAi _).2 ⟨b, hb, d, hd, rfl⟩
    have h6 := (hAi _).2 ⟨b', hb', d', hd', rfl⟩
    have hlt : ∀ p q, q ∈ A → ZFSet.pair p q ∈ R → c p ≠ c q := by
      intro p q hq h7 h8
      have h9 := (hc q hq (c p)).2 ⟨p, h7, rfl⟩
      rw [h8] at h9; exact ZFSet.mem_irrefl _ h9
    obtain ⟨x, _, rfl⟩ := mem_o.1 hb
    obtain ⟨y, _, rfl⟩ := mem_o.1 hd
    obtain ⟨x', _, rfl⟩ := mem_o.1 hb'
    obtain ⟨y', _, rfl⟩ := mem_o.1 hd'
    rcases lt_trichotomy x x' with h7 | rfl | h7
    · exact absurd h4 (hlt _ _ h6 ((hRi _ _ _ _).2 ⟨h5, h6, Or.inl (o_mem.2 h7)⟩))
    · rcases lt_trichotomy y y' with h8 | rfl | h8
      · exact absurd h4 (hlt _ _ h6 ((hRi _ _ _ _).2 ⟨h5, h6, Or.inr ⟨rfl, o_mem.2 h8⟩⟩))
      · exact ⟨rfl, rfl⟩
      · exact absurd h4.symm (hlt _ _ h5 ((hRi _ _ _ _).2 ⟨h6, h5, Or.inr ⟨rfl, o_mem.2 h8⟩⟩))
    · exact absurd h4.symm (hlt _ _ h5 ((hRi _ _ _ _).2 ⟨h6, h5, Or.inl (o_mem.2 h7)⟩))
  · rw [hgi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨b, hb, d, hd, rfl⟩ := (hAi _).1 hx
      exact ⟨b, hb, d, hd, rfl⟩
    · rintro ⟨b, hb, d, hd, rfl⟩
      exact ⟨_, (hAi _).2 ⟨b, hb, d, hd, rfl⟩, rfl⟩

/-- Under choice each set is determined by a set of ordinals. -/
theorem all_mem {K : Set ZFSet.{0}} (hK : InnerZF K) (hKM : K ⊆ M) (hC : Choice M)
    (hO : ∀ x ∈ M, (∀ y ∈ x, IsOrd y) → x ∈ K) {x : ZFSet.{0}} (hx : x ∈ M) : x ∈ K := by
  obtain ⟨w, hw, h1⟩ := (hier hM _ (o_succ hM (rank_mem hM x hx))).1
  have hxw : x ∈ w := (h1 x).2 ⟨hx, lt_add_one _⟩
  have hwt : ∀ y ∈ w, ∀ z ∈ y, z ∈ w := fun y hy z hz =>
    (h1 z).2 ⟨hM.trans _ (hM.trans _ hw _ hy) _ hz, (ZFSet.rank_lt_of_mem hz).trans ((h1 y).1 hy).2⟩
  obtain ⟨k', hk', ⟨k, hkk⟩, h, hh, h2, h3, h4⟩ := hC w hw
  replace hkk : k' = o k := hkk
  subst hkk
  have hkK : o k ∈ K := hO _ hk' fun y hy => by
    obtain ⟨a, _, rfl⟩ := mem_o.1 hy; exact ⟨a, rfl⟩
  obtain ⟨c, g, hg, hc1, hc2, hc3⟩ := pairing hK hkK
  have hgM := hKM hg
  -- the set of ordinals that codes the membership relation of w; variables: s, g, h, w, k
  have hD : D M fun v => ∃ p ∈ M, ∃ b ∈ M, ∃ d ∈ M, ∃ u ∈ M, ∃ y ∈ M, ZFSet.pair p (v 0) ∈ v 1 ∧ p = ZFSet.pair b d ∧
      ZFSet.pair u b ∈ v 2 ∧ ZFSet.pair y d ∈ v 2 ∧ u ∈ y ∧ u ∈ v 3 ∧ y ∈ v 3 :=
    D.ex (D.ex (D.ex (D.ex (D.ex ((D.pm hM 4 5 6).and ((D.pair hM 3 2 4).and ((D.pm hM 1 3 7).and
      ((D.pm hM 0 2 7).and ((D.mem 1 0).and ((D.mem 1 8).and (D.mem 0 8)))))))))))
  obtain ⟨S, hS, h5⟩ := sepD hM hD (v := cons g (cons h fun _ => w)) (cons_mem hgM (cons_mem hh fun _ => hw))
    (hM.union _ (hM.union _ hgM))
  replace h5 : ∀ s, s ∈ S ↔ s ∈ ZFSet.sUnion (ZFSet.sUnion g) ∧ ∃ p ∈ M, ∃ b ∈ M, ∃ d ∈ M, ∃ u ∈ M, ∃ y ∈ M,
      ZFSet.pair p s ∈ g ∧ p = ZFSet.pair b d ∧ ZFSet.pair u b ∈ h ∧ ZFSet.pair y d ∈ h ∧ u ∈ y ∧ u ∈ w ∧ y ∈ w := h5
  have hgi : ∀ p s, ZFSet.pair p s ∈ g ↔ ∃ b ∈ o k, ∃ d ∈ o k, p = ZFSet.pair b d ∧ s = c (ZFSet.pair b d) := by
    intro p s
    rw [hc3]
    refine exists_congr fun b => and_congr_right fun _ => exists_congr fun d => and_congr_right fun _ => ?_
    constructor
    · intro h; exact ZFSet.pair_injective h
    · rintro ⟨rfl, rfl⟩; rfl
  have hSK : S ∈ K := hO S hS fun s hs => by
    obtain ⟨_, p, _, _, _, _, _, _, _, _, _, h6, _⟩ := (h5 s).1 hs
    obtain ⟨b, hb, d, hd, _, rfl⟩ := (hgi _ _).1 h6
    exact hc1 b hb d hd
  -- the relation on k is recovered in K; variables: d, b, S, g
  obtain ⟨R, hR, h6⟩ := rel_mem hK (P := fun v => ∃ p ∈ K, ∃ s ∈ K, p = ZFSet.pair (v 1) (v 0) ∧ s ∈ v 2 ∧ ZFSet.pair p s ∈ v 3)
    (D.ex (D.ex ((D.pair hK 3 2 1).and ((D.mem 0 4).and (D.pm hK 1 0 5))))) (v := cons S fun _ => g)
    (cons_mem hSK fun _ => hg) hkK hkK
  replace h6 : ∀ b d, ZFSet.pair b d ∈ R ↔ b ∈ o k ∧ d ∈ o k ∧ ∃ p ∈ K, ∃ s ∈ K, p = ZFSet.pair b d ∧ s ∈ S ∧
      ZFSet.pair p s ∈ g := h6
  have h7 : ∀ b d, ZFSet.pair b d ∈ R ↔ b ∈ o k ∧ d ∈ o k ∧ ∃ u y, ZFSet.pair u b ∈ h ∧ ZFSet.pair y d ∈ h ∧ u ∈ y ∧
      u ∈ w ∧ y ∈ w := by
    intro b d
    rw [h6]
    refine and_congr_right fun hb => and_congr_right fun hd => ?_
    constructor
    · rintro ⟨p, _, s, _, rfl, h8, h9⟩
      obtain ⟨_, p', _, b', _, d', _, u, _, y, _, h10, rfl, h11, h12, h13, h14, h15⟩ := (h5 s).1 h8
      obtain ⟨b1, hb1, d1, hd1, h16, h17⟩ := (hgi _ _).1 h10
      obtain ⟨b2, hb2, d2, hd2, h18, h19⟩ := (hgi _ _).1 h9
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h16
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h18
      obtain ⟨rfl, rfl⟩ := hc2 _ hb1 _ hd1 _ hb2 _ hd2 (h17.symm.trans h19)
      exact ⟨u, y, h11, h12, h13, h14, h15⟩
    · rintro ⟨u, y, h8, h9, h10, h11, h12⟩
      have h13 : ZFSet.pair (ZFSet.pair b d) (c (ZFSet.pair b d)) ∈ g := (hgi _ _).2 ⟨b, hb, d, hd, rfl, rfl⟩
      have e1 := of_pair_mem hK (hK.trans _ hg _ h13)
      have e2 := of_pair_mem hM (hM.trans _ hh _ h8)
      have e3 := of_pair_mem hM (hM.trans _ hh _ h9)
      refine ⟨_, e1.1, _, e1.2, rfl, (h5 _).2 ⟨?_, _, hKM e1.1, b, e2.2, d, e3.2, u, e2.1, y, e3.1, h13, rfl, h8, h9, h10, h11,
        h12⟩, h13⟩
      refine ZFSet.mem_sUnion.2 ⟨{ZFSet.pair b d, c (ZFSet.pair b d)}, ZFSet.mem_sUnion.2 ⟨_, h13, ?_⟩, ?_⟩
      · rw [ZFSet.pair]; simp
      · simp
  have wf : WellFounded fun x y => ZFSet.pair x y ∈ R := by
    let m : ZFSet.{0} → ZFSet.{0} := fun b => Classical.epsilon fun u => ZFSet.pair u b ∈ h
    have hm : ∀ u b, ZFSet.pair u b ∈ h → m b = u := by
      intro u b h8
      have h9 : ZFSet.pair (m b) b ∈ h := Classical.epsilon_spec (p := fun u => ZFSet.pair u b ∈ h) ⟨u, h8⟩
      exact (h4 _ _ _ _ h9 h8).2 rfl
    refine Subrelation.wf (r := InvImage (fun x y : ZFSet.{0} => x ∈ y) m) ?_ (InvImage.wf m ZFSet.mem_wf)
    intro b d h8
    obtain ⟨_, _, u, y, h9, h10, h11, _⟩ := (h7 _ _).1 h8
    show m b ∈ m d
    rw [hm u b h9, hm y d h10]; exact h11
  obtain ⟨e, _, _, he1, he2, _⟩ := collapse hK hR hkK wf fun b d h8 => ((h7 _ _).1 h8).1
  have key : ∀ y, y ∈ w → ∀ d ∈ o k, ZFSet.pair y d ∈ h → e d = y := by
    intro y
    induction y using ZFSet.inductionOn with
    | _ y ih =>
      intro hy d hd h8
      ext z
      rw [he2 d hd]
      constructor
      · rintro ⟨b, h9, rfl⟩
        obtain ⟨hb, _, u, y', h10, h11, h12, h13, _⟩ := (h7 _ _).1 h9
        obtain rfl : y' = y := (h4 _ _ _ _ h11 h8).2 rfl
        rw [ih u h12 h13 b hb h10]; exact h12
      · intro hz
        have hzw := hwt y hy z hz
        obtain ⟨b, hb, h9⟩ := h2 z hzw
        exact ⟨b, (h7 _ _).2 ⟨hb, hd, z, y, h9, h8, hz, hzw, hy⟩, (ih z hz hzw b hb h9).symm⟩
  obtain ⟨d, hd, h8⟩ := h2 x hxw
  rw [← key x hxw d hd h8]
  exact he1 d hd

/-- Undefinability of truth. -/
theorem tarski : ¬ SatDef M M := by
  rintro ⟨c, hc, q, a, ha, h⟩
  -- the formula which says that x is a pair (n, a) such that the formula coded by n does not hold at x
  have hq : D M fun v => Sat M q v := ⟨q, fun _ _ => Iff.rfl⟩
  obtain ⟨d, hd⟩ : D M fun v => ∃ n ∈ M, ∃ b ∈ M, v 0 = ZFSet.pair n b ∧ ¬ Sat M q (cons n (cons (v 0) fun _ => b)) := by
    have hS : D M fun v => Sat M q (cons (v 1) (cons (v 2) fun _ => v 0)) := by
      refine (hq.ren fun n => match n with | 0 => 1 | 1 => 2 | n + 2 => 0).congr fun w _ => ?_
      have : (fun n => w (match n with | 0 => 1 | 1 => 2 | n + 2 => 0)) = cons (w 1) (cons (w 2) fun _ => w 0) := by
        funext n; rcases n with _ | _ | n <;> rfl
      rw [this]
    exact D.ex (D.ex ((D.pair hM 1 0 2).and hS.neg))
  have hx := pair_mem hM (hc d) ha
  have h1 := h d _ hx
  rw [hd _ fun _ => hx] at h1
  have h2 : (∃ n ∈ M, ∃ b ∈ M, ZFSet.pair (c d) a = ZFSet.pair n b ∧
      ¬ Sat M q (cons n (cons (ZFSet.pair (c d) a) fun _ => b))) ↔
      ¬ Sat M q (cons (c d) (cons (ZFSet.pair (c d) a) fun _ => a)) := by
    constructor
    · rintro ⟨n, _, b, _, h2, h3⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective h2
      exact h3
    · intro h3; exact ⟨_, hc d, a, ha, rfl, h3⟩
  exact iff_not_self (h1.trans h2)

end Tools

theorem main :
    ∀ M K : Set ZFSet.{0}, InnerZF M → InnerZF K → K ⊆ M →
      (SatDef M K → K ≠ M) ∧
      ((∀ x ∈ M, (∀ y ∈ x, IsOrd y) → x ∈ K) →
        (Choice M → K = M) ∧ (SatDef M K → ¬ Choice M)) := by
  intro M K hM hK hKM
  have h1 : SatDef M K → K ≠ M := by
    rintro h rfl; exact tarski hM h
  refine ⟨h1, fun hO => ?_⟩
  have h2 : Choice M → K = M := fun hC => subset_antisymm hKM fun x hx => all_mem hM hK hKM hC hO hx
  exact ⟨h2, fun h hC => h1 h (h2 hC)⟩

end OMA.P_mo_468417

theorem OMA.solution : type_of% @OMA.S_mo_468417.main := by
  exact OMA.P_mo_468417.main
