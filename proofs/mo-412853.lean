import OMAStatements.S_mo_412853

namespace OMA.P_mo_412853

open OMA.S_mo_412853 Set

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
  exact ⟨OMA.P_mo_412853.ren p s, fun v hv => (sat_ren p s v).trans (hp _ fun n => hv _)⟩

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

/-! ### Equinumerosity -/

def EqM (M : Set ZFSet.{0}) (f a b : ZFSet.{0}) : Prop :=
  (∀ x ∈ M, x ∈ a → ∃ y ∈ M, y ∈ b ∧ ZFSet.pair x y ∈ f) ∧ (∀ y ∈ M, y ∈ b → ∃ x ∈ M, x ∈ a ∧ ZFSet.pair x y ∈ f) ∧
    ∀ x ∈ M, ∀ y ∈ M, ∀ x' ∈ M, ∀ y' ∈ M, ZFSet.pair x y ∈ f → ZFSet.pair x' y' ∈ f → (x = x' ↔ y = y')

lemma D.eqM (f a b : ℕ) : D M fun v => EqM M (v f) (v a) (v b) :=
  ((D.mem 0 (a + 1)).imp (D.ex ((D.mem 0 (b + 2)).and (D.pm hM 1 0 (f + 2))))).all.and
    (((D.mem 0 (b + 1)).imp (D.ex ((D.mem 0 (a + 2)).and (D.pm hM 0 1 (f + 2))))).all.and
      ((D.pm hM 3 2 (f + 4)).imp ((D.pm hM 1 0 (f + 4)).imp ((D.eq 3 1).iff (D.eq 2 0)))).all.all.all.all)

lemma eqv_iff {a b : ZFSet.{0}} (ha : a ∈ M) (hb : b ∈ M) : (∃ f ∈ M, EqM M f a b) ↔ Eqv M a b := by
  refine exists_congr fun f => and_congr_right fun hf => ?_
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x hx => ?_, fun y hy => ?_, fun x y x' y' h h' => ?_⟩
    · obtain ⟨y, _, hy, h⟩ := h1 x (hM.trans _ ha _ hx) hx; exact ⟨y, hy, h⟩
    · obtain ⟨x, _, hx, h⟩ := h2 y (hM.trans _ hb _ hy) hy; exact ⟨x, hx, h⟩
    · have e1 := of_pair_mem hM (hM.trans _ hf _ h)
      have e2 := of_pair_mem hM (hM.trans _ hf _ h')
      exact h3 x e1.1 y e1.2 x' e2.1 y' e2.2 h h'
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x _ hx => ?_, fun y _ hy => ?_, fun x _ y _ x' _ y' _ h h' => h3 x y x' y' h h'⟩
    · obtain ⟨y, hy, h⟩ := h1 x hx; exact ⟨y, hM.trans _ hb _ hy, hy, h⟩
    · obtain ⟨x, hx, h⟩ := h2 y hy; exact ⟨x, hM.trans _ ha _ hx, hx, h⟩

lemma D.eqv (i j : ℕ) : D M fun v => Eqv M (v i) (v j) :=
  (D.ex (D.eqM hM 0 (i + 1) (j + 1))).congr fun _ hv => eqv_iff hM (hv i) (hv j)

lemma eqv_refl {a : ZFSet.{0}} (ha : a ∈ M) : Eqv M a a := by
  obtain ⟨f, hf, h⟩ := rel_mem hM (D.eq 1 0) (v := fun _ => a) (fun _ => ha) ha ha
  refine ⟨f, hf, fun x hx => ⟨x, hx, (h _ _).2 ⟨hx, hx, rfl⟩⟩, fun x hx => ⟨x, hx, (h _ _).2 ⟨hx, hx, rfl⟩⟩, ?_⟩
  intro x y x' y' h1 h2
  have e1 : x = y := ((h _ _).1 h1).2.2
  have e2 : x' = y' := ((h _ _).1 h2).2.2
  rw [e1, e2]

lemma eqv_symm {a b : ZFSet.{0}} (ha : a ∈ M) (hb : b ∈ M) (h : Eqv M a b) : Eqv M b a := by
  obtain ⟨g, hg, h1, h2, h3⟩ := h
  obtain ⟨f, hf, h⟩ := rel_mem hM (D.pm hM 0 1 2) (v := fun _ => g) (fun _ => hg) hb ha
  refine ⟨f, hf, fun x hx => ?_, fun y hy => ?_, fun x y x' y' h4 h5 => ?_⟩
  · obtain ⟨y, hy, h4⟩ := h2 x hx; exact ⟨y, hy, (h _ _).2 ⟨hx, hy, h4⟩⟩
  · obtain ⟨x, hx, h4⟩ := h1 y hy; exact ⟨x, hx, (h _ _).2 ⟨hx, hy, h4⟩⟩
  · exact (h3 y x y' x' ((h _ _).1 h4).2.2 ((h _ _).1 h5).2.2).symm

lemma eqv_trans {a b c : ZFSet.{0}} (ha : a ∈ M) (hb : b ∈ M) (hc : c ∈ M) (h : Eqv M a b) (h' : Eqv M b c) :
    Eqv M a c := by
  obtain ⟨g, hg, h1, h2, h3⟩ := h
  obtain ⟨g', hg', h1', h2', h3'⟩ := h'
  obtain ⟨f, hf, h⟩ := rel_mem hM (P := fun v => ∃ u ∈ M, u ∈ v 3 ∧ ZFSet.pair (v 1) u ∈ v 2 ∧ ZFSet.pair u (v 0) ∈ v 4)
    (D.ex ((D.mem 0 4).and ((D.pm hM 2 0 3).and (D.pm hM 0 1 5)))) (v := cons g (cons b fun _ => g'))
    (cons_mem hg (cons_mem hb fun _ => hg')) ha hc
  refine ⟨f, hf, fun x hx => ?_, fun z hz => ?_, fun x z x' z' h4 h5 => ?_⟩
  · obtain ⟨y, hy, h4⟩ := h1 x hx
    obtain ⟨z, hz, h5⟩ := h1' y hy
    exact ⟨z, hz, (h _ _).2 ⟨hx, hz, y, hM.trans _ hb _ hy, hy, h4, h5⟩⟩
  · obtain ⟨y, hy, h5⟩ := h2' z hz
    obtain ⟨x, hx, h4⟩ := h2 y hy
    exact ⟨x, hx, (h _ _).2 ⟨hx, hz, y, hM.trans _ hb _ hy, hy, h4, h5⟩⟩
  · obtain ⟨_, _, y, _, _, h6, h7⟩ := (h _ _).1 h4
    obtain ⟨_, _, y', _, _, h6', h7'⟩ := (h _ _).1 h5
    exact (h3 _ _ _ _ h6 h6').trans (h3' _ _ _ _ h7 h7')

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

/-! ### Cardinals -/

omit hM in
def Sc (M : Set ZFSet.{0}) (c a : ZFSet.{0}) : Prop :=
  ∀ z ∈ M, (z ∈ c ↔ Eqv M z a ∧ ∀ y ∈ M, Eqv M y a → z.rank ≤ y.rank)

lemma D.sc (c a : ℕ) : D M fun v => Sc M (v c) (v a) :=
  ((D.mem 0 (c + 1)).iff ((D.eqv hM 0 (a + 1)).and ((D.eqv hM 0 (a + 2)).imp (D.rle hM 1 0)).all)).all

lemma isCard_iff {c : ZFSet.{0}} (hc : c ∈ M) : IsCard M c ↔ ∃ a ∈ M, Sc M c a := by
  refine exists_congr fun a => and_congr_right fun _ => ?_
  constructor
  · intro h z hz; rw [h z]; exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  · intro h z
    exact ⟨fun hz => ⟨hM.trans _ hc _ hz, (h z (hM.trans _ hc _ hz)).1 hz⟩, fun hz => (h z hz.1).2 hz.2⟩

lemma sc_uniq {c c' a : ZFSet.{0}} (hc : c ∈ M) (hc' : c' ∈ M) (h : Sc M c a) (h' : Sc M c' a) : c = c' :=
  (ext_mem hM hc hc').2 fun z hz => (h z hz).trans (h' z hz).symm

lemma sc_congr {c a a' : ZFSet.{0}} (ha : a ∈ M) (ha' : a' ∈ M) (h : Eqv M a a') (hs : Sc M c a) : Sc M c a' := by
  have e : ∀ z ∈ M, (Eqv M z a ↔ Eqv M z a') := fun z hz =>
    ⟨fun h1 => eqv_trans hM hz ha ha' h1 h, fun h1 => eqv_trans hM hz ha' ha h1 (eqv_symm hM ha ha' h)⟩
  intro z hz
  rw [hs z hz, e z hz]
  exact and_congr_right fun _ => forall₂_congr fun y hy => by rw [e y hy]

lemma sc_exists {a : ZFSet.{0}} (ha : a ∈ M) : ∃ c ∈ M, Sc M c a ∧ ∃ z ∈ M, z ∈ c := by
  have h1 := o_succ hM (rank_mem hM _ ha)
  obtain ⟨w, hw, h2⟩ := (hier hM _ h1).1
  have hD : D M fun v => Eqv M (v 0) (v 1) ∧ ∀ y ∈ M, Eqv M y (v 1) → (v 0).rank ≤ y.rank :=
    (D.eqv hM 0 1).and ((D.eqv hM 0 2).imp (D.rle hM 1 0)).all
  obtain ⟨c, hc, h3⟩ := sepD hM hD (v := fun _ => a) (fun _ => ha) hw
  have h4 : Sc M c a := by
    intro z hz
    refine (h3 z).trans ⟨fun h => h.2, fun h => ⟨(h2 z).2 ⟨hz, ?_⟩, h⟩⟩
    exact (h.2 a ha (eqv_refl hM ha)).trans_lt (lt_add_one _)
  refine ⟨c, hc, h4, ?_⟩
  obtain ⟨r, ⟨z, hz, h5, rfl⟩, h6⟩ := exists_least (S := {r | ∃ z ∈ M, Eqv M z a ∧ z.rank = r})
    ⟨_, a, ha, eqv_refl hM ha, rfl⟩
  exact ⟨z, hz, (h4 z hz).2 ⟨h5, fun y hy h7 => not_lt.1 fun h8 => h6 _ h8 ⟨y, hy, h7, rfl⟩⟩⟩

/-! ### Initial ordinals -/

omit hM in
def Init (M : Set ZFSet.{0}) (k : ZFSet.{0}) : Prop := IsOrd k ∧ ∀ b ∈ M, b ∈ k → ¬ Eqv M b k

lemma D.init (i : ℕ) : D M fun v => Init M (v i) :=
  (D.isOrd hM i).and ((D.mem 0 (i + 1)).imp (D.eqv hM 0 (i + 1)).neg).all

lemma init_uniq {k k' : ZFSet.{0}} (hk : k ∈ M) (hk' : k' ∈ M) (h : Init M k) (h' : Init M k') (e : Eqv M k k') :
    k = k' := by
  obtain ⟨⟨a, rfl⟩, h1⟩ := h
  obtain ⟨⟨b, rfl⟩, h2⟩ := h'
  rcases lt_trichotomy a b with h3 | rfl | h3
  · exact absurd e (h2 _ hk (o_mem.2 h3))
  · rfl
  · exact absurd (eqv_symm hM hk hk' e) (h1 _ hk' (o_mem.2 h3))

lemma exists_init (hC : Choice M) {a : ZFSet.{0}} (ha : a ∈ M) : ∃ k : Or, o k ∈ M ∧ Init M (o k) ∧ Eqv M (o k) a := by
  obtain ⟨_, hk, ⟨k, rfl⟩, h⟩ := hC a ha
  obtain ⟨m, ⟨hm, h1⟩, h2⟩ := exists_least (S := {m | o m ∈ M ∧ Eqv M (o m) a}) ⟨k, hk, eqv_symm hM ha hk h⟩
  refine ⟨m, hm, ⟨⟨m, rfl⟩, fun b hb hbm h3 => ?_⟩, h1⟩
  obtain ⟨d, hd, rfl⟩ := mem_o.1 hbm
  exact h2 d hd ⟨hb, eqv_trans hM hb hm ha h3 h1⟩

lemma init_above (hC : Choice M) {l : Or} (hl : o l ∈ M) : ∃ k : Or, l < k ∧ o k ∈ M ∧ Init M (o k) := by
  obtain ⟨p, hp, h⟩ := hM.power _ hl
  obtain ⟨P, hP, h1⟩ := sepD hM (D.sub hM 0 1) (v := fun _ => o l) (fun _ => hl) hp
  obtain ⟨k, hk, h2, f, hf, _, h4, h5⟩ := exists_init hM hC hP
  refine ⟨k, not_le.1 fun hkl => ?_, hk, h2⟩
  obtain ⟨d, hd, h6⟩ := sepD hM (P := fun v => ∃ s ∈ M, ZFSet.pair (v 0) s ∈ v 1 ∧ v 0 ∉ s)
    (D.ex ((D.pm hM 1 0 2).and (D.mem 1 0).neg)) (v := fun _ => f) (fun _ => hf) hl
  have h7 : d ⊆ o l := fun z hz => ((h6 z).1 hz).1
  obtain ⟨x, hx, h8⟩ := h4 d ((h1 d).2 ⟨h d hd h7, h7⟩)
  have h9 := h6 x
  by_cases hxd : x ∈ d
  · obtain ⟨_, s, _, h10, h11⟩ := h9.1 hxd
    replace h10 : ZFSet.pair x s ∈ f := h10
    rw [(h5 _ _ _ _ h10 h8).1 rfl] at h11
    exact h11 hxd
  · exact hxd (h9.2 ⟨o_sub hkl hx, d, hd, h8, hxd⟩)

/-! ### Enumeration of the initial ordinals -/

omit hM in
/-- f is the increasing enumeration of the initial ordinals below k, with the domain a. -/
def En (M : Set ZFSet.{0}) (f a k : ZFSet.{0}) : Prop :=
  (∀ x ∈ M, x ∈ a → ∃ y ∈ M, ZFSet.pair x y ∈ f) ∧
  (∀ x ∈ M, ∀ y ∈ M, ZFSet.pair x y ∈ f → x ∈ a ∧ y ∈ k ∧ Init M y) ∧
  (∀ y ∈ M, y ∈ k → Init M y → ∃ x ∈ M, ZFSet.pair x y ∈ f) ∧
  ∀ x ∈ M, ∀ y ∈ M, ∀ x' ∈ M, ∀ y' ∈ M, ZFSet.pair x y ∈ f → ZFSet.pair x' y' ∈ f → (x ∈ x' ↔ y ∈ y')

lemma D.en (f a k : ℕ) : D M fun v => En M (v f) (v a) (v k) :=
  ((D.mem 0 (a + 1)).imp (D.ex (D.pm hM 1 0 (f + 2)))).all.and
    (((D.pm hM 1 0 (f + 2)).imp ((D.mem 1 (a + 2)).and ((D.mem 0 (k + 2)).and (D.init hM 0)))).all.all.and
      (((D.mem 0 (k + 1)).imp ((D.init hM 0).imp (D.ex (D.pm hM 0 1 (f + 2))))).all.and
        ((D.pm hM 3 2 (f + 4)).imp ((D.pm hM 1 0 (f + 4)).imp ((D.mem 3 1).iff (D.mem 2 0)))).all.all.all.all))

omit hM in
def Rl (M : Set ZFSet.{0}) (a k : ZFSet.{0}) : Prop := ∃ f ∈ M, En M f a k

lemma D.rl (a k : ℕ) : D M fun v => Rl M (v a) (v k) := D.ex (D.en hM 0 (a + 1) (k + 1))

lemma en_agree {f f' : ZFSet.{0}} {a a' k : Or} (ha : o a ∈ M) (ha' : o a' ∈ M) (hk : o k ∈ M)
    (h : En M f (o a) (o k)) (h' : En M f' (o a') (o k)) (x : Or) : ∀ x' y : Or, x < a → x' < a' → y < k →
    ZFSet.pair (o x) (o y) ∈ f → ZFSet.pair (o x') (o y) ∈ f' → x = x' := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro x' y hx hx' hy h1 h2
    have hxM := o_lt hM hx ha
    have hxM' := o_lt hM hx' ha'
    have hyM := o_lt hM hy hk
    rcases lt_trichotomy x x' with h3 | h3 | h3
    · exfalso
      obtain ⟨z, hz, h4⟩ := h'.1 _ hxM (o_mem.2 (h3.trans hx'))
      obtain ⟨_, hzk, hzi⟩ := h'.2.1 _ hxM _ hz h4
      have h5 := (h'.2.2.2 _ hxM _ hz _ hxM' _ hyM h4 h2).1 (o_mem.2 h3)
      obtain ⟨b, hb, rfl⟩ := mem_o.1 hzk
      obtain ⟨w, hw, h6⟩ := h.2.2.1 _ hz hzk hzi
      obtain ⟨c, hc, rfl⟩ := mem_o.1 (h.2.1 _ hw _ hz h6).1
      have h7 := o_mem.1 ((h.2.2.2 _ hw _ hz _ hxM _ hyM h6 h1).2 h5)
      exact h7.ne (ih c h7 x b hc (h3.trans hx') hb h6 h4)
    · exact h3
    · exfalso
      obtain ⟨z, hz, h4⟩ := h.1 _ hxM' (o_mem.2 (h3.trans hx))
      obtain ⟨_, hzk, hzi⟩ := h.2.1 _ hxM' _ hz h4
      have h5 := (h.2.2.2 _ hxM' _ hz _ hxM _ hyM h4 h1).1 (o_mem.2 h3)
      obtain ⟨b, hb, rfl⟩ := mem_o.1 hzk
      obtain ⟨w, hw, h6⟩ := h'.2.2.1 _ hz hzk hzi
      obtain ⟨c, hc, rfl⟩ := mem_o.1 (h'.2.1 _ hw _ hz h6).1
      have h7 := o_mem.1 ((h'.2.2.2 _ hw _ hz _ hxM' _ hyM h6 h2).2 h5)
      exact h7.ne (ih x' h3 c b (h3.trans hx) hc hb h4 h6).symm

lemma en_le {f f' : ZFSet.{0}} {a a' k : Or} (ha : o a ∈ M) (ha' : o a' ∈ M) (hk : o k ∈ M)
    (h : En M f (o a) (o k)) (h' : En M f' (o a') (o k)) : a ≤ a' := by
  by_contra h1
  have h1 := not_le.1 h1
  obtain ⟨z, hz, h4⟩ := h.1 _ ha' (o_mem.2 h1)
  obtain ⟨_, hzk, hzi⟩ := h.2.1 _ ha' _ hz h4
  obtain ⟨b, hb, rfl⟩ := mem_o.1 hzk
  obtain ⟨w, hw, h6⟩ := h'.2.2.1 _ hz hzk hzi
  obtain ⟨c, hc, rfl⟩ := mem_o.1 (h'.2.1 _ hw _ hz h6).1
  exact hc.ne (en_agree hM ha ha' hk h h' a' c b h1 hc hb h4 h6).symm

lemma rl_uniq {a a' k : Or} (ha : o a ∈ M) (ha' : o a' ∈ M) (hk : o k ∈ M) (h : Rl M (o a) (o k)) (h' : Rl M (o a') (o k)) :
    a = a' := by
  obtain ⟨f, _, h⟩ := h
  obtain ⟨f', _, h'⟩ := h'
  exact le_antisymm (en_le hM ha ha' hk h h') (en_le hM ha' ha hk h' h)

lemma rl_restrict {a k g m : Or} {f : ZFSet.{0}} (hf : f ∈ M) (h : En M f (o a) (o k))
    (hg : o g ∈ M) (hm : o m ∈ M) (h1 : ZFSet.pair (o g) (o m) ∈ f) : Rl M (o g) (o m) := by
  obtain ⟨f', hf', h2⟩ := rel_mem hM (D.pm hM 1 0 2) (v := fun _ => f) (fun _ => hf) hg hm
  have h3 := h.2.1 _ hg _ hm h1
  refine ⟨f', hf', ?_, ?_, ?_, ?_⟩
  · intro x hx hxg
    obtain ⟨y, hy, h4⟩ := h.1 x hx (o_sub (o_mem.1 h3.1).le hxg)
    exact ⟨y, hy, (h2 _ _).2 ⟨hxg, (h.2.2.2 _ hx _ hy _ hg _ hm h4 h1).1 hxg, h4⟩⟩
  · intro x hx y hy h4
    obtain ⟨h5, h6, h7⟩ := (h2 _ _).1 h4
    exact ⟨h5, h6, (h.2.1 _ hx _ hy h7).2.2⟩
  · intro y hy hym hi
    obtain ⟨x, hx, h4⟩ := h.2.2.1 y hy (o_sub (o_mem.1 h3.2.1).le hym) hi
    exact ⟨x, hx, (h2 _ _).2 ⟨(h.2.2.2 _ hx _ hy _ hg _ hm h4 h1).2 hym, hym, h4⟩⟩
  · intro x hx y hy x' hx' y' hy' h4 h5
    exact h.2.2.2 x hx y hy x' hx' y' hy' ((h2 _ _).1 h4).2.2 ((h2 _ _).1 h5).2.2

lemma rl_below {b k m : Or} (hb : o b ∈ M) (hk : o k ∈ M) (h : Rl M (o b) (o k)) (hmk : m < k) (hi : Init M (o m)) :
    ∃ g < b, Rl M (o g) (o m) := by
  obtain ⟨f, hf, h⟩ := h
  have hm := o_lt hM hmk hk
  obtain ⟨x, hx, h1⟩ := h.2.2.1 _ hm (o_mem.2 hmk) hi
  obtain ⟨g, hg, rfl⟩ := mem_o.1 (h.2.1 _ hx _ hm h1).1
  exact ⟨g, hg, rl_restrict hM hf h hx hm h1⟩

lemma rl_mono {b b' k k' : Or} (hb : o b ∈ M) (hb' : o b' ∈ M) (hk' : o k' ∈ M) (h : Rl M (o b) (o k))
    (h' : Rl M (o b') (o k')) (hi : Init M (o k)) (hkk : k < k') : b < b' := by
  obtain ⟨g, hg, h1⟩ := rl_below hM hb' hk' h' hkk hi
  rw [rl_uniq hM hb (o_lt hM hg hb') (o_lt hM hkk hk') h h1]; exact hg

lemma enum (hC : Choice M) (a : Or) : o a ∈ M → ∃ k : Or, o k ∈ M ∧ Init M (o k) ∧ Rl M (o a) (o k) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro ha
    have hD : D M fun v => Init M (v 0) ∧ Rl M (v 1) (v 0) := (D.init hM 0).and (D.rl hM 1 0)
    obtain ⟨c, hc, h1⟩ := collD hM hD (v := fun _ => o a) (fun _ => ha) ha fun x hx => by
      obtain ⟨b, hb, rfl⟩ := mem_o.1 hx
      obtain ⟨k, hk, h1, h2⟩ := ih b hb (o_lt hM hb ha)
      exact ⟨_, hk, h1, h2⟩
    obtain ⟨l, hl, h2⟩ := sup_mem hM hc
    obtain ⟨m, hlm, hm, hmi⟩ := init_above hM hC hl
    obtain ⟨k, ⟨hk, hki, h3⟩, h4⟩ := exists_least
      (S := {k | o k ∈ M ∧ Init M (o k) ∧ ∀ b < a, ∃ d < k, Init M (o d) ∧ Rl M (o b) (o d)}) ⟨m, hm, hmi, fun b hb => by
        obtain ⟨y, hy, ⟨⟨d, hd⟩, h5⟩, h6⟩ := h1 _ (o_mem.2 hb)
        replace hd : y = o d := hd
        subst hd
        exact ⟨d, (h2 d hy).trans_lt hlm, ⟨⟨d, rfl⟩, h5⟩, h6⟩⟩
    refine ⟨k, hk, hki, ?_⟩
    obtain ⟨f, hf, h5⟩ := rel_mem hM hD (v := fun _ => o a) (fun _ => ha) ha hk
    refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
    · intro x _ hxa
      obtain ⟨b, hb, rfl⟩ := mem_o.1 hxa
      obtain ⟨d, hd, h6, h7⟩ := h3 b hb
      exact ⟨o d, o_lt hM hd hk, (h5 _ _).2 ⟨hxa, o_mem.2 hd, h6, h7⟩⟩
    · intro x _ y _ h6
      obtain ⟨h7, h8, h9, _⟩ := (h5 _ _).1 h6
      exact ⟨h7, h8, h9⟩
    · intro y hy hyk hyi
      obtain ⟨d, hd, rfl⟩ := mem_o.1 hyk
      have h6 : ∃ b < a, ∀ e < d, Init M (o e) → ¬ Rl M (o b) (o e) := by
        by_contra h7
        push Not at h7
        exact h4 d hd ⟨hy, hyi, fun b hb => h7 b hb⟩
      obtain ⟨b, hb, h7⟩ := h6
      obtain ⟨e, he, h8, h9⟩ := h3 b hb
      have hbM := o_lt hM hb ha
      rcases lt_trichotomy e d with h10 | rfl | h10
      · exact absurd h9 (h7 e h10 h8)
      · exact ⟨o b, hbM, (h5 _ _).2 ⟨o_mem.2 hb, hyk, h8, h9⟩⟩
      · obtain ⟨g, hg, h11⟩ := rl_below hM hbM (o_lt hM he hk) h9 h10 hyi
        exact ⟨o g, o_lt hM hg hbM, (h5 _ _).2 ⟨o_mem.2 (hg.trans hb), hyk, hyi, h11⟩⟩
    · intro x hx y hy x' hx' y' hy' h6 h7
      obtain ⟨h8, h9, h10, h11⟩ := (h5 _ _).1 h6
      obtain ⟨h8', h9', h10', h11'⟩ := (h5 _ _).1 h7
      obtain ⟨b, hb, rfl⟩ := mem_o.1 h8
      obtain ⟨b', hb', rfl⟩ := mem_o.1 h8'
      obtain ⟨d, hd, rfl⟩ := mem_o.1 h9
      obtain ⟨d', hd', rfl⟩ := mem_o.1 h9'
      rw [o_mem, o_mem]
      constructor
      · intro h12
        rcases lt_trichotomy d d' with h13 | rfl | h13
        · exact h13
        · exact absurd (rl_uniq hM hx hx' hy h11 h11') h12.ne
        · exact absurd (rl_mono hM hx' hx hy h11' h11 h10' h13) h12.asymm
      · intro h12
        exact rl_mono hM hx hx' hy' h11 h11' h10 h12

/-! ### Change of parameters -/

omit hM in
open Classical in
/-- If parameters are replaced by others from which they are uniformly definable, formulas can be translated. -/
lemma translate {T : ZFSet.{0} → ZFSet.{0} → Prop} (hT : D M fun v => T (v 0) (v 1)) (p : Fm) : ∀ t : ℕ → Prop,
    ∃ p' : Fm, ∀ v w : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → (∀ n, w n ∈ M) →
      (∀ n, (t n → ∀ y ∈ M, (T y (v n) ↔ y = w n)) ∧ (¬ t n → v n = w n)) → (Sat M p' v ↔ Sat M p w) := by
  have hE : ∀ (t : ℕ → Prop) (i a s : ℕ), D M fun v => if t i then T (v a) (v s) else v a = v s := by
    intro t i a s
    by_cases h : t i
    · simp only [h, if_true]
      exact hT.ren fun n => if n = 0 then a else s
    · simp only [h, if_false]
      exact D.eq a s
  have hE' : ∀ (t : ℕ → Prop) (v w : ℕ → ZFSet.{0}),
      (∀ n, (t n → ∀ y ∈ M, (T y (v n) ↔ y = w n)) ∧ (¬ t n → v n = w n)) →
      ∀ i, ∀ y ∈ M, ((if t i then T y (v i) else y = v i) ↔ y = w i) := by
    intro t v w h i y hy
    by_cases h1 : t i
    · simp only [h1, if_true]; exact (h i).1 h1 y hy
    · simp only [h1, if_false]; rw [(h i).2 h1]
  induction p with
  | mem i j =>
    intro t
    have hD : D M fun v => ∃ a ∈ M, ∃ b ∈ M, (if t i then T a (v i) else a = v i) ∧
        (if t j then T b (v j) else b = v j) ∧ a ∈ b :=
      D.ex (D.ex ((hE t i 1 (i + 2)).and ((hE t j 0 (j + 2)).and (D.mem 1 0))))
    obtain ⟨q, hq⟩ := hD
    refine ⟨q, fun v w hv hw h => (hq v hv).trans ?_⟩
    constructor
    · rintro ⟨a, ha, b, hb, h1, h2, h3⟩
      rw [(hE' t v w h i a ha).1 h1, (hE' t v w h j b hb).1 h2] at h3
      exact h3
    · intro h3
      exact ⟨w i, hw i, w j, hw j, (hE' t v w h i _ (hw i)).2 rfl, (hE' t v w h j _ (hw j)).2 rfl, h3⟩
  | eq i j =>
    intro t
    have hD : D M fun v => ∃ a ∈ M, ∃ b ∈ M, (if t i then T a (v i) else a = v i) ∧
        (if t j then T b (v j) else b = v j) ∧ a = b :=
      D.ex (D.ex ((hE t i 1 (i + 2)).and ((hE t j 0 (j + 2)).and (D.eq 1 0))))
    obtain ⟨q, hq⟩ := hD
    refine ⟨q, fun v w hv hw h => (hq v hv).trans ?_⟩
    constructor
    · rintro ⟨a, ha, b, hb, h1, h2, h3⟩
      rw [(hE' t v w h i a ha).1 h1, (hE' t v w h j b hb).1 h2] at h3
      exact h3
    · intro h3
      exact ⟨w i, hw i, w j, hw j, (hE' t v w h i _ (hw i)).2 rfl, (hE' t v w h j _ (hw j)).2 rfl, h3⟩
  | neg p ih =>
    intro t
    obtain ⟨q, hq⟩ := ih t
    exact ⟨.neg q, fun v w hv hw h => not_congr (hq v w hv hw h)⟩
  | and p p' ih ih' =>
    intro t
    obtain ⟨q, hq⟩ := ih t
    obtain ⟨q', hq'⟩ := ih' t
    exact ⟨.and q q', fun v w hv hw h => and_congr (hq v w hv hw h) (hq' v w hv hw h)⟩
  | all p ih =>
    intro t
    obtain ⟨q, hq⟩ := ih fun n => match n with | 0 => False | n + 1 => t n
    refine ⟨.all q, fun v w hv hw h => forall₂_congr fun x hx => hq _ _ (cons_mem hx hv) (cons_mem hx hw) ?_⟩
    intro n
    cases n with
    | zero => exact ⟨fun h => h.elim, fun _ => rfl⟩
    | succ n => exact h n

omit hM in
lemma dfn_transfer {K K' : ZFSet.{0} → Prop} {T : ZFSet.{0} → ZFSet.{0} → Prop} (hT : D M fun v => T (v 0) (v 1))
    (h : ∀ c ∈ M, K c → ∃ k ∈ M, K' k ∧ ∀ y ∈ M, (T y k ↔ y = c)) {x : ZFSet.{0}} (hx : Dfn M K x) : Dfn M K' x := by
  obtain ⟨hxM, p, v, hv, h1⟩ := hx
  choose k hk1 hk2 hk3 using fun n => h (v n) (hv n).1 (hv n).2
  obtain ⟨q, hq⟩ := translate hT p fun n => n ≠ 0
  refine ⟨hxM, q, k, fun n => ⟨hk1 n, hk2 n⟩, fun y hy => ?_⟩
  rw [← h1 y hy]
  refine hq _ _ (cons_mem hy hk1) (cons_mem hy fun n => (hv n).1) fun n => ?_
  cases n with
  | zero => exact ⟨fun h => (h rfl).elim, fun _ => rfl⟩
  | succ n => exact ⟨fun _ => hk3 n, fun h => (h (Nat.succ_ne_zero n)).elim⟩

theorem cd_od (hC : Choice M) {x : ZFSet.{0}} (hx : Dfn M (IsCard M) x) : Dfn M IsOrd x := by
  refine dfn_transfer (D.sc hM 0 1) (fun c hc hK => ?_) hx
  obtain ⟨a, ha, h⟩ := (isCard_iff hM hc).1 hK
  obtain ⟨k, hk, hko, h1⟩ := hC a ha
  have h2 := sc_congr hM ha hk h1 h
  refine ⟨k, hk, hko, fun y hy => ⟨fun h3 => sc_uniq hM hy hc h3 h2, ?_⟩⟩
  rintro rfl; exact h2

omit hM in
/-- y is the order type of the set of initial ordinals below the initial ordinal of the cardinal c. -/
def Idx (M : Set ZFSet.{0}) (y c : ZFSet.{0}) : Prop :=
  IsOrd y ∧ ∃ z ∈ M, z ∈ c ∧ ∃ k ∈ M, Init M k ∧ Eqv M k z ∧ Rl M y k

theorem od_cd (hC : Choice M) {x : ZFSet.{0}} (hx : Dfn M IsOrd x) : Dfn M (IsCard M) x := by
  have hD : D M fun v => Idx M (v 0) (v 1) :=
    (D.isOrd hM 0).and (D.ex ((D.mem 0 2).and (D.ex ((D.init hM 0).and ((D.eqv hM 0 1).and (D.rl hM 2 0))))))
  refine dfn_transfer hD (fun c hc hK => ?_) hx
  obtain ⟨a, rfl⟩ := hK
  obtain ⟨k, hk, hki, h1⟩ := enum hM hC a hc
  obtain ⟨c, hcM, h2, z, hz, hzc⟩ := sc_exists hM hk
  have h3 := ((h2 z hz).1 hzc).1
  refine ⟨c, hcM, (isCard_iff hM hcM).2 ⟨_, hk, h2⟩, fun y hy => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨b, rfl⟩, z', hz', hzc', k', hk', hki', h4, h5⟩
    have h6 := eqv_trans hM hk' hz' hk h4 ((h2 z' hz').1 hzc').1
    rw [init_uniq hM hk' hk hki' hki h6] at h5
    rw [rl_uniq hM hy hc hk h5 h1]
  · rintro rfl
    exact ⟨⟨a, rfl⟩, z, hz, hzc, _, hk, hki, eqv_symm hM hz hk h3, h1⟩

end Tools

theorem main :
    ∀ M : Set ZFSet.{0}, InnerZF M → Choice M →
      (∀ x, Dfn M (IsCard M) x ↔ Dfn M IsOrd x) ∧ HCD M = HOD M := by
  intro M hM hC
  have h : ∀ x, Dfn M (IsCard M) x ↔ Dfn M IsOrd x := fun x => ⟨cd_od hM hC, od_cd hM hC⟩
  refine ⟨h, ?_⟩
  ext x
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall₂_congr fun y _ => h y

end OMA.P_mo_412853

theorem OMA.solution : type_of% @OMA.S_mo_412853.main := by
  exact OMA.P_mo_412853.main
