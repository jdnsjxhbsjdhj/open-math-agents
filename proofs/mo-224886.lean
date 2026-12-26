import OMAStatements.S_mo_224886

namespace OMA.P_mo_224886

open OMA.S_mo_224886 Cardinal Set

abbrev Or : Type 1 := Ordinal.{0}

lemma club_points (l : Or) : ∃ (I : Type) (c : I → Or), #I = l.cof ∧ (∀ i, c i < l) ∧
    ∀ x < l, ∃ i, x ≤ c i := by
  obtain ⟨s, hs, hs'⟩ := Order.exists_cof_eq l.ToType
  rw [Ordinal.cof_toType] at hs'
  refine ⟨s, fun i => (Ordinal.ToType.mk.symm i.1).1, hs', fun i => (Ordinal.ToType.mk.symm i.1).2, ?_⟩
  intro x hx
  obtain ⟨d, hd, had⟩ := hs (Ordinal.ToType.mk ⟨x, hx⟩)
  refine ⟨⟨d, hd⟩, ?_⟩
  have := (Ordinal.ToType.mk.symm.monotone had)
  rw [OrderIso.symm_apply_apply] at this
  exact this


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
  exact ⟨OMA.P_mo_224886.ren p s, fun v hv => (sat_ren p s v).trans (hp _ fun n => hv _)⟩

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

section
variable {M : Set ZFSet.{0}} (hM : InnerZF M)
include hM

theorem small_sub {k : Or} (hk : NoNewBounded M k) {P : ZFSet.{0}} (hP : P ∈ M) (hs : Small M k P) {G : ZFSet.{0}}
    (hG : G ⊆ P) : G ∈ M := by
  obtain ⟨d, hd, f, hf, h1, h2⟩ := hs
  set B : ZFSet.{0} := ZFSet.sep (fun w => ∃ u ∈ G, ZFSet.pair u w ∈ f) d.toZFSet with hB
  have hBM : B ∈ M := hk d hd B fun w hw => (ZFSet.mem_sep.1 hw).1
  obtain ⟨b, hb, h3⟩ := sepD hM (P := fun v => ∃ w ∈ M, w ∈ v 1 ∧ ZFSet.pair (v 0) w ∈ v 2)
    (D.ex ((D.mem 0 2).and (D.pm hM 1 0 3))) (v := cons B fun _ => f) (cons_mem hBM fun _ => hf) hP
  have h4 : G = b := by
    ext u
    rw [h3]
    constructor
    · intro hu
      obtain ⟨c, hc, h5⟩ := h1 u (hG hu)
      have h6 : c.toZFSet ∈ B := ZFSet.mem_sep.2 ⟨Ordinal.toZFSet_mem_toZFSet_iff.2 hc, u, hu, h5⟩
      exact ⟨hG hu, _, hM.trans _ hBM _ h6, h6, h5⟩
    · rintro ⟨_, w, _, hw, h5⟩
      replace hw : w ∈ B := hw
      obtain ⟨_, u', hu', h6⟩ := ZFSet.mem_sep.1 hw
      rwa [h2 u u' w h5 h6]
  rw [h4]; exact hb

theorem uncovered {k : Or} (hk : NoNewBounded M k) (hc : k.cof = ℵ₀) {X : ZFSet.{0}} (hX : X ⊆ k.toZFSet)
    (hXM : X ∉ M) : ∃ Y, Uncovered M k Y := by
  obtain ⟨I, c, hI, hc1, hc2⟩ := club_points k
  have hIc : Countable I := by rw [← Cardinal.mk_le_aleph0_iff, hI, hc]
  have hlim : Order.IsSuccLimit k := Ordinal.one_lt_cof_iff.1 (by rw [hc]; exact one_lt_aleph0)
  have hmem : ∀ i, X ∩ (c i).toZFSet ∈ M := fun i => hk (c i) (hc1 i) _ fun z hz => (ZFSet.mem_inter.1 hz).2
  refine ⟨range fun i => X ∩ (c i).toZFSet, countable_range _, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨hmem i, c i, hc1 i, fun z hz => (ZFSet.mem_inter.1 hz).2⟩
  · intro a ha hs hcov
    -- the family itself is a subset of a, hence in M
    have h1 := small_sub hM hk ha hs (G := ZFSet.sep (fun y => ∃ i, X ∩ (c i).toZFSet = y) a) fun z hz =>
      (ZFSet.mem_sep.1 hz).1
    have h2 := hM.union _ h1
    refine hXM ?_
    have h3 : X = ZFSet.sUnion (ZFSet.sep (fun y => ∃ i, X ∩ (c i).toZFSet = y) a) := by
      ext z
      rw [ZFSet.mem_sUnion]
      constructor
      · intro hz
        obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.1 (hX hz)
        obtain ⟨i, hi⟩ := hc2 (b + 1) (hlim.add_one_lt hb)
        refine ⟨X ∩ (c i).toZFSet, ZFSet.mem_sep.2 ⟨hcov _ ⟨i, rfl⟩, i, rfl⟩, ZFSet.mem_inter.2 ⟨hz, ?_⟩⟩
        exact Ordinal.toZFSet_mem_toZFSet_iff.2 ((lt_add_one b).trans_le hi)
      · rintro ⟨y, hy, hz⟩
        obtain ⟨_, i, rfl⟩ := ZFSet.mem_sep.1 hy
        exact (ZFSet.mem_inter.1 hz).1
    rw [h3]; exact h2

end

theorem main :
    ∀ M : Set ZFSet.{0}, InnerZF M →
      (∀ k : Ordinal.{0}, NoNewBounded M k → ∀ P ∈ M, Small M k P → ∀ G : ZFSet.{0}, G ⊆ P → G ∈ M) ∧
      (∀ k : Ordinal.{0}, NoNewBounded M k → k.cof = Cardinal.aleph0 →
        ∀ X : ZFSet.{0}, X ⊆ k.toZFSet → X ∉ M → ∃ Y, Uncovered M k Y) ∧
      (NoNewBounded M (Ordinal.omega Ordinal.omega0) →
        (∀ P ∈ M, Small M (Ordinal.omega Ordinal.omega0) P → ∀ G : ZFSet.{0}, G ⊆ P → G ∈ M) ∧
        ∀ X : ZFSet.{0}, X ⊆ (Ordinal.omega Ordinal.omega0).toZFSet → X ∉ M →
          ∃ Y, Uncovered M (Ordinal.omega Ordinal.omega0) Y) := by
  intro M hM
  refine ⟨fun k hk P hP hs G hG => small_sub hM hk hP hs hG, fun k hk hc X hX hXM => uncovered hM hk hc hX hXM,
    fun hk => ⟨fun P hP hs G hG => small_sub hM hk hP hs hG, fun X hX hXM => uncovered hM hk ?_ hX hXM⟩⟩
  rw [Ordinal.cof_omega Ordinal.isSuccLimit_omega0]
  exact Ordinal.cof_omega0

end OMA.P_mo_224886

theorem OMA.solution : type_of% @OMA.S_mo_224886.main := by
  exact OMA.P_mo_224886.main
