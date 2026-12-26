import OMAStatements.S_mo_465954

namespace OMA.P_mo_465954

open OMA.S_mo_465954 Cardinal Set

abbrev Or : Type 1 := Ordinal.{0}

/-! ### The combinatorial core -/

/-- A set of ordinals all of whose proper initial segments are small is small. -/
lemma small_init (S : Set Or) (k : Cardinal.{1}) (h : ∀ x ∈ S, #(S ∩ Iio x : Set Or) < k) : #S ≤ k := by
  have h1 : Ordinal.type (fun a b : S => a < b) ≤ k.ord := by
    refine le_of_forall_lt fun o ho => ?_
    obtain ⟨x, rfl⟩ := Ordinal.typein_surj (fun a b : S => a < b) ho
    rw [Cardinal.lt_ord, Ordinal.card_typein]
    refine lt_of_le_of_lt ?_ (h x.1 x.2)
    refine mk_le_of_injective (f := fun y => (⟨y.1.1, y.1.2, y.2⟩ : (S ∩ Iio x.1 : Set Or))) ?_
    intro y z hyz
    exact Subtype.ext (Subtype.ext (congrArg (fun z : (S ∩ Iio x.1 : Set Or) => z.1) hyz))
  have h2 := Ordinal.card_le_card h1
  rwa [Ordinal.card_type, Cardinal.card_ord] at h2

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

theorem core (l t : Or) (e F : Or → Or → Or) (hc1 : ℵ₀ < l.cof) (hc2 : l.cof < l.card.ord.cof)
    (he : ∀ n < t, ∀ x < n, e n x < l) (hF : ∀ x < t, ∀ n < l, F x n < l)
    (hH : ∀ n < t, ∃ K : Or → Or → Prop, (∀ x < l, ∃ y < l, K x y) ∧
      (∀ x x' y y', x' ≤ x → y ≤ y' → K x y → K x' y') ∧
      ∀ m < l, (∀ x < m, ∃ y ≤ m, K x y) → ∀ x' < n, ∀ x < x', e n x < m → e n x' < m → F x m ≠ F x' m) :
    t.card ≤ l.card := by
  classical
  have hlim : Order.IsSuccLimit l := Ordinal.one_lt_cof_iff.1 (one_lt_aleph0.trans hc1)
  obtain ⟨I, c, hI, hcl, hcu⟩ := club_points l
  -- the closure points of the cofinal sequence
  set C : I → Or := fun i => sSup {x | (∃ j, c j = x) ∧ x < c i} with hC
  have hCl : ∀ i, C i < l := fun i => lt_of_le_of_lt (csSup_le' fun x hx => hx.2.le) (hcl i)
  have hpts : ∀ n < t, ∀ x < n, ∃ i, e n x < C i ∧ ∀ x' < n, ∀ x < x', e n x < C i → e n x' < C i →
      F x (C i) ≠ F x' (C i) := by
    intro n hn x hx
    obtain ⟨K, hK1, hK2, hK3⟩ := hH n hn
    have hstep : ∀ a : Iio l, ∃ b : Iio l, K a.1 b.1 ∧ ∃ i, a.1 ≤ c i ∧ c i < b.1 := by
      intro a
      obtain ⟨y, hy, hKy⟩ := hK1 a.1 a.2
      obtain ⟨i, hi⟩ := hcu a.1 a.2
      refine ⟨⟨max y (c i + 1), max_lt hy (hlim.add_one_lt (hcl i))⟩, hK2 _ _ _ _ le_rfl (le_max_left _ _) hKy, i, hi, ?_⟩
      exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    choose nx hnx1 hnx2 using hstep
    let u : ℕ → Iio l := fun k => Nat.rec ⟨e n x + 1, hlim.add_one_lt (he n hn x hx)⟩ (fun _ a => nx a) k
    have hu : ∀ k, u (k + 1) = nx (u k) := fun k => rfl
    have hu0 : (u 0).1 = e n x + 1 := rfl
    set m : Or := ⨆ k, (u k).1 with hm
    have hml : m < l := Ordinal.iSup_lt_of_lt_cof (lt_of_le_of_lt mk_le_aleph0 hc1) fun k => (u k).2
    have hum : ∀ k, (u k).1 ≤ m := fun k => Ordinal.le_iSup (fun k => (u k).1) k
    have hum' : ∀ x < m, ∃ k, x < (u k).1 := fun x hx => Ordinal.lt_iSup_iff.1 hx
    obtain ⟨i0, hi0⟩ := hcu m hml
    obtain ⟨i, him, hi⟩ : ∃ i, m ≤ c i ∧ ∀ j, m ≤ c j → c i ≤ c j := by
      have hne : {x | ∃ j, c j = x ∧ m ≤ x}.Nonempty := ⟨c i0, i0, rfl, hi0⟩
      obtain ⟨j, hj, hj'⟩ := csInf_mem hne
      refine ⟨j, hj ▸ hj', fun j' hj'' => hj ▸ csInf_le' ⟨j', rfl, hj''⟩⟩
    have hCm : C i = m := by
      apply le_antisymm
      · refine csSup_le' ?_
        rintro y ⟨⟨j, rfl⟩, hy⟩
        by_contra hcon
        exact absurd (hi j (not_le.1 hcon).le) (not_le.2 hy)
      · refine le_of_forall_lt fun y hy => ?_
        obtain ⟨k, hk⟩ := hum' y hy
        obtain ⟨j, hj1, hj2⟩ := hnx2 (u k)
        have h3 : c j < m := lt_of_lt_of_le hj2 (by rw [← hu]; exact hum (k + 1))
        refine lt_of_lt_of_le (hk.trans_le hj1) ?_
        exact le_csSup ⟨c i, fun x hx => hx.2.le⟩ ⟨⟨j, rfl⟩, h3.trans_le him⟩
    refine ⟨i, ?_, ?_⟩
    · rw [hCm]
      refine lt_of_lt_of_le ?_ (hum 0)
      rw [hu0]; exact lt_add_one _
    · rw [hCm]
      refine hK3 m hml fun y hy => ?_
      obtain ⟨k, hk⟩ := hum' y hy
      exact ⟨(u (k + 1)).1, hum (k + 1), hK2 _ _ _ _ hk.le le_rfl (by rw [hu]; exact hnx1 (u k))⟩
  -- an injection of l into its cardinal
  set k : Cardinal.{0} := l.card with hk
  have hk0 : ℵ₀ ≤ k := by
    rw [hk, Ordinal.aleph0_le_card]
    exact Ordinal.omega0_le_of_isSuccLimit hlim
  obtain ⟨r, hr1, hr2⟩ : ∃ r : Or → Or, InjOn r (Iio l) ∧ ∀ x < l, r x < k.ord := by
    have h1 : #(Iio l) = #(Iio k.ord) := by
      rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
    obtain ⟨g⟩ := Cardinal.eq.1 h1
    refine ⟨fun x => if h : x < l then (g ⟨x, h⟩).1 else 0, ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [mem_Iio] at hx hy
      simp only [hx, hy, dif_pos] at hxy
      exact congrArg Subtype.val (g.injective (Subtype.ext hxy))
    · intro x hx
      simp only [hx, dif_pos]
      exact (g ⟨x, hx⟩).2
  have hkl : Order.IsSuccLimit k.ord := Cardinal.isSuccLimit_ord hk0
  have hJ : ∀ x : Or, ∃ a, x < t → a < k.ord ∧ ∀ i, r (F x (C i)) < a := by
    intro x
    by_cases hx : x < t
    · refine ⟨⨆ i, (r (F x (C i)) + 1), fun _ => ⟨?_, fun i => ?_⟩⟩
      · exact Ordinal.iSup_lt_of_lt_cof (by rw [hI]; exact hc2)
          fun i => hkl.add_one_lt (hr2 _ (hF x hx _ (hCl i)))
      · exact lt_of_lt_of_le (lt_add_one _) (Ordinal.le_iSup (fun i => r (F x (C i)) + 1) i)
    · exact ⟨0, fun h => (hx h).elim⟩
  choose J hJ using hJ
  have hfib : ∀ a : Iio k.ord, #({x | x < t ∧ J x = a.1} : Set Or) ≤ Cardinal.lift.{1} k := by
    intro a
    refine small_init _ _ fun n hn => ?_
    have hpt : ∀ x : ({x | x < t ∧ J x = a.1} ∩ Iio n : Set Or), ∃ i, e n x.1 < C i ∧
        ∀ x' < n, ∀ x < x', e n x < C i → e n x' < C i → F x (C i) ≠ F x' (C i) :=
      fun x => hpts n hn.1 x.1 x.2.2
    choose p hp1 hp2 using hpt
    have h1 : #({x | x < t ∧ J x = a.1} ∩ Iio n : Set Or) ≤ #(ULift.{1} I × Iio a.1) := by
      refine mk_le_of_injective (f := fun x => (⟨p x⟩, ⟨r (F x.1 (C (p x))), ?_⟩)) ?_
      · have := (hJ x.1 x.2.1.1).2 (p x)
        rwa [x.2.1.2] at this
      · intro x y hxy
        simp only [Prod.mk.injEq, ULift.up.injEq] at hxy
        obtain ⟨h1, h2⟩ := hxy
        replace h2 : r (F x.1 (C (p x))) = r (F y.1 (C (p y))) := congrArg (fun z : Iio a.1 => z.1) h2
        have h3 : F x.1 (C (p x)) = F y.1 (C (p x)) := by
          refine hr1 (hF x.1 x.2.1.1 _ (hCl _)) (hF y.1 y.2.1.1 _ (hCl _)) ?_
          rw [h2, h1]
        have hy1 : e n y.1 < C (p x) := by rw [h1]; exact hp1 y
        rcases lt_trichotomy x.1 y.1 with h | h | h
        · exact (hp2 x y.1 y.2.2 x.1 h (hp1 x) hy1 h3).elim
        · exact Subtype.ext h
        · exact (hp2 x x.1 x.2.2 y.1 h hy1 (hp1 x) h3.symm).elim
    refine h1.trans_lt ?_
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift, Cardinal.mk_Iio_ordinal, hI,
      ← Cardinal.lift_mul, Cardinal.lift_lt]
    refine Cardinal.mul_lt_of_lt hk0 (hc2.trans_le ?_) (Cardinal.lt_ord.1 a.2)
    exact (Ordinal.cof_le_card _).trans (by rw [Cardinal.card_ord])
  have hU : (Iio t : Set Or) ⊆ ⋃ a : Iio k.ord, {x | x < t ∧ J x = a.1} := by
    intro x hx
    exact mem_iUnion.2 ⟨⟨J x, (hJ x hx).1⟩, hx, rfl⟩
  have h5 : #(Iio t) ≤ Cardinal.lift.{1} k := by
    refine (mk_le_mk_of_subset hU).trans ((Cardinal.mk_iUnion_le _).trans ?_)
    rw [Cardinal.mk_Iio_ordinal, Cardinal.card_ord]
    refine (mul_le_mul_right (ciSup_le' hfib) _).trans ?_
    rw [Cardinal.mul_eq_self (by simpa using hk0)]
  rw [Cardinal.mk_Iio_ordinal] at h5
  exact Cardinal.lift_le.1 h5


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
  exact ⟨OMA.P_mo_465954.ren p s, fun v hv => (sat_ren p s v).trans (hp _ fun n => hv _)⟩

variable (hM : InnerZFC M)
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

/-! ### Order types -/

open Classical in
/-- The order type of the members of A below x. -/
noncomputable def col (A : Set Or) (x : Or) : Or :=
  ⨆ u : Iio x, if u.1 ∈ A then col A u.1 + 1 else 0
termination_by x
decreasing_by exact u.2

lemma lt_col {A : Set Or} {x b : Or} : b < col A x ↔ ∃ u < x, u ∈ A ∧ b ≤ col A u := by
  rw [col, Ordinal.lt_iSup_iff]
  constructor
  · rintro ⟨u, hu⟩
    split_ifs at hu with h
    · exact ⟨u.1, u.2, h, Order.lt_add_one_iff.1 hu⟩
    · exact absurd hu (not_lt.2 zero_le)
  · rintro ⟨u, hu, h, h'⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    rw [if_pos h]; exact Order.lt_add_one_iff.2 h'

lemma col_lt {A : Set Or} {u x : Or} (h : u < x) (hu : u ∈ A) : col A u < col A x :=
  lt_col.2 ⟨u, h, hu, le_rfl⟩

lemma col_surj {A : Set Or} (x : Or) : ∀ b < col A x, ∃ u < x, u ∈ A ∧ col A u = b := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro b hb
    obtain ⟨u, hu, hA, h⟩ := lt_col.1 hb
    rcases h.eq_or_lt with h | h
    · exact ⟨u, hu, hA, h.symm⟩
    · obtain ⟨w, hw, hA', h'⟩ := ih u hu b h
      exact ⟨w, hw.trans hu, hA', h'⟩

lemma col_congr {A B : Set Or} (x : Or) (h : ∀ u < x, (u ∈ A ↔ u ∈ B)) : col A x = col B x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine eq_of_forall_lt_iff fun b => ?_
    rw [lt_col, lt_col]
    refine exists_congr fun u => and_congr_right fun hu => ?_
    rw [h u hu, ih u hu fun w hw => h w (hw.trans hu)]

lemma col_le (A : Set Or) (x : Or) : col A x ≤ x := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨u, hu, -, h⟩ := lt_col.1 hb
    exact (h.trans (ih u hu)).trans_lt hu

/-! ### Ordinals and functions in M -/

noncomputable abbrev o (x : Or) : ZFSet.{0} := x.toZFSet

lemma mem_o {x : ZFSet.{0}} {b : Or} : x ∈ o b ↔ ∃ a < b, x = o a := by
  rw [Ordinal.mem_toZFSet_iff]
  exact exists_congr fun a => and_congr_right fun _ => eq_comm

lemma o_mem {a b : Or} : o a ∈ o b ↔ a < b := Ordinal.toZFSet_mem_toZFSet_iff
lemma o_inj {a b : Or} (h : o a = o b) : a = b := Ordinal.toZFSet_injective h

section M
variable {M : Set ZFSet.{0}} (hM : InnerZFC M)
include hM

lemma o_lt {a b : Or} (h : a < b) (hb : o b ∈ M) : o a ∈ M := hM.trans _ hb _ (o_mem.2 h)

lemma o_le {a b : Or} (h : a ≤ b) (hb : o b ∈ M) : o a ∈ M := by
  rcases h.eq_or_lt with rfl | h
  · exact hb
  · exact o_lt hM h hb

/-- In M, definable partial functions from smaller ordinals into a regular cardinal are bounded. -/
lemma bound {l : Or} (hl : RegularIn M l) {P : (ℕ → ZFSet.{0}) → Prop} (h : D M P) {v : ℕ → ZFSet.{0}}
    (hv : ∀ n, v n ∈ M) {n : Or} (hn : n < l)
    (h1 : ∀ x < n, ∀ y ∈ M, P (cons y (cons (o x) v)) → ∃ b < l, y = o b)
    (h2 : ∀ x < n, ∀ y ∈ M, ∀ y' ∈ M, P (cons y (cons (o x) v)) → P (cons y' (cons (o x) v)) → y = y') :
    ∃ b < l, ∀ x < n, ∀ y, o y ∈ M → P (cons (o y) (cons (o x) v)) → y < b := by
  classical
  have hnM : o n ∈ M := o_lt hM hn hl.2.1
  have h0M : o 0 ∈ M := o_le hM zero_le hnM
  have hP' : D M fun w => P w ∨ ((¬ ∃ y ∈ M, P (cons y fun n => w (n + 1))) ∧ ∀ z ∈ M, ¬ z ∈ w 0) := by
    refine h.or (D.and (D.neg (D.congr (D.ex (h.ren fun n => match n with | 0 => 0 | n + 1 => n + 2)) ?_))
      (D.mem 0 1).neg.all)
    intro w _
    refine exists_congr fun x => and_congr_right fun _ => ?_
    have : (fun n => cons x w (match n with | 0 => 0 | n + 1 => n + 2)) = cons x fun n => w (n + 1) := by
      funext n; rcases n with _ | n <;> rfl
    rw [← this]
  set G : Or → Or := fun x => if h : ∃ b, o b ∈ M ∧ P (cons (o b) (cons (o x) v)) then h.choose else 0 with hG
  have hG1 : ∀ x < n, o (G x) ∈ M ∧ ∀ z ∈ M, ((P (cons z (cons (o x) v)) ∨
      ((¬ ∃ y ∈ M, P (cons y (cons (o x) v))) ∧ ∀ z' ∈ M, ¬ z' ∈ z)) ↔ z = o (G x)) := by
    intro x hx
    by_cases hb : ∃ b, o b ∈ M ∧ P (cons (o b) (cons (o x) v))
    · have e1 : G x = hb.choose := by simp only [hG]; rw [dif_pos hb]
      have e2 := hb.choose_spec
      rw [← e1] at e2
      refine ⟨e2.1, fun z hz => ⟨?_, ?_⟩⟩
      · rintro (h3 | ⟨h3, _⟩)
        · exact h2 x hx _ hz _ e2.1 h3 e2.2
        · exact (h3 ⟨_, e2.1, e2.2⟩).elim
      · rintro rfl; exact Or.inl e2.2
    · have e1 : G x = 0 := by simp only [hG]; rw [dif_neg hb]
      have e3 : ¬ ∃ y ∈ M, P (cons y (cons (o x) v)) := by
        rintro ⟨y, hy, h3⟩
        obtain ⟨b, _, rfl⟩ := h1 x hx y hy h3
        exact hb ⟨b, hy, h3⟩
      rw [e1]
      refine ⟨h0M, fun z hz => ⟨?_, ?_⟩⟩
      · rintro (h3 | ⟨_, h3⟩)
        · exact (e3 ⟨z, hz, h3⟩).elim
        · refine (ext_mem hM hz h0M).2 fun z' hz' => ⟨fun h4 => (h3 z' hz' h4).elim, fun h4 => ?_⟩
          obtain ⟨a, ha, _⟩ := mem_o.1 h4
          exact absurd ha (not_lt.2 zero_le)
      · rintro rfl
        refine Or.inr ⟨e3, fun z' _ h4 => ?_⟩
        obtain ⟨a, ha, _⟩ := mem_o.1 h4
        exact absurd ha (not_lt.2 zero_le)
  obtain ⟨w, hw, h3⟩ := graph_mem hM hP' hv hnM fun x hx => by
    obtain ⟨a, ha, rfl⟩ := mem_o.1 hx
    exact ⟨_, (hG1 a ha).1, (hG1 a ha).2⟩
  have hGl : ∀ x < n, G x < l := by
    intro x hx
    rcases ((hG1 x hx).2 _ (hG1 x hx).1).2 rfl with h4 | ⟨_, h4⟩
    · obtain ⟨b, hb, h5⟩ := h1 x hx _ (hG1 x hx).1 h4
      rw [o_inj h5]; exact hb
    · by_contra h5
      refine h4 (o 0) h0M (o_mem.2 ?_)
      exact lt_of_lt_of_le (zero_le.trans_lt hn) (not_lt.1 h5)
  have hFn : FnIn M n G := by
    refine ⟨w, hw, fun z => (h3 z).trans ⟨?_, ?_⟩⟩
    · rintro ⟨x, hx, y, hy, h4, rfl⟩
      obtain ⟨a, ha, rfl⟩ := mem_o.1 hx
      exact ⟨a, ha, by rw [((hG1 a ha).2 y hy).1 h4]⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨o x, o_mem.2 hx, _, (hG1 x hx).1, ((hG1 x hx).2 _ (hG1 x hx).1).2 rfl, rfl⟩
  obtain ⟨b, hb, h6⟩ := hl.2.2 n hn G hFn hGl
  refine ⟨b, hb, fun x hx y hy h7 => ?_⟩
  rw [o_inj (((hG1 x hx).2 _ hy).1 (Or.inl h7))]
  exact h6 x hx

/-- f is an injection from x to l, in M. -/
def InjF (M : Set ZFSet.{0}) (f x l : ZFSet.{0}) : Prop :=
  (∀ p ∈ M, p ∈ f → ∃ u ∈ M, ∃ w ∈ M, u ∈ x ∧ w ∈ l ∧ p = ZFSet.pair u w) ∧
  (∀ u ∈ M, u ∈ x → ∃ w ∈ M, ZFSet.pair u w ∈ f) ∧
  (∀ u ∈ M, ∀ w ∈ M, ∀ w' ∈ M, ZFSet.pair u w ∈ f → ZFSet.pair u w' ∈ f → w = w') ∧
  (∀ u ∈ M, ∀ u' ∈ M, ∀ w ∈ M, ZFSet.pair u w ∈ f → ZFSet.pair u' w ∈ f → u = u')

lemma D.injF (i j k : ℕ) : D M fun v => InjF M (v i) (v j) (v k) :=
  ((D.mem 0 (i + 1)).imp (D.ex (D.ex ((D.mem 1 (j + 3)).and ((D.mem 0 (k + 3)).and (D.pair hM 1 0 2)))))).all.and
    (((D.mem 0 (j + 1)).imp (D.ex (D.pm hM 1 0 (i + 2)))).all.and
      ((((D.pm hM 2 1 (i + 3)).imp ((D.pm hM 2 0 (i + 3)).imp (D.eq 1 0))).all.all.all).and
        (((D.pm hM 2 0 (i + 3)).imp ((D.pm hM 1 0 (i + 3)).imp (D.eq 2 1))).all.all.all)))

lemma injF_of {n l : Or} (hn : o n ∈ M) {f : ZFSet.{0}} (hf : f ∈ M) (h : InjF M f (o n) (o l)) :
    ∃ F : Or → Or, InjOn F (Iio n) ∧ (∀ x < n, F x < l) ∧
      ∀ u w, ZFSet.pair u w ∈ f ↔ ∃ x < n, u = o x ∧ w = o (F x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hp : ∀ u w, ZFSet.pair u w ∈ f → u ∈ M ∧ w ∈ M ∧ u ∈ o n ∧ w ∈ o l := by
    intro u w h
    obtain ⟨u', hu', w', hw', a1, a2, a3⟩ := h1 _ (hM.trans _ hf _ h) h
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective a3
    exact ⟨hu', hw', a1, a2⟩
  have h5 : ∀ x : Or, ∃ b : Or, x < n → ZFSet.pair (o x) (o b) ∈ f := by
    intro x
    by_cases hx : x < n
    · by_cases hx' : o x ∈ M
      · obtain ⟨w, _, hw⟩ := h2 (o x) hx' (o_mem.2 hx)
        obtain ⟨b, _, rfl⟩ := mem_o.1 (hp _ _ hw).2.2.2
        exact ⟨b, fun _ => hw⟩
      · exact ⟨0, fun _ => (hx' (o_lt hM hx hn)).elim⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose F hF using h5
  refine ⟨F, ?_, fun x hx => o_mem.1 (hp _ _ (hF x hx)).2.2.2, fun u w => ⟨fun h => ?_, ?_⟩⟩
  · intro x hx y hy hxy
    have a1 := hF x hx
    have a2 := hF y hy
    rw [← hxy] at a2
    exact o_inj (h4 _ (hp _ _ a1).1 _ (hp _ _ a2).1 _ (hp _ _ a1).2.1 a1 a2)
  · obtain ⟨b1, b2, b3, b4⟩ := hp _ _ h
    obtain ⟨x, hx, rfl⟩ := mem_o.1 b3
    exact ⟨x, hx, rfl, h3 _ b1 _ b2 _ (hp _ _ (hF x hx)).2.1 h (hF x hx)⟩
  · rintro ⟨x, hx, rfl, rfl⟩; exact hF x hx

lemma injF_mk {n l : Or} (hn : o n ∈ M) (hl : o l ∈ M) (h : InjIn M n l) : ∃ f ∈ M, InjF M f (o n) (o l) := by
  obtain ⟨F, ⟨f, hf, h1⟩, h2, h3⟩ := h
  have hp : ∀ u w, ZFSet.pair u w ∈ f ↔ ∃ x < n, u = o x ∧ w = o (F x) := by
    intro u w
    rw [h1]
    exact exists_congr fun x => and_congr_right fun _ => ZFSet.pair_inj
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · intro p _ hp'
    obtain ⟨x, hx, rfl⟩ := (h1 p).1 hp'
    exact ⟨_, o_lt hM hx hn, _, o_lt hM (h3 x hx) hl, o_mem.2 hx, o_mem.2 (h3 x hx), rfl⟩
  · intro u _ hu
    obtain ⟨x, hx, rfl⟩ := mem_o.1 hu
    exact ⟨_, o_lt hM (h3 x hx) hl, (hp _ _).2 ⟨x, hx, rfl, rfl⟩⟩
  · intro u _ w _ w' _ a1 a2
    obtain ⟨x, hx, rfl, rfl⟩ := (hp _ _).1 a1
    obtain ⟨y, hy, e, rfl⟩ := (hp _ _).1 a2
    rw [o_inj e]
  · intro u _ u' _ w _ a1 a2
    obtain ⟨x, hx, rfl, rfl⟩ := (hp _ _).1 a1
    obtain ⟨y, hy, rfl, e⟩ := (hp _ _).1 a2
    rw [h2 hx hy (o_inj e)]

/-- The relation e_n(x) = b, for the sequence of functions coded by g. -/
def R (M : Set ZFSet.{0}) (g n x b : ZFSet.{0}) : Prop := ∃ f ∈ M, ZFSet.pair n f ∈ g ∧ ZFSet.pair x b ∈ f

lemma D.R (g i j k : ℕ) : D M fun v => R M (v g) (v i) (v j) (v k) :=
  D.ex ((D.pm hM (i + 1) 0 (g + 1)).and (D.pm hM (j + 1) (k + 1) 0))

/-- By choice in M, a sequence of injections. -/
lemma exists_seq {l t : Or} (hl : o l ∈ M) (ht : o t ∈ M) (h : ∀ n < t, InjIn M n l) :
    ∃ g ∈ M, ∃ e : Or → Or → Or, (∀ n < t, InjOn (e n) (Iio n)) ∧ (∀ n < t, ∀ x < n, e n x < l) ∧
      ∀ n < t, ∀ u w, R M g (o n) u w ↔ ∃ x < n, u = o x ∧ w = o (e n x) := by
  set v0 : ℕ → ZFSet.{0} := fun _ => o l with hv0
  have hv0M : ∀ n, v0 n ∈ M := fun _ => hl
  obtain ⟨B, hB, h1⟩ := collD hM (D.injF hM 0 1 2) hv0M ht fun x hx => by
    obtain ⟨n, hn, rfl⟩ := mem_o.1 hx
    exact injF_mk hM (o_lt hM hn ht) hl (h n hn)
  have hS : ∀ x ∈ M, ∃ s ∈ M, ∀ f, f ∈ s ↔ f ∈ B ∧ InjF M f x (o l) := fun x hx =>
    sepD hM (D.injF hM 0 1 2) (cons_mem hx hv0M) hB
  have hS' : ∀ x ∈ M, ∃ s ∈ M, ∀ z ∈ M, ((∀ f ∈ M, (f ∈ z ↔ f ∈ B ∧ InjF M f x (o l))) ↔ z = s) := by
    intro x hx
    obtain ⟨s, hs, h2⟩ := hS x hx
    exact ⟨s, hs, fun z hz => by
      rw [ext_mem hM hz hs]
      exact forall₂_congr fun f _ => by rw [h2]⟩
  obtain ⟨a, ha, h2⟩ := image_mem hM (v := cons B v0)
    (P := fun v => ∀ f ∈ M, (f ∈ v 0 ↔ f ∈ v 2 ∧ InjF M f (v 1) (v 3)))
    (((D.mem 0 1).iff ((D.mem 0 3).and (D.injF hM 0 2 4))).all) (cons_mem hB hv0M) ht
    fun x hx => hS' x (hM.trans _ ht _ hx)
  obtain ⟨c, hc, h3⟩ := hM.choice a ha fun s hs => by
    obtain ⟨hsM, x, hx, h4⟩ := (h2 s).1 hs
    obtain ⟨f, hf, h5⟩ := h1 x hx
    exact ⟨f, (h4 f (hM.trans _ hB _ hf)).2 ⟨hf, h5⟩⟩
  have hsel : ∀ x ∈ o t, ∃ f ∈ M, InjF M f x (o l) ∧ ∀ z ∈ M,
      ((∃ s ∈ M, (∀ f ∈ M, (f ∈ s ↔ f ∈ B ∧ InjF M f x (o l))) ∧ ZFSet.pair s z ∈ c) ↔ z = f) := by
    intro x hx
    obtain ⟨s, hs, h4⟩ := hS' x (hM.trans _ ht _ hx)
    have h5 := (h4 s hs).2 rfl
    obtain ⟨y, hy, h6⟩ := h3 s ((h2 s).2 ⟨hs, x, hx, h5⟩)
    have hyM := hM.trans _ hs _ hy
    refine ⟨y, hyM, ((h5 y hyM).1 hy).2, fun z _ => ⟨?_, ?_⟩⟩
    · rintro ⟨s', hs', h7, h8⟩
      rw [(h4 s' hs').1 h7] at h8
      exact (h6 z).1 h8
    · rintro rfl; exact ⟨s, hs, h5, (h6 _).2 rfl⟩
  obtain ⟨g, hg, h4⟩ := graph_mem hM (v := cons c (cons B v0))
    (P := fun v => ∃ s ∈ M, (∀ f ∈ M, (f ∈ s ↔ f ∈ v 3 ∧ InjF M f (v 1) (v 4))) ∧ ZFSet.pair s (v 0) ∈ v 2)
    (D.ex ((((D.mem 0 1).iff ((D.mem 0 5).and (D.injF hM 0 3 6))).all).and (D.pm hM 0 1 3)))
    (cons_mem hc (cons_mem hB hv0M)) ht fun x hx => by
      obtain ⟨f, hf, _, h5⟩ := hsel x hx
      exact ⟨f, hf, h5⟩
  have h5 : ∀ n : Or, ∃ F : Or → Or, n < t → InjOn F (Iio n) ∧ (∀ x < n, F x < l) ∧
      ∀ u w, R M g (o n) u w ↔ ∃ x < n, u = o x ∧ w = o (F x) := by
    intro n
    by_cases hn : n < t
    · obtain ⟨f, hf, h6, h7⟩ := hsel (o n) (o_mem.2 hn)
      obtain ⟨F, a1, a2, a3⟩ := injF_of hM (o_lt hM hn ht) hf h6
      refine ⟨F, fun _ => ⟨a1, a2, fun u w => (Iff.trans ?_ (a3 u w))⟩⟩
      constructor
      · rintro ⟨f', hf', b1, b2⟩
        obtain ⟨x, _, y, hy, b3, b4⟩ := (h4 _).1 b1
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective b4
        rwa [(h7 f' hf').1 b3] at b2
      · intro b
        exact ⟨f, hf, (h4 _).2 ⟨o n, o_mem.2 hn, f, hf, (h7 f hf).2 rfl, rfl⟩, b⟩
    · exact ⟨id, fun h => (hn h).elim⟩
  choose e he using h5
  exact ⟨g, hg, e, fun n hn => (he n hn).1, fun n hn => (he n hn).2.1, fun n hn => (he n hn).2.2⟩

/-- The sequence e of injections is coded by g in M. -/
def Code (M : Set ZFSet.{0}) (g : ZFSet.{0}) (l t : Or) (e : Or → Or → Or) : Prop :=
  (∀ n < t, InjOn (e n) (Iio n)) ∧ (∀ n < t, ∀ x < n, e n x < l) ∧
    ∀ n < t, ∀ u w, R M g (o n) u w ↔ ∃ x < n, u = o x ∧ w = o (e n x)

lemma R_iff {g : ZFSet.{0}} {l t : Or} {e : Or → Or → Or} (hc : Code M g l t e) {n x b : Or} (hn : n < t) :
    R M g (o n) (o x) (o b) ↔ x < n ∧ b = e n x := by
  rw [hc.2.2 n hn]
  constructor
  · rintro ⟨y, hy, h1, h2⟩
    rw [o_inj h1, o_inj h2]; exact ⟨hy, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨x, h, rfl, rfl⟩

/-- Transfer between two members of the sequence is bounded. -/
lemma transfer {l t : Or} (hl : RegularIn M l) (ht : o t ∈ M) {g : ZFSet.{0}} (hg : g ∈ M) {e : Or → Or → Or}
    (hc : Code M g l t e) {a b s n : Or} (ha : a < t) (hb : b < t) (hsa : s ≤ a) (hsb : s ≤ b) (hn : n < l) :
    ∃ y < l, ∀ z < s, e a z < n → e b z < y := by
  have haM := o_lt hM ha ht
  have hbM := o_lt hM hb ht
  have hsM := o_le hM hsa haM
  have hD : D M fun v => ∃ z ∈ M, z ∈ v 4 ∧ R M (v 5) (v 2) z (v 1) ∧ R M (v 5) (v 3) z (v 0) :=
    D.ex ((D.mem 0 5).and ((D.R hM 6 3 0 2).and (D.R hM 6 4 0 1)))
  have hbd := fun h1 h2 => bound hM hl hD (v := cons (o a) (cons (o b) (cons (o s) fun _ => g)))
    (cons_mem haM (cons_mem hbM (cons_mem hsM fun _ => hg))) hn h1 h2
  obtain ⟨y, hy, h⟩ := hbd (by
    rintro x hx y hy ⟨z, _, _, _, h2⟩
    obtain ⟨u, hu, _, rfl⟩ := (hc.2.2 b hb _ _).1 h2
    exact ⟨_, hc.2.1 b hb u hu, rfl⟩) (by
    rintro x hx y hy y' hy' ⟨z, _, hz, h1, h2⟩ ⟨z', _, hz', h1', h2'⟩
    obtain ⟨u, hu, rfl⟩ := mem_o.1 hz
    obtain ⟨u', hu', rfl⟩ := mem_o.1 hz'
    have e1 := ((R_iff hM hc ha).1 h1).2
    have e2 := ((R_iff hM hc ha).1 h1').2
    have e3 : u = u' := hc.1 a ha (hu.trans_le hsa) (hu'.trans_le hsa) (e1.symm.trans e2)
    subst e3
    obtain ⟨w, _, e4, e5⟩ := (hc.2.2 b hb _ _).1 h2
    obtain ⟨w', _, e4', e5'⟩ := (hc.2.2 b hb _ _).1 h2'
    replace e5 : y = o (e b w) := e5
    replace e5' : y' = o (e b w') := e5'
    rw [e5, e5', ← o_inj e4, ← o_inj e4'])
  refine ⟨y, hy, fun z hz hlt => ?_⟩
  refine h _ hlt _ (o_lt hM (hc.2.1 b hb z (hz.trans_le hsb)) hl.2.1) ?_
  exact ⟨o z, o_lt hM hz hsM, o_mem.2 hz, (R_iff hM hc ha).2 ⟨hz.trans_le hsa, rfl⟩,
    (R_iff hM hc hb).2 ⟨hz.trans_le hsb, rfl⟩⟩

/-- y bounds the transfer below m between the members n and x of the sequence, in both directions. -/
def Good (e : Or → Or → Or) (n m x y : Or) : Prop :=
  ∀ z < x, (e n z < m → e x z < y) ∧ (e x z < m → e n z < y)

/-- The same in M. -/
def GoodM (M : Set ZFSet.{0}) (g n m x y : ZFSet.{0}) : Prop :=
  ∀ z ∈ M, z ∈ x → ∀ a ∈ M, ∀ b ∈ M, R M g n z a → R M g x z b → (a ∈ m → b ∈ y) ∧ (b ∈ m → a ∈ y)

lemma D.goodM (g n m x y : ℕ) : D M fun v => GoodM M (v g) (v n) (v m) (v x) (v y) :=
  ((D.mem 0 (x + 1)).imp (((D.R hM (g + 3) (n + 3) 2 1).imp ((D.R hM (g + 3) (x + 3) 2 0).imp
    (((D.mem 1 (m + 3)).imp (D.mem 0 (y + 3))).and ((D.mem 0 (m + 3)).imp (D.mem 1 (y + 3)))))).all.all)).all

lemma goodM_iff {l t : Or} (hl : o l ∈ M) (ht : o t ∈ M) {g : ZFSet.{0}} {e : Or → Or → Or}
    (hc : Code M g l t e) {n m x y : Or} (hn : n < t) (hx : x < n) :
    GoodM M g (o n) (o m) (o x) (o y) ↔ Good e n m x y := by
  have hxt := hx.trans hn
  constructor
  · intro h z hz
    have := h (o z) (o_lt hM (hz.trans hxt) ht) (o_mem.2 hz) (o (e n z))
      (o_lt hM (hc.2.1 n hn z (hz.trans hx)) hl) (o (e x z)) (o_lt hM (hc.2.1 x hxt z hz) hl)
      ((R_iff hM hc hn).2 ⟨hz.trans hx, rfl⟩) ((R_iff hM hc hxt).2 ⟨hz, rfl⟩)
    simpa only [o_mem] using this
  · intro h z _ hz a _ b _ h1 h2
    obtain ⟨u, hu, rfl⟩ := mem_o.1 hz
    obtain ⟨w, _, e1, rfl⟩ := (hc.2.2 n hn _ _).1 h1
    obtain ⟨w', _, e2, rfl⟩ := (hc.2.2 x hxt _ _).1 h2
    rw [← o_inj e1, ← o_inj e2]
    simpa only [o_mem] using h u hu

/-- Uniform bound for the transfer below m. -/
lemma uniform {l t : Or} (hl : RegularIn M l) (ht : o t ∈ M) {g : ZFSet.{0}} (hg : g ∈ M) {e : Or → Or → Or}
    (hc : Code M g l t e) {n m : Or} (hn : n < t) (hm : m < l) :
    ∃ y < l, ∀ x < n, e n x < m → Good e n m x y := by
  have hnM := o_lt hM hn ht
  have hmM := o_lt hM hm hl.2.1
  have hD : D M fun v => ∃ x ∈ M, x ∈ v 2 ∧ R M (v 5) (v 2) x (v 1) ∧ v 0 ∈ v 4 ∧ GoodM M (v 5) (v 2) (v 3) x (v 0) ∧
      ∀ y ∈ M, y ∈ v 0 → ¬ GoodM M (v 5) (v 2) (v 3) x y :=
    D.ex ((D.mem 0 3).and ((D.R hM 6 3 0 2).and ((D.mem 1 5).and ((D.goodM hM 6 3 4 0 1).and
      ((D.mem 0 2).imp (D.goodM hM 7 4 5 1 0).neg).all))))
  have hbd := fun h1 h2 => bound hM hl hD (v := cons (o n) (cons (o m) (cons (o l) fun _ => g)))
    (cons_mem hnM (cons_mem hmM (cons_mem hl.2.1 fun _ => hg))) hm h1 h2
  obtain ⟨y, hy, h⟩ := hbd (by
    rintro x hx y hy ⟨z, _, _, _, h2, _⟩
    obtain ⟨b, hb, rfl⟩ := mem_o.1 h2
    exact ⟨b, hb, rfl⟩) (by
    rintro x hx y hy y' hy' ⟨z, _, hz, h1, h2, h3, h4⟩ ⟨z', _, hz', h1', h2', h3', h4'⟩
    obtain ⟨u, hu, rfl⟩ := mem_o.1 hz
    obtain ⟨u', hu', rfl⟩ := mem_o.1 hz'
    have e1 := ((R_iff hM hc hn).1 h1).2
    have e2 := ((R_iff hM hc hn).1 h1').2
    have e3 : u = u' := hc.1 n hn hu hu' (e1.symm.trans e2)
    subst e3
    obtain ⟨b, hb, rfl⟩ := mem_o.1 h2
    obtain ⟨b', hb', rfl⟩ := mem_o.1 h2'
    rcases lt_trichotomy b b' with h | h | h
    · exact (h4' _ hy (o_mem.2 h) h3).elim
    · rw [h]
    · exact (h4 _ hy' (o_mem.2 h) h3').elim)
  refine ⟨y, hy, fun x hx hlt => ?_⟩
  have hxt := hx.trans hn
  have hex : ∃ y, y < l ∧ Good e n m x y := by
    obtain ⟨y1, h1, h2⟩ := transfer hM hl ht hg hc hn hxt hx.le le_rfl hm
    obtain ⟨y2, h3, h4⟩ := transfer hM hl ht hg hc hxt hn le_rfl hx.le hm
    exact ⟨max y1 y2, max_lt h1 h3, fun z hz => ⟨fun h => (h2 z hz h).trans_le (le_max_left _ _),
      fun h => (h4 z hz h).trans_le (le_max_right _ _)⟩⟩
  have h5 : sInf {y | y < l ∧ Good e n m x y} ∈ {y | y < l ∧ Good e n m x y} := csInf_mem hex
  set y0 := sInf {y | y < l ∧ Good e n m x y} with hy0
  have h6 : y0 < y := by
    refine h _ hlt _ (o_lt hM h5.1 hl.2.1) ⟨o x, o_lt hM hx hnM, o_mem.2 hx, (R_iff hM hc hn).2 ⟨hx, rfl⟩,
      o_mem.2 h5.1, (goodM_iff hM hl.2.1 ht hc hn hx).2 h5.2, fun z _ hz h7 => ?_⟩
    obtain ⟨b, hb, rfl⟩ := mem_o.1 hz
    exact absurd (csInf_le' (show b ∈ {y | y < l ∧ Good e n m x y} from
        ⟨hb.trans h5.1, (goodM_iff hM hl.2.1 ht hc hn hx).1 h7⟩)) (not_le.2 hb)
  exact fun z hz => ⟨fun h => ((h5.2 z hz).1 h).trans h6, fun h => ((h5.2 z hz).2 h).trans h6⟩

/-! ### Order types in M -/

/-- y is the set of all elements s and all members of s, for the values s of w at members of x and A. -/
def Val (M : Set ZFSet.{0}) (y x w A : ZFSet.{0}) : Prop :=
  ∀ t ∈ M, (t ∈ y ↔ ∃ u ∈ M, u ∈ x ∧ u ∈ A ∧ ∃ s ∈ M, ZFSet.pair u s ∈ w ∧ (t ∈ s ∨ t = s))

/-- w obeys the recursion for col on x. -/
def Att (M : Set ZFSet.{0}) (x w A : ZFSet.{0}) : Prop :=
  ∀ u ∈ M, u ∈ x → (∃ s ∈ M, ZFSet.pair u s ∈ w) ∧ ∀ s ∈ M, ZFSet.pair u s ∈ w → Val M s u w A

lemma D.val (y x w A : ℕ) : D M fun v => Val M (v y) (v x) (v w) (v A) :=
  ((D.mem 0 (y + 1)).iff (D.ex ((D.mem 0 (x + 2)).and ((D.mem 0 (A + 2)).and
    (D.ex ((D.pm hM 1 0 (w + 3)).and ((D.mem 2 0).or (D.eq 2 0)))))))).all

lemma D.att (x w A : ℕ) : D M fun v => Att M (v x) (v w) (v A) :=
  ((D.mem 0 (x + 1)).imp ((D.ex (D.pm hM 1 0 (w + 2))).and
    ((D.pm hM 1 0 (w + 2)).imp (D.val hM 0 1 (w + 2) (A + 2))).all)).all

lemma val_iff {A : Set Or} {a w y : ZFSet.{0}} {x : Or} (hx : o x ∈ M) (hy : y ∈ M) (ha : ∀ u < x, (o u ∈ a ↔ u ∈ A))
    (h1 : ∀ u < x, ∀ s ∈ M, (ZFSet.pair (o u) s ∈ w ↔ s = o (col A u))) :
    Val M y (o x) w a ↔ y = o (col A x) := by
  have hcM : ∀ u ≤ x, o (col A u) ∈ M := fun u hu => o_le hM ((col_le A u).trans hu) hx
  have key : ∀ t ∈ M, (t ∈ o (col A x) ↔
      ∃ u ∈ M, u ∈ o x ∧ u ∈ a ∧ ∃ s ∈ M, ZFSet.pair u s ∈ w ∧ (t ∈ s ∨ t = s)) := by
    intro t _
    constructor
    · intro h
      obtain ⟨b, hb, rfl⟩ := mem_o.1 h
      obtain ⟨u, hu, hA, hle⟩ := lt_col.1 hb
      refine ⟨o u, o_lt hM hu hx, o_mem.2 hu, (ha u hu).2 hA, _, hcM u hu.le, (h1 u hu _ (hcM u hu.le)).2 rfl, ?_⟩
      rcases hle.eq_or_lt with h | h
      · exact Or.inr (by rw [h])
      · exact Or.inl (o_mem.2 h)
    · rintro ⟨u, _, hu, hu', s, hs, h2, h3⟩
      obtain ⟨b, hb, rfl⟩ := mem_o.1 hu
      have h4 := (h1 b hb s hs).1 h2
      subst h4
      have h5 : col A b < col A x := col_lt hb ((ha b hb).1 hu')
      rcases h3 with h3 | rfl
      · obtain ⟨c, hc, rfl⟩ := mem_o.1 h3
        exact o_mem.2 (hc.trans h5)
      · exact o_mem.2 h5
  constructor
  · intro h
    exact (ext_mem hM hy (hcM x le_rfl)).2 fun t ht => (h t ht).trans (key t ht).symm
  · rintro rfl; exact key

lemma att_val {A : Set Or} {a w : ZFSet.{0}} {x : Or} (hx : o x ∈ M) (ha : ∀ u < x, (o u ∈ a ↔ u ∈ A))
    (h : Att M (o x) w a) : ∀ u < x, ∀ s ∈ M, (ZFSet.pair (o u) s ∈ w ↔ s = o (col A u)) := by
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro hu s hs
    have huM := o_lt hM hu hx
    have h1 : ∀ s ∈ M, (Val M s (o u) w a ↔ s = o (col A u)) := fun s hs =>
      val_iff hM huM hs (fun c hc => ha c (hc.trans hu)) fun c hc => ih c hc (hc.trans hu)
    obtain ⟨⟨s', hs', h2⟩, h3⟩ := h (o u) huM (o_mem.2 hu)
    constructor
    · intro h4; exact (h1 s hs).1 (h3 s hs h4)
    · rintro rfl
      rwa [← (h1 s' hs').1 (h3 s' hs' h2)]

lemma col_graph {A : Set Or} {a : ZFSet.{0}} (haM : a ∈ M) (x : Or) : o x ∈ M → (∀ u < x, (o u ∈ a ↔ u ∈ A)) →
    ∃ w ∈ M, ∀ z, z ∈ w ↔ ∃ u < x, z = ZFSet.pair (o u) (o (col A u)) := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx ha
    have hD : D M fun v => ∃ w ∈ M, Att M (v 1) w (v 2) ∧ Val M (v 0) (v 1) w (v 2) :=
      D.ex ((D.att hM 2 0 3).and (D.val hM 1 2 0 3))
    have h1 : ∀ u < x, ∀ z ∈ M, ((∃ w ∈ M, Att M (o u) w a ∧ Val M z (o u) w a) ↔ z = o (col A u)) := by
      intro u hu z hz
      have huM := o_lt hM hu hx
      have ha' : ∀ c < u, (o c ∈ a ↔ c ∈ A) := fun c hc => ha c (hc.trans hu)
      constructor
      · rintro ⟨w, _, h2, h3⟩
        exact (val_iff hM huM hz ha' (att_val hM huM ha' h2)).1 h3
      · intro h2
        obtain ⟨w, hw, h3⟩ := ih u hu huM ha'
        have h4 : ∀ c < u, ∀ s, (ZFSet.pair (o c) s ∈ w ↔ s = o (col A c)) := by
          intro c hc s
          rw [h3]
          constructor
          · rintro ⟨d, _, h5⟩
            obtain ⟨h6, h7⟩ := ZFSet.pair_injective h5
            rw [h7, o_inj h6]
          · rintro rfl; exact ⟨c, hc, rfl⟩
        refine ⟨w, hw, fun c hc hc' => ?_, (val_iff hM huM hz ha' fun c hc s _ => h4 c hc s).2 h2⟩
        obtain ⟨d, hd, rfl⟩ := mem_o.1 hc'
        refine ⟨⟨_, o_le hM (col_le A d) hc, (h4 d hd _).2 rfl⟩, fun s hs h5 => ?_⟩
        exact (val_iff hM hc hs (fun b hb => ha' b (hb.trans hd)) fun b hb s _ => h4 b (hb.trans hd) s).2
          ((h4 d hd s).1 h5)
    obtain ⟨w, hw, h2⟩ := graph_mem hM hD (v := fun _ => a) (fun _ => haM) hx fun u hu => by
      obtain ⟨c, hc, rfl⟩ := mem_o.1 hu
      exact ⟨_, o_le hM (col_le A c) (o_lt hM hc hx), h1 c hc⟩
    refine ⟨w, hw, fun z => (h2 z).trans ⟨?_, ?_⟩⟩
    · rintro ⟨u, hu, y, hy, h3, rfl⟩
      obtain ⟨c, hc, rfl⟩ := mem_o.1 hu
      exact ⟨c, hc, by rw [(h1 c hc y hy).1 h3]⟩
    · rintro ⟨c, hc, rfl⟩
      have h4 := o_le hM (col_le A c) (o_lt hM hc hx)
      exact ⟨o c, o_mem.2 hc, _, h4, (h1 c hc _ h4).2 rfl, rfl⟩

/-- The canonical functions have values below l. -/
lemma canon_lt {l t : Or} (hl : RegularIn M l) (ht : o t ∈ M) {g : ZFSet.{0}} (hg : g ∈ M) {e : Or → Or → Or}
    (hc : Code M g l t e) {x n : Or} (hx : x < t) (hn : n < l) : col {z | z < x ∧ e x z < n} x < l := by
  by_contra hcon
  rw [not_lt] at hcon
  have hxM := o_lt hM hx ht
  have hnM := o_lt hM hn hl.2.1
  obtain ⟨a, ha, h1⟩ := sepD hM (P := fun v => ∃ y ∈ M, R M (v 3) (v 1) (v 0) y ∧ y ∈ v 2)
    (D.ex ((D.R hM 4 2 1 0).and (D.mem 0 3))) (v := cons (o x) (cons (o n) fun _ => g))
    (cons_mem hxM (cons_mem hnM fun _ => hg)) hxM
  have h2 : ∀ u < x, (o u ∈ a ↔ u ∈ {z | z < x ∧ e x z < n}) := by
    intro u hu
    rw [h1]
    constructor
    · rintro ⟨_, y, _, h3, h4⟩
      obtain ⟨b, hb, rfl⟩ := mem_o.1 h4
      exact ⟨hu, by rw [← ((R_iff hM hc hx).1 h3).2]; exact hb⟩
    · rintro ⟨_, h3⟩
      exact ⟨o_mem.2 hu, _, o_lt hM (hc.2.1 x hx u hu) hl.2.1, (R_iff hM hc hx).2 ⟨hu, rfl⟩, o_mem.2 h3⟩
  obtain ⟨w, hw, h3⟩ := col_graph hM ha x hxM h2
  set A : Set Or := {z | z < x ∧ e x z < n} with hA
  have h3' : ∀ u s, ZFSet.pair (o u) s ∈ w ↔ u < x ∧ s = o (col A u) := by
    intro u s
    rw [h3]
    constructor
    · rintro ⟨d, hd, h5⟩
      obtain ⟨h6, h7⟩ := ZFSet.pair_injective h5
      rw [h7, o_inj h6]; exact ⟨hd, rfl⟩
    · rintro ⟨h4, rfl⟩; exact ⟨u, h4, rfl⟩
  -- the map sending e_x(z) to col(z)
  have hD : D M fun v => ∃ z ∈ M, z ∈ v 2 ∧ R M (v 5) (v 2) z (v 1) ∧ ZFSet.pair z (v 0) ∈ v 3 ∧ v 0 ∈ v 4 :=
    D.ex ((D.mem 0 3).and ((D.R hM 6 3 0 2).and ((D.pm hM 0 1 4).and (D.mem 1 5))))
  have hbd := fun h1 h2 => bound hM hl hD (v := cons (o x) (cons w (cons (o l) fun _ => g)))
    (cons_mem hxM (cons_mem hw (cons_mem hl.2.1 fun _ => hg))) hn h1 h2
  obtain ⟨y, hy, h⟩ := hbd (by
    rintro x hx y hy ⟨z, _, _, _, _, h2⟩
    obtain ⟨b, hb, rfl⟩ := mem_o.1 h2
    exact ⟨b, hb, rfl⟩) (by
    rintro b _ y _ y' _ ⟨z, _, hz, h1, h2, _⟩ ⟨z', _, hz', h1', h2', _⟩
    obtain ⟨u, hu, rfl⟩ := mem_o.1 hz
    obtain ⟨u', hu', rfl⟩ := mem_o.1 hz'
    have e1 := ((R_iff hM hc hx).1 h1).2
    have e2 := ((R_iff hM hc hx).1 h1').2
    have e3 : u = u' := hc.1 x hx hu hu' (e1.symm.trans e2)
    subst e3
    have e4 : y = o (col A u) := ((h3' _ _).1 h2).2
    have e5 : y' = o (col A u) := ((h3' _ _).1 h2').2
    rw [e4, e5])
  obtain ⟨u, hu, huA, h4⟩ := col_surj x y (hy.trans_le hcon)
  refine absurd (h _ huA.2 y (o_lt hM hy hl.2.1) ?_) (lt_irrefl y)
  exact ⟨o u, o_lt hM hu hxM, o_mem.2 hu, (R_iff hM hc hx).2 ⟨hu, rfl⟩, (h3' _ _).2 ⟨hu, (congrArg o h4).symm⟩, o_mem.2 hy⟩

lemma le_of_succ {l t : Or} (h : SuccIn M l t) : l ≤ t := by
  by_contra hcon
  rw [not_le] at hcon
  refine h.2.1 ⟨id, ?_, injOn_id _, fun x hx => hx.trans hcon⟩
  obtain ⟨b, hb, h1⟩ := graph_mem hM (D.eq 0 1) (v := fun _ => o t) (fun _ => h.1) h.1 fun x hx =>
    ⟨x, hM.trans _ h.1 _ hx, fun z _ => Iff.rfl⟩
  refine ⟨b, hb, fun z => (h1 z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, y, _, h2, rfl⟩
    obtain ⟨a, ha, rfl⟩ := mem_o.1 hx
    exact ⟨a, ha, by rw [show y = o a from h2]; rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨o a, o_mem.2 ha, o a, o_lt hM ha h.1, rfl, rfl⟩

theorem part1 {l t : Or} (hl : RegularIn M l) (ht : SuccIn M l t) (h1 : ℵ₀ < l.cof)
    (h2 : l.cof < l.card.ord.cof) : t.card = l.card := by
  obtain ⟨g, hg, e, hc⟩ := exists_seq hM hl.2.1 ht.1 ht.2.2
  replace hc : Code M g l t e := hc
  have hlim : Order.IsSuccLimit l := Ordinal.one_lt_cof_iff.1 (one_lt_aleph0.trans h1)
  apply le_antisymm
  · refine core l t e (fun x n => col {z | z < x ∧ e x z < n} x) h1 h2 hc.2.1
      (fun x hx n hn => canon_lt hM hl ht.1 hg hc hx hn) fun n hn => ?_
    refine ⟨fun a y => ∀ x < n, e n x ≤ a → ∀ z < x, (e n z ≤ a → e x z < y) ∧ (e x z ≤ a → e n z < y), ?_, ?_, ?_⟩
    · intro a ha
      obtain ⟨y, hy, h3⟩ := uniform hM hl ht.1 hg hc hn (hlim.add_one_lt ha)
      refine ⟨y, hy, fun x hx hle z hz => ?_⟩
      have := h3 x hx (Order.lt_add_one_iff.2 hle) z hz
      simpa only [Order.lt_add_one_iff] using this
    · intro a a' y y' ha hy h x hx hle z hz
      have := h x hx (hle.trans ha) z hz
      exact ⟨fun h' => (this.1 (h'.trans ha)).trans_le hy, fun h' => (this.2 (h'.trans ha)).trans_le hy⟩
    · intro m hm hcl x' hx' x hx h3 h4 heq
      have key : ∀ y < n, e n y < m → col {z | z < y ∧ e y z < m} y = col {z | e n z < m} y := by
        intro y hy hym
        refine col_congr _ fun u hu => ?_
        constructor
        · rintro ⟨_, h5⟩
          obtain ⟨b, hb, h6⟩ := hcl (max (e n y) (e y u)) (max_lt hym h5)
          exact ((h6 y hy (le_max_left _ _) u hu).2 (le_max_right _ _)).trans_le hb
        · intro h5
          obtain ⟨b, hb, h6⟩ := hcl (max (e n y) (e n u)) (max_lt hym h5)
          exact ⟨hu, ((h6 y hy (le_max_left _ _) u hu).1 (le_max_right _ _)).trans_le hb⟩
      rw [key x (hx.trans hx') h3, key x' hx' h4] at heq
      exact absurd heq (col_lt hx h3).ne
  · exact Ordinal.card_le_card (le_of_succ hM ht)

end M

theorem main :
    (∀ M : Set ZFSet.{0}, InnerZFC M → ∀ l t : Ordinal.{0}, RegularIn M l → SuccIn M l t →
      ℵ₀ < l.cof → l.cof < l.card.ord.cof → t.card = l.card) ∧
    (∀ M : Set ZFSet.{0}, InnerZFC M → ∀ l t : Ordinal.{0},
      SuccIn M (Ordinal.omega 2) l → RegularIn M l → SuccIn M l t →
      l.cof = ℵ₁ → t.card = Cardinal.aleph 2) := by
  refine ⟨fun M hM l t hl ht h1 h2 => part1 hM hl ht h1 h2, fun M hM l t hl2 hl ht h1 => ?_⟩
  have hsm : ∀ x < l, x.card ≤ Cardinal.aleph 2 := by
    intro x hx
    obtain ⟨F, _, h3, h4⟩ := hl2.2.2 x hx
    have h5 : #(Iio x) ≤ #(Iio (Ordinal.omega.{0} 2)) := by
      refine mk_le_of_injective (f := fun y => ⟨F y.1, h4 y.1 y.2⟩) fun y z hyz => ?_
      exact Subtype.ext (h3 y.2 z.2 (congrArg Subtype.val hyz))
    rw [Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.lift_le, Ordinal.card_omega] at h5
    exact h5
  have hle : l.card ≤ Cardinal.aleph 2 := by
    by_contra hcon
    rw [not_le] at hcon
    have h3 : (Order.succ (Cardinal.aleph 2)).ord ≤ l := Cardinal.ord_le.2 (Order.succ_le_of_lt hcon)
    have h4 : l ≤ (Order.succ (Cardinal.aleph 2)).ord :=
      le_of_forall_lt fun x hx => Cardinal.lt_ord.2 (Order.lt_succ_of_le (hsm x hx))
    have h5 := (Cardinal.isRegular_succ (Cardinal.aleph0_le_aleph 2)).cof_ord
    rw [← le_antisymm h4 h3, h1] at h5
    have h6 : Cardinal.aleph 1 < Cardinal.aleph 2 := Cardinal.aleph_lt_aleph.2 one_lt_two
    exact absurd (h6.trans (Order.lt_succ (Cardinal.aleph 2))) (by rw [← h5]; exact lt_irrefl _)
  have hge : Cardinal.aleph 2 ≤ l.card := by
    have := Ordinal.card_le_card (le_of_succ hM hl2)
    rwa [Ordinal.card_omega] at this
  have hcard : l.card = Cardinal.aleph 2 := le_antisymm hle hge
  have hreg : (Cardinal.aleph 2).IsRegular := by
    have := Cardinal.isRegular_aleph_add_one 1
    rwa [one_add_one_eq_two] at this
  rw [← hcard]
  refine part1 hM hl ht ?_ ?_
  · rw [h1]; exact Cardinal.aleph0_lt_aleph_one
  · rw [h1, hcard, hreg.cof_ord]; exact Cardinal.aleph_lt_aleph.2 one_lt_two

end OMA.P_mo_465954

theorem OMA.solution : type_of% @OMA.S_mo_465954.main := by
  exact OMA.P_mo_465954.main
