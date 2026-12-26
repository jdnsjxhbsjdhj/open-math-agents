import OMAStatements.S_mo_487284

namespace OMA.P_mo_487284

open OMA.S_mo_487284 Cardinal Set

abbrev Or : Type 1 := Ordinal.{0}

/-- Fewer than cof d ordinals below d are bounded. -/
lemma bdd {d : Or} (Y : Set Or) (h : #Y < Cardinal.lift.{1} d.cof) (hY : ∀ y ∈ Y, y < d) :
    ∃ b < d, ∀ y ∈ Y, y < b := by
  by_contra hcon
  push Not at hcon
  refine absurd h (not_lt.2 ?_)
  rw [Ordinal.lift_cof, ← Ordinal.cof_Iio]
  refine (Order.cof_le (s := {x : Iio d | x.1 ∈ Y}) ?_).trans ?_
  · intro x
    obtain ⟨y, hy, h1⟩ := hcon x.1 x.2
    exact ⟨⟨y, hY y hy⟩, hy, h1⟩
  · refine mk_le_of_injective (f := fun x => (⟨x.1.1, x.2⟩ : Y)) ?_
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun z : Y => z.1) hxy))


/-! ### Uniformly definable predicates -/

/-- P is defined by one formula in all structures (M, R) with M in G. -/
def D (G : Set ZFSet.{0} → Prop) (P : Set ZFSet.{0} → Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop) : Prop :=
  ∃ p : Fm, ∀ M R, G M → ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ M) → (Sat M R p v ↔ P M R v)

section Def
variable {G : Set ZFSet.{0} → Prop}

lemma cons_mem {M : Set ZFSet.{0}} {x : ZFSet.{0}} {v : ℕ → ZFSet.{0}} (hx : x ∈ M) (hv : ∀ n, v n ∈ M) :
    ∀ n, cons x v n ∈ M
  | 0 => hx
  | n + 1 => hv n

lemma D.congr {P Q : Set ZFSet.{0} → Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (h : D G P)
    (h' : ∀ M R, G M → ∀ v, (∀ n, v n ∈ M) → (P M R v ↔ Q M R v)) : D G Q := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p, fun M R hM v hv => (hp M R hM v hv).trans (h' M R hM v hv)⟩

lemma D.mem (i j : ℕ) : D G fun _ _ v => v i ∈ v j := ⟨.mem i j, fun _ _ _ _ _ => Iff.rfl⟩
lemma D.eq (i j : ℕ) : D G fun _ _ v => v i = v j := ⟨.eq i j, fun _ _ _ _ _ => Iff.rfl⟩
lemma D.pred (i : ℕ) : D G fun _ R v => v i ∈ R := ⟨.pred i, fun _ _ _ _ _ => Iff.rfl⟩

lemma D.neg {P : Set ZFSet.{0} → Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (h : D G P) :
    D G fun M R v => ¬ P M R v := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.neg p, fun M R hM v hv => not_congr (hp M R hM v hv)⟩

lemma D.and {P Q : Set ZFSet.{0} → Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (h : D G P) (h' : D G Q) :
    D G fun M R v => P M R v ∧ Q M R v := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨.and p q, fun M R hM v hv => and_congr (hp M R hM v hv) (hq M R hM v hv)⟩

lemma D.all {P : Set ZFSet.{0} → Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (h : D G P) :
    D G fun M R v => ∀ x ∈ M, P M R (cons x v) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨.all p, fun M R hM v hv => forall₂_congr fun x hx => hp M R hM _ (cons_mem hx hv)⟩

lemma D.imp {P Q : Set ZFSet.{0} → Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (h : D G P) (h' : D G Q) :
    D G fun M R v => P M R v → Q M R v :=
  (h.and h'.neg).neg.congr fun M R _ v _ => by tauto

lemma D.or {P Q : Set ZFSet.{0} → Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (h : D G P) (h' : D G Q) :
    D G fun M R v => P M R v ∨ Q M R v :=
  (h.neg.and h'.neg).neg.congr fun M R _ v _ => by tauto

lemma D.iff {P Q : Set ZFSet.{0} → Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (h : D G P) (h' : D G Q) :
    D G fun M R v => (P M R v ↔ Q M R v) :=
  ((h.imp h').and (h'.imp h)).congr fun M R _ v _ => by tauto

lemma D.ex {P : Set ZFSet.{0} → Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (h : D G P) :
    D G fun M R v => ∃ x ∈ M, P M R (cons x v) :=
  h.neg.all.neg.congr fun M R _ v _ => by push Not; rfl

/-- Renaming of variables. -/
def lift (s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => s n + 1

def ren : Fm → (ℕ → ℕ) → Fm
  | .mem i j, s => .mem (s i) (s j)
  | .eq i j, s => .eq (s i) (s j)
  | .pred i, s => .pred (s i)
  | .neg p, s => .neg (ren p s)
  | .and p q, s => .and (ren p s) (ren q s)
  | .all p, s => .all (ren p (lift s))
  | .ball j p, s => .ball (s j) (ren p (lift s))

lemma cons_lift (x : ZFSet.{0}) (s : ℕ → ℕ) (v : ℕ → ZFSet.{0}) :
    (fun n => cons x v (lift s n)) = cons x fun n => v (s n) := by
  funext n; cases n <;> rfl

lemma sat_ren (M R : Set ZFSet.{0}) (p : Fm) : ∀ (s : ℕ → ℕ) (v : ℕ → ZFSet.{0}),
    Sat M R (ren p s) v ↔ Sat M R p fun n => v (s n) := by
  induction p with
  | mem i j => intro s v; rfl
  | eq i j => intro s v; rfl
  | pred i => intro s v; rfl
  | neg p ih => intro s v; exact not_congr (ih s v)
  | and p q h1 h2 => intro s v; exact and_congr (h1 s v) (h2 s v)
  | all p ih =>
    intro s v
    refine forall₂_congr fun x _ => ?_
    rw [ih, cons_lift]
  | ball j p ih =>
    intro s v
    refine forall₂_congr fun x _ => imp_congr Iff.rfl ?_
    rw [ih, cons_lift]

lemma D.sat (p : Fm) (s : ℕ → ℕ) : D G fun M R v => Sat M R p fun n => v (s n) :=
  ⟨ren p s, fun M R _ v _ => sat_ren M R p s v⟩

end Def

/-- Formulas with bounded quantifiers are absolute for transitive classes. -/
lemma abs0 {X S : Set ZFSet.{0}} (hX : Trans X) (p : Fm) : D0 p → ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ X) →
    (Sat X S p v ↔ Sat univ ∅ p v) := by
  induction p with
  | mem i j => intro _ v _; rfl
  | eq i j => intro _ v _; rfl
  | pred i => intro h; exact h.elim
  | neg p ih => intro h v hv; exact not_congr (ih h v hv)
  | and p q h1 h2 => intro h v hv; exact and_congr (h1 h.1 v hv) (h2 h.2 v hv)
  | all p ih => intro h; exact h.elim
  | ball j p ih =>
    intro h v hv
    constructor
    · intro h1 x _ hx
      have hxX := hX _ (hv j) x hx
      exact (ih h _ (cons_mem hxX hv)).1 (h1 x hxX hx)
    · intro h1 x hxX hx
      exact (ih h _ (cons_mem hxX hv)).2 (h1 x (mem_univ _) hx)

/-! ### Transitive classes, pairs and ordinals -/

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

/-- Transitive classes closed under unordered pairs. -/
def TP (M : Set ZFSet.{0}) : Prop := Trans M ∧ ∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet.{0}) ∈ M

lemma ext_mem {M : Set ZFSet.{0}} (hM : Trans M) {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) :
    x = y ↔ ∀ z ∈ M, (z ∈ x ↔ z ∈ y) := by
  constructor
  · rintro rfl z _; rfl
  · intro h
    ext z
    exact ⟨fun hz => (h z (hM _ hx _ hz)).1 hz, fun hz => (h z (hM _ hy _ hz)).2 hz⟩

lemma sing_mem {M : Set ZFSet.{0}} (hM : TP M) {x : ZFSet.{0}} (hx : x ∈ M) : ({x} : ZFSet.{0}) ∈ M := by
  have := hM.2 x hx x hx
  rwa [show ({x, x} : ZFSet.{0}) = {x} by ext z; simp] at this

lemma pair_mem {M : Set ZFSet.{0}} (hM : TP M) {x y : ZFSet.{0}} (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M :=
  hM.2 _ (sing_mem hM hx) _ (hM.2 _ hx _ hy)

lemma of_pair_mem {M : Set ZFSet.{0}} (hM : Trans M) {x y : ZFSet.{0}} (h : ZFSet.pair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  have h1 : ({x, y} : ZFSet.{0}) ∈ M := hM _ h _ (by simp [ZFSet.pair])
  exact ⟨hM _ h1 _ (by simp), hM _ h1 _ (by simp)⟩

lemma D.pair (i j k : ℕ) : D TP fun _ _ v => v k = ZFSet.pair (v i) (v j) := by
  have h1 : D TP fun M _ v => ∃ s ∈ M, ∃ t ∈ M, (∀ z ∈ M, (z ∈ s ↔ z = v i)) ∧
      (∀ z ∈ M, (z ∈ t ↔ (z = v i ∨ z = v j))) ∧ ∀ z ∈ M, (z ∈ v k ↔ (z = s ∨ z = t)) :=
    (D.ex (D.ex (((D.mem 0 2).iff (D.eq 0 (i + 3))).all.and
      (((D.mem 0 1).iff ((D.eq 0 (i + 3)).or (D.eq 0 (j + 3)))).all.and
        ((D.mem 0 (k + 3)).iff ((D.eq 0 2).or (D.eq 0 1))).all))))
  refine h1.congr fun M _ hM v hv => ?_
  constructor
  · rintro ⟨s, hs, t, ht, h1, h2, h3⟩
    have e1 : s = {v i} := (ext_mem hM.1 hs (sing_mem hM (hv i))).2 fun z hz => by simpa using h1 z hz
    have e2 : t = {v i, v j} := (ext_mem hM.1 ht (hM.2 _ (hv i) _ (hv j))).2 fun z hz => by simpa using h2 z hz
    refine (ext_mem hM.1 (hv k) (pair_mem hM (hv i) (hv j))).2 fun z hz => ?_
    rw [h3 z hz, e1, e2]; simp [ZFSet.pair]
  · intro h
    refine ⟨{v i}, sing_mem hM (hv i), {v i, v j}, hM.2 _ (hv i) _ (hv j), ?_, ?_, ?_⟩
    · intro z _; simp
    · intro z _; simp
    · intro z _; rw [h]; simp [ZFSet.pair]

/-- a is an ordinal, in the structure M. -/
def OrdM (M : Set ZFSet.{0}) (a : ZFSet.{0}) : Prop :=
  (∀ y ∈ M, y ∈ a → ∀ z ∈ M, z ∈ y → z ∈ a) ∧ ∀ y ∈ M, y ∈ a → ∀ z ∈ M, z ∈ y → ∀ u ∈ M, u ∈ z → u ∈ y

lemma D.ord {G : Set ZFSet.{0} → Prop} (a : ℕ) : D G fun M _ v => OrdM M (v a) :=
  ((D.mem 0 (a + 1)).imp ((D.mem 0 1).imp (D.mem 0 (a + 2))).all).all.and
    ((D.mem 0 (a + 1)).imp ((D.mem 0 1).imp ((D.mem 0 1).imp (D.mem 0 2)).all).all).all

lemma ord_o {M : Set ZFSet.{0}} (b : Or) : OrdM M (o b) := by
  constructor
  · intro y _ hy z _ hz
    obtain ⟨c, hc, rfl⟩ := mem_o.1 hy
    exact o_sub hc.le hz
  · intro y _ hy z _ hz u _ hu
    obtain ⟨c, hc, rfl⟩ := mem_o.1 hy
    obtain ⟨d, hd, rfl⟩ := mem_o.1 hz
    exact o_sub hd.le hu

lemma of_ord {M : Set ZFSet.{0}} (hM : Trans M) {a : ZFSet.{0}} (ha : a ∈ M) (h : OrdM M a) : a = o a.rank := by
  have h1 : a.IsOrdinal := by
    refine ⟨fun y hy z hz => ?_, fun {u z y} hu hz hy => ?_⟩
    · have hyM := hM _ ha _ hy
      exact h.1 y hyM hy z (hM _ hyM _ hz) hz
    · have hyM := hM _ ha _ hy
      have hzM := hM _ hyM _ hz
      exact h.2 y hyM hy z hzM hz u (hM _ hzM _ hu) hu
  exact h1.toZFSet_rank_eq.symm

section K
variable {k : Or} (hk : Order.IsSuccLimit k)

lemma vk_trans : Trans (Vk k) := fun _ hx _ hy => (ZFSet.rank_lt_of_mem hy).trans hx

lemma vk_sub {a : Or} (ha : a < k) {x : ZFSet.{0}} (hx : x ⊆ o a) : x ∈ Vk k := by
  refine lt_of_le_of_lt (ZFSet.rank_mono hx) ?_
  rw [Ordinal.rank_toZFSet]; exact ha

include hk in
lemma vk_tp : TP (Vk k) := by
  refine ⟨vk_trans, fun x hx y hy => ?_⟩
  change ZFSet.rank {x, y} < k
  rw [ZFSet.rank_pair]
  exact max_lt (hk.succ_lt hx) (hk.succ_lt hy)

lemma ord_vk {a : ZFSet.{0}} (ha : a ∈ Vk k) (h : OrdM (Vk k) a) : ∃ b < k, a = o b :=
  ⟨a.rank, ha, of_ord vk_trans ha h⟩

variable {R X S : Set ZFSet.{0}} (hX : Trans X) (hVX : Vk k ⊆ X)
  (he : ∀ p : Fm, ∀ v : ℕ → ZFSet.{0}, (∀ n, v n ∈ Vk k) → (Sat (Vk k) R p v ↔ Sat X S p v))
include hX hVX he

omit hVX hX in
lemma transfer {G : Set ZFSet.{0} → Prop} {P : Set ZFSet.{0} → Set ZFSet.{0} → (ℕ → ZFSet.{0}) → Prop} (h : D G P)
    (h1 : G (Vk k)) (h2 : G X) (hVX : Vk k ⊆ X) {v : ℕ → ZFSet.{0}} (hv : ∀ n, v n ∈ Vk k) :
    P (Vk k) R v ↔ P X S v := by
  obtain ⟨p, hp⟩ := h
  rw [← hp _ R h1 v hv, ← hp _ S h2 v fun n => hVX (hv n)]
  exact he p v hv

lemma pred_iff {x : ZFSet.{0}} (hx : x ∈ Vk k) : x ∈ R ↔ x ∈ S :=
  transfer he (D.pred (G := Trans) 0) vk_trans hX hVX (v := fun _ => x) fun _ => hx

include hk in
lemma x_tp : TP X := by
  refine ⟨hX, ?_⟩
  have hD : D Trans fun M _ _ => ∀ x ∈ M, ∀ y ∈ M, ∃ c ∈ M, ∀ z ∈ M, (z ∈ c ↔ z = x ∨ z = y) :=
    ((D.mem 0 1).iff ((D.eq 0 3).or (D.eq 0 2))).all.ex.all.all
  have h0 : (∅ : ZFSet.{0}) ∈ Vk k := by
    change ZFSet.rank ∅ < k
    rw [ZFSet.rank_empty]; exact hk.bot_lt
  have h1 := (transfer he hD vk_trans hX hVX (v := fun _ => ∅) fun _ => h0).1 fun x hx y hy =>
    ⟨{x, y}, (vk_tp hk).2 x hx y hy, fun z _ => ZFSet.mem_pair⟩
  intro x hx y hy
  obtain ⟨c, hc, h2⟩ := h1 x hx y hy
  have h3 : ({x, y} : ZFSet.{0}) = c := by
    ext z
    rw [ZFSet.mem_pair]
    constructor
    · rintro (rfl | rfl)
      · exact (h2 _ hx).2 (Or.inl rfl)
      · exact (h2 _ hy).2 (Or.inr rfl)
    · intro hz; exact (h2 z (hX _ hc _ hz)).1 hz
  rw [h3]; exact hc

end K

/-- No fresh subsets. -/
theorem no_fresh {k : Or} (hE : Extension k) {M : Set ZFSet.{0}} (hs : LocallySigma1 M k)
    {A : ZFSet.{0}} (hA : A ⊆ o k) (h : ∀ a < k, A ∩ o a ∈ M) : A ∈ M := by
  obtain ⟨p, hp, q, hq, h1, h2⟩ := hs
  obtain ⟨X, S, hX, hVX, hkX, he⟩ := hE {x | x ∈ Vk k ∧ x ∈ A} fun x hx => hx.1
  have hW : D Trans fun M R v => Sat M R p (cons (v 0) (cons (v 1) fun _ => v 3)) := by
    refine (D.sat p fun n => match n with | 0 => 0 | 1 => 1 | _ + 2 => 3).congr fun M R _ v _ => ?_
    have : (fun n => v (match n with | 0 => 0 | 1 => 1 | _ + 2 => 3)) = cons (v 0) (cons (v 1) fun _ => v 3) := by
      funext n; rcases n with _ | _ | n <;> rfl
    rw [this]
  have hD : D Trans fun M R v => ∀ a ∈ M, OrdM M a → ∃ x ∈ M, (∀ z ∈ M, (z ∈ x ↔ z ∈ a ∧ z ∈ R)) ∧
      ∃ w ∈ M, Sat M R p (cons w (cons x fun _ => v 0)) :=
    D.all ((D.ord 0).imp (D.ex (((D.mem 0 1).iff ((D.mem 0 2).and (D.pred 0))).all.and (D.ex hW))))
  have h3 := (transfer he hD vk_trans hX hVX (v := fun _ => q) fun _ => hq).1 (by
    intro a ha hao
    obtain ⟨b, hb, rfl⟩ := ord_vk ha hao
    have hx : A ∩ o b ∈ Vk k := vk_sub hb fun z hz => (ZFSet.mem_inter.1 hz).2
    obtain ⟨w, hw, h4⟩ := h2 _ (h b hb) hx
    refine ⟨_, hx, fun z hz => ?_, w, hw, ?_⟩
    · rw [ZFSet.mem_inter]
      constructor
      · rintro ⟨h5, h6⟩; exact ⟨h6, hz, h5⟩
      · rintro ⟨h5, _, h6⟩; exact ⟨h6, h5⟩
    · exact (abs0 vk_trans p hp _ (cons_mem hw (cons_mem hx fun _ => hq))).2 h4)
  obtain ⟨x, hx, h4, w, hw, h5⟩ := h3 (o k) hkX (ord_o k)
  have h6 : x = A := by
    ext z
    constructor
    · intro hz
      have hzX := hX _ hx _ hz
      obtain ⟨h7, h8⟩ := (h4 z hzX).1 hz
      obtain ⟨b, hb, rfl⟩ := mem_o.1 h7
      exact ((pred_iff hX hVX he (vk_sub hb fun _ h => h)).2 h8).2
    · intro hz
      obtain ⟨b, hb, rfl⟩ := mem_o.1 (hA hz)
      have hbV : o b ∈ Vk k := vk_sub hb fun _ h => h
      exact (h4 _ (hVX hbV)).2 ⟨o_mem.2 hb, (pred_iff hX hVX he hbV).1 ⟨hbV, hz⟩⟩
  subst h6
  exact h1 x w ((abs0 hX p hp _ (cons_mem hw (cons_mem hx fun _ => hVX hq))).1 h5)

/-- The branch property in the universe. -/
theorem branch {k : Or} (hk : Order.IsSuccLimit k) (hE : Extension k) : BranchIn univ k := by
  intro T _ hT
  obtain ⟨X, S, hX, hVX, hkX, he⟩ := hE {x | x ∈ Vk k ∧ x ∈ T} fun x hx => hx.1
  have hD : D TP fun M R _ => ∀ a ∈ M, OrdM M a → ∃ x ∈ M, (∀ z ∈ M, z ∈ x → z ∈ a) ∧
      ∀ b ∈ M, b ∈ a → ∃ y ∈ M, (∀ z ∈ M, (z ∈ y ↔ z ∈ x ∧ z ∈ b)) ∧ ∃ q ∈ M, q = ZFSet.pair b y ∧ q ∈ R :=
    D.all ((D.ord 0).imp (D.ex (((D.mem 0 1).imp (D.mem 0 2)).all.and
      ((D.mem 0 2).imp (D.ex (((D.mem 0 1).iff ((D.mem 0 3).and (D.mem 0 2))).all.and
        (D.ex ((D.pair 2 1 0).and (D.pred 0)))))).all)))
  have hXP := x_tp hk hX hVX he
  have h0 : (∅ : ZFSet.{0}) ∈ Vk k := by
    change ZFSet.rank ∅ < k
    rw [ZFSet.rank_empty]; exact hk.bot_lt
  have h3 := (transfer he hD (vk_tp hk) hXP hVX (v := fun _ => ∅) fun _ => h0).1 (by
    intro a ha hao
    obtain ⟨b, hb, rfl⟩ := ord_vk ha hao
    obtain ⟨x, hx, h1⟩ := hT.1 b hb
    refine ⟨x, vk_sub hb hx, fun z _ hz => hx hz, fun c _ hc => ?_⟩
    obtain ⟨d, hd, rfl⟩ := mem_o.1 hc
    have hdk := hd.trans hb
    have hy : x ∩ o d ∈ Vk k := vk_sub hdk fun z hz => (ZFSet.mem_inter.1 hz).2
    refine ⟨_, hy, fun z _ => ZFSet.mem_inter, _, pair_mem (vk_tp hk) (vk_sub hdk fun _ h => h) hy, rfl, ?_, ?_⟩
    · exact pair_mem (vk_tp hk) (vk_sub hdk fun _ h => h) hy
    · exact hT.2 b hb d hd x hx h1)
  obtain ⟨x, hx, h4, h5⟩ := h3 (o k) hkX (ord_o k)
  refine ⟨x, mem_univ _, fun z hz => h4 z (hX _ hx _ hz) hz, fun a ha => ?_⟩
  have haV : o a ∈ Vk k := vk_sub ha fun _ h => h
  obtain ⟨y, hy, h6, q, _, rfl, h7⟩ := h5 (o a) (hVX haV) (o_mem.2 ha)
  have h8 : y = x ∩ o a := by
    ext z
    rw [ZFSet.mem_inter]
    constructor
    · intro hz; exact (h6 z (hX _ hy _ hz)).1 hz
    · intro hz; exact (h6 z (hX _ hx _ hz.1)).2 hz
  have hyV : y ∈ Vk k := by rw [h8]; exact vk_sub ha fun z hz => (ZFSet.mem_inter.1 hz).2
  have h9 := ((pred_iff hX hVX he (pair_mem (vk_tp hk) haV hyV)).2 h7).2
  rwa [h8] at h9

theorem regular {c : Cardinal.{0}} (hc : c.IsRegular) (M : Set ZFSet.{0}) : RegularIn M c.ord := by
  intro n hn F _ hF
  obtain ⟨b, hb, h⟩ := bdd (d := c.ord) (F '' Iio n) (by
    refine mk_image_le.trans_lt ?_
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_lt, hc.cof_ord]
    exact Cardinal.lt_ord.1 hn) (by rintro _ ⟨x, hx, rfl⟩; exact hF x hx)
  exact ⟨b, hb, fun x hx => h _ ⟨x, hx, rfl⟩⟩

theorem strongLimit {c : Cardinal.{0}} (hc : ∀ x < c, 2 ^ x < c) (M : Set ZFSet.{0}) : StrongLimitIn M c.ord := by
  rintro n hn ⟨f, _, h1, h2⟩
  choose x _ hx1 hx2 using fun b : Iio c.ord => h2 b.1 b.2
  have h3 : #(Iio c.ord) ≤ #(Set (Iio n)) := by
    refine mk_le_of_injective (f := fun b => {z : Iio n | o z.1 ∈ x b}) fun b b' hb => ?_
    have h4 : x b = x b' := by
      ext z
      constructor
      · intro hz
        obtain ⟨a, ha, rfl⟩ := mem_o.1 (hx1 b hz)
        exact (Set.ext_iff.1 hb ⟨a, ha⟩).1 hz
      · intro hz
        obtain ⟨a, ha, rfl⟩ := mem_o.1 (hx1 b' hz)
        exact (Set.ext_iff.1 hb ⟨a, ha⟩).2 hz
    have h5 := hx2 b
    rw [h4] at h5
    exact Subtype.ext (o_inj (h1 _ _ _ h5 (hx2 b')))
  rw [Cardinal.mk_set, Cardinal.mk_Iio_ordinal, Cardinal.mk_Iio_ordinal, Cardinal.card_ord,
    ← Cardinal.lift_two_power, Cardinal.lift_le] at h3
  exact absurd (hc _ (Cardinal.lt_ord.1 hn)) (not_lt.2 h3)

theorem main :
    ∀ c : Cardinal.{0}, ℵ₀ < c → c.IsRegular → (∀ x < c, 2 ^ x < c) →
      (∀ M, Trans M → RegularIn M c.ord ∧ StrongLimitIn M c.ord) ∧
      (Extension c.ord →
        BranchIn Set.univ c.ord ∧
        ∀ M, Trans M → LocallySigma1 M c.ord →
          (∀ A, A ⊆ c.ord.toZFSet → (∀ a < c.ord, A ∩ a.toZFSet ∈ M) → A ∈ M) ∧ BranchIn M c.ord) := by
  intro c _ hr hs
  have hk : Order.IsSuccLimit c.ord := Cardinal.isSuccLimit_ord hr.aleph0_le
  refine ⟨fun M _ => ⟨regular hr M, strongLimit hs M⟩, fun hE => ⟨branch hk hE, fun M hM hs1 =>
    ⟨fun A hA h => no_fresh hE hs1 hA h, fun T hTM hT => ?_⟩⟩⟩
  obtain ⟨B, _, hB, h1⟩ := branch hk hE T (mem_univ _) hT
  exact ⟨B, no_fresh hE hs1 hB fun a ha => (of_pair_mem hM (hM _ hTM _ (h1 a ha))).2, hB, h1⟩

end OMA.P_mo_487284

theorem OMA.solution : type_of% @OMA.S_mo_487284.main := by
  exact OMA.P_mo_487284.main
