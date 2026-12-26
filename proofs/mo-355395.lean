import OMAStatements.S_mo_355395
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_355395

deriving instance Countable for Fm

def ren : Fm → (ℕ → ℕ) → Fm
  | .app i j k, r => .app (r i) (r j) (r k)
  | .add i j k, r => .add (r i) (r j) (r k)
  | .mul i j k, r => .mul (r i) (r j) (r k)
  | .memX i, r => .memX (r i)
  | .memY i, r => .memY (r i)
  | .neg p, r => .neg (ren p r)
  | .and p q, r => .and (ren p r) (ren q r)
  | .all p, r => .all (ren p (fun n => Nat.casesOn n 0 (fun m => r m + 1)))

theorem sat_ren (X Y : Set R) (p : Fm) : ∀ (r : ℕ → ℕ) (v : ℕ → R),
    Sat X Y (ren p r) v ↔ Sat X Y p (fun i => v (r i)) := by
  induction p with
  | all p ih =>
    intro r v
    simp only [ren, Sat, ih]
    refine forall_congr' fun x => ?_
    have : (fun i => cons x v (Nat.casesOn i 0 (fun m => r m + 1))) = cons x (fun i => v (r i)) := by
      funext i; cases i <;> rfl
    exact iff_of_eq (congrArg _ this)
  | neg p ih => intro r v; simp only [ren, Sat, ih]
  | and p q ih ih' => intro r v; simp only [ren, Sat, ih, ih']
  | _ => intro r v; simp only [ren, Sat]

/-- variables and constants -/
def V (t : (ℕ → R) → R) : Prop := (∃ i, t = fun v => v i) ∨ ∃ c, t = fun _ => c

theorem V.var (i : ℕ) : V (fun v => v i) := Or.inl ⟨i, rfl⟩
theorem V.const (c : R) : V (fun _ => c) := Or.inr ⟨c, rfl⟩
theorem V.subst {t} (h : V t) {s : ℕ → (ℕ → R) → R} (hs : ∀ i, V (s i)) :
    V (fun v => t (fun j => s j v)) := by
  rcases h with ⟨i, rfl⟩ | ⟨c, rfl⟩
  · exact hs i
  · exact V.const c

def Df (P : Set R → Set R → (ℕ → R) → Prop) : Prop :=
  ∃ (p : Fm) (t : ℕ → (ℕ → R) → R), (∀ i, V (t i)) ∧
    ∀ X Y v, P X Y v ↔ Sat X Y p (fun i => t i v)

theorem Df.congr {P Q} (h : Df P) (e : ∀ X Y v, Q X Y v ↔ P X Y v) : Df Q := by
  obtain ⟨p, t, ht, h⟩ := h
  exact ⟨p, t, ht, fun X Y v => (e X Y v).trans (h X Y v)⟩

theorem Df.subst {P} (h : Df P) {s : ℕ → (ℕ → R) → R} (hs : ∀ i, V (s i)) :
    Df (fun X Y v => P X Y (fun i => s i v)) := by
  obtain ⟨p, t, ht, h⟩ := h
  exact ⟨p, fun i v => t i (fun j => s j v), fun i => (ht i).subst hs, fun X Y v => h X Y _⟩

theorem Df.not {P} (h : Df P) : Df (fun X Y v => ¬ P X Y v) := by
  obtain ⟨p, t, ht, h⟩ := h
  exact ⟨.neg p, t, ht, fun X Y v => not_congr (h X Y v)⟩

theorem Df.and {P Q} (h : Df P) (h' : Df Q) : Df (fun X Y v => P X Y v ∧ Q X Y v) := by
  obtain ⟨p, t, ht, h⟩ := h
  obtain ⟨q, u, hu, h'⟩ := h'
  refine ⟨.and (ren p (fun i => 2 * i)) (ren q (fun i => 2 * i + 1)),
    fun i => if i % 2 = 0 then t (i / 2) else u (i / 2), fun i => ?_, fun X Y v => ?_⟩
  · dsimp only; split_ifs
    · exact ht _
    · exact hu _
  · have e1 : ∀ i, (2 * i + 1) / 2 = i := by intro i; omega
    have e2 : ∀ i, (2 * i + 1) % 2 = 1 := by intro i; omega
    simp [Sat, sat_ren, h, h', e1, e2]

theorem Df.imp {P Q} (h : Df P) (h' : Df Q) : Df (fun X Y v => P X Y v → Q X Y v) :=
  (h.and h'.not).not.congr fun X Y v => by tauto
theorem Df.or {P Q} (h : Df P) (h' : Df Q) : Df (fun X Y v => P X Y v ∨ Q X Y v) :=
  (h.not.and h'.not).not.congr fun X Y v => by tauto
theorem Df.iff {P Q} (h : Df P) (h' : Df Q) : Df (fun X Y v => P X Y v ↔ Q X Y v) :=
  ((h.imp h').and (h'.imp h)).congr fun X Y v => by tauto

theorem Df.all {P : Set R → Set R → (ℕ → R) → R → Prop}
    (h : Df (fun X Y v => P X Y (fun i => v (i + 1)) (v 0))) :
    Df (fun X Y v => ∀ x, P X Y v x) := by
  obtain ⟨p, t, ht, h⟩ := h
  have : ∀ i, ∃ (r : ℕ) (u : (ℕ → R) → R), V u ∧
      ∀ (x : R) (v : ℕ → R) (w : ℕ → R), w i = u v → t i (cons x v) = cons x w r := by
    intro i
    rcases ht i with ⟨j, e⟩ | ⟨c, e⟩
    · cases j with
      | zero => exact ⟨0, _, V.var 0, fun x v w _ => by rw [e]; rfl⟩
      | succ j => exact ⟨i + 1, _, V.var j, fun x v w hw => by rw [e]; exact hw.symm⟩
    · exact ⟨i + 1, _, V.const c, fun x v w hw => by rw [e]; exact hw.symm⟩
  choose r u hu hr using this
  refine ⟨.all (ren p r), u, hu, fun X Y v => forall_congr' fun x => ?_⟩
  rw [sat_ren]
  refine (h X Y (cons x v)).trans (iff_of_eq (congrArg _ ?_))
  funext i
  exact hr i x v _ rfl

theorem Df.ex {P : Set R → Set R → (ℕ → R) → R → Prop}
    (h : Df (fun X Y v => P X Y (fun i => v (i + 1)) (v 0))) :
    Df (fun X Y v => ∃ x, P X Y v x) :=
  (Df.all (P := fun X Y v x => ¬ P X Y v x) h.not).not.congr fun X Y v => by simp
theorem Df.allN {P : Set R → Set R → (ℕ → R) → ℕ → Prop}
    (h : Df (fun X Y v => P X Y (fun i => v (i + 1)) (v 0 0))) :
    Df (fun X Y v => ∀ n, P X Y v n) :=
  (Df.all (P := fun X Y v x => P X Y v (x 0)) h).congr fun X Y v =>
    ⟨fun h x => h _, fun h n => h (fun _ => n)⟩
theorem Df.exN {P : Set R → Set R → (ℕ → R) → ℕ → Prop}
    (h : Df (fun X Y v => P X Y (fun i => v (i + 1)) (v 0 0))) :
    Df (fun X Y v => ∃ n, P X Y v n) :=
  (Df.allN (P := fun X Y v x => ¬ P X Y v x) h.not).not.congr fun X Y v => by simp

theorem Df.memX {a} (h : V a) : Df (fun X _ v => a v ∈ X) :=
  ⟨.memX 0, fun _ => a, fun _ => h, fun _ _ _ => Iff.rfl⟩
theorem Df.memY {a} (h : V a) : Df (fun _ Y v => a v ∈ Y) :=
  ⟨.memY 0, fun _ => a, fun _ => h, fun _ _ _ => Iff.rfl⟩
theorem Df.atom {a b c} (ha : V a) (hb : V b) (hc : V c) : Df (fun _ _ v => a v (b v 0) = c v 0) :=
  ⟨.app 0 1 2, fun i => if i = 0 then a else if i = 1 then b else c,
    fun i => by dsimp only; split_ifs <;> assumption, fun _ _ _ => by simp [Sat]⟩

/-- definable numbers -/
def NT (f : (ℕ → R) → ℕ) : Prop := Df (fun _ _ v => f (fun i => v (i + 1)) = v 0 0)

theorem NT.weak {f} (h : NT f) : NT (fun v => f (fun i => v (i + 1))) :=
  (Df.subst h (s := fun i v => v (if i = 0 then 0 else i + 1)) (fun i => V.var _)).congr
    fun X Y v => by simp
theorem NT.const (n : ℕ) : NT (fun _ => n) :=
  Df.atom (V.const (fun _ => n)) (V.var 0) (V.var 0)
theorem Df.eq {f g} (hf : NT f) (hg : NT g) : Df (fun _ _ v => f v = g v) :=
  (Df.exN (P := fun _ _ v n => f v = n ∧ g v = n) (Df.and hf hg)).congr
    fun X Y v => by simp [eq_comm]
theorem NT.app {a f} (ha : V a) (hf : NT f) : NT (fun v => a v (f v)) := by
  refine (Df.exN (P := fun _ _ v n => f (fun i => v (i + 1)) = n ∧
    a (fun i => v (i + 1)) n = v 0 0) (Df.and hf.weak ?_)).congr fun X Y v => by simp
  exact Df.atom (a := fun v => a (fun i => v (i + 1 + 1)))
    (ha.subst (s := fun i v => v (i + 1 + 1)) fun i => V.var _) (V.var 0) (V.var 1)
theorem NT.pair {f g} (hf : NT f) (hg : NT g) : NT (fun v => Nat.pair (f v) (g v)) := by
  refine ((Df.eq hf.weak (NT.app (V.const fun n => n.unpair.1) (NT.app (V.var 0) (NT.const 0)))).and
    (Df.eq hg.weak (NT.app (V.const fun n => n.unpair.2)
      (NT.app (V.var 0) (NT.const 0))))).congr fun X Y v => ?_
  constructor
  · intro h; simp only [← h, Nat.unpair_pair, and_self]
  · rintro ⟨h, h'⟩
    show Nat.pair _ _ = _
    rw [h, h', Nat.pair_unpair]
theorem NT.bin (h : ℕ → ℕ → ℕ) {f g} (hf : NT f) (hg : NT g) : NT (fun v => h (f v) (g v)) := by
  have := NT.app (V.const fun n => h n.unpair.1 n.unpair.2) (hf.pair hg)
  simpa only [Nat.unpair_pair] using this
theorem NT.add {f g} (hf : NT f) (hg : NT g) : NT (fun v => f v + g v) := NT.bin (· + ·) hf hg
theorem NT.mul {f g} (hf : NT f) (hg : NT g) : NT (fun v => f v * g v) := NT.bin (· * ·) hf hg
theorem NT.div {f g} (hf : NT f) (hg : NT g) : NT (fun v => f v / g v) := NT.bin (· / ·) hf hg
theorem NT.mod {f g} (hf : NT f) (hg : NT g) : NT (fun v => f v % g v) := NT.bin (· % ·) hf hg
theorem NT.ite {p : (ℕ → R) → Prop} [∀ v, Decidable (p v)] {f g} (hp : Df (fun _ _ v => p v))
    (hf : NT f) (hg : NT g) : NT (fun v => if p v then f v else g v) := by
  have hp' : Df (fun _ _ v => p (fun i => v (i + 1))) :=
    hp.subst (s := fun i v => v (i + 1)) fun i => V.var _
  refine ((hp'.imp hf).and (hp'.not.imp hg)).congr fun X Y v => ?_
  dsimp only
  split_ifs with h <;> simp [h]

theorem sigma_of {Q : Set R → Set R → R → Prop} (h : Df (fun X Y v => Q X Y (v 0))) {A : Set R}
    (hA : ∀ x, x ∈ A ↔ ∃ X, ∀ Y, Q X Y x) : Sigma22 A := by
  obtain ⟨p, t, ht, h⟩ := h
  have : ∀ i, ∃ (r : ℕ) (c : R), ∀ (x : R) (w : ℕ → R), w i = c → t i (fun _ => x) = cons x w r := by
    intro i
    rcases ht i with ⟨j, e⟩ | ⟨c, e⟩
    · exact ⟨0, 0, fun x w _ => by rw [e]; rfl⟩
    · exact ⟨i + 1, c, fun x w hw => by rw [e]; exact hw.symm⟩
  choose r c hr using this
  refine ⟨ren p r, c, fun x => (hA x).trans (exists_congr fun X => forall_congr' fun Y => ?_)⟩
  rw [sat_ren]
  refine (h X Y (fun _ => x)).trans (iff_of_eq (congrArg _ ?_))
  funext i
  exact hr i x _ rfl

theorem sigma_to {A : Set R} (h : Sigma22 A) : ∃ Q : Set R → Set R → R → Prop,
    (∀ s, V s → Df (fun X Y v => Q X Y (s v))) ∧ ∀ x, x ∈ A ↔ ∃ X, ∀ Y, Q X Y x := by
  obtain ⟨p, c, h⟩ := h
  refine ⟨fun X Y x => Sat X Y p (cons x c), fun s hs =>
    ⟨p, fun i => Nat.casesOn i s (fun j _ => c j), ?_, fun X Y v => ?_⟩, h⟩
  · intro i; cases i
    · exact hs
    · exact V.const _
  · refine iff_of_eq (congrArg (Sat X Y p) ?_)
    funext i; cases i <;> rfl

theorem graphs : Df (fun _ _ v => v 0 = join (v 1) 0) ∧ Df (fun _ _ v => v 0 = join (v 1) 1) ∧
    Df (fun _ _ v => v 0 = join (join (v 1) 0) (join (v 1) 1)) ∧
    Df (fun _ _ v => v 0 = join (join (v 1) 1) (join (v 1) 0)) := by
  simp only [funext_iff, join]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  repeat' with_reducible first
    | exact NT.const _
    | refine Df.allN ?_
    | refine Df.eq ?_ ?_
    | refine NT.ite ?_ ?_ ?_
    | refine NT.mod ?_ ?_
    | refine NT.div ?_ ?_
    | refine NT.app (V.var _) ?_
    | refine NT.app (V.const _) ?_

/-! universal set -/
noncomputable def code : Fm → ℕ := (Countable.exists_injective_nat Fm).choose
theorem code_inj : Function.Injective code := (Countable.exists_injective_nat Fm).choose_spec
instance : Nonempty Fm := ⟨.memX 0⟩
noncomputable def dc : ℕ → Fm := Function.invFun code
theorem dc_code (p : Fm) : dc (code p) = p := Function.leftInverse_invFun code_inj p

noncomputable def tab : Fm → ℕ × ℕ × ℕ × ℕ
  | .app i j k => (0, i + 1, j + 1, k + 1)
  | .add i j k => (1, i + 1, j + 1, k + 1)
  | .mul i j k => (2, i + 1, j + 1, k + 1)
  | .memX i => (3, i + 1, 0, 0)
  | .memY i => (4, i + 1, 0, 0)
  | .neg p => (5, code p, 0, 0)
  | .and p q => (6, code p, code q, 0)
  | .all p => (7, code p, 0, 0)
noncomputable def tg (n : ℕ) : ℕ := (tab (dc n)).1
noncomputable def ti (n : ℕ) : ℕ := (tab (dc n)).2.1
noncomputable def tj (n : ℕ) : ℕ := (tab (dc n)).2.2.1
noncomputable def tk (n : ℕ) : ℕ := (tab (dc n)).2.2.2

/-- node and assignment coded by a real -/
abbrev nd (w : R) : ℕ := w (Nat.pair 0 0)
def tl (w : R) : ℕ → R := fun i n => w (Nat.pair (i + 1) n)
def mk (e : ℕ) (v : ℕ → R) : R := fun m => Nat.casesOn m.unpair.1 e (fun i => v i m.unpair.2)
theorem nd_mk (e v) : nd (mk e v) = e := by simp [nd, mk]
theorem tl_mk (e v) : tl (mk e v) = v := by funext i n; simp [tl, mk]

def T (X S : Set R) : Prop := ∀ w : R,
  (tg (nd w) = 0 → (w ∈ S ↔ w (Nat.pair (ti (nd w)) (w (Nat.pair (tj (nd w)) 0)))
    = w (Nat.pair (tk (nd w)) 0))) ∧
  (tg (nd w) = 1 → (w ∈ S ↔ w (Nat.pair (ti (nd w)) 0) + w (Nat.pair (tj (nd w)) 0)
    = w (Nat.pair (tk (nd w)) 0))) ∧
  (tg (nd w) = 2 → (w ∈ S ↔ w (Nat.pair (ti (nd w)) 0) * w (Nat.pair (tj (nd w)) 0)
    = w (Nat.pair (tk (nd w)) 0))) ∧
  (tg (nd w) = 3 → (w ∈ S ↔ ∀ x : R, (∀ n, x n = w (Nat.pair (ti (nd w)) n)) → x ∈ X)) ∧
  (tg (nd w) = 4 → (w ∈ S ↔ ∀ u : R, nd u = code (.memY 0) →
    (∀ n, u (Nat.pair 1 n) = w (Nat.pair (ti (nd w)) n)) → u ∈ S)) ∧
  (tg (nd w) = 5 → (w ∈ S ↔ ∀ u : R, nd u = ti (nd w) →
    (∀ i n, u (Nat.pair (i + 1) n) = w (Nat.pair (i + 1) n)) → ¬ u ∈ S)) ∧
  (tg (nd w) = 6 → (w ∈ S ↔ ∀ u : R, (∀ i n, u (Nat.pair (i + 1) n) = w (Nat.pair (i + 1) n)) →
    (nd u = ti (nd w) → u ∈ S) ∧ (nd u = tj (nd w) → u ∈ S))) ∧
  (tg (nd w) = 7 → (w ∈ S ↔ ∀ u : R, nd u = ti (nd w) →
    (∀ i n, u (Nat.pair (i + 1 + 1) n) = w (Nat.pair (i + 1) n)) → u ∈ S))

def Un (b : ℕ) (X S : Set R) (z : R) : Prop := T X S → ∀ w : R, nd w = z (Nat.pair b 0) →
  (∀ n, w (Nat.pair 1 n) = z n) → (∀ i n, w (Nat.pair (i + 1 + 1) n) = z (Nat.pair i n)) → w ∈ S

theorem Un_df (b : ℕ) : Df (fun X S v => Un b X S (v 0)) := by
  unfold Un T nd
  repeat' with_reducible first
    | exact NT.const _
    | exact Df.memX (V.var _)
    | exact Df.memY (V.var _)
    | refine Df.and ?_ ?_
    | refine Df.iff ?_ ?_
    | refine Df.not ?_
    | refine Df.imp ?_ ?_
    | refine Df.all ?_
    | refine Df.allN ?_
    | refine Df.eq ?_ ?_
    | refine NT.pair ?_ ?_
    | refine NT.add ?_ ?_
    | refine NT.mul ?_ ?_
    | refine NT.app (V.var _) ?_
    | refine NT.app (V.const _) ?_

theorem tl_eq {u w : R} : (∀ i n, u (Nat.pair (i + 1) n) = w (Nat.pair (i + 1) n)) ↔ tl u = tl w := by
  simp only [funext_iff, tl]
theorem tl_eq' {u w : R} : (∀ i n, u (Nat.pair (i + 1 + 1) n) = w (Nat.pair (i + 1) n)) ↔
    tl u = cons (tl u 0) (tl w) := by
  simp only [funext_iff]
  constructor
  · intro h i n
    cases i with
    | zero => rfl
    | succ i => exact h i n
  · intro h i n; exact h (i + 1) n

theorem T_sat (X Y : Set R) : T X {w | Sat X Y (dc (nd w)) (tl w)} := by
  intro w
  simp only [tl_eq, tl_eq', Set.mem_setOf_eq, tg, ti, tj, tk]
  cases h : dc (nd w) with
  | app i j k => simp [tab, Sat, tl]
  | add i j k => simp [tab, Sat, tl]
  | mul i j k => simp [tab, Sat, tl]
  | memX i =>
    simp only [tab, Sat, ← funext_iff]
    simp
    exact Iff.rfl
  | memY i =>
    simp [tab, Sat]
    constructor
    · intro h u hu hn
      rw [hu, dc_code]
      have : tl u 0 = tl w i := funext hn
      simpa [Sat, this] using h
    · intro h
      have := h (mk (code (.memY 0)) (fun _ => tl w i)) (nd_mk _ _)
        (fun n => congrFun (congrFun (tl_mk (code (.memY 0)) (fun _ => tl w i)) 0) n)
      simpa [nd_mk, dc_code, tl_mk, Sat] using this
  | neg p =>
    simp [tab, Sat]
    constructor
    · intro h u hu hn
      rwa [hu, dc_code, hn]
    · intro h
      simpa [nd_mk, dc_code, tl_mk] using h (mk (code p) (tl w)) (nd_mk _ _) (tl_mk _ _)
  | and p q =>
    simp [tab, Sat]
    constructor
    · intro h u hn
      exact ⟨fun hu => by rw [hu, dc_code, hn]; exact h.1, fun hu => by rw [hu, dc_code, hn]; exact h.2⟩
    · intro h
      have h1 := (h (mk (code p) (tl w)) (tl_mk _ _)).1 (nd_mk _ _)
      have h2 := (h (mk (code q) (tl w)) (tl_mk _ _)).2 (nd_mk _ _)
      rw [nd_mk, dc_code, tl_mk] at h1 h2
      exact ⟨h1, h2⟩
  | all p =>
    simp [tab, Sat]
    constructor
    · intro h u hu hn
      rw [hu, dc_code, hn]; exact h _
    · intro h x
      have := h (mk (code p) (cons x (tl w))) (nd_mk _ _) (by rw [tl_mk]; rfl)
      rwa [nd_mk, dc_code, tl_mk] at this

theorem T_unique {X S : Set R} (h : T X S) (p : Fm) : ∀ w, nd w = code p →
    (w ∈ S ↔ Sat X {x | ∀ u : R, nd u = code (.memY 0) → (∀ n, u (Nat.pair 1 n) = x n) → u ∈ S}
      p (tl w)) := by
  induction p with
  | app i j k => intro w hw; have := (h w).1; simpa [tg, ti, tj, tk, hw, dc_code, tab, Sat, tl] using this
  | add i j k => intro w hw; have := (h w).2.1; simpa [tg, ti, tj, tk, hw, dc_code, tab, Sat, tl] using this
  | mul i j k => intro w hw; have := (h w).2.2.1; simpa [tg, ti, tj, tk, hw, dc_code, tab, Sat, tl] using this
  | memX i =>
    intro w hw; have := (h w).2.2.2.1
    simp only [← funext_iff, tg, ti, hw, dc_code, tab] at this
    rw [this trivial, Sat]
    exact ⟨fun h' => h' _ rfl, fun h' x hx => by rw [hx]; exact h'⟩
  | memY i =>
    intro w hw; have := (h w).2.2.2.2.1
    simp only [tg, ti, hw, dc_code, tab] at this
    simpa [Sat, tl] using this
  | neg p ih =>
    intro w hw; have := (h w).2.2.2.2.2.1
    simp only [tl_eq, tg, ti, hw, dc_code, tab] at this
    rw [this trivial, Sat]
    constructor
    · intro h'
      have := h' (mk (code p) (tl w)) (nd_mk _ _) (tl_mk _ _)
      rwa [ih _ (nd_mk _ _), tl_mk] at this
    · intro h' u hu hn
      rwa [ih _ hu, hn]
  | and p q ih ih' =>
    intro w hw; have := (h w).2.2.2.2.2.2.1
    simp only [tl_eq, tg, ti, tj, hw, dc_code, tab] at this
    rw [this trivial, Sat]
    constructor
    · intro h'
      have h1 := (h' (mk (code p) (tl w)) (tl_mk _ _)).1 (nd_mk _ _)
      have h2 := (h' (mk (code q) (tl w)) (tl_mk _ _)).2 (nd_mk _ _)
      rw [ih _ (nd_mk _ _), tl_mk] at h1
      rw [ih' _ (nd_mk _ _), tl_mk] at h2
      exact ⟨h1, h2⟩
    · intro h' u hn
      exact ⟨fun hu => by rw [ih _ hu, hn]; exact h'.1, fun hu => by rw [ih' _ hu, hn]; exact h'.2⟩
  | all p ih =>
    intro w hw; have := (h w).2.2.2.2.2.2.2
    simp only [tl_eq', tg, ti, hw, dc_code, tab] at this
    rw [this trivial, Sat]
    constructor
    · intro h' x
      have := h' (mk (code p) (cons x (tl w))) (nd_mk _ _) (by rw [tl_mk]; rfl)
      rwa [ih _ (nd_mk _ _), tl_mk] at this
    · intro h' u hu hn
      rw [ih _ hu, hn]; exact h' _

def U (b : ℕ) : Set R := {z | ∃ X, ∀ S, Un b X S z}
theorem U_sigma (b : ℕ) : Sigma22 (U b) := sigma_of (Un_df b) fun _ => Iff.rfl

theorem U_spec (b : ℕ) (p : Fm) (z : R) (hz : z (Nat.pair b 0) = code p) :
    z ∈ U b ↔ ∃ X, ∀ Y, Sat X Y p (cons z (fun i n => z (Nat.pair i n))) := by
  refine exists_congr fun X => ?_
  constructor
  · intro h Y
    have := h _ (T_sat X Y) (mk (code p) (cons z (fun i n => z (Nat.pair i n))))
      (by rw [nd_mk, hz])
      (fun n => congrFun (congrFun (tl_mk (code p) (cons z (fun i n => z (Nat.pair i n)))) 0) n)
      (fun i n => congrFun (congrFun (tl_mk (code p) (cons z (fun i n => z (Nat.pair i n)))) (i+1)) n)
    simpa only [Set.mem_setOf_eq, nd_mk, dc_code, tl_mk] using this
  · intro h S hS w h1 h2 h3
    rw [T_unique hS p w (h1.trans hz)]
    have : tl w = cons z (fun i n => z (Nat.pair i n)) := by
      funext i n
      cases i with
      | zero => exact h2 n
      | succ i => exact h3 i n
    rw [this]; exact h _

theorem diag {P Q : Set R} (hP : Sigma22 P) (hQ : Sigma22 Q) :
    ∃ z, (z ∈ U 0 ↔ z ∈ P) ∧ (z ∈ U 1 ↔ z ∈ Q) := by
  obtain ⟨p, c, hp⟩ := hP
  obtain ⟨q, d, hq⟩ := hQ
  let p' := ren p (fun i => if i = 0 then 0 else 2 * i + 1)
  let q' := ren q (fun i => if i = 0 then 0 else 2 * i + 2)
  let r : ℕ → R := fun i => if i = 0 then fun _ => code p' else if i = 1 then fun _ => code q' else
    if i % 2 = 0 then c (i / 2 - 1) else d (i / 2 - 1)
  let z : R := fun m => r m.unpair.1 m.unpair.2
  have hz : (fun i n => z (Nat.pair i n)) = r := by funext i n; simp [z]
  have z0 : z (Nat.pair 0 0) = code p' := by simp [z, r]
  have z1 : z (Nat.pair 1 0) = code q' := by simp [z, r]
  refine ⟨z, ?_, ?_⟩
  · rw [U_spec 0 p' z z0, hp, hz]
    refine exists_congr fun X => forall_congr' fun Y => (sat_ren _ _ _ _ _).trans ?_
    refine iff_of_eq (congrArg _ ?_)
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      have : (if i + 1 = 0 then 0 else 2 * (i + 1) + 1) = (2 * i + 2) + 1 := by simp; ring
      rw [this]
      show r (2 * i + 2) = c i
      have e : (2 * i + 2) / 2 - 1 = i := by omega
      simp [r, e]
  · rw [U_spec 1 q' z z1, hq, hz]
    refine exists_congr fun X => forall_congr' fun Y => (sat_ren _ _ _ _ _).trans ?_
    refine iff_of_eq (congrArg _ ?_)
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      have : (if i + 1 = 0 then 0 else 2 * (i + 1) + 2) = (2 * i + 3) + 1 := by simp; ring
      rw [this]
      show r (2 * i + 3) = d i
      have e : (2 * i + 3) / 2 - 1 = i := by omega
      have e' : (2 * i + 3) % 2 = 1 := by omega
      simp [r, e, e']

/-! reduction -/
theorem join_inj {x y x' y' : R} (h : join x y = join x' y') : x = x' ∧ y = y' := by
  constructor
  · funext n; simpa [join] using congrFun h (2 * n)
  · funext n
    have e1 : (2 * n + 1) / 2 = n := by omega
    have e2 : (2 * n + 1) % 2 = 1 := by omega
    simpa [join, e1, e2] using congrFun h (2 * n + 1)

theorem pre {A : Set R} (hA : Sigma22 A) {g : R → R} (hg : Df (fun _ _ v => v 0 = g (v 1))) :
    Sigma22 (g ⁻¹' A) := by
  obtain ⟨Q, h, e⟩ := sigma_to hA
  exact sigma_of (Q := fun X Y x => ∀ y, y = g x → Q X Y y)
    (Df.all (P := fun X Y v y => y = g (v 0) → Q X Y y) (hg.imp (h _ (V.var 0))))
    fun x => by simp [e]

def Cs (A B : Set R) : Set R := {w | ∃ z, (w = join z 0 ∧ z ∈ A) ∨ (w = join z 1 ∧ z ∈ B)}
theorem ne01 : (0 : R) ≠ 1 := fun h => by simpa using congrFun h 0
theorem Cs0 {A B z} : join z 0 ∈ Cs A B ↔ z ∈ A := by
  constructor
  · rintro ⟨y, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · rwa [(join_inj h).1]
    · exact absurd (join_inj h).2 ne01
  · exact fun h => ⟨z, Or.inl ⟨rfl, h⟩⟩
theorem Cs1 {A B z} : join z 1 ∈ Cs A B ↔ z ∈ B := by
  constructor
  · rintro ⟨y, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · exact absurd (join_inj h).2.symm ne01
    · rwa [(join_inj h).1]
  · exact fun h => ⟨z, Or.inr ⟨rfl, h⟩⟩

theorem swap01 {g : R → R} (h : Df (fun _ _ v => v 0 = g (v 1))) : Df (fun _ _ v => v 1 = g (v 0)) :=
  h.subst (s := fun i v => v (if i = 0 then 1 else 0)) fun i => V.var _

theorem Cs_sigma {A B : Set R} (hA : Sigma22 A) (hB : Sigma22 B) : Sigma22 (Cs A B) := by
  obtain ⟨P, h, e⟩ := sigma_to hA
  obtain ⟨Q, h', e'⟩ := sigma_to hB
  refine sigma_of (Q := fun X Y w => ∃ z, (w = join z 0 ∧ P X Y z) ∨ (w = join z 1 ∧ Q X Y z))
    (Df.ex (P := fun X Y v z => (v 0 = join z 0 ∧ P X Y z) ∨ (v 0 = join z 1 ∧ Q X Y z))
      (((swap01 (g := fun z => join z 0) graphs.1).and (h _ (V.var 0))).or
      ((swap01 (g := fun z => join z 1) graphs.2.1).and (h' _ (V.var 0))))) fun w => ?_
  constructor
  · rintro ⟨z, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · obtain ⟨X, hX⟩ := (e z).1 h'
      exact ⟨X, fun Y => ⟨z, Or.inl ⟨h, hX Y⟩⟩⟩
    · obtain ⟨X, hX⟩ := (e' z).1 h'
      exact ⟨X, fun Y => ⟨z, Or.inr ⟨h, hX Y⟩⟩⟩
  · rintro ⟨X, hX⟩
    obtain ⟨z, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := hX ∅
    · refine ⟨z, Or.inl ⟨rfl, (e z).2 ⟨X, fun Y => ?_⟩⟩⟩
      obtain ⟨y, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := hX Y
      · rwa [(join_inj h).1]
      · exact absurd (join_inj h).2 ne01
    · refine ⟨z, Or.inr ⟨rfl, (e' z).2 ⟨X, fun Y => ?_⟩⟩⟩
      obtain ⟨y, ⟨h, h'⟩ | ⟨h, h'⟩⟩ := hX Y
      · exact absurd (join_inj h).2.symm ne01
      · rwa [(join_inj h).1]

theorem Cs_pi {A B : Set R} (hA : Pi22 A) (hB : Pi22 B) : Pi22 (Cs A B) := by
  obtain ⟨P, h, e⟩ := sigma_to hA
  obtain ⟨Q, h', e'⟩ := sigma_to hB
  refine sigma_of (Q := fun X Y w => ∀ z, (w = join z 0 → P X Y z) ∧ (w = join z 1 → Q X Y z))
    (Df.all (P := fun X Y v z => (v 0 = join z 0 → P X Y z) ∧ (v 0 = join z 1 → Q X Y z))
      (((swap01 (g := fun z => join z 0) graphs.1).imp (h _ (V.var 0))).and
      ((swap01 (g := fun z => join z 1) graphs.2.1).imp (h' _ (V.var 0))))) fun w => ?_
  constructor
  · intro hw
    by_cases h0 : ∃ z, w = join z 0
    · obtain ⟨z, rfl⟩ := h0
      obtain ⟨X, hX⟩ := (e z).1 fun h => hw (Cs0.2 h)
      exact ⟨X, fun Y y => ⟨fun h => (join_inj h).1 ▸ hX Y, fun h => absurd (join_inj h).2 ne01⟩⟩
    · by_cases h1 : ∃ z, w = join z 1
      · obtain ⟨z, rfl⟩ := h1
        obtain ⟨X, hX⟩ := (e' z).1 fun h => hw (Cs1.2 h)
        exact ⟨X, fun Y y => ⟨fun h => absurd (join_inj h).2.symm ne01, fun h => (join_inj h).1 ▸ hX Y⟩⟩
      · exact ⟨∅, fun Y y => ⟨fun h => absurd ⟨y, h⟩ h0, fun h => absurd ⟨y, h⟩ h1⟩⟩
  · rintro ⟨X, hX⟩ ⟨z, ⟨h, h'⟩ | ⟨h, h'⟩⟩
    · exact (e z).2 ⟨X, fun Y => (hX Y z).1 h⟩ h'
    · exact (e' z).2 ⟨X, fun Y => (hX Y z).2 h⟩ h'

def Red (G : Set R → Prop) : Prop := ∀ A B, G A → G B → ∃ A' B', G A' ∧ G B' ∧ A' ⊆ A ∧ B' ⊆ B ∧
  (∀ z, z ∈ A' → z ∉ B') ∧ ∀ z, z ∈ A ∨ z ∈ B → z ∈ A' ∨ z ∈ B'

theorem mem_rel {r : R → R → Prop} {x y : R} : join x y ∈ {z | ∃ x y, z = join x y ∧ r x y} ↔ r x y :=
  ⟨fun ⟨_, _, h, h'⟩ => by rwa [(join_inj h).1, (join_inj h).2], fun h => ⟨x, y, rfl, h⟩⟩

theorem red_of {G : Set R → Prop} (hC : ∀ A B, G A → G B → G (Cs A B))
    (hG : ∀ A (g : R → R), G A → Df (fun _ _ v => v 0 = g (v 1)) → G (g ⁻¹' A))
    (h : ScaleProperty G ∨ Prewellordering G ∨ Uniformization G) : Red G := by
  have h2 : Prewellordering G ∨ Uniformization G := by
    rcases h with h | h
    · refine Or.inl fun A hA => ?_
      obtain ⟨f, hf, _⟩ := h A hA
      exact ⟨f 0, hf 0⟩
    · exact h
  intro A B hA hB
  rcases h2 with h | h
  · obtain ⟨f, h1, h2⟩ := h _ (hC A B hA hB)
    refine ⟨_, _, hG _ (fun z => join (join z 0) (join z 1)) h1 graphs.2.2.1,
      hG _ (fun z => join (join z 1) (join z 0)) h2 graphs.2.2.2, ?_, ?_, ?_, ?_⟩
    · intro z hz
      have := mem_rel.1 hz
      exact Cs0.1 this.1
    · intro z hz
      have := mem_rel.1 hz
      exact Cs1.1 this.1
    · intro z hz hz'
      have a := mem_rel.1 hz
      have b := mem_rel.1 hz'
      rcases a.2 with h | h
      · exact h b.1
      · rcases b.2 with h' | h'
        · exact h' a.1
        · exact absurd h' (not_lt.2 h)
    · intro z hz
      simp only [Set.mem_preimage, mem_rel, Cs0, Cs1]
      rcases le_or_gt (f (join z 0)) (f (join z 1)) with h | h <;> tauto
  · obtain ⟨D, h1, h2, h3⟩ := h _ (hC A B hA hB)
    refine ⟨_, _, hG D (fun z => join z 0) h2 graphs.1, hG D (fun z => join z 1) h2 graphs.2.1,
      fun z hz => Cs0.1 (h1 hz), fun z hz => Cs1.1 (h1 hz), ?_, ?_⟩
    · intro z hz hz'
      have : ∃ y, join z y ∈ Cs A B := ⟨0, h1 hz⟩
      exact ne01 ((h3 z this).unique hz hz')
    · intro z hz
      have : ∃ y, join z y ∈ Cs A B := by
        rcases hz with h | h
        · exact ⟨0, Cs0.2 h⟩
        · exact ⟨1, Cs1.2 h⟩
      obtain ⟨y, hy, _⟩ := h3 z this
      obtain ⟨x, ⟨h, _⟩ | ⟨h, _⟩⟩ := h1 hy
      · rw [(join_inj h).2] at hy; exact Or.inl hy
      · rw [(join_inj h).2] at hy; exact Or.inr hy

theorem no_both (rs : Red Sigma22) (rp : Red Pi22) : False := by
  obtain ⟨A, B, hA, hB, hAU, hBU, hd, hu⟩ := rs _ _ (U_sigma 0) (U_sigma 1)
  have hA' : Pi22 Aᶜ := by
    show Sigma22 Aᶜᶜ
    rwa [compl_compl]
  have hB' : Pi22 Bᶜ := by
    show Sigma22 Bᶜᶜ
    rwa [compl_compl]
  obtain ⟨C, D, hC, hD, hCA, hDB, hd', hu'⟩ := rp _ _ hA' hB'
  have hall : ∀ z, z ∈ C ∨ z ∈ D := fun z => hu' z (by
    by_cases h : z ∈ A
    · exact Or.inr (hd z h)
    · exact Or.inl h)
  have eC : Cᶜ = D := by
    ext z
    exact ⟨fun h => (hall z).resolve_left h, fun h h' => hd' z h' h⟩
  have eD : Dᶜ = C := by rw [← eC, compl_compl]
  have sD : Sigma22 D := eC ▸ hC
  have sC : Sigma22 C := eD ▸ hD
  obtain ⟨z, h0, h1⟩ := diag sC sD
  rcases hall z with h | h
  · rcases hu z (Or.inl (h0.2 h)) with a | b
    · exact hCA h a
    · exact hd' z h (h1.1 (hBU b))
  · rcases hu z (Or.inr (h1.2 h)) with a | b
    · exact hd' z (h0.1 (hAU a)) h
    · exact hDB h b

theorem pre_pi (A : Set R) (g : R → R) (hA : Pi22 A) (hg : Df (fun _ _ v => v 0 = g (v 1))) :
    Pi22 (g ⁻¹' A) := by
  show Sigma22 (g ⁻¹' Aᶜ)
  exact pre hA hg

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_355395.main := by
  rintro ⟨hs, hp⟩
  exact OMA_Helpers.no_both
    (OMA_Helpers.red_of (fun _ _ => OMA_Helpers.Cs_sigma) (fun _ _ h hg => OMA_Helpers.pre h hg) hs)
    (OMA_Helpers.red_of (fun _ _ => OMA_Helpers.Cs_pi) OMA_Helpers.pre_pi hp)
