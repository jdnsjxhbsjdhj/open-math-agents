import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
A common pattern of the families (i, j+1) and (i+1, j) is not possible, although bad classes can be empty

The proof is uniform in `n`.  It is a port of the sibling proof; only classes with two cells in `i, i+1, j, j+1` need a point (`wn`),
and the bad classes `Bx` with the sign true can be empty (`nx`).  The rules and the certificates are new.  The reflection `t -> 1 - t` of the
ticks changes the pattern `c = false` to `c = true` and keeps the set of bad classes.
1. A direction `d x y` is read as the order of `x` and `y` at each tick (`Zo`).  Only a few cells are used; the ranges between
   them are contracted to one slot (`Lay`, `ps`).
2. Chain rules: the order of the point with third cell `k` and a second point passes from `k` to each later cell of one gap
   (`Tru`, `Tru.of_step`).  Each step has four layouts, and a propagation certificate excludes a first break.
3. The cells before `i`, between `i+1` and `j`, and after `j+1` give 27 cases.  Eight cases have `n < 10`.  In each of the
   other 19 cases the chain rules and one more certificate give a contradiction.  The kernel checks each certificate alone.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1

lemma beqf {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

def allb : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allb n f

lemma allb_spec {n : ℕ} {f : ℕ → Bool} (h : allb n f = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [allb, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact ih h.2 i h'
    · exact h.1


/-! Bit operations -/

def FT : ℕ := 1099511627775

lemma FT_tb (t : ℕ) : FT.testBit t = decide (t < 40) := by
  have : FT = 2 ^ 40 - 1 := by norm_num [FT]
  rw [this, Nat.testBit_two_pow_sub_one]

lemma lor_tb (a b t : ℕ) : (Nat.lor a b).testBit t = (a.testBit t || b.testBit t) := Nat.testBit_or ..
lemma land_tb (a b t : ℕ) : (Nat.land a b).testBit t = (a.testBit t && b.testBit t) := Nat.testBit_and ..
lemma xor_tb (a b t : ℕ) : (Nat.xor a b).testBit t = (a.testBit t ^^ b.testBit t) := Nat.testBit_xor ..
lemma shr_tb (a k t : ℕ) : (Nat.shiftRight a k).testBit t = a.testBit (k + t) := Nat.testBit_shiftRight ..
lemma shl_tb (a k t : ℕ) : (Nat.shiftLeft a k).testBit t = (decide (t ≥ k) && a.testBit (t - k)) :=
  Nat.testBit_shiftLeft ..

def cm (x : ℕ) : ℕ := Nat.xor FT (Nat.land x FT)

lemma cm_tb (x t : ℕ) : (cm x).testBit t = true ↔ t < 40 ∧ x.testBit t = false := by
  rw [cm, xor_tb, land_tb, FT_tb]
  by_cases h : t < 40 <;> simp [h]

def r1 (x k : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x k)
def l1 (x k : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x k)
def sr (x : ℕ) : ℕ := r1 (r1 (r1 (r1 (r1 (r1 x 1) 2) 4) 8) 16) 32
def sl (x : ℕ) : ℕ := l1 (l1 (l1 (l1 (l1 (l1 x 1) 2) 4) 8) 16) 32

lemma r1_dn {x k t : ℕ} (h : (r1 x k).testBit t = true) : ∃ a, t ≤ a ∧ x.testBit a = true := by
  rw [r1, lor_tb, shr_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · exact ⟨t, le_rfl, h⟩
  · exact ⟨k + t, by omega, h⟩

lemma l1_dn {x k t : ℕ} (h : (l1 x k).testBit t = true) : ∃ a, a ≤ t ∧ x.testBit a = true := by
  rw [l1, lor_tb, shl_tb, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | h
  · exact ⟨t, le_rfl, h⟩
  · exact ⟨t - k, by omega, h.2⟩

lemma sr_dn {x t : ℕ} (h : (sr x).testBit t = true) : ∃ a, t ≤ a ∧ x.testBit a = true := by
  obtain ⟨a, h1, h⟩ := r1_dn h
  obtain ⟨b, h2, h⟩ := r1_dn h
  obtain ⟨c, h3, h⟩ := r1_dn h
  obtain ⟨d, h4, h⟩ := r1_dn h
  obtain ⟨e, h5, h⟩ := r1_dn h
  obtain ⟨f, h6, h⟩ := r1_dn h
  exact ⟨f, by omega, h⟩

lemma sl_dn {x t : ℕ} (h : (sl x).testBit t = true) : ∃ a, a ≤ t ∧ x.testBit a = true := by
  obtain ⟨a, h1, h⟩ := l1_dn h
  obtain ⟨b, h2, h⟩ := l1_dn h
  obtain ⟨c, h3, h⟩ := l1_dn h
  obtain ⟨d, h4, h⟩ := l1_dn h
  obtain ⟨e, h5, h⟩ := l1_dn h
  obtain ⟨f, h6, h⟩ := l1_dn h
  exact ⟨f, by omega, h⟩

lemma r1_up {x k a : ℕ} (h : ∀ t, t ≤ a → a < t + k → x.testBit t = true) :
    ∀ t, t ≤ a → a < t + (k + k) → (r1 x k).testBit t = true := by
  intro t h1 h2
  rw [r1, lor_tb, shr_tb, Bool.or_eq_true]
  by_cases c : a < t + k
  · exact Or.inl (h t h1 c)
  · exact Or.inr (h (k + t) (by omega) (by omega))

lemma l1_up {x k a : ℕ} (h : ∀ t, a ≤ t → t < a + k → x.testBit t = true) :
    ∀ t, a ≤ t → t < a + (k + k) → (l1 x k).testBit t = true := by
  intro t h1 h2
  rw [l1, lor_tb, shl_tb, Bool.or_eq_true, Bool.and_eq_true]
  by_cases c : t < a + k
  · exact Or.inl (h t h1 c)
  · exact Or.inr ⟨decide_eq_true (by omega), h (t - k) (by omega) (by omega)⟩

lemma sr_up {x a t : ℕ} (h : x.testBit a = true) (h1 : t ≤ a) (h2 : a < 64) : (sr x).testBit t = true := by
  have h0 : ∀ t, t ≤ a → a < t + 1 → x.testBit t = true := by
    intro t h1 h2; rwa [show t = a by omega]
  exact r1_up (r1_up (r1_up (r1_up (r1_up (r1_up h0))))) t h1 (by omega)

lemma sl_up {x a t : ℕ} (h : x.testBit a = true) (h1 : a ≤ t) (h2 : t < 64) : (sl x).testBit t = true := by
  have h0 : ∀ t, a ≤ t → t < a + 1 → x.testBit t = true := by
    intro t h1 h2; rwa [show t = a by omega]
  exact l1_up (l1_up (l1_up (l1_up (l1_up (l1_up h0))))) t h1 (by omega)

/-! Finite configurations -/

/-- `Z p q t`: the order of the points `p`, `q` at tick `t`.  Point `p` has the word with the number `m p`;
the tables `U`, `D` hold for each word the slots where it is constant true or constant false. -/
def fr (RQ r a : ℕ) : ℕ := Nat.land (Nat.shiftRight RQ (36 * r + a)) 63

structure Cf (P U D : ℕ) (df im : ℕ → ℕ → Bool) (nR RQ : ℕ) (rm₀ : ℕ) (Z : ℕ → ℕ → ℕ → Bool) (m : ℕ → ℕ)
    (R : ℕ → ℕ → Prop) : Prop where
  mb : ∀ p, m p < 8
  dr : ∀ p q, p < P → q < P → df p q = true → R p q
  rs : ∀ p q, R p q → R q p
  rv : ∀ p q, R p q → ∀ t, t < 40 → Z q p t = !(Z p q t)
  tr : ∀ p q r, R p q → R q r → R p r → ∀ t, t < 40 → Z p q t = true → Z q r t = true → Z p r t = true
  fl : ∀ p q, p < P → q < P → R p q → ∃ e < 39,
    ((∀ t, t < 40 → Z p q t = decide (e < t)) ∧ U.testBit (40 * (8 * p + m p) + e) = true ∧
      D.testBit (40 * (8 * q + m q) + e) = true) ∨
    ((∀ t, t < 40 → Z p q t = decide (t ≤ e)) ∧ D.testBit (40 * (8 * p + m p) + e) = true ∧
      U.testBit (40 * (8 * q + m q) + e) = true)
  ip : ∀ p q, p < P → q < P → im p q = true → 4 ≤ m p → 4 ≤ m q
  i0 : ∀ p, p < P → rm₀.testBit (8 * p + m p) = false
  ru : ∀ r, r < nR → fr RQ r 0 < P → fr RQ r 6 < P → fr RQ r 18 < P → fr RQ r 24 < P → fr RQ r 12 < 40 → fr RQ r 30 < 40 →
    R (fr RQ r 0) (fr RQ r 6) → R (fr RQ r 18) (fr RQ r 24) → Z (fr RQ r 0) (fr RQ r 6) (fr RQ r 12) = true →
    Z (fr RQ r 18) (fr RQ r 24) (fr RQ r 30) = true

def rd (st i j : ℕ) : ℕ := Nat.land (Nat.shiftRight st (2560 * i + 40 * j)) FT
def wr (st i j x : ℕ) : ℕ := Nat.lor st (Nat.shiftLeft x (2560 * i + 40 * j))

lemma rd_tb (st i j t : ℕ) : (rd st i j).testBit t = true ↔ t < 40 ∧ st.testBit (2560 * i + 40 * j + t) = true := by
  rw [rd, land_tb, shr_tb, FT_tb, Bool.and_eq_true, decide_eq_true_eq, and_comm]

lemma wr_tb {st i j x p q t : ℕ} (hj : j < 64) (hq : q < 64) (hx : ∀ s, x.testBit s = true → s < 40)
    (h : (rd (wr st i j x) p q).testBit t = true) :
    (rd st p q).testBit t = true ∨ (p = i ∧ q = j ∧ x.testBit t = true) := by
  rw [rd_tb] at h ⊢
  obtain ⟨ht, h⟩ := h
  rw [wr, lor_tb, shl_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl ⟨ht, h⟩
  · right
    have := hx _ h2
    have e : p = i := by omega
    subst e
    have e : q = j := by omega
    subst e
    exact ⟨rfl, rfl, by rwa [Nat.add_sub_cancel_left] at h2⟩

/-- Entry of a table. -/
def en (T k : ℕ) : ℕ := Nat.land (Nat.shiftRight T (40 * k)) FT

lemma en_tb {T k t : ℕ} (ht : t < 40) (h : T.testBit (40 * k + t) = true) : (en T k).testBit t = true := by
  rw [en, land_tb, shr_tb, FT_tb, h, decide_eq_true ht]; rfl

def b1 (x k : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight x k) 1) 1

lemma b1_tb (x k : ℕ) : b1 x k = x.testBit k := by
  have h : (Nat.land (Nat.shiftRight x k) 1) = (x.testBit k).toNat := by
    apply Nat.eq_of_testBit_eq
    intro t
    rw [land_tb, shr_tb]
    rcases t with _ | t
    · cases h : x.testBit k <;> simp [h]
    · have a : (1 : ℕ).testBit (t + 1) = false := by
        rw [Nat.testBit_succ]; simp
      rw [a]
      cases x.testBit k <;> simp [Nat.testBit_succ]
  rw [b1, h]
  cases x.testBit k <;> rfl

/-- Union of the entries of point `p` that are not removed. -/
def un (T r p n : ℕ) : ℕ :=
  Nat.rec 0 (fun c y => Nat.lor y (bif b1 r c then 0 else en T (8 * p + c))) n

lemma un_tb {T r p c t : ℕ} (ht : t < 40) (hr : r.testBit c = false)
    (h : T.testBit (40 * (8 * p + c) + t) = true) : ∀ n, c < n → (un T r p n).testBit t = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    show (Nat.lor (un T r p n) (bif b1 r n then 0 else en T (8 * p + n))).testBit t = true
    rw [lor_tb, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with g | rfl
    · exact Or.inl (ih g)
    · right
      rw [b1_tb, hr, cond_false]
      exact en_tb ht h

/-- Words of point `p` that do not fit to the slots `X` (true) and `Y` (false). -/
def nr (U D p X Y n : ℕ) : ℕ :=
  Nat.rec 0 (fun c y => bif Nat.beq (Nat.lor (Nat.land (en U (8 * p + c)) X) (Nat.land (en D (8 * p + c)) Y)) 0
    then Nat.lor y (Nat.shiftLeft 1 c) else y) n

lemma one_tb (s : ℕ) : (1 : ℕ).testBit s = decide (s = 0) := by
  rcases s with _ | s
  · rfl
  · rw [Nat.testBit_succ]; simp

lemma nr_tb {U D p X Y c t : ℕ}
    (h : ((en U (8 * p + c)).testBit t = true ∧ X.testBit t = true) ∨
      ((en D (8 * p + c)).testBit t = true ∧ Y.testBit t = true)) :
    ∀ n, (nr U D p X Y n).testBit c = false := by
  intro n
  induction n with
  | zero => exact Nat.zero_testBit c
  | succ n ih =>
    show (bif Nat.beq (Nat.lor (Nat.land (en U (8 * p + n)) X) (Nat.land (en D (8 * p + n)) Y)) 0
      then Nat.lor (nr U D p X Y n) (Nat.shiftLeft 1 n) else nr U D p X Y n).testBit c = false
    cases e : Nat.beq (Nat.lor (Nat.land (en U (8 * p + n)) X) (Nat.land (en D (8 * p + n)) Y)) 0 with
    | false => exact ih
    | true =>
      rw [cond_true, lor_tb, ih, shl_tb, one_tb]
      have e := Nat.eq_of_beq_eq_true e
      by_cases g : c = n
      · subst g
        exfalso
        have := congrArg (fun z => Nat.testBit z t) e
        simp only [lor_tb, land_tb, Nat.zero_testBit] at this
        rcases h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at this <;> simp at this
      · by_cases g' : c < n
        · simp [show ¬ c ≥ n by omega]
        · simp [show c - n ≠ 0 by omega]

lemma nr_lt {U D p X Y c : ℕ} : ∀ n, (nr U D p X Y n).testBit c = true → c < n := by
  intro n
  induction n with
  | zero => intro h; rw [show nr U D p X Y 0 = 0 from rfl, Nat.zero_testBit] at h; cases h
  | succ n ih =>
    show (bif Nat.beq (Nat.lor (Nat.land (en U (8 * p + n)) X) (Nat.land (en D (8 * p + n)) Y)) 0
      then Nat.lor (nr U D p X Y n) (Nat.shiftLeft 1 n) else nr U D p X Y n).testBit c = true → _
    cases Nat.beq (Nat.lor (Nat.land (en U (8 * p + n)) X) (Nat.land (en D (8 * p + n)) Y)) 0 with
    | false => intro h; have := ih h; omega
    | true =>
      rw [cond_true, lor_tb, shl_tb, one_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      rintro (h | h)
      · have := ih h; omega
      · omega

def w8 (rm p : ℕ) : ℕ := Nat.land (Nat.shiftRight rm (8 * p)) 255
def aw (rm p x : ℕ) : ℕ := Nat.lor rm (Nat.shiftLeft x (8 * p))

lemma w8_tb {rm p c : ℕ} (h : rm.testBit (8 * p + c) = false) : (w8 rm p).testBit c = false := by
  rw [w8, land_tb, shr_tb, h]; rfl

lemma aw_tb {rm i x p c : ℕ} (hc : c < 8) (hx : ∀ s, x.testBit s = true → s < 8)
    (h : rm.testBit (8 * p + c) = false) (h' : p = i → x.testBit c = false) :
    (aw rm i x).testBit (8 * p + c) = false := by
  rw [aw, lor_tb, h, shl_tb, Bool.false_or]
  by_contra g
  rw [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at g
  have := hx _ g.2
  have e : p = i := by omega
  subst e
  rw [Nat.add_sub_cancel_left, h' rfl] at g
  exact absurd g.2 (by simp)

section run
variable {P U D : ℕ} {df im : ℕ → ℕ → Bool} {nR RQ : ℕ} {rm₀ : ℕ} {Z : ℕ → ℕ → ℕ → Bool} {m : ℕ → ℕ} {R : ℕ → ℕ → Prop}

/-- The state is true. -/
def Snd (P : ℕ) (R : ℕ → ℕ → Prop) (Z : ℕ → ℕ → ℕ → Bool) (m : ℕ → ℕ) (st rm : ℕ) : Prop :=
  (∀ p q, p < P → q < P → R p q → ∀ t, (rd st p q).testBit t = true → Z p q t = true) ∧
  ∀ p, p < P → rm.testBit (8 * p + m p) = false

def ru (A B : ℕ) : ℕ := cm (Nat.lor (sl A) (sr (Nat.shiftRight B 1)))

lemma ru_tb {A B e : ℕ} (he : e < 39) (h1 : ∀ t, A.testBit t = true → e < t) (h2 : ∀ t, B.testBit t = true → t ≤ e) :
    (ru A B).testBit e = true := by
  rw [ru, cm_tb]
  refine ⟨by omega, ?_⟩
  by_contra h
  rw [Bool.not_eq_false, lor_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨a, a1, a2⟩ := sl_dn h
    have := h1 a a2; omega
  · obtain ⟨a, a1, a2⟩ := sr_dn h
    rw [shr_tb] at a2
    have := h2 _ a2; omega

/-- Ticks where the value is true for each remaining slot: up slots `X`, down slots `Y`. -/
def nw (X Y : ℕ) : ℕ := cm (Nat.lor (sr X) (Nat.shiftLeft (sl Y) 1))

lemma nw_lt {X Y t : ℕ} (h : (nw X Y).testBit t = true) : t < 40 := ((cm_tb _ _).mp h).1

lemma nw_up {X Y e t : ℕ} (he : e < 39) (hX : X.testBit e = true) (h : (nw X Y).testBit t = true) : e < t := by
  obtain ⟨h1, h2⟩ := (cm_tb _ _).mp h
  rw [lor_tb, Bool.or_eq_false_iff] at h2
  by_contra g
  rw [sr_up hX (by omega) (by omega)] at h2
  exact absurd h2.1 (by simp)

lemma nw_dn {X Y e t : ℕ} (hY : Y.testBit e = true) (h : (nw X Y).testBit t = true) : t ≤ e := by
  obtain ⟨h1, h2⟩ := (cm_tb _ _).mp h
  rw [lor_tb, Bool.or_eq_false_iff, shl_tb] at h2
  by_contra g
  rw [sl_up hY (show e ≤ t - 1 by omega) (by omega), decide_eq_true (by omega)] at h2
  exact absurd h2.2 (by simp)

/-- Closure step for one pair. -/
def oC (U D i j st rm : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  (fun X Y ri rj => (fun Uj Dj => (fun ri' => (fun Ui Di => (fun rj' => (fun Uj' Dj' => (fun Fu Fd =>
    k (wr (wr st i j (nw Fu Fd)) j i (nw Fd Fu)) (aw (aw rm i ri') j rj'))
    (Nat.land (Nat.land Ui Dj') X) (Nat.land (Nat.land Di Uj') Y))
    (un U (Nat.lor rj rj') j 8) (un D (Nat.lor rj rj') j 8)) (nr U D j (Nat.land Di Y) (Nat.land Ui X) 8))
    (un U (Nat.lor ri ri') i 8) (un D (Nat.lor ri ri') i 8)) (nr U D i (Nat.land Dj X) (Nat.land Uj Y) 8))
    (un U rj j 8) (un D rj j 8)) (ru (rd st i j) (rd st j i)) (ru (rd st j i) (rd st i j)) (w8 rm i) (w8 rm j)

lemma lorf {a b c : ℕ} (h : a.testBit c = false) (h' : b.testBit c = false) : (Nat.lor a b).testBit c = false := by
  rw [lor_tb, h, h']; rfl
lemma landt {a b c : ℕ} (h : a.testBit c = true) (h' : b.testBit c = true) : (Nat.land a b).testBit c = true := by
  rw [land_tb, h, h']; rfl

lemma oC_ok (C : Cf P U D df im nR RQ rm₀ Z m R) (hP : P ≤ 64) {i j st rm : ℕ} {k : ℕ → ℕ → Bool} (hi : i < P) (hj : j < P)
    (hr : R i j) (S : Snd P R Z m st rm) (h : oC U D i j st rm k = true) :
    ∃ st' rm', Snd P R Z m st' rm' ∧ k st' rm' = true := by
  refine ⟨_, _, ?_, h⟩
  obtain ⟨S1, S2⟩ := S
  have hri := w8_tb (S2 i hi)
  have hrj := w8_tb (S2 j hj)
  have mi := C.mb i
  have mj := C.mb j
  have rv := C.rv i j hr
  obtain ⟨e, he, hf⟩ := C.fl i j hi hj hr
  have At : ∀ t, (rd st i j).testBit t = true → Z i j t = true := S1 i j hi hj hr
  have Bt : ∀ t, (rd st j i).testBit t = true → t < 40 ∧ Z i j t = false := by
    intro t ht
    have a := S1 j i hj hi (C.rs _ _ hr) t ht
    have b := ((rd_tb _ _ _ _).mp ht).1
    rw [rv t b] at a
    exact ⟨b, by simpa using a⟩
  have At' : ∀ t, (rd st i j).testBit t = true → t < 40 := fun t ht => ((rd_tb _ _ _ _).mp ht).1
  generalize hX : ru (rd st i j) (rd st j i) = X
  generalize hY : ru (rd st j i) (rd st i j) = Y
  generalize w8 rm i = ri at *
  generalize w8 rm j = rj at *
  -- the conclusion from the two words and the two pairs of slot sets
  have fin : ∀ ri' rj' Fu Fd : ℕ, (∀ s, ri'.testBit s = true → s < 8) → (∀ s, rj'.testBit s = true → s < 8) →
      ri'.testBit (m i) = false → rj'.testBit (m j) = false →
      (((∀ t, t < 40 → Z i j t = decide (e < t)) ∧ Fu.testBit e = true) ∨
        ((∀ t, t < 40 → Z i j t = decide (t ≤ e)) ∧ Fd.testBit e = true)) →
      Snd P R Z m (wr (wr st i j (nw Fu Fd)) j i (nw Fd Fu)) (aw (aw rm i ri') j rj') := by
    intro ri' rj' Fu Fd a1 a2 a3 a4 a5
    refine ⟨?_, ?_⟩
    · intro p q hp hq hpq t ht
      rcases wr_tb (by omega) (by omega) (fun s => nw_lt) ht with ht | ⟨rfl, rfl, hu⟩
      · rcases wr_tb (by omega) (by omega) (fun s => nw_lt) ht with ht | ⟨rfl, rfl, hu⟩
        · exact S1 p q hp hq hpq t ht
        · have l := nw_lt hu
          rcases a5 with ⟨z, f⟩ | ⟨z, f⟩
          · rw [z t l]; exact decide_eq_true (nw_up he f hu)
          · rw [z t l]; exact decide_eq_true (nw_dn f hu)
      · have l := nw_lt hu
        rw [rv t l]
        rcases a5 with ⟨z, f⟩ | ⟨z, f⟩
        · have := nw_dn f hu
          rw [z t l, decide_eq_false (by omega)]; rfl
        · have := nw_up he f hu
          rw [z t l, decide_eq_false (by omega)]; rfl
    · intro p hp
      refine aw_tb (C.mb p) a2 (aw_tb (C.mb p) a1 (S2 p hp) ?_) ?_
      · rintro rfl; exact a3
      · rintro rfl; exact a4
  have l37 : e < 40 := by omega
  rcases hf with ⟨z, u, d⟩ | ⟨z, d, u⟩
  · have x : X.testBit e = true := by
      rw [← hX]
      refine ru_tb he (fun t ht => ?_) (fun t ht => ?_)
      · have := At t ht; rw [z t (At' t ht)] at this; simpa using this
      · have := Bt t ht; rw [z t this.1] at this; simpa using this.2
    have dj := un_tb l37 hrj d 8 mj
    have e1 : (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8).testBit (m i) = false :=
      nr_tb (t := e) (Or.inl ⟨en_tb l37 u, landt dj x⟩) 8
    have ui := un_tb l37 (lorf hri e1) u 8 mi
    have e2 := nr_tb (U := U) (D := D) (p := j) (c := m j) (t := e)
      (X := Nat.land (un D (Nat.lor ri (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8)) i 8) Y)
      (Or.inr ⟨en_tb l37 d, landt ui x⟩) 8
    have dj' := un_tb l37 (lorf hrj e2) d 8 mj
    exact fin _ _ _ _ (fun s => nr_lt 8) (fun s => nr_lt 8) e1 e2 (Or.inl ⟨z, landt (landt ui dj') x⟩)
  · have y : Y.testBit e = true := by
      rw [← hY]
      refine ru_tb he (fun t ht => ?_) (fun t ht => ?_)
      · have := Bt t ht; rw [z t this.1] at this; simpa using this.2
      · have := At t ht; rw [z t (At' t ht)] at this; simpa using this
    have uj := un_tb l37 hrj u 8 mj
    have e1 : (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8).testBit (m i) = false :=
      nr_tb (t := e) (Or.inr ⟨en_tb l37 d, landt uj y⟩) 8
    have di := un_tb l37 (lorf hri e1) d 8 mi
    have e2 := nr_tb (U := U) (D := D) (p := j) (c := m j) (t := e)
      (Y := Nat.land (un U (Nat.lor ri (nr U D i (Nat.land (un D rj j 8) X) (Nat.land (un U rj j 8) Y) 8)) i 8) X)
      (Or.inl ⟨en_tb l37 u, landt di y⟩) 8
    have uj' := un_tb l37 (lorf hrj e2) u 8 mj
    exact fin _ _ _ _ (fun s => nr_lt 8) (fun s => nr_lt 8) e1 e2 (Or.inr ⟨z, landt (landt di uj') y⟩)

/-- Transitivity step. -/
def oT (i j l st : ℕ) : ℕ :=
  wr (wr st i l (Nat.land (rd st i j) (rd st j l))) l i (Nat.land (rd st l j) (rd st j i))

lemma oT_ok (C : Cf P U D df im nR RQ rm₀ Z m R) (hP : P ≤ 64) {i j l st rm : ℕ} (hi : i < P) (hj : j < P) (hl : l < P)
    (h1 : R i j) (h2 : R j l) (h3 : R i l) (S : Snd P R Z m st rm) : Snd P R Z m (oT i j l st) rm := by
  refine ⟨?_, S.2⟩
  have b : ∀ a c d f s, (Nat.land (rd st a c) (rd st d f)).testBit s = true → s < 40 := by
    intro a c d f s h
    rw [land_tb, Bool.and_eq_true, rd_tb] at h
    exact h.1.1
  intro p q hp hq hpq t ht
  rcases wr_tb (by omega) (by omega) (b _ _ _ _) ht with ht | ⟨rfl, rfl, hu⟩
  · rcases wr_tb (by omega) (by omega) (b _ _ _ _) ht with ht | ⟨rfl, rfl, hu⟩
    · exact S.1 p q hp hq hpq t ht
    · have l := b _ _ _ _ _ hu
      rw [land_tb, Bool.and_eq_true] at hu
      exact C.tr _ _ _ h1 h2 h3 t l (S.1 _ _ hi hj h1 t hu.1) (S.1 _ _ hj hl h2 t hu.2)
  · have l := b _ _ _ _ _ hu
    rw [land_tb, Bool.and_eq_true] at hu
    exact C.tr _ _ _ (C.rs _ _ h2) (C.rs _ _ h1) (C.rs _ _ h3) t l (S.1 _ _ hl hj (C.rs _ _ h2) t hu.1)
      (S.1 _ _ hj hi (C.rs _ _ h1) t hu.2)

def frc (x : ℕ) (k : ℕ → Bool) : Bool := Nat.rec (k 0) (fun n _ => k (n + 1)) x
lemma frc_eq (x : ℕ) (k : ℕ → Bool) : frc x k = k x := by cases x <;> rfl

def f6 (c a : ℕ) : ℕ := Nat.land (Nat.shiftRight c a) 63

/-- Use of the rule `r`: forward (`o = 4`) or the contrapositive. -/
def oR (P : ℕ) (df : ℕ → ℕ → Bool) (nR RQ o r st rm : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  (fun p q t p' q' t' => Nat.blt r nR && (Nat.blt p P && (Nat.blt q P && (Nat.blt p' P && (Nat.blt q' P && (Nat.blt t 40 && (Nat.blt t' 40 &&
    (df p q && (df p' q' && (bif Nat.beq o 4 then b1 (rd st p q) t && k (wr st p' q' (Nat.shiftLeft 1 t')) rm else
      b1 (rd st q' p') t' && k (wr st q p (Nat.shiftLeft 1 t)) rm))))))))))
  (fr RQ r 0) (fr RQ r 6) (fr RQ r 12) (fr RQ r 18) (fr RQ r 24) (fr RQ r 30)

lemma bit_tb {t s : ℕ} (h : (Nat.shiftLeft 1 t).testBit s = true) : s = t := by
  rw [shl_tb, one_tb, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h; omega

lemma st_bit (hP : P ≤ 64) {i j t st rm : ℕ} (hj : j < P) (ht : t < 40) (S : Snd P R Z m st rm) (hz : Z i j t = true) :
    Snd P R Z m (wr st i j (Nat.shiftLeft 1 t)) rm := by
  refine ⟨fun p q hp hq hpq s hs => ?_, S.2⟩
  rcases wr_tb (by omega) (by omega) (fun s hs => by rw [bit_tb hs]; exact ht) hs with hs | ⟨rfl, rfl, hu⟩
  · exact S.1 p q hp hq hpq s hs
  · rw [bit_tb hu]; exact hz

lemma oR_ok (C : Cf P U D df im nR RQ rm₀ Z m R) (hP : P ≤ 64) {o r st rm : ℕ} {k : ℕ → ℕ → Bool}
    (S : Snd P R Z m st rm) (h : oR P df nR RQ o r st rm k = true) :
    ∃ st' rm', Snd P R Z m st' rm' ∧ k st' rm' = true := by
  have ru := C.ru r
  unfold oR at h
  generalize fr RQ r 0 = p at *
  generalize fr RQ r 6 = q at *
  generalize fr RQ r 12 = t at *
  generalize fr RQ r 18 = p' at *
  generalize fr RQ r 24 = q' at *
  generalize fr RQ r 30 = t' at *
  dsimp only at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h⟩ := h
  have r1 := C.dr _ _ h1 h2 h7
  have r2 := C.dr _ _ h3 h4 h8
  have ru := ru h0 h1 h2 h3 h4 h5 h6 r1 r2
  cases o4 : Nat.beq o 4 with
  | true =>
    rw [o4, cond_true, Bool.and_eq_true, b1_tb] at h
    exact ⟨_, _, st_bit hP h4 h6 S (ru (S.1 _ _ h1 h2 r1 _ h.1)), h.2⟩
  | false =>
    rw [o4, cond_false, Bool.and_eq_true, b1_tb] at h
    have a := S.1 _ _ h4 h3 (C.rs _ _ r2) _ h.1
    refine ⟨_, _, st_bit hP h1 h5 S ?_, h.2⟩
    rw [C.rv _ _ r2 _ h6] at a
    rw [C.rv _ _ r1 _ h5]
    cases e : Z p q t with
    | false => rfl
    | true => rw [ru e] at a; exact a

/-- One step of a certificate, 24 bits. -/
def stp (P U D : ℕ) (df im : ℕ → ℕ → Bool) (nR RQ : ℕ) (c st rm : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  (fun o i j l => bif Nat.ble 4 o then oR P df nR RQ o i st rm k else Nat.blt i P && (Nat.blt j P && (
    bif Nat.beq o 0 then df i j && oC U D i j st rm k else
    bif Nat.beq o 1 then Nat.blt l P && (df i j && (df j l && (df i l && k (oT i j l st) rm))) else
    bif Nat.beq o 2 then im j i && (Nat.beq (Nat.land (w8 rm j) 15) 15 && k st (aw rm i 15)) else
    bif Nat.beq o 3 then im i j && (Nat.beq (Nat.land (w8 rm j) 240) 240 && k st (aw rm i 240)) else oR P df nR RQ o i st rm k)))
  (f6 c 0) (f6 c 6) (f6 c 12) (f6 c 18)

lemma mask_lt (x n s : ℕ) (hx : x < 2 ^ n) (h : x.testBit s = true) : s < n := by
  by_contra g
  rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp g)))] at h
  cases h

lemma t15 : ∀ c < 8, (15 : ℕ).testBit c = decide (c < 4) := by decide
lemma t240 : ∀ c < 8, (240 : ℕ).testBit c = decide (4 ≤ c) := by decide

lemma stp_ok (C : Cf P U D df im nR RQ rm₀ Z m R) (hP : P ≤ 64) {c st rm : ℕ} {k : ℕ → ℕ → Bool}
    (S : Snd P R Z m st rm) (h : stp P U D df im nR RQ c st rm k = true) :
    ∃ st' rm', Snd P R Z m st' rm' ∧ k st' rm' = true := by
  unfold stp at h
  generalize f6 c 0 = o at h
  generalize f6 c 6 = i at h
  generalize f6 c 12 = j at h
  generalize f6 c 18 = l at h
  dsimp only at h
  cases o4 : Nat.ble 4 o with
  | true => rw [o4, cond_true] at h; exact oR_ok C hP S h
  | false =>
  rw [o4, cond_false, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
  obtain ⟨hi, hj, h⟩ := h
  have mi := C.mb i
  have mj := C.mb j
  cases o0 : Nat.beq o 0 with
  | true =>
    rw [o0, cond_true, Bool.and_eq_true] at h
    exact oC_ok C hP hi hj (C.dr _ _ hi hj h.1) S h.2
  | false =>
  rw [o0, cond_false] at h
  cases o1 : Nat.beq o 1 with
  | true =>
    rw [o1, cond_true] at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨hl, a, b, c, h⟩ := h
    exact ⟨_, _, oT_ok C hP hi hj hl (C.dr _ _ hi hj a) (C.dr _ _ hj hl b) (C.dr _ _ hi hl c) S, h⟩
  | false =>
  rw [o1, cond_false] at h
  have sj := w8_tb (S.2 j hj)
  cases o2 : Nat.beq o 2 with
  | true =>
    rw [o2, cond_true] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨a, b, h⟩ := h
    refine ⟨_, _, ⟨S.1, fun p hp => aw_tb (C.mb p) (mask_lt 15 8 · (by norm_num)) (S.2 p hp) ?_⟩, h⟩
    rintro rfl
    have b := congrArg (fun z => Nat.testBit z (m j)) (Nat.eq_of_beq_eq_true b)
    simp only [land_tb, sj, t15 _ mj, Bool.false_and] at b
    have := C.ip j p hj hp a (by simpa using b.symm)
    rw [t15 _ mi]; simpa using this
  | false =>
    rw [o2, cond_false] at h
    cases o3 : Nat.beq o 3 with
    | false => rw [o3, cond_false] at h; exact oR_ok C hP S h
    | true =>
    rw [o3, cond_true] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨a, b, h⟩ := h
    refine ⟨_, _, ⟨S.1, fun p hp => aw_tb (C.mb p) (mask_lt 240 8 · (by norm_num)) (S.2 p hp) ?_⟩, h⟩
    rintro rfl
    have b := congrArg (fun z => Nat.testBit z (m j)) (Nat.eq_of_beq_eq_true b)
    simp only [land_tb, sj, t240 _ mj, Bool.false_and] at b
    rw [t240 _ mi]
    by_contra g
    have := C.ip p j hp hj a (by simpa using g)
    simp at b; omega

def run (P U D : ℕ) (df im : ℕ → ℕ → Bool) (nR RQ : ℕ) (n : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun _ st rm k => k st rm) (fun _ f c st rm k =>
    stp P U D df im nR RQ c st rm fun st rm => frc st fun st => frc rm fun rm => f (Nat.shiftRight c 24) st rm k) n

lemma run_ok (C : Cf P U D df im nR RQ rm₀ Z m R) (hP : P ≤ 64) {k : ℕ → ℕ → Bool} : ∀ (n c st rm : ℕ),
    Snd P R Z m st rm → run P U D df im nR RQ n c st rm k = true →
    ∃ st' rm', Snd P R Z m st' rm' ∧ k st' rm' = true := by
  intro n
  induction n with
  | zero => intro c st rm S h; exact ⟨st, rm, S, h⟩
  | succ n ih =>
    intro c st rm S h
    obtain ⟨st', rm', S', h'⟩ := stp_ok C hP S h
    rw [frc_eq, frc_eq] at h'
    exact ih _ _ _ S' h'

/-- Certificates: leaves with a contradiction for a pair, and splits of one order bit. -/
inductive Tr
  | L (n c i j : ℕ) : Tr
  | X (n c i j t : ℕ) (a b : Tr) : Tr

def ck (P U D : ℕ) (df im : ℕ → ℕ → Bool) (nR RQ : ℕ) : Tr → ℕ → ℕ → Bool
  | .L n c i j, st, rm => run P U D df im nR RQ n c st rm fun st _ =>
      Nat.blt i P && (Nat.blt j P && (df i j && !Nat.beq (Nat.land (rd st i j) (rd st j i)) 0))
  | .X n c i j t a b, st, rm => run P U D df im nR RQ n c st rm fun st rm =>
      Nat.blt i P && (Nat.blt j P && (df i j && (Nat.blt t 40 &&
        (ck P U D df im nR RQ a (wr st i j (Nat.shiftLeft 1 t)) rm && ck P U D df im nR RQ b (wr st j i (Nat.shiftLeft 1 t)) rm))))

lemma ck_ok (C : Cf P U D df im nR RQ rm₀ Z m R) (hP : P ≤ 64) : ∀ (T : Tr) (st rm : ℕ),
    Snd P R Z m st rm → ck P U D df im nR RQ T st rm = true → False := by
  intro T
  induction T with
  | L n c i j =>
    intro st rm S h
    obtain ⟨st', rm', S', h'⟩ := run_ok C hP _ _ _ _ S h
    simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at h'
    obtain ⟨hi, hj, hd, h'⟩ := h'
    have hr := C.dr _ _ hi hj hd
    apply Nat.ne_of_beq_eq_false h'
    apply Nat.eq_of_testBit_eq
    intro t
    rw [Nat.zero_testBit]
    by_contra g
    rw [Bool.not_eq_false, land_tb, Bool.and_eq_true] at g
    have a := S'.1 i j hi hj hr t g.1
    have b := S'.1 j i hj hi (C.rs _ _ hr) t g.2
    rw [C.rv i j hr t ((rd_tb _ _ _ _).mp g.1).1, a] at b
    cases b
  | X n c i j t a b ha hb =>
    intro st rm S h
    obtain ⟨st', rm', S', h'⟩ := run_ok C hP _ _ _ _ S h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨hi, hj, hd, ht, h1, h2⟩ := h'
    have hr := C.dr _ _ hi hj hd
    have key : ∀ i j, j < P → Z i j t = true → Snd P R Z m (wr st' i j (Nat.shiftLeft 1 t)) rm' := by
      intro i j hj hz
      refine ⟨fun p q hp hq hpq s hs => ?_, S'.2⟩
      rcases wr_tb (by omega) (by omega) (fun s hs => by rw [bit_tb hs]; exact ht) hs with hs | ⟨rfl, rfl, hu⟩
      · exact S'.1 p q hp hq hpq s hs
      · rw [bit_tb hu]; exact hz
    cases hz : Z i j t with
    | true => exact ha _ _ (key i j hj hz) h1
    | false => exact hb _ _ (key j i hi (by rw [C.rv i j hr t ht, hz]; rfl)) h2
end run

/-! Codes of points -/

def cd (Q p : ℕ) : ℕ := Nat.land (Nat.shiftRight Q (16 * p)) 65535
def ei (q a : ℕ) : ℕ := Nat.land (Nat.shiftRight q a) 15
def fg (q : ℕ) : ℕ := Nat.land (Nat.shiftRight q 2) 3
def hs (a : ℕ) : ℕ := Nat.land (Nat.shiftLeft FT a) FT

lemma hs_tb {a t : ℕ} (ht : t < 40) : (hs a).testBit t = decide (a ≤ t) := by
  rw [hs, land_tb, shl_tb, FT_tb, FT_tb]
  by_cases h : a ≤ t <;> simp [h] <;> omega

def p1 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 4 + 3 + 2 * (c % 2) else 3 * ei q 4 + 2 + c % 2
def p2 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 8 + 3 + 2 * (c / 2 % 2) else 3 * ei q 8 + 2 + c / 2 % 2
def p3 (q c : ℕ) : ℕ := bif b1 q 1 then 1 else 3 * ei q 12 + 2 + c / 4 % 2

/-- Word number `c` of the code `q` on the ticks `0 .. 39`. -/
def wd (q c : ℕ) : ℕ :=
  Nat.xor (bif b1 q 0 then FT else 0) (Nat.xor (hs (p1 q c)) (Nat.xor (hs (p2 q c)) (hs (p3 q c))))

lemma wd_tb {q c t : ℕ} (ht : t < 40) : (wd q c).testBit t =
    (b1 q 0 ^^ (decide (p1 q c ≤ t) ^^ (decide (p2 q c ≤ t) ^^ decide (p3 q c ≤ t)))) := by
  rw [wd, xor_tb, xor_tb, xor_tb, hs_tb ht, hs_tb ht, hs_tb ht]
  congr 1
  cases b1 q 0
  · exact Nat.zero_testBit t
  · rw [cond_true, FT_tb, decide_eq_true ht]

def us (S w : ℕ) : ℕ := Nat.land (Nat.land w (Nat.shiftRight w 1)) S

lemma us_tb {S w e : ℕ} (h1 : w.testBit e = true) (h2 : w.testBit (e + 1) = true) (h3 : S.testBit e = true) :
    (us S w).testBit e = true := by
  rw [us, land_tb, land_tb, shr_tb, h1, Nat.add_comm 1 e, h2, h3]; rfl

def tab (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun k y => Nat.lor y (Nat.shiftLeft (f k) (40 * k))) n

lemma tab_tb {f : ℕ → ℕ} {k t : ℕ} (h : (f k).testBit t = true) : ∀ n, k < n → (tab f n).testBit (40 * k + t) = true := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn
    show (Nat.lor (tab f n) (Nat.shiftLeft (f n) (40 * n))).testBit (40 * k + t) = true
    rw [lor_tb, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with g | rfl
    · exact Or.inl (ih g)
    · right
      rw [shl_tb, Nat.add_sub_cancel_left, h, decide_eq_true (by omega)]; rfl

def bits (g : ℕ → Bool) (n : ℕ) : ℕ := Nat.rec 0 (fun k y => bif g k then Nat.lor y (Nat.shiftLeft 1 k) else y) n

lemma bits_tb (g : ℕ → Bool) (k : ℕ) : ∀ n, (bits g n).testBit k = (decide (k < n) && g k) := by
  intro n
  induction n with
  | zero => rw [show bits g 0 = 0 from rfl, Nat.zero_testBit]; simp
  | succ n ih =>
    show (bif g n then Nat.lor (bits g n) (Nat.shiftLeft 1 n) else bits g n).testBit k = _
    by_cases c : k = n
    · subst c
      cases h : g k <;> simp [h, ih, lor_tb, shl_tb, one_tb]
    · have e : decide (k < n + 1) = decide (k < n) := decide_eq_decide.mpr (by omega)
      rw [e]
      cases h : g n
      · exact ih
      · rw [cond_true, lor_tb, ih, shl_tb, one_tb]
        by_cases c' : k < n
        · simp [show ¬ k ≥ n by omega]
        · simp [show k - n ≠ 0 by omega, c']

/-- Slots that exist: all slots of the cells, and the slot after cell `e` if there is a range of other cells. -/
def sf (Z f : ℕ) (t : ℕ) : Bool := Nat.blt t (3 * Z) && (Nat.beq t 0 || (!Nat.beq (t % 3) 0 || b1 f (t / 3 - 1)))
def SL (Z f : ℕ) : ℕ := bits (sf Z f) 39

def aj (S a b : ℕ) : Bool := Nat.beq (a + 2) b && (Nat.beq (a % 3) 0 && !b1 S a)

/-- Word number `c` of the code `q` is not possible. -/
def bad (S q c : ℕ) : Bool :=
  bif b1 q 1 then Nat.ble 4 c else
  (Nat.beq (fg q) 1 && Nat.ble 4 c) || ((Nat.beq (fg q) 2 && Nat.blt c 4) ||
    ((aj S (p1 q c) (p2 q c) || aj S (p2 q c) (p1 q c)) || ((aj S (p1 q c) (p3 q c) || aj S (p3 q c) (p1 q c)) ||
      (aj S (p2 q c) (p3 q c) || aj S (p3 q c) (p2 q c)))))

def M1 : ℕ := bits (fun t => !Nat.beq (t % 3) 2) 40
def M2 : ℕ := bits (fun t => Nat.beq (t % 3) 2 || Nat.blt t 2) 40
def mk (q : ℕ) : ℕ := bif b1 q 1 then M2 else M1

/-- The points `p`, `q` have different words. -/
def df (Q p q : ℕ) : Bool :=
  !Nat.beq (Nat.land (Nat.land (Nat.xor (wd (cd Q p) 0) (wd (cd Q q) 0)) (mk (cd Q p))) (mk (cd Q q))) 0

lemma mk_tb {q c t : ℕ} (hc : c < 8) (h : (mk q).testBit t = true) : t < 40 ∧ (wd q c).testBit t = (wd q 0).testBit t := by
  have ht : t < 40 := by
    revert h; unfold mk M1 M2
    cases b1 q 1 <;> simp only [cond_true, cond_false, bits_tb, Bool.and_eq_true, decide_eq_true_eq] <;> exact fun h => h.1
  refine ⟨ht, ?_⟩
  rw [wd_tb ht, wd_tb ht]
  revert h
  unfold mk M1 M2 p1 p2 p3
  cases b1 q 1
  · simp only [cond_false, bits_tb, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beqf]
    intro h
    congr 1
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_) <;> refine decide_eq_decide.mpr ?_ <;> omega
  · simp only [cond_true, bits_tb, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Nat.beq_eq, Nat.blt_eq]
    intro h
    congr 1
    refine congrArg₂ _ ?_ (congrArg₂ _ ?_ rfl) <;> refine decide_eq_decide.mpr ?_ <;> omega

/-- The code `q` belongs to one of the two families that jump over a gap: cells `A, B+1` or `A+1, B`. -/
def isF (Z A B q : ℕ) : Bool :=
  !b1 q 1 && (((Nat.beq (ei q 4) A && Nat.beq (ei q 8) (B + 1)) || (!b1 q 0 && (Nat.beq (ei q 4) (A + 1) && Nat.beq (ei q 8) B))) &&
    (Nat.blt (ei q 12) Z && (!Nat.beq (ei q 12) A && (!Nat.beq (ei q 12) (A + 1) &&
      (!Nat.beq (ei q 12) B && !Nat.beq (ei q 12) (B + 1))))))

/-- Number of the class (gap, family, sign) of such a code. -/
def gi (A B q : ℕ) : ℕ :=
  4 * (if ei q 12 < A then 0 else if ei q 12 < B then 1 else 2) + (if ei q 4 = A then 0 else 2) + (if b1 q 0 = true then 1 else 0)

/-- Chain rule: a late change of `p` forces a late change of `q`. -/
def im0 (Z Q p q : ℕ) : Bool := (fun a b =>
  Nat.beq (Nat.land a 4083) (Nat.land b 4083) && (!b1 a 1 && (!b1 b 1 && (Nat.beq (ei a 4) (ei b 4) &&
    (Nat.beq (ei a 8) (ei b 8) && (Bool.xor (b1 a 0) (!b1 b 0) && (Nat.ble (ei a 12) (ei b 12) &&
      (Nat.blt (ei b 12) Z && ((Nat.blt (ei a 4) (ei a 12) || Nat.blt (ei b 12) (ei a 4)) &&
        ((Nat.blt (ei a 8) (ei a 12) || Nat.blt (ei b 12) (ei a 8)) &&
          (Nat.blt (ei a 4) (ei a 8) && Nat.blt (ei a 8) Z)))))))))))
  (cd Q p) (cd Q q)

/-- The chain rule, or two points of one class. -/
def im (Z A B Q p q : ℕ) : Bool :=
  im0 Z Q p q || (isF Z A B (cd Q p) && (isF Z A B (cd Q q) && Nat.beq (gi A B (cd Q p)) (gi A B (cd Q q))))

/-- The value of a class in the pattern: 1 = late. -/
def Vv (x : ℕ) : ℕ := bif Nat.beq (x % 4) 1 || Nat.beq (x % 4) 2 then 1 else 0

/-- The classes that can be empty. -/
def Bx (i j : ℕ) (s : Bool) (u v k : ℕ) : Prop := s = true ∧ u = i + 1 ∧ v = j ∧ i + 1 < k ∧ k < j

/-- If two classes of a chain are not in this list, then no class between them is in it. -/
lemma bx_mid {i j u v k k' m : ℕ} {s : Bool} (h1 : ¬ Bx i j s u v k) (hu : u < k ∨ k' < u) (hv : v < k ∨ k' < v) (a : k ≤ m) (c : m < k') :
    ¬ Bx i j s u v m := by
  rintro ⟨hs, e, e', g1, g2⟩
  exact h1 ⟨hs, e, e', by omega, by omega⟩

/-- The test for a code. -/
def nx (A B q : ℕ) : Bool :=
  !(b1 q 0 && (Nat.beq (ei q 4) (A + 1) && (Nat.beq (ei q 8) B && (Nat.blt (A + 1) (ei q 12) && Nat.blt (ei q 12) B))))

/-- Cells of the window. -/
def wn (i j e : ℕ) : Bool := (Nat.beq e i || Nat.beq e (i + 1)) || (Nat.beq e j || Nat.beq e (j + 1))

def okc (Z i j : ℕ) (q : ℕ) : Bool :=
  bif b1 q 1 then Nat.beq (ei q 4) i && Nat.beq (ei q 8) j else
  bif Nat.beq (fg q) 0 then Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) && (wn i j (ei q 4) && (wn i j (ei q 8) && nx i j q)))))) else
  isF Z i j q && Nat.beq (fg q) (Vv (gi i j q) + 1)

/-! Rules with symbolic cells

A rule is a number: two codes of points (16 bits each) with symbols for the cells, a tick, and the first and the last cell of its range.
The symbols are 0..3 for `i, i+1, j, j+1`, 4..11 for the first and the last cells of the gaps, 12 for the cell 0, 13 for the moving cell. -/

def c1 (ρ : ℕ) : ℕ := Nat.land ρ 65535
def c2 (ρ : ℕ) : ℕ := Nat.land (Nat.shiftRight ρ 16) 65535
def ct (ρ : ℕ) : ℕ := Nat.land (Nat.shiftRight ρ 32) 255
def lo (ρ : ℕ) : ℕ := Nat.land (Nat.shiftRight ρ 40) 15
def hi (ρ : ℕ) : ℕ := Nat.land (Nat.shiftRight ρ 44) 15

def nb (T s : ℕ) : ℕ := ei T (4 * s)
def tu (T e s : ℕ) : ℕ := bif Nat.beq s 13 then e else nb T s
def mn (Z T e c q a : ℕ) : Bool :=
  Nat.ble (ei c a) 13 && (Nat.beq (ei q a) (tu T e (ei c a)) && Nat.blt (ei q a) Z)
/-- The code `q` of a layout is the symbolic code `c` with the moving cell at position `e`. -/
def mcd (Z T e c q : ℕ) : Bool :=
  !Bool.xor (b1 c 0) (b1 q 0) && (!Bool.xor (b1 c 1) (b1 q 1) && (b1 c 1 || (mn Z T e c q 4 && (mn Z T e c q 8 && mn Z T e c q 12))))
def mtk (Z T e tc t : ℕ) : Bool :=
  bif Nat.beq (tc % 4) 3 then Nat.beq t 0 else
    Nat.ble (tc / 4) 13 && (Nat.blt (tu T e (tc / 4)) Z && Nat.beq t (3 * tu T e (tc / 4) + 1 + tc % 4))
def mrr (Z T e ρ q q' t : ℕ) : Bool := mcd Z T e (c1 ρ) q && (mcd Z T e (c2 ρ) q' && mtk Z T e (ct ρ) t)

/-- Entry `r` of the table is an instance of a rule of `G` with a number less than `g`. -/
def ckR (Z T : ℕ) (G : List ℕ) (g Q RQ RI r : ℕ) : Bool :=
  (fun w => (fun a eK eL => (fun ρ => Nat.blt a g && (Nat.blt (lo ρ) 13 && (Nat.blt (hi ρ) 13 && (Nat.ble (nb T (lo ρ)) eK &&
    (Nat.blt eK eL && (Nat.ble eL (nb T (hi ρ)) && (Nat.blt (nb T (hi ρ)) Z &&
      (mrr Z T eK ρ (cd Q (fr RQ r 0)) (cd Q (fr RQ r 6)) (fr RQ r 12) &&
        mrr Z T eL ρ (cd Q (fr RQ r 18)) (cd Q (fr RQ r 24)) (fr RQ r 30))))))))) (G.getD a 0))
    (Nat.land w 255) (ei w 8) (ei w 12)) (cd RI r)

/-- The first state: 0, or a break of the rule `ρ` between the positions `E - 1` and `E`. -/
def ckI (P Z T ρ Q RQ r E : ℕ) (k : ℕ → Bool) : Bool :=
  bif Nat.beq E 0 then k 0 else
  (fun p q t p' q' t' => Nat.blt p P && (Nat.blt q P && (Nat.blt p' P && (Nat.blt q' P && (Nat.blt t 40 && (Nat.blt t' 40 &&
    (df Q p q && (df Q p' q' && (Nat.blt E Z && (mrr Z T (E - 1) ρ (cd Q p) (cd Q q) t && (mrr Z T E ρ (cd Q p') (cd Q q') t' &&
      k (wr (wr 0 p q (Nat.shiftLeft 1 t)) q' p' (Nat.shiftLeft 1 t')))))))))))))
  (fr RQ r 0) (fr RQ r 6) (fr RQ r 12) (fr RQ r 18) (fr RQ r 24) (fr RQ r 30)

def ckA (Z f i j TT : ℕ) (G : List ℕ) (g E : ℕ) (P Q nR RQ RI : ℕ) (T : Tr) : Bool :=
  Nat.ble P 64 && (allb P (fun p => okc Z i j (cd Q p)) && (allb nR (ckR Z TT G g Q RQ RI) &&
  ckI P Z TT (G.getD g 0) Q RQ nR E fun st =>
  frc (SL Z f) fun S => frc (tab (fun k => us S (wd (cd Q (k / 8)) (k % 8))) (8 * P)) fun U =>
  frc (tab (fun k => us S (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)) fun D =>
  frc (bits (fun k => bad S (cd Q (k / 8)) (k % 8)) (8 * P)) fun rm => ck P U D (df Q) (im Z i j Q) nR RQ T st rm))

/-! Contraction -/

/-- `Z` active cells `κ 0 < κ 1 < ..`; bit `e` of `f` allows other cells between `κ e` and `κ (e+1)`. -/
structure Lay (n Z f : ℕ) (κ : ℕ → ℕ) : Prop where
  z0 : 0 < Z
  z1 : Z ≤ 13
  k0 : κ 0 = 0
  k1 : κ (Z - 1) + 2 = n
  st : ∀ e, e + 1 < Z → κ e < κ (e + 1) ∧ (f.testBit e = false → κ (e + 1) = κ e + 1)

def ps (n Z : ℕ) (κ : ℕ → ℕ) (t : ℕ) : ℕ :=
  if t = 0 then 0 else if 3 * Z < t then 2 * n - 1 else 2 * κ ((t - 1) / 3) + 1 + (t - 1) % 3

section lay
variable {n Z f : ℕ} {κ : ℕ → ℕ}

lemma ps_c (e r : ℕ) (hr : r < 3) (he : e < Z) : ps n Z κ (3 * e + 1 + r) = 2 * κ e + 1 + r := by
  rw [ps, if_neg (by omega), if_neg (by omega), show (3 * e + 1 + r - 1) / 3 = e by omega,
    show (3 * e + 1 + r - 1) % 3 = r by omega]

lemma ps_0 : ps n Z κ 0 = 0 := if_pos rfl

lemma ps_top (Y : Lay n Z f κ) {t : ℕ} (h : 3 * Z ≤ t) : ps n Z κ t = 2 * n - 1 := by
  have := Y.z0
  have := Y.k1
  rcases Nat.eq_or_lt_of_le h with rfl | h
  · rw [show 3 * Z = 3 * (Z - 1) + 1 + 2 by omega, ps_c _ _ (by omega) (by omega)]; omega
  · rw [ps, if_neg (by omega), if_pos h]

lemma ps_unit (Y : Lay n Z f κ) {t : ℕ} (h : t < 3 * Z) (h' : t = 0 ∨ t % 3 ≠ 0) : ps n Z κ (t + 1) = ps n Z κ t + 1 := by
  rcases h' with rfl | h'
  · have := ps_c (n := n) (Z := Z) (κ := κ) 0 0 (by omega) Y.z0
    rw [Y.k0] at this
    rw [ps_0]; exact this
  · obtain ⟨e, r, hr, rfl⟩ : ∃ e r, r < 2 ∧ t = 3 * e + 1 + r := ⟨(t - 1) / 3, (t - 1) % 3, by omega, by omega⟩
    rw [show 3 * e + 1 + r + 1 = 3 * e + 1 + (r + 1) by ring, ps_c _ _ (by omega) (by omega), ps_c _ _ (by omega) (by omega)]
    ring

lemma ps_gap (Y : Lay n Z f κ) {t : ℕ} (h : t < 3 * Z) (h0 : 0 < t) (h' : t % 3 = 0) :
    ps n Z κ t ≤ ps n Z κ (t + 1) ∧ (f.testBit (t / 3 - 1) = false → ps n Z κ (t + 1) = ps n Z κ t) := by
  obtain ⟨e, rfl⟩ : ∃ e, t = 3 * e + 1 + 2 := ⟨t / 3 - 1, by omega⟩
  obtain ⟨a, b⟩ := Y.st e (by omega)
  have a1 := ps_c (n := n) (κ := κ) e 2 (by omega) (show e < Z by omega)
  have a2 := ps_c (n := n) (κ := κ) (e + 1) 0 (by omega) (show e + 1 < Z by omega)
  rw [show 3 * (e + 1) + 1 + 0 = 3 * e + 1 + 2 + 1 by ring] at a2
  rw [a1, a2, show (3 * e + 1 + 2) / 3 - 1 = e by omega]
  exact ⟨by omega, fun h => by have := b h; omega⟩

lemma ps_mono (Y : Lay n Z f κ) : Monotone (ps n Z κ) := by
  refine monotone_nat_of_le_succ (fun t => ?_)
  by_cases h : t < 3 * Z
  · by_cases h' : t = 0 ∨ t % 3 ≠ 0
    · rw [ps_unit Y h h']; omega
    · exact (ps_gap Y h (by omega) (by omega)).1
  · rw [ps_top Y (by omega), ps_top Y (by omega)]

lemma SL_tb (t : ℕ) (ht : t < 39) : (SL Z f).testBit t = sf Z f t := by
  rw [SL, bits_tb, decide_eq_true ht]; rfl

lemma ps_zero (Y : Lay n Z f κ) {t : ℕ} (ht : t < 39) (h : (SL Z f).testBit t = false) : ps n Z κ (t + 1) = ps n Z κ t := by
  rw [SL_tb t ht] at h
  by_cases g : t < 3 * Z
  · simp only [sf, (Nat.blt_eq).mpr g, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', beqf, Nat.beq_eq, b1_tb] at h
    exact (ps_gap Y g (by omega) h.2.1).2 h.2.2
  · rw [ps_top Y (by omega), ps_top Y (by omega)]

/-- Ticks where a word can change. -/
def Ct (Z p : ℕ) : Prop := 0 < p ∧ p ≤ 3 * Z ∧ (p = 1 ∨ p % 3 ≠ 1)

lemma ps_ct (Y : Lay n Z f κ) {p : ℕ} (h : Ct Z p) (t : ℕ) : ps n Z κ p ≤ ps n Z κ t ↔ p ≤ t := by
  constructor
  · intro a
    by_contra g
    have b := ps_mono Y (show t ≤ p - 1 by omega)
    obtain ⟨h1, h2, h3⟩ := h
    have := ps_unit Y (show p - 1 < 3 * Z by omega) (by omega)
    rw [show p - 1 + 1 = p by omega] at this
    omega
  · exact fun a => ps_mono Y a

/-- Between two consecutive ticks no word changes, except in a slot of a cell. -/
lemma ps_in (Y : Lay n Z f κ) {p e d : ℕ} (h : Ct Z p) (h1 : ps n Z κ e ≤ d) (h2 : d < ps n Z κ (e + 1)) :
    (ps n Z κ p ≤ d ↔ p ≤ e) ∧ (ps n Z κ p ≤ d + 1 ↔ p ≤ e + 1) := by
  have a1 := ps_ct Y h e
  have a2 := ps_ct Y h (e + 1)
  by_cases g : e < 3 * Z
  · by_cases g' : e = 0 ∨ e % 3 ≠ 0
    · have := ps_unit Y g g'
      rw [← a1, ← a2]; constructor <;> constructor <;> intro _ <;> omega
    · have a3 := ps_ct Y h (e + 2)
      have u := ps_unit Y (show e + 1 < 3 * Z by omega) (by omega)
      rw [show e + 1 + 1 = e + 2 by ring] at u
      obtain ⟨c1, c2, c3⟩ := h
      by_cases c : p ≤ e
      · have := a1.mpr c
        constructor <;> constructor <;> intro _ <;> omega
      · have := ps_mono Y (show e + 2 ≤ p by omega)
        constructor <;> constructor <;> intro _ <;> omega
  · rw [ps_top Y (by omega), ] at h1
    rw [ps_top Y (by omega)] at h2
    omega

/-- The word `f` has value `s` at tick 0 and changes at the ticks `a`, `b`, `c`. -/
def Ds (K : ℕ) (g : ℕ → Bool) (s : Bool) (a b c : ℕ) : Prop :=
  ∀ t ≤ K, g t = (s ^^ (decide (a ≤ t) ^^ (decide (b ≤ t) ^^ decide (c ≤ t))))

lemma Ds.p1 {K g s a b c} (h : Ds K g s a b c) : Ds K g s b a c := fun t ht => by
  rw [h t ht]; cases decide (a ≤ t) <;> cases decide (b ≤ t) <;> cases decide (c ≤ t) <;> rfl
lemma Ds.p2 {K g s a b c} (h : Ds K g s a b c) : Ds K g s a c b := fun t ht => by
  rw [h t ht]; cases decide (a ≤ t) <;> cases decide (b ≤ t) <;> cases decide (c ≤ t) <;> rfl

lemma Ds.no {K g s a b c} (h : Ds K g s a b c) (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2))
    (h0 : 0 < a) (h1 : b = a + 1) (h2 : b ≤ K) (h3 : c ≠ a) (h4 : c ≠ b) : False := by
  subst h1
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 1 := ⟨a - 1, by omega⟩
  have e1 := h t (by omega)
  have e2 := h (t + 1) (by omega)
  have e3 := h (t + 2) (by omega)
  have i := isl t
  rw [e1, e2, e3, decide_eq_false (show ¬ t + 1 ≤ t by omega), decide_eq_false (show ¬ t + 1 + 1 ≤ t by omega),
    decide_eq_true (show t + 1 ≤ t + 1 by omega), decide_eq_false (show ¬ t + 1 + 1 ≤ t + 1 by omega),
    decide_eq_true (show t + 1 ≤ t + 2 by omega), decide_eq_true (show t + 1 + 1 ≤ t + 2 by omega),
    show decide (c ≤ t + 1) = decide (c ≤ t) from decide_eq_decide.mpr (by omega),
    show decide (c ≤ t + 2) = decide (c ≤ t) from decide_eq_decide.mpr (by omega)] at i
  revert i
  cases s <;> cases decide (c ≤ t) <;> simp

end lay

/-! From the points to a finite configuration -/

/-- Class of a point without a change at slot 0. -/
def Wc (n : ℕ) (f : ℕ → Bool) (s : Bool) (u v k : ℕ) : Prop :=
  f 0 = s ∧ ∀ m ≤ n - 1, f (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))

/-- 1 if the change in cell `k` is late. -/
def lt (f : ℕ → Bool) (t : ℕ) : ℕ := (f (t + 1) == f t).toNat

lemma lt_lt (f : ℕ → Bool) (t : ℕ) : lt f t < 2 := by
  unfold lt; cases (f (t + 1) == f t) <;> decide

lemma lt_eq (f : ℕ → Bool) (t : ℕ) : f (t + 1) = (f t ^^ decide (lt f t = 0)) := by
  unfold lt; cases f (t + 1) <;> cases f t <;> rfl

lemma lt_one (f : ℕ → Bool) (t : ℕ) : lt f t = 1 ↔ f (t + 1) = f t := by
  unfold lt; cases f (t + 1) <;> cases f t <;> simp

lemma dd {a b c d : ℕ} (h : a ≤ b ↔ c < d) : decide (a ≤ b) = decide (c < d) := decide_eq_decide.mpr h

lemma ex_std {n : ℕ} {f : ℕ → Bool} {s : Bool} {u v k : ℕ} (h : Wc n f s u v k)
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2)) (h1 : u ≠ v) (h2 : u ≠ k) (h3 : v ≠ k)
    (hn : 1 ≤ n) :
    Ds (2 * n - 1) f s (2 * u + 2 + lt f (2 * u + 1)) (2 * v + 2 + lt f (2 * v + 1)) (2 * k + 2 + lt f (2 * k + 1)) := by
  have a1 := lt_lt f (2 * u + 1)
  have a2 := lt_lt f (2 * v + 1)
  have a3 := lt_lt f (2 * k + 1)
  intro t ht
  rcases t with _ | t
  · rw [h.1, decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; simp
  rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
  · rw [h.2 q (by omega), dd (show 2 * u + 2 + lt f (2 * u + 1) ≤ 2 * q + 1 ↔ u < q by omega),
      dd (show 2 * v + 2 + lt f (2 * v + 1) ≤ 2 * q + 1 ↔ v < q by omega),
      dd (show 2 * k + 2 + lt f (2 * k + 1) ≤ 2 * q + 1 ↔ k < q by omega)]
  · have b0 := h.2 q (by omega)
    by_cases c1 : q = u
    · subst c1
      rw [lt_eq f, b0, dd (show 2 * v + 2 + lt f (2 * v + 1) ≤ 2 * q + 1 + 1 ↔ v < q by omega),
        dd (show 2 * k + 2 + lt f (2 * k + 1) ≤ 2 * q + 1 + 1 ↔ k < q by omega),
        show decide (2 * q + 2 + lt f (2 * q + 1) ≤ 2 * q + 1 + 1) = decide (lt f (2 * q + 1) = 0) from
          decide_eq_decide.mpr (by omega), decide_eq_false (lt_irrefl q)]
      generalize decide (lt f (2 * q + 1) = 0) = z
      cases s <;> cases z <;> cases decide (v < q) <;> cases decide (k < q) <;> rfl
    by_cases c2 : q = v
    · subst c2
      rw [lt_eq f, b0, dd (show 2 * u + 2 + lt f (2 * u + 1) ≤ 2 * q + 1 + 1 ↔ u < q by omega),
        dd (show 2 * k + 2 + lt f (2 * k + 1) ≤ 2 * q + 1 + 1 ↔ k < q by omega),
        show decide (2 * q + 2 + lt f (2 * q + 1) ≤ 2 * q + 1 + 1) = decide (lt f (2 * q + 1) = 0) from
          decide_eq_decide.mpr (by omega), decide_eq_false (lt_irrefl q)]
      generalize decide (lt f (2 * q + 1) = 0) = z
      cases s <;> cases z <;> cases decide (u < q) <;> cases decide (k < q) <;> rfl
    by_cases c3 : q = k
    · subst c3
      rw [lt_eq f, b0, dd (show 2 * u + 2 + lt f (2 * u + 1) ≤ 2 * q + 1 + 1 ↔ u < q by omega),
        dd (show 2 * v + 2 + lt f (2 * v + 1) ≤ 2 * q + 1 + 1 ↔ v < q by omega),
        show decide (2 * q + 2 + lt f (2 * q + 1) ≤ 2 * q + 1 + 1) = decide (lt f (2 * q + 1) = 0) from
          decide_eq_decide.mpr (by omega), decide_eq_false (lt_irrefl q)]
      generalize decide (lt f (2 * q + 1) = 0) = z
      cases s <;> cases z <;> cases decide (u < q) <;> cases decide (v < q) <;> rfl
    · have e := fill h isl (q := q) (by omega) c1 c2 c3
      rw [show 2 * q + 1 + 1 = 2 * q + 2 by ring, e, b0,
        dd (show 2 * u + 2 + lt f (2 * u + 1) ≤ 2 * q + 2 ↔ u < q by omega),
        dd (show 2 * v + 2 + lt f (2 * v + 1) ≤ 2 * q + 2 ↔ v < q by omega),
        dd (show 2 * k + 2 + lt f (2 * k + 1) ≤ 2 * q + 2 ↔ k < q by omega)]

lemma ex_x {n i j : ℕ} {f : ℕ → Bool} {s : Bool} (hj : j < n - 2) (hij : i < j) (x0 : f 0 = s) (x1 : f 1 = !s)
    (hw : ∀ m ≤ n - 2, f (2 * m + 2) = (!s ^^ (decide (i < m) ^^ decide (j < m))))
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2)) (anti : f (0 + (2 * n - 1)) = !(f 0)) :
    Ds (2 * n - 1) f s (2 * i + 3 + lt f (2 * i + 2)) (2 * j + 3 + lt f (2 * j + 2)) 1 := by
  have a1 := lt_lt f (2 * i + 2)
  have a2 := lt_lt f (2 * j + 2)
  intro t ht
  rcases t with _ | _ | t
  · rw [x0, decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega)]; simp
  · rw [x1, decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_true (by omega)]; simp
  rw [decide_eq_true (show 1 ≤ t + 1 + 1 by omega)]
  rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
  · rw [show 2 * q + 1 + 1 = 2 * q + 2 by ring, hw q (by omega),
      dd (show 2 * i + 3 + lt f (2 * i + 2) ≤ 2 * q + 2 ↔ i < q by omega),
      dd (show 2 * j + 3 + lt f (2 * j + 2) ≤ 2 * q + 2 ↔ j < q by omega)]
    cases s <;> cases decide (i < q) <;> cases decide (j < q) <;> rfl
  · have b0 := hw q (by omega)
    rw [show 2 * q + 1 + 1 + 1 = 2 * q + 2 + 1 by ring]
    by_cases c1 : q = i
    · subst c1
      rw [lt_eq f, b0, dd (show 2 * j + 3 + lt f (2 * j + 2) ≤ 2 * q + 2 + 1 ↔ j < q by omega),
        show decide (2 * q + 3 + lt f (2 * q + 2) ≤ 2 * q + 2 + 1) = decide (lt f (2 * q + 2) = 0) from
          decide_eq_decide.mpr (by omega), decide_eq_false (lt_irrefl q)]
      generalize decide (lt f (2 * q + 2) = 0) = z
      cases s <;> cases z <;> cases decide (j < q) <;> rfl
    by_cases c2 : q = j
    · subst c2
      rw [lt_eq f, b0, dd (show 2 * i + 3 + lt f (2 * i + 2) ≤ 2 * q + 2 + 1 ↔ i < q by omega),
        show decide (2 * q + 3 + lt f (2 * q + 2) ≤ 2 * q + 2 + 1) = decide (lt f (2 * q + 2) = 0) from
          decide_eq_decide.mpr (by omega), decide_eq_false (lt_irrefl q)]
      generalize decide (lt f (2 * q + 2) = 0) = z
      cases s <;> cases z <;> cases decide (i < q) <;> rfl
    rw [dd (show 2 * i + 3 + lt f (2 * i + 2) ≤ 2 * q + 2 + 1 ↔ i < q by omega),
      dd (show 2 * j + 3 + lt f (2 * j + 2) ≤ 2 * q + 2 + 1 ↔ j < q by omega)]
    by_cases c3 : q = n - 2
    · rw [show 2 * q + 2 + 1 = 0 + (2 * n - 1) by omega, anti, x0, decide_eq_true (show i < q by omega),
        decide_eq_true (show j < q by omega)]
      cases s <;> rfl
    · have e : f (2 * q + 4) = f (2 * q + 2) := by
        rw [show 2 * q + 4 = 2 * (q + 1) + 2 by ring, hw (q + 1) (by omega), b0,
          dl (show i < q + 1 ↔ i < q by omega), dl (show j < q + 1 ↔ j < q by omega)]
      have e' : f (2 * q + 2 + 1) = f (2 * q + 2) := by
        by_contra hne
        exact hne ((isl (2 * q + 2) (Ne.symm hne)).trans e)
      rw [e', b0]
      cases s <;> cases decide (i < q) <;> cases decide (j < q) <;> rfl

/-- The point with the word `f` has the code `q` and the word number `m`. -/
structure Mm (n Z S : ℕ) (κ : ℕ → ℕ) (q : ℕ) (f : ℕ → Bool) (m : ℕ) : Prop where
  lt : m < 8
  ds : Ds (2 * n - 1) f (b1 q 0) (ps n Z κ (p1 q m)) (ps n Z κ (p2 q m)) (ps n Z κ (p3 q m))
  c1 : Ct Z (p1 q m)
  c2 : Ct Z (p2 q m)
  c3 : Ct Z (p3 q m)
  nb : bad S q m = false
  im : b1 q 1 = false → Wc n f (b1 q 0) (κ (ei q 4)) (κ (ei q 8)) (κ (ei q 12)) ∧
    (4 ≤ m ↔ f (2 * κ (ei q 12) + 2) = f (2 * κ (ei q 12) + 1))

section link
variable {n Z f : ℕ} {κ : ℕ → ℕ}

lemma Lay.inj (Y : Lay n Z f κ) {e e' : ℕ} (h : e < e') (h' : e' < Z) : κ e < κ e' := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt h
  induction j with
  | zero => exact (Y.st e (by omega)).1
  | succ j ih => exact (ih (by omega) (by omega)).trans (Y.st (e + j + 1) (by omega)).1

lemma Lay.ne (Y : Lay n Z f κ) {e e' : ℕ} (h1 : e < Z) (h' : e' < Z) (h : e ≠ e') : κ e ≠ κ e' := by
  rcases Nat.lt_or_gt_of_ne h with c | c
  · exact (Y.inj c h').ne
  · exact (Y.inj c h1).ne'

lemma Lay.top (Y : Lay n Z f κ) {e : ℕ} (h : e < Z) : κ e + 2 ≤ n := by
  have := Y.k1
  rcases Nat.eq_or_lt_of_le (show e ≤ Z - 1 by omega) with rfl | g
  · omega
  · have := Y.inj g (by omega); omega

lemma aj_no (Y : Lay n Z f κ) {g : ℕ → Bool} {s : Bool} {a b c : ℕ} (ha : Ct Z a) (hb : Ct Z b) (hc : Ct Z c)
    (h : Ds (2 * n - 1) g s (ps n Z κ a) (ps n Z κ b) (ps n Z κ c)) (n1 : c ≠ a) (n2 : c ≠ b)
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) : aj (SL Z f) a b = false := by
  by_contra k
  rw [Bool.not_eq_false, aj, Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.beq_eq, b1_tb] at k
  obtain ⟨rfl, k1, k2⟩ := k
  have z1 := Y.z1
  have l := hb.2.1
  have e1 := ps_zero Y (by omega) k2
  have e2 := ps_unit Y (show a + 1 < 3 * Z by omega) (by omega)
  have t1 := ps_ct Y ha c
  have t2 := ps_ct Y hc a
  have t3 := ps_ct Y hb c
  have t4 := ps_ct Y hc (a + 2)
  have t5 := ps_ct Y ha 0
  have t6 := ps_mono Y (show a + 2 ≤ 3 * Z by omega)
  rw [ps_top Y le_rfl] at t6
  rw [ps_0] at t5
  have h0 := ha.1
  refine h.no isl (by omega) (by rw [show a + 2 = a + 1 + 1 by ring, e2, e1]) t6 (by omega) (by omega)

lemma mm_std (Y : Lay n Z f κ) {q : ℕ} {g : ℕ → Bool} (h0 : b1 q 1 = false) (e1 : ei q 4 < Z) (e2 : ei q 8 < Z)
    (e3 : ei q 12 < Z) (n1 : ei q 4 ≠ ei q 8) (n2 : ei q 12 ≠ ei q 4) (n3 : ei q 12 ≠ ei q 8)
    (h : Wc n g (b1 q 0) (κ (ei q 4)) (κ (ei q 8)) (κ (ei q 12)))
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2))
    (f1 : fg q = 1 → g (2 * κ (ei q 12) + 2) ≠ g (2 * κ (ei q 12) + 1))
    (f2 : fg q = 2 → g (2 * κ (ei q 12) + 2) = g (2 * κ (ei q 12) + 1)) :
    ∃ m, Mm n Z (SL Z f) κ q g m := by
  have D := ex_std h isl (Y.ne e1 e2 n1) (Y.ne e1 e3 n2.symm) (Y.ne e2 e3 n3.symm) (by have := Y.top e1; omega)
  have a1 := lt_lt g (2 * κ (ei q 4) + 1)
  have a2 := lt_lt g (2 * κ (ei q 8) + 1)
  have a3 := lt_lt g (2 * κ (ei q 12) + 1)
  have l3 := lt_one g (2 * κ (ei q 12) + 1)
  rw [show 2 * κ (ei q 12) + 1 + 1 = 2 * κ (ei q 12) + 2 by ring] at l3
  generalize lt g (2 * κ (ei q 4) + 1) = g1 at *
  generalize lt g (2 * κ (ei q 8) + 1) = g2 at *
  generalize lt g (2 * κ (ei q 12) + 1) = g3 at *
  have P1 : p1 q (g1 + 2 * g2 + 4 * g3) = 3 * ei q 4 + 2 + g1 := by rw [p1, h0, cond_false]; omega
  have P2 : p2 q (g1 + 2 * g2 + 4 * g3) = 3 * ei q 8 + 2 + g2 := by rw [p2, h0, cond_false]; omega
  have P3 : p3 q (g1 + 2 * g2 + 4 * g3) = 3 * ei q 12 + 2 + g3 := by rw [p3, h0, cond_false]; omega
  have ev : ∀ e r, e < Z → r < 2 → ps n Z κ (3 * e + 2 + r) = 2 * κ e + 2 + r := by
    intro e r he hr
    have := ps_c (n := n) (Z := Z) (κ := κ) e (r + 1) (by omega) he
    rw [show 3 * e + 2 + r = 3 * e + 1 + (r + 1) by ring, this]; ring
  have C1 : Ct Z (3 * ei q 4 + 2 + g1) := ⟨by omega, by omega, by omega⟩
  have C2 : Ct Z (3 * ei q 8 + 2 + g2) := ⟨by omega, by omega, by omega⟩
  have C3 : Ct Z (3 * ei q 12 + 2 + g3) := ⟨by omega, by omega, by omega⟩
  rw [← ev _ _ e1 a1, ← ev _ _ e2 a2, ← ev _ _ e3 a3] at D
  refine ⟨g1 + 2 * g2 + 4 * g3, by omega, by rw [P1, P2, P3]; exact D, by rw [P1]; exact C1, by rw [P2]; exact C2,
    by rw [P3]; exact C3, ?_, fun _ => ⟨h, ?_⟩⟩
  · rw [bad, h0, cond_false, P1, P2, P3]
    rw [aj_no Y C1 C2 C3 D (by omega) (by omega) isl, aj_no Y C2 C1 C3 D.p1 (by omega) (by omega) isl,
      aj_no Y C1 C3 C2 D.p2 (by omega) (by omega) isl, aj_no Y C3 C1 C2 D.p2.p1 (by omega) (by omega) isl,
      aj_no Y C2 C3 C1 D.p1.p2 (by omega) (by omega) isl, aj_no Y C3 C2 C1 D.p2.p1.p2 (by omega) (by omega) isl]
    simp only [Bool.or_false, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beqf]
    constructor
    · by_cases c : fg q = 1
      · right
        have := f1 c
        cases r : Nat.ble 4 (g1 + 2 * g2 + 4 * g3) with
        | false => rfl
        | true => have := Nat.le_of_ble_eq_true r; exact absurd (l3.mp (by omega)) (f1 c)
      · exact Or.inl c
    · by_cases c : fg q = 2
      · right
        have := l3.mpr (f2 c)
        cases r : Nat.blt (g1 + 2 * g2 + 4 * g3) 4 with
        | false => rfl
        | true => rw [Nat.blt_eq] at r; omega
      · exact Or.inl c
  · rw [← l3]; omega

lemma mm_x (Y : Lay n Z f κ) {q i j : ℕ} {g : ℕ → Bool} (h0 : b1 q 1 = true) (e1 : ei q 4 + 1 < Z) (e2 : ei q 8 + 1 < Z)
    (k1 : κ (ei q 4) = i) (k1' : κ (ei q 4 + 1) = i + 1) (k2 : κ (ei q 8) = j) (k2' : κ (ei q 8 + 1) = j + 1)
    (hj : j < n - 2) (hij : i < j) (x0 : g 0 = b1 q 0) (x1 : g 1 = !(b1 q 0))
    (hw : ∀ m ≤ n - 2, g (2 * m + 2) = (!(b1 q 0) ^^ (decide (i < m) ^^ decide (j < m))))
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) (anti : g (0 + (2 * n - 1)) = !(g 0)) :
    ∃ m, Mm n Z (SL Z f) κ q g m := by
  have D := ex_x hj hij x0 x1 hw isl anti
  have a1 := lt_lt g (2 * i + 2)
  have a2 := lt_lt g (2 * j + 2)
  generalize lt g (2 * i + 2) = g1 at *
  generalize lt g (2 * j + 2) = g2 at *
  have P1 : p1 q (g1 + 2 * g2) = 3 * ei q 4 + 3 + 2 * g1 := by rw [p1, h0, cond_true]; omega
  have P2 : p2 q (g1 + 2 * g2) = 3 * ei q 8 + 3 + 2 * g2 := by rw [p2, h0, cond_true]; omega
  have P3 : p3 q (g1 + 2 * g2) = 1 := by rw [p3, h0, cond_true]
  have ev : ∀ e r, e + 1 < Z → r < 2 → κ (e + 1) = κ e + 1 → ps n Z κ (3 * e + 3 + 2 * r) = 2 * κ e + 3 + r := by
    intro e r he hr hk
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
    · exact ps_c (n := n) (Z := Z) (κ := κ) e 2 (by omega) (by omega)
    · have := ps_c (n := n) (Z := Z) (κ := κ) (e + 1) 1 (by omega) he
      rw [show 3 * e + 3 + 2 * 1 = 3 * (e + 1) + 1 + 1 by ring, this, hk]; ring
  have one : ps n Z κ 1 = 1 := by
    have := ps_c (n := n) (Z := Z) (κ := κ) 0 0 (by omega) Y.z0
    rw [Y.k0] at this; exact this
  have E1 := ev _ _ e1 a1 (by rw [k1, k1'])
  have E2 := ev _ _ e2 a2 (by rw [k2, k2'])
  rw [k1] at E1
  rw [k2] at E2
  refine ⟨g1 + 2 * g2, by omega, by rw [P1, P2, P3, one, E1, E2]; exact D, by rw [P1]; exact ⟨by omega, by omega, by omega⟩,
    by rw [P2]; exact ⟨by omega, by omega, by omega⟩, by rw [P3]; exact ⟨by omega, by omega, by omega⟩, ?_, fun h => ?_⟩
  · rw [bad, h0, cond_true]
    cases r : Nat.ble 4 (g1 + 2 * g2) with
    | false => rfl
    | true => have := Nat.le_of_ble_eq_true r; omega
  · rw [h0] at h; cases h

lemma Mm.rd (Y : Lay n Z f κ) {S q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S κ q g m) {t : ℕ} (ht : t < 40) :
    g (ps n Z κ t) = (wd q m).testBit t := by
  have b : ps n Z κ t ≤ 2 * n - 1 := by
    have := ps_mono Y (show t ≤ 39 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 39 by have := Y.z1; omega)] at this
  rw [wd_tb ht, M.ds _ b, decide_eq_decide.mpr (ps_ct Y M.c1 t), decide_eq_decide.mpr (ps_ct Y M.c2 t),
    decide_eq_decide.mpr (ps_ct Y M.c3 t)]

lemma Mm.sl (Y : Lay n Z f κ) {S q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S κ q g m) {e d : ℕ} (he : e < 39)
    (h1 : ps n Z κ e ≤ d) (h2 : d < ps n Z κ (e + 1)) :
    g d = (wd q m).testBit e ∧ g (d + 1) = (wd q m).testBit (e + 1) := by
  have b : ps n Z κ (e + 1) ≤ 2 * n - 1 := by
    have := ps_mono Y (show e + 1 ≤ 39 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 39 by have := Y.z1; omega)] at this
  have i1 := ps_in Y M.c1 h1 h2
  have i2 := ps_in Y M.c2 h1 h2
  have i3 := ps_in Y M.c3 h1 h2
  rw [wd_tb (by omega), wd_tb (by omega), M.ds _ (by omega), M.ds _ (by omega), decide_eq_decide.mpr i1.1,
    decide_eq_decide.mpr i2.1, decide_eq_decide.mpr i3.1, decide_eq_decide.mpr i1.2,
    decide_eq_decide.mpr i2.2, decide_eq_decide.mpr i3.2]
  exact ⟨rfl, rfl⟩

/-- Order of two points with the direction `D` at tick `t`. -/
def Zo (K D t : ℕ) : Bool := if D < K then decide (D < t) else decide (t ≤ D - K)

lemma Zo_tt {K D t : ℕ} : Zo K D t = true ↔ (D < K ∧ D < t) ∨ (K ≤ D ∧ t ≤ D - K) := by
  unfold Zo
  split_ifs <;> simp <;> omega

lemma Zo_rev {K D E t : ℕ} (h : E + K = D ∨ D + K = E) (h1 : D < 2 * K) (h2 : E < 2 * K) : Zo K E t = !(Zo K D t) := by
  rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, Zo_tt, Zo_tt]
  omega

lemma Zo_tr {K a b c t : ℕ} (ha : a < 2 * K) (hb : b < 2 * K) (hc : c < 2 * K) (ht : t ≤ K)
    (h : let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * K - p
      let u := turn a b
      let v := turn b c
      let w := turn c a
      (2 ≤ u ∧ u ≤ K ∧ 2 ≤ v ∧ v ≤ K ∧ 2 ≤ w ∧ w ≤ K) ∨
      (K ≤ u ∧ u + 2 ≤ 2 * K ∧ K ≤ v ∧ v + 2 ≤ 2 * K ∧ K ≤ w ∧ w + 2 ≤ 2 * K))
    (h1 : Zo K a t = true) (h2 : Zo K b t = true) : Zo K c t = false := by
  rw [← Bool.not_eq_true]
  rw [Zo_tt] at *
  intro h3
  dsimp only at h
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;> split_ifs at h <;> omega
end link

section close
variable {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool}

lemma nx_ok {n Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) {i j A B q : ℕ} (hA : A + 1 < Z) (hB : B + 1 < Z)
    (kA : κ A = i ∧ κ (A + 1) = i + 1) (kB : κ B = j ∧ κ (B + 1) = j + 1) (h : nx A B q = true)
    (h4 : ei q 4 < Z) (h8 : ei q 8 < Z) (h12 : ei q 12 < Z) :
    ¬ Bx i j (b1 q 0) (κ (ei q 4)) (κ (ei q 8)) (κ (ei q 12)) := by
  have iq : ∀ {e e' : ℕ}, e < Z → e' < Z → κ e = κ e' → e = e' := by
    intro e e' a b c
    by_contra g
    exact Y.ne a b g c
  have lq : ∀ {e e' : ℕ}, e < Z → e' < Z → κ e < κ e' → e < e' := by
    intro e e' a b c
    by_contra g
    rcases Nat.eq_or_lt_of_le (not_lt.mp g) with g | g
    · rw [g] at c; exact lt_irrefl _ c
    · exact lt_asymm c (Y.inj g a)
  rintro ⟨hs, e, e', g1, g2⟩
  unfold nx at h
  rw [hs, Bool.true_and, Bool.not_eq_true'] at h
  refine Bool.eq_false_iff.mp h ?_
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]
  exact ⟨iq h4 hA (e.trans kA.2.symm), iq h8 (by omega) (e'.trans kB.1.symm), lq hA h12 (by rw [kA.2]; exact g1),
    lq h12 (by omega) (by rw [kB.1]; exact g2)⟩

lemma chain (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v k : ℕ} {H : ℕ} (full : ∀ m, k ≤ m → m < H → m < n - 1 → m ≠ u → m ≠ v → ∃ x, Wc n (b x) s u v m) (huv : u < v) (hv : v < n - 1) {x : Fin N} (hx : Wc n (b x) s u v k)
    (hh : b x (2 * k + 2) = b x (2 * k + 1)) : ∀ (j : ℕ) (y : Fin N), k + j ≤ H → k + j < n - 1 → (u < k ∨ k + j < u) →
    (v < k ∨ k + j < v) → Wc n (b y) s u v (k + j) → b y (2 * (k + j) + 2) = b y (2 * (k + j) + 1) := by
  intro j
  induction j with
  | zero =>
    intro y h0 h1 h2 h3 hy
    have : x = y := by
      by_contra hne
      obtain ⟨t, ht, a1, a2⟩ := differ bd rev anti fit hne
      rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
      · exact a2 (by rw [hx.2 m (by omega), hy.2 m (by omega)]; rfl)
      · exact a1 (by rw [hx.2 m (by omega), hy.2 m (by omega)]; rfl)
    subst this
    exact hh
  | succ j ih =>
    intro y h0 h1 h2 h3 hy
    obtain ⟨z, hz⟩ := full (k + j) (by omega) (by omega) (by omega) (by omega) (by omega)
    have := ih z (by omega) (by omega) (by omega) (by omega) hz
    have hy' : Wc n (b y) s u v (k + j + 1) := hy
    have g1 : k + j + 1 < n - 1 := by omega
    have g2 : u ≠ k + j := by omega
    have g3 : u ≠ k + j + 1 := by omega
    have g4 : v ≠ k + j := by omega
    have g5 : v ≠ k + j + 1 := by omega
    exact step bd rev anti isl fit hz hy' g1 g2 g3 g4 g5 this

/-! Meaning of the rules -/

/-- Values of the symbols. -/
def ev (n i j k : ℕ) : ℕ → ℕ
  | 0 => i | 1 => i + 1 | 2 => j | 3 => j + 1 | 4 => 0 | 5 => i - 1 | 6 => i + 2 | 7 => j - 1 | 8 => j + 2 | 9 => n - 2
  | 10 => i + 3 | 11 => j - 2 | 12 => 0 | _ => k

lemma ev_c {n i j k s : ℕ} (h : s < 13) : ev n i j k s = ev n i j 0 s := by interval_cases s <;> rfl

/-- The point `x` has the code `q`, with the cells `e`. -/
def Inn (n : ℕ) (b : Fin N → ℕ → Bool) (i j : ℕ) (e : ℕ → ℕ) (q : ℕ) (x : Fin N) : Prop :=
  if b1 q 1 = true then b x 0 = b1 q 0 ∧ ∀ m ≤ n - 2, b x (2 * m + 2) = (!(b1 q 0) ^^ (decide (i < m) ^^ decide (j < m)))
  else Wc n (b x) (b1 q 0) (e (ei q 4)) (e (ei q 8)) (e (ei q 12))

def Ors (n : ℕ) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (i j : ℕ) (e : ℕ → ℕ) (q q' t : ℕ) : Prop :=
  ∀ x y, Inn n b i j e q x → Inn n b i j e q' y → Zo (2 * n - 1) (d x y) t = true

def tv (e : ℕ → ℕ) (tc : ℕ) : ℕ := if tc % 4 = 3 then 0 else 2 * e (tc / 4) + 1 + tc % 4

/-- The order of the two points of the rule `ρ` when the moving cell is `k`. -/
def OrS (n : ℕ) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (i j k ρ : ℕ) : Prop :=
  Ors n d b i j (ev n i j k) (c1 ρ) (c2 ρ) (tv (ev n i j k) (ct ρ))

/-- The rule is true: the order passes from each cell of the range to each later cell. -/
def Tru (n : ℕ) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (i j ρ : ℕ) : Prop :=
  ∀ k l, ev n i j 0 (lo ρ) ≤ k → k < l → l ≤ ev n i j 0 (hi ρ) → OrS n d b i j k ρ → OrS n d b i j l ρ

lemma Tru.of_step {ρ i j : ℕ} (h : ∀ k, ev n i j 0 (lo ρ) ≤ k → k + 1 ≤ ev n i j 0 (hi ρ) → OrS n d b i j k ρ → OrS n d b i j (k + 1) ρ) :
    Tru n d b i j ρ := by
  intro k l h1 h2 h3 h4
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt h2
  clear h2
  induction r with
  | zero => exact h _ h1 h3 h4
  | succ r ih => exact h _ (by omega) h3 (ih (by omega))

lemma Inn.uniq (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) {i j : ℕ} {e : ℕ → ℕ} {q : ℕ} {x y : Fin N}
    (hx : Inn n b i j e q x) (hy : Inn n b i j e q y) : x = y := by
  by_contra hne
  obtain ⟨t, ht, a1, a2⟩ := differ bd rev anti fit hne
  unfold Inn at hx hy
  split_ifs at hx hy with h
  · rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
    · rcases m with _ | m
      · exact a1 (by rw [Nat.mul_zero, hx.1, hy.1])
      · exact a1 (by rw [show 2 * (m + 1) = 2 * m + 2 by ring, hx.2 m (by omega), hy.2 m (by omega)])
    · exact a2 (by rw [show 2 * m + 1 + 1 = 2 * m + 2 by ring, hx.2 m (by omega), hy.2 m (by omega)])
  · rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
    · exact a2 (by rw [hx.2 m (by omega), hy.2 m (by omega)])
    · exact a1 (by rw [hx.2 m (by omega), hy.2 m (by omega)])

section sym
variable {Z T e i j k : ℕ} {κ : ℕ → ℕ} (hT : ∀ s < 13, nb T s < Z → κ (nb T s) = ev n i j 0 s) (he : κ e = k)
include hT he

lemma tu_ok {s : ℕ} (h : s ≤ 13) (h' : tu T e s < Z) : κ (tu T e s) = ev n i j k s := by
  unfold tu at *
  cases c : Nat.beq s 13 with
  | true =>
    have := Nat.eq_of_beq_eq_true c
    subst this
    exact he
  | false =>
    rw [c, cond_false] at h'
    have := Nat.ne_of_beq_eq_false c
    rw [cond_false, hT s (by omega) h', ev_c (k := k) (by omega)]

lemma mn_ok {c q a : ℕ} (h : mn Z T e c q a = true) : κ (ei q a) = ev n i j k (ei c a) := by
  simp only [mn, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h2] at h3 ⊢
  exact tu_ok hT he h1 h3

lemma mcd_ok {c q : ℕ} (h : mcd Z T e c q = true) (x : Fin N) : Inn n b i j κ q x ↔ Inn n b i j (ev n i j k) c x := by
  simp only [mcd, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : b1 c 0 = b1 q 0 := by revert h1; cases b1 c 0 <;> cases b1 q 0 <;> decide
  have e2 : b1 c 1 = b1 q 1 := by revert h2; cases b1 c 1 <;> cases b1 q 1 <;> decide
  unfold Inn
  rw [e1, e2]
  by_cases g : b1 q 1 = true
  · rw [if_pos g, if_pos g]
  · rw [if_neg g, if_neg g]
    rw [e2] at h3
    obtain ⟨a, a', a''⟩ := h3.resolve_left g
    rw [mn_ok hT he a, mn_ok hT he a', mn_ok hT he a'']

lemma mrr_ok {ρ q q' t : ℕ} (h : mrr Z T e ρ q q' t = true) :
    Ors n d b i j κ q q' (ps n Z κ t) ↔ OrS n d b i j k ρ := by
  simp only [mrr, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e : ps n Z κ t = tv (ev n i j k) (ct ρ) := by
    unfold mtk at h3
    unfold tv
    cases c : Nat.beq (ct ρ % 4) 3 with
    | true =>
      rw [c, cond_true, Nat.beq_eq] at h3
      rw [if_pos (Nat.eq_of_beq_eq_true c), h3, ps_0]
    | false =>
      rw [c, cond_false] at h3
      simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at h3
      have := Nat.ne_of_beq_eq_false c
      rw [if_neg this, h3.2.2, ps_c _ _ (by omega) h3.2.1, tu_ok hT he h3.1 h3.2.1]
  unfold OrS Ors
  rw [e]
  simp only [mcd_ok (b := b) hT he h1, mcd_ok (b := b) hT he h2]
end sym

theorem close {Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧
        (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1)))
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {i j : ℕ} (hij : i + 1 < j) (hj : j < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ¬ Bx i j s u v k → ∃ x, Wc n (b x) s u v k) {x y : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))
    (hV : ∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (Wc n (b p) s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        Vv (4 * (if k < i then 0 else if k < j then 1 else 2) + 0 + (if s = true then 1 else 0)) = 1)) ∧
      (s = false → Wc n (b p) s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        Vv (4 * (if k < i then 0 else if k < j then 1 else 2) + 2 + (if s = true then 1 else 0)) = 1)))
    {A B : ℕ} (hA : A + 1 < Z) (hB : B + 1 < Z)
    (kA : κ A = i ∧ κ (A + 1) = i + 1) (kB : κ B = j ∧ κ (B + 1) = j + 1) (AB : A + 1 < B)
    {TT : ℕ} (hT : ∀ s < 13, nb TT s < Z → κ (nb TT s) = ev n i j 0 s) {G : List ℕ} {g : ℕ}
    (hG : ∀ r < g, Tru n d b i j (G.getD r 0)) {E k : ℕ}
    (hE : E ≠ 0 → κ (E - 1) = k ∧ κ E = k + 1 ∧ OrS n d b i j k (G.getD g 0) ∧ ¬ OrS n d b i j (k + 1) (G.getD g 0))
    {P Q nR RQ RI : ℕ} {T : Tr} (h : ckA Z f A B TT G g E P Q nR RQ RI T = true) : False := by
  have isF_ok : ∀ r, isF Z A B r = true → b1 r 1 = false ∧ ei r 4 < ei r 8 ∧ ei r 8 < Z ∧ ei r 12 < Z ∧
      ei r 12 ≠ ei r 4 ∧ ei r 12 ≠ ei r 8 ∧ ∀ z, Wc n (b z) (b1 r 0) (κ (ei r 4)) (κ (ei r 8)) (κ (ei r 12)) →
        (b z (2 * κ (ei r 12) + 2) = b z (2 * κ (ei r 12) + 1) ↔ Vv (gi A B r) = 1) := by
    intro r hr
    simp only [isF, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq, beqf] at hr
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hr
    have T1 := Y.top h2
    have c1 : κ (ei r 12) < i ↔ ei r 12 < A := by
      rw [← kA.1]
      refine ⟨fun g => ?_, fun g => Y.inj g (by omega)⟩
      by_contra g'
      have := Y.inj (show A < ei r 12 by omega) h2
      omega
    have c2 : κ (ei r 12) < j ↔ ei r 12 < B := by
      rw [← kB.1]
      refine ⟨fun g => ?_, fun g => Y.inj g (by omega)⟩
      by_contra g'
      have := Y.inj (show B < ei r 12 by omega) h2
      omega
    have n1 := Y.ne h2 (by omega) h3
    have n2 := Y.ne h2 (by omega) h4
    have n3 := Y.ne h2 (by omega) h5
    have n4 := Y.ne h2 (by omega) h6
    rw [kA.1] at n1
    rw [kA.2] at n2
    rw [kB.1] at n3
    rw [kB.2] at n4
    rcases h1 with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
    · refine ⟨h0, by omega, by omega, h2, by omega, by omega, fun z hz => ?_⟩
      rw [e1, e2, kA.1, kB.2] at hz
      have := (hV _ _ z (by omega) n1 n2 n3 n4).1 hz
      simp only [c1, c2] at this
      rw [this, gi, if_pos e1]
    · refine ⟨h0, by omega, by omega, h2, by omega, by omega, fun z hz => ?_⟩
      rw [e1, e2, kA.2, kB.1] at hz
      have := (hV _ _ z (by omega) n1 n2 n3 n4).2 e0 hz
      simp only [c1, c2] at this
      rw [this, gi, if_neg (show ¬ ei r 4 = A by omega)]
  have wnk : ∀ e, wn A B e = true → κ e = i ∨ κ e = i + 1 ∨ κ e = j ∨ κ e = j + 1 := by
    intro e he
    simp only [wn, Bool.or_eq_true, Nat.beq_eq] at he
    rcases he with (rfl | rfl) | (rfl | rfl)
    · exact Or.inl kA.1
    · exact Or.inr (Or.inl kA.2)
    · exact Or.inr (Or.inr (Or.inl kB.1))
    · exact Or.inr (Or.inr (Or.inr kB.2))
  have wfix : ∀ r, isF Z A B r = true → (κ (ei r 4) = i ∨ κ (ei r 4) = i + 1 ∨ κ (ei r 4) = j ∨ κ (ei r 4) = j + 1) ∧
      (κ (ei r 8) = i ∨ κ (ei r 8) = i + 1 ∨ κ (ei r 8) = j ∨ κ (ei r 8) = j + 1) ∧
      ¬ Bx i j (b1 r 0) (κ (ei r 4)) (κ (ei r 8)) (κ (ei r 12)) := by
    intro r hr
    simp only [isF, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hr
    rcases hr.2.1 with ⟨a1, a2⟩ | ⟨a0, a1, a2⟩
    · rw [a1, a2]; exact ⟨Or.inl kA.1, Or.inr (Or.inr (Or.inr kB.2)), fun h => by have h := h.2; rw [kA.1, kB.2] at h; omega⟩
    · rw [a1, a2]; exact ⟨Or.inr (Or.inl kA.2), Or.inr (Or.inr (Or.inl kB.1)), fun h => by have a := h.1; rw [a0] at a; exact absurd a (by decide)⟩
  have ex : ∀ r, okc Z A B r = true → ∃ z m, Mm n Z (SL Z f) κ r (b z) m ∧ Inn n b i j κ r z := by
    intro r hr
    unfold okc at hr
    cases t1 : b1 r 1 with
    | true =>
      rw [t1, cond_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hr
      obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
      cases t0 : b1 r 0 with
      | true =>
        refine (mm_x Y (i := i) (j := j) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1) (by rw [hr.1]; exact kA.2)
          (by rw [hr.2]; exact kB.1) (by rw [hr.2]; exact kB.2) hj (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
          (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x) (anti x 0)).elim fun m M => ⟨x, m, M, ?_⟩
        rw [Inn, if_pos t1, t0]
        exact ⟨x0, fun m hm => by rw [(hw m hm).1]; simp⟩
      | false =>
        refine (mm_x Y (i := i) (j := j) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1) (by rw [hr.1]; exact kA.2)
          (by rw [hr.2]; exact kB.1) (by rw [hr.2]; exact kB.2) hj (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
          (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y) (anti y 0)).elim fun m M => ⟨y, m, M, ?_⟩
        rw [Inn, if_pos t1, t0]
        exact ⟨y0, fun m hm => by rw [(hw m hm).2]; simp⟩
    | false =>
      rw [t1, cond_false] at hr
      cases t2 : Nat.beq (fg r) 0 with
      | true =>
        rw [t2, cond_true] at hr
        simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at hr
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
        have t2 := Nat.eq_of_beq_eq_true t2
        have T1 := Y.top h2
        have T2 := Y.top h3
        obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4) (Y.ne h3 h2 h5) (wnk _ h6) (wnk _ h7) (nx_ok Y hA hB kA kB h8 (by omega) h2 h3)
        exact (mm_std Y t1 (by omega) h2 h3 (by omega) h4 h5 hz (isl z) (by omega) (by omega)).elim fun m M =>
          ⟨z, m, M, by rw [Inn, if_neg (by rw [t1]; decide)]; exact hz⟩
      | false =>
        rw [t2, cond_false, Bool.and_eq_true] at hr
        obtain ⟨h0, h3⟩ := hr
        have h3 := Nat.eq_of_beq_eq_true h3
        obtain ⟨-, g1, g2, g3, g4, g5, g6⟩ := isF_ok r h0
        have T1 := Y.top g2
        have T2 := Y.top g3
        obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj g1 g2) (by omega) (by omega) (Y.ne g3 (by omega) g4) (Y.ne g3 g2 g5) (wfix r h0).1 (wfix r h0).2.1 (wfix r h0).2.2
        have g6 := g6 z hz
        refine (mm_std Y t1 (by omega) g2 g3 (by omega) g4 g5 hz (isl z) (fun e => ?_) (fun e => ?_)).elim fun m M =>
          ⟨z, m, M, by rw [Inn, if_neg (by rw [t1]; decide)]; exact hz⟩
        · intro hh
          have := g6.mp hh
          omega
        · exact g6.mpr (by omega)
  rw [ckA, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨hP, hQ, hR, h⟩ := h
  have hR := allb_spec hR
  have hQ := allb_spec hQ
  have wok : ∀ r, okc Z A B r = true → b1 r 1 = false → (κ (ei r 4) = i ∨ κ (ei r 4) = i + 1 ∨ κ (ei r 4) = j ∨ κ (ei r 4) = j + 1) ∧
      (κ (ei r 8) = i ∨ κ (ei r 8) = i + 1 ∨ κ (ei r 8) = j ∨ κ (ei r 8) = j + 1) ∧
      ¬ Bx i j (b1 r 0) (κ (ei r 4)) (κ (ei r 8)) (κ (ei r 12)) := by
    intro r hr t1
    unfold okc at hr
    rw [t1, cond_false] at hr
    cases t2 : Nat.beq (fg r) 0 with
    | true =>
      rw [t2, cond_true] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq] at hr
      exact ⟨wnk _ hr.2.2.2.2.2.1, wnk _ hr.2.2.2.2.2.2.1, nx_ok Y hA hB kA kB hr.2.2.2.2.2.2.2 (by omega) (by omega) (by omega)⟩
    | false =>
      rw [t2, cond_false] at hr
      rw [Bool.and_eq_true] at hr
      exact wfix r hr.1
  have pick : ∀ u, ∃ z m, m < 8 ∧ (u < P → Mm n Z (SL Z f) κ (cd Q u) (b z) m ∧ Inn n b i j κ (cd Q u) z) := by
    intro u
    by_cases g : u < P
    · obtain ⟨z, m, M, I⟩ := ex _ (hQ u g)
      exact ⟨z, m, M.lt, fun _ => ⟨M, I⟩⟩
    · exact ⟨x, 0, by omega, fun h => absurd h g⟩
  choose pt m m8 M' using pick
  have M := fun u hu => (M' u hu).1
  have II := fun u hu => (M' u hu).2
  have Z36 : 3 * Z ≤ 39 := by have := Y.z1; omega
  have top : ps n Z κ 39 = 2 * n - 1 := ps_top Y Z36
  have le : ∀ t, t < 40 → ps n Z κ t ≤ 2 * n - 1 := by
    intro t ht; rw [← top]; exact ps_mono Y (by omega)
  -- a direction gives a slot
  have slot : ∀ e₀ < 2 * n - 1, ∃ e < 39, ps n Z κ e ≤ e₀ ∧ e₀ < ps n Z κ (e + 1) := by
    intro e₀ he
    by_contra g
    push_neg at g
    have : ∀ e, e ≤ 39 → ps n Z κ e ≤ e₀ := by
      intro e
      induction e with
      | zero => intro _; rw [ps_0]; omega
      | succ e ih => intro h; exact g e (by omega) (ih (by omega))
    have := this 39 le_rfl
    omega
  have dm : ∀ u, (8 * u + m u) / 8 = u ∧ (8 * u + m u) % 8 = m u := by
    intro u; have := m8 u; constructor <;> omega
  have main : ∀ u v, u < P → v < P → pt u ≠ pt v → d (pt u) (pt v) < 2 * n - 1 → ∃ e < 39,
      (∀ t, t < 40 → Zo (2 * n - 1) (d (pt u) (pt v)) (ps n Z κ t) = decide (e < t)) ∧
      (tab (fun k => us (SL Z f) (wd (cd Q (k / 8)) (k % 8))) (8 * P)).testBit (40 * (8 * u + m u) + e) = true ∧
      (tab (fun k => us (SL Z f) (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)).testBit (40 * (8 * v + m v) + e) = true := by
    intro u v hu hv hne hd
    obtain ⟨e, he, h1, h2⟩ := slot _ hd
    obtain ⟨f1, f2⟩ := fit _ _ hne
    obtain ⟨g1, g2⟩ := fit _ _ hne.symm
    have r := rev _ _ hne
    have e1 : d (pt v) (pt u) = d (pt u) (pt v) + (2 * n - 1) := by omega
    rw [e1, anti] at g1
    rw [e1, show d (pt u) (pt v) + (2 * n - 1) + 1 = d (pt u) (pt v) + 1 + (2 * n - 1) by ring, anti] at g2
    obtain ⟨a1, a2⟩ := (M u hu).sl Y he h1 h2
    obtain ⟨b1', b2'⟩ := (M v hv).sl Y he h1 h2
    have sb : (SL Z f).testBit e = true := by
      by_contra g
      have := ps_zero Y he (by simpa using g)
      omega
    have mu := m8 u
    have mv := m8 v
    refine ⟨e, he, fun t ht => ?_, ?_, ?_⟩
    · rw [Zo, if_pos hd]
      refine decide_eq_decide.mpr ⟨fun h => ?_, fun h => ?_⟩
      · by_contra g
        have := ps_mono Y (show t ≤ e by omega); omega
      · have := ps_mono Y (show e + 1 ≤ t by omega); omega
    · refine tab_tb ?_ _ (by omega)
      rw [(dm u).1, (dm u).2]
      exact us_tb (by rw [← a1, f1]) (by rw [← a2, f2]) sb
    · refine tab_tb ?_ _ (by omega)
      rw [(dm v).1, (dm v).2]
      refine us_tb ((cm_tb _ _).mpr ⟨by omega, ?_⟩) ((cm_tb _ _).mpr ⟨by omega, ?_⟩) sb
      · rw [← b1']; simpa using g1
      · rw [← b2']; simpa using g2
  have dfn : ∀ u v, u < P → v < P → df Q u v = true → pt u ≠ pt v := by
    intro u v hu hv hd he
    rw [df, Bool.not_eq_true'] at hd
    refine Nat.ne_of_beq_eq_false hd (Nat.eq_of_testBit_eq fun t => ?_)
    rw [Nat.zero_testBit, land_tb, land_tb, xor_tb]
    cases h1 : (mk (cd Q u)).testBit t with
    | false => simp
    | true =>
      cases h2 : (mk (cd Q v)).testBit t with
      | false => simp
      | true =>
        obtain ⟨ht, a1⟩ := mk_tb (m8 u) h1
        obtain ⟨_, a2⟩ := mk_tb (m8 v) h2
        rw [← a1, ← a2, ← (M u hu).rd Y ht, ← (M v hv).rd Y ht, he]; simp
  -- the order of two selected points is the order of their classes
  have cls : ∀ u v t, u < P → v < P → (Ors n d b i j κ (cd Q u) (cd Q v) (ps n Z κ t) ↔
      Zo (2 * n - 1) (d (pt u) (pt v)) (ps n Z κ t) = true) := by
    intro u v t hu hv
    refine ⟨fun h => h _ _ (II u hu) (II v hv), fun h x y hx hy => ?_⟩
    rw [Inn.uniq bd rev anti fit hx (II u hu), Inn.uniq bd rev anti fit hy (II v hv)]
    exact h
  have C : ∀ U D : ℕ, U = tab (fun k => us (SL Z f) (wd (cd Q (k / 8)) (k % 8))) (8 * P) →
      D = tab (fun k => us (SL Z f) (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P) →
      Cf P U D (df Q) (im Z A B Q) nR RQ (bits (fun k => bad (SL Z f) (cd Q (k / 8)) (k % 8)) (8 * P))
      (fun u v t => Zo (2 * n - 1) (d (pt u) (pt v)) (ps n Z κ t)) m (fun u v => pt u ≠ pt v) := by
    rintro _ _ rfl rfl
    · refine ⟨m8, dfn, fun u v h => h.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro u v h t _
        exact Zo_rev (rev _ _ h) (bd _ _ h) (bd _ _ h.symm)
      · intro u v w h1 h2 h3 t ht z1 z2
        have a := Zo_tr (bd _ _ h1) (bd _ _ h2) (bd _ _ h3.symm) (le t ht) (tri _ _ _ h1 h2 h3) z1 z2
        rw [Zo_rev (rev _ _ h3.symm) (bd _ _ h3.symm) (bd _ _ h3), a]; rfl
      · intro u v hu hv hne
        by_cases hd : d (pt u) (pt v) < 2 * n - 1
        · obtain ⟨e, he, a, b, c⟩ := main u v hu hv hne hd
          exact ⟨e, he, Or.inl ⟨a, b, c⟩⟩
        · have r := rev _ _ hne
          have r1 := bd _ _ hne
          have r2 := bd _ _ hne.symm
          obtain ⟨e, he, a, b, c⟩ := main v u hv hu hne.symm (by omega)
          refine ⟨e, he, Or.inr ⟨fun t ht => ?_, c, b⟩⟩
          rw [Zo_rev (rev _ _ hne.symm) r2 r1, a t ht, ← decide_not]
          exact decide_eq_decide.mpr (by omega)
      · intro u v hu hv hi h4
        rw [im, Bool.or_eq_true] at hi
        rcases hi with hi | hi
        swap
        · rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq] at hi
          obtain ⟨i1, i2, i3⟩ := hi
          obtain ⟨q1, -, -, -, -, -, q1'⟩ := isF_ok _ i1
          obtain ⟨q2, -, -, -, -, -, q2'⟩ := isF_ok _ i2
          obtain ⟨w1, l1⟩ := (M u hu).im q1
          obtain ⟨w2, l2⟩ := (M v hv).im q2
          rw [l2, q2' _ w2, ← i3, ← q1' _ w1, ← l1]
          exact h4
        simp only [im0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hi
        obtain ⟨_, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11⟩ := hi
        have i5 : b1 (cd Q u) 0 = b1 (cd Q v) 0 := by
          revert i5; cases b1 (cd Q u) 0 <;> cases b1 (cd Q v) 0 <;> decide
        obtain ⟨w1, l1⟩ := (M u hu).im i1
        obtain ⟨w2, l2⟩ := (M v hv).im i2
        rw [l1] at h4
        rw [l2]
        rw [← i3, ← i4, ← i5] at w2
        have m3 : κ (ei (cd Q u) 12) ≤ κ (ei (cd Q v) 12) := by
          rcases Nat.eq_or_lt_of_le i6 with e | e
          · rw [e]
          · exact (Y.inj e i7).le
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le m3
        rw [hr] at w2 ⊢
        have t1 := Y.top i7
        have t2 := Y.top i11
        have W := wok _ (hQ u hu) i1
        have o1 : κ (ei (cd Q u) 4) < κ (ei (cd Q u) 12) ∨ κ (ei (cd Q u) 12) + r < κ (ei (cd Q u) 4) := by
          rw [← hr]
          rcases i8 with i8 | i8
          · exact Or.inl (Y.inj i8 (by omega))
          · exact Or.inr (Y.inj i8 (by omega))
        have o2 : κ (ei (cd Q u) 8) < κ (ei (cd Q u) 12) ∨ κ (ei (cd Q u) 12) + r < κ (ei (cd Q u) 8) := by
          rw [← hr]
          rcases i9 with i9 | i9
          · exact Or.inl (Y.inj i9 (by omega))
          · exact Or.inr (Y.inj i9 (by omega))
        refine chain bd rev anti isl fit (fun k g1 g2 h1 h2 h3 => full _ _ _ k (Y.inj i10 i11) (by omega) h1 h2 h3 W.1 W.2.1 (bx_mid W.2.2 o1 o2 g1 g2)) (Y.inj i10 i11) (by omega) w1 h4 r _ le_rfl (by omega) ?_ ?_ w2
        · rw [← hr]
          rcases i8 with i8 | i8
          · exact Or.inl (Y.inj i8 (by omega))
          · exact Or.inr (Y.inj i8 (by omega))
        · rw [← hr]
          rcases i9 with i9 | i9
          · exact Or.inl (Y.inj i9 (by omega))
          · exact Or.inr (Y.inj i9 (by omega))
      · intro u hu
        rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]
      · intro r hr h1 h2 h3 h4 h5 h6 r1 r2 hz
        have q := hR r hr
        unfold ckR at q
        dsimp only at q
        simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at q
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := q
        have t1 := (mrr_ok (n := n) (d := d) (b := b) hT rfl q8).mp ((cls _ _ _ h1 h2).mpr hz)
        have t2 := hG _ q1 _ _ ?_ (Y.inj q5 (by omega)) ?_ t1
        · exact (cls _ _ _ h3 h4).mp ((mrr_ok (n := n) (d := d) (b := b) hT rfl q9).mpr t2)
        · rw [← hT _ q2 (by omega)]
          rcases Nat.eq_or_lt_of_le q4 with g' | g'
          · rw [g']
          · exact (Y.inj g' (by omega)).le
        · rw [← hT _ q3 q7]
          rcases Nat.eq_or_lt_of_le q6 with g' | g'
          · rw [g']
          · exact (Y.inj g' q7).le
  have S0 : Snd P (fun u v => pt u ≠ pt v) (fun u v t => Zo (2 * n - 1) (d (pt u) (pt v)) (ps n Z κ t)) m 0
      (bits (fun k => bad (SL Z f) (cd Q (k / 8)) (k % 8)) (8 * P)) := by
    refine ⟨fun u v _ _ _ t ht => ?_, fun u hu => ?_⟩
    · have := ((rd_tb _ _ _ _).mp ht).2
      rw [Nat.zero_testBit] at this; cases this
    · rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]
  unfold ckI at h
  cases E0 : Nat.beq E 0 with
  | true =>
    rw [E0, cond_true] at h
    dsimp only at h
    rw [frc_eq, frc_eq, frc_eq, frc_eq] at h
    exact ck_ok (C _ _ rfl rfl) hP T _ _ S0 h
  | false =>
    rw [E0, cond_false] at h
    dsimp only at h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, q1, q2, h⟩ := h
    rw [frc_eq, frc_eq, frc_eq, frc_eq] at h
    obtain ⟨k1, k2, o1, o2⟩ := hE (Nat.ne_of_beq_eq_false E0)
    have a1 := (cls _ _ _ h1 h2).mp ((mrr_ok (n := n) (d := d) (b := b) hT k1 q1).mpr o1)
    have a2 := fun h => o2 ((mrr_ok (n := n) (d := d) (b := b) hT k2 q2).mp ((cls _ _ _ h3 h4).mpr h))
    have r2 := dfn _ _ h3 h4 h8
    refine ck_ok (C _ _ rfl rfl) hP T _ _ (st_bit hP h3 h6 (st_bit hP h2 h5 S0 a1) ?_) h
    show Zo _ _ _ = true
    rw [Zo_rev (rev _ _ r2) (bd _ _ r2) (bd _ _ r2.symm)]
    simpa using a2
end close

/-! All layouts -/

def Gd : List ℕ → ℕ → Prop
  | a :: b :: t, f => (a < b ∧ (f % 2 = 0 → b = a + 1)) ∧ Gd (b :: t) (f / 2)
  | _, _ => True

lemma Gd_ok : ∀ (l : List ℕ) (f : ℕ), Gd l f → ∀ e, e + 1 < l.length →
    l.getD e 0 < l.getD (e + 1) 0 ∧ (f.testBit e = false → l.getD (e + 1) 0 = l.getD e 0 + 1) := by
  intro l
  induction l with
  | nil => intro f _ e h; simp at h
  | cons a t ih =>
    intro f h e he
    cases t with
    | nil => simp at he
    | cons b t =>
      obtain ⟨h1, h2⟩ := h
      cases e with
      | zero =>
        refine ⟨h1.1, fun hf => h1.2 ?_⟩
        rw [Nat.testBit_zero] at hf
        have := of_decide_eq_false hf
        omega
      | succ e =>
        have := ih (f / 2) h2 e (by simpa using he)
        rw [Nat.testBit_succ]
        exact this

lemma lay_of {n f : ℕ} {l : List ℕ} (h : 0 < l.length ∧ l.length ≤ 13) (g : Gd l f) (h0 : l.getD 0 0 = 0)
    (h1 : l.getD (l.length - 1) 0 + 2 = n) : Lay n l.length f (fun e => l.getD e 0) :=
  ⟨h.1, h.2, h0, h1, Gd_ok l f g⟩

lemma gapO {lo hi : ℕ} (h : lo ≤ hi) : hi = lo ∨ hi = lo + 1 ∨ lo + 2 ≤ hi := by omega


structure Env (n N : ℕ) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) (i j : ℕ) (x y : Fin N) : Prop where
  bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1)
  rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x
  tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧
        (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1))
  anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t)
  isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)
  fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true
  hij : i + 1 < j
  hj : j < n - 2
  full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ¬ Bx i j s u v k → ∃ x, Wc n (b x) s u v k
  hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))
  hV : ∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (Wc n (b p) s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        Vv (4 * (if k < i then 0 else if k < j then 1 else 2) + 0 + (if s = true then 1 else 0)) = 1)) ∧
      (s = false → Wc n (b p) s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        Vv (4 * (if k < i then 0 else if k < j then 1 else 2) + 2 + (if s = true then 1 else 0)) = 1))

/-- A certificate exists. -/
def Ce (Z f A B TT : ℕ) (G : List ℕ) (g E : ℕ) : Prop := ∃ P Q nR RQ RI T, ckA Z f A B TT G g E P Q nR RQ RI T = true

lemma snoc {n N i j g : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {G : List ℕ} (h : ∀ r < g, Tru n d b i j (G.getD r 0))
    (h' : Tru n d b i j (G.getD g 0)) : ∀ r < g + 1, Tru n d b i j (G.getD r 0) := by
  intro r hr
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with c | rfl
  · exact h r c
  · exact h'

lemma hT13 {n i j Z TT : ℕ} {κ : ℕ → ℕ} (h0 : nb TT 0 < Z → κ (nb TT 0) = i) (h1 : nb TT 1 < Z → κ (nb TT 1) = i + 1)
    (h2 : nb TT 2 < Z → κ (nb TT 2) = j) (h3 : nb TT 3 < Z → κ (nb TT 3) = j + 1) (h4 : nb TT 4 < Z → κ (nb TT 4) = 0)
    (h5 : nb TT 5 < Z → κ (nb TT 5) = i - 1) (h6 : nb TT 6 < Z → κ (nb TT 6) = i + 2) (h7 : nb TT 7 < Z → κ (nb TT 7) = j - 1)
    (h8 : nb TT 8 < Z → κ (nb TT 8) = j + 2) (h9 : nb TT 9 < Z → κ (nb TT 9) = n - 2) (h10 : nb TT 10 < Z → κ (nb TT 10) = i + 3)
    (h11 : nb TT 11 < Z → κ (nb TT 11) = j - 2) (h12 : nb TT 12 < Z → κ (nb TT 12) = 0) :
    ∀ s < 13, nb TT s < Z → κ (nb TT s) = ev n i j 0 s := by
  intro s hs
  interval_cases s
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

lemma go0 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (l : List ℕ) {Z f A B TT : ℕ} {G : List ℕ} {g E : ℕ} (c : Ce Z f A B TT G g E) (hZ : l.length = Z) (g1 : 0 < Z ∧ Z ≤ 13)
    (g2 : A + 1 < Z ∧ B + 1 < Z ∧ A + 1 < B) (g3 : Gd l f) (g4 : l.getD 0 0 = 0) (g5 : l.getD (Z - 1) 0 + 2 = n)
    (g6 : l.getD A 0 = i ∧ l.getD (A + 1) 0 = i + 1) (g7 : l.getD B 0 = j ∧ l.getD (B + 1) 0 = j + 1)
    (hT : ∀ s < 13, nb TT s < Z → (fun e => l.getD e 0) (nb TT s) = ev n i j 0 s)
    (hG : ∀ r < g, Tru n d b i j (G.getD r 0)) (k : ℕ)
    (hE : E ≠ 0 → l.getD (E - 1) 0 = k ∧ l.getD E 0 = k + 1 ∧ OrS n d b i j k (G.getD g 0) ∧ ¬ OrS n d b i j (k + 1) (G.getD g 0)) :
    False := by
  subst hZ
  obtain ⟨P, Q, nR, RQ, RI, T, c⟩ := c
  exact close (lay_of g1 g3 g4 g5) e.bd e.rev e.tri e.anti e.isl e.fit e.hij e.hj e.full e.hxy e.hV g2.1 g2.2.1 g6 g7 g2.2.2 hT hG hE c

/-- The last step of a case: no break. -/
lemma gf {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (l : List ℕ) (w : ℕ) {Z f A B TT : ℕ} {G : List ℕ} {g E : ℕ} (c : Ce Z f A B TT G g E)
    (hG : ∀ r < g, Tru n d b i j (G.getD r 0))
    (hE : E = 0)
    (hZ : l.length = Z := by rfl) (g1 : 0 < Z ∧ Z ≤ 13 := by decide)
    (g2 : A + 1 < Z ∧ B + 1 < Z ∧ A + 1 < B := by decide) (g3 : Gd l f := by (repeat' refine And.intro (And.intro (by omega) (by first | exact fun h => absurd h (by decide) | exact fun _ => by omega)) ?_); trivial)
    (g4 : l.getD 0 0 = 0 := by first | rfl | assumption | exact Eq.symm (by assumption)) (g5 : l.getD (Z - 1) 0 = w := by rfl) (g5' : w + 2 = n := by omega)
    (g6 : l.getD A 0 = i ∧ l.getD (A + 1) 0 = i + 1 := by exact ⟨rfl, rfl⟩) (g7 : l.getD B 0 = j ∧ l.getD (B + 1) 0 = j + 1 := by exact ⟨rfl, rfl⟩)
    (h0 : nb TT 0 < Z → (fun e => l.getD e 0) (nb TT 0) = i := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h1 : nb TT 1 < Z → (fun e => l.getD e 0) (nb TT 1) = i + 1 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h2 : nb TT 2 < Z → (fun e => l.getD e 0) (nb TT 2) = j := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h3 : nb TT 3 < Z → (fun e => l.getD e 0) (nb TT 3) = j + 1 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h4 : nb TT 4 < Z → (fun e => l.getD e 0) (nb TT 4) = 0 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h5 : nb TT 5 < Z → (fun e => l.getD e 0) (nb TT 5) = i - 1 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h6 : nb TT 6 < Z → (fun e => l.getD e 0) (nb TT 6) = i + 2 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h7 : nb TT 7 < Z → (fun e => l.getD e 0) (nb TT 7) = j - 1 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h8 : nb TT 8 < Z → (fun e => l.getD e 0) (nb TT 8) = j + 2 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h9 : nb TT 9 < Z → (fun e => l.getD e 0) (nb TT 9) = n - 2 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h10 : nb TT 10 < Z → (fun e => l.getD e 0) (nb TT 10) = i + 3 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h11 : nb TT 11 < Z → (fun e => l.getD e 0) (nb TT 11) = j - 2 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h12 : nb TT 12 < Z → (fun e => l.getD e 0) (nb TT 12) = 0 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption)) : False :=
  go0 e l c hZ g1 g2 g3 g4 (by rw [g5]; exact g5') g6 g7 (hT13 (κ := fun e => l.getD e 0) (TT := TT) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hG 0 (fun h => absurd hE h)

/-- One layout of the induction step of a rule. -/
lemma gs {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (l : List ℕ) (w : ℕ) {Z f A B TT : ℕ} {G : List ℕ} {g E : ℕ} (c : Ce Z f A B TT G g E)
    (hG : ∀ r < g, Tru n d b i j (G.getD r 0))
    {k : ℕ} (o : OrS n d b i j k (G.getD g 0)) (o' : ¬ OrS n d b i j (k + 1) (G.getD g 0))
    (hZ : l.length = Z := by rfl) (g1 : 0 < Z ∧ Z ≤ 13 := by decide)
    (g2 : A + 1 < Z ∧ B + 1 < Z ∧ A + 1 < B := by decide) (g3 : Gd l f := by (repeat' refine And.intro (And.intro (by omega) (by first | exact fun h => absurd h (by decide) | exact fun _ => by omega)) ?_); trivial)
    (g4 : l.getD 0 0 = 0 := by first | rfl | assumption | exact Eq.symm (by assumption)) (g5 : l.getD (Z - 1) 0 = w := by rfl) (g5' : w + 2 = n := by omega)
    (g6 : l.getD A 0 = i ∧ l.getD (A + 1) 0 = i + 1 := by exact ⟨rfl, rfl⟩) (g7 : l.getD B 0 = j ∧ l.getD (B + 1) 0 = j + 1 := by exact ⟨rfl, rfl⟩)
    (h0 : nb TT 0 < Z → (fun e => l.getD e 0) (nb TT 0) = i := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h1 : nb TT 1 < Z → (fun e => l.getD e 0) (nb TT 1) = i + 1 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h2 : nb TT 2 < Z → (fun e => l.getD e 0) (nb TT 2) = j := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h3 : nb TT 3 < Z → (fun e => l.getD e 0) (nb TT 3) = j + 1 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h4 : nb TT 4 < Z → (fun e => l.getD e 0) (nb TT 4) = 0 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h5 : nb TT 5 < Z → (fun e => l.getD e 0) (nb TT 5) = i - 1 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h6 : nb TT 6 < Z → (fun e => l.getD e 0) (nb TT 6) = i + 2 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h7 : nb TT 7 < Z → (fun e => l.getD e 0) (nb TT 7) = j - 1 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h8 : nb TT 8 < Z → (fun e => l.getD e 0) (nb TT 8) = j + 2 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h9 : nb TT 9 < Z → (fun e => l.getD e 0) (nb TT 9) = n - 2 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h10 : nb TT 10 < Z → (fun e => l.getD e 0) (nb TT 10) = i + 3 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h11 : nb TT 11 < Z → (fun e => l.getD e 0) (nb TT 11) = j - 2 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h12 : nb TT 12 < Z → (fun e => l.getD e 0) (nb TT 12) = 0 := by first | exact fun h => absurd h (by decide) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (hk : l.getD (E - 1) 0 = k ∧ l.getD E 0 = k + 1 := by exact ⟨rfl, rfl⟩) : False :=
  go0 e l c hZ g1 g2 g3 g4 (by rw [g5]; exact g5') g6 g7 (hT13 (κ := fun e => l.getD e 0) (TT := TT) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hG k (fun _ => ⟨hk.1, hk.2, o, o'⟩)


def Gc1m4_1m4_0 : List ℕ := [92405466518032, 129767388074512, 129754502124032, 129806024835074]

lemma c1m4_1m4_0_0_3 : Ce 8 16 2 6 281472092108338 Gc1m4_1m4_0 0 1 :=
  ⟨24, 0x472456205731763107307620173063204620473106225729762173207321173107315638062376301729163807290638, 0, 0x543095040, 0x0, (.L 118 0x20c00910c10110c04470c10070c044a1c10ca1c100a1c000a0c01c82810c828100a20028220100a2000022000111c02912010912011c84410832014432010812014412010020c00110c02030410810c14410c10010800014400930414530410014c00454c14c00410514c10914c11514c10131404c01410c11c12850c10404411404411c044129214145214148a4410051c108d4c100d4c100500000114100a48000114000a1400131400054800050c00051c00012000081c00054800081c300920000d08000d00001648000044000938000d4c001314001344000f5820103c00114c300a44001538301550000510000d4c000d08000a08001308000240000114000a5c000120000920000100000d00001300000a48000548001648000d50001550000a4400134400024400004400124400103c000938000d2c000c2c00011c00051c00081c00010c000a0c00090c00020c00050c00080c00070c0006100005100 3 2), by decide +kernel⟩

lemma c1m4_1m4_0_0_1 : Ce 9 34 3 7 281472378373955 Gc1m4_1m4_0 0 1 :=
  ⟨29, 0x67486730084187406841274887412841873168390732184008402840283918348431584174305730184187300733583484301839174808390748, 0, 0x603098040, 0x0, (.X 173 0x3513811113813834414500c13500c11100c11034010034004000c13513814123410123403514810030000114800113800110c13510c14834413834413533813831010031000d11011050c10031400d11410030000070c11470c11070c10031c00d11c10111c10034400111c00111400c14411c14411414410110404500410100400464010d134105134118f4010404414451c10d240135048148e0c14433811033811410c11010c101018040118114604110604134c3810c24410404014120010123803934810133800134804944c13544c14441411843c10c61c10461c13c71811471811071814904410134804d648100714000710000318001018000718000614000610000604000804001a18001520301568301530000c38000c2c001a1800060400031c00070400164c00182c301660000318001018000718001b1c00114800164800004800104800191800096c200a24001448001434000c2c00080c001100001970001140000040001b1c00031c00111c00103c00073c000318001a1800191800071800144c00164c000308001108001660001728001530001448001648000048001048000338001338001538000c38001434001134001034001334000c34001234000314001114000714000310001110001010000710000f44300f40300f10000e10000d10000510000c2c000a240008040003040000040007040006040005040004040 13 3 7 (.L 7 0xd10010e34100e34000d100383341103341003340 4 13) (.L 7 0x804020d04100834000d040203341043341003340 1 8)), by decide +kernel⟩

lemma c1m4_1m4_0_0_2 : Ce 9 33 3 7 281472378373955 Gc1m4_1m4_0 0 2 :=
  ⟨16, 0x6748874068390732084058342840287107338731873084302839274818391748, 0, 0x603098040, 0x0, (.X 57 0x24020100c1401c130114130100800000c0402010012c004130004124004114424100c0c00c630100c2c124b30110b3010c224100e1c00003000080400080800060c000408000f38000e1c000800000b00000b30000030000b24000024000c24000818000c18000d18000714000914000804000704000004000504000b10000c1000092c300910000a1000051000080800090800040800080c00070c00060c00050c00010c00040c00020c0 3 9 11 (.L 14 0x40801080810080800892010081001032010832010082400040c02032412090c11090c10890c10090c0 2 4) (.X 12 0xc114110930100504000c24000b0403012412c90410090400040c00432411090c10090c0 5 12 19 (.L 10 0x50c00c71410071400050c01cc1410cc1410073000070c000714000c140 3 5) (.L 12 0x40c010c0c100c0c00c53010050c03091410c914100c10000914010530124c14100c140 3 4))), by decide +kernel⟩

lemma c1m4_1m4_0_0_0 : Ce 10 69 4 8 281472664639572 Gc1m4_1m4_0 0 2 :=
  ⟨33, 0x695169440951985078587951985139500950984029506840854038583951784079440949295105410843954039492944954198417949084209442949285819491858, 0, 0x6c309b040, 0x0, (.X 151 0x24428100a10028510115830114b30124628110628100b1401502c10d624105624100540014c4013166010183003056010456012d81415981413410c12c10c114130158130100504004014100c14000528030614128614100c18000614000668019a1411856813195813832815832810405810c258130b64134f0412cf0412482811882811082812cc3c12471811471811071816573012d730159730100b5c000f30001830000c2c000c5c000c40000c04000e04000c78001238301278300848000828000880001b80301b68000668001830000014000568000058000558001958001814001858000714000710000b58000c78000c40000c04001140000f34000920000f3000196030195830192c000f2c00182c00092c000d2c00091c000918000818000c18000718000880000c74001814000014000b14000714000b7c000848000c78001d70001b6800066800056800195c000c5c000b5c00115c001958001858000958000d58000058000b58000258001758000e0c000d0c000b0c00020c00154420145400144c000e28000828000628001228000328000b40001140000f04000e04000d04000c04000004000b04000304000a040009100008100007100006100005100 1 24 4 (.X 16 0x2562810162802835812560c100e2c03832c12cd0c100d0c00d634100d5800160c03415810c1581016040598041018040 22 9 16 (.L 14 0xe0c00c93810093803812410090c000904038a2410ca24104a2410092800d6241296241009040009580 3 14) (.L 13 0xe0403890410093800090403832410432410090c038b2410cb2410092c02d6241056241009580 1 14)) (.L 10 0xc58030558100c580005580301581141581016040318041598041018040 22 12)), by decide +kernel⟩

lemma c1m4_1m4_0_1_3 : Ce 8 1 2 6 281472092108338 Gc1m4_1m4_0 1 5 :=
  ⟨15, 0x472957307631572406225729762107301730472473205731563847314638, 0, 0x2c308b040, 0x0, (.L 51 0xc24030d24100d30000d24030334124334100d0c034b0c10032c02c00c13420c12c20c10020c00c00812c20010030000ce00100e0000013810033810030003810c10010c100c24024a3012882410013800010c000338000304300c0c000c24000a30000d0800010c000c0c000138000338000d2c00022c000c24000324000a1c000100000200000b00000a2000092000061c3006100005100 9 12), by decide +kernel⟩

lemma c1m4_1m4_0_1_1 : Ce 9 33 2 7 281472360548146 Gc1m4_1m4_0 1 5 :=
  ⟨19, 0x6829683158245830482967215721072287218731673848714720173873205831573848314738, 0, 0x2c308b040, 0x0, (.X 84 0x30e20100e20020238100f1c01c63c10063c01833c10033c03d00c12021c13c21c100e0800023000021c03830813030811c30814020c13c20c10020c00033c00031c00800c13c00c11c00c100e0800803811c22013491c10c64010060c00c01810000c000338100e0c13522410000c00010c100e0000013810c13811903c11c008100e04000e0c00010c00094800110430110c300944000b24000a30000b28000b24000e04000004000018000a48000948000008000808000640000240001234000e0c00010c00094400003c00023c00103c000e30000a30000d30000330000b1c000a1c00091c00001c00061c00081c00021c00031c0006100005100 7 12 15 (.L 12 0x31c00cc1c100330000c1c00cf3011cf30100f3003c23010023000873013c730100c1c0 7 3) (.X 9 0x2ca30100a30000930000d1c028730124730120730134c1c100c1c0 7 12 24 (.L 6 0x830000d30300d1c020730134c1c100c1c0 12 8) (.L 7 0xb24000b3000093002c730124730100b1c000c1c0 9 11))), by decide +kernel⟩

lemma c1m4_1m4_0_1_2 : Ce 9 17 2 7 281472360548146 Gc1m4_1m4_0 1 6 :=
  ⟨15, 0x83018304824832068246830582907226829873187216831673858315738, 0, 0x2c308b040, 0x0, (.L 49 0x914014624100624000914018324114324100324024a0c10032802800c10030000080c10032010002000012010c92810c22410061401441810030800c00812820011471010030000010c100320000714000614000e1c000228000304000d38300d2c000c2c000200000a00000100000318000224000a240003043003140007140006140003200001200007100006100005100 5 9), by decide +kernel⟩

lemma c1m4_1m4_0_1_0 : Ce 10 81 2 8 281472628987954 Gc1m4_1m4_0 1 6 :=
  ⟨20, 0x79319831982178380822582059295981183848208320682179297821692469306931683859315838, 0, 0x2c308b040, 0x0, (.X 76 0x102002034010080800100c02030814020c11020c10cc10100c10010530100c1404023011423011023010023000833010020c00033000031000800c13000c11000c10030000cd00119230100d00000134130e1410033410c24013024010030000010c148718130008100d0c00030400130c30130430124c00121c000e1400123c00113c000a38200a2400124c00112000121c00111c00100800123c00113c00080c000d0c001230000e30001130001030000230000f30000330000e14000214000d04000304000200000c00000100000b24000a240008180007180002100005100000100 12 8 19 (.L 12 0x33003080c10080c00083000c420130420100810010220100808008c20110c201008300 12 3) (.X 9 0x3d120101220001120000c18048c20144c20140c201188301008300 12 8 28 (.L 6 0x1020000620300c18040c201188301008300 8 16) (.L 7 0x123c00122000083c048c2013cc20100f300008300 15 18))), by decide +kernel⟩

lemma c1m4_1m4_0_2_3 : Ce 8 1 2 6 281472092108338 Gc1m4_1m4_0 2 5 :=
  ⟨20, 0x76205724062347240731163863200622173176307321762176315320573143205729562047294620, 0, 0x243089040, 0x0, (.X 150 0x40024100230030708100024000124101024040d2412413410050410113c000b3c300b2400091000840411440413c110124110100f0400011000461010021000051000011000061000021c00061030061c03470410811c11811c10020400011c008e0411ce0410850c108d20100d20138d2010060400431810083400060c020334108d0c118d0c100d0c100238000e0c00853810453810c53810021400050c000d24000d0c008d14100d1410cd1410453412453410c534100538000534038114134114118504100d0c00070c13870c13470c13871413471410451c14000813000811c008100248100e04008d38104d38108320100d04020d00130d0011cd0010403410050400051c00070c001344000210000834000d30000c1c001308000200000248000048000240000040000614001344000238000538001328001228001028001128000220000020000e2000113c000a3c000234000634000008200034001034000534000e34000834000004000504000f04000230000030000830000d3000021c00061c00001c00051c000e1c000d1c00011c000c1c000b24000524000a2400012400020c00060c00050c00080c00010c00070c0002100006100005100001100 10 2 21 (.L 47 0x830030a20100a20020e28120028100a30000c1c000028000e28000a1c00032813832811c328100a0c00c528100528014128101128000a04044428104428100528000a04000a1000022811422813822812022810422813022811c22810c228110228100228029308100a10028f10101110010f44101308000f1000134400113c001110001128000a3c0002280 12 8) (.L 16 0xd24024a34100a34000a240350281250281010280400281000280012281012280002281482281402281342281002280 9 13)), by decide +kernel⟩

lemma c1m4_1m4_0_2_1 : Ce 9 33 2 7 281472360548146 Gc1m4_1m4_0 2 5 :=
  ⟨16, 0x722173867387320473868318721682948318731832118295829572048294720, 1, 0x2430890402ca34b1cb, 0x6401, (.X 36 0x1c13013060410073000060401c130118c04100c20030620100c0400403012c51c118704100714000704000620000d30000718000a1c300a1800063c000f24000b30000030000730000630000e30000d30000b14000714000a200006200009200000040007040006040005100 12 13 1 (.L 8 0xb3003072c100b1c000000528834100d20020c34100d300 12 11) (.L 3 0xd04004c34100d300 1 13)), by decide +kernel⟩

lemma c1m4_1m4_0_2_2 : Ce 9 17 2 7 281472360548146 Gc1m4_1m4_0 2 6 :=
  ⟨15, 0x832118290722872187316738683117384738483173206829672058295720, 1, 0x2430890402c824b146, 0x6401, (.X 41 0x80c00031000c42010c810100810000510020110114110100110004010110814110a20100310010a0c118e14100e14000814000a0c000610000010000120000814300a20000e18000114000e14000814000a30000e34000100000c2c000a0c00080c000b0c000a100009100008100007100006100005100000100 5 6 13 (.L 3 0x6100105181006140 4 6) (.L 9 0x31001090c10090c00091000c8241108241009200000004006140 4 3)), by decide +kernel⟩

lemma c1m4_1m4_0_2_0 : Ce 10 81 2 8 281472628987954 Gc1m4_1m4_0 2 6 :=
  ⟨16, 0x822793198217929983148387838493183201838932119296929682059295820, 1, 0x2430890402ce24b20a, 0x7401, (.X 32 0x2011c11cb04100b0400081c02c70412011c10011c00401c128520100c1c01cb30100814000b30000e20300b38000b3c000a14000814000b04000004000804000f34000b30000e30000d30000b1c000a1c00001c00091c00081c0007180005100 7 9 9 (.L 8 0xa1c01c828100a20000000538c2410093003072410091c0 7 10) (.L 3 0x90400472410091c0 1 9)), by decide +kernel⟩

lemma c1m4_1m4_0_3_3 : Ce 8 1 2 6 281472092108338 Gc1m4_1m4_0 3 5 :=
  ⟨23, 0x17307620573176310730763056385724173117297321473176215729732047246320163806230731562046200622, 0, 0x602018040, 0x0, (.L 73 0x1410010050101400000250100210101408000408051308111308101308008f4c10131010044c04c01014c11010011010040401000410133c04c13c100400010a0010404c15130014c00811020013c20410010810141000044c00040400040800040c000e0c300e30001400001300000200001200000c2c00040c00141000142c30144c00044c000428001304000454000444001648300858001308000108001508001400001300000a0000010000120000020000114000013c00023c000e30000e34000c34000108200118000c2c000a2400081c00061400040c0 4 20), by decide +kernel⟩

lemma c1m4_1m4_0_3_1 : Ce 9 33 2 7 281472360548146 Gc1m4_1m4_0 3 5 :=
  ⟨25, 0x4824183083200830183118298730083167200723872083218721682917388731473867385831683148317320572047200722, 1, 0x6c201b0402c51cb108, 0x6401, (.X 104 0x93c10093c02403c12413c10013c10013c03c00410003c03c20010010812061010461010c61012091810491810c91812412010c914100b0c00c92c10002c02002410402412c02411890012c90012430410003c03cc0012cc00120d1010093c00063c00013c000f0800113c00144430143400090000000800093c000c3c000018000610000d1000005400063c00113c000f3800103800010800091800051830051030091400092c001754301758000008000d1000123c00080c00070c00014020010820010c00144c00092000090000080000121c00081c00091800001800185800175800005400090400080400000400003000143400133400083400123c00113c000914001038000f38000610000d1000092c000c2c00052c000008000108000a0c00090c00080c00070c00060c00010c00050c00040c0 2 6 15 (.X 9 0x2011011060c10060c00011000c1181106041006040042181006080 1 8 9 (.L 16 0x70c01cb0c100b0c02c50c10072c00050c02c51c10c71410071400000040081001032011c80c10080c00c1201008040 3 7) (.L 15 0x70c01cb0c100b0c02c50c10072c00070c00050c02c51c10c51c10c7141007140000004008100101201008040 3 7)) (.L 5 0x63c03c0181000180002181006080 15 6)), by decide +kernel⟩

lemma c1m4_1m4_0_3_2 : Ce 9 17 2 7 281472360548146 Gc1m4_1m4_0 3 6 :=
  ⟨18, 0x682487306738872168291831072308314720173873208731683183214831672057200722, 0, 0x6c201b040, 0x0, (.L 70 0xb1402c014100b1400001400021410022c10022c00021402c60811460810021800911810062c100b1801802c11812c10012c100b0402c004100b0002ce0012c038100b3802c638100644008018104018144018138018114600100b1800060000001400004400014412c20010010810004400424410024410022c000b04000b28000c28300c1000040c00050c300614000218000204000604000200000600000100000b4000024400014400103c000638000038000e34000c10000b2800090820090420091c00081c00061400001400040c0 5 11), by decide +kernel⟩

lemma c1m4_1m4_0_3_0 : Ce 10 81 2 8 281472628987954 Gc1m4_1m4_0 3 6 :=
  ⟨27, 0x192919314931492493217929932019307820983098200823093179317838482083206931183859319821583898310930682058200822, 1, 0x78201e0402cd30b1c5, 0x7501, (.X 118 0x443c10043c11c01411013c10013c10013c01c00413c00412411416011410011410496012843410442412842410043c00401013c01012440011c400115660110a04114800100f0003c200100108101528028454101510054610100f0001001813c600114a2010093c00023c00013c00043c000f3800193830166400096000185800091c00181c00063c000f38000d24300d60300d1c300d1000091000151000071000093c00043c00103c00020400124000090000020000080000070000040000030000130c30144c00113c000c28000528000b08200b04200b48200b28000600000d54000960001858001668001664001a6400020400091c00181c001518000c4400145c001614000114000814000d1000091000151000011000071000061000144c00124000113c00103c000f38000d28000928000128000828000c28000528000428000b280009000002000001000008000007000006000005000004000003000 1 9 11 (.X 10 0x1416011411c10092800180400011c01412412812416090411c9041009040 5 9 9 (.L 18 0xc28031528101528054d28100d28001530000c28028c34154d30128d30100d3000000040071401d81410181406091411c9141009140 10 12) (.L 3 0x5280289141009140 10 5)) (.L 9 0x200008900100900000f2410090800093c00812413c1241009040 0 2)), by decide +kernel⟩

lemma c1m4_1m4_0_f0 : Ce 8 17 2 6 281472092108338 Gc1m4_1m4_0 4 0 :=
  ⟨26, 0x47244729163856385731572976217630073106230729762046206320763156207320173047314638172973211731073006220638, 3, 0x5455d53c060a05834125428960d, 0x100054035402, (.X 143 0x718018d1c10072801d82810073401d834128d60100d6000000052501413c108140908150c28104c2810453c11841c104824124e40104c3410050400014001540414140410140400535013151c101430001428030b50128b5010141400144000142c05132c101404050b0411cb0414c12c104220108100130b54100938000b4000103c001028000240000940001440000e40000740000d40000c4000054000114000103c000b4000034430040c000e40001704000c0400012c000100000760000704000710000754000e28000d2800020400024000022000142c00072c00151c30152c001704000d0400012800012000010000095c000904000808300920000d28200d30000c18000c04000c40000c2800020400012c00014c00124000022400093800096400095c000760000730001730000d30000914001414000d18000c18000204000704001704000d04000c04000754000c5400125800142c00072c000c2c00012c00152c00144c00014c000b4c000e4000124000054000114000053c00103c000e28000d28000c28000128000b2800022000092000071000051000061000050c00040c0002000001000 16 1 23 (.X 8 0x4c40130b40104b40100c40000b4003014012c1401001400 4 12 6 (.L 23 0x1028040128100128028d04100004404d40100d40034140100d0403470414070412870410070400501c100734000740000728034c1c140c1c128c1c10073001c430100c100 10 16) (.L 5 0xc1801873010073001c430100c100 6 12)) (.L 20 0x504004914100914000504025714105714101714000008400f0000023c13d00010023c00100003d0081002401009040002400250041081401001400 1 5)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_1m4_0 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : i + 4 ≤ j) (hc : n = j + 3) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_1m4_0.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_1m4_0.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_0_3 H0 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_0_1 H0 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_0_2 H0 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1m4_1m4_0.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1] (j + 1) c1m4_1m4_0_1_3 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_1_1 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1] (j + 1) c1m4_1m4_0_1_2 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc1m4_1m4_0.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1] (j + 1) c1m4_1m4_0_2_3 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_2_1 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1] (j + 1) c1m4_1m4_0_2_2 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_2_0 H2 o o'
  have H3 := snoc H2 R2
  have R3 : Tru n d b i j (Gc1m4_1m4_0.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1] (j + 1) c1m4_1m4_0_3_3 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_3_1 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1] (j + 1) c1m4_1m4_0_3_2 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_3_0 H3 o o'
  have H4 := snoc H3 R3
  exact gf e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_f0 H4 rfl
def Gc1m4_1m4_1m4 : List ℕ := [92405466518032, 129767388074512, 167146487337489, 129754502078720, 129784549998594]

lemma c1m4_1m4_1m4_0_3 : Ce 10 272 2 6 281029710476850 Gc1m4_1m4_1m4 0 1 :=
  ⟨22, 0x4731573187248621572976210724962196310622073017304724732073211731763186311729163807290638, 0, 0x543095040, 0x0, (.L 74 0x818020a18118328100818018120100120020204100204000328008a0410c128118128100204000128008b04128b04100b0400532c100b4c02c04c10c228108a2c10431812811810130002800414c10010402c108c2c100c2c10011800071800151c001454301414000b4c000510000b30000030000d10300d30000230000e30000d3000151c00070c00020c00141400022c00030400014c000228000b28001238201240001140000b00000100000a00000f30000e30000230000d30000b30000030000220000120000a2c300a200009200007180003180001180005100 6 8), by decide +kernel⟩

lemma c1m4_1m4_1m4_0_1 : Ce 11 546 3 7 281103011186499 Gc1m4_1m4_1m4 0 1 :=
  ⟨27, 0x6841284058340431a839a74198349731683987318741974118401834843008400732a731184128412839843158411839174808390748, 0, 0x603098040, 0x0, (.X 109 0x34b0c130b0c134e1810032c02c00c100e18000300018338134e0c100e0c13170c10170c00ce5c10030000c100101738000e0c05c13810c138100e04100e04038b0410012c00542c10142c02c05010005005010010ce34104e3410403810402c12ca0010402c13451813521410c23811823811460c12031810831813514815c10c10080400081400031400072030051c000518000510001a10301a4000103c00142c000028000e2c000c2c00153c301528000d44000a2c000a2400051000173800080c00170c001234000e34000e00000e08000308001a4000173000193830192c301930000330000d30000c60000804001704000304000004000814001214000314000d14000028001628001528000150001324201344001244000d4400103c000e2c000d2c00002c000c2c000a2c00051c000a240008180003180001180005180007180005100 13 3 13 (.L 3 0xd300303341003340 12 13) (.L 15 0x33400c834100834020134100334000d0402063410c634104634120534100d14000d180143341183341003340 13 3)), by decide +kernel⟩

lemma c1m4_1m4_1m4_0_2 : Ce 11 545 3 7 281103011186499 Gc1m4_1m4_1m4 0 2 :=
  ⟨22, 0x974168418741583428409731873168395841843128410840a741a839a7310732843098342839274818391748, 0, 0x603098040, 0x0, (.X 66 0x14404118a1010c24414402c100a10028010144010100010010100144004100610010118100118004018100b0000012c10432c100628144a18100b04000b30000d3000143430144c00154c000a10000018000954300918000a44001100000d30000a18000918001118000018000718000508001128300544000a4400024400154c00144c000548000a0000110000101c20103c00020c000b0c000f38000b30000330000d30000504000b04000004000304000a180009180008180000180007180005100001100 1 17 28 (.L 7 0x6100191101011180011100181441101441011040 4 6) (.L 13 0x52c01512c12c34410052c02c11410050401420410110c00020402c14410c1441091041011040 11 5)), by decide +kernel⟩

lemma c1m4_1m4_1m4_0_0 : Ce 12 1093 4 8 281176311896148 Gc1m4_1m4_1m4 0 2 :=
  ⟨34, 0x951395079513951695195419851a8510944b8510842295009501950b841a84129447949984198402951a840b840394995406944a94409490843b8582949285819491858, 0, 0x6c309b040, 0x0, (.X 114 0x5d51c14502810151c05401c15c01c15801c10070001c60010ce2410015c00405c13432815832810564410d64410175415955c10c25810cc38100018000118134058104058101454100d00000134124c2c145c28141c28144f4010c730100b14000d04002114001e34301e84301e70000a70001d70001f74301f6c001b6800151c00186830185c000e24000c2400160000175800170000155c00155800155000185c000e30000c2c000d04000b04002114000b14000e1c000c1c00011c001140000d28000128001e28001028000e24000c24000b24001124002054302058302050302024001f6c001e70001170001d70001070000a70001b6800195c00135c00155c00185c00115800155800025800095800010000150000170000160000155000005000124c20123c00113c00103c000e0c000d0c000c0c000b0c00010c00070c00020c000a0c00090c0009200001180007180005100 22 1 8 (.L 7 0x75801d75810075800175801c15815c1581001580 22 7) (.X 18 0x45628100d24025634100a5800090c03435812835814560c12560c124b0c100b0c00d62c100b5800160c03415812c15810c1581001580 22 17 16 (.L 14 0x110c00cd44100d4403414410014400110c034a44104a4410ca4410112802964410d6441001440011580 3 17) (.L 13 0xd44034144100d4400014403434410434410110c03494410c9441011240056441256441011580 17 13))), by decide +kernel⟩

lemma c1m4_1m4_1m4_1_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m4_1m4 1 5 :=
  ⟨20, 0x47290730173086319631962186215730572476317621572906220724732047245731563847314638, 0, 0x2c308b040, 0x0, (.L 55 0xa20028c20100c28000c20028330120330100c0c030b0c10032c02c00c10000c00d30013020c12c20c10030802c20010c00810130000014c10034c10000c04c10c10010c10014c00010c00130c000304300328000a20001028000f4030073c00014c00010000121c00010c00130c00073800114830111400102800032800073c00002c000c2c000d38200d24000008000c08000b08000320000a200009200007180005100 8 10), by decide +kernel⟩

lemma c1m4_1m4_1m4_1_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m4_1m4 1 5 :=
  ⟨28, 0x18309731972167385830582483206831482957216721872148716829a72108300824a7310722873148244720173873205831573848314738, 0, 0x2c308b040, 0x0, (.X 123 0x3c84410023c00173c00833c15c33c10033c00073c05d63c11d63c10163c00035c03c35815d60c10160c00033c05800c13c00c14936010184c06024c10130800024805820c14c30814830810c25c15c26013d65c10030000d30010080800942010025000835010c65813c65810030800130800c00812000814c00813c008101120020e4413ce4411c83c13883c12060010c01810081c02051c10071401c41410130000014c10034c12041810030004c10c10010c11551c10014c00010c00034c00035000140430140c300850000838000868000a68300a24001514000d24000c2400010c001b30301b5400014c00034c00086800193420106400010000160000080000160800180800080800000800165c00185c00025c00161c00151c00033c00083c00003c00023c00073c001618000818000018000f18001514000814000350000850000348001148001348001138000838001038000f38000d24000c24000b24000a240008100007100006100005100 18 2 24 (.L 3 0x8480202481002480 18 8) (.L 18 0x113c00124420024804523c108f48100f4803c34810034800d74813d74810174805c24810024800984815d8481018480602481002480 15 17)), by decide +kernel⟩

lemma c1m4_1m4_1m4_1_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m4_1m4 1 6 :=
  ⟨20, 0xa7315829973187310830183048248320a72197216829872107220824632168246831673858315738, 0, 0x2c308b040, 0x0, (.L 53 0x102404052410101400052404031412431410050c01440c10031001000c10000c00d20010120000014811420c11020c10030801020010c00810034810000c00010c10120c00010c00030430100c00102400104400134430131c000f1c00120400000400120c00100c00010c00072c001044001024000524000324000e3c300e30000d30000008000508000a2c200a200009200007180000100005100002100 9 16), by decide +kernel⟩

lemma c1m4_1m4_1m4_1_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m4_1m4 1 6 :=
  ⟨29, 0x7931b821a8214924932019306924093058204820092469300822783859811838832098219831b831a83159296821792978216931683859315838, 0, 0x2c308b040, 0x0, (.X 102 0xf1801833c10033c00060804420c13c20c118308101138000210044238128e08110e08100344000e08044e0c10833810034400033800030804400c13800c10800c108928108d2410030000070c10031c110a3813964410001c00011c13945810882810030000010c10892010c23c14423c100a10028510109024138008108c3410031c000304001c0c301c04301c28000a14000a20000a2400092000092030094000105400175430185c001054000c08001c28000a2400004400094000113c00106c00031c001158000318001a6c200b68000a3800033800003800196000185c000934001650000e50001054001350201330000d30001048000a08000908000008001108001008000f08000e08000d08000c08000b14000a14000a200009200002200003040000040007040006100005100 2 6 27 (.L 18 0x608000418300e10008e1811063810063803831810031800d118139118101118044218100608044f18108f18100f1803c2181006080 2 6) (.L 6 0xa180004183002100282181106081006080 6 10)), by decide +kernel⟩

lemma c1m4_1m4_1m4_2_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m4_1m4 2 9 :=
  ⟨21, 0x472407240730732017301729862106229621762157298620762056204620163863209724963187248631, 0, 0x28308a040, 0x0, (.L 73 0xb2402ce24124138100b2402432c100b0c02c00c100e0400000c004338124338100e0c10000c000e0c000c0c138c0c100c0c00cf30104038100f3003023c124238100f0803820c13c30810022400832410c230100d30108d3012410c100e30100f3000002c000e08000034000d30000200300d08001234001048301140001234000d08000324000038001150001334001234000034001140000030000e30000d3000002c000e30200e2c000004000f0c000b0c00010c000e08000d08000c08000308000b2800082400012400032400081c00061c2006100005100 9 11), by decide +kernel⟩

lemma c1m4_1m4_1m4_2_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m4_1m4 2 9 :=
  ⟨22, 0x1730732047248621172976215729862056207620a6210730a631163846206320062207249724963187248631, 0, 0x28308a040, 0x0, (.X 66 0x4110c114b44100e00000538100e14038314100b4402c24414824411424410024400031404430811420c10404814833810c24810c13810852c148b14100248001000000214000014000908300900300914000e0c000e30000b44001214000d30000b14000a14000734200718000b08000e0400152830155000144c001000000100000b4800024800122c20104800004800020c000e0c00100c00010c00104400034400103c000e30000130000d30000b14000214000014000a140009140008180007180005100 3 18 32 (.L 7 0x111404521410124400121404434811434810120c0 5 17) (.L 15 0x1048040e48100e48038148100e4003804013830014030014000c10014800000c03834810434810120c10120c0 18 16)), by decide +kernel⟩

lemma c1m4_1m4_1m4_2_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m4_1m4 2 10 :=
  ⟨20, 0x4724073086217320173087601729762157299621a6219760963806229729a729a724a63197249631, 0, 0x28308a040, 0x0, (.X 78 0x14838100620000e2000083830080c00081c014a2010ca2011ca20100a2002812012811c104a1c100a04000a1c00432811c328100a0c02890c10032400cd24100d2402423410023403430810ca1410402810c62410ca2410060c02460810c21810c228118414100a08000d24000218000620000624001218000f4830103c001218000218000a20000a24000624000a08001340001218000218000c38001128201124200c4400103c000a14000c14000614000a20000c20000e20000120000a0000010000020c00010c00080c000d0c000c2c000a2400022400062400011c00081c00031c0006100005100 8 5 31 (.L 9 0xc14030e14100c14000614000e140308141188141388141005200 5 12) (.L 7 0x31c01c50c10050c00051c00c81411c8141005200 7 3)), by decide +kernel⟩

lemma c1m4_1m4_1m4_2_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m4_1m4 2 10 :=
  ⟨20, 0x1730732047240730b63187249638b6218621962197291729572976210622b729a724a63197249631, 0, 0x28308a040, 0x0, (.X 54 0x1880413432012822010022002030810031400c214138a24104a2410ca24138028104028128c1410c228100138134138100a08000a14000214000f08300f14000c14001014000e04000a08000a24000a30000100000a0000134030124c000e0c00010c00020c000120000320001244000214001014000f14000c14000e34000134000334000834000118000b28200b30200b18000a180009180008180007180005100 3 10 9 (.X 21 0x24a38100118000e28024a04118a04138128100d18018a34138134128134104a34100a34034328100128000a0c00482810c828134828100a20020328100a0c0 9 10 21 (.L 14 0x13400493410093403432410012400090c004e2410ce24134e24100e24038a24104a2410090c000a240 13 1) (.L 13 0x33403490c10090c00093400c12413412410012400462413462410091800ca24118a24100a240 13 3)) (.L 3 0xa14014328100a0c0 5 10)), by decide +kernel⟩

lemma c1m4_1m4_1m4_3_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m4_1m4 3 5 :=
  ⟨26, 0x86318621962117290730963146215621732147305730732017300724573176310622762147245638473116385724572947296320, 0, 0x242009040, 0x0, (.X 166 0x2ca40114a40100148004a48100a40018928140928118424140424148200148a2c100540040014100c0003080010080000022010122804822811801014001010050804822c114b0811882814c92012892010081800080000092004822412022414c908128908100b0800802c14002c10c02c104b00114b0010090800092c104b24108b24101324000b2404c12412c124124a04100a0414c128100128000124028004124004100200000b0812d92410992410100000074012ca64108a64108b14114f40100b00028b0414c12c10012c14111413d11412172410050002c50412850410011410011400111400012c000b14000b14300b28000a14000a08001928000b24001924001724000a24000910001464300950000900000954000910000900000d54300e3400111400095400095000014c00012c000148000c48001348000b48000b64000128000b28001928000c24000b24001924001724000a2400185c201820000c20001320001220001720000a20000920000e1c001344001158000a18000918000818001118000114000b14000a14001114000910000610000954000950001308000b08001208000a08000808000508000c4000074000114000113c00063c00103c00100c000f0c000e34000100000c00000b00000a000009000008000007000006000005000004000002000003000 0 16 19 (.L 28 0x200008f0010023c000f00008b3c100b3c100b3c03c32c10903c100b3c000b0c00024003d02c10d02c108b40100b4000024002c54010854012c04011404011500013d00010054000103c00100c00103c2010000 0 2) (.L 47 0x600000118100118004a18100118019304100a18004a4c11932811884c10132002094c10131800132800132402824c12424c101308008b4c10131801914c10120800894814d22414d22810122800122402814812414810132c02d24c12124c10924c10134400134800014800124c300b4800122000404812c048120048101200048c00100c000310001010000 0 6)), by decide +kernel⟩

lemma c1m4_1m4_1m4_3_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m4_1m4 3 5 :=
  ⟨24, 0x4824832018309731972187216829a731a721832118294738483167381738683187315831a82907220830582948297320, 1, 0x2420090402c828b2cc, 0x6401, (.X 62 0x62c130e2c100718100220000210020008110008100200000608100720100600000118100b0000012c118b04100e2c000b04000b1800011800082c30081830081c00071800141c00105030101000040000040c00150c301654001010000f10000c38001758000e2c000b0400165400022000141c00081c00133c20124c001244001010000f10000e34000218000b18000118000718000c00000200000b00000a0000010000090000080000070000040000060000041400040c0 11 12 13 (.L 3 0xc00000b30100c2c0 0 12) (.L 10 0xa00000228100228000a00008828100828100a20100a20000000400c2c0 0 10)), by decide +kernel⟩

lemma c1m4_1m4_1m4_3_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m4_1m4 3 6 :=
  ⟨22, 0x973187316738182908241738a721972187210830183068314831832147380722a73183204824682958297320, 1, 0x2420090402ca4cb247, 0x6401, (.X 50 0x608018008100008000a08008a00124a0010802810002800012814c82411c824101428100824000128000a24000a24300a5000155000082400001c00055430061400000400001800002800012800063c000050001550000a5000004c00084c000848000630000644000040000e3c200e34000008000a08000d08000b30300b10000024000a2400082400001c00081c00061400040c0 19 0 35 (.L 11 0x1c00091c10091c000000500a4c02824c100a4c00130802804c10804c10004c0 7 0) (.L 3 0x132402404c10004c0 9 19)), by decide +kernel⟩

lemma c1m4_1m4_1m4_3_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m4_1m4 3 6 :=
  ⟨23, 0xa83179299821a821b8310924b8210822093019304924932098314838183849317838793193211929692959298320, 1, 0x2420090402c518b1c9, 0x7401, (.X 42 0x51c10070001c10012441c100a1410041c00051c00051c30052800162800125830123c00103c00134020144c00103c00001800162800052800145400144c00091000123c000e3c00113c00103c000d38300d2c000c2c00051c00011c00041c000500000a0000090000010000080000070000001800050800000800040c0 7 9 13 (.L 3 0x90000072410091c0 0 9) (.L 9 0x800060810001800060800051810851810051800000040091c0 2 0)), by decide +kernel⟩

lemma c1m4_1m4_1m4_4_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m4_1m4 4 5 :=
  ⟨28, 0x729862157298620972476200724963196210730173076218631962096380623163863207631172957318724472473205724562046200622, 1, 0x50201404029750a18f, 0x9802, (.X 130 0x11c00001c00421c10021c10021c01c90810090800832410021c00831c141b1811c00411c83014086c10013000011c03040411c404100030030400104010110a0415c04c14130013051014c05012400815c20012020010091c11091c10c91c100530030a1412801410091000041c00060000050000001000090c00070c01830011430011030012400c11c00c10000c00010c10010810000c00420c10020c10091000091c00093c000900000028000830000c28000c1c00060c00084c00104c00103c00010000100000020000003c00001c00143c301400001300000010000e3000020c00010c000c28001b18001b20000120001720001b40000640001a4c201a4000194000084000183820185800090800010800170800080800160800144c00104c00090000150000120000010000140000020000130000091000114830111000051000011000093c00103c00003c000e30000830000d30000528000108200128000b2800002800042800091c00081c00001c00041c00060c00050c00010c00020c00040c0 20 23 9 (.L 25 0xc1c01c030100c1c00013011c13010013003000410080411c80410012000472010072013081c10081c00003000402011c02013080010080000132010084c02174c10174c04d45c1017500 7 12) (.L 10 0x1000040600100640000600040f18100f1814063c10063c0000005017500 0 16)), by decide +kernel⟩

lemma c1m4_1m4_1m4_4_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m4_1m4 4 5 :=
  ⟨35, 0x67209721872097201830482483208321482918310831a8241829a738982487216829082408301738732048314738a72167385831873197316831a7310723a720572047200722, 2, 0x5c20170402c628b34c29714a507, 0x6401a902, (.X 202 0x4c45013400412400412000413403015932c13863413403c14d61013c82413882415c02c15002c134714148714124714120e04131b3411c13010013011413014da5813001412c01412801410401413001c10401c134700124700104e3c10214c14d75014c45c14d81015c20012820015020015820011020014d96010121c03481c14881c12481c14db6411d348138818114818100b8410010810171000021000091000081000141000040400184c001864001810001960301b64001a58001810001310001610000d6c000d68000d24000910000d1800040c000d20001220000920000810000634300624300818001f0c20207c00131c00081c000814000714002280000a08000204000f0000051c300014000e30000188200108200e04000b58000e00000d00002100000200001300000900000800000100000700000b00001000000f38000f34000e34000d6c000e30001b30002280000b84001708000a08000d6800207c001b4c00184c000b4c00174c00212c20214c00124c001a4c000f24000e24000d24000f20000e20000d20001220000920001b64001864001364002050001750000250001f50001350001e40301e70001d70001b58001758000258001a58001358001958001458001810001710001410001610001510000f04000e04000c04000204000804001404000f1c000e1c000d1c000c1c00131c00091c00081c00011c000e18000d18001218000818000f00001100000e00000d00000c00000b00000a00000200000900000800000100000700001000000f14000e14000d14000c14000b14000a1400091400081400011400071400061400001400040c0 7 20 10 (.X 27 0x810120110100110100810000404020010104010100400011600111404101404004050111400101400000b5010160005162c100b58100b50000b5805172c15972c100b5c02c55c10171400000040141c0 0 9 10 (.X 37 0x30134134938138f3413493c100f24000e24000d0403c12413812413490410090400422413c03413803413003410403413c53413853413053410453413c73413873413073410473413491c13491410022400091c00091403c02413802410802410402411c0241140241349001009000 6 10 17 (.L 5 0xe30038d30100d30000004500a180 12 14) (.L 12 0xe30038d30100d30000004500a18019228100a48048528100a14048628114628100a180 12 14)) (.L 3 0x9100100241009000 4 9)) (.L 8 0x130004d40010135000140004c75010075014d41c10141c0 0 19)), by decide +kernel⟩

lemma c1m4_1m4_1m4_4_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m4_1m4 4 6 :=
  ⟨32, 0x6829a721a731183008304720173873200824a720083148319721a73868319731873187218720a824072397204824832068241831832198241829672057200722, 1, 0x5c201704028c74a110, 0xa902, (.X 131 0x44000144000244104244101108044f08100f0800873c11053814400417842c13c008178430138c1010014404480410402010112000002000002c000f1c02070012c70013c01c10001c00011c100108100f44120f44139e00174078110078138b3010001c00021c10421c110314100010000d1010023410012c00112c000c2c000b10000b1c00152c00065430061400051000050c00141400115030113c00083c00112c000e2c00152c000e4000103c00162c001d4030007400000400004400004000003c000008000a58200d28000d10000078001378200e4c00007400006c00011c000108000d0800021c000004000044000038000020000120001120000040000e40000078000e78000e7c000074001e74001c6c300870000e3000006c001a04201a08201a6000196000005c00162c00152c000c2c000d28000e14000614001414000e4c000b4800003c00113c00083c00103c000008000108000d08000f08000e10000d10000c10000b10000a1000051000082400011c00081c00021c00060c00050c00040c0 12 30 5 (.L 11 0x38038400100010000e10001010139010101010000000501d30075e30101e300 14 0) (.L 11 0x112c04412c10012c00112c00402c14402c10002c001e2c101e2c02cc78101e300 11 17)), by decide +kernel⟩

lemma c1m4_1m4_1m4_4_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m4_1m4 4 6 :=
  ⟨35, 0xb924a820092498207820183849314820b8318320983179316931792919319821b821a821a8319321483878380930193049249320a9241929b8380931b8200823682058200822, 2, 0x68201a0402d734b70e2a268a210, 0x7401ba02, (.X 197 0x4c720120248188248170138170004105858149b0810404013404014c320105a60101670165670141b04161b0412020011c20013420010c20016810810010816975810175816575816985c10185c16585c10806810406811d14814196c16196c14996c10105404135415984015584014d20010804816804815975414cf1c144f1c13d344138f70134f7010080c00020c00180c00010c001c0c00160c00050c00073c001414300f50000f70001c58001c5c00175800070c001c0c00130c00160c00050c00177030175830185c00185800185400180c00040c00106000104c001a6000023400020400013400026c001b04000200001000001948000248000748001b48000f70000f4c00211020217c001f78001800000100000070001a40301a0000005c000058001b08201b04201b78201b64000164000e6400004800194800124400114820134400080800081c00021c00088400026c001b4000026800073c00088800028800078800087c00217c000760001b60001060001a60000804000204001b04001004001a04001804000200001000000c00001a00001800000100000f70000070000080000f3800013800084c00074c00104c000f4c00004c001a5c00185c00005c001c5c001058001a58001858000058001c58001758001f78001d64001b64001064001864000164001c64000e64001764001664000248001b48001a48000048001348001948001854001354001754001654000750000f50000f44001344001244000234001034000f34000134000034000e34000b30300b24000a2400080c00070c00060c00050c00040c0 16 8 18 (.X 41 0x6980c10580c10180c16810c16010c10010c101a0c00180c00010c06800c16000c10400c10c76816981c10c76010076800076000000c06801c16001c10c70010c80410080400402010c80010080000122010076800070006921c10121c12074810084800074802224811e248102248049a88101a880000004008400 13 22 25 (.L 22 0xe64065c38101c3800000450173405d534138170171664100170001664071604164158101534055034100158001034004d5814163410563415d6341556341016340 25 14) (.X 8 0x1c38000004538d7015dc34101c3407163415d6341016340 28 1 14 (.L 19 0x258008058159a08100268009668101a5800005806835810035810025800160c00815810c158159c0c100158001c0c059c0410c1701001700 22 2) (.L 6 0xe64065c38101c640381701641701001700 25 14))) (.L 10 0x4c04c80010080000012010080400084c00502010102014d0201008400 19 0)), by decide +kernel⟩

lemma c1m4_1m4_1m4_f0 : Ce 10 273 2 6 281029710476850 Gc1m4_1m4_1m4 5 0 :=
  ⟨33, 0x572986214724573117307320862006389631073016385620462096386320863196214731062297297321762007297631962097241731762187240731062347291729, 4, 0x51539450e54059529928760a111260489052, 0x5404100098025403, (.X 217 0x950024f5010153c00143c05523c15123c10123c00160403c14815920410120400000054893c128c1415dc5810042c15cb10101b1006da1010082c10454010054015de2c10454411000413d13813c944120710114c0011503812de5810022010204804898013002811402810402810ca00164e5c140e5c158e5c16d738139454101e5807925816cb6815db78159b78125250145250139250128630140e6012020c11020c128018100a0800090800080800040800150800140800023c00040c000308000a18000c2800060c300c18000c00000a04000404000100000c3c000f04000a0800120800030800023c000200000980001d3c30097400090800093c00095c001710000808000800000944000544000938001938001738001238001638001138001538000e50000b20001a20200b68000b00001550001844301838001038001000000938001138000e3c001014001f40201f14000538001b58001b38000b10000b54001254001454201250001208001838001038001738000c28000980001840000b5c00095c001c5c00195c00185c000b20000b7800177800081c000c18000a18000c14000a14002014001014001f14000b6c001c5c301c6c00176c001e6c000948001e48000974000b10000a10000810000710001b10000a0c00040c000958001c58001758001b58001258000944001744000544001244001644000b54001254000b68001b68000468000938001938001838001038001738001238001638001138001538000950001250001150001550000e50000a08000808000408001308000308000c3c00093c00123c00113c000e3c000a04001004000504000404000f04000e34000c00000b00000a000009000008000007000006000005000004000003000002000001000 0 14 2 (.X 9 0x64e28100838000e0402803812003810c038104038158e00100e000 4 23 26 (.L 37 0x160400445810045800040405911010511010444410044400000450181c06101c10101c04171c16101c11c060158e0410403810101c00180001c040161000139000104538100538100538000e04001000014038104038140e00100e0003970010045801c45c10045c1597101017100 1 22) (.L 79 0x171c05c81c10081c01ce2010172000083805c32013832010080c02100c10100c00ca4012073810171c00073802074015d01c13901c10c038100a4000101c02804012004011c04010c040139000101000040e00100140101004040e04104538100538100538000e04014a3810ca38104a38100a38100a40000a3804172813972810ca5c100a5c05d92810101c04181c10181c000004400a6400000851c460101600058b00160e10144e10100b00000e2c12db38111b38100b38001b3802c43812043811c43816c438100a5c00181000044400043802845c12045c11c45c10c45c1617101457101397101017100 7 23)) (.L 58 0x1508008e5410153805543810000c439408101408050e08100e50054f38150f38108f38100e3c03c238138908150908125108151108101150050f44108f4413913c10113c03c24410023c02520814520813920813d208100908001208001108024e08148e08144e08100e08039708101708008a5c100a5c05d928100a6400000852805c10805c10804410802415c900158900144900100900001100008038124e0015ce00158e00144e00100e000 2 21)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_1m4_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : i + 4 ≤ j) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_1m4_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_1m4_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_0_3 H0 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_0_1 H0 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_0_2 H0 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1m4_1m4_1m4.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_1_3 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_1_1 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_1_2 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc1m4_1m4_1m4.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m4_1m4_2_3 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m4_1m4_2_1 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m4_1m4_2_2 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m4_1m4_2_0 H2 o o'
  have H3 := snoc H2 R2
  have R3 : Tru n d b i j (Gc1m4_1m4_1m4.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_3_3 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_3_1 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_3_2 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_3_0 H3 o o'
  have H4 := snoc H3 R3
  have R4 : Tru n d b i j (Gc1m4_1m4_1m4.getD 4 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_4_3 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_4_1 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_4_2 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_4_0 H4 o o'
  have H5 := snoc H4 R4
  exact gf e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_f0 H5 rfl
def Gc1m4_1m4_1 : List ℕ := [92405466518032, 129767388074512, 129801746674449, 129743765754368, 129758798086147]

lemma c1m4_1m4_1_0_3 : Ce 9 16 2 6 281442027337266 Gc1m4_1m4_1 0 1 :=
  ⟨20, 0x47248621473187247321173107248631762157291730062273200730763157311729163807290638, 0, 0x543095040, 0x0, (.L 75 0x73801c93813832410073803811c10011c01c20410090c00010800c12413812410890410090400010802460410860410011800501810101804081810084001880414012011880810402413802410012000402010c224118908100038000138104338100138000f3800113c000444300510000c14000020001018000c2000091800070800113c000808000818000024000004000304000020001220000c2000091830091c00131c00011c00122c00033c00113c000140000338000138000f38000834000918000818000c14000b280009080003080008080007080006080005100 14 7), by decide +kernel⟩

lemma c1m4_1m4_1_0_1 : Ce 10 34 3 7 281446608570179 Gc1m4_1m4_1 0 1 :=
  ⟨25, 0x9834584128408430583497318731184108341834084018406841043184316839284128390732874197411839174808390748, 0, 0x603098040, 0x0, (.X 107 0x3ce0c154e0c13cd1c10033803800c100300000d1c03cd0c100d0c11c334154b44100b4404432c11c32c154b0c100b0c00cd2c13cd2c10030000c100100b34000334000d0412c13410c134100134034e0410013803980413c91c12c11c10183803806010180006010010403410c23411c23412c14412c10c13d224124a1c13ca1c10831c104038138600100144000844300a20000a1c000a5c000c5c300c14000510001838000600000610000034000e18000e3400064c000f48001348000b04001804000b0c00010c000a24000a20000a3c00093c000a5c000f38000b54001638301634301654000354000f54000e54001550000e18000100000e0000060000030800064c000948000f48001348000144000344000640000b34000f34000e34000034000234000c14000b1c000a1c00011c00031c00091c00081c0006100005100 15 11 12 (.L 12 0x34400cf44100f44044b3c100b3c00033c02d53c10d53c14553c100f54054b3c100b3c0 17 3) (.L 3 0xf1c01cb3c100b3c0 7 15)), by decide +kernel⟩

lemma c1m4_1m4_1_0_2 : Ce 10 33 3 7 281446608570179 Gc1m4_1m4_1 0 2 :=
  ⟨20, 0x58416839873168418741583428408430084097410834973107328431983428412839274818391748, 0, 0x603098040, 0x0, (.X 62 0x3050410c23413401410011c00001401c00411410011cb3410403411003410001000011011411010431011431010011000051000061000064c00104c30103c000a3c000b1c000d1c00001c000a1c00081c000b1c000b34000d00000844000d2c300d30000230000b34000100000d00000114000d0800011000061000051000064c001244000844000a3c00103c000130000e30000d30000530000230000b1c00001c000a1c00091c00081c00010c00060c00050c00020c00040c0 13 1 24 (.L 24 0x430030d10110334100430010130100130030204100108008d04100230004508130508100134000d10000d0c00050800453411053410c534108d14100d140141341101341001340 12 4) (.L 3 0xd1c01c1341001340 7 13)), by decide +kernel⟩

lemma c1m4_1m4_1_0_0 : Ce 11 69 4 8 281451189803092 Gc1m4_1m4_1 0 2 :=
  ⟨37, 0x6840094485403858a8410842a851795198510950195098412944694439509840784095402950695109510949a944a840a858084379492951184195413951154139492949285819491858, 0, 0x6c309b040, 0x0, (.X 167 0x2ce7c17db38101b3806c138160a1016c00410404812c04816d73814cb0c10d260160a1c14cd20101f0400407c13807c12c07c101f6c161928100038000b3814ce2c10c24811024811411014c10c11410c10002c00012c10c12011012014cf0412431010831017db4814cb3c11412416d35c101a6c10133800173804cd3815cd3814d53415d53410c41c12871016071010032c00132c00012c000f2c000e2c00090400102c00031c00091c000624300640300718000710000744001d44301d70001e70001b38001f00001f4800032c00012c00102c000f2c001e7c001f6c001f80000048000834000d2c001980001960001e7c001f6c001b48001b6800136000166c30164830166830135800153400155000034c002450202488001354000a64000324001e7c00237c00032000132000030400130400090400080400136c001f6c00135c00155c001b5c002284001980001f8000031c000a1c00091c00133c00013c001f00000100001b00001b48000048001e70001d70001338001538000138001738001b68000068001360000a60001960000760001260001334001534000834001734000e3400135800030800120800155000071800031400131400081400011400121400074400032c00012c00102c000f2c000e2c000d2c000c2c000310000a100009100008100001100007100006100005100 18 1 35 (.X 24 0x6121010121006120c11034810091404c50c12431411031410031400d21416121411481014c80c11480c11032010032000d22010034800084800121400c1481201481141481001480 24 3 15 (.L 3 0x136004c3601003600 24 19) (.L 15 0x36000c96010096002456010036000181400c46012446011446012476010076000181001c3601103601003600 24 3)) (.L 7 0x122c02df48101f4800122c07c14812c1481001480 11 18)), by decide +kernel⟩

lemma c1m4_1m4_1_1_3 : Ce 9 1 2 6 281442027337266 Gc1m4_1m4_1 1 5 :=
  ⟨18, 0x862107301730762157297631863147295730732047240622072457245731563847314638, 0, 0x2c308b040, 0x0, (.L 54 0xc3403093410093000093403032413432410090c02440c10031001000c124234100d0802420c11020c13430810030800c00811020010030000010c100a0c100a0000c128100128100a04000328000304000c34000304300c0c000c2c00062c000644000640001138000f40300f20000c34000e34000c0c000d0c00090800032800062c000c2c000304000a0400091000021000081c0006140002000001000004000 13 12), by decide +kernel⟩

lemma c1m4_1m4_1_1_1 : Ce 10 33 2 7 281446590744370 Gc1m4_1m4_1 1 5 :=
  ⟨26, 0x18300830832048245824732017386831873197314829672157216829972187210722082467384720583048715831573848314738, 0, 0x2c308b040, 0x0, (.X 124 0x34f1c10073c01c23c14441410040c00051000045801551015951014441c10045401c21011421015421010023c00021000024400023403c30811030815430814430813430811420c15420c10020c00050c00800c11400c15911010040c01460c11060c15460c10060c00c01811c94410894411001c10030000010c11000811d324109324100e44038c44100f0c100f0000c13c10013c10164404545811065411951411d44c10944c100f04000f0c00010c000c4400034400120430120c30114800114000094400094c00094000065400092c000960000b2800091c00075000090800070800140800141800196030195c00092c000214000c38000710000210000610000960000f04001458001758000458000f0c00040c00010c000254000654000554001654000944000744001444000c4400024400044400034400094c00074c00144c00024c001148000940001140000f34000e34000334000c28000b280009200007000002000006000005000004000001000 13 17 11 (.L 14 0x73401c434100434010334100734000e34300e44000734000334038d4411d13411113410d1341011340 13 7) (.L 13 0x43401033410043400033401053410c5341005340142341002340091341151341111341011340 13 4)), by decide +kernel⟩

lemma c1m4_1m4_1_1_2 : Ce 10 17 2 7 281446590744370 Gc1m4_1m4_1 1 6 :=
  ⟨18, 0x972108301830072208245829872183204824973168298731683068246831673858315738, 0, 0x2c308b040, 0x0, (.L 50 0x71801851c10051c00051801c31411831410031401440c10031001000c100300000c0c10033010c510100c0003010010c21410030801020010c00810030000010c100330000304000304300318000718000818000330000838000e40000e4400112c000f40300f28000e34000510000010000304000c0400000400031c000b1c000a240008180003180007180005080000080004080 6 7), by decide +kernel⟩

lemma c1m4_1m4_1_1_0 : Ce 11 81 2 8 281451154151474 Gc1m4_1m4_1 1 6 :=
  ⟨30, 0x7821193098215929792948208320183893204924a831a82109240822093079316924693068209831582059816821a924782098206931683859315838, 0, 0x2c308b040, 0x0, (.X 108 0x1c314100314014b0c174a2012981410032c00c22c10c830100c20030d20100d20020934128814100d20014220134220100220000c2000832013032010032c00032002c00c12000c11da0811c41410c230101a08000300008368101a0c101d2802997410030800c008120008120b14101a0000016810030000010c12976012092c101a0c000304001928000e0c300e04300a38001328001340001240001b48000b24000d2400134000124000103c00051000076800070c001a0c000774001d64001b64001c3c301570001b48000b14001814001a0400030400182c20181420182420185c000b08000508001928001828001328000528001728000b0000010000020000175800155000134000124000114000103c000234000b24000d24000a38000230000d30000320000b20000520000220000a200000200009200007100006100005100 8 7 17 (.L 12 0x32002070c10070c00072000cc1c120c1c10073003021c10070800881c13081c1007200 8 3) (.L 10 0x528028714100714000728001d1c301d2001481c12881c1747201007200 10 5)), by decide +kernel⟩

lemma c1m4_1m4_1_2_3 : Ce 9 1 2 6 281442027337266 Gc1m4_1m4_1 2 5 :=
  ⟨25, 0x1729732186210623872486380724762076211638432086205620472947310730062257296320462086317631572447245731, 0, 0x5c2017040, 0x0, (.X 106 0x4cd04100134004034100d4c128504104500100034034200100b08000a0800060802c30810030812830811830810090c02c30410030412830412410c100a1400010c02c31412831410450c10850c10050c00020c01400c10800c10c60410001400021414d130104028100030000230138c08118c08114c0813420410851810c61410172c001728000920000d08001130000c08000508000810001760000e2c00172c000e00000b00000e28001728000b2800002800142800012400162000092000154c00174c00144c001640001534000134001434001334001444001344000d44000848000e3000113000001c00101c000118000018000a18000c18000114000c1400053020061400063c000810000e08000108000008000d08000c08000608000508000b0c00000c000a0c00090c00080c00070c00060c00050c00040c0 3 9 22 (.X 44 0x4c00000800001c00131801c60014c01811c01810001800462c100b18100b1802ca18100a18018228138a08100b1801822c100e5c038a5c14d728114a2c108a2c10071801831c100b3000402c13002c11402c10802c12ca00118028118300100e2c001728000b28000a14000a08000b0000002800003000002830000c00070c00090c0 19 10 19 (.L 9 0xb4c02c04c100b4c00004c00144c02ca4c100a4c150a4c100a4c0 19 11) (.L 45 0x1330001308030e4c108e4c100e4c04d738100e5c000e3005cb3814cb38130b38130e2c100e2c000e30000e00000238100e2c03822c100e08000b08038a0812ca0813132c101330000a0803024c129308100b4c00130802c54c10854c100b4c00131402c14c11414c10014c00464c101318001314001308004a4c118a4c114a4c108a4c100a4c0 12 19)) (.L 7 0x80c02090c10092000081000080c00040c00090c0 3 8)), by decide +kernel⟩

lemma c1m4_1m4_1_2_1 : Ce 10 33 2 7 281446590744370 Gc1m4_1m4_1 2 5 :=
  ⟨21, 0x972187216829173873206738472087319731473848311829832108240722083018308320582448246831, 1, 0x68201a0402c03cb28b, 0x6401, (.L 46 0xb40040a2c100b28000000500a40040e28140d28100a3802803810003803c20013820012c828100a20000028000028300d00000d28000e08000d30001038000630000650001350001348000d00000d28000028000d40000b40000a40001140001038000008000f08000e08000630000d30000b20000a2000092000061c0006140004143003100003040 16 11), by decide +kernel⟩

lemma c1m4_1m4_1_2_2 : Ce 10 17 2 7 281446590744370 Gc1m4_1m4_1 2 6 :=
  ⟨24, 0x973108244824072208301829673868299721872148314720873157201738587183201830832173204738682458246831, 1, 0x68201a0402c044b343, 0x6401, (.L 71 0x40c010d0c100d0c000000500d10034810110220100220008120100120020004100100004a00100020000210044200120200110008100028000228120a08110034108a1010c534110b00100d14000d20000d0000003430002c000b5c00175000144c000f5000064c300718000f3800040c000d0000002c000b5c000f5000175000165000012800151c000d1400144c000548000108000008001108000a08001038000f38000120000d20000020000a20000d10000010000c28200c10000b10000a1000091000021000081000071800050c00040c0 3 4), by decide +kernel⟩

lemma c1m4_1m4_1_2_0 : Ce 11 81 2 8 281451154151474 Gc1m4_1m4_1 2 6 :=
  ⟨24, 0x1929783858204820082209245981493109301930a82179299821932148381838a8318320983193204924692459247931, 1, 0x74201d0402c058b409, 0x7401, (.L 67 0x624019024101024000000518040100640041118118244101108045508108144101104044004100044000004045500105500100054000218054200158200118008109518124a40118500100a4000114000004000004030001400071400131c000a40000044000d4c00131c001154001104001504000008001508000108000018001118001518000218000a5c00025800133c001454200650001348000040000a40001140000640000e3c300438000d2c000c2c000a2400062400062000001400071400061400040c0 9 6), by decide +kernel⟩

lemma c1m4_1m4_1_3_3 : Ce 9 1 2 6 281442027337266 Gc1m4_1m4_1 3 5 :=
  ⟨26, 0x16381730732007244729472407305730432057246320473106225731763153207321172956388631862157297621562017314620, 0, 0x1c1087040, 0x0, (.X 258 0x54948101234049034134f40100004001400000d00050b00134b0010103c001034000b0003cb40134b4010102c10070400102c00100402c940104940140224101034040a34100908041124109124101124025544109154101108001154000a44300b28044a5413552812d528101528054e28100e28001528038428154428101508000f54108f54100428000f10128f10100f10000430000c08054c3c110c3c110f30108f30100f10000d10054c34110c34100d3003153412953413cb54134b5412952c100f30000d5400152c03153c134f5412cf54101210048910124e10100f54000e10054e3c110f3813c638100638000f38000400000c0001803813c038154e00110e00130e0014004410094000094800092c001100000e0004002414802412c02414490013890010090002480015480013cb30134b3010080000092012951010142c02cf50100f1003c610134610100610100610010318101124044e2412ce2413c938100938138b18110b1812d52410895410100402404012804010404014900013c12410012410812410152802cc54128c54110c38128c38154e3014003c10403c118f00134f0012cf0014424013c240128240140200100204000920000904001154000854000938000e54000e30001530000e2c00042c000c38300c2c00110800100800022800110000100000000800001c00000400062c00060c00093800095400091000092c000f50000008200f00000f08000634000f34000d30000d2c000d00000d28000d4c00092000114000063c00193c00103c000f50001138000938000638000f3800184c30185c00145c000948001048000634000534001634000f34001154000954000854000e54000910000e10001510000f30000e30000d3000153000043000092c00062c000f2c000e2c000d2c00152c00042c000c2c001100000600000800001000000f00001400000d00000b00001108001008000f08001208000008000d4c00121c00001c001128001028000f28000e28000d28000428000c28000b2800002800022800090400080400000400020400070400060c00050c00040c0 7 0 20 (.L 19 0x430011230101230031548154248130248101210010d4810123400125400120803404815404811004813004810804810120004870010001c0 12 4) (.L 3 0x70400401c10001c0 1 7)), by decide +kernel⟩

lemma c1m4_1m4_1_3_1 : Ce 10 33 2 7 281446590744370 Gc1m4_1m4_1 3 5 :=
  ⟨22, 0x824182907229731473817380830183083216738972187218731732068294831683183204824572018314720, 1, 0x1c10870402c530b191, 0x6401, (.X 61 0x818044018120018100018018d0011810012051810081c02091c100034000134144d18130d18120914101434100050000150100d50000d04000d1800011800061400091c000518300914000948000d18000118001348000830000044001354001134000050000d50000004000d0400140400132c00133c001348000948000020001120000920001020000e3c30043800091c000d18000118000818000d30000830000b2800072800091400081400071400061400040c0 12 8 7 (.L 3 0x6300188301008300 12 6) (.L 8 0x112002064410111800000051473010073001c8301008300 8 17)), by decide +kernel⟩

lemma c1m4_1m4_1_3_2 : Ce 10 17 2 7 281446590744370 Gc1m4_1m4_1 3 6 :=
  ⟨23, 0x68290830973183211829482418308320873148314720683117384738673873200824872107229721672018315720, 1, 0x1c10870402cb20b349, 0x6401, (.X 70 0xd1c02403411c03410003403530011cb34134c2413403010161c01ce5810013410004c00124c10004800014810014c12533412133411ce2c10014c001348000134001334000d2c001638000b34300e2c000e5000045000040c00050c00045400105430103c00091c00081c00000400014c00163800161400013400133400003000162c000e2c000d2c000024001324000c24001320000454000e5000045000004800014800134800113c00103c00001c000e1c000d1c000c00200c1c000b1c000a1c00091c00081c00041800050c00040c0 7 8 30 (.L 3 0xd2003472010081c0 8 13) (.L 8 0x91c01cd24100d2400000052d62010162005872010081c0 7 9)), by decide +kernel⟩

lemma c1m4_1m4_1_3_0 : Ce 11 81 2 8 281451154151474 Gc1m4_1m4_1 3 6 :=
  ⟨23, 0x93009240822a831192949249321a821792998214838482079317838983118384931832093201930682019315820, 1, 0x1c10870402ca24b18c, 0x7401, (.X 68 0x614030018114018100018019000100040041200114a18131018101018125018115018140014140b30100e1401483811482810004800014814002c100140100140001240001018000a18000a18300a20000e2000132000135000165000135000101800035830040c000c00000c2c00002c000a38000004000f50001650001550001350001320000a20000e20000048000148000c40000940000140001240000444000a18001018000f34000e34000c14000014000b00200b14000a1400091400081400071400061400040c0 5 9 28 (.L 3 0x9180185241009140 6 9) (.L 8 0xc14014630100c18000000528e241009380385241009140 5 12)), by decide +kernel⟩

lemma c1m4_1m4_1_4_3 : Ce 9 1 2 6 281442027337266 Gc1m4_1m4_1 4 5 :=
  ⟨33, 0x863816380731563807305620573047244620572447308620762087247320173007241731732117294729462176215621572976316320062286218631573147310623, 0, 0x2000040, 0x0, (.X 251 0x8764108758100c1405850411850416450413011410011410011400401411830411430410010c00400c10001400000c01440010c400100010001310101310010a4c100a4c04d528160658140a1c10012c05800411800416400416000412c00417c824101b0400556c158e0410470c11870011070010c70011d95810595811595810995815930012804c10152800405412805410161800076405991811c66410466411466410866410071410471412471411d86c16586c11586c11c66017c66011466017c70811870811470810002c01c20011420012c20012820011020010c20011c23012cc0813010810010810072400062002481c17c720118720114720101a58139a5810176416976011985c14126411c51010c510119b5c161b5c149c1410145c10135015944c11ca10108a10100700001b0000190000150000006000000400005000005c00004c000078000f78300f38000c04000138000c0800010800060000000400000800002800007800070000070400020430070800074000072000150000070c00155000144c000714001f1400061400011400050800051000050c001b54001b50001b5c001b6000185c00057000066400186c20066000060000117030124400124000057000127000050c00076c00166800077c000730000718001b18001f18001664001b64000664001b54002000001600001a00000760001660001b60001f60000660001960000704000c04000604000004000714001b14001f14000614001814000114000708001f08000c08000608000008000108000508001f48001948000548001650001b50001550001638001a38000f38000138000c2c00002c00012c000728000228000078001a74000740001640001940000540001240000a4000057000127000165c001b5c001a5c00065c00195c00185c00145c00164c00154c00004c00144c000a4c000710000510000210000a10001244000c24000b24001024000f34000e34000720000c20000220000b20000a2000092000070c00060c00010c00050c00020c00040c0 23 7 25 (.X 82 0x7c52c12487c10022005860812060812481411c52012c52012cc7c10062000052c00052002cc14120c14100c2402cc1c17c730114730124730115f30101f2003027c12027c101f08008c7c12cc7c100730001f30000c1400060801c63017c630114630108c18100c18030118159904101f3003187c15990810074005991c14191c17c548101604000604030160159804119804105b64100548049914101b6400191400190806d864105864115864109864101804000764001f6000196000180400181406581c15d81c15876017c76013076016476010476011476010876010165c01c65c15865c10076000065c06171c11875c10075c0 11 7 2 (.L 6 0x724000b24200b5c024b1c15c72c10072c0 9 7) (.L 45 0x1a08069808101a08001808069608161608101608008158101a6006166810166800166000160400166820165c06075810475810875815c75810075805901c11c540100540040914101640001240040948100524001224015f24149f24101f24024b7c158b0817c22c101f2c00022c07c82c10882c10162c000b2005872c17c72c12072c10072c0 2 26)) (.L 24 0x1814014060100060000260100214101808000508061b08115b08101b1401406c10806c161b00101b00001b0800076c10876c10076010876010076c00076006d71c16171c10075c0 5 24)), by decide +kernel⟩

lemma c1m4_1m4_1_4_1 : Ce 10 33 2 7 281446590744370 Gc1m4_1m4_1 4 5 :=
  ⟨29, 0x68298721082497219731482418308320083168311738873167381829183108306720973883210722732047204738982487209720583148310723, 1, 0x20000402d340b046, 0x6401, (.X 149 0x124120904100904004024100900000f24100f2402593c100f6403c564100564065b1410056c01436c10056401436416490c11c00412110416403c12403c101b0c00090c06400c16c00c12400c13db64101b6416c01416ca3c16420010010810116c10112410512410986416096412471812114c101344118a04101c2002117010024c10916012481c10050000130000110000000400001c00000c000050000f28000e50300a38000a0400020400024c000f00000200001300001b00000004000050000018000244001308301304301344001c4400110000110400000c000f6400184400112400090400040c001924001824000920000934000c10000a6c000a0400091c00192400163430165400084000073020081c000818000c1000053c000f2800024c00026400026000196000137000056c000f6c000a6c00196c001c6c000244001344001844001c44001b44001a24001924001824001124000500000f00000200001754001654000a04000204001104000904000004000050001320001220001120000920000120000840000f38000a3800091c00081c000934000510000c1000002c000a1800091800001800081800071800050c00000c00040c0 6 1 15 (.L 13 0x840041c20101c20071320101320001c4000084002104c1713401213401013400000004001180 16 8) (.X 10 0x180002181000180009181049181002180009180081181241181001180 6 7 9 (.L 13 0x21c00801c10001c00091c10021c00091c00811c12411c10021c00011c00861c10461c1007180 7 2) (.L 14 0x21c00811c10011c01c80410021c00801c10401c10012000462010001c00081800061c1207181007180 7 2))), by decide +kernel⟩

lemma c1m4_1m4_1_4_2 : Ce 10 17 2 7 281446590744370 Gc1m4_1m4_1 4 6 :=
  ⟨30, 0x673848241738472098290830572073204738672097319721483107220831832118311829873187216829832018309824872097209738683158310723, 1, 0x20000402c274b455, 0x6401, (.X 158 0x59044100140101140001004044040104040101000000c40101030041230101230048630100648048a1815c04415c00414165c100628028418158244100a10028010101100000144131348158b08174e44154e44144b40100b40104b40130b40100b3002c03014003014c030130a4812c20014020012820014c20010010814d048101624058b24128e30108b4c128018100b0000110000060000170000000400001000003c000d3c300e34000e30000e44001104001108000204001100001500000a0000020000000400003c000030000b44000244300204300b08000b00000b04000b24000010000b4c001230000510001640000b4000114000100800104c00104800100400141400184000076030081c001a50201a5c20166800165c00164000105c00184000104c001414001d38001d5800162c000e34000e44001644000b44000e5400165400087000166c001668001940001640000b4000114000184000165c00155c00105c000e28000628001608000b08001108001008000a08001500000600000200000b4c00104c00024c000614001414001048000a48001348000b0400110400100400020400000400003c000e30000b30000d30000630000a30000030000b24000a2400022400081c00061000001000051000000c0 0 23 3 (.L 3 0x105c04005c1017000 23 16) (.X 15 0x164405974415574410115c04415c10170400425c14405410170800150004405c10805c10405c1557001017000 22 29 5 (.L 8 0x1654059154101154000000508974101d24025674101d580 21 22) (.L 3 0x1d44045674101d580 17 29))), by decide +kernel⟩

lemma c1m4_1m4_1_4_0 : Ce 11 81 2 8 281451154151474 Gc1m4_1m4_1 4 6 :=
  ⟨32, 0x48201838492419309320a838093058207838a82009314931192958381931932109246929a924a82198207820793108228320a831982179299831693159310823, 1, 0x20000402c95cb052, 0x7501, (.X 167 0x1c850150d1c10073401c83410012013412011c804101420000804000834050020104020134020100800020c00100030000d30100d30030534100534035614100558058e1414800416000415c00416005012076010140000143402015011c15010015013415010403411403412020011420013020013400812020411c20410010814905010071001c31012090811c90813805810853010891010023810831410863011883010831812032411c32410140000180000000400003400005800005400115430114000144000140400000800010800090800095030090430090830090c00020c00040c00060c00140000120000003800000400001400005c00005400142000092000081c00081800080400083000080800080c000058000864000b5800075c001c64301c6c000b2800142000092000141c00091c001f60201f28201f1c00121c00081c001260000860000760000818000778001d6c001c6c001a00001200000864001344001404000804000704000004000e1400143400073400183400003400013400053400125c00075c00005c000d2c000d58000b5800005400144000134000124000114000083000063000053000083c000908000808000708000608000008000e08000108000508000d08000c08000910000510000210000b2800090c00080c00070c00060c00050c00020c00040c0 1 24 11 (.L 14 0x8009800160d08100d080098341018000018340008601348601008600018080201601081601018040 2 0) (.X 8 0x4985015011c10146000070405016014980411d8041018040 2 23 11 (.L 9 0x141c05121c10144800121c05014811c14810120400000052425c1 7 20) (.L 15 0x95c00000040095c02445c10171001075c14970410075c00015c02425c11c25c10425c11025c11d7081017080 23 9))), by decide +kernel⟩

lemma c1m4_1m4_1_f0 : Ce 9 17 2 6 281442027337266 Gc1m4_1m4_1 5 0 :=
  ⟨42, 0x72447610622173006215761863847315730563816388731073007604620763107318621863106386320562057311761076157297621572473200729162106238620472976201731432047248724732153201729, 4, 0x1c650719b01328088a5407d53165ce4d7113, 0x5403540410005402, (.X 485 0x89310189338184e4c110e4c100e4c00000044da10100944024a44179d70130e34181f9c130310111a8810c23c134a00110a00179244145778134c00110c00179654134b00178f4815938815538813432811032813ca0c18ca0c144a0c12831c17070c125454150d74130338128338100338178e0c174e0c14e220178438174438145928134928164a24100a2412884010c84012822010c220155438138d7c124d7c14e634138d98184d9810cd9813652c128710100710178d54198d54136530112530169d9814dd9813946c13db50169b50135b50175b50161b5015db50159b5019db50145b50134994110994191340179d58171d58100d0c00040c00032413490c11090c101f10078d1017cd10198d10174d10101a1006951018951015d51019d51014d51016d83c15183c168f60190f60120f60100f60100f7807973c144f5c17a76013d89c14589c17976016976016275c18979c160f4010105407da40191a40155a4019da4013d56c16956c13556c17556c16156c15d56c15956c19d56c14556c18c75015541c162774156774135d9c199d9c171d9c135a4c199a4c175a4c159a4c155a4c19da4c145a4c15157c18157c11157c12800810c00814020013c200184288180288134724110724138a30134a30124a3018ca30110a30189a5c14da5c17a758176758100e28001a28002228000d28000c28000a24000a50000a1c000a4c000a10000a0c001928001944000a18000a2000081800080c000800000a0800066430060800030800020000222000221800220800224c00244c001028000f28002228001928000c28001528000a20000a18000a4c000a08000a44000a00001068001a88001a34001a98001a28001388301a4c001744000c24000a24000994000900001a74001d4c001d0c001b9c001e9c001a9c001f9c00269c00169c00159c002750000f5c001a5c00179c001b60001854001850001800000e30000e24000e0c000e0000091c00070c000700001d9c00189c00179c000f60000f9c001e74002674000e5000095000141c001b50001b80001854001528001550001580001510001544001a9c00229c00274c002744001d9c002108001b3c00103c001b38000e78001b68001068000f68001a88001b34000e34001e34001a34001a7c000d7c000e98001a98002674300d98001f98001090000f90001a90001b74000e74001e74001a74000d74002674001b60001060000f60001e60001a60001f60002460000e30001a30000d30001930001b5c000f5c001e5c001a5c00225c000d5c001f5c00245c00185c001b58001e58001a58002258001d58001858001758000d2c001b50201b54000f54000e54001e54001a54002254000d54001f54002654001d54001854000c54001754001654001928000c28000e24000d24000c24001524001020000f20002220001820001b9c00299c001e9c001a9c00229c000d9c001f9c001d9c00189c00179c00169c00159c001aa0001b50000f50000e50001a50000d50001f50001d50001850001750001650001550000950002750000c8c000a8c00098c000d94000c94000b94000a94000994000e84000d84001984002684001484002384000e1c000d1c00151c00091c00141c00231c001b80001f8000158000278000148000218000221800081800104c001a4c00224c000d4c00264c00244c001d4c000c4c00174c00164c00154c00084c00274c001f14001b10000e10001e10000d10002610001d10000c1000151000091000251000211000071000100c000f0c000e0c000d0c00240c000c0c00150c000a0c00090c00080c00140c00230c00070c00130c00040c001008000f08002208000808002108002008000608000308001f04001504000f48001e70001d70001670000970000770001b44000f44001a44001944001844000c44001744001644001544001444001344000344001244001000000f00000e00000d00000c00000b00000a000009000008000007000006000005000004000003000002000001000 24 14 22 (.L 107 0x1800000c60101830031d60101d60000c44061174131d44174c44101d30075630145630144c58100c5800000457ce00100e0000103810107c138a40101028041828140828100a2002892012002413890017c90013196010196000182800184400092000090006496012896014496012182410182417674410107c04187c10187c101f6000183817ce60142738101644001828030a58144a58161628101628059d28101d28001d4402897414497410182400274406272414499c12549c19dd50101d30001d24001d5003037412837412437415037414437410099c001d0c02439c17670c10270c00c79c10271c02549c11d49c138d9c150d9c11cd9c10cd9c101038000e60000d9c042738162738134e9c11ce9c10ce9c10275002546019d85019dd38150e7410ce74100e74000e9c00185004183817583819d838150e60100e600 0 24) (.X 8 0x183000182800180c030e60128e6011ce6010ce60100e600 3 22 10 (.L 65 0x174400094405c34412434410094400034402564410d644101644001e44045878101244300f48000f68001aa00024a030245c05d890101e6000246000170c07836019036019180c15d80c10180c09106010d06010106000100c06274010e740140f9c10184406274415a74415a72410109c000f9c00099c00274404039c13c39c12439c14439c16270c179c0c10270c025c9c10dc9c10277000037009d67010d67019d52412435410167000150c02435817035814435815d60c15560c19d60c10160c0 17 23) (.X 37 0x44f1c144f2410074401c344101728000a9c05d82819d828101d30000c5c000c9c07583015d83019d83010170000270003006015d80019d800100f24000f1c02433c11c33c101830001828001800000f0c00034403036012836010036013d80c14580c10180c06160c19d60c10160c0 3 29 35 (.X 70 0x64a10124a5c15da28159a28155a2819da28145a28164a5416952813552819952815d52815952819d528101a28000d28002628001728001628001528000a1006a72813672819a72815e72815a728156728112728100a9c00099c00271c02839c12439c11c39c12835419950c19d50c10150c02835815560c128c5c128c6815da30155a3019da30145a30101a30000c5c06a73015e730156730112730128c9c100d30002630000c9c035d30199d3019dd30130398128398101d3000260c00160c00270c030374199d0c159d0c19dd0c101d0c0 24 14 9 (.X 78 0x6a78415e784184e5c184e68184e9c184e7c184e34184e9817953816953813553817d53819953815d53819d538145538188e54184e5414ce54100e7c000e98000e5400278407a73816a73817e73819a73815e738156738188e9c184e9c14ce9c13947c100e9c001f5003949c12549c17e75015e75012475415d51c14551c10275000151c02479c15079c15e71c15671c100944044f24100e4403944412544411d44412543c144f50100f24000f5002473c15073c100f1c00171c00271c00074403d81c15d81c19d81c14581c100e68000e5c000e9c000e4406983815d83819d83814583811ce60100e600 4 33 19 (.L 68 0x204c08144c10144c04ca50100a5002975010175002935c15135c10174c00144c05e74c15274c18274c10274c05e72814ca9c15e750150e9c19db3815e750101b3806e738101b9c06e29c13a29c12a29c15229c10229c000a4c038a8819ca8814e228100008401b8800222800225006d58812958815158810225405608814e280100e8808a138101b8808a06c10228408948410225008a05010228000204c06d58018958019d58015158014d5801015800014840821541395841895841515841015840884841544841021100 19 32) (.L 163 0x234408d74415c944144a8c10234404478c10178c05cc8c144c8c100c8c000a8c00231c00230c03158c12958c11d58c10d58c10158c08c95410152405532414532414494c10094c08c930154c2414cc24100c24026730154430130a10154e28110e28144e28100e2802933815472814472818ca1c100a1c02971c10172400178c00171c02545c18d45c11d45c101e5c000e78001750079738150e5c11ce5c100e5c05da38129a3810099c03139c12539c10094c03834c15434c12434c19c34c100c4c000a4c03a74c13274c12a74c10e74c100e6800274c00130c00134406933819ce4c10ce4c144e4c13a64c15664c10e64c100e4c03954c10d54c17973816973814c428128c6816843014c43013845c13045c12845c11c45c131710129710151b5c16cd5c110d5c101b5c000d5c00171006e15c13615c11215c14e63014cd30130a3413662814e628112668131a98129a98101a98001a1000178409a16811216815da84101a84000d4c00264c00154c00131006938413614c19a14c15614c11214c10214c04d08416953013553019953015d53019d530145530100c54031954100c10031910102684041f84169f84199f8415df8410195400108406615418e15414158416958415d584101f8400158400191006c48413448417c4841984841544841661101021100 17 35)) (.L 63 0x141800000c401b1801886c101b2006d32010084c04d52012226c11a26c101b8800152006d588122254155688150a18102258002254000a18058a88154a8811a228102228059328155328100008501b4c000a4c06e74c15674c12a74c10274c02949c14d49c10164c08945812945814d458101650002750055428158a5019ca50118a50102250000a5000144c089a50129a5014da50189a6c14da6c101b68001a5006ce68150e68100e68069538101b38000e5406d838155838100e600 6 20)) (.L 29 0x2700000d9c100d9c09d734100d5c03405c100d54001504000504201f14001f10001f04000d0000170000270001407c11007c10407c135f0015df0019df00111f00101f00000004400c58059d30101d30030374101d0c0 0 39)))), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_1m4_1 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : i + 4 ≤ j) (hc : n = j + 4) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_1m4_1.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_1m4_1.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_0_3 H0 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_0_1 H0 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_0_2 H0 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1m4_1m4_1.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_1_3 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_1_1 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_1_2 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc1m4_1m4_1.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_2_3 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_2_1 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_2_2 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_2_0 H2 o o'
  have H3 := snoc H2 R2
  have R3 : Tru n d b i j (Gc1m4_1m4_1.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_3_3 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_3_1 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_3_2 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_3_0 H3 o o'
  have H4 := snoc H3 R3
  have R4 : Tru n d b i j (Gc1m4_1m4_1.getD 4 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_4_3 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_4_1 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_4_2 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_4_0 H4 o o'
  have H5 := snoc H4 R4
  exact gf e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_f0 H5 rfl
def Gc1m4_1_0 : List ℕ := [92401154773776]

lemma c1m4_1_0_0_3 : Ce 7 0 2 5 281474776458546 Gc1m4_1_0 0 1 :=
  ⟨24, 0x453865306520462446311629632106291631052306316320452046296521532005226531153805381521163005210630, 0, 0x443091040, 0x0, (.X 144 0x4010013950010150000015414070011440010071010062c01942c10132c01c82c11882c14c82c100738000740038a1c140a1c10072801c92813d24013922814122810084c020a4c15420013820011420010082802062812931812064c10065001885012c830154c08138c0812c814130e4012861c14c61c131538109538101530001538000c38000638001338000038000e2c000e40000e3400103c000a48000a38000a40000f3430113c000a4c00134400081c00074c000710000838000a38001338001238000e40000e3400150400071800062800064c000638000210000700000200000038000c1400153800163800152c00142c00071000081c000830001530000818000718000628000308001508000200300c0800150400084c00074c00064c000a4c000700001500000200000100001758000850000c50000a4800083800153800013800163800123800082c00072c00152c000c2c00062c00142c001344001244000340000c40000a40000140001240000e40000b4000033c00123c00113c00103c000e34000814000c14000214000014000b14000724000a240008100007100006100002100000100005100 4 14 2 (.L 25 0xe2c02c738100e2c01c63812c63810072c03931c12d31c10074c00063804ce1c11873810073801c03810133801c83811883814c83810083800003802043811c438118438100438100e100 11 14) (.L 37 0xc3c03023c10833c10033c03d00c100c2c000c3c02d03013d030100c40000b1403054013101412d01410030800034000101400d00813d00810c240114240100240008440100240001014001010008040114040110040100040040e0010003800073810073801c438140e10100e100 15 12)), by decide +kernel⟩

lemma c1m4_1_0_0_1 : Ce 8 2 3 6 281474794288707 Gc1m4_1_0 0 1 :=
  ⟨29, 0x7417631764056482739573974310739173927411741574176410633563026486430763027405734743006480632173407341631174006310740, 0, 0x503094040, 0x0, (.X 221 0x1130030e4411446015181011802c15021410893c10093c119854101138039044131044160b20150b20100f1803db18101038040b3810090000092c154b24160b24150b24100b2411cc2410835013d54810181006001015001011985010185012c82813c828119348100154161504154f2c160f2c150f2c108b3c128b3c100b3c140c38118c38124e3010882410082416092013c920150920100b18000b0004012c11812c10012c120b0410555010100400464014501810181800180001966011566011166010166011964c119758115758111758101758119b5c115b5c111b5c101b5c10801812801810401811401811c60016c600100b24000b38000b2000113c000b3c00153c00103c00093c000f04000f38000f20000f50000f00000f70001548000f4800134800185800137030134830135800071800111800115800153c00103c00183c000b5000095000021c000200000a00000814000810000800001018000f6c000f50000f48000f30000f00000f7000063000056c00046c001758000600000b54000b08000308001140000b28000228000b24001524000224000b6000156000096000113c000b3c00153c00093c00183c000b04001504001804000f04000b38001038000938000b20000220000a08300a00300a2000092000182000012000021c001118000218001018000a18000e18000718000f68000214000814000714000614001714000f7000081000071000061000171000051000066c00176c00056c00046c000b50001550000350000950001850000f50000150000850001a6400184c001158001858001758000558000458001358001548001448001348001130001030000930000f30000e30000730000630000d30000b00000200000a000009000001000008000007000006000005000004000 6 10 9 (.X 62 0x6141412045011445010045001075016042010061401421810081006142011142010021800085000075001940812025011c25011425012096012016016140410015005020410075006142412095011c95010095001c22415022410022400020400025002550810550815150810150800875411475410150800151c00805411c054124f1c11c654101518000648054f18148f18100f1c00150001c03c11803c154f00100f0000063c100f1803cb18100b1802ca1813ca18100a180 5 6 9 (.L 10 0x8500205501008140218141518141018140005500606141506141006140 20 8) (.L 10 0x14480485501005500005480515141495141015140546141486141006140 18 20)) (.L 27 0xe18039118101118000e18044f18138f1810113c044c3c118c3c100f3803903c11903c13103c10103c000f3004063c13063c100f1801823c10023c03d408100250050608100250000218008a18100a180 6 14)), by decide +kernel⟩

lemma c1m4_1_0_0_2 : Ce 8 1 3 6 281474794288707 Gc1m4_1_0 0 2 :=
  ⟨25, 0x1648264807405741573964300632764156307430573407417630564806337640173927397431763127412631274016311740, 0, 0x503094040, 0x0, (.X 144 0x154004015410114004014410831c101504000144055604145604100120128c00101540041454101830000c00060130100130101804004060128f08120c3c11cc3c15cf30100f30108f30149340145340151340104c40101220048420120a3011ca3013cc28100c28108c2810135000144004d15014115014915415915415154410160400405815c200101228028548110548120710101648100f30000c40001328000f28000828001528000c28000728001128000528001028000d28000810000830000c1c000c04000c28000434300610000c40000140001644001128001518001550001254001654001340001328000008001244001644001544001150001240000a24000510001348001258000f20001254001654000f3000083000135c000f5c000f1c00081c000c1c001518000718001200001800000f00001600000c0000170000070c001808000258300200300f08000c08001708000008000308000804000c04000004001344001244001644001544001550001150001214001414001340001240000c40000140001140000f38000d28000828000c28000728000b24000a240008100007100006100005100 12 8 6 (.X 26 0x20a00100028028800100800000220120a08100228100808000228020708128708120700128700100700000708000f1c108f1c100f1c01c43c100f1001c83c11083c13cc20100c20108c201008300 0 18 13 (.L 22 0x132804d228129548101528055228101254055048129048101240048a4014d02810102804d12814912814112810132800112804d2281452281012280280481012000 10 19) (.L 3 0x12200200481012000 8 18)) (.L 17 0x170805c80810080800982010182000085c00080806002015c02010802015c80010085c000800060c2015cc20100c201008300 2 23)), by decide +kernel⟩

lemma c1m4_1_0_0_0 : Ce 9 5 4 7 281474812118868 Gc1m4_1_0 0 2 :=
  ⟨33, 0x175838506844674008498741284407420844754037588750675885400850384987400741154107430851875168491849854128496851385128512741285017411850, 0, 0x5c3097040, 0x0, (.X 290 0x1d18075718101d2c001d1802cf74118f7411d160100b3c00063c02c03c11803c10123804813816404010004000194000014016414014586816512410193c00190403e06410606412d208100f70148f7010093414893416477014877014891013891010116001d260145260168a44160a4411d04c14504c10120402d20011920013404812404813c048104048160844135f00141f0010203c00200403c08010408011c26814426810171805ca1811de4c145e4c13530814130816511c14911c10874413874412c51010126416926410926414594811194810003c00013c10103410903414d03417d03411cd40144d4014137c101934001944034a64144a64110a6410012410831c100a5c010a2c15cb2813dc2411462c11062c100b1815cb18148b1812d774165774100a6402992c128b64118b6413891c169b28165b28161b2811082813d074101d40001340001d34000b34001c34001334000d24000d1c000d18000d48000d40000d3c000910000510000d30000a44000a10000844000530300510300814000810000a34001c34001734000d24000d1c000d44000d30000b00000b08000b34000b48000a18000d18000818000614000610000d48000648001e1c001e44000d4000074000104400103c001004000b28000b64000b18000b4800206400176400191800006400000800200800026400004800024800194800123800007c001b68001d64001d78001d40001d3c000b64001b64001b60001f00301f08301f4830137c001360001d2c000b28000a6c000b00000a68001b68000080001d5c000b5c000b08000008001a08002008000308001d64000b64001b64001a64002064001764001a4c00024c001534001c34001734000b24001c24000324000d24001d78001378000a20001c1c00031c00131c000d1c00091c001e1c000b18000a18000018001718001918000818000b48000048001a48000248001948000648001d40000040000240001340000d4000074000007c00137c00107c000a44001344000d44000944001e44000844000744001044000b14000814000614001114001d3c001c3c000d3c00093c00103c000a60001b60001a60001960001360000860001260001758001550000238001338000938000738001238001138000004000904001004000f04000e04000d30000b10000a100003100009100008100007100006100005100 25 2 17 (.X 18 0x4996813dc64101c64065270101c48065234170d48100d48049934101934035064101a6400194002d9081682641342641402641002640 9 0 33 (.L 23 0x1924064024101924064f2410193c065c3c125c3c165c0016407013c070100064000d3c070d00164d00124d0013c03410007000003400093c07090013490013c0241000240 9 25) (.X 44 0x6824410024404470816821c14584c10136006074c14ce4414ce1c14473810073806823811c238100e1003821010831010031001090c10030800021c00023800032400c90811c90813890811090810c224108b1010022400a024101210038948110948100b1001092c100b2400202400022400094802c0241800241080241480241000240 18 26 8 (.L 10 0x71001da10101a1c001a1001ce68110e68101a38039268111268101a480 4 7) (.L 10 0x131c04da1c101a4c04d16811d168101a1c001a4401d268145268101a480 7 19))) (.L 26 0xb3402dd34101d3407593412d934101d64074664134664101918018d64100d1802d734165734119734100b3400173402d93415d93410193406423410023403470810021c01d90810021c0002640 13 11)), by decide +kernel⟩

lemma c1m4_1_0_f0 : Ce 7 1 2 5 281474776458546 Gc1m4_1_0 1 0 :=
  ⟨23, 0x65214538452065300631152106301631462465201538163063205320052265316321463146290521052316290629, 1, 0x4512d10d0, 0x1000, (.X 130 0x1000000440100834020734100d1c03541c10141c050e1c104234140d0810080800842014081010081002161014161011ce28130a34108d28100e1c01c93810141403942412095011c950114950134b40158840100914024414110008110100100910024710120710134a2c11051c124714120714101434000d28001408000308000d08000708000240000228000214000200001208000408000404000400000f48300f18000414000614000204000214000200001134000d0400041c000708000728000714000908000408001208000d0800092000024000143800143400081400081c001308000840000b40000614000c28000b40300b2800092000095000085000093800143800085800045800135400143400113400091c00081c00141c00041c000908001308001208000308000d08000930000d2c000c2c000404001104000d04000f04000704000204000840000d40000b40000f18000118000e28000d28000728000c28000b280009140008140004140007140006140004000003000002000001000 7 13 15 (.X 25 0xd30030b34100d2c03512c10512c10112c00000040034000c04010034000100000c24010024010024004080810080803421c120708134a1c108a1c100708000728008d1c128d1c100d1c0 1 13 9 (.L 7 0xc04030b04100c04000b04030d0412cd04100d040 1 12) (.L 3 0x70401cd04100d040 1 7)) (.L 22 0x141401485010085000081405022011422010140802070815070810021402090811c90811490810090800070802480811c808100808008d20100834020734100d1c0 5 20)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_1_0 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : j = i + 3) (hc : n = j + 3) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_1_0.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_1_0.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, j, j + 1] (j + 1) c1m4_1_0_0_3 H0 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1] (j + 1) c1m4_1_0_0_1 H0 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, j, j + 1] (j + 1) c1m4_1_0_0_2 H0 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1] (j + 1) c1m4_1_0_0_0 H0 o o'
  have H1 := snoc H0 R0
  exact gf e [0, i - 1, i, i + 1, i + 2, j, j + 1] (j + 1) c1m4_1_0_f0 H1 rfl
def Gc1m4_1_1m4 : List ℕ := [92383991681824, 167167962173697]

lemma c1m4_1_1m4_0_3 : Ce 9 128 2 5 280959380383026 Gc1m4_1_1m4 0 1 :=
  ⟨26, 0x6244629652175210538753185216320063076245320653163214631163105228531452016304624153865201629165006290650, 0, 0x2c308b040, 0x0, (.X 195 0x1d10c10152c05452c10052c02cd14100d14014f3410110c04550c14903811103812123814123813d238111238101238001038048438140438100e10010838100d3c034c3c138c40101030040430138c10100f30000c1003c83011083010083003022010150c05420c12040c13831010112c00404412c04410c21c105018100c10000c08010b30108b3010c44810875410d01010501010083000083803062013862010031000042c00c21012c21010861410841814461011c61010061404064810c64813864814521811d218115218118e3013ce30154e30108420100b0800832c13911c10012c100630000638030f18114f18138f18148f20154f20138f2011883c101154154a4412c30410012c000d2c000d30000c2c001238000738000c38001138001438000a44000a54000950300a24001010000310000404000a4c00164c20175800111c00075400121400101800060c000604000810000808000a4c000610000a24001220001240000a44001244000044000a6400176000074430121c00111c00121800081800101800111800071800123c00083c00063c001030000d30000f30001214000f14000a54000054000854001154000754000f54000c5400055400120c00080c00100c00060c000d0c001758001238000838001038001138000738000f38000c38001538000338001438000a4c001210000010000810001010001110000710000610000310000004000804001004000604000f04000c04000304000e04000404000d2c000c2c00032c00012c000a240008080007080006080005080003080004080 11 6 14 (.L 17 0x508014b08100b0800952c10152c05512c10112c02c14410110400464410111800060400052c044b18104b1811462c10062c0 2 5) (.L 60 0x854020c54100c54030154100c04030f04154f04100854000f0402015413d504101504004054100054054e00100038055100139100101138000444138444101110010144100804000404000138120e04144e0413ce04154e04110e04101104000e0404470413870410073803841c10441c14471010071000070401031c10431c110344104344144e0c12033811033810433810110c00070c00033804520c11d20c13920c10120c00cb4810122c04862c10062c0 21 8)), by decide +kernel⟩

lemma c1m4_1_1m4_0_1 : Ce 10 258 3 6 281032412657219 Gc1m4_1_1m4 0 1 :=
  ⟨39, 0x964127419648074117418630264806339630276076315739864106315734763007402739163127408734174056300431173474307641643006485741063297397431863196311739176007390760, 0, 0x38308e040, 0x0, (.X 268 0x4560c10160c058a0c14565415d23012cd3015cd30148d30140d30100c48000c34049730135730100b2402d024100c5c00102405d030124c40100c40041830101654058a5412434014175413035c14170c15423815023810573415573415173410405810175400170c055d5c10dd5c15473810152800032805512810d12813113415513412910815424410c244150244130b40128b40134b4015441c16418813164411c65413865411065410025000835010037405427410c27415985c14585c11851012cc24128c24101628100c60030b6012d060119c1412885810025400835415035413c35413435410525c15525c10d25c15c10c16410c13c10c13410c15df04135f04158d60144d6010583415583410d83417d83415183414983410187c00177c00017c001f64001f34000188001f8c00258830258c302518000654000624000c58000c44000c34000c2400017c001f8c000c68001f7800180400185400180c00185000184800151000266830089800217820215c00170400175400170c001750001840000c58000a44000810000828000858001644000898000624001748001740000b40001734001634001358301344301334001134000e34000810000510000c2c000b6000081c00215c00005c00185c000c58000058001858000858001758000898000c04000b04000004001804001704002518001c18000718000188000c54002554001854001754000154000654000c0c00180c00020c00170c00010c00150c00247c00017c001f8c001850000250001750000150002250001550000350000c28000b28000028000828001628000510201c14000614000c48002148001848001748000148001548000348000264000164000364001f64001464000b80001f78000c44001844000244001744001644000a44000274001774001c6c000c68000c40000b40001840001740000140001540000340000a4000013c00153c00033c00143c00193c00113c000238000738000638001138000c34000b34001834001734001634000134001534000334001434001334001234001134001034000f34000e34000c24000b24000124000624000324000a240008100007100006100005100 17 1 3 (.L 60 0x124024b0410012402ca04124a04100a24005028125028100b04000a4002ca04140128100128004028100028028c00100c00031600129600100c5803175810175810175805c15810170400014000013012cc0415cc04158c04128c04140c04100c0403110415c330104330140330100c0c03110c15d53010553010d530141530100c54031154100c4405915c13174410574415574410d74410174405c34410160400154400034405910415414410c1441001440 9 1) (.X 45 0x39154101544054344139150134f5415433c134f5010033c00143c05513c10d13c15113c10113c03d94413d90c10036400194400c26414426413826410226408946410225008815016415013c150134150100264000150064108150204100204008a0410012802960410160400034400144400910415910412910410c1441501441641441001440 14 20 11 (.L 7 0xe34035538101538000e340554381354381014380 13 14) (.L 7 0x22380899381022380019380894381654381014380 14 34))), by decide +kernel⟩

lemma c1m4_1_1m4_0_2 : Ce 10 257 3 6 281032412657219 Gc1m4_1_1m4 0 2 :=
  ⟨25, 0x8631073496317431074057347430164864302741563086417631574176415739264876302740063296412739276017391760, 0, 0x38308e040, 0x0, (.X 129 0x83c03d520100854021054100a38028b38101054000b38054b4013902c10110c04420c10c21810864410073c01c33c10833c11d220129418100f08008b3c10102c00072c000b0804092c11c92c10892c100a08001024008928140a24140a2c144a2c124b2811c32410832410070c00c21c11ce4012103814903814503812903813c30414121811d218100f04000f54000324000b3c000b54000b24000b28000628000a2400070c000704001428000a3400073800141400043430051000103800111800141800161400141400084000084800104800101c00121c000844001044001858200c6000102c00112c000b3c000818001018000650301218000718001118001418001714001614001414000b54000f5400070c000f0c00150c000828001028001128001428000b2800062800124c000838001038001238000738001138000a38000700001100001004000704000b04000f04000304000a04000e04000004000a34000c24000b24000324000a240008080007080006080003080000080005100 7 16 26 (.L 37 0xb3803912c10112c00113802c144138144100b0404500412d004100e04040a04144a04138a04101004000a0404110412910410110400404410110000110402c74410074410474410074404461c10071804481c11881c10081c00072c00474012101c14501c12d01c11901c10101c0 14 11) (.X 22 0x2062810862810062801822810434410110c00110000c244100244101108000a0804480812880810080803c72010872013c73810081c00073802101c13901c10101c0 2 1 13 (.L 35 0x1218048f18100f1803c31813ce4810123804883810083803812010060c00080403c11810c118120604100804000604020a04118a04100f3803873c10123c00073c04883c11c83c11883c10083c000f1802023c11823c100a04000f0801820412820413c1081001080 6 18) (.L 7 0x11040440041011040000040442041002041001080 1 17))), by decide +kernel⟩

lemma c1m4_1_1m4_0_0 : Ce 11 517 4 7 281105444931412 Gc1m4_1_1m4 0 2 :=
  ⟨32, 0x974137589751387038506849874185413851854028519844684487406740384975401758a751a741084418506851875128502844074208502849287018491870, 0, 0x443091040, 0x0, (.X 250 0x28e0c15942014942015162013d620149620145620101620001420059220151220100f2403d124100848000944049120124844100844045320100e0c03820c125044100e4000114003824014424012034814520c14021810c21811994010dc6c14021c10c21c10402811992412075812441c12041c11992014125810d258158f44138f44120f4411cf4410124000120c041c4810dc48119a4010544814144810d448100240008340170340120428108738109244150728148728101320020f4c151b1c13db1c149b1c101c0c00c27015166c13d66c14966c12841411841410194006574016585c16482413c82413882411c82411882411082413d14c11d34415135814135810d35811d64c10150400175430185c001a40001824000968001620000a2000092000081c00081800081000144c00134000130c00144800014800124000120c000874000f14000244001344001244000a1c000e1c000a10000910000810000710000a6c00076c000d74300d14000a14000e14000814000510000f4c000f44000f1400161c001618001b28301b1c301b1030166c001918001244000d14000c14001f30201f6400165000196000163c000028000f7800164c00144c000f4c000038000f38000a38001924001824000f24000e24000270001920001620001420000f20000a20000e2000092000161c000f1c00021c000a1c00131c000e1c00091c00081c001968000968000874001918001618000218000e18000918000818000718001a18000004001504001404000f0400090400080400166c000f6c000a6c001c6c00076c000048001648001448000248000a48001c48000748000148001b48001644000f44000244001344000e44000844000744000144001244001940001640001440001840001340000940000840001a4000014000124000114000195c00185c00105c00160c00150c00140c00020c00130c00080c00010c00120c00110c00100c000f14000e14000814000614000d14000c1400052c000a100009100008100007100006100005100 16 7 14 (.X 32 0x18e04100e04000804000114038a04120a04114a04100a0402870413870412091810160c05870c11870c11872010503810091801872410091c00081c00070400070c001640000e4002501c12101c10501c10d01c1587401387401187401007400 1 6 3 (.L 7 0x60c00d51810151800060c05411810c1181006040 3 6) (.L 14 0x160c05860c10161805901810d01810081800064000060c00061402011814011810c1181141181006040 3 22)) (.L 93 0x904024f0410090403ce04124e04100e24025138105138100e44000f0404413813ce04100e0400403813c504138504100114004014100038000014038800114800100020038a00120a00100a20001228121228121428101428000a4805012814812810014800014400012015012013c804128804138804148804144804114804100a04000804028704120704104328120744128750120750129b04129b5010546c15032010432014832014432012880c10146c00016c05036c10436c10080c02070c16c70c10081c02121c10521c10d21c12874812160c10141c00070400074800074400160c000a0c001b0c05031c10431c14831c14431c15870c12870c16c70c10070c05101c10501c14901c14501c10d01c1007400 1 9)), by decide +kernel⟩

lemma c1m4_1_1m4_1_3 : Ce 9 1 2 5 280959380383026 Gc1m4_1_1m4 1 8 :=
  ⟨27, 0x62416308538852046244631052316297520063045206320652065317531532015387521652146290522853185218624832176247321, 0, 0x443091040, 0x0, (.X 154 0x1438039050101230048e30100e30030d38101050041650124404100110010504100d38039034101034035540101054040b5410011401400410834c10402010532010121004821010c21010d31c13535015535010402410091410841810152c02c75413d11815163c144f3810072c02cd1c101650050b5810091014c91011061410120000014810073001cd30134b40118b4015902c14c82413ce0410834811d534118d5412cd5414810c10472014c72013081c11081c10070400070c00074c00075400155000142c00144c000d1c000d54000d50001750000138000d30001310000914000910000830000810001118001018000d1800065400062c00120c00125c201238001038000530300614000610001034000910200920000d1c00081c001118001a18001018000d1800113c00194430193c00063c001204000804000704000f04001058000f58000d5400075400065400185000175000102c000d2c00062c00162c00152c00142c00091400061400120c00020c00070c00010c000200000900000800000100000d4c00084c00074c00014c00154c00144c00034c001238001138001038000f38000138000d30000830000030000b280002100009100008100007100006100005100000100 20 6 17 (.X 2 0x4d4181006500 7 18 15 (.L 18 0x3003120014830010030000050c10050c00030001440c10040c10031000c71010123000070c00071003074810d21c11121c10121c0 12 0) (.L 38 0x654055018101018000654041418155418101550018b50154b50101050040d50118d5012cd50100d5000142c03465012c65010065005131810064c01844c10131004c31010031001090c10c11014c11010090c00c12410090400011002480411080410080400522010122002074810121c0 21 6)) (.L 42 0x120004860010120000010004830010430010060001930010530010d30010064c00004c01824c10024c10024c00030004c30810020c10020c00c60810021810021800060c00921810d218148e1810121804811810c118119138100604001138048e18104e18144638104f18138f1810063c00063803d4181394181006500 0 18)), by decide +kernel⟩

lemma c1m4_1_1m4_1_1 : Ce 10 257 2 5 281028099859762 Gc1m4_1_1m4 1 8 :=
  ⟨27, 0x163046246320852115380630952195316520462963217520452016294631532005220624652165318531752175318624832176247321, 0, 0x443091040, 0x0, (.X 171 0xf1801843c100f1003d21010121001074814082c11c82c13082c120d2c140d2c10082c000d2c02102c13502c10102c040c2c10121c048e1c140d3812ce34100e3402ce40135038101038000e1c040c3811cc3810060401800413814012c14013100410401412d41410c25c10011000481012d72010051810d020105020101004004040100e3001cb38130b38118b38100c2c02d13012d45c13c10c10112c02c744144c1c12073011873012c73010d12010512014055c10cd40104d4012103411852014081410110c00110400100c00103400100400113000103000111c00073000081800071800061400081000071000061000131830131030132800175000142c00171400141400142800132800055c200550200814000f0c00103000152800120400085c00084400084000174000004000175000123c001238001708001008001a54301a6000196000080c00110c00100c000f0c000e0c00020c000834001034000e3400033400081c00111c000e1c00031c000830001130001030000330000730000818001718000e18000218000718000c1800081400171400001400101400141400061400082c00172c00142c000e2c00032c000d2c00072c000c2c00062c00052c000b58001528001428001328000804001204000004001104001004000f04000e04000304000d04000c04000b04000a240008100007100006100005100 18 8 16 (.L 57 0xe1c03831c100e0c00031c03860c11c60c100e18038c1810cc18100c1803901813101810101800031804021810c218100218018b0810022c01970812d70810172c00905c12d05c10174004035c10100c00033005cb0c140b0c11cb0c130b0c118b0c10832c10170c00032c05c50c12c50c14012c10c12c13012c10052c05c54011854010d01412d01410101400031404011410c114100504000b0401480412c8041008040052201008480 7 14) (.L 28 0x510010f14100f1401463c13c31810031801970c10170c05c80c11880c10080c000f1000cf2011083c13c11810c11813c11413c11010083c00060400050403c1201188041148041108041008040052201008480 4 5)), by decide +kernel⟩

lemma c1m4_1_1m4_1_2 : Ce 10 129 2 5 281028099859762 Gc1m4_1_1m4 1 9 :=
  ⟨30, 0x753173218520062446314629752116298521652115386321952175204624862976245320653195316520452063201630052206309624932186248321, 0, 0x443091040, 0x0, (.X 223 0x5d104155104139104100144044a04155134101134044a34120c4814963016543014943015943012d430100b2002d220100c58000c50001220059230151230120c48100c48001920049930120c64100a34028034100a04028004120164130148120148165204104038134038105c5c10c244105250135250104054134054101204001234004048134048138934131550101528101c04004070100c64031864100034000134138f2414584813873c10564810d64813564810912813155c16575414975416545c14945c131154144528100c60030b60145460159850105850135850130b6415cb64154b64128b64150b6416192c14992c12cc20128c2010185800180400183400125800120400120c00123400196000194800192c00182c001b0c000b74001528000b28000a38000c4400106c201024000d24000a7430052800054400051000175400092000122c000738000610300718000528000544001744001544001250001754201744201750001550001150000e50000c20000920000c64001960001948001848000c5c00195c00125c001c5c000c5800185800125800073c000c54001954001254001754000c2c00192c00182c00122c00172c00152c000b74000528000c28001928001528000b28000c04001904001804001204001604001b04000544000c44001844001244001744001544000a44000738000f38001538000a38001138001200001c00001500000100000e00000c0c00190c00120c00160c001b0c000b0c00010c000c34001834001234001634001034000134000334000568000c50001950001850001250001750001650001550000b50000150001150000e50000d50000c4c000b4c001208000a08001108000308001024000f24000e24000d24000c20000b20000a200001200003200009200007180005100 1 21 28 (.L 82 0xb2002c320100b0c00032002ca0c120a0c100a2000d92812192810192806522812122812d30c10034c00c24c101228000a0c04822810c228100a08001308028c0814cc08100c08031108129108100c4402914813124410924410124404834410190c00120c008330164c0c148c0c12cc0c128c0c144c0c14cc0c100c0c00110c03150c14550c10c14414813010c130144c04100c04031504148d3010cd30131564131704100c5c03125c10525c100c3403153410125c000c5405d54812954814554813125410525410d25413525410195400125400150c00153400170400014406415414815410c15413415415d5041455041015040 8 11) (.X 19 0x38a0c100a0c02910c10110c02950c14550c13953410c12813415010150c001534000a0400015000c1541341541295041395041515041015040 14 1 26 (.L 7 0x1b0c06ce0c101b38000e0c06c13810c1381001380 3 27) (.L 7 0xd50034e50100e34000e500341381501381001380 20 13))), by decide +kernel⟩

lemma c1m4_1_1m4_1_0 : Ce 11 641 2 5 281096819336498 Gc1m4_1_1m4 1 9 :=
  ⟨31, 0xa62905227521a521852075206520852116294320652146317531a53163215320953146291538653106301630862976244520632046249624932186248321, 0, 0x443091040, 0x0, (.X 230 0x5163c14163c10163c05903c14d43c14143c15943c12d43c10143c050d3c100f3403d53413565410165400153405905413505413c65814161810161800062c05901812d01810013803800414d00410105400101800103c05474011874013c74010405011c05010402011c02010014000101c00404011c04010405c11c05c13db5c101738140f54134f5410505011d05010d05015d44010564011d64010d640108d50104d50158d5011cd5013cd50100d5010cd5010070000011c10836812041c12181c10903410103412051010131804cf18144f18140f18138f18130f1812cf1810105400103c05534013d34010133c03cd4c100f3403cb34150b4c144b4c13cb4c138b4c130b4c14132c13532c10014000105800101c00100c00013400163400153400073400033400134000133400132c000d2c001b3c00122c001738000838000e2c00113800112c001a0c00071000103400102c001b7400114830113830117400196820196000061000076000066000175000176c00144c001708001408001344001404001304001740001440001340000240000140001458000158001058001e74001b74001174000168001720001420000220001d2800135400165400141c00191c00011c00101c00161c00151c001118001618000718001c5c201c6c20147000173c00143c001b3c00133c00113c00013c00163c00153c00073c00063c00170000140000010000100000080000140c00130c00020c00010c00100c00160c001a0c00070c00060c000f0c001960000860000760000660001738001338000238001138000838000638000f38001434001334000234000134001034001634001534000734000034000334001330001130000630000f30000e3000142c00132c00122c00112c00102c00062c000f2c00032c000e2c000d2c000c2c0008140009283009140008100007100006100005100 1 23 27 (.L 72 0x63801833813930c14d10c14cc0c14c33010133004c63010c63010134400063004c64410c64413911813111810111804c344118344119038138b4010060c00102c044b0c118b0c138b0c130b0c14032c10110c00033000032c001338044e0c130e0c12ce0c14c33810103800033804023810c23810023803830810020c00900c12d00c10130c00100c04cf0c144f0c140f0c138f0c130f0c12cf0c100f0c03d70c14c13c14013c10c13c10013c03d70410173c00505c13d05c10d05c13974013d40410174000170c00140404015c10c15c1517041017040 14 6) (.X 20 0x26806830810020c00970c13970c12171c10146806815011c15010c13810171c00170c00140400013801c15c10c15c1517041217041397041017040 8 20 33 (.L 19 0x33800c23810023803880810022000033800832013880c10080c009a2010da20101a2000080c06812010c1201001200054201694201014200 14 3) (.L 15 0x33800c23810023803880810022000033800832013880c10080c00c72010081c00942011d42010d4201014200 14 3))), by decide +kernel⟩

lemma c1m4_1_1m4_f0 : Ce 9 129 2 5 280959380383026 Gc1m4_1_1m4 2 0 :=
  ⟨56, 0x13210650432086318320053846518629163183211630763175218538162906290321863006310523462963214631763016240624462405208520152045381538532085317624852175314520732073210522152163200630752016506520052176516521065165311651865086247650, 2, 0x2e928ba36441b91550, 0x10008701, (.X 777 0x44b4c100b4c02c94c10094c04c4241018880d578816178810042402521010044801214810225c00214808a15c14978410178408635c101984084464100464011d641706a4150cd81a55741a15741006b00193b01893b01768a419e8a41168a41968a41a2f0c156f0c192f0c1a5bcc1a1bcc1d8d60175590164f4c1a4b441a0b44120b4411cb4416561011126415926414d2641a5ba815651414234c18a34c19634c18234c14c60c145b3810235c03c48c16048c15c48c101a3403586819a1101821101cc48413c48416048415c48413048415048414483816083815c83816583c1d8f601d89341a49341a093413893419093411c93416892816092810056c0a646c11646c145b901cdb901a55241a15241915241815241d89541c0954144b6c1844181986101806101494181a46501106501c465018865018465010234c0423181a231810631819a3181563181ba31819231818231817c68c14c68c1657601d8974128974169d241c1d241a552c18c44c18444c1a298c10698c15698c19298c126d7c156d7c1d8c3c144c3c134c3c170f301b8f301755041355041181541cc1541a815411415416c15410c15418c15416e4941564941165901429381a29bc1569bc145b20161b20135b2015db2018c4c41a682013de7c16545816987416dd60139d60125d60121d601035880d618814228416628419a28418228411a4041aa40411640410e40418e4041964041d8cc817323015f23011943c11543c10d43c1ad43c1b943c110f50130f50158f5013ccb412ad30126d30156d30101d10001d6003d7741117741c9774161774131d5c11a2a41722a41422a41a298813a98819298814228c19a28c1ba28c18228c130fc8131d4813894812094817525c16d25c13925c12125c11974817174813d74811174816974810d74816174813574813174815974815174814d74811218c1c618c124db4154db417cd74160d74130d741c0d741a5d341a1d3416dd34139d34105d34121d34155d34191d341764a01464a01ce4a016e4a01364a012e4a01264a0101d6c00116c00336c001b34001b5c001b48001d90001190003390002890002790001b90000490000190000d90000b900009900008900021900015900024480005940001940025540025900028bc0025bc0015bc002f9000298c00288c00038c002304002398002394002354002390002380002988002888002298002294002f943022bc0022900022800010840031840023840022840021bc00218000268400331000271000048c000484000690002990002890000590000490000390002390002290001790002690002590002190002f90000430000c84000c5400064c00044c00034c00065800045800035800164c00114c00296c00286c001b38001b20001b9000292c00282c001b2c000b20000b1c00195000175000144800113c001c3c000f9c000f14000f10000fc8000fc4000f0c000fb4000f60000f5c000f3000164c300f58000f84000fd0000f4c000f48001d44001da4001da0001d6c001d38001d04001d20001d54002924002824001b24000e24000b6c200b24000920000954002950000f50001a50000fac002b50000f30002730002c30000cc0000cd0002d30001d48001b48000e480009480008480006c0002b502006ac000650000f34001f34002d30302d34001834002388002284001748000d30000dc0000dd00009480017500003bc0021bc001790001dd8001d440006700036a80006a4001da40011a40033a4002aa40006400006a0001da00011a00033a00029a000063c001c3c00299c00289c000614002914002814001d6c00366c00116c00336c002a6c00296c00286c000610003310002910002810000f1000271000051000067c001d7c000f7c001d38003638001138002938001b380036c80011c8001cc8000fc80005c80004c80006c40029c4000fc40004c4001c68001d64000f6400046400060c00290c00280c00040c00068c00298c00108c00288c00058c00048c001f8c00318c00038c0006080005080004080003080033b4001fb4000604001d04003304002a04002904002804000504001b04000304002304000204000660003660000f60000460001a60001960002d60001d34003634001134003334002934002834002734001b34003534001f34000e34002d34000134001834000688001c88002a880029880010880028880031880019880003880023880011dc0033dc0027dc000ddc00065c001d5c00115c00335c001c5c000f5c00275c001b5c00045c00355c000e5c00325c001a5c00195c00035c00185c000d5c00375c000698002a98001b98000498002398000198002298001d30003630001130003330001c30000f30002730000430001f30003230002d30002c30000d30001730000658000f58000458003258001958000358001858000d58001758000c580006c0001dc0000fc0001fc0000dc0000cc000112c00292c00282c001b2c001d28003628001b28000e28001a28002d28001828000c28002a940029940010940028940005940023940001940022940006ac0010ac0018ac001d24003624002924002824001b24001f24000e24002d24000d24000c24003024000b24000a24001d20003620001120002920002820002720001b20000e20000d20001720000b20000a20000920000684003384002984001084002884000f84000484003584003184002384001884002284001784002684000c84000fd0000dd0000cd0000654001d54001154003354002a54002954002854000554001b54000354002354000154000d54001754000b54002554000954000650000f50000550000450003250003150001a50001950000350002250001750001650003050002b500021500029bc0028bc0003bc0022bc0025bc0021bc0015bc0006b8002ab80023b80022b80026b80025b80014b800064c00114c00104c000f4c00044c00194c00034c002d4c002c4c00184c000d4c00174c000c4c00164c002b4c00214c002a90002990002890002790001b90000190002690002590000890001590000680001080000480001980002380002280002180001580000f78001f78000648001d48001c48000f48001b48000448000e48001a48001948000348001848000d48001748000c4800164800094800084800154800144800134800111c00101c000f1c000e1c000d1c000c1c000b1c000a1c00091c00081c0006000005000004000003000002000001000 36 22 35 (.L 36 0x2148048f84100f8408643c13d38410214c08644c10219003d79018579014d790100f4800179004a43c15cf90100f9003d49019125010144805d29015244810244803c49015c49015049014c49014849010049000149000139003d69011169015d69015169014d6901016900 18 33) (.X 14 0x165c8100f6c03d66c102a3c03d6a810329403d6941c96941016940aa45816e45819645813d6901016900 40 6 25 (.X 9 0x5680c19280c1568181928181706a010c6a01ac6a01506a01006a00 3 15 15 (.X 162 0xb4c0c135d0c135d141b94981b946c1b94a81b94041a815016c1501981501a813c16c13c10252402529410e45c101d14000530074f141c8f14134f14130f14150fa81164c8150f6c102548048f94102a3c000f14000f6c000f94000c900aa43c11643c16e43c19643c130f9011a44810e448196448102ab80001b80aa4b816e4b81064b8102a50000f90003290001790002e900024480aa45013d4901c949015d4901b949014949016541015d410100f0400693c19293c1654841025b800254803d4941b9494149494101b5000149003d4141c94141c141416c55019055010055000255001685019685011313c13d4c410285000045000315000015000215003d4a41aa9501a295011695016e9501129501c6950106950196950186950192950102950050fa411693c19693c160f1015cf1018e23c196f3c13d4bc150fc41026500014bc03d4881aa2501a62501c625019a2501962501be25010293c000fc40022500a623c1c623c150f88100f88000fbc08a13c1be13c150f84100f840a633c1c633c18a33c18633c174f8c160f8c130f8c1bc350174f18130f18148f181a463c11063c1c463c18c63c18863c18463c10063c000f8c001d0c00033000035001833c1a433c18c33c18833c1bc33c174f0c1b4f0c134f0c15cf0c130f0c150f0c148f0c100f0c0 35 31 7 (.L 151 0xf0400763c10363c00360400365003ead8106ad8152ad81a95d81055d81036540d8f541036a80d83a810360c0d9b0c102a0c0d86a810c6a810060c0006100004c4001bc40c446c1006a800366c001b10001bc4001b0c0a9b181d866c11066c1c466c10c66c10066c001bc4001b0c018f6c1c4f6c10cf6c13c16c101b1001266c10049806ea98112a98100f5403ea54102a98002a540981a81541a816ea041006a8002a10002a0c002a04018fa8110fa810cfa8104fa813c1a81501a81565a810066c001b0c01a86c1da86c10e86c10286c002a940a256c1a9b94101b9809ae6c101b9406c194100f040001940001500026b80aae0413ee04196e04152e041a81b816c1b81981b81001b8000000401054042b54102b540ad35410360c0d890c12550c102b540ac65414c6541006d80006540d891815491810105404255414e5541025540549941036a00025240d89a011a82410e82419682410035400282405490c1a0324156d4c102d4c04c3b41003b40b4d0c10032402520c100334000348035d0c125d0c155d0c149d0c100624025218100648025d18155d18149d18101d0c01a97410e974101da40a6374100674075f18125f1810067c001d8c01a37c175f8c101f8c0 1 15) (.L 147 0x138004d98014d86410196006606016238016178010198006448016048015c48014c48010194c06614c18214c10214c00048000238000188000178008604c11138018d38016138015d38010188006098010098000138005d08012508014d08010105c00102400104c00108005d54012554014d54018154010105400154c04255414e554102554054f9410175405435c10e45c15f290100f5409453c15453c1905c81010540000005001b80b8f04125d60160f74101d3c000f04074d3c104d3c100f3403c534100134004234100234034c08108034104034100d00034c00100200000100000534000230000008200c00034c141085301005301374141005540570141005c00146c01546c0100354000390054c0c190c0c1083301003301005d0014cd0100dd0000cd0000f140005c800035c002cd02006b00006c00006d0000530000330000c540b0c181c0c181d0c1811463010c63010863015463010063010063000053000033001843011443010c430108430100430100430000c90012330156330192330103054054fc0136d3c1005c0000fb4000fc0000f540b5f3c1c1f3c155f3c100f7c001f5400233003e37c15637c131f8c101f8c0 32 19)) (.L 395 0x1784084e5c100e5c000e8405d83818583810188403926018526013885c18485c10184800172008486014886015d82015cf38120f38148f38100f3803a93c13c4a41a76101a4a3c138a3c13dd2812b674111dd8101dd80018200758d8123660103660060ed8100e60060a381db274101dc80751c81011c80c9b441036c8001bc80d8ac816cac8101134000d5c00355c0035880d4d88100d88035688102258035888159888101888060a8813d13810322803c4281c842810113804473810116c04696c16c9a41a4f24100d88034e88100f38000e34000e88000e8403d03813503818903818503810103400103800103403874013474010111c00101c000e1c000d1c04691c14291c13a91c13691c1036100036380036600129d813a9d81629d81036a400291c000428000e280018280022280d8aa411caa413e92816e92811292813a92816292818a928100f2802883c12483c14883c102960002928000a200448a416c8a41608a41348a41288a41248a414692013e92013692012a9201029200008840a4f20184f201a534410294c0593341a4d4c14684c13684c1a4f3414cfa014683c13683c1029100a6710100f2002273c1a4f9c110f9c100f9c09e43c10293c0a513c1a113c19113c10279000379c301cdc00299c0de7701a5c9c1df3701011a40011a00011900a5c441a1c44191c441dd17010113c00114c001170001c9c002934002834001a70301a34044d701ccd7019cd701dcd701a5c341a1c34169c34101170003370001c9c001c340457701cd77019d7701357701dd770101c5c05dd70101d70075270101c48049b70171a48101a48048968101a24024a68101c6c06d570101c54001c900568701928701a2970156970192970101a28069428100a5002a95014481c12288412281c13cc9c10292800000440362000088400081c0d8c2013cc20184c2011cc2017681019e81016e8c8188658158f1814063c10063c00065803cc18158c1811ab3c142b3c100fac03ccac101170003370001ca4001ca0001c9c001c6c001c90074c70144c701ccc701a4c701a0c7019cc7016cc70134c70190c701029500a4c50128c50101c5c001c54001c480036a00028100028c800288400284c00281c000630003330001c30002730000cac000c20000c500d8ca0110ca01c8ca0184ca014cca011cca011a8301ce83017283019e8301ae830122830152830184c5c15d23c13cc48184c481029300028300a43301a033010283c0a153c19153c1755c81455c81a15c816d5c8173254100630002830000330001730000c480032540195301cd5301a153010d53015d53014953013cc541c8c54100c54030f54100f2002093c110f74174d3c15cd3c124d3c154d3c148d3c158f3414cf3413cc74101d30001b30000c2007493016c93012093015493013cc24100c24030f2410113000111c030f4414cf4411cf44130f4813366c1036a000366c0a24d816e4d8101d3c00113c000f34000f24000f54000f48003690000c9007643c14643c13643c12643c15643c14a43c1d8f90130f9014644c13644c10139003645814d69010294c00284c0013900a434c1a034c19034c10169009035810293c00283c000f54000f900a433c1a033c15433c19033c130f0c158f0c14cf0c100f0c0 33 23)) (.L 133 0x29280000044036a00d94a01028500a0550100550016450101490050f90100f9003cc90100c9009333019153c1036a00a01d81033300d8c041cc1301001300cd53010553013cc54100c54030f54155d30101d30030f74174d3c154d3c101d3c000f34000f5400360407413c13413c15413c1d8f04130f04100f0400013003ee04132e041001b800000040292802ada4142b54156dac102dac0ad3b41029b4002d4c0a46b414c6b41006b40b58181b584c14eb601b58ac100f040001b803c6041b8604100c90032c901006b40b73181029b401a9cc1b73a41033a40a62cc10338808a1cc102928029ba415061411a314101054055b4010106c0018ac002b54042b6c161bac155bac101bac0ad36c10338401a3cc1a63cc18a3cc1863cc10338c00058c0cdb8c115b8c10066000296c001b8c001b4c061b181a466c14066c18c66c1ac66c14c66c102c9003c6901b0690150690102c900b22901ce8881928881ce88c11688c16e88c1006cc00066c00288c0028880ce81811681816e81810681819281818c6a01886a01506a01006a00 10 41))), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_1_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : j = i + 3) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_1_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_1_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1_1m4_0_3 H0 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1_1m4_0_1 H0 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1_1m4_0_2 H0 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1m4_1_1m4.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j, j + 1, k, k + 1] (k + 1) c1m4_1_1m4_1_3 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1_1m4_1_1 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1_1m4_1_2 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1_1m4_1_0 H1 o o'
  have H2 := snoc H1 R1
  exact gf e [0, i - 1, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1_1m4_f0 H2 rfl
def Gc1m4_1_1 : List ℕ := [92388286649120]

lemma c1m4_1_1_0_3 : Ce 8 0 2 5 281440416720178 Gc1m4_1_1 0 1 :=
  ⟨28, 0x1631632175380631753176297521052253204520462476240523752005380630652015386320163065216531463146291629165006290650, 0, 0x30308c040, 0x0, (.X 185 0x20c0c100330030d0c100d6c034a6c10143805063810063802d01813901814091812c918101018000624040b18124b18100b1801832c100d0c00032803420c12820c10cb2410403010c22012c93010032c00c22c109128108834101b28029a6c10026c00836c101a28069328101a4c04c568100b1801922c10912410d12410512413482411882412c920135430100c50100a4404492810064801914810131404c41410064401934412934414524c119348108b4410cb44104b4416c304104f38118c2010131004c61011051814c614124b4010d02c10502c10013c000f38001b0400183c001b60301a6c00183c00013c001a14000510000138000f38000c1800061400062400062000061000032c000b38000344000144001718000d50000650000c18000d20001a1400102c000b04000b24000b44000b48001244001344001750000c50000c20001550000830300920001a0c00020c001a6c00036c000d3000034000022c00032c000c2c00102c001718001318000318000c18001018000754000c00000b00000304001b04001004000b04000604000004001a14001314000614001348000b48000648000d28000228001328000d24000224000324000c24001024000b24000624000124000a2400193c00183c00013c000d50001750000c50000650001650001550000244001344000344000b44000144001244000944001038000b38000038000138000f38000d20000220000c20000b20000620000a200009200007100006100005100 8 3 10 (.L 51 0xb3802d438150138100138039404100b5000015000143802c050104050138050100050000038050600138600100600018c00150c00100c18018b30100b30150c2c100c2c02c130100b0400011813060412c604150604100c0400060403080411880410433013060c12c31810431810031801880c10062003082c10cb20118b20104b20100330000b2000012003080c12c3201043201003200 14 11) (.L 28 0x228000224029b08125b0810026c008d6c16c134100d04034c04100c0403490413090416c124101b2800012402896c105b24101b2406c32416c32816c334104334100d0c00032403480c12880c12480c1003200 10 2)), by decide +kernel⟩

lemma c1m4_1_1_0_1 : Ce 9 2 3 6 281444729517635 Gc1m4_1_1 0 1 :=
  ⟨37, 0x2648274084307430174027418641263064305734563006320734764157391630273976317431863157410648063007407630174116318734863007410631864806331739176007390760, 0, 0x3c308f040, 0x0, (.X 336 0x80d0c100334034f0c18a17410172002095c13095c12615c13215c101724001784001e30024c5c184c5c17973015d024130940100940024c40154228101730000c4005c330140330150368100f0c00035400036803c20c15420c16820c13144c10403410c280108f38100f38136124100330001430000c2c00c23015023014c23012c23010924c100248008b4810025000835010022c00832c13616c101944101d8408a474132474186474101730000c4005da30141a3019213013613010022800832815597814597818810c19218818815015e08416e180101a4003574015574016974010193c100268001768009b6815db6818217010176c079c6c15dc6c165c6c16da7015dc68155c68178e5415ce54150e54140e5418840416c40410011017913815d13815113814113811812c10a03c18881013925015525015d344151344141344184c2410493010c93015093013d934145934184d64100d64108c6c15164c10a03415cd8012041c11c42413091016c910102210000110001710000910000810000c10000610001b1000091c00071000012c00072c001650001448001f1c301f2c301f4800122c00164000124000173400178400178000174000011000171000071000226c00016c00096c001e5c001e4c001734000d40000810000130000330001430000c28000268001b68000f64001764001d44001544001444000e44001e64000d24000d64001564000818000930000830000c84000c18000c6c000c6800154c001570001970001c6c001c68001348001240001944001344000f38000e78002290001d9000220400020c00220c00010c000e5c001e5c00035c000f34000234001734000254000e54001e54001d5400175400225000015000035000165000147c000f64000e64001e64001764000d6400156400012400032400172400142400222000092000091c000230000130000330000d30001430000930000830001e4c00174c00164c00154c00144c002284001e84002484001784000d84001984000984000c84002270001e70002470000170001770001570001970002170000f80000280002280001780000d80001580002180001c8000233430238030218c000118000818000718000c1800026c00226c00016c000d6c00096c000c6c00216c001c6c00206c000e48001548001448001f48001348000e44001e44001d44001744001544001944001344000268000368001768001568001468000c68001c68001b6800012c00032c00072c00122c001960000e40000140000340001740000d40001640001540001440000940001340001240001140000f00000200000e00000100000d00000800000c00000228000128000328000c28000628000b280001100009100008100007100006100005100 12 21 32 (.X 38 0x1924065124101910024444165110101110010044101100044e00145524145d24100e0000023810023803950810156c001540009a5410da54151a5416da54141a54101d24024c74100254000154001524001568001d30008c54104c5410cc54150c54124c54168c54140c541755301015300 9 25 0 (.L 58 0x38000d58018215410d45415035410035400155000d054151054101540001d5430227407558810e254152254102254001584089c54185c54101570071b5410156c08a05410e05418605416e054156070102280000380001580001c8000206c08818010c18015418017018016c180101540054140100154054204100204000180008f04180f04100f0400020400018000014003cd04108d04180d04140d04100134004934100d240359241019240 32 3) (.L 17 0x800001720101700000c5c15c430101720000c1002045c10045c13171010171001195c10191005c96411096415d9241019240 0 8)) (.L 84 0x73003151c10073003091c10091c05481c12481c13081c10151c00081c00073005461c12061c13061c101518000718054b1811cb1815462c10152c054a2c10062c02ca18100b2801812812c128100128028204100204008f04100f0400020403cd04108d04100134004934100d24035924101924024c64124c34164d30100d30035130125b34131b34126164132164101930001984025b64131b64185b64100d6c00196c03516c16516c101b44045e6c16e178101e84001e6c000c44084c7816cc78145e30101e3007933017958417956c14556c101528000c4c020c54184c54118c5416cc5412cc54128c5417953016553014d5301455301015300 12 7)), by decide +kernel⟩

lemma c1m4_1_1_0_2 : Ce 9 1 3 6 281444729517635 Gc1m4_1_1 0 2 :=
  ⟨25, 0x734743187342741864106327630174007402740574157347641264816487430563064308631573976312739276017391760, 0, 0x3c308f040, 0x0, (.X 183 0x4963012563015893014893012093011c930101630000c24059230125230100c48048830130e58100e58059238130e48100e48000c20048838130e20100e20020738100e1c03851c100a0c02820c13832013034812120c10c22410c23c10404410120c03824810c248108f2813103c130720100e0800973810892c128c3811cc38144948104d24130d24108d2410cd24120b28128f2414893c10835c10051c01cc14130e1412072412072c154304100d3003073411c83413104410523410923410d23412525810564810d64810150400175400170c001738000e14000e30000c14000c24000c44000c40000c3c000c50000d04000d0c000a3c00113c001350001340000c4000114000103c000d20001648000d4800014800120c001220000b24001224000944000f44300f4030093c00135000134000081c001360001738000e58001754001318000e04000004001604001504000d04000e30001630000130000d0800022c000048001648000d48000148000248000e28000028000c28000b28000e14000c14001624000d24000124000c24000224000b24001224000a2400170c000e0c00160c00150c000d0c00010c000c0c00020c00120c00090c000d20000120000c20000b20001220000a20000920000320000044000c44001244000a44000944001350000c50001340000c40001140000c3c00023c00123c000a3c00093c00113c00103c000e1c000d1c00011c000c1c000b1c000a1c00091c00081c0006100005100 9 23 14 (.L 54 0xe1c03811c100e04038a0411ca04100e2803882810482810011c000a2001ca04120128100128004028100028028c00100030031100129100100c44001244131244101244048144100148000120048c04128c04120c04144c0411cc04100130100130000144030f04144f04100c3c044f4810523c13123c10013c00123c00433c14833c104330148330120330100c0c00033c03090c13c90c10090c00d7241017240 7 14) (.L 24 0x22c00022402c108124108100108008a0410012802910410012c00014400890412c904128904144904100124005524104328101524000a0c05432412890c10090c00d7241017240 11 2)), by decide +kernel⟩

lemma c1m4_1_1_0_0 : Ce 10 5 4 7 281449042315092 Gc1m4_1_1 0 2 :=
  ⟨37, 0x1741084497580742974197513851685138492851687167400849085038507540387087516844375898449740185087408741684928501758854185402844074308512849287018491870, 0, 0x483092040, 0x0, (.X 324 0x3897013890c101d54054d7417533413504c14904c11d04c101d34001340075334140d4c101974000d4c07536413594c16474c15474c13474c14874c14074c12d31c10194c00131c06524c13524c14124c11d24c10134800122c04da4812da48101268048d68174364101970001c2406427012427010090c02420c100d6807433414c334168334164d0c10d41c10d44817021810c218100d70000d0c07023410c23417022810c22813563810d01c118b7010140c00c25011c50414936810403811d804100270008370134a1810503417103410d03410026c00836c14d738118c2c13475814d56412956411d56410c82c14d72816512410d04816472815472813472810124404474812874810521c11521c16121c15121c14d21c10d21c15537412537416c19010101c01cf4010134804d548108a24155948104f34170f3410cf3411cd3c14532c16932c14dd2c169d2c14901410453c17053c10c53c100d68008d6415593416993414856011c560165544149544150d4811887010dc2010011400056000054800054000053c00050c00051c00016c000510000b70000b0c001e6c301e10301e20001c2000080c001d2c001d20001d68000e4c001d4c00135c00132c00132800131c00011400056000057000050c00051000137c00135c00013c00053c001c3c000f0c001f84001784000134000d70000d40000d3c000d0c00014800184800124000126800120c002180001934001948001908000c80000c18000d1c00218000111c000a1c000f1c000718001904001d04000114000160000560000e58001954001d54000154000e34001934000134001634001534001434000e4c00194c001d4c00014c00154c00157c00137c001948000148001848001548001448000d48000190000e00000100000d00001908001408000d08002408000e5c00135c001d2c00132c000c2c001f8400178400218c000588001944001544001344000e28001928001528000d28001328001228000228001728001970000170000570000d70001370000b70001e70000140000540000d40001340001240001c4000013c000d3c001c3c00103c000c80002180000e24001924001d24001524001324001f24000024001124000a24001d20000b20001e20001c2000016c001968001d68001368001268000b6800190c001d0c00010c00050c000d0c00130c00120c00020c000b0c001c0c00100c000f0c00080c001b0c001a0c000e1c00191c00011c00181c00163830165c30162830161c00151c00141c000d1c00131c00121c00111c000a1c00101c000f1c00031c000e18000d18000c18000218000b18000a180009180008180007180005100 6 1 7 (.X 13 0x4d18170d1810cd18100d18034318105c18135c1810dc18101c1800031807011810c1181001180 6 10 16 (.L 32 0x111c01cb44100b4404522c10122c04832c100b0c02d30c10130c04ca0c14d20c12920c10132804cd2810cd28100d2800120c034328148a0c100a0c04c70c12c70c12870c100b1c00031c02c61c10c61c10071801ca18100d28001228000a180 7 17) (.L 92 0x154055d04101d04000154074904154904174d54104d54101d24075924105924101534001924054934164d24174d24100124000d24004024134024155f04125f0410017c00407c101f0000002407d30012530010130004ce00124e00100e4c04cd38100d38100e3403413810190400013403930416530415530413530417d30412530410014c100e0400014c038a0414ca0410433810434c13434c13930c105c3813870410011c00431c14ca64165c4c105c4c135c4c13937010130c04ca0c100e70001370038a7014ca70101328038a34124a34104d2814cd28170d2810cd28101928000128000d28000e0c00031c064328104328134328138a0c11ca0c100128000a70000a0c00462817062810c628100a180 21 1)) (.L 29 0x31800db18101b1806e418102418018a9010246c09026c10240809010816c108102428090128100108000128008904128904100124024e04100e0400031803860410860412860412460419011816c11810c1181001180 6 3)), by decide +kernel⟩

lemma c1m4_1_1_f0 : Ce 8 1 2 5 281440416720178 Gc1m4_1_1 1 0 :=
  ⟨29, 0x16301650062406504624063115211631752065206321062905386320452046315320153806304629762475310522652175211629653105237538, 1, 0x3036cc459, 0x1000, (.X 296 0x141801875010075005131c100b4802cc4810074c03424c11c24c100c48048d30100d30000d4c030e3414ce34100e3400130803423814ce08100e0803980812d458159360158e3016532010c84c13861c138608159338130e4c139c2813901816d82c15982c15182c14d82c10182c00583c14583c10d83c12cf6014486010c86013d820129820101808018c60108c6015983014d830130e60121214108a3c160f28138f28130f2814cf28138b7010d44c15c15010c15010c51016136c100c2403022411822411090812122410522411c94812434415d10c10091c02421c14023413023412c23412823411c23411823411423411441811c610164610108610138b40160c2c138c2c108d2413062813ca18164a1811c52411052412091412412011412016080414c80410c850160f70138f7015834812034810434811520c100f04001804000e04000d0400080400140400130400010800170400092000090400094400090c00155c30154800084800120400120c000d24000d48000f08000d08000a08000908001704000d04000c0400090400050400120400010c000108000714000708000c1000040c00165000140400140c001018000d18000c18000b1800071800061000060800164c00084c00144c00130c000d28000a20000a70000a18000a08001018000b18000f2c000f28001c28300f70000f1800182000185000184400180c000e18000e4c000c18000c04000c10000a18000718000614000610000510000f6000186c001858001b58001038000f38001838001638001034001030000f30001830001630000e30000d3000102c000f2c001b2c000e2c000d2c000c2c000f28001828000e28000d28000c28000d24000f2000182000092000101c000e1c000d1c000c1c000b1c001850001650000850000f70001870001b70000e70000b70000a70001018000e18000d18000c18000b18000a18000718000f4c00184c001b4c00164c000e4c000c4c000a4c00084c00144c000d14000914000814000714000d48001548000948000848000548001704000804001404000c10000910000710000610000510000668000f44001844001744000944000844000a64001364000f0c00180c00170c00160c000e0c00150c00090c00080c00140c00130c00050c00120c00010c00110c001008000f08000e08000d08000c08000b08000a080009080008080007080006080005080004080003080001000 2 20 12 (.X 31 0x1348048d4c14c13411c250100d04034204118204150108100108005408101408050808124260114260160f08120f08100d4c000f0800180800080803424c13d30816130812130810095000130802425012140814d4081054081014080 6 9 11 (.X 51 0x1c48071b4810040c01060c14836c171b0c134a30101b0c00000041063c14cf18101164064644101810010660100644060818144818101164044864134a38118a4c118a20164a20100e28000c28000a20000a4c03812813012812012814c128100f1800181800081800064c000a0403c11816011812011814c11812860410081800060400064400060c02091810491814491810c9181009180 18 24 12 (.L 23 0xb4802d64810162c00164802dc58149c58101670001c48058370148370101670001c0c05987010d87010185800187000180c000b4805926017126010d26012d8481018480 18 11) (.L 49 0xd2c03562c100d2c058e2c134e2c101634034c5812cc58101630000e2c030b5813962c10162c02db58101634035258101648001b58001b2c05836c12c36c101b0c06d30c12d30c10130c02c60c14c60c10060c018f0c101648059348101348058c4814cc48100c48048930100f0c00c43c100f1003cc10100c10031810101810000c240109601318241018240252601018480 11 13)) (.L 70 0x1b1001036c101b0c000000401164044864100864064620120f18100f1803d11812111810064400116401844416444410044404571010171005d41010141001075010075001c950100950050824101b0c06d80c10180c06050c10074802431c14831c12470c11470c10092002062410074801c64810081802431812031814831814431810070c05c31015031014431011c40c11840c10040c04431811060c10060c00d218100648048d1810181403451812451814851810c518160614100d1800061403491811491814891810c9181009180 4 27)) (.L 100 0xe18038d18100d18018134139034105034101034034e40104e40134140134b04100d2c034e2c104e2c101038000e2c000e1804013813413812c138118138138704100e1c04073412c734118734138d1c104d1c100d1c03811c13411c100d04040c04134c0412cc0411cc04118c04100e0404020413820413020412c20411c204118204101004000c04000b0400070400010804060413060412c60411c604108604138318100e0c03820c11820c10430810060400030800431810860c10060c01840c10040c00c810100810010520100814021414100810021410100b0400542c10100400544010060400060c04065012c65011065010541810d418101050000b5004075012c75011475011075010075000141800141404025012c25011c2501182501142501102501014080 6 14)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_1_1 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : j = i + 3) (hc : n = j + 4) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_1_1.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_1_1.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, j, j + 1, j + 2] (j + 2) c1m4_1_1_0_3 H0 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1, j + 2] (j + 2) c1m4_1_1_0_1 H0 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, j, j + 1, j + 2] (j + 2) c1m4_1_1_0_2 H0 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1, j + 2] (j + 2) c1m4_1_1_0_0 H0 o o'
  have H1 := snoc H0 R0
  exact gf e [0, i - 1, i, i + 1, i + 2, j, j + 1, j + 2] (j + 2) c1m4_1_1_f0 H1 rfl
def Gc1m4_0_0 : List ℕ := [92401154773776]

lemma c1m4_0_0_0_3 : Ce 6 0 2 4 281474961003570 Gc1m4_0_0 0 1 :=
  ⟨19, 0x423052404381529052954215321153154315320542054301438042243201421153004210530, 0, 0x38308e040, 0x0, (.X 95 0x2c100148800100138128f48114f4813d22413922410094814890810833c100800000120104e2c100f1400121403cd14130d14148d1412cd14100948048424138f2c148f30100e2c00122c000f30000c48000c2c000a30000a2c000a14000914001014000014000510000f34000d48000d14000d2c000d30000f48000e48000d48000c48000d2c00122c001210000920000940000a3c00093c00033c000938000838000f3800090800030800100800091c000f34000918000218000a30000f30000d30000a48000948000848000f48000e48000748000900000800001000000200000804000e04001204000004000a14001114001014000d14000014000a2c000f2c000e2c000d2c000c2c000a100009100008100007100006100005100 2 9 6 (.X 19 0x4820014022410022414890813c50012c500124014100540100c1400052c030a1412ca14100a140010140000140010080002000002003009080 11 18 23 (.L 39 0x920000918000818024e18120e18100e18018238100e08009038101038040038100838000e00020938140938108938118938100938100938038b2410092c02cf2410093c03cc24100930030524125240100914025214125230101048040048114048101200030b48100b48114b4812522c10122c0 8 9) (.L 36 0x1210010a48100a48001210028548110548101214014048101200048e00100e00000238139208100248100e08000248038f08148f08138f00148f00108938100938100f08000f0000893c10093c10093c00093803cb24138b2410092c02522c100920000848000e4800122c0 4 18)) (.L 5 0x84800074800092000091c0009080 18 8)), by decide +kernel⟩

lemma c1m4_0_0_0_1 : Ce 7 2 3 5 281474962056515 Gc1m4_0_0 0 1 :=
  ⟨23, 0x6412640053265400548163465416531164164312641643005330639163965302639543025481531164005310640, 0, 0x443091040, 0x0, (.X 129 0x5001c120244118a2c104048100728144d18144f3412ca2010012413890410062015062013881810881810481810832010001c00141c00011c15011c10120400544814940011940014405012c05010805010405010472c100b1c100a50001418028f50118f5010492010105000125000002800005000000800120800002c00112c001500301508300b54000b08000b1c000b28001028000a24000a20000a1c000a04001628000938000c58300c38300d30000d18001034000b20000b18000b04001408000a20000f18000a1800070400004400002c00112c000b28001628001028000048000050001150000b50001050001250000b54000b14001014000a1400141400113c000a3c00143c000a24000a4c00054c00093800090c000e0c000008001108000b08001208000308000b20000a20000920000e20000320001134001034000f34000d3000001c000b1c000a1c00051c000b18000a18000f18000e18000818000d18000c18000004000b04000a040009040003040008040007040006040005100 7 20 10 (.L 11 0xa14015028101028000a14041428115428100a50028b50100b5002c75010141c0 5 10) (.X 61 0x4421811882c11880814402012c02010802010002000122010144411882c101150044250101408000218000b2000122005080811880814422012c22014822012c11810122002c120148120118804100804044204148204120204100e04004338100e0c03890c10490c10090c00022000020400c22410c908120908104908100908009224100204008004101224000908004900148024108024124a48100024000a48024a00148028100028001428100a5002875010141c0 6 17 9 (.L 10 0xe040391041011380388441011200011040386441206441046441011180 1 14) (.L 7 0xb2002d12010112c00112002c6441206441011180 8 11))), by decide +kernel⟩

lemma c1m4_0_0_0_2 : Ce 7 1 3 5 281474962056515 Gc1m4_0_0 0 2 :=
  ⟨20, 0x6416540264105336530643025486431163965315430064065410532263915482531264015311640, 0, 0x443091040, 0x0, (.X 112 0x1883c100b40108314100f2003c12014012013881812d03810012001880010402014452c11852c100d44034c44100f40120f4010012c100e3c120e3c13420011893c134730100518001018014a18140a18100718000020001020000818000200000210000e34000200300220300e08000e00000e20000f38000f24000f40000e4000014000102c00101c00112c00134000114c301130001340000a4000094000102c00101c000c1c001240000018000818000718000e40000e2c000e18001224000940000918000c1c000f40000a18000f38000e34000e08000d08001114000a14000f04000f24000e24000d24001130000a30000530000f00000e00000d00000200000100001340000f40000140001240000e2c00112c00052c00012c00092c00102c000f20000e20000020000d1c00091c000c1c000b1c000a1800091800081800071800020c00050c0002100000100 6 15 10 (.X 6 0x18840101020020640101018040f18100f180 16 0 0 (.L 25 0x214008d14100d14015134100d44000e34038b34144b34114b34138d2c100214000d2c014b0813422c10022c00842c100d2c00022c000b1003402c10802c11002c10002c02d0001000400 5 2) (.L 7 0xb1801802c10002c00001802d0001190001000400 6 11)) (.L 23 0x71801d01810101c01c94011894010094004062411c624124b1810092c02472c11872c140b1c100b1c02462c11c62c101018000b18040e1812ce18100e18038f18100f180 6 7)), by decide +kernel⟩

lemma c1m4_0_0_0_0 : Ce 8 5 4 6 281474963109460 Gc1m4_0_0 0 2 :=
  ⟨37, 0x6541365137507650365807511640064376510744154075413749654027512651064126581749074927491541375127617641376176402744754006421658174407502641275016411750, 0, 0x503094040, 0x0, (.X 370 0x25b60115b6014986c14186c10186c06076c14876c14076c100d0003410016c00410164c04d95811195810130c04d40c10075005061c15871817860816860810c218135274101274111274121148175654155060124c6016cc60114c6015801014801014401014801414401410401413c01410181c00121c001d1c00074006191c14991c17591c14191c11076417525810125813d25811ce58110e58100e1c039c1c159c1c101d14049d28141d28108a74100a74114a74110a7411cb38110b3812482810882810082811482811082810ca2010ca5c11cb34110b3410144414915010c24c17856c100148161204159204135204100650050018110018121d4414022410c22410076405997014dc6411dc6411cc64110c6410005002140410015015ca50120a5014ca5010003c00013c10834016100c12596016d96016996011596014986417586414186412a04c12441c10841c10041c11441c13071011871012c71010524013d24012978012485c10885c101254001d5400150400235430248c00247000201c001c1c000d1c00071800026c000218000214000200001b0000003c000210001d10000710000010000920002208302200302210302220000808000800000814000810000a5c000a20001d50001d40001648000e58000a74000874001874001774001674001c74001274000d74001174001d7c001d40001864000e58300e7c300e64001664001264001d64001064000a48000a74000a04000a50000a40000a0c00084800084400087400080400085000080c00217400072c001670001c6400201c00021c000710001334001234000d2c001830000930000a5c00095c00172000178400170800177400171c00175000170c000e70000e2c001c1c000700000718000730001b30000c14000b34300c2c001c64000c64000a2400248c00205c000a5c00095c001838000e58002070001770000e70001670000a2000092000222000172000204c00094c001c4c000a48001848001748001648000848000a08000908001708000808001308001634001334001234001844000844001244000a7400187400217400127400117400097800137800201c00091c00171c001c1c001d7c00096c00026c001e6c00076c001830000930000730001b30000a00000900000800000200001b00000968001668001e68001854001654001254001d54000218000d18001e18000718000018001a18000a14000914000814000214001e14000714001b14000c14000014001a14000614000a04001804000804001204001104000004001504000a50001750000850001250001150001d50000150000a40001840001640001240001140001d40001540000140001864000964000e64001664001c64001264001b64000c64001a64000564001064000a0c00180c00170c00160c00080c00120c00020c000d0c00110c00150c00010c00140c00100c00133c00123c00023c00113c00003c00013c00103c00033c000e2c000d2c000c2c000a100009100008100002100007100000100006100005100 4 13 36 (.X 18 0x164c058d4c14c334101334000d0c04c23410c234100234001618008634158d18100d18018034100d00008434100434118434100d100 5 17 34 (.L 152 0x93c02563c10093c03d324125e4c17824c101308000218001368001a1804c26811826810907810095805832410090c024f0c10133c04de3c10163c05903c17903c10d03c10026800103c009068179a4013da40141868101368001a3c04c26813c26810137804c27814027814c97810097800093c079a2410da2413da2414c96810096802416813c168100904025b0410526c13c140101e3c00014003c17816de04169e04141e0410126c06c54816de48115e4810527813d278101e04049a78109a78105a78141a7813de6810126804916813d16810127804857813c578100278001e6c001e14001e68001868000268001a04001a40060368148368108368144368104368140368125a0c145a0c101a0c04866810866810c668101a1806961810136806964c14c35811835816960c125b5810166c00166806c15816815810160405830410160c00060c05920c14520c11920c10520c13d20c10120c00024000020c00023c01824810c24814120810d20813d208101208008648178648101208001218008048118048101200049d00101b0407850416c504168504149d18101d18000574118574101168001214001d1400050400053c06854414911417511410511413d1141011140 15 9) (.X 30 0x49824141824101824000940061224141224101b4002454016c54012456014981414181410094800126c00181400054002454816c548161214141214161d14149d14141d14101214001d140611141491141751141411141011140 0 29 5 (.X 18 0x1208001250008048150048100244008044110044149d50100274001d50001200001100008074150074110074149d00145d00101d000 29 32 25 (.L 25 0x75005121c10121c04821c11c408109110101110045d10101d1000021c000750010774109d1c151d1c101d1c01dc74101c7407177410977411d77410177405e07417207411e0741020740 20 7) (.L 7 0x121c04801c100700001d1c101d1c01e0741020740 7 18)) (.L 149 0x80c02090c10080c02050c12580c11580c12152410180c00d56012585410185406105410150c04025410c254101d5402485410885417485410085402025410905410095400085406015412415412015414015410150405560410180400014006090414090410c12012480410080402090410095c05d42410542010d420124850100850020950104a24150a24100920020224104224150224129024109024100814020214100a2400095c00095002832415c324150324125b0c10901410d014125b60115b6016106c125b40115b4014026c10c26c100a4004022810090400160402430415830410090c00160c001b0c00050c02920c12520c15d20c15920c12120c16d20c11520c10520c15120c10120c000a0800026c00025400021400020400025000024000020c00c24812920816d20815520811520810520815120814120810d20810120800864810090400095000091c00071402521c11521c10091c01c42410071401c41410091000051002521011521010020400800410402415002410120800121c00121800121000090000804811c048118048110048125200105200108454101510055610101610010058101600001200059d00149d00101d000 3 8))) (.L 20 0x1c74071774101774001c7405c774170774101d1c07401c101d0000070000002c074d0011cd0012cd0010042c100d00000b1000043412cd10100d100 29 28)), by decide +kernel⟩

lemma c1m4_0_0_f0 : Ce 6 1 2 4 281474961003570 Gc1m4_0_0 1 0 :=
  ⟨18, 0x42105311421042354305421052915311529532154310422542014381530053043205320, 1, 0x38f0ce442, 0x1000, (.X 87 0x24e1410021812c608100b1802c818100e18000918000620038c18124c18120c1813830812c92011400c13800c100510014010120718108004110114118114100718000e08000608000308000400000308300300000200000504000500000738000c38000e04000b20000920000538000b38000e24000e00001138000e40000a40300a20000e34000720000600000608000e04000d04000604000204000100000f14000b44000538000b38001138000e40000f24000c24000524000b24000a24000e24000e34000718000c1800050c00040c000608000308000720000c20000b20000a200009200007040005040004040006040002040005000004000003000002000001000 14 7 23 (.L 7 0x604018e04100e18000e040187381047381007380 1 6) (.X 26 0x50c014f0c124f0c100f0c000000401108044b08114118118204114018104018100b0800110800020402ce08144e08104e08100e08000518000600008638114e18100e18100e180187381007380 9 5 9 (.L 7 0x40c01090c10042400090c01052410c5241005240 3 4) (.L 3 0x9180185241005240 6 9))), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_0_0 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : j = i + 2) (hc : n = j + 3) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_0_0.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_0_0.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, j, j + 1] (j + 1) c1m4_0_0_0_3 H0 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, j, j + 1] (j + 1) c1m4_0_0_0_1 H0 o o'
    · exact gs e [0, k, k + 1, i, i + 1, j, j + 1] (j + 1) c1m4_0_0_0_2 H0 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, j, j + 1] (j + 1) c1m4_0_0_0_0 H0 o o'
  have H1 := snoc H0 R0
  exact gf e [0, i - 1, i, i + 1, j, j + 1] (j + 1) c1m4_0_0_f0 H1 rfl
def Gc1m4_0_1m4 : List ℕ := [92388286649120, 167150782304513]

lemma c1m4_0_1m4_0_3 : Ce 8 64 2 4 280886550484018 Gc1m4_0_1m4 0 1 :=
  ⟨27, 0x743805247421743104226431532115317420542164214320652454206420042305311438053054310438532015301529154005290540, 0, 0x30308c040, 0x0, (.X 127 0x431810841c12441c10071001021c11c008130d2410070001c60010031800060000c21810021810021c00021801c90811890814c224100224024d0810021c00941c11c81010094c02544c125550108350100818119620118408130b04100934024534101550050754134f24130f2410024c00834c10434c155150100b04000b30000b2800130400035000132830135000075000071000081c000754001544000b04000b28000858001754301758001618000b48000130001858000858000810000610000c48200d30001060201140000914000420300510000f34000f14000f30000750001444000d1400022400093c00020c00034c001a2c00091c00081c000954000754001958000858001858001758000918000818000718001618000200000800000600000350001350000750001544001444000304001304000b04000704000004000b48000234000f34000e34000914000f14000d14001140000f30000e30000130000d30000b280002100009100008100007100006100005100 1 2 12 (.L 7 0x6040180041006040000040182041002041002040 1 6) (.L 15 0x94c00093004c12413012413090410090402440410090400011002470411070410070401c2041102041002040 19 9)), by decide +kernel⟩

lemma c1m4_0_1m4_0_1 : Ce 9 130 3 5 280959565980995 Gc1m4_0_1m4 0 1 :=
  ⟨32, 0x85308548053306412641754164317531653175307634265085312548543006342639164105328541643006401634054865412640653016401639165006390650, 0, 0x3c308f040, 0x0, (.X 211 0x3c310124a0c110a0c100a0c02880c15061c10071801941c11551c154b1c114b1c100b1c00151c02c51c15451c10021c01cf0810141c01c35010071401c31410d42c10402810141c01d25013525010032000c42010c42413c42410031400c21410023c00833c13833c11033c10551410d51417551412593c10035000c250101448050548101214028b14148b1410d52c128b5412576412c55010c42c114b1012c10c10c21010d61410df5811c41811ca1012ca34100a34110a3410071404911411d11413511412dd04115d0410017410dd7c128d20100b74001f74001574000174000374001d1c001d14001d70000138001b70301b3830196c00193c000b1c00191c000718000710000a54000a1c001a1c000a34001234001134000834000c68300d30000d10000174000374001d70001d1c001334001f0c001f74001f5800095c00184c20185c000d3000160c00167c20161400191c00195c000b1c000810000610000b34000b10001514000114000314001114001334000a34000a10001f58000b28000b54001654000b04001504000b0c001f0c00160c00150c00020c00010c001f74001e7400157400017400037400196c001d70000b24001924000a24000b50000250000b4800144800193c00013c00033c001b3c000b44001244000a20000920000b1c00191c000a1c00151c00011c00031c00121c000f1c001a1c00111c000a0000020000010000140000195c00095c00185c000628300610300b18001418000718000b14001614000a14001514000214000114000314001414001114000014001334000a34001234001134000834001034000138000338000f38000d30000b10000a100002100009100008100007100006100005100 13 5 13 (.X 35 0x2443c100b3802c438100b0c000f1002c40c12440c13c31013831010031000c110138110100110024804110804100120000110020a04110a04105520100a04001520005528120a54100a54028d54154b34154528100a14000b34001534028d1412c5341545341005340 4 9 12 (.L 14 0x33800c938100938038124100124000324004f2410cf24138f2410093c00c42413c4241001240009100 14 3) (.L 13 0x93803812410012400093800432413832410032400cb24138b24100b2402c4241044241009100 14 9)) (.L 40 0x71001021c10021c01c10811c20410011c01d40411dd50100204000150008004150004101d1c01c574100210000274001d50001d14008074150074114074105d00100100001d00004d00174d0010141c000234000134001d34001434000034000d100085341045341745341505341005341105341005340 4 7)), by decide +kernel⟩

lemma c1m4_0_1m4_0_2 : Ce 9 129 3 5 280959565980995 Gc1m4_0_1m4 0 2 :=
  ⟨22, 0x7531754154300634853176346430064065312641643165300532854125486541264015482639265016391650, 0, 0x3c308f040, 0x0, (.X 94 0x431011c518108518118e1410061401821413021c10060001840010060800031000001001840810c210100210100210008510108330100a40105028108710100608008b18140a08130304100708008a1c100a1c01cf28100c08008b3010832c12931c100c04000c2c00032c00063800061400062c000650000850300920000638000e14000510000e24000920000f1c000538300f14000a4c000a0400112400062c001544200d54000f28001028000c0c000f1c000718000650000a08000308000708000638000f4c000a4c00074c001224001124000e24000c04001004000a04000304000604000f14000714000614000214000e14000d2c000c2c00032c00062c000a000002000001000009200007100006100005100000100 0 16 20 (.L 20 0xc1c000a1c03011c12811c12870410070401c20410020400840410070400020401c6041086041006040001100180041100041001000050001010000 7 12) (.L 9 0x6040182041002040080041010080001000080401050001010000 1 6)), by decide +kernel⟩

lemma c1m4_0_1m4_0_0 : Ce 10 261 4 6 281032581477972 Gc1m4_0_1m4 0 2 :=
  ⟨32, 0x86413641654127613749964107503751376126410744376026580642965187448651175036587640375076516540165827507641754027442749276017491760, 0, 0x483092040, 0x0, (.X 174 0x50b28130528131028115028101028000b2800052804142812d42811542810142802835010080c00034c02020c14c20c100c28028330124c0c10d44c10d41415821016c21010c210100c0c00c23010d42c15821c16c21c10c21c10035000c25010403810501410d01410872011472010503010d030140c5014cd50128d50101608008358100d50050c34100d30034530158c14150c14130b1c150b1c124b1c100c2802893010026c07036c10836c119b0c13052c12452c130934101a4800124400194800081c00073800072c001014000114000d14001614000714000b64300b1c300b38300b14000314000528000510001030000130000c58000c0c000c1400185c000c24000724000b24000524001004000170001030000130000800000100000158001c58000c58000c0800000800160800081c000c1c00021c001c18001f1800016c001c6c00186c00066c000c2c00072c000674001e7400100c00010c001c0c000c0c00160c00020c00060c001b0c001a4800194800185c00065c000814001014000114000d14000c14001614000714000b14000314001254000d50000c50000050000250000750000b5000055000084c000d4c00024c00054c001244000828001028000128000d28000728000628000b28000328000f28000528000838000038000738000d24000c24000724000b24000324000524000a240008100002100007100006100005100 5 3 10 (.L 69 0x150004050150a00150028100100000150000028000a04150a0410012810012802870410432810032802870c128750104c1c10cc1c150c1c128c1c10072802941c10072800011c000c1c00075000072400431c13031c15031c12431c12880011cb04128b0411cb30128b30104c2c128c2c11cb24100b2800012c000c2c000b2400432c13032c12432c128b0c11c50412c50412850410080000022010080802130810024c00944c10144c04c55010070c000b0c00011400054c01c50c12c50c12850c10431415031414c3141003140 20 1) (.X 61 0x5877016c77010c770101c1c01c17011066c101c58070158114158100170001c14001c1800066c00177030065c000628000f2800113c301244001a48001f68201f18000610000674001e7400167820015805820410010800011c00880411c804110804100804020e04100138020704138704100108005b0810432010875811075810876c11076c10011c00071800076c00431c17031c15831c11831c16c31c11070c10080c00070c02050c11c50c1703141583141003140 4 7 16 (.L 17 0x1c10070110100110001c1000561017161010161007051015851015821010051000471010871011471010160800021c0007100 4 28) (.L 17 0x31000dc10101c10070110100110000310005b10171b1010db10170610100610001b1001871016c71010c7101001100007100 4 3))), by decide +kernel⟩

lemma c1m4_0_1m4_1_3 : Ce 8 1 2 4 280886550484018 Gc1m4_0_1m4 1 7 :=
  ⟨21, 0x153054215431642164314320152953215320542064386420742174310530052404227524732165246321, 0, 0x2c308b040, 0x0, (.X 88 0x23c14113c10113c10113c04403c100f0003c10010c11c100f0803c70810021c00070400801c10401c10070002404013d00011d000101000000d4010881c10111c13c84410092810c92810ce3410012410c12411c420100d40041334141234100e34000d0c00123400134000124000111c000f2000074000074030071000123400081000071000061000113c001120000f2000112020114c00080800111c000f1c00081c00021c001334000e34001234001418300c50001140000f40001340000740001240000f04001100000a00000200000d00001000000100000a0c000f0c000e0c00020c000d0c00010c000c2c00012c000a240001240003240008100007100006100005100 3 0 13 (.L 19 0x100c00cd40100d40001024040024100024024a00100a24000a0000100c02830014000c10100c00000c040f0c100f0c100f0c03c00c10000c0 3 16) (.L 7 0x70c01c20c10020c00070c00800c11c00c10000c0 3 7)), by decide +kernel⟩

lemma c1m4_0_1m4_1_1 : Ce 9 129 2 4 280955269960754 Gc1m4_0_1m4 1 7 :=
  ⟨22, 0x8421052405301529543153210422843114386431642143205421743164205420532015307524732165246321, 0, 0x2c308b040, 0x0, (.X 98 0xb28100b2802c02812952c100a0000072810904810022001c020108020100a0000002001c030128c00120c00100c00031000100c1c03061c12061c10093010831c100c40031140120b00130a18120a18130940101024120b2410070000c11c10011c101240001224001044001124000c44000c24000c20000b20000920000e30300e20300f38000f54001528000b54000b54200b24000f38001044001024000f54000f4c00044c30051000120c00124000031c000b54000f54000328000c28000b28000728001528000f50000c44001044000f4c001224000c24000b24001024001124000718000a18000c00000b00001000000900000308001008000008000f38000a34000614000c20000b20000a200009200002200003040007040006040000040005100 2 3 26 (.L 21 0x724024c1c100c24000c1c03001c10072400070002481c10081c10092000002000072002021c12522010122002024810120800070804830811c3081003080 9 7) (.L 5 0x32802800c10030000020c1003080 10 3)), by decide +kernel⟩

lemma c1m4_0_1m4_1_2 : Ce 9 65 2 4 280955269960754 Gc1m4_0_1m4 1 8 :=
  ⟨36, 0x143884380531052454316431153184201530042375300530054053216420152985408530742054215320632054206524632143206421742175298431042284218524832175247321, 0, 0x2c308b040, 0x0, (.X 266 0x2040411c404100110010604120430100c10010630159428100a5005162815892815092810063001803010060401800410404013004011cf3010162802805813034c130348104020164020130020100a24028b2410401c16401c13001c100b28029e2c115e2c12c910150910100818128824100b28000a0002ce28100e28114d54100b54000b04000b3805402c10402c13802c13002c100b7807962c100c3810c210128420100810100c5415d81414c30414830415410c15cd28114a34129544100030054c0410013014413011cf28100064000164108368151024101628029f58101678059f7812505817905810564010164013164012441410841411851010545810d45813145812d65012565010165011cd3015cd30101a0c002168001650001604001d8430167400160c00163000144000014000134000103000167c001f40001f78001e40000818000718002168001a48000a1400067830061400056000057800110c001a7000150400154400150c000a10001410000810000510000920000910000f38000f30001544201570201534000d30000920200910200940000740000a24000a54000a20000a1c000a44000a3c000a5c000a38000a34000a1000167c00164000057800051000162c000a8c001624000b24000a24000a54001650000a50000a2000092000167c000a7c000a1c00081c000818000718001604000a04001504001404001600000b00000800000700000100000a14000914000614001608000b0800080800000800056000226800216800084c00014c000580000b78000a78001f78000578000148000048001a48001348000a44001544000144001640000940001440001f40000740000140000040001340001e40000164000064001164001674001474001a70000a3c00073c001b60301b3c00160c000a0c00150c00140c00010c00020c001a0c00130c00120c00110c00190c000a5c00155c00185c00115c000a38001538000f38000a34001534000734000f34001734001630000a30001530001430000130001330001230001130001030000f30000330000e30000d30000b10000a100009100008100007100006100000100005100002100 23 11 16 (.L 66 0x150c00c854101520054020100800001400000450101410050310100010050a10100a1010ca10100a00000a10000228110228101500000a08000508020254100254129508115508101508054c08100a0c02960c10080800050800021000026800023000160c00080c06830813030815820c12020c11020c100a0800020c02970815570810d70813170810025c00835c10035c00d15c10115c04415c100a5c00015c028c5c104c5c144c5c10cc5c10155c00015c001730054b5c104b5c108b5c130b5c100b5c0 3 21) (.X 60 0xa1c01c82811c83011c864100a2000083002812013012011c80414133014130413014c10014c00484c14d23014d20410014800123000404813004810004804830010116404436410080400084c00086400190c00432014c32016432016480c10080c00000c02060c11c60c10060c100a0c00080c00060c00000c02840c12040c11840c10040c10031000d410101410010550150b10150914100b1000091400141401052c124b14150b14100b1401572c100b5c0 7 10 19 (.L 10 0x116406474410074400076404431c16431c10070c044a1c10ca1c100a1c0 25 17) (.L 10 0x140040704100740004c1c140c1c100704000730004a1c130a1c100a1c0 16 1))), by decide +kernel⟩

lemma c1m4_0_1m4_1_0 : Ce 10 321 2 4 281023989437490 Gc1m4_0_1m4 1 8 :=
  ⟨27, 0x153005249431743163201438643115296524732053205420042205305431432053215421642184319421752974218524832175247321, 0, 0x2c308b040, 0x0, (.X 169 0x2932c14c92c12892c10132c000b2404ca2c124a2c100c4803174810125c04815c10170400070405c00411c004104a5c12c620104024148014104014101228000b28000a0404802812c02810402812c610148010104010100b0000162c105324101258100a4c108a4c14932810532810d32812041c10041c101200000148144148114f48110928100a2411093013092012892011503c100b2802cc2815cc2811cc28101328001228000a04000a0c001324000b24000904000c28000c24000c20000c10000c5c000c1c00081c000714000710000c5000185c30181c301850301838000b18000e1800061000081800081000110c000818200810200920000914000910001644201058001838000a24000b18000b10000e1800101400123c000b3c000e34001a34301a40000c48001348000c2c00132c00102c001938001838000c28001328001228000c24001324000b24000a24000c20000b20000a20000920000a00000900000c5c00005c000a08000008001058001258000b58001244000c1c00081c00021c000b54000c50000b18000e1800081800103c00123c000b3c001304001204000a04000904000004001104000c0c00130c00120c000b0c000a0c00020c00110c00010c001014000914000014000214000714000f14000e34000c10000b10000a100009100008100000100002100007100006100005100 2 19 10 (.L 41 0x310010b0c100c10000b10030a1012ca10100a1001012810011003121012921010521010121001034810c048100b0c04832810432812ca0c128248100248110248129208101208000a0c00000c00031004830812820c10020c11020c14801010401010001000130000020c00024c14930810d3081002100013080 4 3) (.X 3 0x20c00d3081013080 4 10 27 (.X 19 0x1c40c11444810094404412410090400121000031002440410040411440414811010c11010c11c100704004a1c10011001c428104a10100a100 4 5 15 (.L 29 0x70c00c21c11c00810021c00050811c50810070c00021401c50c10831410031400d11410111400031404411410c11410011404491410491410091402441411c41410401411440010001c0000040000100002100005100 3 7) (.L 21 0x70c00c21c10021c01c50810070c00021401c50c10831410031400d11410111404411410011400031404521410521410d2141012140484141044141005100 3 7)) (.L 31 0x310010b0c100b0c00031002c80c11080c10080c00c72010070c00c21c10021c008a1c100b2000081c02ca2011ca2010ca2010080c00cc20100c20020430100a20000a1c000c10000b1002042811c428130a1012ca1010ca10100a100 4 3))), by decide +kernel⟩

lemma c1m4_0_1m4_f0 : Ce 8 65 2 4 280886550484018 Gc1m4_0_1m4 2 0 :=
  ⟨34, 0x7438053115311541652415296420752474200541042305290524043805401540542004226320153053200530432053217421143874316321732164315421543114206421, 2, 0x31c48c5932da14b746, 0x10007601, (.X 368 0x38d0411c848140848100f0400483c185a74100848049120185b20100d04048d20104834164840175c0c18576816176810d768100b1802c41811c418140418100610010a18130914100864084b20164b2010d65c100844020d4417113416913415d13415913414d02411494010086c020b6c140b6c174d30144d30118a70114a70140360171d44169d4415dd44159d4414090c125030140c4c11df80111f80140d3c170f34168f34158f3411ca7c110a7c175148135148121b64174d38140e34100a10010328114a0c12143011c228140228110228114a08175a64161670129c5810dc5811802417002411002412c900140900131050111880111e7c124710171b3c169b3c159b3c120f6c140c38120e30148e3012501c171d6c169d6c159d6c100b8404912c18512c120b44140b44128300170300108300159764100b64001d5c00115c000f5c000d5c001a5c00195c00170800175800181000178000207c001a6000185c001880000a70001f80300a7c000a58001e60301e0c001d0c001c0c001a0c00180c00170c000358000a08000508000308000230000200000b24000970001e1000181000040c000408000760000710000708000700000b5c001c5c00185c00178000170c001708001758000230000b4000144000094000084000071030074000106000101000100800100000195c001958001c6c001b68001b64001b58001d30001030001038000e30000940000904000900000100000f68000f58001d44001170001b6420116c001168001164001158000834001d34001034001c34000e30300e34000d68000d58000d3000100c00002420030000083c00103c001c3c000f34000b48000b44000b3c000b6c000b34000b64000b5c000b04000b0000113400090c000a0c000a08000f6c000b24000b20001420000920000b4800084800091c00081c000a18000918000b74000b44001244001d44000b40001440000940000840000740000b70000a70001d70001170000b3c00083c001d3c00113c001c3c001d84001184000838001238000738000a14000914000614002114000b6c00126c001d6c00116c001c6c000f6c00216c000b34000834001234001d34001134001c34000f34000e34001d68001168001c68000f68002168001b68000d68000b64001364001d64001164002164001b64001a64000a60000960000760001c60001a60001d5c001c5c00215c001a5c00195c001880001780001e7c000a7c001c7c00207c000b10001e10000910000710000610001010000e10000d10001810001e0c000a0c00090c001d0c001c0c00050c001a0c00180c00040c000b08000a08000708001008001c08000508000408000308000b58000a58001d58001158001c58000f58001b58000d58001a58001958001858001758000358000258001054000b04000904000804000e04001430001330000830001230000730001130001030000f30000e30000d30000430000230000b00000a000009000008000007000006000005000004000003000002000001000 29 9 19 (.X 14 0x5dd0410094400096c001d04045d24171d2416dd24169d2415dd24159d2410c9741049741009741009740 24 16 14 (.L 61 0x674018b74100b18000b7401802c17402c10172c12d05c15c04012d00012d60010100002dc00175c00141c00159c00101c00001700001600071d0015dd00159d00101d0000067410067400000052d05c100568014968100b5c02c95c17495c17495815dc4010096800095c000958069c2415dc24159c24174970140970100b5802d05812505810105c001058000b7000097005dc40159c4012d070125070101070070a40100a4002984017184015d8401598401010600 29 6) (.X 151 0x30e68169c30130e74169d38130e58171738159738130e5c101d38000e68000e5c000e58075c38169c3815dc38159c38101c38001c30038d70130d70138d58130d58101c34000d58070a34158a34100a34035128100348100a4402834414910c10120c00110c049d0c145d0c101d0c00120000110000c074149d00145d00101d00075b00101b00000a6c100a6c06cf28100a3c029c3c101c3c07053c100f1403db14159c1810056c06c914131000159c1410094400096c000914000500001c14000558071014159014101014001000014a40100a40100b18000658000600000a40000640000670029c40119c4011907011875817173c10075800105800163001c958140958130958100770001070001c30059c2411c970140970130970175a0c171a3c175a00101c0007570017170013cd68138d68130d68100d68071734169734159734138d5c130d5c100f5c000e5c000d5c03c15c13815c13415c10096810170400170006972410495c10095c10097000095c000958001a0c001a00071a2415da24159a2410c968100968100968024768100768101a3000173006983015d83010171005e01011078010076800078006981c18181c10105c05d84011d0601310601010600 12 26 30 (.L 106 0x1358000004571d48101274074848100874075120100848000844000800021200149c00149070140270100270101270001c0804877010877010121c000770048e1c170e1c11c43813971011105c101240001070048e40170e4015ce4011d03811103810103803974010105c001710040c5c110c5c140c38100200000508100508009614100558014658100658058b18100b1801802c148b00100b0000080002d10012110010092c10012c100b0402cf04170c74100f0400493c100b04000904000100000d0400493410093c00093403c824134824100920100b2400092002d12412112410135800025804cc58108c58139630101200001100020c00148c00144c00100944020c24144c2413cc24134c24100930001d30001130000f30001730001630000c00025a30175a30145a3013da3015da30159a30101a30101a300 22 19) (.L 39 0x1008041708101708040b5c108b5c100b5c05d02c10902c12d640100b5805d60812c25814025810025802d058109058141c2c109c2c100b7002c27014027015dc08159c08101c0802d070109070101070040c70101058040c5810105c040c5c17173015973010173000163005da30159a30101a300 2 16))) (.L 148 0x970071624158c2410093003192412566410095800195800163002535816535813135810135800000457094810127007054814881410081402211410211401498410098408592410096402506410106406574014882411492011438410210c08570c15982410096000170c08572416572416172410c95c10095c02475c10075c00105c01cc5c140c5c10173005d930101364001358065a4c159a4c15da4010193004cc68140c68165a30101a30001630069d30165d3015dd30159d30101d30030974165140100920000974020d24174d24100934025034140c44101130075b30145b30165b30101b3003106c144f4016cf4010114000103c00106c001034001368045a4013da4016da40135a40165a4014d068131068101068001a30085a14140568130568100568000000400674018474174d10100d10010334101270049b70101c6c07036c101d10001b0c000d0c01037416dd0c135d0c18572416572414095c10075c05dd1c169d40165d4015dd40101b0c04096c10c96c185d14169d1414093c11093410c93410093400095c001d40001d0c03dd24185d2416dd24135d24165d2415dd2411c97411897414097411497411097410c9741009740 28 9)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_0_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : j = i + 2) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_0_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_0_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_0_1m4_0_3 H0 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_0_1m4_0_1 H0 o o'
    · exact gs e [0, k, k + 1, i, i + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_0_1m4_0_2 H0 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_0_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1m4_0_1m4.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, j, j + 1, k, k + 1] (k + 1) c1m4_0_1m4_1_3 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_0_1m4_1_1 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_0_1m4_1_2 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_0_1m4_1_0 H1 o o'
  have H2 := snoc H1 R1
  exact gf e [0, i - 1, i, i + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_0_1m4_f0 H2 rfl
def Gc1m4_0_1 : List ℕ := [92388286649120]

lemma c1m4_0_1_0_3 : Ce 7 0 2 4 281436306297906 Gc1m4_0_1 0 1 :=
  ⟨20, 0x53211531643105245421642154311530542065240530432004385320042214381529154005290540, 0, 0x30308c040, 0x0, (.X 105 0x8034108c34100c3403023410431c14821010070c00074800c21c14821c100d0003470010070001c20010070800841c100d08008534104a1810841410091c11c524100d08008f34100210010b08100b1002c81011cc0811062c11cc1810933c13493010834c10120800434810834810014800130c001348000c34001334000d3c000d24000714000d14000524000510000d44001114000538000d14000f38000c24000118000628000610001114000538000524000c1c000c3400133400073400133c000d3c000d4400130c000d0400030400082c000c24300c18000818000718000118000b18001348000348000148000714000d14001114001014000f38000538000c24000724000d24000524000c08000308000b08000128000b280006280007000001000009000002000008100007100006100005100002100 0 1 34 (.L 18 0x61001921010061000121004821011070810064800120801874810874810070800071800074801811c14811c10070401c0041001000 4 6) (.L 5 0xd040342041001080080041001000 1 13)), by decide +kernel⟩

lemma c1m4_0_1_0_1 : Ce 8 2 3 5 281440602318147 Gc1m4_0_1 0 1 :=
  ⟨28, 0x5431254125486531154125311531163465410548264054302650653064307530763416407430753106407541053206341639165006390650, 0, 0x3c308f040, 0x0, (.X 159 0x1d20c134b4c138b4c12d14c13914c10114c000d4c00132c044f4c134f4c12cf4c10034804820c150258128258159508100f4c04c33c101338040e0c14c33810835c10cf3410c25010ca3410033800cf38100f0c00c23c14d93c10193c03ce6410401c15422810c228100254008354128d40108a48101938004e3413ce3410ce34164d38128d3812cd44138d44104b2410cb24144e2c13ce2c104b3810cb3810133806503814d038149038100124000324000d04000d4c000d0c000d2c000138000338000b38000d24000614000728000a48001128000d40001028001038000c2400081400071400175800111c30112830113400193400166c001b60000860001708001608001704001604000d04000004001940000d4000113c00193c000d3c00023c00175400165400025400015400001c001850000250000750001668001b6800114c00194c000d4c00184c00014c00104c00131800170c00160c000d0c00020c00010c00100c00150c00130c000d2c00012c00132c000c2c00032c001128000d28000228001028000728001428001328000048001048000748001448001348000a48001138000d38000038000138001038000f38000338000b38000a38000d24000124000c24000324000b24000a240008140007140006140005100 10 3 10 (.L 33 0x13803800410000400013800130413930410014c14d200100048000e4810014c04ca0414cd04100d0400433414d138101328001138001238004e2814ce28144a38148a38101328000d0c000128001028000a38034a0c1043281403281383281003280 14 1) (.X 68 0x5070c12870c10c25c10170805c10810172400032405ca24150a2410ca24151858101660059360161b5815d55810164c059b4c10170400166c001a5c301b68001660001b4c00184c00070c001318000714000614000814000860001850001b6000166c001668001654001604001558200154000a24058a04154a0412412810020400012800920415120412920410014804870410011c01ca04148a04150a5810434810020405c308104308100348001628000128008a0c150a0c148a0c15c3281583281043281543281003280 10 20 12 (.L 14 0x140c00d75010175000140c05c15010c15010015005d650105650101650058a5010ca501001500014280 3 20) (.L 13 0x175005c15010175000015005c35010435010140c05c95010c950101424004a50124a501014280 20 23))), by decide +kernel⟩

lemma c1m4_0_1_0_2 : Ce 8 1 3 5 281440602318147 Gc1m4_0_1 0 2 :=
  ⟨22, 0x6530543064302640254815487634753006347541064005326541753126515431264165312639265016391650, 0, 0x3c308f040, 0x0, (.X 82 0x1c94410922414522410094804822410090802430810434010004000034000024010c240104f3810024002510814110811c24410024403954410954410154404545410851c14535414120810831411c304114304100e04001240001344001538000510000828000c28000b2800144c00091c00081c00094800122c30134800090c00070c00145400135400153c001538000f38000930000008001208000308001508000714000314000614000944001444001344000744001244000244000040001240001140000904000004000704000304000f04000e04000504000828000d28000c28000b280009100008100007100006100005100 1 2 13 (.L 7 0x10040400041000040010040002041402041002040 1 16) (.L 38 0x918024418100918000610018510100614000510000504014704100614000610000510000810000828000c2800093000091000081c00071000070401ce0410073801d138100744000e44000e040381441391041011040452041012040011040489041449041009040242041482041002040 6 9)), by decide +kernel⟩

lemma c1m4_0_1_0_0 : Ce 9 5 4 6 281444898338388 Gc1m4_0_1 0 2 :=
  ⟨31, 0x8749164086408541276127511658764107502744764037607540265806426540864127508651765137503658754137498744376137512749276017491760, 0, 0x483092040, 0x0, (.X 308 0x4ca2c124a2c100b2802932c14862c120b4811922c10122c00062c04942c11942c10111c01c34410180c00110c06020c14420c10181c00111c000b0806021c14421c12070812c70810132c02c34c11c32411432410032400142c03d40c12540c12035012c35010d34412d62810c25411c25410131404c71411871415571c12d63411ce7410d34811d34810c23411c23410035000141c00141000d35011d35011135010131004c71011871010196811d73813903016d03010106c040c6c10070801470c11070c14c31c16831c16431c10831c14ca3410130c00c24c140e6c15543c134a2410132c04494c12c94c148d60108d60175834141470159218135218101b3003086c10016410142c00132404095013095012c95014d42410c67011c67013905814964013972c10142404d44810d44811d44810144810544810944815925015525012525010c65011c65010465014d418135418101418109418150f2410083003172010c72015481c17481c16c81c160b20130b20101a0400031400061400052400190400031000061000171c00056830171400080c00081c00046430081000162c00122c00172c00082c000e2c000d2c000b28000c2c00161800162c001024001730001030000f38001d38000e1c001640001038001030001834000d2800175400173800164000163400162800120c001c1c00121c00121800123400120400122c000a58300a3430122800122400035000141c00082c001418001404000510001348001648001848001c48001844001244001720001868001640001240001c3c00123c001854001254001754000854000f54001078001874001174000874001138001738001038000f38001d3800086c000e6c001c0c00120c00080c001a0c000f0c001350001650001c50001250000f50001550000350001a64000364001c1c00121c00171c00081c001a1c00031c00141c00191c001c18001218000318001418000718001334001634001834001234001134001434001230001730001030000e30001b30001714000314000714000614001800001200001500001400001204001a0400030400140400190400070400060400000400162c00182c00122c00112c00172c00082c000e2c00032c00072c00062c000d2c000c2c00012c001328001628001228001128000d28000b28001308001208001108001508000308001408000d08000008000a08001324001224001124001024000f24000e24000d24000c24000524000b24000a240008100003100007100006100005100 6 27 27 (.L 156 0xd2c03412c10012c02c20410010800800410460010463412c63411832c10432c10032c02cd0c12d20c10060000000401980010580010181800180000180401926010126010526010184800180000182006022010184800080806024812120810122000120402074810474810874810121c01dd48101274048d74101d1c048d1c174d1c101d34000334000734000d04074e3410ce3411ce34104e34148a08100e34001d28000a08034a38174e28108e28101d28000e2800132800131801914c175128100d2c00c23411c23411823410423412c234101d34000e34000d08000a08001808000608000108000b0806110811910810510812d10810127400134400111800110400112800110807514814d244119244105244129244109244101244001174048e44174e4410120c048e0c101238048938134938174e1c100e34000e2800d33811d33813533812933810933813894c10033400073400030800070800130c00131c001134001108001324001224000d24000a24001138000e2404533812533814c73814473810c738104738108738124738174e1c101338000e0804cb38148b38128b38108b38124b38100e0c000e1c000e04000e2c04c63810c63811c63810463812c638108638100e18039b18101b180 11 13) (.X 74 0x48610150610151c10101c10010570100610001c1401051817061410061401931410131404c914100524019214125214101214001210014748110748101c14001c10014770110770101c1c01ce70101c38039070101c40070640141618101618070638158e18119458100e18001650019438158e50100e50070f38150f38100f3803d23815123811923810101801924010124000123800121c041b48139b4811db4810126c038c4816cc48100e50001230038c50149430101430030850170640100850021b50131b5010126c001b5000101804866c15066c141b18101b180 3 21 15 (.L 38 0x1504005854155a60101868001804068060104060101800061500101a00001500068100154100100004005500101954101504005a54101a5400156406835416435416836010180c06876010c76010476010150c00150400181c06875410c75416475410475416151c10151c01c35410150c0 1 21) (.L 32 0x151005431010031005520c11120c10120c00d548100f5403dc5415527010dc48111c48101c48049570111570111c54101c5400125407075414875410151007145410d45411d454111454100f5400155000151c03c35415035411c35410150c0 4 21))), by decide +kernel⟩

lemma c1m4_0_1_f0 : Ce 7 1 2 4 281436306297906 Gc1m4_0_1 1 0 :=
  ⟨27, 0x643863210540153054211531154114385431642105306431154054204320642004220524632004235321152905316524054153200529, 1, 0x30538c018, 0x1000, (.X 223 0x4011c11470410070410070401c404100404004d10100d10010234100f2c03cc2c12d328100d08034308101864060a64140a6411992810192804cf64128f6410193c06463c10063c03d618100308008b0c13d338100e4c038d4c10133400132c034c4c12cc4c164a3c13974014d74010401413814c12c14c13d21812921810c51810051816461410022c01472c10872c138d0c160d0c140d0c12070010470014c134140134138d04160d0410431c11870c10870c164a4014ca4016102812102816512810912810121c00081c00070c00070400072c000700000708000f0800030800071000040800140830165000151030151800071800061400060c00060000125800122000121800124000120400123c00163c00083c000f0800121c000730000718000714000710000708000700001328001228001128000f2800022800072c00052c00122000081c00080000124000174000100c00102800083c000d0c000d2c00130400120400080400174030170400100400050400030400012c000100001328001028000f28000d30000730000c04000c28000c2c001550000d0400112800012c000e4c000e34001834001944001258001158001320001220000e5c00135c001a1c001330001230000d30001918001218001618001518000e40001840001340001240000d4000084000174000151400071400061400191000071000193c00133c00123c00163c00083c000c3c00103c000d0c00080c00070c00060c00050c001108000408000f08000308000e04001804001304001204000d04000804001704000c04001004000504000f04000304001650001550001328001228001128000828000c28001028000f28000e2c000d2c00082c000c2c00052c00032c00012c000a240008000007000006000005000004000003000002000001000 0 25 34 (.X 24 0x40a1810062801852810072802991c100f00000a0003d90012990010053c00052800c56410056413d91412991410c01810191c00191400060001c06411406410c0641199001019000 3 16 29 (.L 11 0x123004873010121c000730048a1c130a1c10072802901c10074001c34010100c0 12 18) (.L 83 0x52c02ce14114738100e1c000e0c01c03810c038100e00038f00100e1400052c000e3c038f1412cf1413853c10053c10053c03c11410050401460410060400431810060c01990c10190c00c86410192002136410194c04ce64100e6406453811c538100538100e14000000401800000f00060a0013ca0013d22c13d204104848148a2c12074810474812c74810483c12c83c148a1c148a2013ca2011c82812c82810122c048a2c13ca2c100828000a2c000a0002072812c72810072810180000036010121c00072804901c12901c10501813906414d06412106410194000084000074000064006434012034011c34011834016100c10100c0 11 5)) (.L 54 0x131404ce14100e1400000040180006190010190000046410180000076011c160100e1400131403811414c114101910001804000504010164161904115904101904064f0410483c13ca2010181c06101c13d02010084000074002034011c34010100c000828040a0c12032810032800c22810022802032810832810032800c028128f0812003c10803c10403c101904000f0001006410406413d9001299001019000 5 19)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_0_1 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : j = i + 2) (hc : n = j + 4) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_0_1.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_0_1.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, j, j + 1, j + 2] (j + 2) c1m4_0_1_0_3 H0 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, j, j + 1, j + 2] (j + 2) c1m4_0_1_0_1 H0 o o'
    · exact gs e [0, k, k + 1, i, i + 1, j, j + 1, j + 2] (j + 2) c1m4_0_1_0_2 H0 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, j, j + 1, j + 2] (j + 2) c1m4_0_1_0_0 H0 o o'
  have H1 := snoc H0 R0
  exact gf e [0, i - 1, i, i + 1, j, j + 1, j + 2] (j + 2) c1m4_0_1_f0 H1 rfl
def Gc1_1m4_0 : List ℕ := [129767388074512, 129969251537408, 129801746674449, 129755257164288]

lemma c1_1m4_0_0_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 0 4 :=
  ⟨14, 0x46144620062036146210651105124619652136194621452836213528, 0, 0x203088040, 0x0, (.L 51 0x614014c18100c18000c14018330114330100330030d0c10033403400c13420c13020c10030803420010c00811471810071801881c10030000010c10040c10040000c11010011010071801851c100404000310000304000304300314000614000714000310000d30000d00000d08000c08000008000b1c00081c000b24000a240003180008180003140007140006140003040004040000040 5 6), by decide +kernel⟩

lemma c1_1m4_0_0_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 0 4 :=
  ⟨23, 0x56115719061276115721461147144211371907203714721076214610376136105610621006284721462837213628, 0, 0x203088040, 0x0, (.X 109 0x32000083000083c03102013d02010102002074010833c10033c03d00c14431812881810102004022013c22011822010110800022000031804430814030812030814020c13c20c11820c10020c00034000032000033c00800c14000c12000c13c00c12871812091810030000010c120908158a20130a20101628059528129354100a3002853012851c100e0c14d428120724100e0000c138100138100e0c000e0400030400152800120c301204300a48000a5000091800071800144c00165400164400152800110c000e0c000224000d50000a50000240000220000a20000320000920001030000830000200001000000800000a1c00091c00101c00081c000a14000c1400072420071820071400154c000a4c00144c000a4800113c00023c00103c00003c000e04000304000004000d2c000c2c000218000a180009180008180007180005100 8 17 11 (.L 12 0x32002110c10110c00112000cf44120f4410113c03c24410110800884413c8441011200 8 3) (.L 10 0xa180191281011280011180016443016200288441188441591201011200 6 10)), by decide +kernel⟩

lemma c1_1m4_0_0_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 0 5 :=
  ⟨14, 0x7204719061276217611571972103714521157145721562847214628, 0, 0x203088040, 0x0, (.L 47 0xa20028520100a1400052002831412031410031401440c10031001000c10000c00cc0011420c11020c10020c01020010c00810000c00010c100c00000130100a20020928128b24100304000a20000008000c0c000304300a0c000214000a2c000b34000734000c04000004000304000a24000b24000a200003200005200009200007180000100002100005100 8 10), by decide +kernel⟩

lemma c1_1m4_0_0_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 0 5 :=
  ⟨23, 0x38148210682147100728371072104819681968705814587058200820487187216728871107125821572848214728, 0, 0x203088040, 0x0, (.X 101 0x62c02c31811821c11d00813472010031800022c01820c12820c12c30811c81810c828100828028c2010083000024003022011822012822011c80813080814080810080800832010080c00030800032802000c10800c12800c10000c00cf0012021810c21812133010000c00010c10003c00013c100734034e1c13851c11841c10841c11441c12000810010c00033c00133000140430140c30075000073800071000081000114c20114000024000091000071000051000010000132000002000095400165400010c00080c00081c000750001330000738000818000718000008000808000708000c08000608000840000740001240001140000240000714000e1400032c00013c00033c000e34000b34000028000c28000228000b280009100008100007100006100002100005100 11 8 17 (.L 12 0x62c01872c10062c000d2c30083400072c000b10034b2011c82c11882c11082c10082c0 11 6) (.L 12 0x82c02032c10082c00032c020a2c10ca2c100b2802822c10022c00882c12882c10082c0 11 8)), by decide +kernel⟩

lemma c1_1m4_0_1_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 1 4 :=
  ⟨10, 0x5210052865210512651146194621451036213510, 0, 0x34308a040, 0x0, (.L 16 0x30000010c10030000c20010010c00020c00030430070c0001000002000000082009000009200007180005180005100 0 3), by decide +kernel⟩

lemma c1_1m4_0_1_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 1 4 :=
  ⟨11, 0x57216210062876210612761157194721461037213610, 0, 0x34308a040, 0x0, (.L 17 0x30000010c10030000c20010010c000308000100000200000a04300a0c300a1c0000082000240009200007180005180005100 0 3), by decide +kernel⟩

lemma c1_1m4_0_1_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 1 5 :=
  ⟨11, 0x36107621621006280612571976115721561047214610, 0, 0x40308d040, 0x0, (.L 17 0x400030410030000c20010020c000200000304000004000a08200a00200a2000030430032400062400081c0006100005100 1 0), by decide +kernel⟩

lemma c1_1m4_0_1_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 1 5 :=
  ⟨12, 0x682187210712371007287210871168195821571048214710, 0, 0x40308d040, 0x0, (.L 18 0x10000030410030000c200100304000308000100000200000b0c300b04300a2c000a240005240008082008002008180007180005100 0 1), by decide +kernel⟩

lemma c1_1m4_0_2_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 2 4 :=
  ⟨21, 0x651105124619052862113619652136210621051305214528521045103510321065106520461436144621, 0, 0x502014040, 0x0, (.X 153 0x3cd08108d1414483c10000c00000800004803c020148800120e3c144e3c10080000113c000f38000f2014483c13883c10483c10083c03cd2010113c03cd44120e34144e3410cc3412841c11c40c100848020e4810c244100834034220144808100808001108000d08020008144008134008120e00144e0010c40010073c01c03c13803c10803c13c00410113400110403464410464410864410000400111800063400460010860014401813401810001000021011884410484410001800021812060810001c00021c120708118708114708138d3c100b28028c2c13cd00100710000408000b10000c3c000c34000c2c000c40000c3c000f14000b10000c34001034000f3400003c000034000714000710000708000718000608000034300038001238000e3400061c200818000804001338000c2c000800000c28000b2800081c000844000044000c40000818000718001118000c3c00003c000014000714000f14000b10000a1000071000144c001448000048000838000038001138000f38001338001238000834000c34000034001134001034000f34000534000e34000804000604000c0c000b0c000a0c00040c00010c0003240008080000080007080006080005080004080003080 3 17 26 (.L 51 0xc14030a14100c14000a14030f14128f14100c14000a14000f14000014000214128714108714100714014f1c13c31c100a1c01c228100f14000a0801423c128f08100f0800050803cd08114d0810070c000d0801c20c12830813430810030800860c10060c018d0c100c3c000a3c000d0c03033c12833c134f0c100f0c03c00c10000c000f0c00010c11810c13c10c10010c00510c10110c0 5 12) (.L 3 0xf0c03d10c10110c0 3 15)), by decide +kernel⟩

lemma c1_1m4_0_2_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 2 4 :=
  ⟨16, 0x719721136283721721076110714061256287621361062100628471437145721, 1, 0x5c20170402001c830d, 0x5300, (.X 41 0x500b2802c628100b1802c118100118004518100c1400061403001411801410001401c200114200118404118414100b20000214000c38000b04000e3c000e34000c10000110000d10000c00000c18000b18000418000018000628000620000a2000092000070800000800011400041400061400021400040c0 6 0 19 (.L 11 0x628018b28100b2802882c100b2002881812c620100a20000b180006200000180 10 6) (.L 14 0xd10034c10100c10010530110630100c34034e30130018100c38000c34000c14000c000000303000180 4 13)), by decide +kernel⟩

lemma c1_1m4_0_2_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 2 5 :=
  ⟨17, 0x36100719062847614610562837217621721162103628061276115719571447145721, 1, 0x5c20170402002c8286, 0x5300, (.L 56 0x71801ca18100a1800000051c928100a1c028d1c11c234100d08008134100d0400403410070801c008100d00034c00108c0012cc0011c900100004000c04118828100c00000230134c0811cc08100c2c000718000a20000c34000a34000c1c000a1c000d1c000d00000700000c0800070800000800103020074000083c000738000c04000d04000204000c2c000a2400072400002830002400052400081800071800051000040c0 6 7), by decide +kernel⟩

lemma c1_1m4_0_2_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 2 5 :=
  ⟨17, 0x8196728071268198711872137104710072837288211487172103821581448146821, 1, 0x68201a0402003c80c7, 0x6300, (.L 57 0x41c01031c10070c00000051000c10040c00c51011021410050800811410050400401410050000021001420013c200110008100100000904110b0011c60c10002401490811090810022410060c00050c00000c00041c00050400050000064000000c30002c000b38000108000008000f08000524000124000224000e30000d30000510000010000b10000210000a24200a1000091000081000061c00041c00060c00050c00000c00040c0 7 4), by decide +kernel⟩

lemma c1_1m4_0_3_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 3 4 :=
  ⟨21, 0x362146216510652145280513652062110621061946140528521006203614621065114619451005123510, 0, 0x1080040, 0x0, (.L 70 0x133c03c14c10014c00424c10423c101308000f0804d10813d108101108008a4410513c10113c04413c10403c14403c10003c03c10010112804402810013c03c20410400814400810022814d10410014410814410013c03c40410003c00133c00113c000f08000c3c000d30000d5000135030134400133c000c3c00113c000f10000f3800000400014c000d30000d5000004400014400134400123c00011c001208000008000108001108000110001038000f38000d2c000c2c00002800022800000820002000092000071400061400040c0 15 19), by decide +kernel⟩

lemma c1_1m4_0_3_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 3 4 :=
  ⟨20, 0x37147210072076115719072107190613721106285721562847213628762137216210461006123610, 1, 0x1080040209208106, 0x5300, (.X 94 0x453411852410c52410071011871010c710100f0c00c13c10051c11851c10c51c118b10100d1400013c00011413411411811413c11411c50413c504114018104018100d04014108134204114008104008114300100d0403500413d004100e30000e2c000710000b1000053000070400010c00091c30091030091400071400050400053c000204000200000b1000110400050400000820000c00080c00060c00010c000200001148001348000e34000234000018000818000d40000914000214000014000714000d14000614000e2c000d2c00062c00110400020400000400070400060400100400050400093c00103c00053c000e30000d30000710000b10000a0c00090c00000c00080c00070c00060c00050c00010c00040c0 12 5 1 (.L 13 0x230008130100230000e30000130038d30104d30100230000d300085301345301045301005300 12 2) (.X 10 0x4030100030000130100130004f30100f3000053010453013c5301005300 7 0 10 (.L 9 0x204008704100704004c1c10021c00073000801c13001c10001c0 1 2) (.X 6 0x40c01801010c01010001001070010001c0 6 0 6 (.L 17 0x80c020f0c100f0c00c63c10063c03c91810091800083c00080c01882413c92010c9201009200000004006100100181000180 3 8) (.L 16 0x80c020f0c100f0c03c90c10090c00083c00c82413c92010092000000040061001031812060c10060c00c0181000180 3 8)))), by decide +kernel⟩

lemma c1_1m4_0_3_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 3 5 :=
  ⟨22, 0x3721071972110721562806137620571476103714361006286210571972105721761176210720561006124610, 0, 0x1080040, 0x0, (.L 71 0x640040118100604018204104040101000040100100608018408101004040e04100e04000408004238110e08100e10038110108110118404104038101004040504138200104008100e4000064000100000124000134800135400065430061000064000060400040400030400135400124000101400103c00070c00020400050400144c001354001448001348000e40001240000d4000061000113c00103c000e00000e08000d08000408000008000c1c000b00200b08200b24000a2400052000070c0006040005040004040000040002040003040 16 6), by decide +kernel⟩

lemma c1_1m4_0_3_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 3 5 :=
  ⟨24, 0x71308190821582138213728072887106710371082118720721067280820381482108711682187216819571007124710, 1, 0x10800402052884d2, 0x6300, (.X 121 0x4c12c10045c13845c10445c10171001015c10405c11005c10170005c10014c10014c14810045012c45010173805c13815013810170405c204104e48100b0c02c10c10010c00040c05040414c40410c40410011013811010c110148d4c128d4c110b38149104104008100e0400403810170405c60410460c148b44101750001700001738001710001708001754000d54000d4c00144c00065c00175000175400141000055030054c30051000044c00040c00105c000d4c00171000103c000008000e08001404000b04000e0400014c000144000108000110000b2800105c000d58001730000d4800004800142c00122c000d54001654000038001238000e00200e3c200e08200b38000604001404000004001204000b04000e04000124001410000010000510000b10000e10000110000d4c00144c000b4c00014c00044c001244000b4400014400103c000008000e08000108000d28000c28000b2800091c00081c00060c00050c00040c0 14 20 9 (.X 9 0x4804c14d42c10004c04d40010140000142c000e5012ce501014380 10 11 1 (.L 3 0x132804cb28100b280 10 19) (.L 8 0x122c02d34810124c000000514328100a0c00cb28100b280 11 18)) (.L 13 0x10800940410140400575010175000140805c05010805010140005ce50100e50108e501014380 2 1)), by decide +kernel⟩

lemma c1_1m4_0_f0 : Ce 7 8 1 5 281471821571361 Gc1_1m4_0 4 0 :=
  ⟨22, 0x6520462146190513651106203614621006196510621106213621052846144620051245285210652145103510, 3, 0x35404a2400050401405075143d4, 0x430143034302, (.X 139 0x1875010141c00000041434813520c12920c11424810c24810120c00120800c548108548100548015048101048048d40101034040e3411400410800410c25013c25010c224100d38038a3410023c05033c10833c10034c00c24c10024c02421414c508114300108300100e28039228134540110b24140c48138c4810054800053404911414d11413511410c11c130e40144d48139234100c38000c48001048001208001238001204001224001200001228000b34000b2800120c001244001234001228001208000b24001224000a2400070400040000010000050c001048000c48000c0400125400050800142430140800024c000224000504000524000500001134000b24000a24000004200300000b10000540000c40000c4800045400125400050c00140c00040c00120c00031c00050800140800030800054400144c00024c00114c00033c000b34001234000334001134000c38001038000f38000d38000b28000428000d28000504000404000c04000304000704000204000524000b24000324000224000a240003200004180007180005000004000003000002000001000 3 4 21 (.L 31 0x120404850411404810120000050400401414850010000440050004891410491410091410052401522410122400012400090004832410432410032410032400c42410012402440410090002440010042400431012431010031010040c0 1 18) (.L 38 0x131801944c10131801834c10141800034c04c35011835014d40c10140c00031805070c11870c10031c00c21c10070801c10810141c00020401c150109404101404000008400900000324100324024b0c100b0c02cd0c10033402ca0c134a0c124a0c10032802c40c12840c11840c10040c0 6 19)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1_1m4_0 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 1) (hb : i + 4 ≤ j) (hc : n = j + 3) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1_1m4_0.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1_1m4_0.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1] (j + 1) c1_1m4_0_0_3 H0 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c1_1m4_0_0_1 H0 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1] (j + 1) c1_1m4_0_0_2 H0 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c1_1m4_0_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1_1m4_0.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1] (j + 1) c1_1m4_0_1_3 H1 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c1_1m4_0_1_1 H1 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1] (j + 1) c1_1m4_0_1_2 H1 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c1_1m4_0_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc1_1m4_0.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1] (j + 1) c1_1m4_0_2_3 H2 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c1_1m4_0_2_1 H2 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1] (j + 1) c1_1m4_0_2_2 H2 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c1_1m4_0_2_0 H2 o o'
  have H3 := snoc H2 R2
  have R3 : Tru n d b i j (Gc1_1m4_0.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1] (j + 1) c1_1m4_0_3_3 H3 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c1_1m4_0_3_1 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1] (j + 1) c1_1m4_0_3_2 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c1_1m4_0_3_0 H3 o o'
  have H4 := snoc H3 R3
  exact gf e [0, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1_1m4_0_f0 H4 rfl
def Gc1_1m4_1m4 : List ℕ := [129767388074512, 167172223652369, 167155077272081, 167126891614721, 129754502078720, 129784549998594, 167185897148673]

lemma c1_1m4_1m4_0_3 : Ce 9 128 1 5 280956425495841 Gc1_1m4_1m4 0 4 :=
  ⟨22, 0x614851175116511052852104620351046140620361905128521621036147521461965214621452836213528, 0, 0x203088040, 0x0, (.L 55 0x510010f14100f14000f1001433c11033c100f0c03cd0c10ce34100e0c00c03810c23c10020c00c00810000c00010c100b0c100b0000012c10c12c100b04000b0c000304000510000304300310000e34000610001038000918300a2400023c000a50000a54000200001350201348000548001140000038001038000b0c00050c000f34000e34000a30000830000b04000004000304000a2400081c0006100005100003100 4 5), by decide +kernel⟩

lemma c1_1m4_1m4_0_1 : Ce 10 272 1 6 281029708379681 Gc1_1m4_1m4 0 4 :=
  ⟨28, 0x628371996215611621057195721072072104611371446103610376142114714561076118611071406129611762186214721462837213628, 0, 0x203088040, 0x0, (.X 146 0x49a4012d034100e2c02c338100338001138000e34044c38134c38101034000e34000d2c04033413833412c334100e30038330100338000334038f0c134f0c130f0c100f3403423c10023c03420c13020c13c308115740130b0c14832c114f2c10033c00c03c101068000300040368101a0c10101400052c04151412d51410032c00152c00d02c15502c13902c13102c134c3c138f3010105404035410100c00c24016053814453810181401566011573c101114015744138f4010030800c008101a0000016810030006810c10010c101a0c001a0400030400035400161400150c30150430151400051000102c00103c00023c000f30000f2c001910300764000718001740001744000f40200f2c20173c000750000918200a2400144c00176c001740001744001a0c000750001a04000304001a4800184800034800100800076400173c00103c00023c001858000a58000354001714001014000f1400161400151400114c00144c000100000200000f00001038001138000338000f38000538001034001234000234001030001130000230000f30000d3000102c000f2c00052c000e2c000d2c000c2c000a240007200007180005100 18 16 16 (.L 7 0x52c01522c10121400122c01504812d0481010480 11 5) (.L 17 0x122c00184830183802ce4816123812d23810123803834810034800cd48138d4812cd4810123400122c03504812d0481010480 11 18)), by decide +kernel⟩

lemma c1_1m4_1m4_0_2 : Ce 10 264 1 6 281029708379681 Gc1_1m4_1m4 0 5 :=
  ⟨19, 0x8611761137147210571986217621471957205714071407209611061296215721562847214628, 0, 0x203088040, 0x0, (.L 55 0xa30030e28100e28000a3003832813032810032802890c10032402400c10030000cb0010ca2410002c02c10010c22810030800c00812420010030000010c10030400032c000e30000304300330000d30000434300510000614000510001218201244000714000e0c000304000228000200000100000e4400124400073c00103c000e30000330000d3000032c00012c000224000a240000240008140007140006140005100 12 10), by decide +kernel⟩

lemma c1_1m4_1m4_0_0 : Ce 11 552 1 7 281102991263521 Gc1_1m4_1m4 0 5 :=
  ⟨29, 0x57116821972197114819a721a7110814071272100728582068710820381482106711871168195871487137108721581447105821572848214728, 0, 0x203088040, 0x0, (.X 119 0x4494017094014092012042411842410094000094020091007032411032410112400114002434414034410c44410111004421010112004422010032400034000022000021004420c12420c14020c12030811030813062010030800034400032000800c14400c12000c10031000c010120544120a3010030000180c10036010030000010c120008100060000160118710120414144510100c18030a1812062811931c100324000360000340000304001b0c301b04301b18000628001a1800021000051000071000176830175000165000020000024400004400032400022400112400032000022000002000092000071020131c000304000004000370000c70001b18001a1800131800091800081800071800195820192c001114000360000160001750001650000f50001550001348000340000240001140000940000840000f34000e34000c28000828000628000b280002100000100009100008100007100006100005100 28 9 24 (.L 3 0x1c180189701009700 6 28) (.L 19 0xc20001c30201c40031c2014087010087002037010037000d170121170141170101170044970100970045070125070101c400409701009700 8 12)), by decide +kernel⟩

lemma c1_1m4_1m4_1_3 : Ce 9 8 1 5 280956425495841 Gc1_1m4_1m4 1 8 :=
  ⟨13, 0x614051285117511461965110620361462108211852172117521, 0, 0x483092040, 0x0, (.L 21 0x90402420410020400800410830410090800030800020000090400030400000400020030022c000c2c000a2c00062c00092820091c00081c0006100005100 1 9), by decide +kernel⟩

lemma c1_1m4_1m4_1_1 : Ce 10 264 1 5 281025144972577 Gc1_1m4_1m4 1 8 :=
  ⟨14, 0x95210614062005126210361495117511461965118211852172117521, 0, 0x483092040, 0x0, (.L 22 0x204008304100204004608104008100218000200000d08300d00300d28000c28000a2c000b2400020c000604000004000304000a1c00092000061c2006100005100 1 2), by decide +kernel⟩

lemma c1_1m4_1m4_1_2 : Ce 10 136 1 5 281025144972577 Gc1_1m4_1m4 1 9 :=
  ⟨14, 0x6140512951185117511461965110620361462109211952182118521, 0, 0x483092040, 0x0, (.L 22 0x4004200100204004a0810830410022800020c000200000a04000304000004000200300230000b30000630000d3000092c20092820091c00081c0006100005100 1 0), by decide +kernel⟩

lemma c1_1m4_1m4_1_0 : Ce 11 648 1 5 281093864449313 Gc1_1m4_1m4 1 9 :=
  ⟨15, 0xa521061405120620361462108511a5117511651146199211952182118521, 0, 0x483092040, 0x0, (.L 23 0x804020204100204004008108304100308000200000220000304000004000804000e08300e00300e30000d30000b30000c1c000b24000a2400062020061c2005180005100 1 8), by decide +kernel⟩

lemma c1_1m4_1m4_2_3 : Ce 9 8 1 5 280956425495841 Gc1_1m4_1m4 2 8 :=
  ⟨20, 0x35100614062045106510621036140528051275105210061985117511461965118614852176147521, 0, 0x243089040, 0x0, (.L 84 0x610010a18100a18028118100a1002831010031001000c10060400000c02831810431810060c10000c00060c00070c11870c10070c00c81c10081c01c22010022002030811820c11cb0c100b0c00020c02c90c10890c10090c00cb2412821810c21810c22c10401810c21c10061c10832810c128100b1c108b1c100a0c000a3c00001000060800081c000f4000002c00092c000200300b08000b1c00134020132400001800122c00002c00092c000b44000e44000a3c000f40000908000608000b08000a04000004000f04000e3400093000001c00061c000b1c00021c000a0c00090c00020c00010c00080c00001000061c2006100005100003100 4 6), by decide +kernel⟩

lemma c1_1m4_1m4_2_1 : Ce 10 264 1 5 281025144972577 Gc1_1m4_1m4 2 8 :=
  ⟨21, 0x451035100528751146196511061965107510621036145210952195110614062005128614852176147521, 0, 0x243089040, 0x0, (.X 69 0x3ce0413ce0c140e0c14423810023803830814420c10020c00031000890c11090c10404410090c00c42410c21010c244144f40100f4013010c14471010033000024400003c00021000111c001110000910000d3000080830080030081000071000051000022400024400020c00090c00143400110000135020094c00111c20113c00033c00003c000338000f3800094800111c001140000340000f40000e40000304000d04000004000f04000e04000330000d30000130000b14000b280002100009100008100007100006100005100 3 17 7 (.L 33 0x130030f04100f0403d104100f3000433c13033c10033c03c00c10030000110c10ce3c104e3c100040000f3800ce0013ce00140e0013c03814003810110c00110400003800ce44104e4410113810004000114010113800114003834414034410110c0 12 1) (.L 3 0x111001034410110c0 4 17)), by decide +kernel⟩

lemma c1_1m4_1m4_2_2 : Ce 10 136 1 5 281025144972577 Gc1_1m4_1m4 2 9 :=
  ⟨25, 0x3510052875114619062052104510751062106510361406140619851076149650861905128511651195119614952186148521, 0, 0x243089040, 0x0, (.X 120 0x1440412062810442010011001020410062800020402811812060410860411492c100b2401490412c124128124100124020624104624100204004c08108630100c1800060400062403031810431812431810060c01840c10031000cc10100c10018230110230100c0801820c130308120e2811070c10070c00030801d30c10930c10130c00c74c10c21810462012432c12432812801810401812430412103810c710100128120f28138f2810c21c110708100b0c00112c20113c000a3c00060800074c000c1000123c000708000f3800071000061000051000081800001800074c00184820184c00135c000814001618201610201614001514000840000750001050000c0c000b0c00130c00070800060800130800030800112800032800083c00123c00113c000a3c000838001038000a38000f38000734000004000c04000b04000504000304000a04000624000524000324000a240001240008100007100006100005100002100 9 8 19 (.L 12 0xb0400482c10082c02c92010080400082402c5201045201245201008140149201008240 1 11) (.L 3 0x8280289201008240 10 8)), by decide +kernel⟩

lemma c1_1m4_1m4_2_0 : Ce 11 648 1 5 281093864449313 Gc1_1m4_1m4 2 9 :=
  ⟨26, 0x351075100528951152100614a511361485107614061985114619861962100620651045100512a521651175119614952186148521, 0, 0x243089040, 0x0, (.X 108 0x14f40104030114f0411d33c131240100f4c04c23c13823c11c23c13023c10023c03820c13020c13c30810030800031c00950c11d50c10035400c75410c21c14003810403810c23810014013094014894010964c10874c13931c13131c130b48100344000f4c00023800023000151c000e1c00184420182400021c00131c00060830071800072800164c00133800094000094800092000151c00131c000b28000c1400045820044c20043820051000182400030800160800035400192020195400025400034000184000094000155c00033c00103c00164c00024c00003800023800133800021c00151c00141c00131c000004000304001004000f04000030000930000230000b30001330000e30000730000948000b48001048000c48000344000144001014000f14000e14000d14000114000c14000b280007280009200007180005100 12 3 36 (.L 7 0x144004c44100130000c440043301443301003300 17 1) (.X 14 0x5030100730040f3011cf30104f30101030000f3000073000013004033013c33011c3301043301003300 14 16 17 (.L 13 0x114014c04104e30100c14015030101014000e04000e30030e40114e401050381310381010380 5 1) (.L 13 0xf1c03ce1c100e1c01c338100338000f3800c13813c138100e0400d03813d0381050381010380 7 15))), by decide +kernel⟩

lemma c1_1m4_1m4_3_3 : Ce 9 8 1 5 280956425495841 Gc1_1m4_1m4 3 8 :=
  ⟨14, 0x6140620852105280512461965117614861462103614851106197511, 0, 0x101084040, 0x0, (.L 83 0xc00000b30100c00000630100b3000063002c230118230100c08030a08100a08028408100408008910100910010524100524000608000408024214118508110508100508008b14100b1400060002c014118500100500018100114100100500014900130900100024024b00100b0000012c100b04110c2411422c10052401422412c908130908130928100508000b0401410812c204124200104008110614100204000a24000024000908000614000b30000630000c28000b00000b24000c24000a24000d24000610000510000c10000a10000910000b08000a0800000800090800000820001c00081c00060400050400000400020400040c0 0 12), by decide +kernel⟩

lemma c1_1m4_1m4_3_1 : Ce 10 264 1 5 281025144972577 Gc1_1m4_1m4 3 8 :=
  ⟨25, 0x3621961485216211361462104621752165210620061495289510062105139521051276148614951146196511851106197511, 1, 0x101084040257249196, 0x9802, (.L 148 0xf0000163c10163c05823c10023c03cc08100c3c03173c10173c000f0005c73c13073c10073c10073c03c51c10073000853011c53010173000173c00071403055c13c55c11d71413171410171401495c10172400000040070000161801c60015801810001800021812455c114830100c20020230114230100230030d0812415c100d08034a0813c800100228028b0810160000002005810011c10012010011810011d730121730115730101720000c2005c52010452013052010052013c814105600118258101714000c1402050815c21413021411482410022c00021800090400015800012005c10813410813010812c108128108118108124204158204120204114204100204004008100c28000b2800152c00185400126030124000160000114000090800011400095830094430092000022000002000081400073c000f20000f4c001854000908001504001704000d0400020400025800171c00011c001730000d3000013000073000163c00020000010000160000152c00012c00144c000f4c001240001140000920000f20000e20000d28000128000c28000b2800091400021400001400081400011800071800000820001420000c00040c0 0 15), by decide +kernel⟩

lemma c1_1m4_1m4_3_2 : Ce 10 136 1 5 281025144972577 Gc1_1m4_1m4 3 9 :=
  ⟨15, 0x952105120614751146196511062096140528361476146210951106198511, 0, 0x101084040, 0x0, (.L 85 0x800000e20100800000420100e2000081003822011022010080802060810060801830810020c008d0c100d0c00c73410073400021000020c03421c11070810c708100708008e1c10001000c41c100710100e1c01c038100700020d0011cd00100e0000003403810011c10013410011010011c238100734038d0811c234108d2010070800013401c108134204134200104008104e0013480c100e04004238120d18100204000810000634000034000234000d0c000e20000818000e00000e08000608000008000704000004000204000e34000834000634000234000d30000710000110000b00200b08200b24000a2400080c00070c00060c00050c00040c0 0 8), by decide +kernel⟩

lemma c1_1m4_1m4_3_0 : Ce 11 648 1 5 281093864449313 Gc1_1m4_1m4 3 9 :=
  ⟨32, 0x362195217511651146190614a511a521a5287510621165104510051206207521462165219614a510051376140621a61462103614052835105210951106198511, 1, 0x10108404024860935e, 0xa902, (.L 148 0xc24024130100130005130100c44030844100144001120004a44130a44120a44100a44045928100c24030824101928000920001120028864125920145920101920065820101820000000445204104048100048028004148100100d78005e00134078100028000d28130d28101924064124128744100178004278134278121960100108000034004008134200100148005948101948100234008834100834130834101920008b20100b20164b20124b2016526010016400426412c264124b30165244130b0410812c10012c11d428100c2c000b20000b2400092000152400157c000f7c300f3800012c000b24000a44001038000078000130000c2c00124400184030187830126000163020145800157c00016400026400006400126400126000142800144c00044c20040c00015400010800010000020000004800145800141c00157c000130000d30000278000078001d08201d00201d64201d70001c6c00126800026400006400126400126000196000012c00172c000c2c001428000128001628000728000d28000c28000124001524000b2400144c001244000744001038000f38000d20000c20000b20000a2000092000071800050c00040c0 9 12), by decide +kernel⟩

lemma c1_1m4_1m4_4_3 : Ce 9 128 1 5 280956425495841 Gc1_1m4_1m4 4 4 :=
  ⟨25, 0x619452862114620751165116210361432104614861985214510851106203510752105284210652105124621461936195210, 0, 0x182006040, 0x0, (.X 241 0x1124044524100444154444101114001110044910101510000910054f10124f10110724100724024f1c154f0011c03c11003c10052400003c00073c000f10024f1410053c11c53c11053c11ca3c100f2803cc28100c2800053c02853013cc14101114014044100c2801483012883010053c03c61410105405564010105810105803100412500415814010c60410060c000118005018100f1003c61014060010103000105800102400101800014000064030061004060410011811411811011810011801830411893c158100100830030120100c1402050410050411050413011411d23c13042010421810013003000412400410021800021001800812400811000810020000020c000c0c00830010430010800c13000c12400c10000c00c100124f5410021000831010431010432010080c00040c02070c10070c11070c10080400011400070c02070411470410c11c10011c00401c10011004401010401013001013122813d228118c3c11c42813c90010802410402411c02411402411002410015813004810801810431412050c10050c11c50c11050c13cc2410010c00052800050c000814000810000010000d20300d1000071000061000051000040c001030000c18000c3c000c10001024000c24000f24000910000528000a10000b1000003000093020002400165400074800122800142c20144c00020400170000020000110000010000081c00001c000140000040000830000030001030001758000158001858000218000018001018000c18000814000114000014000714000c14000614001754001154000c5400165400003c000c3c00063c00153c001148000048000748000c48000f4800024c00144c000828000728000c28000528000f28001228001124000024000724001024000c24000624000524000f24000810000010000e10000d10000710000c10000b10000610000510000a1000091000020c00080c00010c00000c00070c00060c00050c00040c0 0 23 30 (.L 3 0x175805805c1017000 22 23) (.L 30 0x105404015410015400435410150c00c254104c54140c5410cc54101054000c5400895410495414095413095410c95410952410152402515410025400115400015400150c00805414405410405410c0541000540557001017000 21 16)), by decide +kernel⟩

lemma c1_1m4_1m4_4_1 : Ce 10 272 1 6 281029708379681 Gc1_1m4_1m4 4 4 :=
  ⟨22, 0x3628562806287210371476218621071972115721372157198611761107209621071496110612471937196210, 1, 0x18200604020c5082d5, 0x5300, (.X 42 0xc2c10103010002c00012c154d2c100d2c00012c000c2c000c2c30103000103c00063c30060c00040c000d2c00091020092000070c00153400150000140000010000004c00121c00124400000800004000003000023000103000103c000d38000d2c00012c00002c000c2c000a2000092000070c00060c00050c00040c0 11 21 7 (.L 3 0x1500000b5410152c0 0 21) (.L 10 0x8001408101400001408000c50108c5010143010143000000040152c0 2 0)), by decide +kernel⟩

lemma c1_1m4_1m4_4_2 : Ce 10 264 1 6 281029708379681 Gc1_1m4_1m4 4 5 :=
  ⟨21, 0x71937147210962107209611071486210612762106283628562872115721372176118611571947196210, 1, 0x182006040206208149, 0x5300, (.X 54 0x230030008100218000200008018108600114600100600000118100b18124714120714100714000118000614000614300b18000b34000c00000714001134301130001030000f3000033c20040c000900000020000750001048001348001130001030000f30000e30000210000218000b18000118000724000b34000200000c00000b00000100000a0000060000090000072000002000071400061400001400040c0 8 0 5 (.L 3 0x8140140201000200 5 8) (.L 11 0x9000005241009140000005006200182201002200006200080201180201000200 0 9)), by decide +kernel⟩

lemma c1_1m4_1m4_4_0 : Ce 11 552 1 7 281102991263521 Gc1_1m4_1m4 4 5 :=
  ⟨22, 0x97210819a721381408208210681987213728672868218711971108140712a711821138210728581948197210, 1, 0x18200604020b30810d, 0x6300, (.X 45 0x10100100e04100e04000010038004110100134510130510100510000b10300e2c00153800135430131c00071800051000131c000744001140000918200a24001538001414000e2c000e0400131c000744001240001140000a3c000e00000100000534000034000530000030000b08000008000a2400072000071800051000011000001000000c0 12 0 2 (.L 3 0xc100100301000300 4 12) (.L 8 0x34000434100d1000000052c230100c080080301000300 13 0)), by decide +kernel⟩

lemma c1_1m4_1m4_5_3 : Ce 9 128 1 5 280956425495841 Gc1_1m4_1m4 5 4 :=
  ⟨29, 0x75106510061475118521461985113621861485100620361962110621462165116521621036140513852876140528752152104614451035100512, 1, 0x4420110402546091c5, 0x8702, (.X 124 0x1110010044144e00100138000038004238100238100238038c08100230008330138004145538100c0c03000c15974411574414541c13503c13560015005812405813000815020012420010000c00010c158d5c114d5c158060100c3810010814495010000c00420c10020c100224000124001424000e24000d3c00093c00074400115000112400113c00103c001544001540001538001138000e54300e30000d14000c14001814301800000200000030000010000058001124000e2400093c000038001958201934000034000058000d5800132400003000020c00010c001c4c201c6c00026c000744001544001744000204001540000750000250001150001800000200000100000068001734001134001034001934001858001758001158000058000d58001538001138000038001424001324000048000b4800113c00103c000d3c00093c000230000030000e30000d14000c14000b2800092000071000010820011000061000001000051000020c00010c0 15 0 6 (.L 29 0x111001074410074400071004451c11051c100714000000501850061650101458050958101624058024110044101644101158044f58124f58144d0010110000003400002400163c044f00134f00124f0015803c10003c0 4 17) (.L 9 0x124004e24100124000e24004024138024100024024f0010003c0 9 1)), by decide +kernel⟩

lemma c1_1m4_1m4_5_1 : Ce 10 272 1 6 281029708379681 Gc1_1m4_1m4 5 4 :=
  ⟨32, 0x56108610761086110721971407199610061396280714371407207210961187140628761156283628571972116210862196217621472157213721461036100612, 2, 0x50201404025a1c94082043480cc, 0x98025300, (.X 178 0x1400411000410c00411003010c030104020139a4010513812440c10471812090414490412c90413890411890410013013976811470010c70010401c11481c10c81c13910011c04416804415c04410092c02462c10062c13c62c10462c16820015c200134200100108130a0c11462010c62012461010061013995c10493c138a6410025c001a5c001718001704001714001b5c000a6c000a64000e5c001b5c00195c001714000a0c00050c00040c001760000b1800171800061400041430040c30061000060c001e60201e7400094400083800081800081c000718001f74000234001104000204000d0400090000002000000800001800004400072030001c00093800093400093000017c200108200904000a0c00000400001400001000000c00004c001348000900000920000020001e74001f74000944000044001e40001d4000001c00081c00111c00093c000a38000938000038000838001c44201c38001138001038000b38000008000a6c001068000e68000268000a64000e64001b64001b5c001a5c00195c001760001758000918000018000818000718000f18000b18000054000934000034000234000a30000930000030000d3000004c001448001348000904000004000804001104001004000704000f04000e04000204000604000d04000c04000014000814000714000614000910000010000b10000610000a0c00090c00000c00080c00070c00060c00050c00040c0 1 23 4 (.X 7 0x65c10171801805c10005c00015c11815c1017040 5 0 7 (.L 3 0x171405c0141000140 5 23) (.X 15 0x90c02410c13010c10010c00c50410011400421412400c13000c10400c10021400c5001080141040141000140 1 12 6 (.L 16 0xb1002cc10100c10030d10100d10000000400c0c00c930100930000b3002413012c13012cf04100f04000b04000c040 4 11) (.L 22 0xb3403492c10092c00002c02442c10042c12c110100934000b3400091000001000011002443412c434124d10100d10104d10100d10000000400c0c00c130100c040 13 11))) (.L 21 0xe0403900410103800100403884010484010084000000450403810076801d16810116806974410003800115c03970014405c10005c00015c1397041017040 1 14)), by decide +kernel⟩

lemma c1_1m4_1m4_5_2 : Ce 10 264 1 6 281029708379681 Gc1_1m4_1m4 5 5 :=
  ⟨30, 0x371496215719861157217610861037217611721157147210072006289611871436107621862162109628072107199610971406130714561046100612, 1, 0x50201404024570938b, 0x9802, (.X 134 0x64001904000264104264100264064c0810023000933011145415152c11403c11003c154810100c4c03004c150538150414164004100c6413c07010004c01420014c200110200130008100108130108101a5410014c100f68130d04150710130a34155420100210001910000510000110000810000e5000085000075000055000081000071000151000141000165000191000061000195830193000171820185c00152c000c2c000f2800006400006800003000002800000800026000024c000004000204001304000d04001c2c30007000003c000f68000854001a3c201a54001550000044001244000f28000d08200d04200d28001d4800000800007000003c001c3c000064000260000e60000f6800081c000054001b54000854001a54000214000e14000030000230001930000d3000152c000c2c000e5c00185c001650000e5000085000075000155000055000024c000004000204000d04000c04001304000044001244000028001028000f28000e28000d28000528000c28000b2800091000081000071000061000051000000c0 4 0 3 (.L 24 0x1428050e28100e50000e28050b38128b38100e2c000000528050151500150528101c14000528070f14128f14100f1401443c100054000050000f1005440015040013c0101000100 10 20) (.L 7 0x19100641101019100001100640101040101000100 4 25)), by decide +kernel⟩

lemma c1_1m4_1m4_5_0 : Ce 11 552 1 7 281102991263521 Gc1_1m4_1m4 5 5 :=
  ⟨34, 0x82103814a7109710082168199711871108190713a72898148710a81467280820a7113710072808146821a721721067104728872158218211482197213821571047100712, 2, 0x5c201704025430958420d4c8149, 0xa9026400, (.X 243 0x6066814502810c02411c12411412410c40011c004114004124100170b04104c20101c2c00487012c870100d1413c81c13081c12c81c10081c119a10104b3c108b3c144b40165b44125000124b0010c81016c664168664159918151918100834159d18151d1810100000014012460c15987415187410403015004413004416910014422811022810183c06123c10126006004813c048119960114d70100f0804400813c008110008130008160200164200150200128200100108119a6c10180400182000185800181c00185000180800187400167400147400181800191800161800141800067400071400070c00060c00050c000534001c2000081c000d1c300d14300d0c30083400080c000810000468001000000f00000400000b00000200000a00000830000c10300c0000186400182000181c00181800187400186800182c00194400114000112c00110800112800116c001200000800001100000700000500000d00000400000c0000000c00187c00060c001e7c201578001168000668001b44201b68000100000108001528000228001028001024000b08000b24001200001a0000128400218000187c001864000120001c2000014c00185800195800165400081c00014000114000123c00013c00083c00073c001850001950001918001618001418001c14000714001678001578001c3400083400053400116c00066c001974001674001474000674000810000130000830001130000730001968001c68001168000668001b6800046800182c00012c00082c00162c00112c00072c00100420100820102820102c000f2c00142c00042c000108001908001108000f08001408000408000c08000b0800185c001628001528001128001028001428000428000228000124001324001024000624000b24000224001200000100000800001100000700001000000f00000e00000500000d00000400000c00000b00000200000a0000090000080c00070c00060c00050c00040c00000c0 5 19 12 (.X 9 0x1c32410072400090c01c52410c52410052400000053454c1013140 0 24 5 (.X 20 0x486013c86013086012c86010086012016013c16013016010016010180400182000183c00183000182c00406012006013c06013006012c0601018000 9 1 6 (.L 14 0x20000870010070000181c10181c00070806011c10811c10070801c90810011c01c9041081241001240 0 2) (.L 27 0x20000070811cc08100c08008730108f1c10073000070003d81c13181c10181c10181c00073c00070806011c13c11c10811c10011c060b1c104b1c108b1c10072c01c92c100b2402c12410013c0001240 0 2)) (.L 38 0x62c00062802d61812961810161800162c00162801845812c45812845810161000000450062802c01812801811990011942c11942810143000142c00142803115012d150129150101150001164151944101944044064165a00119a00101900000600001a000658001198001698001018000 11 6)) (.L 14 0x1c34071334101334000000401c4c07014c10014c00052400454c17054c13454c1053141253141013140 13 28)), by decide +kernel⟩

lemma c1_1m4_1m4_6_3 : Ce 9 8 1 5 280956425495841 Gc1_1m4_1m4 6 8 :=
  ⟨20, 0x46193621361486140619761446216521062062106511621175210528852175118511821105127211, 1, 0x541095040250149387, 0x8702, (.L 164 0x81c020b1c100b1c01c42c100b1001052c100b1401432c100b0c02c60c10060c018a0c100a0c00c128100a04028e04100b20020e2c104b38100b38000e0402c338104338100a0c000e0c02900c13900c10100c00c54010101400000040073801c83810083802043811c438100e1003901011c538100538039014114040114340101010010140101000040100101004040f04140f14100f1400100c01433c10433c140f0c100f0c00c13c12c11c11c40413c40410040412c110100f0400011003c004110004100b2002c020128e4013c00c10000c00010c10c11410081c02001c10070001c50010050000041412091c10050000021410050800000401410810020412091013c91011812c10012c10c12c128b0410431010040c138f2012483c10083c11083c10083c000838001220000d48300d3000091c00073000071400051000060400070400051c300504000004000f0c00010c00011000040c000b38000b0400040c200910000b2800062800094c000920001220000b18001128001028000b2800062800091c000b1c00093c00103c00083c000b14000714000800000700001038000838000a38000f38000730000d30000508000008000b04000604000a0400070400050400000400020400091000081000071000051000001000060c00050c00000c00010c00040c0 7 8), by decide +kernel⟩

lemma c1_1m4_1m4_6_1 : Ce 10 264 1 5 281025144972577 Gc1_1m4_1m4 6 8 :=
  ⟨17, 0x46197511961406208521052875219521621006196511361486147614821105127211, 1, 0x54109504024e2490ca, 0x9702, (.X 92 0x1870c134028100028028c00100c00000f3013411813410010810010023c03413c10813c100f04128f04100604000f0401800413c004120310114310100c00000230100c0800022400000403010812c10812410811820410020413c20410013410813412c134104d2013481412c814100c3c000c28000628000c04000004000f04000b04000a0400093030092830012400082c000604000d04000d0c000b04000124000834000d30000718000600000814000d14000c08000708000608000008000c3c00063c00003c00023c00064000082c000d2c000d28000c28000628000028000f28000810000e10000510000804000d04000c04000004000204000b04000a0400012400080c00070c00060c00050c00040c0 1 4 27 (.L 65 0x71801cd18100d18000728018a3411cd28100d28028f34100d3c03cc34100d30000d1c03023411c23411cd08100d08034b08100d1c01c334100d0c03410c10022c00852c10052c02cd14100d1400050803411410811411480410080400050400010c02040411440410c404100508000404014408104210100210008910110e24100e24000000400a0c02860c10060c018f0c128f0c100f0c00c43c10021000801010c428124138100010000f10000a1000011013c1101281101241101384041004040 6 7) (.L 3 0x100001101004040 4 0)), by decide +kernel⟩

lemma c1_1m4_1m4_6_2 : Ce 10 136 1 5 281025144972577 Gc1_1m4_1m4 6 9 :=
  ⟨29, 0x6206210361445103510052852107521751195216510751005139528961495100619651176143621851106214619621165214621921105128211, 1, 0x54109504024e4c9295, 0x9702, (.X 188 0x4c83814c238134e08100e20020138134e04134f0810813c13904c10104c000f0804c24013d00813500811505810100800105800104c000f0400814015814014c14013d004101004000134040704134704100e04040c04138c04100e0800021c004230140c0813cc08138c0811cc08134c08100c0800011c000134008130140c0411cc04134c04101614054158114158128e34114170100c04008530104530128c14114808100220054804114804108120100120020004114004114c40128714114654114b2012901c155420100f0400010007010813c20412020410020411c204114204130d3c10024c00814c101518054b1811845417122813103411d034149b7010103800102800103400101c000a1c001014000c14000a1400071400091400041800032430040c00103000105800101c00101400152c00151000084c001504000158000120000100001034000c3400135430014c001c04001c2800122800113420124400015800142000014c000b1400091400061400103c001b48001264001030000f30001038000c3800152c001b70001270000f08000c08001504001c04000204001b68001028001228000c28000e28001058001864201858001758001558000158000a58001550001420200b50001510001520000b2000022000142000020000010000080000024c00014c00084c000c1c00021c000a1c000b18000418001244000a44001034000f34000c34000e34000a34000c14000b14000214000a1400091400081400001400071400061400040c0 19 14 18 (.L 37 0xd14015c34101c34034e70100e70001c14038a70134a70114a70101c28070128100d14014c34100a14014d28100c34030734114734100128028d04100a34000734000d1400423412823411c234114234100e70000e34000228070238134238128e08134e08100e08009338100e4c0 5 13) (.L 9 0x1614058a14100a58000a14059528115528101528000000500e4c0 5 22)), by decide +kernel⟩

lemma c1_1m4_1m4_6_0 : Ce 11 648 1 5 281093864449313 Gc1_1m4_1m4 6 9 :=
  ⟨26, 0x3510362145100513a5217510621106213614651076140619a510a614462146195210621006206511652105287521921105128211, 1, 0x54109504024c5493c3, 0xa702, (.X 161 0x45048149634101240041748100234008134100134035604130e54158e04134e04100e54004238154238134e08130e08100e08000134008138134e0410160405920413930810d30010125c04895c10814c11014c14c60413860414844413504410074804841c10121004c11014811010094804812414ca0c148a0c100a0c00c628101204004e48100e0400011804410014c00413800411800410c52810000400020414c20414820411820410811c11011c10494413ce4c10133811933813c81c10472010111001c84411084410025400815414503c12103c14491012934810125800133c001348001338001360001634000e34000b60300b14000a1400103400143420105000060c00050c001360001318001328001228000110000f4000174000114000150c30015400102000081000195c20192400004c00073c00133c00134800095c001338000f38001238001638000008001308001208000e08000004000904000704000204000944000744000f44001360000018001318000e18000218000118000f40001740001140001634000e34001134001034000154000f50001050001328001228000628000720000f20000120001120001020000f30000e30000d30000b14000a1400091000071000011000081000000c00070c00060c00050c00040c0 4 8 19 (.L 36 0x73c03cc1c100730000d3001c23013423010023000953010153000000043c70c130d1c10073400070c03521c10d21c100f0c00c03c10003c03d10010074803d11c14911c13511c10074400124400113400014411c1441481441341441001440448041001200044201008100 15 7) (.L 18 0xf1001133c10133c04c33c11033c100f0c000000501530054230100230030f08100f0800873c10073c01c43c100f1003c8101008100 4 15)), by decide +kernel⟩

lemma c1_1m4_1m4_f0 : Ce 9 136 1 5 280956425495841 Gc1_1m4_1m4 7 0 :=
  ⟨31, 0x3614852806207521351005285210051286198510652146218511852182110513461462107510451065103621061906214619361975116511721176146211, 5, 0x5574155c249045209b10848420444b5d1697186606158, 0x87068701870343054304, (.X 242 0x75c05d91c10076401c064101900065800101a5005096810096800092c00180006982412d824100960100564000960065814124560100560000000561424125b5c125b1015186810c01c100660061b1810866c10066c10066c02546c11946c164d38121e3413de3412044816995c12d95c16986412d86410851816c614165770104d7015dc34120e7813ce7811125c10d25c14125c16c318108024141244108014104014178f20134f2011483c10c83c149744124310120310114310100310120a3813ca38134a0412012813c12811002010c02013c80010480010093c001a3c001e3c000e3c000f34000f50000f2c000f04000f2800073c00081400071400053c000504000800000700000f0000010000091400090800090000095000065000132430144c00093c00083c00073c00053c00183c000f0c000f50000f00001b0c001b50000f54001c04001a5c00195c00185c001b5c00145c00172c00116c30115c000838000e04000828000c54200c28000128000848001210001c5c00095c00125c00115c00045c001b5c00145c000714000e2c000b28001a2c00183c00182c00070c000d5c00120c00044820040c00035c001c5c00060000050000030000092000081c000914000814000714000614001c64001a64000960001a2c201a60001960000878001244000838001e3800091000051000121000191000083c00073c001c34000834001934001e34000e34001c6c00096c00186c00046c000f7400090c00080c00070c00060c00050c00120c00190c00040c001b0c000950001a50000650001850001b50000908000608000508000408001b08001c5c00095c001a5c00125c00195c00185c00115c001b5c00145c001a2c00192c00182c000e2c00172c001758000f5400144c001240001140000240000904000804000504000e04000f04000d04000c04000828000e28000d28000c28000b280001280009000008000007000006000005000004000003000002000001000 25 7 20 (.L 48 0xf2c02d73c10172c03da5c12da5c100004401a3c06973c101a5c06895c13c95c12c95c10095c05cf2410093c02583c15d83c16943c16143c15d43c10183c000f5006173c15173c100f5c05dc3c101c3c03c870101c20070d20170d3c100834000f3402073413c734101c20001c3c02077013c770100f5c07171c13c75c10073400075c07191c13591c15d91c1007640 11 15) (.L 117 0x46c06dc10101c10071910101c6c06c570101910010e64101938000e1006573811173813815c138d5c104d5c101c1401417015dc04100e5c000d5c001c0403815c13415c171704104f1410053c015b3c100f6c03c26c100e5c07171016d71013845c100f0800020000045c00170403d70816d70810170811025c10425c10025c10020400025c03d05c10905c10001050174005d14010020400114005db08105b0810000c400204004908100904008424104424100504004414101b08001b0400806c10406c10010005c40010440010096c00056c001b0002486c11486c13c86c10486c10086c10086c000910000510000e1000040400040006c42012481011481013881010481010081010081000000850084804972012035c10035c100f4000085c00035c00170004173c120f5c10cf5c100f5c100f5c05dc3c171914114364101c3c07193c15d93c10056400193c00190c01476413c76410c7641007640 27 4)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1_1m4_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 1) (hb : i + 4 ≤ j) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1_1m4_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1_1m4_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_0_3 H0 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_0_1 H0 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_0_2 H0 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1_1m4_1m4.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1_1m4_1m4_1_3 H1 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1_1m4_1m4_1_1 H1 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1_1m4_1m4_1_2 H1 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1_1m4_1m4_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc1_1m4_1m4.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1_1m4_1m4_2_3 H2 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1_1m4_1m4_2_1 H2 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1_1m4_1m4_2_2 H2 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1_1m4_1m4_2_0 H2 o o'
  have H3 := snoc H2 R2
  have R3 : Tru n d b i j (Gc1_1m4_1m4.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1_1m4_1m4_3_3 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1_1m4_1m4_3_1 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1_1m4_1m4_3_2 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1_1m4_1m4_3_0 H3 o o'
  have H4 := snoc H3 R3
  have R4 : Tru n d b i j (Gc1_1m4_1m4.getD 4 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_4_3 H4 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_4_1 H4 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_4_2 H4 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_4_0 H4 o o'
  have H5 := snoc H4 R4
  have R5 : Tru n d b i j (Gc1_1m4_1m4.getD 5 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_5_3 H5 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_5_1 H5 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_5_2 H5 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_5_0 H5 o o'
  have H6 := snoc H5 R5
  have R6 : Tru n d b i j (Gc1_1m4_1m4.getD 6 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1_1m4_1m4_6_3 H6 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1_1m4_1m4_6_1 H6 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1_1m4_1m4_6_2 H6 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1_1m4_1m4_6_0 H6 o o'
  have H7 := snoc H6 R6
  exact gf e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_f0 H7 rfl
def Gc1_1m4_1 : List ℕ := [129767388074512, 129767388029184, 129788861772561, 129755257164288]

lemma c1_1m4_1_0_3 : Ce 8 0 1 5 281437461832993 Gc1_1m4_1 0 4 :=
  ⟨17, 0x46204614361906147521751106200512621036146521651146194621452836213528, 0, 0x203088040, 0x0, (.L 54 0x61001901010064000101001834011034010100c040f0c10033c03c00c100300000e0c10033814020c13c20c10020c00c00813c20010030000010c10003800c138100138100e0400033800030400030430060c000610000630000c24000b24000a2400063000024000060c00052c00023c00103c000200000f00000338000304000004000e04000828000d24000c24000b24000a2400081c0006100005100003100 4 6), by decide +kernel⟩

lemma c1_1m4_1_0_1 : Ce 9 16 1 6 281442025240097 Gc1_1m4_1 0 4 :=
  ⟨27, 0x62856110720071486210612572157198611761146113719476176214610621036103761721047143760576137144721462837213628, 0, 0x203088040, 0x0, (.X 209 0x432810022402890c108324100324024a0c100910000510004d10124d10114d1012d510100d1000011000151003491010491015491010091001072410091c004a1c124a1c10091c004e1c124e1c11ce14100b04004e2c100e1c02ca38124a3811ca38100214000614000e04000e14000e14200e28028338140338118338104524100714034a14124a1411ca14110a14100014000a14000510000314128314118314110314124a08100234000228000218000e0c00031400031003430812830811830813820c11420c11020c10020c03400810c008124c08110c08100d10034b10104b1010cb10100a04000a0c034a0010402810c02810552c110b54134b28164d24105654124a30110a3010000c000f0c118f0c10033c100d64065334104d5812d40c10000c00010c10003c00013c10c13c12cd50100e0400012400013c000114000e0c00010c00033c000314000350000d4c000d04000d0c00140430140c300d50000228000c28000a1c000b54000154000954001634001654000a30200b28000b10001854000b54001654001254001244000238000200000230001a2c000e2c000234000034001634000b34000d4c000228000e28000028000c28000b28000d28000e04000004001604000b04000d04000e0c000b0c000d0c00010c00100c001364001064000224000e24000024000c24000d24000a24000124000324001820000e1c000a1c001854001754001654000b54000154000954001254000b50000d5000035000134400124400013c00033c000118001018000718000f18000214000e14000014000d14000a14000114000314000914000714000210000c10000b10000a100009100008100007100006100005100 5 6 16 (.L 21 0xb1002c610100b1800061002c118110118100118000610004a18110a18100a1802871810471810071801ce18100e1803851812851811c5181105181006140 4 11) (.X 25 0x24340140638124018100018000918100918024d1810100c04060c100218134218124218100218000e18000d1800031800851813851810051813451810c518124518100e180003180006140 9 16 4 (.L 7 0x101c01ce40100e4000101c03894011c9401010240 7 16) (.L 6 0x10180019403019240189401650241010240 6 16))), by decide +kernel⟩

lemma c1_1m4_1_0_2 : Ce 9 8 1 6 281442025240097 Gc1_1m4_1 0 5 :=
  ⟨21, 0x72057200628071406127210371447198611862176117621571962103610571456105721562847214628, 0, 0x203088040, 0x0, (.L 61 0x92002532010132400132002434c12034c10130c04c50c10031401400c14ca2010132804cd2810133400000c04c334100d0c10d31410003400013410c24c10020c00c00810000c00010c10041410010c000d0c000304300324000920000b2400051000102c00061020071800130800020000000400013400105000010c000d0c00143c00131400001400102c00121c001044001030000f38000d28000c28000324000b24000320000a200009200007180000100005100 8 9), by decide +kernel⟩

lemma c1_1m4_1_0_0 : Ce 10 40 1 7 281446588647201 Gc1_1m4_1 0 5 :=
  ⟨26, 0x68213710381482105814471058206870871168190728972167287210971108200814071258708721481948715821572848214728, 0, 0x203088040, 0x0, (.X 102 0x73401c33410021c000d0c01c30814c20c13420c11843410130000044c10c44c10131004d51010151004c21015421013421010021000831010020c00130c00040c00800c14c00c11000c148610134818111454134c2010000c00050c11023410c23410050000011410064804901810000c00010c134e1811000813483810050c00010c00190430190c30191800064000060c000c20000e18000e20000620000a20001550001628000c20000e20000b2000024c00131c000254001354000234000e34000e18001918000d18001850201830000d3000165c001628000210000d10000610000504000748001550000450000200001300000d00000400000100000b44000640001240001140000c3c000e20000d20000620000c20000b20000a2000092000070c00060c00050c00040c00010c0 0 7 17 (.L 12 0xc00070c10070000070c00131c10d31c10131c04c21c10021c00801c14c01c1007000 3 0) (.L 17 0xd1803471810073400071800121c30044801841c14871010071001831c11031c10073400070c03401c11001c10c01c1007000 6 13)), by decide +kernel⟩

lemma c1_1m4_1_1_3 : Ce 8 0 1 5 281437461832993 Gc1_1m4_1 1 4 :=
  ⟨15, 0x752165210620061405280512361962103614751146196511462136215210, 0, 0x202008040, 0x0, (.L 23 0x4000804100800000220100804000808000204300d08000e34000e24000808000d08000930000c1c00092c000a0000020000091400080400000400071800050c00040c0 1 0), by decide +kernel⟩

lemma c1_1m4_1_1_1 : Ce 9 16 1 6 281442025240097 Gc1_1m4_1 1 4 :=
  ⟨16, 0x8611072072103714572107140612762186210628371976115719472137216210, 0, 0x202008040, 0x0, (.L 26 0x4000504100500000214100214000504000b08300b04300b2000081c00091c000e2400093c000f10000e34000d30000b2000092800091c00081c00021400020000060000050400000400040c0 1 0), by decide +kernel⟩

lemma c1_1m4_1_1_2 : Ce 9 8 1 6 281442025240097 Gc1_1m4_1 1 5 :=
  ⟨19, 0x8621072056283628062886115719761176213721721107197210371406120714572147216210, 1, 0x20200804020240824f, 0x5300, (.L 36 0xf0000093c100f2400000054000812410010020413c824100124000824000108000204300224300a08001228001210000d10001228000444000644000f20001000000f00000100000e00000d2c000c2c000a0800010800000800012400082400002400081c00061400040c0 0 15), by decide +kernel⟩

lemma c1_1m4_1_1_0 : Ce 10 40 1 7 281446588647201 Gc1_1m4_1 1 5 :=
  ⟨20, 0x8140712972107286728971168198711082038148210872137286821821108193821582148217210, 1, 0x2020080402063c80c7, 0x6300, (.L 43 0x70000031c10070c00000053c01810c10010001800021811c50c10020410031400030400020400060800060c300608300604300818001120000f00001148001348000b48000e48001120000700001000000f00000300000e30000d30000b24000a240008180000180007140003140000080006080005100003040000040002040 0 7), by decide +kernel⟩

lemma c1_1m4_1_2_3 : Ce 8 0 1 5 281437461832993 Gc1_1m4_1 2 4 :=
  ⟨27, 0x51376197511651146197528761405284510751062100620762036194651621106193651362165210512351052107521461436144621, 0, 0x482012040, 0x0, (.X 244 0x1500000058058400158010100010000d10101654101558001524058154124154101558001504058454104454101510055110101110010344110e54100e10000d1003881013481015510410110c04420c10c408144210155130101528055128101128044c28100c28029430101430000c44050230144230150c08120c08100d10000420038910134910120910101430000c44000c28000c08000c20000e24000920000930200910000c0800022001022413090812090810091000090800922414450c10850c11060410122402414814520410060400120400110400090401870414870414470415870412470410070400050c04451c10451c10471410c71410074800074400071400021000020c04821c14421c11421c11070810c70814451011002011460c12454814521410472412915410070800801c11070014861c11461c14420412420412944414850410161001075810070401c40412403414931811531810531814844c11444c10444c154b20138b20100908044214124508110508115208111208100834124834100e2c000e20000d20000c20000b20000920000034000020001408000c0800110800002030070000075800120800121400050800071800131800070c00060c000648000614001244001114001108001104000b2000061000121000111000054820051000040400063c00103c00060c001568001538001a3800071800131800066400066000070000074800134800064800003400185c00143000152c000e2c001544001444001244000758000058001758001528001428000c28000b28001128000714001314000614001214001114000724000e24000024001224000d24000c24000524001408000008001208000c0800110800050800071000131000061000001000121000111000051000091000021000100400120400110400050400090400020400040400063c00103c000e20000020000d20000c20000b20000a2000092000042000070c00060c00050c00040c0 8 21 12 (.L 12 0xc080315081015080089541015300015240015080308541248541088541255201015200 2 12) (.L 9 0x340355001015000015340015280008541348541288541015200 13 0)), by decide +kernel⟩

lemma c1_1m4_1_2_1 : Ce 9 16 1 6 281442025240097 Gc1_1m4_1 2 4 :=
  ⟨20, 0x86210719861136285628721137213610762176115719061207140720721062100628471437145721, 1, 0x5420150402003c8350, 0x5300, (.X 65 0x434034c10100c34034b3012c830130420134810100830000b3002023012c230100808034b20108b20100b0800802c140e3413ce34100424010b24100e34000034300b00000b34000b2400132c00082c001320000e34000810000830000834000818000c0800061400103800132000132c00082c000e48000844000a44001010000810000b10000e3c00043c000818000b00000830000b30000430000e34000834000b34000434000008000c08000b24000a2400002400081c00011400061400040c0 15 4 7 (.L 3 0xf3403443c10043c0 13 15) (.L 8 0x1010010d4010103400000050093c100f2402443c10043c0 4 16)), by decide +kernel⟩

lemma c1_1m4_1_2_2 : Ce 9 8 1 6 281442025240097 Gc1_1m4_1 2 5 :=
  ⟨24, 0x71987198621062872115628371436283610372176216210561046104761571986117611061272100720571447145721, 1, 0x542015040200488390, 0x5300, (.X 136 0x4000b04100b00000d2c100d08134c08100230030508100508008d14100d28108a34130038144b48134b48148a14108a14100a14015528100a54028d54149534144f2c134f2c124204114d20134c3c154c28114c28134c28100b3403422c101134014c44134c44100a34000908034228124a08130a08100234008034114d00130d00149338141338148554104a2c108b28101338000938000e00000834000038300d00001534000534000530001514000b08000b28000a48000a08000b3c00123c000a14001338000714001514000534000500000c40000f2c200f28200c3c00071800050c00040c000b2800174c000b48000a48001348000a54001254000a14000714001214001514000a24000b44001244001338000938000558000b08000a08000834000b34000a34001234001534000534000a30001530000530001130000e30000230001430000d30001340000c40001110000b3c00123c00113c000d3c000c3c00103c000800000500000900000e00000200000d00000c00000b04000a0400090400020400000400081800071800050c00040c0 2 14 12 (.X 5 0xe3c03cc38100e30030238100e080 0 18 18 (.L 5 0xc40030e40100e400000005012000 16 12) (.L 26 0xe40038c40100c40030f40140f38140e3c100e40000000501200000848100e3c03923c10123c03d148101244044d481008480012440205481445481012140012340200481140481340481012000 16 14)) (.L 16 0x204008904100904024004124a04104028104a00100a00000900028200124200100908000200024e08100e08100e080 1 2)), by decide +kernel⟩

lemma c1_1m4_1_2_0 : Ce 10 40 1 7 281446588647201 Gc1_1m4_1 2 5 :=
  ⟨23, 0x97118711081408203728672847100728681938214871721037100712872197218211081982103814581448146821, 1, 0x602018040200448352, 0x6300, (.X 84 0x400420010080810902012c034120b0810022c02c908109024100908000940008824140824140920140f2414863410084003100812d008120240100e2c02c83810080800802012c800140b3c100634000c34000d00000e2000003430080000081c00092000092c00093c00094000024000091c001624001654000a40200b2800091c000648001624000e20000920000e54001654000c4000094000084000024000094c000950001310000634000c3400122c000c2c00092c00082c00022c00102c00112c000d2c00093c00103c000b3c000e00000c00000800000200000d00000b00000c04000204000004000b2800091c00081c00061400040c0 1 12 12 (.X 6 0xd2c034c2c12c230100c08008130100c040 13 18 8 (.L 3 0x122c02cd481012340 11 18) (.L 14 0x112c044e2c100e2c03802c138b00100e4400112c000b0003804412c04412d1001011000000004012340 11 17)) (.L 7 0x200008c00100c08000c00008130100130100c040 0 2)), by decide +kernel⟩

lemma c1_1m4_1_3_3 : Ce 8 0 1 5 281437461832993 Gc1_1m4_1 3 4 :=
  ⟨22, 0x614062062103614461465214621521005280513752875214619062175113621761465116211451005123510, 0, 0x1080040, 0x0, (.X 91 0x13c00003c00423c10023c10023c03d00810024000914010023c00913c13011c11411c10c41c11c12811ce0810c42814503c10103c10113c03c14410104403d00414414010014010014400404411c108140108130204114204104008108530100530100144004244100244100230000c00000c1400083000080c00050c00060c000f1830103c00021c000738001028000a1000014000011c00013c00110000012800020400140400021c00011c00024000014000023800073800083000015400144c001348000244000200000100001000000008200e0000110000012800072800102800013c00103c000214000c14000014000e34000c2c000710000a1000091000080c00070c00060c00050c00040c0 0 12 25 (.L 16 0x50c00ca14100a1400050c02871410c714100714014c1c10073001c13011c230100230000130008030104030100c000 3 5) (.L 7 0xc3c03c130100130000c3c00403013c030100c000 15 12)), by decide +kernel⟩

lemma c1_1m4_1_3_1 : Ce 9 16 1 6 281442025240097 Gc1_1m4_1 3 4 :=
  ⟨29, 0x72117611571987190721071906138628861087147610072086213719721037143628861156105628762137210628572147216210461006123610, 1, 0x10800402052481cc, 0x5300, (.X 188 0x5934414dc6c11c13010c81010c51c14c12c15812c16d75811011813181c10065805911810134400164402c14414c14411814415814412010814c20415820412010011c10011010012c30812030810c814120300100b0802102c10902c12db2011906812043c14ce4410403016d64c14000810400812073c11073c12c14010014010814011d00411100413924c101068041b6811c84016884011084014d77016dc5c100318124318101458001358000058000858000258001610001858001c4c001c60001c5c001c1c00181c000f1c000f1000071000071400081c00086800051c300510300814000810001344000b0c000804000604000204001b4000102000100400014400010c000b08000b04001004000804000704000204000110001b58000958000858001758001858001610001348000e4800014400020c001c6c000b6c00144c001c4c001b4c000c60001c60000b40001b40000c00001000000b20001b20001020000020000f20001c1c00181c00101c000f1c00081c001b68000868001c5c001b5c00135c00185c001338001018000018000918000818000b08001308001008000008000808000814000714001a14000c04000b04001004001904000004000804000704000604000204001458001358001858000958001758001654001448000a48001348000e48001044000e44000644000144001010000f10000810000710000610000110000e34000c0c000b0c00002820000820000c00090c00080c00070c00060c00020c00050c00010c00040c0 22 8 22 (.X 23 0x18058104058100058000658000158118158100158004b58100b5805932c100b4c02db4c101b4c04d46c10146c05166c14d66c12c85816c8581008581188581048581008580 4 2 13 (.L 5 0x16100581101001100042101002100 4 22) (.X 23 0x1883c100f20000f1802033c11833c13001c100f0c03c40c11c40c13c41810001c00061000040c01c40011801010c01011811010c1101000100001100002101042101002100 6 9 19 (.L 5 0x93c00095803c6241586241009180 15 9) (.L 8 0xc0c00c730100c1c000000515a241009680686241009180 3 12))) (.L 21 0x134404db44101b4406d044101b4c06cb4c10104406cb44140b44100b4c000b4404d62c14562c100b5802c15812c2581002580001580088581048581008580 17 19)), by decide +kernel⟩

lemma c1_1m4_1_3_2 : Ce 9 8 1 6 281442025240097 Gc1_1m4_1 3 5 :=
  ⟨23, 0x57190719862806133610721086108714761006280714572162100720761186113714571476218621561006124610, 0, 0x1080040, 0x0, (.X 106 0xb04000b0000422c10022c100b0802c40810040800851012153c10042c12c40414c11c100f1c01c53c10130004c60010130400011814c60410031011010810400810064c00051000060401c11411011411850410050400401410064c04ca18104a1812d54c10050400421410021411c10c10010c100b1000080c00040c000b04000a0400040400020400010c00151c000704000b4c000a4c00154c00053c00090400081c00104c001038000508000500000200000944000238000204000628000b5400061400162000152000103c00153c00053c00083c00081c00104c000a4c00154c00144c000b10001208201200200a48000508000408000644000944001038000f38000238000a34000c04000b04000a0400070400040400090400020400080c00070c00040c00010c0006000005000004000002000001000003000 19 7 31 (.L 9 0xb0002d300100b4c00130002c14c10014c10130400474c10074c0 0 11) (.L 16 0xf0c03c80c10083c000f0c02073c10c73c10080c02150c13d50c10150c000f1c00c75413d51c10151c05531c10074c0 3 15)), by decide +kernel⟩

lemma c1_1m4_1_3_0 : Ce 10 40 1 7 281446588647201 Gc1_1m4_1 3 5 :=
  ⟨30, 0x381498199710371058214821672872108721972168210728871147286819382197289711981487106710821008200819071382110821571007124710, 1, 0x10800402135c8610, 0x6400, (.X 211 0x2c93013c62c16414016014013814016410015410016010014c10013810010404015004013022411820411420412c20413c10813000810400813c00815000814043813160013d600155600159838119130100c08009430139404130150100150140150108150105960159960105364159364100f5800143c10543c10943c15943c14943c100f5006555013d55016155013955010554c15954c14954c14120410920410814813113c15113c14441813c41815d64814164810964813c52c10191400001400052c00050800055400056000053800050c00061000040c001960001938001838000e1000194c00191400061400053c00056000053800050c001954000554000f5400156000136430136030133830154c001538000c00000c18000c08000c58000c24001b14001150001550001904000c04000108000158000154000160001b2800015000014c000138000148000224000a24001110000f10000e1000011c00081c000c0000005c000614001904000c04000004000c44000644001b2c00002c00062c00052c000040000140000c08000008000608000108000b08000c3c00063c00113c000b3c001958000c58000058001758000158001058000258001954000054000654000154000f54001654001960000160001660001560001d20001950000c50000050000150001150001050000250001650001550001850000170001b28000b28001a00201a08201a2420166800194c00014c000f4c00164c00154c001938000138001638001538001838001438001748000148001048000248001648001548001448001348000610001110001010000f10000e10000534000c24000b24000224000a2400011c00081c00060c00050c00040c0 15 11 24 (.L 11 0xb50050c2c100c2c02cf30100c3c03023c100b5000023c050f2c108b3c100b3c0 20 11) (.X 35 0x1514105514151514104014154014150014100014000554000550000114154114150114114b0010002c00012c11465015151811465410065400065000050400012c05411815011811460412c604100604000650004c18150c18100c18018b30100c2c030f2c100b3c0 14 1 10 (.L 3 0x5380141381001380 14 5) (.X 4 0x1381401381581381001380 24 0 14 (.L 22 0x1080099041654081002500099501019040019500045641505641019140019080140641080641658081658141019000005600002600658001140601080601000600 2 1) (.X 18 0x16380400381580381019580400641580641414641594641019500658501019000000380018500658001398001400601500601000600 16 25 9 (.L 18 0xf4804973c100f4803d34813c04c10173c00174800004c00134803d35c14935c10174c14974c10174c0000004010600619401019400 18 15) (.L 7 0x16380390581010580010380599401399401019400 14 22))))), by decide +kernel⟩

lemma c1_1m4_1_f0 : Ce 8 8 1 5 281437461832993 Gc1_1m4_1 4 0 :=
  ⟨28, 0x7619361465107528051346147510062106197614361962116511751175210512062062104528052865213510521045104621461936214210, 3, 0xc1003062031480454960d2683, 0x430343014302, (.X 243 0x431010431810060c00040c01960c11160c10035800000040050810c76812452012974c11c51813451810851812051812500414d62815d628108c20104c2014d754134f4411c51010851010076801c56810c568100508008c14104c1411853011053013424012d94812994811470c10473c14d254108304100304100d08034f0815c23c14823c13d050155750138c34108d30104d30164a2c15110815d10814910811845815d04414904413d04c13904c15d34014934016525c15925c15174814574816174814174810974813d748144f38140f38108f38108734104734138c2c120c2c10075c00195c00065c00045c00172800175800175400174800170400145c00144800144400114800144000134000104800145c00115c00135c00055c00174000170800173c00110400170400100400030400135400175400075c00030430070c000708000704001338001954001948001358001648000734000d3c000b48000730000c3800191000045800040000061000063000140800143c000d30000530000430000c04000c20000c2c00100800100400103c000b28000a20000c38000f38000734001444000718000d1800146000144c000714000d14000610200614001a1400071000191000061000051000145c00185c00135c00055c000730000d30000630001b3000053000043000192c000c2c00070c00050c001440001140001840001340001928001a28001328000b28000524000424001024000708001408001108000308001008000658001358000458000a58001954001854001354001448001148001948001848001348001748001048000a48000248001648001548000704000d04001104001304000504000c0400030400100400020400073c000d3c00143c00113c00133c00103c00023c00123c00013c000d38001138000c38001038000238000f38000720000d20000620000520000c20000b20000a200009200001200007000006000005000004000003000002000001000 10 23 35 (.L 88 0xf3803923c10013c03cd0413c24810914813d14814994414506416574010174005cd40100d04000d3c04133410533413d33413cd4c100d4c034e4c100248048e08100d40034e40101164001148064e44148e44100d5c001138001938001338001038000238001238034e5c14573816573814d738141738109738149738101738038b5c10172c05d42c10142c02c85010123c03d84810183c04906013d06010184006154010105404135410146000135406155014d45414145414546414146410145406525016125015525014544814144810944813d448101464001448001420064a5012ca50148a50120a5015176414576414176410195c001428064a5c12ca5c1517281017280 14 15) (.X 21 0x1730001738001720030b5c138b5c120b5c101238038b4810172c000b4805d32c14932c10132c02ca4c10132804d42810142802ca5c15172814d7281017280 8 23 32 (.L 25 0x1148048d44149744100d44000d3c00115c04573413d734144d5c13cd5c100d48001148034e48144e48100d5c001138001238034e5c145738149738101738038c5c10173003085c1017200 18 17) (.X 17 0x3475c11475c13075c10075c000d5c01cc5c134c5c11c55c13455c13055c10055c00173001c85c13485c11485c13085c1017200 3 6 7 (.L 36 0x45c05cc1010043001063010000843065c10065c018c5c10063001813011013015c130118d5c100d1801813415c134100d04000c0403570413170410060400040400170401850411050415c50410050400431410000455c71810071800050c01c31810431811460c10060c0 23 4) (.X 38 0x1470012440410070001c40012440010071000040400040001c310108310104310100310100120020204100100004200100508000c0800020400022000020001460811060813060810460812060810060810060800060400060000040c00030800831810431810031811060c10860c10060c0 9 4 7 (.L 13 0x2200209081009080080241009200009000081241201241001241009040044241004241004240 8 2) (.L 10 0x2000089001009000085241005241005240009080144241084241004240 0 2))))), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1_1m4_1 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 1) (hb : i + 4 ≤ j) (hc : n = j + 4) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1_1m4_1.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1_1m4_1.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_0_3 H0 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_0_1 H0 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_0_2 H0 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1_1m4_1.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_1_3 H1 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_1_1 H1 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_1_2 H1 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc1_1m4_1.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_2_3 H2 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_2_1 H2 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_2_2 H2 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_2_0 H2 o o'
  have H3 := snoc H2 R2
  have R3 : Tru n d b i j (Gc1_1m4_1.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_3_3 H3 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_3_1 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_3_2 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_3_0 H3 o o'
  have H4 := snoc H3 R3
  exact gf e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_f0 H4 rfl
def Gc1_1_1m4 : List ℕ := [167167962173697]

lemma c1_1_1m4_0_3 : Ce 8 0 1 4 280886363837473 Gc1_1_1m4 0 7 :=
  ⟨28, 0x428341064116421352154217421741154104210541164103519052035145210521105190521041205147428041374107514721165146211, 0, 0x38308e040, 0x0, (.X 148 0x6540410140405150412d14810122402ca48144a48124a48101244001228044b48128b4810122c02d74810150405400414812c10406411425010c250104b44101954100b0400402c104f4410cf44104a2c10ca2c12d150144f28104a3c10ca3c10c14015594414994412d16412c50414450413c504101748048f5c10831412c50c14450c13c50c10123c04963c14965c13d75815485014946410121400111400050400050c000524000b14000b28000b04000b0c000b2400053c000a3c000f04000f0c00051000100c00172c00173c00101020104c00175800163c001a4c00184400185800154400156400121400126800126400156030152000142000174800155000125000002c00172c00142c001544001844001244001444000b4400126c001408000b0800126800104c001a4c001228000b28001128001564000064001864001264001464000b6400195020116400175800185800125800173c00113c000a3c00163c001520001420000e20000004001204000b04001104001004000504001304000a04000f0400120c000b0c00110c00020c00100c00050c000a0c000f0c00010c000e30000d30000b24000224000a2400081c0005180005100 1 17 20 (.L 44 0x224009224101224024548101208001214009448115448101250048b50108b5010142c00141402c350114350114150100b0c00834811434815120c12d20c10120c00140c04990c15190c10126405192c148b6410cb64100b6400190c02c16410c16412c14811414810c1481512041012040014040019040491041511041651041011040 9 2) (.L 17 0x180c06190c10190c06550c10150c05540c10180c00140c05510c16110c15110c16510c10110c00d0441011400401441011040 3 24)), by decide +kernel⟩

lemma c1_1_1m4_0_1 : Ce 9 128 1 4 280955083314209 Gc1_1_1m4 0 7 :=
  ⟨26, 0x64210428051954106410351452100520841184215411351952110412051464113410542174114210352174217514721165146211, 0, 0x38308e040, 0x0, (.X 191 0x195405566410195806485813d71813571815cf18120f18134f18114f18101718000f1805cd1813cd18100d1803451811895c10172405cd2411893410093400061403452411891410091400162001482415892010092002542011c40410011001000411813410075400c21c15421c10093400091403552411552410d73811913c10402810cd3c104d3c100a1015c354108354100850020650100d5400151400c15415c15413415411415413c814118814110814104d14100134004034118728164a1c134a1c10d73410573411911c10ce3c104e3c15ce3c11cf38120624110624150918138f28134f28100338000138001738000334000134001734000e14000d1400081400111800193c001920000a10000810000354001130001064301010301030000744000a1c000958000f1c000f44000f34000d14000950001118000650001754000954001654001230001130000a6400030400035c00015c000324001724000a1c200a44200a3c00033c00193c00013c00173c000308000158000958000a38000338000138001738000f38000a00000100000320001920000920000f20000a34000334000134001734000f34000234000034000a1c00191c000f1c00021c000e1c000d1c000f44000744000a18000318000118001718000918000f1800081800071800181800111800095000065000035400015400175400095400165400124c00144c001230001130001030000314000114000f14000e14000814000d14000614000c2c000a100009100002100008100007100006100005100 21 10 16 (.L 62 0x51001491010091002431010032402480c11080c10032000051002040c11431010031000c210100210010608100218018708110708100718008d1c118d1c100d1c03431c10033400031402060c13460c11c60c11460c11060c10831810031c00031801ca0c118a0c10c11c11cf0c100a1800cd28118d2811ca3411c60410c11813411811411810011800033c018f0410c13c100a0c000a3400013c00011c00c12813412813ca0411ca04100a0c000a0400d528105528100a540 4 5) (.L 31 0x1954054364100364064a0c100a0c02840c100a0c00036400031002870c16470c11070c10031c00ce1c100338000e1c00d53811d538139754101954001754000e54064f5415cf54138f54100f54000e54064a5413ca54138a54100a540 21 25)), by decide +kernel⟩

lemma c1_1_1m4_0_2 : Ce 9 64 1 4 280955083314209 Gc1_1_1m4 0 8 :=
  ⟨30, 0x51484286411052052103514041204135421642105196514352104280521351984215411854042105211841162117519742874118514821175147211, 0, 0x38308e040, 0x0, (.X 207 0x1624025158118804110804100804020d04118848110848130e58100848020d48100f5c05ca3c100f2803d32813132812532814cc28124c28101328000c2804c928130928100a24025128101234034048100d0403400412922410473010011412035810835814801810401812925814801010401010c22010043410122400012404872410472412883010070404801c10401c10c93011c930104930101644001128058e44128e44100e58000e2805953812953813915412954410163005953012094c10d324149324105324100420128810120e24110e24120c38110c3814ce3010ce30104e3010120001414810014813093c12c30413085c121734101558000358001258000f58001338000338000e04001324000f24000324001224000124000e44001124001538001558001544001550000d18000d10000828001728000d5030173400132000085c000810001734000f30001b20201b10200c6c000c18000c10001768000e24000c24001124000a1000133c00130c00134800034800085c001774001338000838001538000338000834001734000f58000358001258001c58001330000830001530000f30000330001730000730000e30000c6c000818000d18000c18001968001768001544000e44001304000304001204000e04000c0400031400121400011400196000032c000c2c00012c001328000828001528000328001228001728001628000c28001128000128001550001324000824000f24000324001224000724000e24000c24001124000124000a40000808000f08000308000908000810000e10000d10000c10000610000b10000a100009100008000007000006000001000005000004000 23 15 8 (.L 85 0xa08008f28100f28000f0802963c10963c100f5800160803c958108958101624058a24101628000a08058828124828108828100858000828058920128920108920100824020324128324100324024a0c10832810032800c42812442812045812845810c128124128100128028404101610000a10020424158910104910128910128c04100c04000910030404124110159210125210101210000110048310104310124120110804128c58110c58101630028c0c15833010433015922012522011084810084800080400033000031004832010432013080c11080c10080c00d320149320105320129320101320020d4c10133404cf34100f3403573c100f5c0 2 10) (.X 45 0x18448101210018404148110100c14014130130b0410012c01842c10442c100110000b1000431012c310148014104014100500014300100310000300018d0c110d0c100d0c10033400031000030003480c11080c10080c10080c00d32010132002174c14c92010082402172414cc5c124c5c10135c00173000172404cf5c130f5c124f5c100f5c0 4 6 16 (.L 17 0x61401431810031800061400c11811411810cb1810060400062c004c18114c1812cc18100c1800c41813041812c4181006100 5 6) (.L 14 0x11400461410061401431810031800060400d2181052181152181012180484181044181003180006100 5 1))), by decide +kernel⟩

lemma c1_1_1m4_0_0 : Ce 10 320 1 4 281023802790945 Gc1_1_1m4 0 8 :=
  ⟨35, 0x32109411341074105210641054107519051435149519041284219421052042100428642165140519621135196411052154113521752084117411542152118514821175147211, 0, 0x38308e040, 0x0, (.X 390 0x1d60410172c05d32c14932c17c28410c284102014014480181310100b4c02cf4c128f4c110f4c100f4c00201003c44c18131010202400131008132411094c13ca4c124a4c114a4c110a4c100a4c00094c03cd4c128d4c124d4c110d4c100d4c04e234134f88100f88000d8803c48813448810160405800418012410105800102405804012404010221002440418011018811014c110140e28104e28104e3414006c12006c10101000011004001010401010c21c104e30140018120018104018100e0404003810403810065814c730135388184d3c14186c13c61c14c718141a6014146810100000014016d94016994016194010837c140f2c10cf2c11ca1015c52415852415452411c52411852418452414c52413cc18124c18110c1814d250151748159584115584141e5015e11c14e11c10878415878414017c118a34184a34140d28138d2810cd28120d28104d2814cd28101e40079d40185754100020040120100120151e4c14043413843410c43412043410443412452811ca14118a14184a1410843c13043c12843c11c43c11843c140f1010cf10104f10100d4c04c53411493411442c15938011538018538017e04c10207c07d980102210000424188910114910179c74124a30110a3017dc6410102c000b0c001034000f34000d0c000d20000d04000d88001010000f10000b10000310000810000110000024000d24000b24000910000d14000914001b5800161800161400054400165400151c00151400105000174c001748001f0c001558301544301754000718002084000f8400078400068400214c000c1c000c18000c8400175800172400175000171c001714001784001f70001d7c201d70000b24000b14001754000c1c200c18200c84200c28000a1c000a18001750001f64001064000a84002070001970000d10000a1000091000051000207c001f40001e4000103c001b00000038001034000f34000e34002058001b58001758000258000e3000102c000f2c00022c001e7400107400200c001f0c00100c000f0c00020c000d0c000b0c001754001654001b28001028000f28000e28000d28000c28000328001724001024000f24000024000d24001624000c24000b24000324001524000a24001e50001750001a50001f20001020000020000d20000320000a20002004001f04001004000f04000004000d04000304000a0400090400080400021c00161c000c1c00151c000a1c00091c000f88000d88000988000188001b18000018000d18001618000c18000a18000918000718002014001714000d14001614000b14000314001514000a14000914000714000614002064001b64001f64001e64001064001a64002084001784000284000d84001684000c84001584000a8400098400078400068400058400204c001f4c001e4c00174c00104c000f4c00164c000c4c00034c00154c000a4c00094c00144c00014c00074c00224c00064c00054c00214c002070001f70001e70001070001d70001970001b60001760001a60001960001748001648001548001448000548001348000544001010000f10000010000210000e10000d10000c10000b10000310000a100009100008100001100007100006100005100 6 1 15 (.X 61 0x2832010032002000c101f2002067c101f1801967c10000c07c35816d60c10160c15a17c18577c101f5c07c35c15d37c101f4c07c34c101f8407c38410170c00160c00038400034c05c70c15870c18470c14c70c10031c05860c11c60c17c31816c62012012817c15810000c00c100120100128d2012013417d05810d05810105800102806c640158640128640100d04001604000a0400101800031800060413460415860412860417c11814011810c1181201181001180 8 27 21 (.L 7 0x1028041b28101b40001b2804086c12886c101b200 10 16) (.L 7 0x1f0c07db0c101b7c001b0c07c86c10c86c101b200 3 31)) (.L 204 0x200c08160c10205808095810c95810200c08050c15850c10162400031402435811560c10160c00c25818212410d55811490c10d52415875412475410151c01cb5415432c12cf0c10152400d53c124f5411cf54100f5400098400e13c15613c124f8415432415433c100f8400d73c18573c10d724100b5400e12c15612c13cb84124b8410173c001724000b8403cb5c124b5c18572c10035403c25412c25410c25413c75c12c75c12475c10171c08472c15cb1c100b1c00020c01c32c18432c108b0c114b0c13c35c12c35c12435c15970c12d70c15570c11570c10172c00170c03d05c12d05c10d05c12505c12d74010174005d44010102c00105005d24012d240151240100b0c00104805d20c15920c12d20c15520c11520c140348100b4800034802c24810c248100f0800025800022c00025400024803d30815930812d30815530814930810024c05870814c70810074c00841c12c41c10c41c14c41c100f1c00091c00071003c31c12431c11031c11c63c13c38412438410032400031005d30c15930c15530c12530c11d30c11530c18530c14930c11130c13c34c10834c10031c00038400034c01c60c18460c14c60c184c3c13c11c10c11c11d30413c14c10c14c12414c11014c13d08410d08410014c04c60415d34015134018534014934013d04c10d04c12504c11104c10104c04c64010064c04041810c41810441814c41811c61011c62418462414cc04100c4c00443014c43011cc10100f30000c1003c13011013010108408464014ca04100c04000a0400011c001018000f1800031800091800061003060412860411c60414011813c11810c1181241181101181001180 3 32)), by decide +kernel⟩

lemma c1_1_1m4_f0 : Ce 8 64 1 4 280886363837473 Gc1_1_1m4 1 0 :=
  ⟨31, 0x7211051474286410541005203514521004283521652035416411351974116421041234107421421054217514041374105411621105415211051965140521, 1, 0x38978e045, 0x7600, (.X 308 0x1600000358100358034b0c158b0c100f6804ca6813ca6810032c00d52c10152c000d0c02cd5410d534101534001a28054a34168d2810815c101534000d28055834129834150168108168178e6415113c11513c10d13c10113c03c64412511810511811880411080415034410434415016010136804cd68160a54148a54140a54138a54130a5412ca54151528164e5810491c164e40179038119038111038154a3c13995c105764144314118020110020104800154a18128c40101560001828054b60138b60128b6011830015035412950c16576010985c10585c13904812d04815524010d240109240129240140e3015cb34140b3413cb34138b34128b34160d2c15464810c64810864812864810081c134b5810420010420c14830811830811430814482411882410c82414422010c22016080815c80816880813ca4415112810d128129544101520001820000920001720000d20001a2000080400082800081c00080000010000094400144400111000112000110800110400090c00140c00032000030800030400030000155000154400150c00152800112800063c000f28000c2800103400100800102c001238000f38000e10000e58000e2c000e28000c3c300e30001904001538001038001938000e30001520001420001764001758001240000640001738000638000e34000e58000e2c001038001808001804001a0800112000062000042000032000080800082c000828000800000328001a0400081c001524001550001e5000154800185c001544000944001444001518000918001240201218001118001540001e4000124000064000153c00123c00063c001864001764001e14001414001214001114000f14001538001d38001038000f38001938001210001110001010001834000934001334001734001034000f34000e3400150c00090c00140c00120c00110c00060c00100c00050c001868001768001b1c201b68000d68000920001420001c20001508001808000908001408001708001108000608000408000d08000308001a08000808001504001804000904001404001704001b04001104000604000404000d04000304001a04000804000204001758001958000e58000d58001530001030000e3000152c00182c00092c00122c00172c00102c000f2c000e2c000d2c00082c00012c00162c001528001428001328001228001128000628001028000f28000e28000d28000328000228000c28000b2800091c00081c00011c0006000005000004000003000002000001000 22 23 15 (.L 78 0x1204048504100504000000501e24024878101e20078e20100e20020438101204048404100e10000404039910105910101e2407992410096402476410191000191c01006411c06410190006560010050401400411000410010000160000570015970010170000025c10170801023815ce0810173403415c100d5805d604134158100158100e0802013810813810120400015802416411016411c164100164139904159904101904020138148e04164e04100e04005a38100e68068d38105864101864000e34064e6013583816983810583810183806173813573816973810573810173803965c1017580 1 18) (.X 18 0x940000938041924139924100e20039920100e08039908100e040241641201641081641399041019040656041001580057581017580 2 16 36 (.L 41 0x1534054e34101538000e34054838134838101520054b20138b20100d20038a20134a2012ca2010082c00082802ce20128e20134238100d08038a08134a08120228100e20000228020238128e08154938101524054b24138b2412092c10092c02ce24120938100938039024100940000e080242401390081010080 13 21) (.X 51 0x48520160178168178168114120114178504148504100368068d0c10c93412ce54100d0c034e0c15463810c638108638120238100638000e0c01893810c938120938100504000000501e2400093800093407902413902413502413905413505412d054135028138c5413900c10153005423010154000094000100c001028000e0800023005424012424010c2401282401390081310081010080 1 14 29 (.L 96 0xd28029434101434001428034f50128f50100f3405153c13553c10132800136804ca68101a2802836810153c00036800032805433c13433c168f0c128f0c100f0c03d40c10c250150e0810c850128850108838150e20150e5415523812123810d468100f6803c56810143403585010143c03c550101850001438001468061e50139e50169e50101878001e50001e38001e68060178150178138178168178101414000f14001e0405011413c114178504100568000504068214104214101548048154138154101504054b04148b0413cb04138b04101238001420048838150e20101408000508050e08114e0810122004812010143800053800120400012c050138114138120138108138154e04148e0413ce04120e04108e0412ce04100e040 10 13) (.L 10 0xf0403d204101204000f0404860413c604100604018e0413ce04100e040 1 15)))), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1_1_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 1) (hb : j = i + 3) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1_1_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1_1_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, i + 2, j, j + 1, k, k + 1] (k + 1) c1_1_1m4_0_3 H0 o o'
    · exact gs e [0, i, i + 1, i + 2, j, j + 1, k, k + 1, n - 2] (n - 2) c1_1_1m4_0_1 H0 o o'
    · exact gs e [0, i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1] (k + 1) c1_1_1m4_0_2 H0 o o'
    · exact gs e [0, i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1_1_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  exact gf e [0, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] (n - 2) c1_1_1m4_f0 H1 rfl
def Gc1_0_1m4 : List ℕ := [167133602435585]

lemma c1_0_1m4_0_3 : Ce 7 0 1 3 280813550715681 Gc1_0_1m4 0 6 :=
  ⟨17, 0x3283210421063210420041403120419421143115321431053106414631154145311, 0, 0x143085040, 0x0, (.L 58 0x41801071810041c00071800041c00041801c010118010110300100300000d0c10033400c23410031010011010000401010c10030410030000c200108a34100310000718000510000d00000d18300d2800020000022800000820001c000f14000d28000228000c2800081c000f40000308000d08000c38000f14000e14000d00000200000310000510000d28000228000c28000b2800082400001c00081c0000180007180003040005040004040 6 4), by decide +kernel⟩

lemma c1_0_1m4_0_1 : Ce 8 64 1 3 280882270192417 Gc1_0_1m4 0 6 :=
  ⟨20, 0x73210414632173115321432103280312042053104210321043104311041942116414631154145311, 0, 0x143085040, 0x0, (.L 59 0xf18018a3c100f18000a3c000a1803c02811802812830010000c00110c12803c10110c04420c10012810032810000400030412810c10000c00c200100e18000044000f38000f1800134430133c300c4c000a0c000c2c00092c000a1c00091c00081c000c4c000c40000044000c4800012800000800110800003c000f38000040200008200018000f18000e1800010c000a0c00020c000d20000c2c00092c00011c000a1c00091c00081c0006100005100 6 15), by decide +kernel⟩

lemma c1_0_1m4_0_2 : Ce 8 32 1 3 280882270192417 Gc1_0_1m4 0 7 :=
  ⟨22, 0x5321531074190328431032107321421153116419432103124210042004195414631043117414731164146311, 0, 0x143085040, 0x0, (.X 89 0x30204100204008f04130f0c118710104710100f0400c03c10403c100610000404018010104010130918118030104030100f0c00c23c100018000118114118100004000304108a3c10000c00c200100710000610000404000b1000152c00003c000f30000f54300f28000008000a08000a20000d00200d08200d10000010000c10000c24000624000920000e10001124001024000e1c00003c000030000f30000f2800152c00111800071800061400060c00050c001414201150000650000a4c001140001240001124000c24000624001024000008000f08000c08000a08000308000e10000d10000010000710000c10000b10000610000a200009200007040006040005040003040004040 6 12 22 (.L 7 0x404004c10100c10000c04010630104630100c180 1 4) (.L 10 0x504004c14100c14014330100c0c000c0401463010c630104630100c180 1 5)), by decide +kernel⟩

lemma c1_0_1m4_0_0 : Ce 9 160 1 3 280950989669153 Gc1_0_1m4 0 7 :=
  ⟨24, 0x321003284210631043105310832184190420831103127321421164190419531154144311432153217414731164146311, 0, 0x143085040, 0x0, (.X 80 0x28c0c10491811c91810402811c028100c0c00c23010070000011c11811c10011800401810010000030410c03012931c10030000c20012954c100918000118000718000518000a30000510000200000c00001130301110301134000e3400140c000a18000808200838200800200818000018000f34001250201348000b18000a54000f5400131c00135c001328001348000230000a3000175800020c00140c000b24001354000a54000f5400140400030400090400131c00121c00091c00011c001134001034000f34000e34000200000a00000c00000518000b18000a180009180008180001180007180000180005100 1 10 17 (.L 7 0x718018a1c100a1c000a1801c128118128100a040 6 7) (.L 7 0x140c050a0c100a50000a0c05012810c128100a040 3 20)), by decide +kernel⟩

lemma c1_0_1m4_f0 : Ce 7 32 1 3 280813550715681 Gc1_0_1m4 1 0 :=
  ⟨29, 0x63216328631062104210321043215311532104210431643043116311042003280430031204145210641443100419543003134211542053105414, 1, 0x1483c5015, 0x6500, (.X 165 0x3d010101010011a40101068040368101a0c06990c10190c00c66413cb30100b3002cd30100d30030734148f2c100d4c03434c10d054134e3013ce3010035000d05016441814061010073401d73413560c10066406531810d650134b3813cb38130e2c13581c12076011876011076014842010194c06444c10060c12001c11801c11001c13070010196800081000071000046400046800046000045800040000122000121000123400044c00124000064000101000060c00034c00030000105800160c00105000165000113c000554000e2c001c50301c2c000b58000b5c000b34000b3c00121000111000044c00153c20105400103c000e2c00061000101000045800045c000468000e6000016820070400183400100c00160c00070000122000081c00084400121800081800071800124000064000122c000e2c001c2c000810001110001b10000610000664000464000468001968000860000760000e60000964200960000660001058000b5800075c000b5c00045c00185c00165c00055400105400060c00100c00160c00150c000508001234000e34000b3400183400163400173400105000165000155000124c00064c00044c00034c00123c00113c00103c000b3c000730000e30000d30000b280007040009040008000007000006000005000004000003000002000001000 19 13 11 (.X 13 0x4483c10083c02043c10043c03cb10100b1002ce10100e10038d1012cd10100434011334100d4c0 0 2 6 (.L 16 0x30000d40010030000140000d50015150010150000000050083c03cc20120030100c00030d00100d00000c000002000 0 3) (.L 14 0x55401405410150000000050083c02113c10113c02044413c4441002141011100005442005080002000 21 5)) (.L 42 0x165c05845c10045800045c058b1015cb10100b1002ce10100e10010638100e18039818139810100660000460019360111360118860110860100860061220101220020748100e18000e10019238111238100b10038b4811122c10121c00122c00126001cd48138d4812cd48160d4810123400184c049334160d4c100d4c0 23 22)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1_0_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 1) (hb : j = i + 2) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1_0_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1_0_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, j, j + 1, k, k + 1] (k + 1) c1_0_1m4_0_3 H0 o o'
    · exact gs e [0, i, i + 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1_0_1m4_0_1 H0 o o'
    · exact gs e [0, i, i + 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1_0_1m4_0_2 H0 o o'
    · exact gs e [0, i, i + 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1_0_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  exact gf e [0, i, i + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_0_1m4_f0 H1 rfl
def Gc0_1m4_0 : List ℕ := [129758798139904]

lemma c0_1m4_0_0_3 : Ce 6 0 0 4 281471537337360 Gc0_1m4_0 0 3 :=
  ⟨19, 0x3510541004035401510034182504241835045101040254113509250941003511340025112400, 0, 0x3080040, 0x0, (.X 132 0xc23412074011074010101c01c84012044011c44010073001c83010083000101003042014081010401012040011c400118400100c10030e10101020040e20128e20110838120e3012040811c40810402c11030411410c10102004062010101800061000060001461c14071811071810071810081800071801872010472011881c110028148a00128200120f18128d2c10831c11431c12070c11070c14051810024000101c001038001000001014001024000228000200000d00000a0000050400090400050c00010c000210000c10000b1000000820040000071800070400030430070c00101000080000080400080c00081000022000021c00101c00081c000234000718000714000614000d2c000228000d28000b28000d48000a48001044000d44001038000838000c38000a3800102400083c00063c000210000810000710000c10000b10000a10000e10000200000800000700000d00000c00000b00000a0000040000080400070400050400090400040400000400020c00080c00070c00060c00050c00040c00010c0 3 6 3 (.L 42 0x22002030810020c00080c00900c12100c10100c02004010c04010100000802014080010080000000c02010010c10010080400c14012100410100400000404040410040410040400451010100400454010101401434010051001431010431010840c14040c10040c10100c00040c00000c04060c11060c10060c10060c0 8 2) (.X 49 0x1071410061001831011431010071400040c01c41410c51010051001411010c72811c428148a1010040401410012c004110004100004000c0000000402801c130700118700114700104700100700000a10000a1c11072810072802821c11080410021c00000c01c30812820c10020c10020c00c80810022000832010432012880c11080c10080c02060c10020c000d0c00060c0 0 11 4 (.L 16 0x504014b0410052c01432c100b0c00c62c100b0401842c11442c10442c10c42c10062c000b1001802c11002c100b000 1 5) (.L 26 0x1210010648100648001210018048110048101200048d00100d00034300118300100d0c000a0c00000c034b0c128b0c100b0c100b0c00c52c100b0c00c12c10052c000b0401402c10402c100b000 4 18))), by decide +kernel⟩

lemma c0_1m4_0_0_1 : Ce 7 8 0 5 281471805777168 Gc0_1m4_0 0 3 :=
  ⟨27, 0x460936044611610025183610465036506501260935186101260405026500261051006511265145000503451865103611350026112500, 0, 0x3080040, 0x0, (.X 232 0x20950128918134918124a18134a18139804151a2010405812ca1c124a1c10ce2c120e2c121954140360101424051a2413892013890c11c32412863c138960100b2802ce2810c21c12021c10c240100338000138001838000e2400cd38104d38160d38124d38158d38144d38114d3812ce34124344100628000e3400cd28104d28160d28118d28138a34108a34158a34114a34120064139014101a20020d68100624001a34068d24118d2416893410c934104934160934124144128e64104028164028134a0012000814410c100e20000e28029738145738100634028d5c144d5c119734139734140f04158f04114f0410c13c12d64013964010063406923411923414523414cc1c10033c00013c000c1c000318000118000f1800062800062400064800060800065c00060000061c000c18000f18000c1c00021c00100000190000020000034400030400013c000144000360000160001028000628000e28000a0800000820001c200a00000a58000a14000a1c001a2400032400012400180c301804301824000624000334000134001834000234000834000034000648000a3400093400123400173400102c001054000b54000304001a5000103c00033c00013c000360000160000c18000f18001564001038000b38001538001938001028000328000128001828001928000e28001a24000324000124001824000a24001a48001008000308001508001908000a0800065c000e5c000a5c001a20000b20000320000e20000920000220001000000100001900000e00000a00000200000800001058000b58000f58001958000e58000a58000858000058000334000134001834000a34000934001234000234001734000834000034001634000c4c00034c00154c00144c000344000144000944001244001014000f14000e14000a14000d14000c1c000b1c000a1c00091c00021c00081c0006100005100 10 16 27 (.L 51 0x23403430810030800033400031c00860c13460c11c60c10831811c31810031800c018134018100600018d0010803410030000003400c100134100100300000f0c10033c000f0000ca3c100a3c10013403460410c118100118000328000f28018a0410c12813c12810012800010002900410100410100400434010584010100c00106000ca40104a40160a40100a4010100c0010600010280 13 2) (.X 97 0x21a50100220008320101a50001a2c068d2c100b3400081c06882c13482c11cb20100320000b20000e2002d52013952010150800152000835412035410035405590c10036400032006560c12160c10035800d158101644044158100158004358144358159004100b1c01c32c158e04104538100114000e14005114139114101004001114005140159044115044101044000b0c00035804434012d00c15500c15900c100b1c00091c02c31c12431c10031c00024c06420c11c20c14c30810100c000354000308040a0c12ca0c154a0c164a0c108a0c13894410032800094400d128138a44124a4412ce0c164e0c14433810033800c138138004158004100100000a44038a04100a04144128100128004f28138a14100f2805502813d0281150281010280 19 8 8 (.L 13 0x91c02531c10131c00144c30142000094c000d4c00131c05132012484c13484c11c84c10084c0 7 9) (.L 12 0x84c02034c10034c00084c00d54c12154c10154c05424c10024c05484c10884c10084c0 19 8))), by decide +kernel⟩

lemma c0_1m4_0_0_2 : Ce 7 4 0 5 281471805777168 Gc0_1m4_0 0 4 :=
  ⟨22, 0x6500651005036101260461006501261146093609510065110502250046044518351846104611450036113500, 0, 0x3080040, 0x0, (.X 146 0x28b4c124b4c12ca4c124a4c10132c00132802c94c12894c10402c12880810132404d12410112400492c144b24108b2410132404cd2414554c12480010402010c21813801410401410013810832812ca0c128b20124b2011c614100d24024f34100d28034f28100d2403c928134a24104a2410ca2411461013524c125044100d4800130000130800130400134800132c00130c00115400134400133400135400132800130000130800000800070800150800002000022000134800132c000800200808200b20001328000e48000e04000e0c00010c000c0c00002c00112c00022c000b14000b24000d28000128000a24000338300304300a0c00002400022400012400090c000920001024000b24000a24000f24001350001044001354001154000008000708001508000004000e04001418000718000218000130001348000e48000d4800002c00112c00022c00012c000d28000228000128000b28000d3c000a3c000014000714000214000614000b14000024001024000224000124000b24000a24000f24000e0c000d0c00020c00010c000c0c000b0c000a0c00090c000020000220000b20000a200009200007100006100005100 3 5 11 (.X 7 0x4e1410ce14100e1400011403831410431410050c0 5 0 3 (.L 51 0x2400012410012402530410130400002400404c12530010130000034c12434c10130c00432414c90c10090c04c22410422410c22410022400024c12530810130804ca0810022802830810020c00800c10880c10882814cb0c108b0c100a2000032002812010c120100b0c04cb0410c12c10000c00020400012c00012000c10010800412c00412000410000400000c00450010c5001000140 9 0) (.L 12 0x124024004100004000b0410012c00452c100124004024100b1402c0141000240000140 9 1)) (.L 27 0xa10028d10100d10000a1003431012831010031001070c10070c01c50c10050c00cc1411060c11c20c100c1403011410011400020c00060c00031000431413031411c50c10850c11850c11050c10050c0 4 10)), by decide +kernel⟩

lemma c0_1m4_0_0_0 : Ce 8 20 0 6 281472074216976 Gc0_1m4_0 0 4 :=
  ⟨39, 0x570427092601276036016101060371004709271157117610570946015601270437095761276141004710361846187600376176016100560041010602761156182600470447614711460037113600, 0, 0x3080040, 0x0, (.X 349 0x8830813e03413e024124c80134880130880124880100c8000202003098012098018832c165e08109664101e08078d0813802c13402c14c214104030100d2c000d0802de34109e3415004410404417404416083814c358108358139a6010c24017024010d68811015813c74010228008a580131c0413854810cb1c14850014c014138014108370102024081f2413911c12c378108378140b98100860061a2010017415832010832019893413c93411493413c200138008134008185b8c181b8c100e68002024038968181a24101a24024d6810c22c13cb08101a80001a20058d20168d20178d20101a2400c82416882410482414492014092013492011c92010892013460015060010401819972413d724115724101f80080c7c199f3010172407c930144c24140c2415cc2412cc2411cc24100c24108c24125f5c130870134c18124c18100380001080000d80000c80002580001a80002010000f8000258000132c00262c000f2c001000000b00000014001308000b0800070800000800001800060800160c000354000310000304000110000374002574000174000370000170001d70001130001030000d30001730000c2c000c80000c1c000c0000062c200600200608200c18000c08000320001a20000120001d20002020001c0c301c04301c74301c20000324000e24000c24000b24000124000920000900000918000908000d2c000d64001f80000d80001f24000d24000d00000d18000d0800130c00160c00124000264000114000128c001b8c00035400105400267c00263c00103c00233c001688002388000f88001138000338001134001634002234000e3400265c001f5c000f5c002630001130001030001f30000d30001730001150000350000e50000d50002294000e68000d6800132c00262c00112c00102c000f2c000e2c000d2c000c2c001664000364000f64002264000d64001678000378002278000d78001978001228001128001028002228001b84002384002284000a84001604000304000c04000374002574000174002390002290001080001b80002380000f80002280002180000370000c70000170001d70001124000324001024001f24000e24000d24000c24000b24000124001320001120001620000320001020000e20000d20000c20001a20001e20000120001d20001c2000092000111c00101c001b1c000f1c000e1c000c1c000b1c00091c00081c001a60001960001300001100001000000f00000e00000d00000c00001400000b00000100000900000d18000c18001418000918000018001314001214001114001014000f14001714000a14000014001210001110001610000310001010001510000e10001410000a10000110000510001308001208001108000308001008000f08000e08000d08000c08000b08000a080009080008080007080000080006080005080004080 8 16 15 (.X 24 0xdd44105d4410110400117400434417434410110c04500c10dc44105c44175c4410117004507010c84410484417484417084410034000107000112000c8401708401450201010200 0 9 16 (.L 15 0xc040311041011300300441040441001441049441001000011240309041009041441241001240040241009000 1 12) (.L 35 0x90802430810030800800c10860c10032402600c10200c11a00c10038000c08012408010031800c11810011801800410201800c91810491818091810201800091800030000200001802410802410c90018090010030000010000d1001051001011000020000009000 2 9)) (.X 157 0xe2c000e1c000e0803c33812c33811c33810833810151000201000045420111000033800035000032400030001034413910c15110c12510c10110c101238038448101128044e28100e2804853813c538128538134e14150e14120e14100e1400141403841415041410051001031413512c138428184a10100a10000a0801032810832810121000032801034812920c10120c00120000120800d34810134810934810134800031404854c10d31413510810130000131400112c00110800114c11514c12d34410934410134400110c04d64410d64418964411164410115805814410110405834410434414400410010001400c10430013e63413e624134c98124c9810263000262403489813089812489818832c12c74c10877814c31c17831c18960812c22418835410090802480810134400132c00131c00130804904c14504c12d04c11d04c11504c10904c18831018961c17961c10161c00161004505811d05811105810905810110c00035400033c00032c00038000031c00030000031000134000164004900c14500c15500c13d00c12d00c12900c18100c11d00c10100c11500c11100c10900c14c34015834010134000164000034000262000081404c84015884010c84019902011d0201150201090201010200 2 34 19 (.L 7 0x22280291881011880022280442881282881022080 10 34) (.X 127 0x191406621413803c100f0003e300102300000e8c13823c13423c12423c10023c100f80038b3c134b3c180b3c124b3c100b3c100f2c000b8c13e32c10232c00238000231c000f0803828c12c28c18028c11c28c10028c13e30810230800200808c40818040810231008e110102010012280111584100408001584002210086254111588102214001588002280002110054488180488186210102210010a8810233803928c10128c11128c10928c10128c08e448101290048e90102228002214002338000f38000e90028e88114e8818e23813e23819223810192403836415036412436410036412e22410a224102224024d8812e23410a234102238002234002214038888134888124888114888165e34102008082208100b80008b8818222c134878165e20101e2002227810036400227806620c15438817838818038811038810038800222000c78813878817878812078810038800222c00222400221c00c28813828813428812c28817828812428812028811c2881662081022080 25 13 24 (.L 16 0x14015900101900065400101400000550101414015950101914014264101464001908050d64114d64108d64100d640 5 0) (.L 15 0xe60001960200f6406193813ce6413c964100f64000e6400192400192003cd64138d64124d64120d64100d640 24 14)))), by decide +kernel⟩

lemma c0_1m4_0_f0 : Ce 6 4 0 4 281471537337360 Gc0_1m4_0 1 0 :=
  ⟨17, 0x54005410040335105100250454013418340024002511510135093511040241005411, 1, 0x3200187, 0x3200, (.X 132 0x8138100138114e04100e0400423810803810403810431810400c12422c100404004210100408000b00000e0001800811000810c00812420012c20012020013820012472c100400024a00110a00100e08000228114a08138a08100e08038c0812451810c614100614108a1010011c100b08000b0402410812c10812010811c10812c204108c2c100a1400061400050c000500000a38000838000638000c38000538000e04000e0000103800053800084000091c00081c00061400060c000904000b04000804000720200704000600000400000318300300000e04000e00000808000708000608000308000204000200000c38000a38000f38000534000a08000c08000a2400092c00092000091c000b1c00081c000840000b30000a14000914000614000a1000093c001038000538000f3800060c00050c00040c000934000834000534000a08000908000808000708000608000c08000308000904000b04000804000704000604000304000204000a000009000008000007000006000005000004000003000002000001000 1 9 20 (.L 44 0x30800c808100808008e2010083802003810080000032010080c00000041821c12070810070802060811c608138608100608008e1810063810081800071800063802011811c11813811812010c10080c00030402090c10490c10060400c62410491810071801891c10081801892010091800090c02012411c12411812410c1241009040 2 3) (.X 21 0xc42410801411460810071800060801c11810811810050800050000060400811410011411850410091000050402c1241101241081241001241149041009040 0 13 21 (.L 40 0x60000071810070001c80010071800032010000050080c00080000cd20100d2010083402023410033403450c10050c02020c11420c100308000d0802090811490810c90813490810090800c52410852410091401402410090c024d0c100534014234100d0800090001403410c034108034124d00100d000 0 6) (.L 15 0x80c02090c10080c00000040071801891c10091c01cb2410092c00090c02c02410c024100900024d00100d000 3 8))), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c0_1m4_0 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 0) (hb : i + 4 ≤ j) (hc : n = j + 3) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc0_1m4_0.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc0_1m4_0.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, k, k + 1, j, j + 1] (j + 1) c0_1m4_0_0_3 H0 o o'
    · exact gs e [i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c0_1m4_0_0_1 H0 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1] (j + 1) c0_1m4_0_0_2 H0 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c0_1m4_0_0_0 H0 o o'
  have H1 := snoc H0 R0
  exact gf e [i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c0_1m4_0_f0 H1 rfl
def Gc0_1m4_1m4 : List ℕ := [129767388074512, 167146487337489, 167137897386497, 129758798139904, 167167962173697]

lemma c0_1m4_1m4_0_3 : Ce 8 64 0 4 280883126817808 Gc0_1m4_1m4 0 3 :=
  ⟨17, 0x64015100250425097411351035040402740164115401541135093511341825112418, 0, 0x143085040, 0x0, (.L 52 0x510014b10100b14000b1001432c11032c100b0c02ca0c10032802800c10000c000d0c12c20c12820c10020c00c00812820010003400013410000c00010c13410c10013400010c000d0c000304300314000510000714000c1c300930000920000b0800093c001020201018000200000004000f3800013400010c000d0c000930000b280002280000280009200007140003140006100003100005100 4 5), by decide +kernel⟩

lemma c0_1m4_1m4_0_1 : Ce 9 136 0 5 280956409701648 Gc0_1m4_1m4 0 3 :=
  ⟨24, 0x751146116100850175012609650105028511350146094501510026044518651136102651360425003611351826112518, 0, 0x143085040, 0x0, (.X 132 0x24220100938038324100920024a20100a24000a20024628120628100318000a1802871810071801841c10071001c21012040810061402421811c21811421810090c000e0800080800060800040802420c11c20c13830812030811830811430811030810070c00030801c00c10800c10031801c40c11840c11440c10031000c010120b1010030000120c11841410120000014812502810030004810c10010c128818130818100a18000a20000a40020b28140b2811051c100830030d2014152812822410c22411822412800811800810120c00120400030400160c30160430085800080c000834000510000408001720000a2c000b10000f5c30103c000b40001540000a24000a2c000a54001720000920000b20000a1c000858000940000b4000154000120c000e0c00080c000a18000918000818000318000a0000070000060000105000135020134400120400030400000400071400083400113400103c000e30000d30000b10000810000610000010000510000a080009080008080007080006080000080005080004080 6 14 10 (.L 16 0x318018e0c100e0c00c738118738100e18018538100e1c000e1401c238114238100e0801c638114638108638100e180 6 3) (.L 10 0x920024e20100938000e20000c38300630024638120638130e18100e180 8 9)), by decide +kernel⟩

lemma c0_1m4_1m4_0_2 : Ce 9 132 0 5 280956409701648 Gc0_1m4_1m4 0 4 :=
  ⟨17, 0x85118501750165013609050226046100460446104609751165114611451836113518, 0, 0x143085040, 0x0, (.L 52 0x71001061c10061c00071001831c11031c10070c01c80c10080c02000c10000c00cc0010003000013010c72010033010c21c10030802020010c00810000c00010c100c0c00010c000610000304300310000510001014300b40000b3c000e3c200e34000b40000800000b3c00081c000004000c04000634000e3400060c000c0c00010c000b24000a240008080000080007080006100005100003100 4 7), by decide +kernel⟩

lemma c0_1m4_1m4_0_0 : Ce 10 276 0 6 281029692585488 Gc0_1m4_1m4 0 4 :=
  ⟨25, 0x2600470457118601861147106100960147603709561896113600376106022704710076117601576057094711461837113618, 0, 0x143085040, 0x0, (.X 111 0xe4004033811cc3811cb4c10132c02c34c11cc08100e30000c0800130c03833010833014cc0c100c0c00032c03000c12c00c10000c00cf0010003c00013c11c24c10c24c101008040f0810023c00033c10833c10073800070803831c10831c138d1c108d1c12d74c100e0c00c23810c03011d23010071401441c10020c00c00812cc5c14d73010000c00010c138a34108a3410010c00033c00160430160c30075800070c000710000750000734000728000d50300a34000e30001730000c0800112800073800074800183020126000174c000730000e30001730001230000758000100000c00001544200654000750001340000540000708000e08001308000c08000008000728000e2800122800112800022800010c00070c00100c00013c00103c00033c000734000e34000234000a3400072c000c2c00002c00032c000a200009200007100006100005100 16 7 11 (.L 17 0xe40038c40100c40030340100e40000540300714000e40000c4000102800100c01501c13874013074012874010c7401007400 16 14) (.L 13 0x32c02d00c10100c00102c00d34012d34010134004c24010100804c74010874012c7401007400 11 3)), by decide +kernel⟩

lemma c0_1m4_1m4_1_3 : Ce 8 4 0 4 280883126817808 Gc0_1m4_1m4 1 7 :=
  ⟨24, 0x740035092504510051012400410035115401740164016100040225115411340064005400040374187504741165046411, 0, 0x103084040, 0x0, (.L 125 0xf3003cd30134130104030100f30000f2803003c12803c100c00000100000a0003c300130300104300128300100300000d04000d0c130334104334100334000300034e0c100e0c100e0c00c53810403413023410023003420c13030812890013931413854c14cd38100d38100e1400c23811423812893c10021403c50c10831414cf3413010c108b38100b38100f4c000f14000e1400031400054c001328001714001028301024000a2400075c200718000f00000c00000900000234000818000b0000020030022c001220201244000b44000e14000e34000330000c00000e2c00022c000b44000b00000d38200f3400143000142c000f0c000e08000308001714000314000f4c000e4c00054c000f58001454000f34000e3400023400133400143000033000023000142c000e2c00022c000304000c04000f28000328001328001244000b44001024000f24000a24000f00000e00000d00000c00000b00000100000a0000090000011c0008180001180007180005100 12 15), by decide +kernel⟩

lemma c0_1m4_1m4_1_1 : Ce 9 132 0 4 280951846294544 Gc0_1m4_1m4 1 7 :=
  ⟨21, 0x841151002400040241008418640184015401350951012504640054003400040384007504741165046411, 0, 0x103084040, 0x0, (.X 113 0x44d28100d28035128128b34100d2c03512c12cc44128c4410113000112c00112803054412c54412854410112c00111400112802c34411434412834410110c04420c134b28104038138d44130d4410110c03832014480c10c23810110400111402094410494411494410091401502410092000112400094002504412514010c120145324124704134c2c128c38100c28000b28000c14000b1400101400052800051000080c00081020081c00011c000718001218201240000940001014000030001138001108001134000e08001140000718001400301408301444001344001324001134000e34000e00000920001130000e34200e30000d3000003000080c000c0c001108000e08000308000d2c000c2c00032c00090400000400080400030400124000114000094000031400053c000e28000d28000c28000328000b2800012800052800091c00081c00011c0007180005100 3 14 35 (.L 12 0x1104004a44100128044e28104e28100e28029138101138000e04044338104338100e0c0 1 17) (.L 13 0x830030e20120138100830020330100c0c03000c100e0400000c020338104338100e0c100e0c0 12 8)), by decide +kernel⟩

lemma c0_1m4_1m4_1_2 : Ce 9 68 0 4 280951846294544 Gc0_1m4_1m4 1 8 :=
  ⟨31, 0x8418040241002400350964003400510054002504750984013511641125416401540174015101251165045411354104038540740084008504841175047411, 0, 0x103084040, 0x0, (.X 218 0x50d28138d2812813415130413930413530413814c10014c04c20414dd50101d50050d74100108001d34000a34050d04108d04174134128134150d0c10c634100650000634000610018e10100638000e24001024001010000840300810040910120910100910024b10100b1002cc10100e10001010000910000c10000b1000081003861014061012461013061012c610120610100610010518138614138628100108000614008604138604128118114118100118004d18150d18100134000634004334118334100d0c03530c10130c00c74c11830815020c151528100e10010c3811892c13872810074c04c31c138704104034128034151374105d4c174a04100128118304101d28029774118328118314118d0810c23411930810c24c14dd0811cd4c17533411cf3415162815562811ce3c13cc1c138c1c134c1c151754130710100610000e30000c2c00070400072800073800074c00070c00071000073000050c000710000510000c2c001914201910201958000a5800122c30122400092c001660001124000608001408000234001b60201c6c000244301d0800074c000f34001d4c00064c001334001d34000a5c000e34001660001654001c74000704000004000118000728000128000628001928001d50001d08000608001408000f4c200f34200f38000138000638000a38001438001d4c00064c00144c00024c000e4c000778000640001d5c000a5c00145c001c6c000e68001958000a58001458001660000a54001454001754001654000034000f34000634001434000234000e34001334001224001124000624000e24001024000114000730000f30000630000e30000d3000062c00092c000c2c00070c00010c00060c000a0c00020c00050c0006200009200007100006100005100 14 20 7 (.L 10 0x50c01540c10141400140c01415010c150100150004e50114e501014380 3 5) (.L 7 0xa50028650100650000a50018e50128e501014380 20 10)), by decide +kernel⟩

lemma c0_1m4_1m4_1_0 : Ce 10 324 0 4 281020565771280 Gc0_1m4_1m4 1 8 :=
  ⟨33, 0x950964013511410024006400340094119400941854110402641151019401250454005100651175112511350974012509650474009504540104038504841175047411, 0, 0x103084040, 0x0, (.X 165 0x1055413852813512010543810151405491410152402891015442411460411525411125412925410121005431014831012831010d94811460c10402810c22811c22810035400d95414956411c12015480410403410053803941410021c00831c10036400c264114418128b24104050115310129310135020100844001d44074f44134f44100854001510020f54110f5417553c12852c100310000610000f1000051000121000040400054c00131000042400031c001810000c4c000c24000840001b1c201b6020106c001e30301678001068000228000234001650000550001400001500001210001d44001d54001c68201d70000264001908301950301900301564001548001228001d5400150000152800106800156400153c000f34001f48201f2820057c00052800054800030800031c00081c000318000844001d44001d5400205400084000026400156400083c001d3c00113c00153c000314000614001514000b1400057c001678001d70000c4c00054c00086c00106c001068001548001948000548000310000610001810001310001710001650000550000e50001500001400000228000b28000528001328001228000e28000028000234001134001034000f34000e34000034000a34000c24000b24000524000a240003040008040007040006040005040004040000040 1 10 14 (.L 10 0x152805432810152800c42815442810032800042800c128110128100a040 10 21) (.X 22 0x3422010022002010813400c100300000a0c10030000d500100a5410032800072800152800020400050400c12811c128154128108a04114a04138a04134a04100a040 1 13 15 (.L 6 0x534000e34200e04014134138d04100d040 13 5) (.L 28 0xe34038534100534014334100314014e0c134e0c100538000e34000338000d38300d04038d0c104334114a34100334000a3400c73412873410073401c134100734000d0401c834104834100834020134100d040 13 14))), by decide +kernel⟩

lemma c0_1m4_1m4_2_3 : Ce 8 4 0 4 280883126817808 Gc0_1m4_1m4 2 7 :=
  ⟨23, 0x64015401350934002400740054006400641125115101410051002504040374185411351174110402750465047401, 1, 0xc200304010210404e, 0x7601, (.L 57 0xe04000000500408010008100200008800108810104438100404000420004010120010100800000220100310100808000830000d30000830000800000534300614001120000e18000438000100000f4420103c00043830040c00080000030000160020165400104c00155000043800124c200b4800100400112000103c00013c000e18000830000d3000040c000b0c000328000808000a2400081c0006140004000001000003000002000 1 14), by decide +kernel⟩

lemma c0_1m4_1m4_2_1 : Ce 9 132 0 4 280951846294544 Gc0_1m4_1m4 2 7 :=
  ⟨24, 0x351154116411410024002511340064005400841104022504510064013509540184008504510184180403750465048401, 1, 0xc2003040106384055, 0x8601, (.L 59 0x154000000504d54100e18018038100134004034104d0010060000031810000c00020c100218100134004b34100d3810060c00020c00000c00070c00050c00101c20103c00121400113c00174830165c00134420144c00165400000c001434000e54300e3400165c001654000d5400060800014000144c00121400113c00013c00103c000100000e00000d0000020000012c000d2c000c2c000a00200a2000092000070c00060c00020c00050c00040c0 21 1), by decide +kernel⟩

lemma c0_1m4_1m4_2_2 : Ce 9 68 0 4 280951846294544 Gc0_1m4_1m4 2 8 :=
  ⟨24, 0x251134008411350951016401540165045400640084000402250451000403841835116411541141002400850475048401, 1, 0xc2003040102544406, 0x8601, (.L 66 0x1018000000541518101508054008100200008900125100154140100154004054145324100c5410090000022410134400090800090000094400094c00093400174c000e34200f3800075c30071400163c00061400151800035820040c001518300c54000c0000090000010000163c000044001200201244000c10001004000c54000908000c0000010000150000020000094c00174c00103c00163c001518001444000044001344001244001038000f38000934000c28000b2800092000071400061400040c0 6 16), by decide +kernel⟩

lemma c0_1m4_1m4_2_0 : Ce 10 324 0 4 281020565771280 Gc0_1m4_1m4 2 8 :=
  ⟨25, 0x9504351164115411941851012511240041000403940094110402250451003509650464005401640154003400850475049401, 1, 0xc2003040118344216, 0x9601, (.L 65 0x858000000520c58101834060034101800000f60100f0000023c100830020a30100260130120100130004030134c0010023c00183c00133c00134800133c000f00001748301754000f3800165400073820041c000c58000100000d58300c3400040c000c00000f00000500200614000260000804000c34000c5800023c00183c00133c000810001754001654000f5000134800110c201140000c40000f38000200000100000c00000d00000828000c28000b2800062400081c00041c00061400040c0 22 8), by decide +kernel⟩

lemma c0_1m4_1m4_3_3 : Ce 8 64 0 4 280883126817808 Gc0_1m4_1m4 3 3 :=
  ⟨27, 0x741864007400351051010403510065047504540164016411741174013509250941005400250404023504341854113511340025112400, 1, 0x30800401123844cf, 0x7601, (.X 205 0xa3010c420100d48049434114710155134114e10110a08114a1c108a1c14554c10c214120214114720100a3002843010043011c430134c1011560415491810402811ca00110a00135130114d3815532415134810032000081c00081000ca2011ca20110a2014565415c600104018128018118200120008100a2002942010151c00131c02875015541c12141c14d41c11941c11032c10832c12830413030411c30412c10c12840c11c40c12c310108310150734138734110734144d1c100154000a5400115400095400155000150000150c00153400154c00151800151400154800151000150800015800115800155800156000015800012c00010c00032c00196020096400094c001510000304300310000c10000908000608000018000014000008000f44000f10000e10001534000710000708000d14000a54000008200a00000a20000a1c000a14000a08000f1c00011c00001c000e3c300e1c00031c000d1c00071000111c00103420114000144c000918000908000a1c00141c001448000128000f44000a50000100000a00000a3800096400156800010c000a0c001134000e34000130001130000330000d30000a2000142000002000015800115800155800114c00094c00154c00144c00194c000f1c00011c000a1c00141c00001c000e1c00031c000d1c00012c00032c001718000a18000918001418000018000818001560001714000a14001514000014000e14000d14000814001614000714000614001548001448001348001140000f10000a10000010000e10000310000d10000c10000710000b10000510000a080009080000080003080008080007080006080005080004080 14 21 36 (.L 20 0x131c01d14c10114c00131c044f4c11cf4c100f4c000000500e48038d48100d4804953410153400111c03475414551c10151c01ce541495381015380 7 19) (.X 15 0x1ca54100a5402875410151c01cd5412845413445411c454101534001510028e54134e5411ce54110e541015380 0 1 7 (.X 56 0x10000150000002000081002040012001011801010171c00001c05c61c10061c11ca18110a18100a1800071800001002841811c418100610100610018210100408010b08100b08000a2c108a2c12842c100c1c01c33010031400033000031c02c328130a0c120a0c11ca0c100a0c000b1000cb28110a2c101518018054100a2c02c12810012800011800150000000c00003002800411800415410010c10013010012c1001001000 5 6 20 (.L 31 0x32c02d70c10170c00cc5c10172c05c52c100b1405c50c12c31410173003075c10171c00172c00c05c13005c11c05c12c05c10170005c500100014000814100314000814000b1400c41412041412c4141005100206141106141006140 11 3) (.L 20 0x31400c81410031400ca14120a14100a1402811410c1141001140015140008140040141540141200141015140000140046141546141006141006140 5 3)) (.L 30 0x70800951c10150801c35410835410950c10031c00d51c10150c00c05411c05410150005470010801c10001c05411c10011c10811c10011c01d50410c154100154054a0410012800010800000c02800410800410c1001001000 2 7))), by decide +kernel⟩

lemma c0_1m4_1m4_3_1 : Ce 9 136 0 5 280956409701648 Gc0_1m4_1m4 3 3 :=
  ⟨27, 0x450035188518650075002604251861008511510065110502461105038500460985017511750186047604610165013611350026112500, 2, 0x3080040107484189143645054, 0x87013200, (.X 154 0x1404000000500a1c01d528110d1810405010404410c264100d3c00073c00063c028f5413553c11d53c11953c10153c02935413d35414430413c304144e0c13ce0c134828154734110d1c12053411053415461c15050414503813d038100d5400151c00151800115405534410153c04cf4410113c10913c15513c14cf28148f28110a3c114420100114000510000d44000d0c000d00000d28000d08000d54000d04000d1c000d18000d40000d10000d14000d30000304000114000338001630201758000d40000e0c300e04301038001768000008000940000910000d4400006820000820110000115000110800115400033c00003c00122430123c00023c00093c00013c00103c000f38000d28000a2000113c000a3c00133c000a10000828200810000f1000175800110c00176800110000114c000a48001150000050001108000308000008001908000a20001154001354001104000304000004000d1c00111c00151c000d60001718000d18001118001618001518000718001140000940000d1400141400081400011400113c00033c00003c000a3c00133c00123c00023c00093c00013c00103c001138000338001038000f38000d30000b10000a100009100008100007100006100005100 7 18 30 (.X 25 0x3d13414503413d034100d44000d40044f34140f34134744134644101118044f1810111c00063c044f1c11873c10073c03ca1c100d3c03ca3411cd28100d28034728100a1c02921c10121c0 1 17 8 (.L 25 0x23c00833c10030800033c008d0c13cd0c100d0c00c03413c03413413c100d00034f0010803c10030000003c00c10013c10010013c00c13413cd04100d040000040351041011041011040 15 2) (.L 3 0x11500501441011040 20 17)) (.L 22 0xf1001063c10063c00061003c91811091810091800000450121c048a1c100a1c01cd28100d28028f3413443c100f10028f1c13473c11073c10073c03d21c10121c0 4 15)), by decide +kernel⟩

lemma c0_1m4_1m4_3_2 : Ce 9 132 0 5 280956409701648 Gc0_1m4_1m4 3 4 :=
  ⟨27, 0x850046098518750161017500451826116501050365008604251865117511250076042604510061008501050285114611450036113500, 2, 0x308004010f10428c1435054ce, 0x87014200, (.X 176 0x138000e0c00533810d33810133800000050063c03c91810c25013d024134b08104020108814104b3814cb38149128134b00114b0010402c14c02c10014c13482c11482c14571814964415d64411852410091401482410093c000920024720101114000a1404471412871412471412051c12030411430413964c148f28140a3c124a3c108334120d0c114d0c14913c15925c11051814861410135800124400004400113400112800111800110800110c00113c00112c00111c00125800115800116800014c00135800010c00130c001568201540000a4000103c00013400113400030430034c300d0c00000800100800002c00022c001230000d30000020000e20000220000920000b00200b0820082c000814000114000014000d14000214000c14000314000b1400043030051000171800121800121400111800100800102400061400081400051c00010000014c00116800171820125c000038001264000134000034001228001128001528001160001218001718001258001158001358001758000e58001540000a40000008000d08001008000a24001024001230000d30000250000120000020000e20000d2000022000092000010c00130c000d0c00020c00080c00123c00113c000a3c00103c00093c00002c000e2c000d2c00022c00082c000114000014000d14000614000214000c14000814000314000b14000a1c00091c00081c00051c0006100005100 5 11 27 (.X 28 0xd0803430810020c00800c10c108108034134308108b0c10010800003400000c00800413410010c100100100000b04108b0410032c03452c10c52c100b14108b1410012c00032c004e2c10ce2c100e2c000b140 4 15 2 (.L 35 0x11400401410001400111410004400034411434410110c04450c10431410031400421414421410c214100214000244115108101108000d44108d44114d44134b4410cb44114b4410113400112c03454412c544101114014644101118044f1810063c01843c100f100 5 1) (.L 10 0x1214014a48101228000a14048c28114c28148a30100a30000004500f100 5 18)) (.L 14 0xe20020138100e20020038100120038004120004138100100100004500100114004b14100b14100b140 8 14)), by decide +kernel⟩

lemma c0_1m4_1m4_3_0 : Ce 10 276 0 6 281029692585488 Gc0_1m4_1m4 3 4 :=
  ⟨30, 0x560036189618960076008600710027042600970457098704610057118611761127112618060376018601710146189601060296114711460037113600, 2, 0x308004011410448f1431c534c, 0x98014200, (.X 172 0x37000c170101c04070c04100330000c0400cd30104d30100d30000000501418051718134030104030145004104044104f14104070128b48104e3c10c21c15d25012944811882c12882c10013411500c13d500104054144e40114e40100b1400121402d71414971413d154120918128b5015c518110518128614130834120a24109114131114101114155114100a2000032c00142c00172c00062c00002c000b48000b28000d20000b20001a2c000334000d20000304000d0400034000100400186820196000100c301034301004301038000e04001d64000200000254000054000f28000f38000244000c4400004400150820157420150020115400111400043c30051000062c00021400001400151400054000053c000538000504000614000624001114000628000528000918200a2400051000145c000334000308000200000c00001d64001960000c70000070000244000c44000044001b2c00142c001a2c001448001748000048001948001848000b48000254000c54000054001154000314001714000214000c1400061400001400111400151400034000114000054000175800003c00113c00153c00053c001428001328000628001228000f28001138000538001038000f38000624000a24000304000d04000004001104000504001004000f04000e04000d20000c20000620000b20000a2000092000021c0006100005100 5 0 18 (.X 19 0x30800800c10950c10035400c15410030000dc0010035400150400cc54104c54100c5400151400c50013c5001080141540141000700000140 15 18 7 (.L 18 0x214008314100314014b0c10032c00c02c11402c10002c00052c100b1401462c10062c02d41810141801845010141000000440123c0 5 2) (.L 10 0x528015228101214014048100048001228000f48114f48128f4810123c0 10 5)) (.L 15 0x1104044c04100c44044030104030100130104530100c140000040301141005041445041005040040141000140 1 17)), by decide +kernel⟩

lemma c0_1m4_1m4_4_3 : Ce 8 4 0 4 280883126817808 Gc0_1m4_1m4 4 7 :=
  ⟨28, 0x6400250454003400350964117400510074117509740154016401510124003418541135112418251104024100040374187504710165046101, 2, 0x38308e04014a3052091034c4056, 0x32007601, (.X 136 0x20e24100e24024d38100d38034638138134100134034604104818138818100818020e18100118000e18004518138518118b14100b1400051802c71411871410051c01d11410111401434410034404530c10130c000000400158058e04120e04134138118138100138004038115044118a2013905814410c101718018b5c104538140e14118b2810474414c744124e2010011c00051c00541c11541c100114001414000b14000314001014001114000518000138000e40000e20000e14001514000e20000a20001b54201b6400172c000a20300b28000b1400196000162c001640000d60200d18000c1800091800051800071800111400135830131c000b1c00111c000718001960001044000f4420103c00141c001b04000134000150001b6400016400146800196000013800172c00162c001728000b2800010c001740001640000e40001344001044000d24000e24000120000e20000a20000114001514000e1400031400141c00131c000b1c00121c00111c00103c000100000e00000118000d18000c18000b18000a180009180008180007180005100 8 9 3 (.L 3 0x9180188241009200 6 9) (.L 10 0xc18019730101730000c1805ca30118a30118c28100c280000044009200 6 12)), by decide +kernel⟩

lemma c0_1m4_1m4_4_1 : Ce 9 132 0 4 280951846294544 Gc0_1m4_1m4 4 7 :=
  ⟨28, 0x8418850484008401841134183511350964113400541154002400640064015401241825110403510141002504040251007504710165046101, 2, 0x38308e04015558528b11a5c4053, 0x32008601, (.X 146 0x2cf28100f2803c72810072802881c10072002091c11d12410072400094401c524144524100524015824101824025a60101a60061768101a5c00000046026813c12815854410130402880414c804145258144f4810012001c02010402015871410836814473c124d6010070000061c11841c10101812c828124c34120c4c10014011d52810052402441411c51013482413082410492016055c11d154101a24000724000c24001824000944000904000910000c20000a20000920000120001924000a20001528000e64201038001004001528301544001444000944001048000f48000c4c001344000758000718000f4820073c00072c00072400182400174c30055c000544000714000d6000056000055c00051000075800075400071800101800020c001a0c000714001614000d60200d3000073c001038000260000d6000056000072c000f2c001550000c50000728001528000c4c001648001048000f48001b24001a2400192400055c00185c000744001644001544000544000f44001444001344001244001004000f04000e04000004000a04000904000d20000c20000b20000020000a200009200001200007100006100005100 10 11 7 (.L 3 0x72c01ca2c100b280 11 7) (.L 9 0x1444045650101650001644051558145558101654000004400b280 17 20)), by decide +kernel⟩

lemma c0_1m4_1m4_4_2 : Ce 9 68 0 4 280951846294544 Gc0_1m4_1m4 4 8 :=
  ⟨28, 0x3400840054006400640184118401841825045100540164113509510165040403341835112418240004022511541141008504810175047101, 2, 0x38308e04014a2c5189103584350, 0x32008601, (.X 130 0x24818100818020418100610018e10100e10038c10100c10010730100c1c01d530100c5403035410150c05560c10160c000000420118100d40040e34110138118e04100e34000e04034038104038131754100f1001053c15410c10475415ce30134c38104c38110a18124e1810003400013411cd0413915c139140154758110528100c1c000d1c03121c13521c100e44000e18000c38000c34000c54000c48000c04000c0c000c10000c68000c38000e34000e04001868201960000e18000a1800196c000a18300a14000f14000c10000b1000091000086c200810001044001014000c5400071000164030161c00151c000d4800074800196c000c38000038000e5c000b24000e24000920000c68001934000c34000e34001654001754001960000d60000e4400175420174400104400161c00151c000c50000a18000e18001348000d48000748000a3c00113c000a14001014000f14000c04000004000e04000804000d04000604000c0c00010c000b10000a100009100008100007100006100005100001100 9 10 10 (.L 14 0xf10010b3c100b3c000b1003ca2c110a2c110b28100b28000004400b2800091802c928118a24100a240 4 15) (.L 7 0x91001062410091800000452c928118a24100a240 4 9)), by decide +kernel⟩

lemma c0_1m4_1m4_4_0 : Ce 10 324 0 4 281020565771280 Gc0_1m4_1m4 4 8 :=
  ⟨29, 0x34002504540064003418241824002511350935115100940104029411541141006411510194189504940065040403540164018504810175047101, 2, 0x38308e0401536055571093c41cc, 0x32009601, (.X 147 0x5d654101558058d54101534054b34154134100134000b3400463412c634134e18100e18000d18039018135018101018041118101118018944101124044f2410093c000000458154100730030b1c154b0413412c14412414541810012c000b1c00402c11c02c10001c04470410011c13535415cb54101434034c5012d43011d044101430044550130550150e3010462c11c62c150b18134e4c14503c10074000101801d240119240101218000e18001118000118000918000718001418000d1800012c000b54000b1c000b50000b18000818000b5400154c001920201a64000e50001354300e4c000e18001c68000d18000e30000530001734001834001670200d58000d40000f3030103c001118000e40001140000d4000103c00121c00044420051000124000012c000100000b00000154000b54001c68000124000b5c001760001a6400126c00121c00011c000b1c001a1c00191c000e50001150000b50000e34000134001534001734001834001114001414000158001758000d58000e4c00154c00144c000d4c001240000e40001140000d4000113c00103c000e30000d30000530000118000b18000a180009180008180007180005100 19 24 9 (.L 5 0x173403555c10155c00000450184c0 13 23) (.L 14 0x174c04d55c10155c00000450184c04d460101850050d6010183400174c05136013536015d84c10184c0 19 23)), by decide +kernel⟩

lemma c0_1m4_1m4_f0 : Ce 8 68 0 4 280883126817808 Gc0_1m4_1m4 5 0 :=
  ⟨34, 0x2509740064017101651051013509750404037418610154016411350454113511750925117411310074016504540064005100251024002504410035102418340004023418, 3, 0x39a78e3170120804070da34330d, 0x760432037602, (.X 226 0x1934017163416563416c538134538159a30134c68104c6815d654115f5814c508159c5c101b5405566c111c4010dc4014d070101d4007614015996816d968171048115240105240130134158d04178d0410056c01536c15536c10536c14c51c12051c10052002061415021c10131800101804c11814011810011805011411811411c50410850411850410050410c010115348105348114d7c175c84100c04001904030904150904164904118904169970159c64179c6416dc64101670002170001370001270001070001c6c000c64000964001664000564001364001264001064001c64001b64001934001968001908002064002174001d70001c64001c68000a80200b28002140001d40001070001240000b0800140800070800124030134800134000136c00136400161400050c00070820051c000564000508000518000500001354000b08000534000e3400193400057c001f34001634001654001604001304001204000504001004000e04000704000204000f54300f04000d04000c24000c58001758000c1400161400054c000c2c000950000550000c74002174000548001348001410000810001d1000050c00040c002140000540001340001d40001240001770001670002170001370001d70001270000470000370001070001f3420167c00057c000c38000538001c7800051c00131c00141c00081c00031c00166c00136c00126c001c6c000e6c000c64001c64002064001634000534001c34001f34000e34001e34000c68001668000568001d68001c68000e68001b68001968001960001754001654001354000e54000508001308000b08001408000408000708000904000504001304001204001104001004000f04000e04000704000d04000204000c28000b280009180005180008180004180007180005000004000003000002000001000 1 26 2 (.X 32 0x1536410536417191414c564104564100564001364001c0401416414c164171904101904004d64101934065a34100d68064c34100000474c04134530104530164c14100c14014130134130100c04001d04034168131a04175a04165a04101a040 1 20 20 (.L 40 0x70401d00410100400594010106406454010054001474010101c00000451416410814814120416520410126404816410120404820414020416420410020401426410590810120800100800190804930814130816530810130800944c10874c14131c10131c04d41c10135000141c04c15011c1501014040 1 7) (.X 11 0x181101114041114141045501005500004040002040141501114041094041014040 6 4 24 (.L 51 0x120400424810120800000444011c10870410070401d004109004101208009c48101270001c0804857010857010100400594010054800057000101c00106400100804901417101411c54016454010854010101c04041c10100804040810054004041411c51010851010044000081020081c02041c10041c01c21010040804011010811010051000040401461014061011c6101046101004180 1 18) (.X 38 0x49b00149b1016c10010101c01c540100540041c1411537011414010137000100404c170141c04141d04101d04001c0400010006c110174404140404170404100404101b0006c50010450010057000050000046c04041417041410041416c51010051000040401461011c6101046101004180 7 4 36 (.L 18 0x120400424810120800000440101c01c34010120804840810034004050c10050c00c41410040c00040801471010c71010871010041c0 1 18) (.L 11 0x10000120410120400120000424810024810120800000440101c04041c10041c0 0 1)))) (.L 58 0xc5403175410175405565c100c5c000c5400175805d63015563015cc58100c58058530154e30100c14000c38014d30138d30100c34000000500d68069934100c5c000008500e54055b38101e68069978101e64001934078164134164100e6c03816c11415816d60416560416dc04104d70165c34101c3403417016da38159a14100568000e68001e68001604001c04001b04014168138168178168134168159a04171a0416da04165a04101a040 21 12)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c0_1m4_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 0) (hb : i + 4 ≤ j) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc0_1m4_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc0_1m4_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m4_1m4_0_3 H0 o o'
    · exact gs e [i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m4_1m4_0_1 H0 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m4_1m4_0_2 H0 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m4_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc0_1m4_1m4.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c0_1m4_1m4_1_3 H1 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c0_1m4_1m4_1_1 H1 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c0_1m4_1m4_1_2 H1 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c0_1m4_1m4_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc0_1m4_1m4.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c0_1m4_1m4_2_3 H2 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c0_1m4_1m4_2_1 H2 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c0_1m4_1m4_2_2 H2 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c0_1m4_1m4_2_0 H2 o o'
  have H3 := snoc H2 R2
  have R3 : Tru n d b i j (Gc0_1m4_1m4.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m4_1m4_3_3 H3 o o'
    · exact gs e [i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m4_1m4_3_1 H3 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m4_1m4_3_2 H3 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m4_1m4_3_0 H3 o o'
  have H4 := snoc H3 R3
  have R4 : Tru n d b i j (Gc0_1m4_1m4.getD 4 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c0_1m4_1m4_4_3 H4 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c0_1m4_1m4_4_1 H4 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c0_1m4_1m4_4_2 H4 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c0_1m4_1m4_4_0 H4 o o'
  have H5 := snoc H4 R4
  exact gf e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m4_1m4_f0 H5 rfl
def Gc0_1m4_1 : List ℕ := [129745913238016]

lemma c0_1m4_1_0_3 : Ce 7 0 0 4 281432882631696 Gc0_1m4_1 0 3 :=
  ⟨24, 0x350925095401510165106418040365043541510025416411540025045411640064013504040241003511340025112400, 0, 0x43081040, 0x0, (.X 230 0x2113013044412444411444414d110121124130944114944110944100c44000944001110030544124544110544100c4400111403074411474410074404411c10011c01c40412893410171001495c11095c11c90411490411090410493010832413090c12890c11490c11090c159530100d18034018104018118a10101114010528144a14118a14100d28000a24000a0c000a44000a14014e28128b20110b2011820013400813000812800812400811400812435815810c124c1c100b3c03c22c11022c124358100a24000a1402442810c42811442814940414d40411d44411c53013040012440011440010401011801010551c15151c12551c149140100044000144000a4400094400134400084400024400034400074400114000111000015000145400144c001444000844000d0400015000014c00015800013c00010c00160c000b2000081800063c00012400172400030430090c000944000b08000808000218000008000018000710000c54000c24000008200010000a10000210001110000510000744000710000014000114000c1400091400021400031400071400051000151c000b10000810000e14000034000004000d0400125000015000003000013000122c000028000d28000e28000b28000154001454000c5400155c000024000d24000124000c2400152400172400124c00014c00144c000158001558000958001220000b20000a20000008000d08000c08000b08000a0800090800080800010c000c0c00170c00090c00160c00020c00011c00141c000c1c00151c00091c001244001444001344000018000b18000a18000818000218001240000140000b40000840001140000d3c00013c00023c00063c000014000114000e14000c14000914000214000314000714000010000d10000110000c10000b10000a100009100008100002100003100007100006100005100 5 0 14 (.L 25 0x34400c54410031400c21414421410021401510810020c00024400c9081449081009080086241080241009180245181240441140441000440006140245001445001080141180141000140 17 3) (.X 114 0xd48034a4810120c00d74810122800125c02844815c448101210048810100810010c2014882810123c048b3c100b3c004f1812c63c10013c00063c000d3c200d1000063c01063413cd18100d18018234100d08000d18008a34118a34100d04000d28000a20034928120928100a24028024100c20020630130418134610120610100024000c18000610000624130918110918100920000918020224118224120230100c1802033011833010125c00171404845c11445c120228100c08000a0800090803030812830812430812020c11820c10020c00170c00080c00020c00171002840c15c40c12040c10840c11840c15c310100c0c00d630130958100c5800095800031003045812445810d61015813014931010131000161004c110158110100d040001100340041100041305081245081000040001300001180005041305041185041001140245001040141080141180141000140 1 18 13 (.L 10 0x63c03d218101218018d48100d4800123c03414811814813c1481012040 15 6) (.L 9 0x160c05920c10125800120c00124005814810c1481401481012040 3 22))), by decide +kernel⟩

lemma c0_1m4_1_0_1 : Ce 8 8 0 5 281437446038800 Gc0_1m4_1 0 3 :=
  ⟨32, 0x51016101261026043604361025013501461145186100251826510502760435187518050376102609510045017501651176094609751165013611350026112500, 0, 0x43081040, 0x0, (.X 317 0x28600100b18178e20134e48134e2c120b38148b3812c838148838100b3800083800123402d238121238134e48100e48048938100938039124101124044124100904024b04101124025c44124638100e18038c18134c1810062812c62812880417484c17084c10d05817d64013d64012880c17080c121c7414dc7414db68105b68100a20000e1802862010081813881810442412c910159270125270175c48121440115440100b1800d22c10522c11922c174b48158b48140b48120050104050114050124418169b0014c06c10406c100e3400113812d13810913814113814913813513810c848104848118848120c78178c0c164c0c134c0c171458131720148b0810061403041411841410c24011c420104810101d2c000370000870001c48075c2c10cb70120b70148b70101170001370000b7007152c16d52c101148000e4802d25414554817154813954813035c11970c15c13010c13012013010452415052014052010c814104814118814120b00114b00148b0016c02c10402c125214151214141214101538001138000038000238000838000c38000c34001e3800160000000800004000006c000c0c000c04000304001304001e0400013400170c00170400162c00000820002c000b08000b40000b70000b38000b10000b2400093800170c30170430172000032000081c000804000838000818000510000b48000948000348000848001348000148000814000548001548000548001544000c5c00160000110000162c00152c00112c00002c000c7c00167c001108000008000b08000b24000c0c00170c000b0c00020c000a0c001650000050001640001140000040000b40001f40000240001440000c20001720000020000b20000320001420001020001d1c000a1c00081c001d4c00004c00034c00144c00084c000c78001678000a78000378001078000878001d70001670001570001170000070000b7000147000137000163c001f3c00103c00156c00006c000b6c00026c00146c000c04001104001704000004000b04000a04000904000304000804001304001e04001138001f38001038001e38000f38000c64001f64001e64000164001d68001068001c68001b68000c60000360000160001960000c18001718000a18000918000318000818000014000b14000914000314001414001014000814000114001648001548000048000b48000248000948000348001448001048000848000748001348000148000548000c34001134000334001034000f34000134000e34000634000c10000b10000a100009100008100007100001100006100005100 1 0 4 (.L 32 0x34800c248100248008e4810020c000348000238008e0c148e0c10833810033800c038148038100038039200108048100048000148108148138148100148048e0410c138100138038b0410000c000b0400020400c10012c0041080041000040 18 3) (.X 67 0x2d23c12d26412d27c100f4803cd4811923413cd2c12887817cc48164c4817cc2c164c2c12c830114830148830178c20101f4800194800123407cc48164c48134c48100b3013031413034810033806c20c13820c10020c00031400034803032c108b0c128b0c170b0c16cb0c118b0c114b0c148b0c100c20000c14000c48000b0c020b30114b30148b3017cc2c10cc2c164c2c100c2c000b3403012c13412c10000c000b04000a0400130400014803010010c10012c00412800415000414c0041680041480041000040 16 3 35 (.L 178 0x1a60069360101a6006906010136004c160168160100160060004101060005000160040100040000060041900161900100064000b6416194012d06410166414166410166405816412c16414016410036014c36010436010036000016406190c10036410436412ca0412c428100a1002c828110828101f0c000b6400d97c12df64100364065e0c10160400100400c178159e04129e04141e04100a78000378001e04001e64001e38000b7c001f38001f64001960000a78000a10000a64300a60300a2002872010081c01dd20101d20001d4802137414937410034c001304001d4c001370075a4c171a4c10136800016804c368104368100368069b0c10000c00034c00036c00140c14d40c16d40c10035000cc50100c5003015010140403035010435012d27c100a78079628101f4807cf4817cf2c148b3c100b3c000f4802c53c14853c100f1401463c100f1802c83c11883c11483c14883c13cd18100f1803d01811833413d014104c5810083c03d020118c34101600001c5810162800167000166402835817035816435810160c001f0c00035000037800033405900c17d00c15100c17900c16900c13500c100c58000c34001020001018001014059030151030135030100c40120c40104c40164c40160c40118c40114c40100c4000034003124010d240100c40000b4000106400106000101800104805900c13034012c3401203401643401603401183401143401483401003400 24 26) (.L 12 0x1004004b40105240100b4000100400103800104802c3401043401383401483401003400 1 16))), by decide +kernel⟩

lemma c0_1m4_1_0_2 : Ce 8 4 0 5 281437446038800 Gc0_1m4_1 0 4 :=
  ⟨30, 0x360446047518651046104518750065000503260436102610250065017501610176047511510061004609410036090502651126114611450036113500, 0, 0x43081040, 0x0, (.X 273 0x5d53012c55413055411855415d51413952c130b54118b54114b54100b5400153000151402c654130654114654154d2c100b3402c634100d18018f3410153000151803553c130f54118f54100f54000f3405443c13443c100f1003cb1014dd10101d1001017414dd04101d04004a74100a04005c2812c50412850412031c12c31015c02c10402c11002c10407411007410451811051810861410831412c50c12850c11850c10594c11194c14ce1015503c11103c131100115100104044110044105c64111c6412c070104070110070165c00100930010c4012503015c200170200100b18108b18130b44118b44114b44100b2402c524118524100b4804942c15ca2c170a2c150a2c140e5413463c13840410011011c110124530110530101518000d1802c62815ca18170a18154a18134a1813c63010013800025400154400153400151400151000150c001038000e10001754000b54000a54001054000054000f54000e54000110000e1000151000010c00070c00150c00040c001754000a1400091400011400151400051000030430031030050c001770001758000c14001c00001708001c08001608000008000044000244000218001118000614001030000c18000f54000b00000b3c000b50000b08000b54001100201108200b44000b18000018000118000f18000c1800061400061000060c00103c000a4c000a34000b18000a18000a14000a0c00172c00176c001728000b28001b68000a74001770000b70000a70001a70001024001b64000a64001a64001d64001c64001758000b20001d20001700000b00001d00001c00000b04000a0400000400011c000b3c00103c001038000138000b50000a50001708000b08001c08001608000008000a4c001d4c001c4c00194c000e4c001b54000e54001a60001960000b44000044000244001734000b34000a34001634001534001448001348000b30001030000030000f30001130000b18000a18000018000118000f18000218001118000c18000b14000a14000914000014000114000214001114000c14000614000b10001010000110000710000f10000e10000d10000c10000610000510000b0c000a0c00090c00080c00010c00070c00020c00060c00050c00040c0 4 0 7 (.L 72 0x11800401810001801950010005400035411835410150c00431815460c10060c00421815421810c21810021801950810025410025405450810021401430810020c00800c10055411915411515410d15410154405464410111810911810111801844410061001445410c454119510101510001110054b10144b10100b10010e2c10111400110c01414411014410c144100b3803812c11012c10001400000c000b0400013800010800014401410010c10012c00413800410800414400410000400003800440013840011440010c40012c0101440101000100 6 1) (.X 75 0x3066c11466c130668101b1806d71816d73016d714130b5c118b5c114b5c10172c00171802cc5c118c5c16d73010173005dc30169c3015c030170030165c28101a1800191805dc18169c18165c1815dc2c165c2c128b70130b70118b7015c018170018100030000018030500118500100b70001c30001c1800001402c570130570118570101c14101714001c1405c21417021410021401430817020c10020c01c30017000c10800c101d0c00c174100b1c01c12c10c470100b0401c10012c00417400410000400000c000b10001c1000440011c40010c40012c0101700101000100 19 11 14 (.L 54 0x1c01d900101900001d64101d6400191c07436411c36410190c00c964100964065a24101a24024c68101a30069b3013056c101b30001b1403066c11466c101a2402466813066810190c064a0c100a0c029d0c101d0c00c874101d2007532010084c02074c10074c01c14c101b1802466416d918169918101918018a64100a64000964028b64124b64118b64100b6400014c06532c120b4c104b4c11cb4c100b4c0 7 0) (.L 39 0x190c065c0c10190c06490c100964000918064b24118b24100b24000b6400090c02432c16432c124b0c100b0c001c0c00190c02d30c17130c16530c10130c00c44c10ca4c10194c00131000126420124c200b48000a4c001c4c00131006532c14932c128b4c170b4c110b4c10cb4c100a4c000b4c0 3 25))), by decide +kernel⟩

lemma c0_1m4_1_0_0 : Ce 9 20 0 6 281442009445904 Gc0_1m4_1 0 4 :=
  ⟨36, 0x270446018600710087098618470476000603870447104760361886113709376157095600561826004618410061007601860106022711710127095601761157114711460037113600, 0, 0x43081040, 0x0, (.X 419 0xd18185b58169b2815856c13456c12856c100d68058d6c128d6c114d6c121b34169b3410166c001b34001b14000a20000a68058a6c134a6c114a6c121b28169b2810166c001b28058b6c128b6c101b2c06c12c10012c02d004100b2402c024119400100d1801963413442412c42413440412c40410452812452813528413450c12850c10403412403410d244151d6410c23c11023c10404012404013100012d00011855015173c150074165d0010841414841413451012c51012851011851015c12410012413835411435410405c15c82414482413c82410c920104920114920110920186334108310148310174f44164f4411935810164c04c55811855815d61410961414961414561413d61410161410061401531810c53012453011562c15ca58108a5812ca58148a58144a5813ca58100a58175a6c161a6c165a6c101b28000a6806e02818602816a028130d4012cd40114d40175c68161c68165c6810238400232808ca3415cd28108d2818cd28148d28144d28140d2813cd28100d2810226c08886c12c86c10c248158c4c12a08c134b30128b30140b30100b30104c2c124c2c120c2c114c2c110c2c10c91c10491c11491c11091c100320000120000c2000092000081c00081400081000176c00036c001d6c00026c001b34001b04001b2c001b48001b44001b84001b80001b40001b24001b68001b00001b14001b10002220001b20001b8400035400030400032400012400092000091c000310000110000910001c84001c68000314001b1400011400131400091400040c300404300424300510000238001c48000248001284001d00000200001200001100000f00001740000240001240001000001630001614001734000234001b34000d30000d8c000d48000d44001008201048201000200d40000d3c000d00001b2c000d2c000b44000b40000b00000328000228000128000a48000a40000a24000a00000a14000a10001628000d28000b28000a80002180002068001c64001758001774000388001d70001608000308001d0800176c00226c000354002254001734001634000334000234000304001504000d04001630000330000d30000130000d8c00175000035000162c000d2c00012c000c2c001728001628000328000228000d28000128000c28000b28000c4c001648001c48000248000d48000a48001744001644001d44001b44000d44000b44000a44001244001c84000d84002384001284001184002380000a80002180001740000240000d40000c40000b40000a4000124000173c00163c001d3c00023c000d3c00143c000a3c00113c000324000d24000124000c24000b24000a24001720000320002220001b20000120000c20000b20001120000f2000092000031c00011c00091c00081c000360001d60002260001c60001b60001560002218001318001818001768000368001d68001c68001b68000d68000168001168002168002068001068000968001868001700001600001d00000200000d00000100000c00001400000b00000a00001200001100001000000f00001a00000a7c001b78001d64001c64001b64001164000f64001864001a64000338000238001838000038001714001614000314000214001514000d14000114000c14001414000b14000a14001314001214001114001014000f14000914000814000714000014000e14000310000d10000110000c10000b10000a100009100008100007100006100005100 0 26 33 (.L 15 0xa00028100100128029a04100168000968000100000a00000900004068124068105a00129a00125a00101a000 0 10) (.X 6 0x6da5c16da4015c06814006816da00101a000 5 8 34 (.X 175 0x6c508148214148210100214000210014308110308114348110348100384029a0c145a0c185a0c101a0c10030800034800036800800c14800c16800c10900c14900c10901014901010801414801410c16810c96810d06c10506c12906c11506c11106c10056c105a28101b4000902814902816902810102816ca40100a4000892816c92814892814092816892810014800016800030000001400001004800416800410c10011410011010010c900128900114900110900100a2400c96c10496c11496c11096c129b24185b24101b2406cd24100300000c0c10c930100c2400cd30124d30100d3010c144144b0410492c100224001224000968009024149024169024101024025740140d5c10001000071010034000101400101004900416900410c14012414011414011014010014000010006cd04148d04140d04168d04100d04100c28030828100148001224004848124848100700000710000d1c110d1c10172402405c10090005d100125100101124004d44128d44124d44168d44100d44100b24004d2c124d2c100224024808100b44001734000d04000d30000d2c000d44000d24000d1c000d1000022000122005c83410483413083412c83414483412483411c834110834108d20148d20100d1c03431c11031c10033400034403480c14480c11c80c100320000d20000120000a2000081000c5201085201345201045201285201485201105201008140 33 17 4 (.X 29 0x2846c10046c101b1000c42810442816ca10100a1000d22816d228105228111228100a4800126c129b48101b4800121006c548110548101214049c14101c14015670101670072158101684058d84100d840351841011840 10 3 32 (.L 15 0xa00000128100128029b04101b04000a0000406c129b00101b0002836c10036c10036c06ca0c1043281003280 0 10) (.L 3 0x2280083281003280 10 2)) (.L 17 0x228029b0810026c00836c12836c10036c00032806e10c12a10c128984100384000a8400212400d1841291841251841011840 10 2)) (.X 19 0x3451c12851c100a1c000714028d1c114d1c100d1c01c934100d24024834100a1c01c928100a24024828100d20000a200345201285201008140 5 15 14 (.L 48 0x12800572810170400172800475c12875c10571c128d5c10173405c73410171c05c31c13431c10031c00cd1c15c41c13441c10071001cd10100334000d1000cf34110f34100d3c00c93c13493c11093c10170c000f2405cf0c12433c10c45c10445c10171002443c15cf1010c55c10455c11c55c11055c10033c000f1000171400c53c12453c11053c15cf14100f140 10 1) (.X 86 0x38001738144f00100f0000143c10143c03c350115464101b6400146400006400193806c364150364100364138364100364065d0c14437413c37410037400035000030007570c15170c10170c10170c00173800d55c13955c101b64065d6c101d6c001b0007576c10176c10176c00175406c15c15415c10170405435c10435c17570c10116008954416154410154405cf54144f5410173805cf38164f3810170c00034400223c00153c000f6005cf0c144f0c164f0c18833c15433c16033c13833c100f3803c23810036c00030000023807420c16c20c10020c13830810030800c50810033c00153c000f3800c53c15453c13853c108f14144f14164f14100f140 5 34 28 (.L 47 0x34400e24418804410038800c48810221000068811068810060000061000221800221820226c08986c10060006c06018980016d800145800119800101800000e6010183806d960101960139960101b6006dd60101d60101d60001864074f60164f60100f6007516013d16016516016226c10226c06d18816224410224400c5881445881005881105881022140 17 3) (.L 13 0x225005038810038800225000d988151988102264064f8810223c05058813c5881645881022140 20 34))))), by decide +kernel⟩

lemma c0_1m4_1_f0 : Ce 7 4 0 4 281432882631696 Gc0_1m4_1 1 0 :=
  ⟨22, 0x6411640154016400641804030402510135116504541135092511250954003400410034182400351051002504, 1, 0x4d181243, 0x3200, (.X 205 0xc528134b00100f38114b4013cb4013901412c54013c540100e3c000540000b4003903c114f4012cf40140c14100530014f30100c3c03d430100800039000121000100f4000100003105013d440101440101440040c50100c50051330110f2c10052801552810d52812c610100c4c04d230110f0010152800124c055328148a4c130a4c140700141350100d00000b0003450012c500130f50100f5012c938110e2412c31811830011030014ce4012c920100c3c000f4003013c14013c120934114d2413cd24128b54114b3413cb34104b34118504101000000f00004f14100f1411853c11053c10053c14882813082812903014d03012103011cc40104c4012104815450c12c50c13c50c13c100100e2c000e4c000e24000e20000e40000640000540001440000340000a40001340001024001020001240000748000730000740000c2000071800060c00040c000640001240000c40000340001004001020001000000740000700000920000d24000b28000b40000b24000b0400154c00031820050c000540000500000b3c000f0c001440000e40000e24000718000748000d14000614001514000730001230000530000e10000610000510000e2c000d24300d2c00062c00152c00052c00042c000d3c00063c00153c00053c00143c00043c000b3c00060c00150c00050c00040c000b0c000f0c000d28000c28000b28000608000408000e4c00154c000c4c00144c000a4c000e40001240000c40001140000e24000d24000524000b24000f24000d04000604000504000c04000b04000f04000e20000d20000c20000b20000a200009200007000006000005000004000003000002000001000 8 5 22 (.X 30 0x2090c100338100e0c03c53810c538100b20100b2002c52010c52010052000032403891412091410c524114b3813cb38100b38100e2c000e3c00052402c53813c538100538124e14100e140008000388141248141005201005200 3 4 23 (.L 38 0x30000c20010020000050810050800841410030801460810c608100608100608008b1811832c108b0c10060001830012cf1811833c100b0c000f0c00030002ce0c13ce0c100e0c100e0c00051000c438114e10100e10000b08038b1010842c10042c02c01010040000031010840c10040c0 0 3) (.L 38 0x420020d10100610000d18000d20018334110334120334134910100420020010100320000d0c00042400040000c434124d10100d10100d10034a10110624100d00000134100d0401063410c634104634100634124d18100d1802090c10000040042800032402831010031012440c10040c0 8 4)) (.L 41 0xd3c03463c10063c01903c100640018b4012c34013c34010062c02cd18100d1800000040034001833c12cf0c140f0c124f0c100f0c01893c10c93c14093c100f2402c94013d02410062400032400102401852410c524140524100d1800062403481812481810032402480c10052402481411852010c5201005200 15 13)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c0_1m4_1 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 0) (hb : i + 4 ≤ j) (hc : n = j + 4) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc0_1m4_1.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc0_1m4_1.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_0_3 H0 o o'
    · exact gs e [i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_0_1 H0 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_0_2 H0 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_0_0 H0 o o'
  have H1 := snoc H0 R0
  exact gf e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_f0 H1 rfl
def Gc0_1_1m4 : List ℕ := [167172257141265]

lemma c0_1_1m4_0_3 : Ce 7 0 0 3 280813333594896 Gc0_1_1m4 0 6 :=
  ⟨21, 0x241141002404430023003100630053004311030363184101430153012409030263016404631154045311, 0, 0x30308c040, 0x0, (.X 143 0xf5003d05010144005004010401c10c21c100d3003403014003010832c10004000114010c510100e2003892010492010c920130f40100f4013cc50100c50114c50140f14138b24104b2410cb2411092c12c81c100d0000013410c13411062410014412c62010462010c62011081810c214110508100b1402d314100e2c000b50000b30000b04000b4c000b40000b0c00092c00090400090c000b1800060400060c00095000141800143000092000095000091800082c000b50000b30000b18000b10000d0c000f2c000c00000c08000c1400092c000e2c000e34000708000710000810000d38200d44000144001140000f14000f40000540000200300508000b1000051000092000092c000e2c000e34000f5000095000071020081c000f30001430000918000818001418000904000804000b04000d04000604000d44000144000f00001400000700000c00000100000f14001414000c14001314001348000f08000708000c08000508000f40000c40001140000040000540000f0c00090c000e0c00080c000b0c000d0c000c0c00060c00010c00020c000b280009100008100007100006100005100002100 3 14 13 (.L 44 0x1414050b14100b50050f2c114f2c10141402d014151014100f2c00054003c52c140b14100b4003cc2c114c2c140c2c100b3003c22c13022c100b14000b0801442c10842c100b1002c31011072c10031001070c100b1c00070c02c11c10c11c10070401c804100804004d2010083403432010432011c80c11080c10080c020e0c100e0c0 5 20) (.L 26 0xe30038d30100e30000d30038330134330130f0c100f0c000c0c03c20c13020c10020c00840c10cb10100b1002c31010031001070c10070c01c00c100f0c00070c00000c00020c000310000e0c0 12 14)), by decide +kernel⟩

lemma c0_1_1m4_0_1 : Ce 8 64 0 3 280882053071632 Gc0_1_1m4 0 6 :=
  ⟨24, 0x730041012404410073017318530151000303530043000302731131002300740424114311430124096404631154045311, 0, 0x30308c040, 0x0, (.X 171 0x1044001008044e40108e40100e4010072401ca24104044114f2013824410c24413134410072400002401ce24100e24124b08114f0c110f0c14033c10833c10072802841c100a1002861013861c11461c14461c12861c10861c11071811c54413c544118544100e1800001003801811c600110600100e0803800810033004143010d430100e0803c338108338140e0c150e0c100e0000c138100138124c2c124a3012041410c41413c41410051010083c00103c000e3c00033c000f14000f0400163c000810000310000f1000173c000e0c00161c000710000e5c200e34000718000610000e24000d24000608001108001000000600000500000200000b08000a24001030000b08300b00300c2c000c28001330000c44000c08000c00000c24001000000e50000350000c50000e24000d2400081c00161c00103800080c00100c00070c000e0c000e3400173c00083c00163c00033c001330000718001050001550000e50000350000c50000814000714000314000614000c2c00074400134400064400114c200544000f48000728000328000c28000628001008000708000308000c08000608000b08001108000a08001000000700000c00000600000500001100000a00000200001004000e04000304000d04000f04000004000e24000324000d24000c24000b24000a240002240000240008100007100003100006100005100 10 3 7 (.L 25 0x22400832410032400800c12400c100300000e0000073810073800070000022403821c10021c10c70812470810030000070800020c11c30810070c00030801ca0c108a0c100a0c1003280 9 2) (.X 13 0x4423c10074404421c100708000f0804420c11c30813c308100330000308030a0c108a0c1003280 2 17 3 (.L 25 0x544015044101044044140101014014040104040101000000e00041100139100105100101044000e44001104040f44138f44104f44100f4404024413824413c2441002441011040011080 17 5) (.L 40 0x54401504410104404414010404010101404031410071401c814100814014020100314000800001000000e0000001001400c12030014030013830011430011030010070000111c10030000074400110400110c11c34410434410030000cc00101044000344001130140c4410cc44100c440302441011080 17 5))), by decide +kernel⟩

lemma c0_1_1m4_0_2 : Ce 8 32 0 3 280882053071632 Gc0_1_1m4 0 7 :=
  ⟨28, 0x7318530073002404410043005404630074095311310003022300030324116409743024094311630173014301410153017404731164046311, 0, 0x30308c040, 0x0, (.X 238 0x11c00571c101134044f34100f3403403c12403c13c13410003c00013403c10013400416462c10554c10154c05504c10504c13175814d75814d85410483010c220120a3813841c14150415d50412c304120a1412c35012053811053810402010081c118e04114e04144934108934140934101918018e64108338114e0c11ca24120a24101540000e40055740139740124d2813520013494814d76011c628120628138a18104a1810555810d55814d65411461010101c15d01c10d01c12501c13074012074010113c10913c14113c12513c11d00810c240100a14000614000e28000b64000e44000e04000e1c000e3c000e5c000e34000e0c000e18000e24000e14000e6400195000140c000e28000128000e14000114000314001854001654001604001a64201a5020166800160c000a34000d1400183c00163c000e24000a24000d2400113c00122400120000002400000800022400022000102400004000103c000b1c00163c000e44000e1c00114000024830020030024000074000072000071000103400102400102000165c00155c000c5c00015c00105c00135c00062000041c200420200610001854001654001b38001630001200000044001604001504000e04000004000b04000008001108000c1c00001c000b1c00021c000e64000b64000c4000004000114000024000074000166800156800183c00163c00003c00113c00013c00023c00103c00184c00164c000c4c00074c00104c00015000195000185c00165c00155c000c5c00015c00105c00135c000128000728001234000034001134000134000234001034000a3400160c00150c000e0c000b0c00010c00020c00140c000c18000b18000118000718001318000a18001224000024001124000224000724001024000f24000a24000d24000e14000114000a14000d14000314000614000c20000020000b20000220000720000a200006200009200005200007100006100005100 0 14 0 (.L 49 0x1034034e40140f3813823c101034040e3410023c038d0813cd0814023410023403ce08134e08100e34009138141138135138100e4400103c04503813ce40100e08000e40008738140738100e1c03831c10070c01c80c10032000ce20144f38100e3c04493810893811c93814093813c938120938100e24000e2004403810803811c03814003813c038124038120038100e000 13 16) (.X 65 0x3070410011c01c20411d030100c4003084010010800102003080410880414012012c35810160c00cb5813135010162c00135005932c150b4c100b4c00135002c64c15064c10131804c118100c2c000b6406542c118b50100b5005812c14c12c15012c118b04100b0403082c10482c100108008504118504100114004814108814100b2000012000052002c32010432011432014c72c100b1c00032002c31c12070c12020c10070c00ce1c100e1c00020c01c23810ce08114e08100e08008038100e000 11 12 0 (.L 7 0x150050c04100c04000c50004b30150b30100c2c0 20 1) (.L 5 0x1630000c18058b30118b30100c2c0 12 22))), by decide +kernel⟩

lemma c0_1_1m4_0_0 : Ce 9 160 0 3 280950772548368 Gc0_1_1m4 0 7 :=
  ⟨30, 0x530153008318831124044300840903026409830054044100030384043100241143112300531163014301830141012409730163007404731164046311, 0, 0x30308c040, 0x0, (.X 220 0xf3803cc38100e3003803015574c10d35c10535c10135c04d65c10565c14c72415d94c15594c13003410834411034410d55c140a5410ca54104a54100c00001c3012834015930c15d26415526412500410c22810137010135800160404d25810525810402813cd3815d84c15584c10115405474411474414d11c12514013800810c214138b0010c268138d2c10130000014c14930415461c11461c14c624144624140624104624154918114918128858154858114858134f30108f30100f3010091c00071800134400112400114000110c00110400111000131c00111c001318001118001018000604001150000310000e1c000e18001364001360001c50201c10201870000e34001930001830001c30000d08000a08000d2c000d00000200000b00000d68000268000f30000258000858001a08301a2c301a00301a58001614000a5c000a58000a20000a1400125c001830001c30000954000914000f58001258001254001204000858000814000f38000f34000e34001348001344001324001d28201d20201d14201d24000a24001364001264001360001370001870000f08000e08000d08000a08000a2000125c000a5c00095c00195c00185c000e1c00131c00111c00091c000f30000d30001930001830001c3000023000134000114000094000116c000e18001318000918000718001018000f68000d68000268000f0c000e0c00130c000d0c00110c00020c000c0c00100c000f58001258000258000858001758001a58001254000a54000954001954001854000854001754000754000654001654000e2c000d2c001150001304001204001104000904001004000604000304000f00000e00000d00000a00000200000c00000b00000100000a140009140002140008140007140006140003100001100 21 17 24 (.L 10 0x11000551010151001035410035400150400d1541051541111541011540 4 1) (.X 19 0x170405d50410d35410535410170c00135400150405d50c14c35410435414d05410505410105400035404d15414115410d1541051541011540 3 26 22 (.L 22 0xc0c03020c100c0c008d0c130d0c100230030e0810ce08100e08000d0c03830813420c100e0c038f0c134f0c108f0c100f0c00020c03da0c135a0c109a0c101a0c0 3 12) (.X 12 0x165405435811424410110804430812820c11420c10020c000358009a0c159a0c101a0c0 5 2 3 (.L 17 0x904005524100954024a54128154155704104a5c100a5c000a0405c328104328100a0c00d6281285581016140582141002140 1 9) (.L 27 0x90402550410095402535410132402574c15574c10095c024a5c10175804c15c12815c15815c155704104a5c100a5c000a0405c328104328100a0c02850c10031400d11410111404421410c2141002140 1 9)))), by decide +kernel⟩

lemma c0_1_1m4_f0 : Ce 7 32 0 3 280813333594896 Gc0_1_1m4 1 0 :=
  ⟨21, 0x530063184101640454044300240441000303630053112409430131002411230053014311030263016311, 1, 0x31100c40a, 0x6500, (.X 149 0x2514010071801c918144204124c4410c00410061402460c10831811c31811431810431813080411880410091c00832411c32410490c10092802882410482413092012871410471412432811832810420010842010811010031400ce14100244000338044e0810c238100230000238030d08138d08144f3813870811470814503c100940000944000930000330000c44000c14000c34000918000c18000c4800064800090c000318000930000330000c20000c18000c48000c04000c1c000704000328000828000300000c2c00113800030800021c00002830020000142c200f50000214000e14000204000c0400070400050400040400103c000f44000f38000f1400040420081000073800071400021000020400080400020000090c00094000034000030800103c001050000f50000920000220000c4c00031c00101c00021c000918000318001018000218000818000718000c48000648000944001044000f44000c44000744000f38000738001138000314001014000214000f14000714000e14000234000e34000810000c2c0003280008280007280006280005280009040003040002040008040007040006040005040004040003000002000001000 7 12 7 (.L 19 0x23000833010033000c530108530100c1403021410021403060811460810021800c630108c18100230000c1800c730108730118730100c1c0 12 2) (.L 56 0x52801502810052804062811462810101401434012834010034000062800ca4011902810101800102800c94011894012894014072411d12411c94410094400101c04502411c940100940024a4011c22412480811c22410102800000050074400110001c14410014411410c114118108124100904000304000604001104024c0410cc04118c04144c04100908000220000c04024c08120c08104230100230008730124c1c100c1c0 10 5)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c0_1_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 0) (hb : j = i + 3) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc0_1_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc0_1_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, i + 2, j, j + 1, k, k + 1] (k + 1) c0_1_1m4_0_3 H0 o o'
    · exact gs e [i, i + 1, i + 2, j, j + 1, k, k + 1, n - 2] (n - 2) c0_1_1m4_0_1 H0 o o'
    · exact gs e [i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1] (k + 1) c0_1_1m4_0_2 H0 o o'
    · exact gs e [i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c0_1_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  exact gf e [i, i + 1, i + 2, j, j + 1, j + 2, n - 2] (n - 2) c0_1_1m4_f0 H1 rfl
def Gc0_0_1m4 : List ℕ := [167137898451201]

lemma c0_0_1m4_0_3 : Ce 6 0 0 2 280740537250320 Gc0_0_1m4 0 5 :=
  ⟨21, 0x310042004304520053044201520152110203521832013101421132000202321121005310510143104101, 0, 0xc3083040, 0x0, (.X 101 0x3c14810403c128c48128c4014d240139240100c18031418128f34100e4803874811c63810071801941c11841c138634100a44028c44138930138a24100c48000c50000c44000c40000c14000c28000a48000a40000c24000a14000914000a20000814000f34000a34000c10000d20300634000614000610000c38000e18000f38000f38200f28000a38000a24000914000c28000c24000c14000c4400134000134420131c000748000710000e18000634000614000610001418000750000710000f2800131c000f38000a38001348000c48000a48000748001204000750000c24000a24000e24000c44000e18001418001340000c40000a40001240001140000f20000a20000f00000100000f34000a34000e34000634000c2c000a140009140006140008140007100006100005100 16 10 10 (.L 28 0x510010c14100c14000c10014630110630100c18018e30100c38031038100e40038f40100f4004123c131238141238100f48000e4803ca48138a48100a4804932810132804d02814902813ca40138a40100a400 4 5) (.L 15 0x1020020f40100f4003cd40101034034e40100e4000114000102003ca40138a40144a40120a40134a40100a400 8 16)), by decide +kernel⟩

lemma c0_0_1m4_0_1 : Ce 7 32 0 2 280809256727056 Gc0_0_1m4 0 5 :=
  ⟨24, 0x621131003101621842016201020263096200321152114211210042003200530432010203630443045310510143104101, 0, 0xc3083040, 0x0, (.X 139 0x2830810832011004c11c510100b0802cd08144d08100d08008034100d00034c0010003000153010011010133411c62010951812d24c11c61410073010112000111802164411964410c828158a2010111004491014562411874c13531c101530030e5413075410951c10151c14d244120428100e18000818001618000610000614001518000720000718000710000714000e54000e1c000b4c000b18000b48001334000734000e30000730000d30000e44000b44001734301730301744001134000b4800114800134800134820131c000e5400151c000e1800151800071800063c000a20000a3c200a24000910000b24000a58000858001148000e2c000e54000e44000b44001744000b4c00114c000e1c00151c00131c000b24000a24000b34001134001334000734001508000708000308000d08000e20000b20000a20000720000320001158000a58000958000858001500001300000700000200001518001418000818000b4800114800134800114000063c000e30000730000d30000030000b10000a100007100009100008100006100007140006140004140000040004040 7 10 9 (.L 17 0x30030800100800000d20100d20034220100220000830034720108720100720130720100708000720008a1c120a1c100a1c0 12 0) (.X 13 0x2064c10132000131802044c11844c14c72010131004c710100720000710020a1c110a1c100a1c0 8 11 36 (.L 32 0xe18038b18100e18000b1803911812d118101118044218100218018b08138844118844139120101108044408118408101110000210044b10108b10100b08000b10000e2000112000022000882c11882c11082c138b20144b20108b20100b200 6 14) (.L 13 0x81802111810111804531810114c044b4c118b4c100b4c00112004c82c11882c144b20100b200 6 8))), by decide +kernel⟩

lemma c0_0_1m4_0_2 : Ce 7 16 0 2 280809256727056 Gc0_0_1m4 0 6 :=
  ⟨29, 0x31004201621842112100530942006200320063090202631152016201632162116320320132110203310143046304520053046310610153105101, 0, 0xc3083040, 0x0, (.X 234 0x54b3011006c12474c11874c11074c10131c01cf4c110f4c10011014011015c11010505c11824c10961410c828148a20138d4011092c14cb2414500014d000135000104040100b5402c95410160800925812503c130614124614108614135414129b40125b40121b4013c41813061014d41c13941c11460c10831810094c04c824140824108824154920118920110920128b6c124b6c120b6c140d4414871013c71016cf48140f48108f4814523c11d23c11523c13523c10122400121c00123802544815944811d448115448139448135250101250049c5014dc50151848159848100c54001424000a2400091c000954000918000914000910000c2c000b24000b10000320000920000120000818000810000c28000328000b28001b28000a40000a20001128000960000a64001034001244001228001260000d64301234001340000c3c00123c00093c00103c001b40001b3c001b40201b3c200b6c000b4c000b20000a20000324000b24000a2400092000095400151400061400161400165420161420145800141c00141400146000166000137000123c001260001460001660001234000c2c00124400126c00006c000b6c000c28000328001228000b28001128001b2800032400145800124c00004c000b4c00114c00144c000304000004000c40001240000040001b40000a40001340001270001470001370000320000020000b20001b20000a2000092000132000012000102000030800000800130800080800141c00091c00161c000c3c00123c00113c001b3c00133c00103c00023c000968000c54000354000954000a64001260001460000a60001660000c18000318000a1800091800081800071800115c00135c00105c001414001614000114001514000614001238001138001438001338000538001234001134001034000f34000e34000c10000b10000a100009100001100008100007100006100005100 27 18 12 (.L 186 0x510015710101714001710014c5c110c5c15d310100c5c05d33013064c10131801894c10124c04904c11104c101240048e4014ce4014903811004010001000004000103804043811073810094c02514c11914c10114c00113800133800103800073804043811c438100e1003911010113c00134003d04411104414d14014d11810111801894414d124101124024844118c4c14d130118c44124b4c101120020a4410112804d12c128b44124b44120b4410114003044412c44412844412444414044412044411844412d11015d11010131001004c10004c00111004d100110044100c44000044000b4403054410054412c54412054411054411053810111400053804531415d314139314101314045330118c4c114c4c100c4c00131404532c130b4c124b4c114b4c100b4c04c42c100c5c000c5405453012cc14100c1404c43011443012cc10100c1005d03011103010001000081012c810101124044d24100a10011028135024100810011020100c40000a40000940001020001010030640128640124640120640110640101018044d18140d1814cf30100c3c00101800063403063c140f18134f18130a54100a54028854100a5400085402835412035410035405450c12031410031400081400c114100114120114100114005014100014001014000d14140d14100534040f14134f14100934000f18000f14034f2411893c11493c10001400021410021401490810090800093c00922413d224101224024848101220025b48121b4810126c0 4 5) (.L 14 0xa60028960100a24000960029224161224101224049b24101b2402446c101b1001126c101b1000126c0 24 10)), by decide +kernel⟩

lemma c0_0_1m4_0_0 : Ce 8 80 0 2 280877976203792 Gc0_0_1m4 0 6 :=
  ⟨35, 0x72113101420162017201421141014200621132110202521152002100431043205320530443047304630463207218020372005201320032013100730953096310610153105101, 0, 0xc3083040, 0x0, (.X 271 0x7c33c12414013c30811054010101404181412e07813827c10c27c11464011064012e07c10833815986815dd70101c7407217410217407478411cb3812e024104024144024134e5810ce5810014418096810096810182c00185800184000183c00183802c66015866014066013c66013866012c81815881813c818138818169f7812c78010a16418076417c764125e6011de6017de6016987810514014914015914010d14015956012d02013d020139020114840110840185974158854134e4410ce4412612c10a12c18212c17e12c10082c00192c00112c00062c000b40000b3c000b3800074800072c00073800073400212c00026400191c00198400198000197c000968001a64001a80001a5c00195c001780001974001774000774000b54001a6000226830225c30227430226000196000185c001854000948000978001878000b78001f7800098000207c00207800091c00202420207c20207820078000077c00077800071000198400078400192c00072c00212c001638000b2800085800084000083c000838001b58201b2820086c000854001654000960001a6000196000185c00181c00187c00187800185400226000181800065800064000063c000638000610000854000614000968001a08001a64000264001a60002260001960001a5c00025c00195c00185c00091c00191c000144000984000284001984000784001c8400081800181800094800074800114800112c00212c000858000158001158000658001258000980001a80001980001780000780001c80002180001a7c00027c00197c00077c00217c00207c000978001a78001878000778002078001f78000840001940001440000140001140000640001240000b4000164000081400181400061400083c00193c00063c000b3c00103c001974001774000774001c74000900000200001700000100001c00000838001938000738000138001138000638001238000b38001638001038000f3800086c00106c001a54000854001954001854001754001654001054000f54000e5400144c000934000734001134001234000e3400020c00010c00110c00100c000f0c000e0c000d0c000b30000b280009100008100007100006100005100 14 26 7 (.X 24 0x2c760161e2c100b78025a2c179a2c101a2c02ce68125a38125a5810181c01ce6012ce60101a38001838069538161538101a58000e5402ce68158e68125a38161a38155a38101a380 17 9 13 (.L 9 0x182c02c960100960060e2410092c00093802d1241391241009440 11 24) (.X 47 0x1094011094811cd5811090c14110c10110c00cd4410113404493411093410163405923411ce48134e4810094000144000144c00093400090c00015030013800124c301238034e2410ce2410493814893810160c00c15810075800015800125801c95810495814895810094800095800094000093800090c00512414912415912414112413912410d1241009440 4 9 10 (.L 14 0x121004961010161005831010121000031004901015901010d0101010100489101409101003100009100 4 18) (.L 13 0x1210049610101610058d10101210000d1004871015871013471010071001c9101349101009100 4 18))) (.X 57 0x3cb08138b0810027c00026400025c00022c00023c064e0815ce0812ce0813ce08100238061a08139a08101a08008068101a00069700101700001c5c10177007205c10025c001780008e5c180e5c101a38001738040e6416993815d938140b7c13cb7c138b7c138b80100b8002d980101980081f6410197c000b7c001f40001f3c002038064e7c12ce7c140e7c13ce7c181f38101938001f38008e68165a3815da38181a3817da38101a380 31 24 9 (.L 7 0x1838038260100260001838009f60139f6010187c0 14 24) (.L 47 0xb5405582c100b5406192c15592c10192c065a2c101a2c02d868169760160f5c10173c060f64154f6415d93c165060165840161540164e5410193c001054000e5406553c16153c15d53c12cf54140f54138f54100f5406583c15d83c15583c101a2c02df6810173c03c25c15d80810026000182c00184000183c009f6012df60141f6013df6016987c10187c0 21 11))), by decide +kernel⟩

lemma c0_0_1m4_f0 : Ce 6 16 0 2 280740537250320 Gc0_0_1m4 1 0 :=
  ⟨21, 0x310052115101431041015218531052000203020253042100320043044200421152013211310142013201, 1, 0xce483450, 0x5400, (.X 100 0x28b1010042c110230100540040214100508014008110008108a1c12c728108c2810022401430812c30812430810072c000b3001d42c13142c101430000330000a30000e08000708000228000230000c0000030800030000050c000500000424000c2400032c00131430132c000b2400042c000430000424000400000110200100000308000200000330000e30000230000c00000d3000063420081800082400032c00132c000b24000b0000141c00082400042c00142c00050c00142000141c00111c00081c000408000308000e0800070800042c00142c00032c00132c000e28000728000228000448000e48000540001140000240000f30000e30000d30000230000a30000424000324000824000724000b24000a240008180007180005000004000003000002000001000 0 11 7 (.X 26 0x1d140101140000000508a24100e48048438100438000a24038a10124428100428028c10100430010b30100438038210130210100408000b30010b08124b0813022c10022c00802c13002c100b000 2 7 11 (.L 7 0x54001474010051c00074001421c14021c1007080 16 5) (.L 3 0x72402421c1007080 9 7)) (.L 9 0xc24024330100330000c2400cb30124b30100b3003002c100b000 9 12)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c0_0_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 0) (hb : j = i + 2) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc0_0_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc0_0_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, j, j + 1, k, k + 1] (k + 1) c0_0_1m4_0_3 H0 o o'
    · exact gs e [i, i + 1, j, j + 1, k, k + 1, n - 2] (n - 2) c0_0_1m4_0_1 H0 o o'
    · exact gs e [i, i + 1, j, j + 1, j + 2, k, k + 1] (k + 1) c0_0_1m4_0_2 H0 o o'
    · exact gs e [i, i + 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c0_0_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  exact gf e [i, i + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_0_1m4_f0 H1 rfl

lemma Vv_s : ∀ g < 3, ∀ s : Bool, (s = true ↔ Vv (4 * g + 0 + (if s = true then 1 else 0)) = 1) ∧
    (s = false ↔ Vv (4 * g + 2 + (if s = true then 1 else 0)) = 1) := by decide
/-! Reflection of the ticks: `t` goes to `1 - t` -/

section refl
variable {n N : ℕ}

/-- The reflected word. -/
def rb (n : ℕ) (f : ℕ → Bool) (t : ℕ) : Bool := f (t * (2 * (2 * n - 1) - 1) + 1)

/-- The reflected direction. -/
def rd' (n p : ℕ) : ℕ := if p = 0 then 0 else 2 * (2 * n - 1) - p

lemma per {f : ℕ → Bool} (anti : ∀ t, f (t + (2 * n - 1)) = !(f t)) (t q : ℕ) : f (t + 2 * (2 * n - 1) * q) = f t := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [show t + 2 * (2 * n - 1) * (q + 1) = t + 2 * (2 * n - 1) * q + (2 * n - 1) + (2 * n - 1) by ring, anti, anti, ih, Bool.not_not]

lemma rb_eq (hn : 10 ≤ n) {f : ℕ → Bool} (anti : ∀ t, f (t + (2 * n - 1)) = !(f t)) {t u : ℕ} (q : ℕ)
    (h : t + u = 2 * (2 * n - 1) * q + 1) : rb n f t = f u := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 2 * n - 1 by omega)
  have e : t * (2 * (2 * n - 1) - 1) + 1 + 2 * (2 * n - 1) * q = u + 2 * (2 * n - 1) * t := by
    rw [hp] at h ⊢
    rw [show 2 * (1 + p) - 1 = 2 * p + 1 by omega]
    linarith [h]
  rw [rb, ← per anti _ q, e, per anti]

lemma rb_anti (hn : 10 ≤ n) {f : ℕ → Bool} (anti : ∀ t, f (t + (2 * n - 1)) = !(f t)) (t : ℕ) :
    rb n f (t + (2 * n - 1)) = !(rb n f t) := by
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le (show 1 ≤ 2 * n - 1 by omega)
  have e : (t + (2 * n - 1)) * (2 * (2 * n - 1) - 1) + 1 = t * (2 * (2 * n - 1) - 1) + 1 + (2 * n - 1) + 2 * (2 * n - 1) * p := by
    rw [hp, show 2 * (1 + p) - 1 = 2 * p + 1 by omega]; ring
  rw [rb, e, per anti, anti]; rfl

lemma rb_isl (hn : 10 ≤ n) {f : ℕ → Bool} (anti : ∀ t, f (t + (2 * n - 1)) = !(f t))
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2)) (t : ℕ) (h : rb n f t ≠ rb n f (t + 1)) :
    rb n f (t + 1) = rb n f (t + 2) := by
  obtain ⟨u, hu⟩ : ∃ u, t + 2 + u = 2 * (2 * n - 1) * (t + 2) + 1 := by
    refine ⟨2 * (2 * n - 1) * (t + 2) + 1 - (t + 2), ?_⟩
    have : 1 * (t + 2) ≤ 2 * (2 * n - 1) * (t + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [rb_eq hn anti (u := u + 2) (t + 2) (by omega), rb_eq hn anti (u := u + 1) (t + 2) (by omega)] at h
  rw [rb_eq hn anti (u := u + 1) (t + 2) (by omega), rb_eq hn anti (u := u) (t + 2) (by omega)]
  by_contra g
  exact h (isl u (Ne.symm g)).symm

lemma dn {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ ¬ q) : decide p = !decide q := by
  rw [← decide_not]; exact decide_eq_decide.mpr h

/-- Reflection of a class. -/
lemma wc_refl (hn : 10 ≤ n) {f g : ℕ → Bool} (anti : ∀ t, f (t + (2 * n - 1)) = !(f t))
    (R : ∀ t u q, t + u = 2 * (2 * n - 1) * q + 1 → g t = f u) {s : Bool} {u v k : ℕ} (hu : u < n - 1) (hv : v < n - 1)
    (hk : k < n - 1) (h : Wc n f s u v k) : Wc n g s (n - 2 - v) (n - 2 - u) (n - 2 - k) := by
  refine ⟨?_, fun m hm => ?_⟩
  · rw [R 0 1 0 (by omega), show (1 : ℕ) = 2 * 0 + 1 by omega, h.2 0 (by omega)]; simp
  · rw [R (2 * m + 1) (2 * (n - 1 - m) + 1 + (2 * n - 1)) 1 (by omega), anti, h.2 _ (by omega),
      dn (show u < n - 1 - m ↔ ¬ (n - 2 - u < m) by omega), dn (show v < n - 1 - m ↔ ¬ (n - 2 - v < m) by omega),
      dn (show k < n - 1 - m ↔ ¬ (n - 2 - k < m) by omega)]
    cases s <;> cases decide (n - 2 - u < m) <;> cases decide (n - 2 - v < m) <;> cases decide (n - 2 - k < m) <;> rfl

/-- A late change becomes an early change. -/
lemma lt_refl (hn : 10 ≤ n) {f g : ℕ → Bool} (anti : ∀ t, f (t + (2 * n - 1)) = !(f t))
    (R : ∀ t u q, t + u = 2 * (2 * n - 1) * q + 1 → g t = f u) {s : Bool} {u v k : ℕ} (hk : k < n - 1)
    (hu : u ≠ n - 2 - k) (hv : v ≠ n - 2 - k) (h : Wc n f s u v (n - 2 - k)) :
    g (2 * k + 2) = g (2 * k + 1) ↔ ¬ (f (2 * (n - 2 - k) + 2) = f (2 * (n - 2 - k) + 1)) := by
  have e : f (2 * (n - 2 - k + 1) + 1) = !(f (2 * (n - 2 - k) + 1)) := by
    rw [h.2 _ (by omega), h.2 _ (by omega), decide_eq_decide.mpr (show u < n - 2 - k + 1 ↔ u < n - 2 - k by omega),
      decide_eq_decide.mpr (show v < n - 2 - k + 1 ↔ v < n - 2 - k by omega), decide_eq_true (show n - 2 - k < n - 2 - k + 1 by omega),
      decide_eq_false (lt_irrefl (n - 2 - k))]
    cases s <;> cases decide (u < n - 2 - k) <;> cases decide (v < n - 2 - k) <;> rfl
  rw [R (2 * k + 2) (2 * (n - 2 - k) + 2 + (2 * n - 1)) 1 (by omega), R (2 * k + 1) (2 * (n - 2 - k + 1) + 1 + (2 * n - 1)) 1 (by omega),
    anti, anti, e]
  cases f (2 * (n - 2 - k) + 2) <;> cases f (2 * (n - 2 - k) + 1) <;> decide

lemma rd_turn (hn : 10 ≤ n) {p q : ℕ} (hp : p < 2 * (2 * n - 1)) (hq : q < 2 * (2 * n - 1))
    (h : 1 ≤ if p ≤ q then q - p else q + 2 * (2 * n - 1) - p) :
    (if rd' n p ≤ rd' n q then rd' n q - rd' n p else rd' n q + 2 * (2 * n - 1) - rd' n p) =
      2 * (2 * n - 1) - (if p ≤ q then q - p else q + 2 * (2 * n - 1) - p) := by
  unfold rd'
  split_ifs at h ⊢ <;> omega

lemma bx_refl {i j u v k : ℕ} {s : Bool} (hij : i + 1 < j) (hj : j < n - 2) (hu : u < n - 1) (hv : v < n - 1) (hk : k < n - 1)
    (h : Bx i j s (n - 2 - v) (n - 2 - u) (n - 2 - k)) : Bx (n - 3 - j) (n - 3 - i) s u v k := by
  obtain ⟨hs, a, b, c, d⟩ := h
  exact ⟨hs, by omega, by omega, by omega, by omega⟩

lemma near_refl {i j u : ℕ} (hij : i + 1 < j) (hj : j < n - 2) (hu : u < n - 1)
    (h : u = n - 3 - j ∨ u = n - 3 - j + 1 ∨ u = n - 3 - i ∨ u = n - 3 - i + 1) :
    n - 2 - u = i ∨ n - 2 - u = i + 1 ∨ n - 2 - u = j ∨ n - 2 - u = j + 1 := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (by omega)))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inl (by omega)

set_option maxHeartbeats 1000000 in
/-- The hypotheses for the pattern `c = false` give the hypotheses for `c = true`. -/
lemma env_refl (hn : 10 ≤ n) {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {i j : ℕ} {x y : Fin N}
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      let turn (p q : ℕ) := if p ≤ q then q - p else q + 2 * (2 * n - 1) - p
      let u := turn (d x y) (d y z)
      let v := turn (d y z) (d z x)
      let w := turn (d z x) (d x y)
      (2 ≤ u ∧ u ≤ (2 * n - 1) ∧ 2 ≤ v ∧ v ≤ (2 * n - 1) ∧ 2 ≤ w ∧ w ≤ (2 * n - 1)) ∨
      ((2 * n - 1) ≤ u ∧ u + 2 ≤ 2 * (2 * n - 1) ∧ (2 * n - 1) ≤ v ∧ v + 2 ≤ 2 * (2 * n - 1) ∧
        (2 * n - 1) ≤ w ∧ w + 2 ≤ 2 * (2 * n - 1)))
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (hij : i + 1 < j) (hj : j < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ¬ Bx i j s u v k → ∃ x, Wc n (b x) s u v k)
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))
    (hc : ∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (Wc n (b p) s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = false)) ∧
      (Wc n (b p) false (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ false = true))) :
    Env n N (fun x y => rd' n (d x y)) (fun x => rb n (b x)) (n - 3 - j) (n - 3 - i) y x := by
  have R : ∀ x t u q, t + u = 2 * (2 * n - 1) * q + 1 → rb n (b x) t = b x u := fun x t u q h => rb_eq hn (anti x) q h
  have R' : ∀ x t u q, t + u = 2 * (2 * n - 1) * q + 1 → b x t = rb n (b x) u := fun x t u q h => (R x u t q (by omega)).symm
  have A' : ∀ x t, rb n (b x) (t + (2 * n - 1)) = !(rb n (b x) t) := fun x => rb_anti hn (anti x)
  refine ⟨?_, ?_, ?_, A', fun x => rb_isl hn (anti x) (isl x), ?_, by omega, by omega, ?_, ?_, ?_⟩
  · intro x y h
    have := bd x y h
    show rd' n (d x y) < _
    unfold rd'; split_ifs <;> omega
  · intro x y h
    have h1 := bd x y h
    have h2 := bd y x h.symm
    have h3 := rev x y h
    show rd' n (d y x) + _ = rd' n (d x y) ∨ rd' n (d x y) + _ = rd' n (d y x)
    unfold rd'; split_ifs <;> omega
  · intro x y z h1 h2 h3
    have a1 := bd x y h1
    have a2 := bd y z h2
    have a3 := bd z x h3.symm
    have t := tri x y z h1 h2 h3
    dsimp only at t ⊢
    rw [rd_turn hn a1 a2 (by omega), rd_turn hn a2 a3 (by omega), rd_turn hn a3 a1 (by omega)]
    omega
  · intro x y h
    have h1 := bd x y h
    obtain ⟨f1, f2⟩ := fit x y h
    show rb n (b x) (rd' n (d x y)) = true ∧ rb n (b x) (rd' n (d x y) + 1) = true
    unfold rd'
    split_ifs with g
    · rw [R x 0 (d x y + 1) 0 (by omega), R x (0 + 1) (d x y) 0 (by omega)]; exact ⟨f2, f1⟩
    · rw [R x _ (d x y + 1) 1 (by omega), R x _ (d x y) 1 (by omega)]; exact ⟨f2, f1⟩
  · intro s u v k h1 h2 h3 h4 h5 h6 h7 h8
    obtain ⟨z, hz⟩ := full s (n - 2 - v) (n - 2 - u) (n - 2 - k) (by omega) (by omega) (by omega) (by omega) (by omega)
      (near_refl hij hj h2 h7) (near_refl hij hj (by omega) h6) (fun H => h8 (bx_refl hij hj (by omega) h2 h3 H))
    have := wc_refl hn (anti z) (R z) (by omega) (by omega) (by omega) hz
    rw [show n - 2 - (n - 2 - u) = u by omega, show n - 2 - (n - 2 - v) = v by omega, show n - 2 - (n - 2 - k) = k by omega] at this
    exact ⟨z, this⟩
  · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
    refine ⟨by rw [R y 0 1 0 (by omega), y1], by rw [R y 1 0 0 (by omega), y0], by rw [R x 0 1 0 (by omega), x1],
      by rw [R x 1 0 0 (by omega), x0], fun m hm => ?_⟩
    obtain ⟨w1, w2⟩ := hw (n - 2 - m) (by omega)
    rw [dn (show i < n - 2 - m ↔ ¬ (n - 3 - i < m) by omega), dn (show j < n - 2 - m ↔ ¬ (n - 3 - j < m) by omega)] at w1 w2
    constructor
    · show rb n (b y) _ = _
      rw [R y (2 * m + 2) (2 * (n - 2 - m) + 2 + (2 * n - 1)) 1 (by omega), anti, w2]
      cases decide (n - 3 - i < m) <;> cases decide (n - 3 - j < m) <;> rfl
    · show rb n (b x) _ = _
      rw [R x (2 * m + 2) (2 * (n - 2 - m) + 2 + (2 * n - 1)) 1 (by omega), anti, w1]
      cases decide (n - 3 - i < m) <;> cases decide (n - 3 - j < m) <;> rfl
  · intro s k p h1 h2 h3 h4 h5
    have q := Vv_s (if k < n - 3 - j then 0 else if k < n - 3 - i then 1 else 2) (by split_ifs <;> omega) s
    obtain ⟨c1, c2⟩ := hc s (n - 2 - k) p (by omega) (by omega) (by omega) (by omega) (by omega)
    constructor
    · intro h
      have h' := wc_refl hn (A' p) (R' p) (by omega) (by omega) h1 h
      rw [show n - 2 - (n - 3 - i + 1) = i by omega, show n - 2 - (n - 3 - j) = j + 1 by omega] at h'
      refine Iff.trans ?_ q.1
      rw [lt_refl hn (anti p) (R p) h1 (by omega) (by omega) h', c1 h']
      cases s <;> decide
    · intro hs h
      subst hs
      have h' := wc_refl hn (A' p) (R' p) (by omega) (by omega) h1 h
      rw [show n - 2 - (n - 3 - i) = i + 1 by omega, show n - 2 - (n - 3 - j + 1) = j by omega] at h'
      refine Iff.trans ?_ q.2
      rw [lt_refl hn (anti p) (R p) h1 (by omega) (by omega) h', c2 h']
      decide
end refl

theorem core {n N i j : ℕ} (hn : 10 ≤ n) {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y) : False := by
  have hij := e.hij
  have hj := e.hj
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with ha | ha | ha <;>
    rcases (show j = i + 2 ∨ j = i + 3 ∨ i + 4 ≤ j by omega) with hb | hb | hb <;>
    rcases (show n = j + 3 ∨ n = j + 4 ∨ j + 5 ≤ n by omega) with hd | hd | hd
  · omega
  · omega
  · exact c0_0_1m4 e ha hb hd
  · omega
  · omega
  · exact c0_1_1m4 e ha hb hd
  · exact c0_1m4_0 e ha hb hd
  · exact c0_1m4_1 e ha hb hd
  · exact c0_1m4_1m4 e ha hb hd
  · omega
  · omega
  · exact c1_0_1m4 e ha hb hd
  · omega
  · omega
  · exact c1_1_1m4 e ha hb hd
  · exact c1_1m4_0 e ha hb hd
  · exact c1_1m4_1 e ha hb hd
  · exact c1_1m4_1m4 e ha hb hd
  · exact c1m4_0_0 e ha hb hd
  · exact c1m4_0_1 e ha hb hd
  · exact c1m4_0_1m4 e ha hb hd
  · exact c1m4_1_0 e ha hb hd
  · exact c1m4_1_1 e ha hb hd
  · exact c1m4_1_1m4 e ha hb hd
  · exact c1m4_1m4_0 e ha hb hd
  · exact c1m4_1m4_1 e ha hb hd
  · exact c1m4_1m4_1m4 e ha hb hd

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro n N hn d b K W bd rev tri anti isl fit gr i j hij hj full x y hxy c hc
  cases c with
  | true =>
    refine core hn (d := d) (b := b) (i := i) (j := j) (x := x) (y := y) ⟨bd, rev, tri, anti, isl, fit, hij, hj, full, hxy, fun s k p h1 h2 h3 h4 h5 => ?_⟩
    obtain ⟨u, v⟩ := hc s k p h1 h2 h3 h4 h5
    have q := Vv_s (if k < i then 0 else if k < j then 1 else 2) (by split_ifs <;> omega) s
    refine ⟨fun h => (u h).trans q.1, fun hs h => ?_⟩
    subst hs
    exact (v h).trans ((iff_of_true rfl rfl).trans q.2)
  | false => exact core hn (env_refl hn bd rev tri anti isl fit hij hj full hxy hc)

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H4.sol
