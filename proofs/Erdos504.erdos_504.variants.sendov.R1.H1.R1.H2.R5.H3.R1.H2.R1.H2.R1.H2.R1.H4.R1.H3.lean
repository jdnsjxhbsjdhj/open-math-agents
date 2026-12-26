import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib


/-!
A late family (i, j+1) with a late family (i+1, j) is not possible

The proof is uniform in `n`.
1. A direction `d x y` is read as the order of `x` and `y` at each tick (`Zo`).  Only a few cells are used; the ranges between
   them are contracted to one slot (`Lay`, `ps`).
2. Chain rules: the order of the point with third cell `k` and a second point passes from `k` to each later cell of one gap
   (`Tru`, `Tru.of_step`).  Each step has four layouts, and a propagation certificate excludes a first break.
3. The cells before `i`, between `i+1` and `j`, and after `j+1` give 27 cases.  Eight cases have `n < 10`.  In each of the
   other 19 cases the chain rules and one more certificate give a contradiction.  The kernel checks each certificate alone.
-/

-- Credit: @bigdegenenergy
-- Port of the proof for Erdos504.erdos_504.variants.sendov.R1.H1.R2.H2.R1.H4.R1.H2.R1.H2.R1.H2.R1.H4.

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1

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


/- Bit operations -/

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

/- Finite configurations -/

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

lemma t15 : ∀ c < 8, (15 : ℕ).testBit c = decide (c < 4) := by decide +kernel
lemma t240 : ∀ c < 8, (240 : ℕ).testBit c = decide (4 ≤ c) := by decide +kernel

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

/- Codes of points -/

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
  !b1 q 1 && (((Nat.beq (ei q 4) A && Nat.beq (ei q 8) (B + 1)) || (Nat.beq (ei q 4) (A + 1) && Nat.beq (ei q 8) B)) &&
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

/-- The code `q` belongs to a point that exists. -/
def okc (Z i j : ℕ) (q : ℕ) : Bool :=
  bif b1 q 1 then Nat.beq (ei q 4) i && Nat.beq (ei q 8) j else
  bif Nat.beq (fg q) 0 then Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && !Nat.beq (ei q 12) (ei q 8)))) else
  isF Z i j q && Nat.beq (fg q) (Vv (gi i j q) + 1)

/- Rules with symbolic cells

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

/- Contraction -/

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

/- From the points to a finite configuration -/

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

lemma chain (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    (full : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, Wc n (b x) s i j k)
    {s : Bool} {u v k : ℕ} (huv : u < v) (hv : v < n - 1) {x : Fin N} (hx : Wc n (b x) s u v k)
    (hh : b x (2 * k + 2) = b x (2 * k + 1)) : ∀ (j : ℕ) (y : Fin N), k + j < n - 1 → (u < k ∨ k + j < u) →
    (v < k ∨ k + j < v) → Wc n (b y) s u v (k + j) → b y (2 * (k + j) + 2) = b y (2 * (k + j) + 1) := by
  intro j
  induction j with
  | zero =>
    intro y h1 h2 h3 hy
    have : x = y := by
      by_contra hne
      obtain ⟨t, ht, a1, a2⟩ := differ bd rev anti fit hne
      rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
      · exact a2 (by rw [hx.2 m (by omega), hy.2 m (by omega)]; rfl)
      · exact a1 (by rw [hx.2 m (by omega), hy.2 m (by omega)]; rfl)
    subst this
    exact hh
  | succ j ih =>
    intro y h1 h2 h3 hy
    obtain ⟨z, hz⟩ := third full s huv (show k + j ≠ u by omega) (show k + j ≠ v by omega) hv (by omega)
    have := ih z (by omega) (by omega) (by omega) hz
    have hy' : Wc n (b y) s u v (k + j + 1) := hy
    have g1 : k + j + 1 < n - 1 := by omega
    have g2 : u ≠ k + j := by omega
    have g3 : u ≠ k + j + 1 := by omega
    have g4 : v ≠ k + j := by omega
    have g5 : v ≠ k + j + 1 := by omega
    exact step bd rev anti isl fit hz hy' g1 g2 g3 g4 g5 this

/- Meaning of the rules -/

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
    (full : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, Wc n (b x) s i j k)
    {i j : ℕ} (hij : i + 1 < j) (hj : j < n - 2) {x y : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))
    (hV : ∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (Wc n (b p) s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        Vv (4 * (if k < i then 0 else if k < j then 1 else 2) + 0 + (if s = true then 1 else 0)) = 1)) ∧
      (Wc n (b p) s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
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
    rcases h1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · refine ⟨h0, by omega, by omega, h2, by omega, by omega, fun z hz => ?_⟩
      rw [e1, e2, kA.1, kB.2] at hz
      have := (hV _ _ z (by omega) n1 n2 n3 n4).1 hz
      simp only [c1, c2] at this
      rw [this, gi, if_pos e1]
    · refine ⟨h0, by omega, by omega, h2, by omega, by omega, fun z hz => ?_⟩
      rw [e1, e2, kA.2, kB.1] at hz
      have := (hV _ _ z (by omega) n1 n2 n3 n4).2 hz
      simp only [c1, c2] at this
      rw [this, gi, if_neg (show ¬ ei r 4 = A by omega)]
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
        obtain ⟨h1, h2, h3, h4, h5⟩ := hr
        have t2 := Nat.eq_of_beq_eq_true t2
        have T1 := Y.top h2
        have T2 := Y.top h3
        obtain ⟨z, hz⟩ := third full (b1 r 0) (Y.inj h1 h2) (Y.ne h3 (by omega) h4) (Y.ne h3 h2 h5) (by omega) (by omega)
        exact (mm_std Y t1 (by omega) h2 h3 (by omega) h4 h5 hz (isl z) (by omega) (by omega)).elim fun m M =>
          ⟨z, m, M, by rw [Inn, if_neg (by rw [t1]; decide)]; exact hz⟩
      | false =>
        rw [t2, cond_false, Bool.and_eq_true] at hr
        obtain ⟨h0, h3⟩ := hr
        have h3 := Nat.eq_of_beq_eq_true h3
        obtain ⟨-, g1, g2, g3, g4, g5, g6⟩ := isF_ok r h0
        have T1 := Y.top g2
        have T2 := Y.top g3
        obtain ⟨z, hz⟩ := third full (b1 r 0) (Y.inj g1 g2) (Y.ne g3 (by omega) g4) (Y.ne g3 g2 g5) (by omega) (by omega)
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
        refine chain bd rev anti isl fit full (Y.inj i10 i11) (by omega) w1 h4 r _ (by omega) ?_ ?_ w2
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

/- All layouts -/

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
  full : ∀ (s : Bool) (i j k : ℕ), i < j → j < k → k < n - 1 → ∃ x, Wc n (b x) s i j k
  hij : i + 1 < j
  hj : j < n - 2
  hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m))
  hV : ∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (Wc n (b p) s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        Vv (4 * (if k < i then 0 else if k < j then 1 else 2) + 0 + (if s = true then 1 else 0)) = 1)) ∧
      (Wc n (b p) s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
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
  exact close (lay_of g1 g3 g4 g5) e.bd e.rev e.tri e.anti e.isl e.fit e.full e.hij e.hj e.hxy e.hV g2.1 g2.2.1 g6 g7 g2.2.2 hT hG hE c

/-- The last step of a case: no break. -/
lemma gf {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (l : List ℕ) (w : ℕ) {Z f A B TT : ℕ} {G : List ℕ} {g E : ℕ} (c : Ce Z f A B TT G g E)
    (hG : ∀ r < g, Tru n d b i j (G.getD r 0))
    (hE : E = 0)
    (hZ : l.length = Z := by rfl) (g1 : 0 < Z ∧ Z ≤ 13 := by decide +kernel)
    (g2 : A + 1 < Z ∧ B + 1 < Z ∧ A + 1 < B := by decide +kernel) (g3 : Gd l f := by (repeat' refine And.intro (And.intro (by omega) (by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => by omega)) ?_); trivial)
    (g4 : l.getD 0 0 = 0 := by first | rfl | assumption | exact Eq.symm (by assumption)) (g5 : l.getD (Z - 1) 0 = w := by rfl) (g5' : w + 2 = n := by omega)
    (g6 : l.getD A 0 = i ∧ l.getD (A + 1) 0 = i + 1 := by exact ⟨rfl, rfl⟩) (g7 : l.getD B 0 = j ∧ l.getD (B + 1) 0 = j + 1 := by exact ⟨rfl, rfl⟩)
    (h0 : nb TT 0 < Z → (fun e => l.getD e 0) (nb TT 0) = i := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h1 : nb TT 1 < Z → (fun e => l.getD e 0) (nb TT 1) = i + 1 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h2 : nb TT 2 < Z → (fun e => l.getD e 0) (nb TT 2) = j := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h3 : nb TT 3 < Z → (fun e => l.getD e 0) (nb TT 3) = j + 1 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h4 : nb TT 4 < Z → (fun e => l.getD e 0) (nb TT 4) = 0 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h5 : nb TT 5 < Z → (fun e => l.getD e 0) (nb TT 5) = i - 1 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h6 : nb TT 6 < Z → (fun e => l.getD e 0) (nb TT 6) = i + 2 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h7 : nb TT 7 < Z → (fun e => l.getD e 0) (nb TT 7) = j - 1 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h8 : nb TT 8 < Z → (fun e => l.getD e 0) (nb TT 8) = j + 2 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h9 : nb TT 9 < Z → (fun e => l.getD e 0) (nb TT 9) = n - 2 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h10 : nb TT 10 < Z → (fun e => l.getD e 0) (nb TT 10) = i + 3 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h11 : nb TT 11 < Z → (fun e => l.getD e 0) (nb TT 11) = j - 2 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h12 : nb TT 12 < Z → (fun e => l.getD e 0) (nb TT 12) = 0 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption)) : False :=
  go0 e l c hZ g1 g2 g3 g4 (by rw [g5]; exact g5') g6 g7 (hT13 (κ := fun e => l.getD e 0) (TT := TT) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hG 0 (fun h => absurd hE h)

/-- One layout of the induction step of a rule. -/
lemma gs {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (l : List ℕ) (w : ℕ) {Z f A B TT : ℕ} {G : List ℕ} {g E : ℕ} (c : Ce Z f A B TT G g E)
    (hG : ∀ r < g, Tru n d b i j (G.getD r 0))
    {k : ℕ} (o : OrS n d b i j k (G.getD g 0)) (o' : ¬ OrS n d b i j (k + 1) (G.getD g 0))
    (hZ : l.length = Z := by rfl) (g1 : 0 < Z ∧ Z ≤ 13 := by decide +kernel)
    (g2 : A + 1 < Z ∧ B + 1 < Z ∧ A + 1 < B := by decide +kernel) (g3 : Gd l f := by (repeat' refine And.intro (And.intro (by omega) (by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => by omega)) ?_); trivial)
    (g4 : l.getD 0 0 = 0 := by first | rfl | assumption | exact Eq.symm (by assumption)) (g5 : l.getD (Z - 1) 0 = w := by rfl) (g5' : w + 2 = n := by omega)
    (g6 : l.getD A 0 = i ∧ l.getD (A + 1) 0 = i + 1 := by exact ⟨rfl, rfl⟩) (g7 : l.getD B 0 = j ∧ l.getD (B + 1) 0 = j + 1 := by exact ⟨rfl, rfl⟩)
    (h0 : nb TT 0 < Z → (fun e => l.getD e 0) (nb TT 0) = i := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h1 : nb TT 1 < Z → (fun e => l.getD e 0) (nb TT 1) = i + 1 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h2 : nb TT 2 < Z → (fun e => l.getD e 0) (nb TT 2) = j := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h3 : nb TT 3 < Z → (fun e => l.getD e 0) (nb TT 3) = j + 1 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h4 : nb TT 4 < Z → (fun e => l.getD e 0) (nb TT 4) = 0 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h5 : nb TT 5 < Z → (fun e => l.getD e 0) (nb TT 5) = i - 1 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h6 : nb TT 6 < Z → (fun e => l.getD e 0) (nb TT 6) = i + 2 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h7 : nb TT 7 < Z → (fun e => l.getD e 0) (nb TT 7) = j - 1 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h8 : nb TT 8 < Z → (fun e => l.getD e 0) (nb TT 8) = j + 2 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h9 : nb TT 9 < Z → (fun e => l.getD e 0) (nb TT 9) = n - 2 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h10 : nb TT 10 < Z → (fun e => l.getD e 0) (nb TT 10) = i + 3 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h11 : nb TT 11 < Z → (fun e => l.getD e 0) (nb TT 11) = j - 2 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (h12 : nb TT 12 < Z → (fun e => l.getD e 0) (nb TT 12) = 0 := by first | exact fun h => absurd h (by decide +kernel) | exact fun _ => rfl | exact fun _ => by assumption | exact fun _ => Eq.symm (by assumption))
    (hk : l.getD (E - 1) 0 = k ∧ l.getD E 0 = k + 1 := by exact ⟨rfl, rfl⟩) : False :=
  go0 e l c hZ g1 g2 g3 g4 (by rw [g5]; exact g5') g6 g7 (hT13 (κ := fun e => l.getD e 0) (TT := TT) h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12) hG k (fun _ => ⟨hk.1, hk.2, o, o'⟩)


def Gc1m4_0_1 : List ℕ := [92405466518032]

private theorem c1m4_0_1_0_3 : Ce 7 0 2 4 281436306297906 Gc1m4_0_1 0 1 :=
  ⟨17, 0x54205320652454316435153005306421542104220524532115311529143805290438, 0, 0x3c308f040, 0x0, (.L 69 0x40c00c21010021000023c03ce0813c23810020c01010810c108100238008b38100b3800010803812c108b04100b0400010802ca04108a04100128004e28100e2802c03812803810003803810012c004108b28110304100210008510108d1410402810802812870010001c000e28000b2800023c00072800002c000004000008000b08000b28300b3c00103c00023c000138001038000f3800011000051000053400023400001c00091c000d30000028000b2800022800072800092000052000071800010c00050c00020c00040c0 3 4), by decide +kernel⟩

private theorem c1m4_0_1_0_1 : Ce 8 2 3 5 281440602318147 Gc1m4_0_1 0 1 :=
  ⟨20, 0x26407639163465307634643004312641263916411640064064310532754565411639154806390548, 0, 0x483092040, 0x0, (.X 85 0x4492c10092c02c32414490c138d2c138d0c12c33410033400c93410090c00093400c124134124100904024804100804004f2010083c02063c10063c03c11812060411803c12003c100604018404100110000f0001800411000413c10010c94410494410c22412c22410402410832c13432c13410c10402014472c100900000920000610000620000e44000128001324301320301338001218000908000920000620000e40000e44000944000744000e0c00020c000e3400093400033400103c000c28300730000304000d04000f04000e2c00072c00032c000d2c000c2c0003280001280009000006000008000001000007100006100005100001100000100 3 17 6 (.L 7 0x12802910410110400112800434412834410110c0 10 1) (.L 7 0xe2c03912c100e4400112c03834412c34410110c0 11 14)), by decide +kernel⟩

private theorem c1m4_0_1_0_2 : Ce 8 1 3 5 281440602318147 Gc1m4_0_1 0 2 :=
  ⟨17, 0x75450634653076346430654165317531064064312641264005322639254816391548, 0, 0x483092040, 0x0, (.X 55 0x30d04114034100d00014004134100100110004010114810100218018008100600000118118304100400000420000510000520000500000424000230000520300530000a24000118000b28000e3000072800071800021400072c00102c000134000e3400010c00020c00070c000f10000130000230000530000e30000d30000728000b28000424000a240005200004200001180007180003180001000002000005000004000 0 5 18 (.L 15 0x31800c21810021800020c00023000c1081301081181081001080085041001140044141005100100141005000 6 3) (.L 17 0x31800c21810021800020c00023000c108130108118108100108008504100114004d141005340040141080141340141005000 6 3)), by decide +kernel⟩

private theorem c1m4_0_1_0_0 : Ce 9 5 4 6 281444898338388 Gc1m4_0_1 0 2 :=
  ⟨19, 0x8749375027518655765137517640374987440642754175400750274427502749265817491658, 0, 0x543095040, 0x0, (.X 80 0x1ca0c12091c10091c000a1801ca2411892810c214100928028124100904024e04124028118028114028110028100028000e0402810013800412400410c21010441411482c104010120b0c124e20100e24001004000918000010000610000320000d40300d2000082c00111830111030111c00091c000714000710000e20000e00000340000e24000024001224000c1c00031c00111c000e04000304000004001004000e3c000e20000320000d2000032c000d2c00012c00082c000c28000328000728000128000b280000180009180003080000140009140007140008140002140000100007100006100002100005100 5 1 32 (.L 7 0x31400d01410031400101400c1141401141001140 5 3) (.X 23 0x920020b2412862411062410092c02c52410091800091000091400ca14124a1412ca1410cb14128b14100314000914000b14000a1400c11412411412c1141281141001140 4 5 15 (.L 11 0xa10028910100910024110100110000a1000431012831010031000c5101005100 4 10) (.L 16 0x81001032010032000031002070c11070c10031c00072000c51c12051c12091010071400091001c4141245101005100 4 8))), by decide +kernel⟩

private theorem c1m4_0_1_f0 : Ce 7 1 2 4 281436306297906 Gc1m4_0_1 1 0 :=
  ⟨24, 0x643515416529054164200531643804236421042204380530143805291530652443205420532054311529542115315321, 1, 0x3c32cf28d, 0x1000, (.X 134 0x3054012901410d01410101404121410121401464810121804941810141801885010142002135015102013ce3010c23c130e34120530138c1410135005104c13871812861410c61414061412052411502812462012881810c81814081810033c001250000840000640001014000c20000b38000438000f38000e1c000e34000a40000440000340001340001240000740000c38000c24001420001440000f38000148300100001340000a18000318000b14000a14000314000930300914000814000308001650301608000f08000408000440000400001604000c14000e14001318000714000818000718000614000740000200000a0c000a5000125000045c000b3c00143c000408000308001608000f08000c24000b24000304001604000c38000b38000438000f38001538000a20000320001320001420000b1c00041c000e1c000a18000318001318000918000818000718000a40000340001340001240000840001140000c34000f34000e34000c14000b14000a140003140009140008140007140006140004000003000002000001000 15 10 32 (.L 38 0xb0c000000400a34034c2810cf2c100b3c02c53c100f1403ce14100e14014838100e20038c20100c28000c20029030121030100c40030f40100c28030f28114a3c100a3c000f4002943c14143c10143c000e2005083c138f20100f20000f14034f28150a3c120a3c140a3c114a3c100a3c0 3 11) (.X 16 0xe40038f40100e20038f20100c28030f28100338038f0c12833c12033c10033c000f4000ca3c120a3c140a3c100a3c0 5 11 15 (.L 26 0x440010740100440000740010e4011ce40100e40040838100e20038c20100c20020a30100c28030d28100a34000000530920100920020b24100b0c000b24000b2000c52c12452c12052c100b140 16 4) (.L 27 0xe14038314100338000314038b0c114b0c100b0c000000400a34034c28129034101034034c40100c28000c40028830140830100c20030e20100e20020638100e18020538118538100e14038b14100b140 5 14))), by decide +kernel⟩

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
def Gc1m4_1m34_0 : List ℕ := [129767388074512, 92405466518032, 129788861772561, 200136132206848, 200124001341952]

private theorem c1m4_1m34_0_0_3 : Ce 8 1 2 6 281472092108338 Gc1m4_1m34_0 0 5 :=
  ⟨15, 0x173047297621572976317320472406220730573057245731563847314638, 0, 0x2c308b040, 0x0, (.L 54 0xa14028b14100b1402c31410031400c414100a1401432811432c10031001000c100300000d0c10033410c214100d0000013410020c00c008110200100b2802cc2810030003410c10010c128730100134000304000334000304300328000b28000728000718000c1c000304000c2c00032c000e18300938000334000134000210000c28000328000728000b280009200007180002140004140002000001000004000 5 10), by decide +kernel⟩

private theorem c1m4_1m34_0_0_1 : Ce 9 33 2 7 281472360548146 Gc1m4_1m34_0 0 5 :=
  ⟨15, 0x482968316738073568295735472187310722872158245831573848314738, 0, 0x2c308b040, 0x0, (.X 94 0x62c02c31812c31410072c02c21c100c20000c1c000c1802433012033011c33011833010071001c21010033000032c00021c03020c12c20c12430811c30811030810030800031800031400031000800c11800c11400c11000c12cc0010032413032410832411432410000c000e0c10033810000c00010c11470c100e2010ce2010c23012cc0810003800013810c138100338000304000e0400031c00091c000d0c300d04300d1c000718000914000814000614000338000004000304000e04000030000324000008000c08000e2000001c00031c000c1c00091c000d1c00021c000018000318000c1800091800071800002c000c2c00092c00022c00082c000014000314000a140009140008140007140006140000100002100 7 9 15 (.L 10 0x1000091010002400091000022411022410090800872411072410091c0 4 0) (.L 48 0xc18030818100c20030020100818000520118520100814020014100014014600114320100320020b0c10002000032c020b0010c02c100018000b18100b1410002c00092c11892c11492c10092c02472c10072c00062c01c52c11852c100b1401462c10091800062c00071800032400091c000c2410cc2411cc24118c24100c2403002410002400072411472410091c0 6 12)), by decide +kernel⟩

private theorem c1m4_1m34_0_0_2 : Ce 9 17 2 7 281472360548146 Gc1m4_1m34_0 0 6 :=
  ⟨15, 0x83018308320482487210722682987316824683058296831673858315738, 0, 0x2c308b040, 0x0, (.L 50 0x71401c81410081400071402031411c31410031401460c10060c01800c10000c00040c11432010001000011010c51810081c02091c124a2010c21410020c01820010c00810000c00010c10040c00030400081c00030430031c00091c000928000938000d38300d30000c2c000600000a2000060800000800080c00040c00091c00081c00031c0006140002140000040004040003040 5 7), by decide +kernel⟩

private theorem c1m4_1m34_0_0_0 : Ce 10 81 2 8 281472628987954 Gc1m4_1m34_0 0 6 :=
  ⟨17, 0x79310822093098217929983178386924492419309320683559296931683859315838, 0, 0x2c308b040, 0x0, (.X 60 0x2430812420c124a0c10032402400c10000c01440010c400100010000110100a0c02c22811422810c22812422810022c00832c100310108314108f2c128f2c10020c00c00810000c00010c10010c000310000b3c000b14000b0c000f3800073830071800000800022c00100430100c30102c00000400023c000b3c000028000228000b28000f28000f34000f38000b14000d30000b0c00010c00050c000024000224000a240008180007180001100005100003100 9 5 28 (.L 12 0xb1402c214100b14008a1412ca14100214000a140080141280141000140009141005240 5 11) (.L 9 0xa14028b14100b14000a1402c2141282141002140089141005240 5 10)), by decide +kernel⟩

private theorem c1m4_1m34_0_1_3 : Ce 8 16 2 6 281472092108338 Gc1m4_1m34_0 1 1 :=
  ⟨25, 0x731062347317321573176305638763106224620632076215729562017311635073017307620472473201729163807290638, 0, 0x543095040, 0x0, (.L 114 0x91001072411c32410091000c624110624100624024a18100a1802831812431812811810c11810011801820410021800031800871810c71810070c00071800072400020400c11c11811c12411c10870410070400020401c80410880410080400572010401c15c72011c65c11810c10172005c02010402010c21c12070811841c104a2411840810902010102010432810170000015c119704100610001720001704001718001760000a04000a60300a5400165400145830144400170400176000171800031800011800062c000240000040001140000f2c200f3800174c001720000720001760000708000808000a0c00020c000a04001704000304000700000800000100001718000718000318000118000a54001654000354001444001348000840000240000d40000040001140000238000f38000d3000062c000a240003240001240006240007203007100002100006100005100 4 9), by decide +kernel⟩

private theorem c1m4_1m34_0_1_1 : Ce 9 34 3 7 281472378373955 Gc1m4_1m34_0 1 1 :=
  ⟨35, 0x68390841873108342841274854301841643007320431843158416748743068340733074568418741084058342840183484308730174507311431184024311839174808390748, 0, 0x603098040, 0x0, (.X 184 0x3ce24100e24039924100f2402533c12533813ce4c100e4c03d94c13994c14ca64124a6410123800194c00192800192403994814d264129264125264101264066048100f4c000f2404c13c12413c10194c001924000f0404816414c16412416413d90410c52c10452c10c214138d4c10dd3016c01410401410006c00016c16016c138d24114d2413ce14138a34114a3410190400406410053010c274101280048f8010403813d980101938128e64114e6411c10c101524000d24001424001324000a2400123c00123800121c00124c001228001224001284001b04001e84301e6c301e5c001758001238000f3800123c001058300f40000f14000e64001908001900001914000f38000014000614000510000c14000f64002064000e64000e30000e14000c38300c14300c28000b28000a14000f80000f38002088001284000f64002064000e64001908000e0000190000197c000274000e3400080c00020c001e5c001550000250001d5000121c00081c00181c00031c000e30000030001d3000086c00036c001204000f04000004001804000304000704001b04001470000e4c000d4c00014c000818001818000318000718001b18000118001468000e2c000e28001928001828000d28000328000c28001328000b28001758001524001224000e24000d24000324001424000124001324000a24001244000f40000f14000e14000214000014000d14000c14000614000b14000a140009140008100003100007100006100005100 12 3 7 (.L 45 0x1570071454101570001550054950101470001a7030146800142405022410022400832410032400c524100224024508109914100914024f1413c12410c124101524000324000124001224001204000124048e04124e04100124000e04000f1400191403850413c114164114100114004314138c04114c04100314000c04014c0c1043301003300 28 21) (.X 56 0x2ce0c128e0c100e0c03800c12c51812c51012c51c11061c10071801c11812061010071000061000061020011800071401850411c11410081c01d820100860021b6012986c10186c06066c100818000810018520110520101b18001b2800081401856c12856c121b1410000c000714001b1400011400061400051000050c12c50c12031411c31416c31410431411831411031410000c000328000314000c0c128c0c114c0c1003300 5 11 13 (.L 14 0x62c01882c10082c02072c10072c00062c02042c11c42c11842c100b1001852c11052c10072c000b140 11 6) (.L 13 0x1b2c06c12c101b2c00012c06c32c10432c10032c00ca2c16ca2c100b2800452c12852c100b140 11 27))), by decide +kernel⟩

private theorem c1m4_1m34_0_1_2 : Ce 9 33 3 7 281472378373955 Gc1m4_1m34_0 1 2 :=
  ⟨24, 0x684187416730674887400841073358416839873058340732284084300840743057308431873128412839274818391748, 0, 0x603098040, 0x0, (.X 103 0x44a30100c28030e2813094410112402c144124144100210008c10100c38044130138130124c04100c04000c10004030110030144b24104b2412c930128930104c2410c22c10001002c11010011012ce44128e4410513810402c138a2c130304110304100330000c4400c530144530110530100e28000344001114001138001104001128001124001148000110001138000e04000448300610001538000c00001124000640000c0800114c00075420081c000c24000b24000a24000510000344000c2c000c00000b00000318001740301758000c58000314000c14000308000c08000b08001538001138000b3800144c00114c001148000304001104000004000e0400022000064000053c000c28000b24300b28000228000e28000d28000c24000b24000a2400081c0003100006100005100001100 11 3 13 (.L 12 0xc04000124030b04124b04100c2c03112c10512c10112c000b0404432c10432c10032c0 1 12) (.L 9 0xa10028210100210000a10008b10128b10100b1001032c10032c0 4 10)), by decide +kernel⟩

private theorem c1m4_1m34_0_1_0 : Ce 10 69 4 8 281472664639572 Gc1m4_1m34_0 1 2 :=
  ⟨32, 0x79517840695139510951694498403950385868408540084315411950295139492950794995419540294498510944095098410842985078582949285819491858, 0, 0x6c309b040, 0x0, (.X 148 0x2c940100940040624118850150c18100c18030118100850020050124e4012ce40100118050018104018150f2013140c10140003c15010015013140414c14410cf2c104f2c11900414023c10c23c10403c101018001418040718150718150c3c10062013c81813081810834014434010122014c10c13d950131950124d40138d4012cd4012473812c73810193000143000140c001404000144001950000850001b5000140c00140400141c001034001c6c301c44300d70001950001d34000018000f00001978001f74300a7c000a18000f20000848000818000e34000850000f3000083000183c301820301848301830000c2c00167820165400072c000a18000f18000c18000018000818000718000f64000a7c000f20000848000f08001978000938001038000934001d34001034000e34001070000d70000550001950001b50000f4c001a30000f3000193000083000183000133000100c00020c00140c00130c000c0c001754001654001004001404001304000c04000304000f0000080000120000010000104400034400014400091c00101c000e1c00092c000f2c000e2c000d2c000c2c00072c000a180009180008180000180007180005100 20 15 36 (.L 7 0x118018f04100f04000f1800543c11943c100f500 6 1) (.X 18 0x2cf40100f4004033c12cf0c13134410134404434c13130c10130c00cf4c12cf4c100f4c04c13c100f0c000f0400d43c10543c100f500 11 15 15 (.L 13 0x32c00d12c10112c04532c10132c00032c04cc2c10cc2c144c2c100c2c04cf2c130f2c100f2c0 11 3) (.L 14 0x32c00d12c10112c04412c10032c00012c00d02c10502c14502c10102c040f2c10cf2c10012c000f2c0 11 3))), by decide +kernel⟩

private theorem c1m4_1m34_0_2_3 : Ce 8 1 2 6 281472092108338 Gc1m4_1m34_0 2 5 :=
  ⟨19, 0x7621472957294731573056380730173073207321172906226320763116384620572447245731, 0, 0x542015040, 0x0, (.X 141 0x4738144f0c100040001018040600144018140018118544101114000018014644101118101118044f1811843c100e1c03821c10010c00c504100f1801c60813c218138218100f0800021c00021803c50811c508118508100114018704114704100f1003c31010021c00011c00831c10431c100114000f0c00070c00040c00831410431414450c10050c14050c13c50c11c50c11050c10050c03820c11420c10441c13c71010831814060c11c60c11460c10021401850014401410801410011000461010c61010101800100c01874010c740114f44110a0410101c00101404051c13c51c14071413893c13493c11d240144f0010113c00093c00110000003c00003c300014001014000f14000f1c00071800071400071000070c00020c00121c00063400060c00042800110000124000004000113c00003c00093c00000800093800023800013800121c000c1c000f1c000018000f18000218000118000718001114000014001014000f14000714000614000f10000710000610000510000934000e34000634000b30300b2800012800042800092000020c00010c00070c00060c00050c00040c0 13 6 32 (.L 25 0xf3803d138101138044038100038001038100f3804433810033814033813c338140e0c100e0c00c138101138000038001038000138044638100638140638104638100e18038d181006340 14 15) (.L 3 0xf3403c6341006340 13 15)), by decide +kernel⟩

private theorem c1m4_1m34_0_2_1 : Ce 9 33 2 7 281472360548146 Gc1m4_1m34_0 2 5 :=
  ⟨18, 0x83018308320072218298321483147381738472087318721682973206738582448246831, 1, 0x6020180402c00cb2ca, 0x6400, (.X 55 0x28c2c11002c100b1002c210100b0800021002c70811070810881c10072001c22010070801070010801c10041401071410071401461c11ce1811c420108810100808000b30000e1c00071400081000040c000b00001138000b1c00002c30001c000e1c00104430103c00013c000720000008000808000e18000718000b30000a30000d30000b10000010000a1000091000071000081000021000001400071400061400040c0 10 11 11 (.L 9 0x40c01050c10040c00050c01000c11400c10000c000000400b280 3 4) (.L 3 0xa10010b28100b280 4 10)), by decide +kernel⟩

private theorem c1m4_1m34_0_2_2 : Ce 9 17 2 7 281472360548146 Gc1m4_1m34_0 2 6 :=
  ⟨21, 0x182917384831472018304824832047388321732067380722083087318721682958715720682458246831, 1, 0x6020180402c028b48d, 0x6400, (.X 85 0x400070410070810070400831c10431c10070c00c21c11cb0812c04811c90c10022c00090c02c90810c22411cb0c124b0c100224008724100b1402c71410071401461c11c91810021c00801c12c70011030812c308134c48128c48100c4800121000120000020c00072400004830070000071400090c00092c00110c20112c000b0c000b34000b28000920000c48000724000c5000121000020000120000070000040000071800091800132c00022c00122c00072c00092c00112c00042c00002c00020c00070c00090c00040c000b0c001020301038000f38000c34000b34000c28000b280009200007140000140006140002040004040000040003040 4 2 15 (.L 7 0x40044001004000004040002101042101002100 1 0) (.X 4 0x122c04842c12c2101002100 10 11 3 (.L 3 0x1228048b28100b280 10 18) (.L 8 0xb3402d234101234000000500528100a14014b28100b280 13 11))), by decide +kernel⟩

private theorem c1m4_1m34_0_2_0 : Ce 10 81 2 8 281472628987954 Gc1m4_1m34_0 2 6 :=
  ⟨21, 0x983148200930783818385820483883205981493149241930932008227929982193211929692459247931, 1, 0x6c201b0402c044b2ce, 0x7400, (.X 73 0x3402c100234001408135408100004000f04108f5010143c14442c13842c15133c10143c05023c134f08130f08150d4c10063403541810071801875011941c11c518101408008050135400100c2c00042c00002c00141c00002c301400001418000748000d3800094830092000141c00140000144c00143c00133c001418000018000008000f0800143400003400133c201334000f34000234000030000f30000d30000748000d44000444000d40000004000f04000204000c04000d3800043800002c000d2c000c2c00042c000a2000092000071400061400040c0 12 2 15 (.L 7 0xc04004030100030000c040002301042301002300 1 12) (.X 4 0xd2c02cc341342301002300 17 13 7 (.L 3 0x112c02cd44100d440 11 17) (.L 8 0xd38034b38100e2c000000500644100644018d44100d440 14 13))), by decide +kernel⟩

private theorem c1m4_1m34_0_f0 : Ce 8 1 2 6 281472092108338 Gc1m4_1m34_0 3 0 :=
  ⟨26, 0x56387630073107290623472417301731732076205724462063205620473156351638573176217321763117295729062207300638, 2, 0x54425558054f215508, 0x10015402, (.X 174 0xa30028830100b38000b30038f2c130f2c100e20000c2002c83c138f20130f20100f20000000420550104458100550014950120950110f4412530412903011153c15510414410811020412420410020410150800021005430811030810150c00020c00050c02c50810c50810c21410852012452010870c144e30108e30114e30144d38108d38114d38101424055444111444125150150d24130d2410c610154f50110f50138c3c101030000b5400115400154000153c00151400153800155000155800150400153000152000155c00061000125c300648000b18000b20000b5400155c00151000155800153400152000150c000b1400052800082c30052000050c000f10000b0800130400154000153c00151400150400023800022400023400022000020000021400060c001124001104001030000230000f30000e30000d30000204001304301344001540000b0800110800156000196000021c00113c00155c000b18000b14000214001110001510000f10000610001138000238000f38000538001028000528001150000f50000450001324001124000224000524001558000458001134001534000234000534000e30200e34001434000934001304001104000204000904000648000448001130001030000230000f30000530000430000e30000930000d30000b20000220000520000a2000092000070c00060c00050c00040c0002000001000 1 22 27 (.L 16 0x11080011300084441304441011100002100009300449101089101444241304241004240000044016000001581016040 2 17) (.X 19 0x8554124554141514108d54114d54124d541015140015240015340142541242541342541015080015240081541241541015040556041016040 10 5 16 (.L 39 0xb5402c254100b0802ce08154e08100b3800023802d538109538101538008854138854101520000e2002c80815422013822010022002cc08154c08120c08120954100920054c24120c24100230000930038c54109530125530100b30001530000c2002c530154530120530100530030a141005280 21 11) (.L 7 0x530031014101014000530040a14130a141005280 12 5))), by decide +kernel⟩

private theorem c1m4_1m34_0_3_3 : Ce 9 1 2 7 105550500103986 Gc1m4_1m34_0 3 5 :=
  ⟨10, 0x6831173887310722872168294829583148317320, 0, 0x2c200b040, 0x0, (.L 17 0x400030410030000020c10030800030400090830090430091c0000200007180005180003080000080005100003040000040 1 0), by decide +kernel⟩

private theorem c1m4_1m34_0_3_1 : Ce 10 33 2 8 123142954588210 Gc1m4_1m34_0 3 5 :=
  ⟨10, 0x4929183879319831082298217929593149318320, 0, 0x2c200b040, 0x0, (.L 15 0x400090410002400022410000800090800000400090400002000070830070430061c00061400041400040c0 1 0), by decide +kernel⟩

private theorem c1m4_1m34_0_3_2 : Ce 10 17 2 8 123142954588210 Gc1m4_1m34_0 3 6 :=
  ⟨14, 0x48386838183849317931983108227929982193211929693159318320, 1, 0x2c200b0402c230b28d, 0x6400, (.L 27 0x34000a34100d28000000530008128100134428100204100108000034000d1000000400002800042800012800003000002c00090430092830090830092000072000071400061400040c0000080001080 13 0), by decide +kernel⟩

private theorem c1m4_1m34_0_3_0 : Ce 11 81 2 9 140735409072434 Gc1m4_1m34_0 3 6 :=
  ⟨14, 0x1a2969384a318a31a93109228a29a9211a31493819386a315a319320, 1, 0x2c200b0402c230b2c4, 0x6400, (.L 26 0x10000b10100b1000000053000811052c12c100100204100b04000204000b14000d14000b00000200000100000030000a2c300a08300a04300a2400082400081800071800051000001000000c0 4 0), by decide +kernel⟩

private theorem c1m4_1m34_0_4_3 : Ce 9 1 2 7 105550500103986 Gc1m4_1m34_0 4 5 :=
  ⟨30, 0x183183210830183087211738473548314829083183206829582973208731583168310735687158714824072367204721682458248720572007224720, 0, 0x1080040, 0x0, (.X 199 0x4020104f20100f2010502013d02010102002014010002002010014901c110f2812ce4410083c02013c11c13c104d38140d38100d3811c14810120400124000121c004f48140f4811cf4810123c04993c11c20414410813c10810400813c008104f34140f34100f3410003c03c900100124100f24000120000124000f1002040412440413c110100a10000110004210104010100f2400502413d024100a1400021412821411032010421c11021c100b0c01831c12c70c10071410871413ce5411953815563810012002190415590413c16413d00010524410594810070c00050c00040c00002000083c00081c00082c00083800081400081000080c000850001d50301d70001670001654001638001538000b38001134000e3400123c000f38000d58300d38300f34000814000b1400014000013c00102000082c00083800021400021c00071400000800001c00001000010800011c00013800013400016400192000083c00102400081800085000080c00070c00060c00124400014000010000000820001c20100000016c000108000008001670001d70001264000164001020001654001954001a6c301a4c00123c00013c00103c00003c00023c00193c00153c00011c00101c00001c00021c000f1c00112c00072c001060001218001718001118000818001518001638000138001138001038001538000f38000b38000228000f28000b28000850001024000024001324001234000134001134001034000f34000e34000830000014000214000714000b14000010000210000710000a1000091000051000080c00070c00060c00050c00040c0 14 1 1 (.L 3 0x8380201381001380 14 8) (.X 71 0x81c00081801cb20118b20100b1801832c10082c000b0c02052c10c52c120b1410082c00072c000b38000b14000a2c200f28000b1403c52812ca14100a14014428100a10028f10100210000f10010f0811423c11023c13c01410023c00001400853c100f14100f1400071001473c110f1c100f1c048d1c13cd1c12c74410111c01c244100734044d0811c234148118100118019504104f5411953c10015400153c00505413d054101054054e40101038040038100234000038044e08134e08100238100238054e041401381001381081381001380 6 7 20 (.L 21 0xf1803d218101218048d18100634035118101118044e18100638044b18138b18100b1802c818100818000f1800063404871812071813c7181347181007180 6 15) (.L 13 0x6140142181002180084181006100101181001180006140047181087181147181107181007180 5 6))), by decide +kernel⟩

private theorem c1m4_1m34_0_4_1 : Ce 10 33 2 8 123142954588210 Gc1m4_1m34_0 4 5 :=
  ⟨23, 0x9301930082309311838192919319320492498307838792948389821593198319321793183204931582008224820, 1, 0x10800402c530b0ca, 0x7400, (.X 97 0x475011c05010405010140002010015010010070c12870c11050c11c02810402810075005011c10011c12070410c70412891c101404050204104008101404050b0410042c00142c00012c00042c05072c10472c11072c11071411c12411c40012860c10492c10075000140000140800144c00104c30064000080c00060c00050c00072c00070c00010800011000043000042800010c000a2400081c00075000070000111800052030050c30071400080400070400000400143400015800000800010800155830153c00144c000710000008200010000510000110001210001140000640000f38000d3000043000072c00052c000728000028000628000128000428000c28000724000124000b24000a2400080c00070c00060c00050c00010c00040c0 1 8 10 (.X 15 0x40c01000c12800c10000c00c80010080000022010010c11010c12810c10080800012010812010c8041008040 10 0 10 (.L 15 0x42c010c2c10042c02c510100510000430000c2c010c1411053012c530100530000000400a0c00c0281000280 11 4) (.L 12 0xc2c02c530100530000000400c2c02c430100a0c030a1010c4281004280100281000280 11 12)) (.L 4 0x8500501201008500008040 20 8)), by decide +kernel⟩

private theorem c1m4_1m34_0_4_2 : Ce 10 17 2 8 123142954588210 Gc1m4_1m34_0 4 6 :=
  ⟨27, 0x83598204931693109304924082309319320193079299821932119291931783859315838983179317820482018388320682008225820, 1, 0x10800402c72cb289, 0x7500, (.X 111 0x485010085010142002015010405012005010140005010012802416002410072811472810c72810176011576015c01411c01410140405020410400810085c124e6010081c10c81c10100c00c140101404000140050f04140f0410014005c80414080410012010175000140000142800142000140800144c000c4c300e3000144c001728001760000a60000e60000a1c00170400010800010c00175000142800142000143c00146400012000084000075c30072830076030081c00015800115830124400010800010c001a50001704000100000664001464001728000b24000024000938001760000a60000e60001720000120000020000158000840001254000a1c00081c00101c00144c000e3400001400091400124400013c00103c000e30000d30000108000008000b0c00010c00000c000a0c00090c00080c00070c00051820050020050820050c00040c0 10 0 10 (.L 14 0x10800970410170400545c10175000170805005c10805c15ca5010170000142805ca001500281000280 2 1) (.X 10 0x24060114060100060000a14000a0c060a0012402811402810c0281000280 5 9 10 (.L 12 0x100c00cb40100b4004072c100b1c000000400a2402832412c90c10090c00c5241009140 3 16) (.L 15 0x100c00cb40100b40000b0c04072c10c72c10cb1c100b1c000000400a240298241009600285241605241009140 3 16))), by decide +kernel⟩

private theorem c1m4_1m34_0_4_0 : Ce 11 81 2 9 140735409072434 Gc1m4_1m34_0 4 6 :=
  ⟨26, 0xa301a304a24a320a9218a29a92009350a3109238920492019388938a9316a318a3193204a311a3149381a29a321692009225920, 1, 0x10800402c930b1c5, 0x8400, (.X 116 0x4b4011c13811c11410404012c04010004001c100140100138b28100b2811c120120928104e14100b4001cb04128b0413812c10012c14012c100e0400403812ce0010014004020411431c101420020b50100b5002d55010014002c154141504104008120b2410483812c838100b40000040000240000a4000114000064430060c00070c000728000a2400072c000b50000b2800091c300928300b24001140000a40000704000e0400010800012800012c000b40001540001340000c20000120000520000020001504000704000e0400190400152c00072c000e2c00012c001864301858001758001550000b50000e14000c14000114000e00000100000b00000500000108000008000728000128000b28000b24001424000a2400133c001340001240001140000610000720000e00200e08200e3c200e20000d20000c20000120000b20000520000020000a2000092000070c00060c00050c00040c0 10 2 20 (.L 5 0xa400401281001280042281002280 16 10) (.X 17 0x1401c10073801ca3811ca20100700000e28000a2001ca001380281200281381281201281001280000280042281002281002280 5 14 10 (.L 12 0x1420020c50100c50000c20050930120930120c24100c2400000040071401ce14100e140 8 20) (.L 12 0x1420020c50100c50050930100c2400000040071401c814130520100520020e14100e140 8 20))), by decide +kernel⟩

private theorem c1m4_1m34_0_f1 : Ce 9 17 2 7 105550500103986 Gc1m4_1m34_0 5 0 :=
  ⟨28, 0x6735872008291738183083204824872168290723083108300738873173206720072268244720572068311829832148315831183187306738, 4, 0x2c334b10d00b2002c960661864f60a1d8547, 0x5403540410016402, (.X 208 0xc6c06c730100c0c00090c000320030a0c124a0c120a0c100c10000910000420030a10124a10120a10100730000724000720030a1c124a1c120a1c11072810c72810072800000041ce54134e0c13893012c930118a54100e54038d5411cd5412cd54101560054d60134710140664155918149740110e2c10ce2c134e1c12ce1c119a2812882412c92010831c15902c134b40118b4013cb4011926815da48159a48155a4814163416165414165410840c100b18000b4801942c14942c16965c138d2412cd24128c2016da30155264101a30001a58001a28001a5400074800124000121000120c001220000e48001a48001948000d48000c4800064800125800125000125400124400121000120c001208000244300508000d2c00124000040c00072c00074800071000070c001a18000e2c000e48000e10000e0c001a48001740000b60000b10000b3c000b0c000650000628000c20000b20000a20000c24000b24000920001660000d20000510000b4000164000040800030800071030070c300e1c000e34000734000e30001a30000d30000e6c001a6c00076c001a5c000e2c00072c000d2c000c2c001a18001918001a48001948000d48000648001a58000d58001740301758000b58000b50000650001a28000c28000628000e24000930200920200d24000c24000b24000a24001a54001954000d54000654001654000a54000d60000b60001660000614000d40001740000b4000164000154000144c001204001244000e10000710000d10000b10000510000e3c000d3c000b3c00103c000e0c00070c000d0c000b0c00040c000d20000c20000b20000a200009200007080006080005080004080003080001000 15 18 27 (.L 27 0x654054b18100b1800065402d81815581815466010066000000440193c03d06415562c12d054101940001540065240155240100b58000b5400124005922c15522c140b48100b4802cf4816523c10123c0 21 6) (.X 16 0x34e4812ce48100e48038b48100b4802d048138d4812cd48140d48100d48001240038f48134f4812cf48140f4810123c0 2 12 9 (.L 74 0x910024b10100b1002d210101210000910048d10124d10100d1001033410000c53434812c34811032410120c00090c01032c134b0c148b0c124b0c100b0c000b2404882c11082c10c82c100008500b2000042000032003484812d22011122010d22010122003474812c748120748100748048b1c11072c10c72c10072c01cc2c148c2c110c2c10cc2c11cd48100c2c02d230134c48120c48100c48048e3011072410c724100734000724000720000e30034c1c124c1c120c1c138730138430134c10124c10120c10100730000c10000c0c01c23011023010c230100c080 4 9) (.L 7 0xe6c06cc38100e30039230100c48048230100c080 27 14))), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_1m34_0 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : i + 4 ≤ j) (hc : n = j + 3) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_1m34_0.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_1m34_0.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1] (j + 1) c1m4_1m34_0_0_3 H0 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_0_1 H0 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1] (j + 1) c1m4_1m34_0_0_2 H0 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1m4_1m34_0.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_1_3 H1 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_1_1 H1 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_1_2 H1 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc1m4_1m34_0.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1] (j + 1) c1m4_1m34_0_2_3 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_2_1 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1] (j + 1) c1m4_1m34_0_2_2 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_2_0 H2 o o'
  have H3 := snoc H2 R2
  rcases Nat.eq_or_lt_of_le hb with hb | hb
  · exact gf e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_f0 H3 rfl
  have R3 : Tru n d b i j (Gc1m4_1m34_0.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_3_3 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 2, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_3_1 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_3_2 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 2, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_3_0 H3 o o'
  have H4 := snoc H3 R3
  have R4 : Tru n d b i j (Gc1m4_1m34_0.getD 4 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_4_3 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 2, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_4_1 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_4_2 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 2, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_4_0 H4 o o'
  have H5 := snoc H4 R4
  exact gf e [0, i - 1, i, i + 1, i + 2, j - 2, j - 1, j, j + 1] (j + 1) c1m4_1m34_0_f1 H5 rfl
def Gc1m4_1_0 : List ℕ := [92405466518032]

private theorem c1m4_1_0_0_3 : Ce 7 0 2 5 281474776458546 Gc1m4_1_0 0 1 :=
  ⟨23, 0x6314538653065315320163063200522165146296521163146316321452006300523462465201629153806290538, 0, 0x483092040, 0x0, (.L 116 0x1008040e08100e40041138100e08044338108338100e0800d138109138138b4410112c03804412c04410034400030804410c10810c14472c10014400010804470410870410011c00072c00461c12c61c11c41811c61014400410c244100038000b3810002c01c12c10012c10432c10071800401c11801c11c510100f1c12cf1c108f1c10001800011812c11811d01410911c12cc3c10051000061000012c00011800071800065800062c000b58300b24000610000a24000e08000f00000f08000718000814000810001328000e2c001008000e30000b30000a24000f1c000100000f0000070000084800010c000038000338000744000044000118000f4c00065800065000155000074000111c30114000012c00032c000e2c000814000714001014001328000f08000708001208000308000e08001108001008000f30000e30000d30000b30000324000b24000a240008100007100006100005100 2 16), by decide +kernel⟩

private theorem c1m4_1_0_0_1 : Ce 8 2 3 6 281474794288707 Gc1m4_1_0 0 1 :=
  ⟨32, 0x17411630074106450633063157397631763017402740273974312741263004310630543026480632574176415648563007407430643057341739164807390648, 0, 0x543095040, 0x0, (.L 284 0x1e0c00df78101f78001e0c07c17810c178101e04078f04100f04005a3c100f6806883c100f2002043c100f1001053c178004105000178f7c101000001f3c000f4017d03c10503c16903c101f3c00103c000f1407c63c14063c12063c11463c11063c100f1803d418119150150f4413d12013d44013d11010143c000f68050c3c140c3c168c3c13c91010407813d11410144400112000111405064412064411464411064413d118101e00001e3c00093c000f20000f04000f30000f1400113c00112000111400117830113c301118000f1801062414491813c918151018101018000614000e1400112400093c000e74000914038574125d14101030001074000e74001d14000918040674138674114674125d18100e74001d18001d1403907411907411507410107401907c175f40101a30030368101f4000103000036805034017c34013034016900c10100c00d64010105800160c04015810c15810160410160405870410011c005b1c101a40131a4010403c14585010c25810016813016814017c11c46c11db1014010c16810c10076c01c16c14015011c61015171810013000403013140c101d18019b7410c27814452013c520144d10100d1001063414070010401c114810101118018d44101430051830151b5c11976c10405814160016972012451812051814535011053415183c100c1c10085c00171800016c00076c00176c001b68001b18001b10001f04001f74001074001d6c00144c00127c30127430134800132c000b2800146c00016c00076c001030000030000c2800132c001d6c001b1000176c001768000f3000073000183000081000051000144000112400105800144c00114c00113c001e3c00093c001120000f20001000001e00001600000f00001038001404001f0400100400000400101c00161c00001c00140c001f0c00100c00010c001f7400107400097400145c00085c001e0800160800030800146c00016c001d6c001c6c00176c001068000868000168000368001768001b68001460001160000f60001864001134000f3000003000073000183000132c001418001018000918000818000e1800071800171800155830151c301518000d18001448001348001114001014000914000f14000814000e14000d14000614000c28000b280009100008100007100006100005100 3 30), by decide +kernel⟩

private theorem c1m4_1_0_0_2 : Ce 8 1 3 6 281474794288707 Gc1m4_1_0 0 2 :=
  ⟨16, 0x740573406322761063376302740564874307640763157392739264817391648, 0, 0x543095040, 0x0, (.X 61 0xc24024130100b24000b1c02462c11c62c10402410c224100d28000d1802c134128134118134100d04004034134304130304124f3411cf34100d0c00c534118724100130000c08000708000314000c14000718000034000004000b04000b0c00010c000d3c000130000330000b28000128000024000d24000f24000d1c00031c000f1c00093c30091c000738000308000c08000908000708000d14000314000c14000b18000118000a180009180008180007180005100 9 1 4 (.X 8 0x31c01c90c11c934100d2400032403412410c1241001240 6 13 16 (.L 6 0xb28000b34000d2802c634128634100d180 10 11) (.L 17 0xd1c01cb34100d1c02c33411c334100d0c034b0c100b1c000b34000b0c03492c10c92c100b24024d2c100b3402c634100d180 7 13)) (.L 17 0x91c01cc24100c24024330100c1c00c23011c230100308000c0800c10813010810010800032400890410c1241301241001240 7 9)), by decide +kernel⟩

private theorem c1m4_1_0_0_0 : Ce 9 5 4 7 281474812118868 Gc1m4_1_0 0 2 :=
  ⟨30, 0x684938516758875067408741084407580742754037588541875168512851384907430851385028508740284408506844084985402849275818491758, 0, 0x603098040, 0x0, (.X 156 0xc220154734134454120004100d1c01c034134a1c101510034054110054110d0c10015405560410402813402810003403450011050013822810c228100a1010015800405813c33810833813972011c63410173803875c134b2812c934128934100014010504100114110d1411c41810461013461011461010c61010151c13951c12875411075412442c100e54000d5403985413585415d238121238100910000134000934000d1c000d18000d14000d0c000d1000013c000d30001238001c3c301c30301270001240001834000134000d14000d0c000d3000114000093400011800061400060c000d1c000d18000054000a54000754001654001154001838001240001924001918000d6800185400115400151000187400000400013c000028000b28001748001838000138000f38001238001950000b24001924000a24000a08001270000e70000020001720000a20001220000220000134000934001b68000d6800001c00171c000a1c00005800191800011800071800005400185400175400115400075400165400144c000114000d1400061400124000114000010c000f0c000e0c00020c000d0c00060c000d30000010000b28300b1c300b10000110000a100009100008100007100006100005100003100 4 3 17 (.L 17 0xa54054128100a54004d28154d28100128000a34004328134328128404154404154110100a0c00011002840c1043101003100 21 10) (.X 11 0x20a38100128000a38004328138328120a0c100a0c000f1002840c13c3101003100 8 10 15 (.L 13 0xf2003c120100120000f2000432013c32010080c03c42010c420100810004a20110a20100a200 8 15) (.L 14 0x80c00cf20100f2003c12010012000080c004e2013ce2010ce20100e20038a2010ca20100120000a200 3 8))), by decide +kernel⟩

private theorem c1m4_1_0_f0 : Ce 7 1 2 5 281474776458546 Gc1m4_1_0 1 0 :=
  ⟨22, 0x538163146244538452006306531632146316530063116300522532015386320162965200523062965214629, 1, 0x4851d2095, 0x1000, (.X 122 0x834021134100910024f10100f1000113401113c134f44101134045334100f4404533c134f4c100f4c00133403c84c13484c118214140508124f34120f3411431012840c14040c11441810c41810841814061011061c13c84412484414d12011902415494011494011830811030811062810052400090c01412410c124101110000610000f2400152400092000093400091c000f0c00110c00060c00040c000d0c00030400030800094000100c000a4000051000040800050c000b0c00080c00040c000a4030062800064000061c00142c300e50000e34000f34001110000c0c00091c000f4400114c001318000628000614000e14000f24001124000624001524000640000a40001540000940000e50000550000f20001120001320000920000c48001110000610000a10000510001010000f34000e34000934000834000c0c00050c000b0c00080c00040c00050400090400061c000a1c00091c00081c0006080005080004080003080001000 7 6 18 (.L 27 0x91001052410052400051002471411071411051c10051c00000040150805500810100800834010100c04090c10c44012501010090c00101000c42414091010091001062410c62410062402471810061c0 4 9) (.L 35 0x934035124101124000934044324134324100d0c02480c13480c10110c044f0c124f0c120f0c100f0c00080c03c90c12090c10090c02500c10100c00c240101008041508101508000000540a0c100a0c00c728100a1c00051c00031c02861c11461c10c61c10061c0 13 9)), by decide +kernel⟩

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
def Gc1m4_0_0 : List ℕ := [92401154773776]

private theorem c1m4_0_0_0_3 : Ce 6 0 2 4 281474961003570 Gc1m4_0_0 0 1 :=
  ⟨19, 0x531542004351529153104225321542105290423543143200438532014381421153004210530, 0, 0x38308e040, 0x0, (.X 94 0x24100124500100d24024b34101110010744100e10010838100128138f28110544110600110200101214014948100d18144928114928100834000d18000034000024000008000218000014000200300214000510000744001114000824000a24000944000914000904001224000a38000e48300c38000830000838000d1c000d1800083400003400110c000d2c00092c000c2c000f28001228000834000034000824001224000a2400081c000d1c00091c000a44000944000744000a0c00110c000830000f30000008000308000018000d18000218000014000a14000914000714001114000214000940000838000f38000a38000338000c38000d2c000c2c000004000a040009040008100000100007100002100006100005100 9 13 22 (.L 7 0x81c02091c10082400091c020d2411cd24100d240 7 8) (.L 34 0x33803910c138444100338044a0c138a0c100e10000a44000510044428144a10114a10138a10100a14015228101228000a0c000a1000c22811022810ca08100a08008628100a08000a18000a10008028118028110028100028028900100024000d24100d240 14 3)), by decide +kernel⟩

private theorem c1m4_0_0_0_1 : Ce 7 2 3 5 281474962056515 Gc1m4_0_0 0 1 :=
  ⟨24, 0x54506340641164126412640163405482548654126390532643165316430543025310533063965301531164005310640, 0, 0x443091040, 0x0, (.X 117 0x1840010091810c24411c24410011410831c100010000110130d14100d1410c42411c424100910144030134c00140c00124614100630000d30018a30134a30100c40000c38000240000600000c0000020000112400022400120830120030094800090000091000061400063800062400061000055000065400135030135430132c000e2c00052400090c00091c000d28000710000404000614000638000624000620000628000c40000c20000654000c38000e2c000c00000920000c28000b28000610000310000810001718000614000550001334000534001130001630001108000654001140000c40000240000c3800112400052400022400050c00140c00020c00090c00132c000d2c000e2c000948001100000c00000200001000000900000620000c20000f20000e2000092000051c00091c00031c000d28000c28000b280006100009100003100000100008100007100006040005040000040004040 0 6 34 (.X 34 0x4421c11c32410090c04420c12420c10140c05050c12450c12451c10021c00831c10031c00031c20050c00051c00020c00c21411c21410c5081005080450141090141005300005080005400300141080141400141146401006400005000400181146001006000 5 17 27 (.L 12 0x90c02510c10112402474410c74410113000110c00111c03054410c54411c5441011140 3 9) (.L 7 0x140c00d15010115000110c05054410c5441011140 3 20)) (.L 9 0xe20020638100638000620038c18120c181006300300181006000 8 14)), by decide +kernel⟩

private theorem c1m4_0_0_0_2 : Ce 7 1 3 5 281474962056515 Gc1m4_0_0 0 2 :=
  ⟨21, 0x64115486530254864302639163964312641064054306541653105320634053305452531264015311640, 0, 0x443091040, 0x0, (.X 100 0x1410010013813c54013854010051c000e1c01481c13881c114200128200100b1c10833c101214120f38130f3811500812900814c24010091c000b1c000b0000024c00020000022c300200300240001140000040001240000114000538000548000540000524001414000e30000c50300d30000d24000b1c00001c000a1c00091c000f20000e2000081c000f40000e40000540000528000524000520000d24000d2000002800102800011400141400053c000138000538000f3800054800024400024c000100000200000b00001200001300000240000f40000e40001240001140001340000040000f34000228000528001228001128000028001028000d24000a2400020c000f0c000f20000e20000d20000f30000e30000d30000b1c000a1c00091c00081c0007180005100 15 2 10 (.L 20 0xe44044238100238009338100e4c04c038100e44000e0004503814d038101038100e40038c40101030030f40100238000f40038f0814023c10023c0 17 14) (.X 8 0x38500100500014e00100e00000238100238038f0810023c0 10 5 11 (.L 10 0xe1c03801c10001c00051c10051c01c914100524024a1411ca141005280 7 14) (.L 9 0xe1c03801c10001c00051c10051c00002801ca141005281005280 7 14))), by decide +kernel⟩

private theorem c1m4_0_0_0_0 : Ce 8 5 4 6 281474963109460 Gc1m4_0_0 0 2 :=
  ⟨26, 0x36582749265517493750075176406540765176410744075006421541165827447540064306553749754137512641275016411750, 0, 0x503094040, 0x0, (.X 148 0x28f1810063c018d3c13404c10130000014c12901813d01810162013962010092013892010981810015813815816022810013800403810094c161324100634000834001634019034121034159034140658124e34100e3411835c11980c10836013524c12851813c51813166010132016084c101134000838000038000e34000b08000008000a2400150030153830150830095400090000093800090800124c00132400182000084c000844000824000858000850000614000450300510000544001234001134000934000034000e3400064000102800105800103c001034001220001820000844000840000858000850000c2400182400082400054400054000184c00084c00130400122400060c000614000660000c6000036000122000182000124c00184c00084c00065c00035c00185c001264001244000544000640000540000528000b28001028000c24001224001824001324000a24000658000c5800185800085800175800105800130400160400095400053c00103c000a3c000850001300000b00000900000100000938000038001234001134001034000f34000e34000c08000308000b08000a0800090800000800081c0006100005100 13 9 13 (.X 9 0x34e20100838038d2010083402133410133402093414c9341009340 0 22 27 (.X 26 0x2821810060802826011980811985c16025c10172405d824124c60100c60060230128230100c0800180800170803160816160815d608101608028b58108b58100b5800160802c0581080581016000 2 10 15 (.L 14 0x182806172810172805d628101828000a5806062815c628158628100628018228160228100a58000a080 10 24) (.L 17 0x175805ca58101728000a5805d828159828158c28100c2800182803092816092815c928100a24030228124228158228100a080 22 23)) (.L 8 0x16340340581000340588001348001008000216001016000 13 22)) (.L 9 0x844045220101220000844048d20144d201008340209341009340 17 8)), by decide +kernel⟩

private theorem c1m4_0_0_f0 : Ce 6 1 2 4 281474961003570 Gc1m4_0_0 1 0 :=
  ⟨19, 0x524053015315321542104350529053104210422543114381530532015291421042343205420, 1, 0x38318e291, 0x1000, (.X 91 0x864410851811912411512413094410070000011c12443011850011c500100910000908010e24108e2411800811020010092000094400110800064400064430061400111400051c000500000100000808000c08000508000a08000308000200000b0800102c300f4000083c000438000e08000400000300000920000808000918000914000904000944000938000f38000c08000408000e08000204000b0800020000010000092000083c000948000f40000944000644000614001114000c28000f10000c10001010000938000f3800043800040c000d08000c08000b08000508000a0800040800030800061c00051c0009040008040005040002040007040006000005000004000003000002000001000 17 12 33 (.X 16 0x60001031810831810031810060c000000408524100914014224100908025108101128001108028c44108c44100c440 2 6 17 (.L 7 0x9100246101009180006100242181102181006080 4 9) (.L 9 0x70000041c10041c00040001c6101006101006100102181006080 0 7)) (.L 11 0x804020204100808000204020908104908100908025108101108008c44100c440 1 8)), by decide +kernel⟩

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
def Gc1m4_1_1m4 : List ℕ := [92383991681824, 167167962173697]

private theorem c1m4_1_1m4_0_3 : Ce 9 128 2 5 280959380383026 Gc1m4_1_1m4 0 1 :=
  ⟨18, 0x753563201538163046314624653153206520053845201651632116311629165006290650, 0, 0x2c308b040, 0x0, (.X 98 0x810020f10100f1001053c10053c03ca14100528014d28100a34028734100d1c034b1c100b1c01cc2c12c32410c94010011810c23810032400c22410cc40100110108418104418100210008310104310108e20125038128b34120b3412ca1c120a1c100c2c02ca30128730100110000c0c000124000324000510000e20000c1c00091c00053400103c001038000b38000b34000a1c00060400020000010000020c000c0c00010c00050c00012c00032c000c4000034000023c00103c000b44000c28000128000b28000f28000224000124000024000324001024000238000b38001038000938000620000020000b20000f20000a20000e20000134000534000b34000a34000834000c1c00011c000b1c000a1c00091c00081c0006100001100005100003100 4 2 15 (.L 17 0x6040042181002180080181086001006000188001006200000200184201004201002040008100184081044081202101002100 1 6) (.X 1 0x2100 4 15 18 (.L 3 0x23c00843c100f100 15 2) (.X 12 0x20e2410013800093800433812433810033803900c10034000c440101010040f10100f100 8 0 30 (.L 19 0x124004b2412402c10012400002c024b0410012c10012c004e2c124e2c100b3803892c100b2402c82410002c00092002c8001240201000200 9 1) (.L 23 0xd1c03481c10083400081c03412011c120100134020a04134a0410011c028b04120b0411cb0410012c00012802c8041288041001200049201009200040201240201000200 7 13)))), by decide +kernel⟩

private theorem c1m4_1_1m4_0_1 : Ce 10 258 3 6 281032412657219 Gc1m4_1_1m4 0 1 :=
  ⟨22, 0x633273916452740174017340631864506485645643026485630763076415734743087341739176007390760, 0, 0x38308e040, 0x0, (.X 137 0xb3002c83012041c12051c11051c10083000071400071003072011481c11081c10093000081c03072412091c10091c02461c11461c130e2c10021c01d40811c32011480c130e3415024010c24010c41410080c00c22015024410c24410913410c42010442010881010081010071801cb1813c92c11cb24134b2410025000835014c35014452010c61411061412c91813073813c10c13c82410082413082412c92010080c00080400083c00081000031800061000092000093c000918000900000714000730001014000b24000b20000220000920000b1c00091c00141c00024400084400074400020c00140c00080c00070c001404000804000704000304000b3c00093c00083c00033c00153c00013c000b38000738000b18000918000318000200000900000800001100000100000f0000144c00084c00034c00014c000f4c000b34000934000734001134000e34000034000240001140000814000714001244301214001114000314000614001014000b30000830000730000f30000e30000d30000b280009100008100007100003100001100006100005100 4 0 29 (.L 24 0x74404421c10074404411c11c10811c20410021c01c40811c21010070401c8041002040008040011040080041200041440041002440001000002100044001080101011000000100 17 7) (.X 7 0xf0003c1001009000001000244001044001000100 13 9 34 (.X 2 0x3c9341009340 15 17 18 (.L 20 0x24400874410074401c14410070400110401cd04144d0410021c01cd08100234000134008034104034100034000f34100f34004f4413513c10113c0 17 2) (.X 29 0x4115010131405114c10d14c11514c10114c04c14414110410144400110400031405034410434414c34414110c11510c10033c004f4410d13c10110c00113c00c84413c84414c844100844020f44104f4414113c10113c0 16 17 13 (.L 19 0x134004014c104f4c100f4c04d03c100140000f4000134000434013c34014c34010034000c54014c54010101400514013d1401151401011400 16 19) (.L 14 0x34000d34010134004c14010034000014000d44010544014d44010144005114010d1401001400011400 16 3))) (.L 14 0xf30030b3c100b3c000f3002cd3c130d3c100f3403c034100034000d3003c9341009341309341009340 12 15))), by decide +kernel⟩

private theorem c1m4_1_1m4_0_2 : Ce 10 257 3 6 281032412657219 Gc1m4_1_1m4 0 2 :=
  ⟨17, 0x74318645274176305734743026485741643056307641274016482739276017391760, 0, 0x38308e040, 0x0, (.X 94 0x92002072410091c02461c10071801cc1810091c01cc2410021801830810cd2c10c21410cd3010033400c23410cc2c138304108510100c28030b2812062413062411062411881c11081c100930000c18024830118830128830120730134b14130b14100e04000510001038000334000d04000330000c04000b28000b14000940000d1c000c1c000918000614000920000334000330000830000d3000032c000d2c000c2c000340000940000308000d0800033800103800081c000d1c000c1c000f18000318000918000818000718000304000904000804000d04000c04000e04000704000604000828000b28000200000100000d14000c14000b14000214000614000a140000140009100008100007100006100000100005100 5 1 5 (.X 6 0x10534100d1403431410031400c1141001140 4 2 25 (.L 22 0x6040042181080181086001006000002040001000001181086041006041006040085181045181006140142181006000184001002180000100184081002101002100 1 6) (.L 25 0x91002471010091000071002411011c11010070401c604110604100904024804118804110804100804000604020404118404100110004d10104010100d100000100342101002101002100 4 9)) (.L 32 0x110004010100010010500100110000014010504100114100114014a04100128028c04100c04004e30100c38030b38100b3803832c100c3803833010033000032c03050c12c50c10012800010000031402850410050411050410c1141001140 4 1)), by decide +kernel⟩

private theorem c1m4_1_1m4_0_0 : Ce 11 517 4 7 281105444931412 Gc1m4_1_1m4 0 2 :=
  ⟨31, 0x8741975568493758a7580851a740974068511758674028447540185068443849854138512741074398442755854087518740285038502849287018491870, 0, 0x443091040, 0x0, (.X 232 0x20a1c118a1c15081c11881c14881c12881c10081c00072802061c12861c10071801941c11d62810162801d618128658100658019458101458051258158f5010035405420c15063c10c21011c31815831815060c13c22010c22010063c00060c03c21810c218124b2810404413c54c10c54c13054c13c21410c21413021410023000833010862010462013c62010c620108554120b0412412c101648049c58104a1813ca1810ca1814c62810141c01d05012881414d01814501811841410023c00833c13033c10074001d24014c75815475814875814475811475810502013d02010d02012d02012902014c84014484014ce3c14dc38101c4804877014dc1c11881012125011d25015525014144814de7010082c00012c000b28000b4000192c00182c000d64300e34000140000f40000340000a40001514001114000510001e4c00011800063c00060c00176020065c000744000714000710000f38001638001440001240000628000640000444300414300810001e70001e4c001c4c00142000022000132000141c001c1c00131c00081c00140400080400070400141800021800131800081800011800143c00083c00013c00063c001c58001358000758000158000f5800140c00020c00080c00070c00010c00060c000f0c00160c000774000100000600001454001354000754001654000054001c38001338000f38001638001448000848001b48000748000148001648001548000230000130000f30000330000844000744000644001644000044001544001a2c00192c00012c00182c00065c000828000728000128000628000f28001628000328000c28000b28001728000214001314000814000714000614001614001514001114001440001340000840000140000640000f40000340001240001140000a40000f34000e34000124000c24000b24000a240002100008100007100006100005100 5 15 6 (.L 68 0x165405945410165405815410015805920415520410014800145404950415015410015400405410005405470010070001d10015510010074401c64410064410064401814410140400011800011c15070411870415470414870414470410070400014401c50414450414480415031c10431c11831c10070c01c50c11c40c10071001c61010c61010061000071404451811051811c61410461410c61410080400432011c80c10080c00031000011400061402050c11050c104314118314100314004f14118f1410cf14100f140 21 22) (.X 47 0x28b4c10132c04d52c12ca54100c28054528130528100130000a1403050412811410011400152c00152804d50411550412c15412815410015800015405910415510410014405450414450414c53010135804c55812855810435410080c00035404c50c12050c15450c10083c000114001614000314000c1404c53c12053c104f14158f1410cf14130f14100f140 10 19 8 (.L 10 0xc2403132410132402414c101304001330004a4c130a4c124a4c1013280 9 12) (.L 17 0x80c02130c101320020f4c10cf4c10133c00135800130c03c14c15814c10c14c101304004a4c13ca4c158a4c10ca4c1013280 3 8))), by decide +kernel⟩

private theorem c1m4_1_1m4_1_3 : Ce 9 1 2 5 280959380383026 Gc1m4_1_1m4 1 8 :=
  ⟨19, 0x7535732015387521462475381629452065214629653153208535632146318624832176247321, 0, 0x443091040, 0x0, (.X 121 0x28c1c114c1c130a1c120a1c114a1c110a1c100b1001052c100a1c000c1c00052c02851c13051c12c71410071401c11412c11410403c10071401c41413410c11c92810452810082c000b10020e2c110e2c10071001c910128530104c1410cc1410091c01c82412442011442012881013881011c810118810100114004014100e20000e10020738110738114a3c138b1c12072c11872c100c1400011400050c000e44000f18000910000510000e2c000a48000a3c00081000072c000814000510000a24000a48000a30000e44000d44001244000a3c00003c00123c00023c000a04000d04000004000c04001104000a20000920001220000a1c000e1c000c1c00111c000f1c00101c00011c00081c000218000f18000818000718000a14000014000c14000214000f14000114000814000e2c00012c00082c00072c00062c000d0c000c0c00020c00010c00080c00070c00050c000b0c000a100009100008100007100006100005100003100 3 7 24 (.L 26 0xb0c02c60c10062c02c41810c418100b0c01880c12c80c10061000080c01031812060c10060c00c21810021801830810020c00850c12050c10050c00031002070c11870c11470c11070c10070c0 3 11) (.X 4 0xd1c03431c11870c10070c0 17 10 16 (.L 20 0x70c01cf0c100f1c01c53c10c53c100f14000f0c01413c10c13c11411c10c11c10011c01ca04100f0403d104100a0400512813ca44104a44100a440 3 7) (.L 27 0x60c00c218100218018f0810023c00020c00060c00833c108f0c118f0c100f0c00cd3c100d3c000f0c03473c10c73c100d3c000f1c03513c11d13c10113c03d24410124400113c048a4413ca44100a440 3 6))), by decide +kernel⟩

private theorem c1m4_1_1m4_1_1 : Ce 10 257 2 5 281028099859762 Gc1m4_1_1m4 1 8 :=
  ⟨17, 0x75351538853553206531463175214629652163217520452065208624832176247321, 0, 0x443091040, 0x0, (.X 96 0xc14030b14100b14014d2c13411c10003403410010472010011c00401c11401c10402810001400041411810c100b3403492c100934034c2412891c100110100a38120a38130d14138d14124b3011cb30138c2c134c2c12882410c92010492010060c00061000011000032400090400031c00011c000510000b24000b1c000840000534000510000c2c000c0c000b0c00060c000c24000b24000a24000324000a08000308000604000304000904000a00000100000c38000b38000a38000238000a20000320000920000220000120000e20000c14000314000e14000c40000a40000840000c34000b34000a34000f34000334000134000e34000534000c1c000b1c000a1c00031c00091c00021c00011c00001c00081c0006100001100005100 8 3 26 (.L 18 0x33800c238100238038a08100a08000338008328138a0c100a0c02900c10030800034002880c10880c13880c14080c1083201003200 14 3) (.X 14 0x38a1c100a0c000a1c00c12811c128100a0402880410012000462010062002880c1183201043201003200 7 14 6 (.L 23 0x31c00cd1c11c23410031c00023401cd0c10833410033400ca3411ca34100a34028034100034034e00100234034e08100238000038000d1c008738100738134e1c100e1c0 7 3) (.L 31 0xe14014b38100b38000e1402c338114338100b0c02cd0c138d0c100314038c0c114c0c134c0c100c0c000334030e0c134e0c11473810051c00c730138c1c114c1c10033800c238100338000238000c1c00c738108738130e1c100e1c0 5 14))), by decide +kernel⟩

private theorem c1m4_1_1m4_1_2 : Ce 10 129 2 5 281028099859762 Gc1m4_1_1m4 1 9 :=
  ⟨24, 0x632015387535463185204629762446247520652065311629452053208629953563216521752185219624932186248321, 0, 0x443091040, 0x0, (.X 159 0x1cc28118c2815062811c628134628130628100a18000a30018728130728100a1c01d428128b30100c2c028b1c13072c100a5000072c028b5011d42c12811c15070414402410402414401010401010471812504410070400401c12c01c12921810521810002c000f2c100a48028d4810142c028d50120d50118d5012cd5014943410113c100d2c03502c10474810110004c14410014410834c13541c101034034a4011c510140b28120a2c134a2c125740124e4410cc1c104c1c11873011c61410130c001044000f4c200f3800102c00081000051000070c001204000f2c000e44000e2c000a18000a2c000a10000510200614000610001234000730000704000a50000a2000092000142000141c000a4000094000095c00105c001448000748000938000f38001344001044000f44000e44000a58000a0c00140c00130c00070c00110c000a18000918001418000718001218000a34001434001534000834000734001234000334000634000714000614000908000808000708000308000a30000730000330000630000a04001404001304000704001204001104000304000604000c04000900000700000100000a2c00082c00102c000f2c000e2c00032c000d2c000c2c000a100009100008100007100006100005100002100000100 4 3 26 (.X 16 0x2444410131804c11810060400111002440411840414411010130804c30810030800011002040c10840c1043101003100 4 9 19 (.L 22 0x30800c80810080802090810090800080c00832412090c10090c00d32410932410094c00090c04c12410c12410090404c6241046241009180204241184241009100 2 3) (.L 22 0x30800c80810080802090810090800080c00832412090c10090c00d32410932410094c04c12410090c00090404d12410d1241051241009440444241044241009100 2 3)) (.L 44 0x32c02c80c10032c020d0c12cd0c10082c00d42012d42010142000033405032013480c10080c00c22010080802030810030803470c10870c10140c00070c050a0c120a0c11ca0c134a0c100a0c02840c15012811c12810c128100a04028404100a1002871010c71010471012860410060400071001840411c1101001100043101003100 11 3)), by decide +kernel⟩

private theorem c1m4_1_1m4_1_0 : Ce 11 641 2 5 281096819336498 Gc1m4_1_1m4 1 9 :=
  ⟨26, 0x75351538752073216520162976248520452063204624653146314629532075216521862985219535632195219624932186248321, 0, 0x443091040, 0x0, (.X 191 0x3892c11492c13492c11542c12542c100b50000b2405052c12452c100b14014d2c12d15011544410144402d114150544100544000b34014d4412d134101134034e44100e44044f3810131801804c14413413450412c11414411412104c10402014c02010c21010401c14c01c10452410011400131400561414d614114a10121054114a1c118b44138b4412cc24104c2410071810004c00014c15814c12154c10134004174c10015800405810453012ce34118e34124e3414c148100e3c038b3c12d13c138d14100b30014c3812ce30138d3014155c12455010541414d41410d41411492810011400141400131400050c00013000120c000534000d30001748201754001548000e34000e30000e1400052400053400053000113c00061c00041c000a10000a1c000b10000b3c000b1c00105c00135400115400105400091c000b04000004000b5000015000014c00144c000b18000b38001938000638000a14000114001414001314000e14000b44000144001444000644000e44000b24000a10200a1c200a24000124001424000e24000524000b6000134000135c00105c001354001154001054001754000058000558000020000620000920001020001520000148001348001548000b34000134000634000e34000534000934000b0c00010c00140c00130c000e0c00050c00110c00120c000d0c000b10000a10000610000510000b3c00113c00103c000130000e30000530000930000d30000b1c00001c000a1c00061c00051c00091c00081c00041c0006080005080003080004080 7 19 18 (.X 23 0x31c02060c11c60c10060c01840c10031001870c11070c10094804812410012402470412070410d31810131800011c00031c01874c12074c10531c15531c10d31c10131c0 7 8 19 (.L 13 0x120c04880c10084800080c04812010c12010012000492014892010092002472010c72010081c0 3 18) (.L 17 0x14800484810084804832010012000080c00532014932010d32014952010132000152000472014c72015472010080c00081c0 18 1)) (.L 65 0x110c04460c10110c018e0c144e0c14453810c538100e14044518138614144614100644014d18144d1810cd18100634000e0c03431813860c10061400060c01421810c218100608018b08100b0802c408118408100b1002c51010851010051001431010050c000d0c00832c118b0c138b0c114b0c134b0c110b0c100b0c00031002c70c11070c11412c13412c10c12c100b0402c704100b1c01871411071412c51c10451c10c51c10051c00031c01411c10c11c10011c00531c11531c10d31c10131c0 3 17)), by decide +kernel⟩

private theorem c1m4_1_1m4_f0 : Ce 9 129 2 5 280959380383026 Gc1m4_1_1m4 2 0 :=
  ⟨56, 0x13214535432006518535865116317521465146297630152165200631532186248538052316297631752005218520762406294624132086308321632173210650653085210320052245380520653116510624532003211520452075356320165006304631053865211630832073201538, 2, 0x2e520b7d84686d1819, 0x10008701, (.X 868 0x632810232808eb28143100100aac0291ac1bd1ac1031000c5a00101a00000e6810c9301049301011ac0acb4410112c04462c100e68000b1806863812ce181398c819602417e02411d66c1260981765b01565b0172ad01a2ad0182ad01710281b5028171a101b5a101b196c11196c14849413c4941a25101825101b8ed4100d00035e001704281b442814472411872410090811259813a1b01021b01021881944581731401ab1401a314018314017f1401b714019b14010073c16d630138860100e1804ae1813ae1815ae1819610817e10819ab781904c013b01016d6481656481296481ca0b4181aa419630418a30417e30419a304128e78114e78100c240240301ac030178030104030102b84100904135f94189f94109f94105f9414257c11257c1cab80192b8013eb801960ac17e0ac19a0ac1396c016705812b05818031c10031c14470c11870c1290d0102fac0cab2c1bcbac13ab20102b201b232c18a32c14c050178050129aa8100eb8000ab80511b81391b81291b8158444190440128440102a0800a6a81d2a981260a01ae0a017a0a01428801aa8801d28801a688018688011288010a880196b241cab241b2b24162b241909ac13c9ac11c9ac1009ac1963ac16d6cc102410048a90164a90110a9018090c1ac90c1c85481905481605481907141828701b1a64129a64111a64195fa81c941419141416141411c93810c93811de2c10de2c14ae6812ae681c2e6815ae681a1ab8181ab816d6501416501c16501116501c94581454581914581825c417e5c414b32815b3281494cc1594cc101e0004ce00178e0012475016075010c75010875014941c13941c13141c11541c15941c10141c1706441b86441b46441511181491181391181291181251181cd11811d11811511815911811111810d1181011181484b81284b81c04b81584b8172e101a2e10182e1017ee101b6e1019ae1019618c1063841c8b381b0b38184b38160b38120b381acb38178b38150e2c148e2c144e2c1d0e2c128e2c124e2c11ce2c114e2c158e2c10ce2c100e2c195e241b1e24185e241a1e24181e2417de24199e2413c97811c97810c97810097819668410a198144668171a181b5a18149a94175a9416da9413da94165a94111a94155a941b25681a256818256817e56819a56818e67c18667c12667c1ae67c17a67c10a67c10667c1426a01aa6a01d26a01a66a016a6a01c66a01ba6a01126a019e6a0100e84000b84002124002178002108002104002598001198001c98000e98002398003498001a98002298000b98002198000998000698002e98002898002098001f98002b98000498001e98000298002604001098001ca80010a8002ad0002a18002aa0002a80002a98001cc4002ac40031a000318000317c0031b4003198002584002c8400228400217c00219800258c0023b000238800238400237c0025b8001cb80010b80035b8002ea0002e80002e7c002eb40031a8301ac4001aa0001a80001a7c001ab40025ac0023842023ac002cac0022ac0021ac0028ac0020ac001fac002578002c78002178002878002078001f78001e04001c18002a180006b80006b400111c000718000780001358002558000e58000b5800143800143000142c0014280014c00014cc002568001168001c68002a68001a18001ab8001a1000232c002c2c00222c000b84000b60000b20000bac000b780011240011180011b800110c0011980011040029a00029800029ac0029980010c400141800141400141c00111c00295c002c5c00315c00230400140c001408001400001458002b7800161000070c00090000144c0014480014c80012c8001444001244002544001370001d7000117000136c00126c001d6c00326c001c6c001440002540001140001c400025a8001ca8001ba80010a800149000129000329000143c00123c00243c00143800133800123800323800113800103800258c0025340024340012d0001cd00010d0002ad0000ed0000ddc000ed40025b00032b0001cb0000eb00023b00029b0001268002568001d68001168001c68001b68002a68000f68002968001264001d64001c64001b64002a64002464001a64002588003288001c88002388000d88002c88001430001230001b30001030000f30000e3000142c00122c00322c00112c000e2c00232c00342c002c2c00222c002584001c84000e84002384000d84002c84002284000b84001428001228001128001028002428000e28003428001928000b28001424002524003224001124002424000f24000e24000d24003724003524002c24000b24002124000a240012c0001bc00024c0000fc0000ec00034c0001ac00019c0000ac00011bc000bbc001260003260000e60002c60002260000b600009600029d80014cc0012cc0011cc001bcc0010cc000ecc000acc0025c4001cc40010c4002ac4002cc4001ac4001d20003220000e20002c20000b2000212000182000141c00121c00321c00111c00241c000f1c000e1c000d1c000c1c000b1c000a1c00091c00181c001418001218001118001c18002a18000e18001a18000a180009180033180007180012b80025b80011b8001cb80010b80029b80035b8001ab80030b80006b80013a00025a0001ca00010a0002aa0000ea00034a00029a0002ca0001aa00022a0000ba00021a00009a00031a0002ea000135c001d5c001b5c00295c002c5c00195c00095c00315c001414001214003214001114002414000f14000e14000b14000a14000914003014001814000714000614002580001c80001080002a80000e80002380003480002980001a80000b80002180000980003180000680002e8000288000257c00117c001c7c00107c002a7c00237c000d7c00347c002c7c001a7c00227c00217c00097c00317c002e7c00287c00207c001458001358001258003258001158001b58001058002458000f58000e58001a58001958000c58000b58000a58003058003358000658002e580005580025ac0032ac0024ac000fac000eac0023ac0029ac002cac0022ac000bac0021ac0009ac0018ac0008ac0007ac0028ac0020ac001fac0011b4001cb4001bb40010b4001ab40019b40031b40006b4002eb40020b4001410001210002510001110001c10001b10001010000f10000e10002910001a10001910000c10000a10003058203010002f10000610002e10002810000510002010001f10001610002d10001c9c002a9c00289c00110c00240c000f0c000e0c000c0c000b0c000a0c00031c30090c00080c00070c00060c00050c002b0c002578000f78000e78000d78002c78000b78002178000978000778002878002078001f78002b78000378002508002408002108000a08000908000708002808002008001f08002598001c98002a98000e98002998002298002198002898002098001f98002798002504001104002404002304002204002104000a04000904000704002004001f04001e04000204001454001354001254001d54001c54001b54001a54001954001854001754000554001654001400001300001200001100001000000f00000e00000d00000c00000b00000a000009000008000007000006000005000004000003000002000001000 3 40 11 (.X 4 0x3c3a011c3a017280c10280c0 40 18 23 (.X 19 0x8a14813129819603c1a203c100f80000f9809683c18283c19a83c101284000fa009684818a84818684817e84819a84813d2a01312a01012a00 4 40 21 (.L 111 0x498010f9819963c100f5800049803e658111698100f9800169803c79815879810079809821c19961c10075805921c10121c00070804a81c10a81c1007a00a201c10a01c19a01c10078001d68010205800169803e85818285819a85811d43c10143c03e85011d4a01014a0002858051ba0159ba0101ba0000000401980067080103080081ec01030780c0478112e781789b81ba52410252402439410250c095a0c101a0c06860c10060c0243b8196e0c16ae0c11ae0c102e780c0a781b8a78100a78078328102e0c0b910c10110c000a0c09440c14440c16840c12840c11840c1b840c10040c00c0101004000944241b84241009101268b817a8b817a8281019800030800644801c0480180f1010cf10178f10100f101014a0001ba0000aa0002ea0002858000f100009100004780504a016c4a01284a01b84a01584a013e81012681018281017a8101028100 38 4) (.X 29 0x484841c048418a1c01484881c04881021c008a6c01866c0182840182640181f401404981c049815849814047c15847c102210002110001f100004980404a01c04a01584a018a81018681018281017e81019a8101028100 38 5 12 (.L 363 0xbb402d1b41011b4000bb4044ab412cab4100b2802c6281b4628100a1802ad181473b411b3b41033b40cd4b4100ab40299b41cd0441b54281b452812aa501005b402b0141b70141446b41b5418119a501030b40ab05016b05012b0501154c01b54c01014c00c26501011400010cc0011bc0010ac002fac0404ac1bc4ac1010ac002b100400ac1100ac1c26141030980c2098102b000140281aca0012aa001010cc0cea40102a28002acc0299a81cd9a81c04b41144b4199c14115470152d701b4e70101470001c38050470138470114470101c10071910101c14071514100aac0299ac101ac00c20681c1bb41cdbb4101bc0001bcc001bb40c206c1ce06c1b606c1014b4000eb4000bb40005b4002d100532b413b2b412f2b41172b41132b41032100032b40b59c8100554016054103264001c640019280019cc0019ac0019b4001910001b800020540ca06417206412a0641ce0641ae0641b606411206416d9801559801010a8002a64002ac00019800420a81660a81c20a81020a8166a801014b40aa05016a05011a0501b605019a0501a94801694801294801cd480119480199480102a80001a800006800b6038150e80170e80140e801a8e80168e80128e801c0e801cce80118e80114e80110e80100e80101480000e80003080000580002000003210002b100504801384801c04801144801004801ca0101ae0101010ac0ae0401010800030800020100424801c248011248010248008199010246409036410190c06600c1394a81014a81ade001014781014780c89501789501c89141014240009140528241168241009a00247a01014800005800020000a201c15078019078011478010078010200c080e0c100e0c07283814283811283810e838100780080b1c101c38038c70100c1c100c40100c10101c30000c1c07283014283011e830112830131b70101c54072854101c6c00198007286c10000056d37015537010137007284c11c330100c0c06560c13160c13161c1013a0000ca000285400075800160c04d6a016d6a01316a01556a011e85810e858101030039440131440101440100b1c01e82c17281411281412431412435013940c13140c11540c15940c10140c0013a0001ba0000ea0000ba00007a000281400280c00285407285014285011285010e85014d4a016d4a01394a01314a012d4a011d4a01154a010d4a01554a01014a00a26501154981014700706501a86501686501394181394681aa6cc1425cc1aa5cc1025cc0cd69412d64410331805161813961812d6181cd61810255800115800065800285800339809665814665811a6581a26581516981cd6981684501184501a04501984501394101154101014101014400014a80014680014180014100016980426501aa65016a65011a6501126501594981014980507981014a80505a81aa6141126141426001aa6001126001005980026000426381aa63816a638112638150e98114e98100e98100e9800079803859811c5981005981005980 45 11) (.X 111 0xcab581cab48101c7800c970178970172a041049a8172a24172a281294a81014700014a80726501aa6501a26501826501a261c18261c1a262810147c00247c000a7c00077c05167c19167c12967c11d67c10149400252800251c05169412969411d69417e558102a240966241aa62417e62419099811c998101c2409682417282417e82411c9a010253c09663c1012ac0ae04819664817e6481828c019684817e848148c8013cc80102a040966041726041aa60417e6041009a0048ca0124ca01009980026040a2630182630124c98104c98101480001280000c800016ac0516801496801316801c16801ae0581014a00012a0000ca0000aa00030a00516a01496a01316a01296a01c16a0102558002858002058001f58000c980966581a265818265817e658131698101298000f9800169805059814859814459819059813c59812859811c5981585981005980 30 20 13 (.L 53 0xb9802d49810142c02c65019865010141805261812c51811a61411859811809811a600100698018e98100e98100600018b00198b00100b0000061405052c10052c118b14198b14100b1402e614100b9805119813919812d198115198101198101198045498100e98002600044598138598100598100598099e14102600098900199424101424101424001498001e98025e50199e501154781994781014780 38 11) (.L 517 0x2c00000eb0100eb0002c000386b01006b0102c180b00181006000b0b00118b00100b0002e100102100002c841868b01b11381191381b14a01380441191001022441a225014548814540018835010035010140c00e25010225010220c00220000ec88102c881014b0002c0c050ab0138ab0188ab012cab0184ab01a0ab010cab0102c280b25281011b00291941b2544100ed40035b80d49b81009b80ba9241029240a572410095c02405c10170005f100103100002cc41a2150102544094144189f44105f44106244144a7c144a8812e2281a222817e22815258812a588102588094a881509b01449b01289b010c9b0101700002c5c10148800118800222800220c002204051c88145c88129c8810dc88105c88151f70145f70129f7014617012a170101c88001c8408ac70186c7017ec70101c7c071d7c10095c001d7c001cb0002c5c07ec74171db015ddb0101db0002c000748b01008b0102924026ca4102c0c0755b01715b015d5b010d5b0100354002c540558b0175bb015dbb0155bb01759b015d9b01559b01011b00029b0002cc4002c18075ab0145ab0171ab01a5ab01c5ab0119ab0155ab0101bb0002c68002c64002c240532b016f2b016b2b01672b012b2b01272b01014c800326c0032b00032680032640032280032240525c816e5c81b25c816a5c81665c812a5c81265c8102c600018540b25601565601029b00025c8002560001d20002c200008000c88941608941765201b252010252018a10410252000250000210402619412219410619410219415258412a584126584122584106584102584095484145484194a0410252809422818422817c22812a4081954241524241ca42412a42412a404125f90109f90105f9017e29019478410149409425018425017c250102504001f0409520417d20419078810251c094d1c188d1c184d1c100d84003734300fdc0025340dcd3c194f3413493c1dc93c15520c100fdc03d6dc100f3400375803d6341dcd58102508001f0809520817d208100d58035258100d1c001408002408000a08001104002404000a04001258001234001208001204002524000f24000c48300c2400097c03494810c94810894810494819522413d22413122417d22410123400122400120c00120800120403404812404810c048108048104048101200001e48101278078b4810122c02e14817e54810247c035f1c189f1c19077c100f34000d5803e43415a43410123403644810129000243404a290136290101188002488000d1c04478819078813621c10221c01d88810128804b2881932881012c8003288049fc8189fc8125fc810226000327c002520089f601c987c10000440187c07e860101284084a48101228049f28189f2810327c00117c000a7c00187c089f501c947c14547c19147c12947c16147c14b0881022c004b08418a1c0144a04144a8410212808422810422810120804940812940810148400140808665010a65017264418664412664410664414a62817262818662812662810a62810662814962812a45810243c00245800240804a69013e69012669015a69010a690106690101198002498000a9804479819079812879811872c10120404870419070412870414473811873814b09013f09015b0901907c01c041c11d41010147c00141007285018685017e85011285010a85019a8501294a01014c00024c00021c00507c01907c01847c010211c00301c000710000aa00018a008681c1c281c11281c1507a01287a01607a0100e1c000b1c0007a000077c00079800070403a01c12e01c18601c1c201c1a201c17e01c11201c19a01c10601c19143c10147000143c0014a000149800078007205013e0501860501c20501a205011205010a05019a05011d4801496c810148808ab50186b5010129400127c0507481947481c874819074812474817c74810c74817874810074810122c00121c00325804961c1c161c11161c1c875819075810221c00075808ab1c186b1c182b1c15ab1c1507ac1014800007ac0016ac082b5011d4ac1594ac1454381294381014ac084b501acb5012942c13895012c9501a09501809501ac9501989501454241294241b942412de1c181e1c1ade1c10142c001424000778071e5012de50125e50181e501ade5011d4781014780 0 44)))) (.L 137 0x29800879810070800a81c1007a00007980a201c10a01c19a01c10078001d68011d6a0182858102858059ba0101ba000000040aa80102a800ab480103480082bd010079801c5981005980152981012980034ac09b4481ad2d01012d00d1f481d1fac10127c001fac04987c1ad87c10187c000004502520095a20101a20020368101a0c00c96816a524102524095a24101a24068624100918096e2416ae2411ae24101980067080101a20022b68102520026b94122b9416a5ac1030800809c01009c00c0a24126b6810c068101a000684001025ac001aac0944ac1684ac1009b80b9124101124000a240004000944241444241684241284241184241b84241ac9101009101260181260681ae06819a81416a9ac101aac0695ac1260b81029ac0ae0a4102980000910002b100a44801260101ae010102b540ae054101a80000680002e800020100692801652801c12801192801b92801592801112801552801692241292241c12241b922411122410122400128000127c0012ac0028140d284812684818284817e8481ae84819a84816d2a01152a01592a01012a00 38 2)) (.L 145 0x30800c1980101980000000501ba006c7a01007a00a211c10211c08661c10079801d49810149805169810169809aa58102a58059ba8101ba80a9f6c101ba0001b7c0aa56c1a256c17e56c19a5501516941aa55810256c00255806d494159494195a58101a58059468194450168450101494001468001410001b7c095f50169f50111f5016d47c10147c05187c10187c0000045203941030800c0a8019440c10147c00187c05097c16097c102a58058ca810308002b4801c3480103480082bd01034ac0acbd010342c02ded0181ed01aded01016980aa630158c9810040c011c0c101c0c00c07011c3841d1c2c102a30031ea81d1cac1a9c78101980000a800ae07017a0701d1c80165c80129c80101c2c001c80001cac001c0000347802de70181e701ade70101e701d1c78101c78002a780727781aa77810277807899c100c9805099813099811c99819682017282c1d282c100c98032b981728ac1d28ac19a8ac1728781aa8781d287819e87810099c07e82419e82419a824100ba00009a00008a00028ac00287800250c00210c00040c02c3a01243a01203a011c3a01ac3a01783a019680c17280c18680c11280c10280c0 32 48)), by decide +kernel⟩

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
def Gc1m4_0_1m4 : List ℕ := [92388286649120, 167150782304513]

private theorem c1m4_0_1m4_0_3 : Ce 8 64 2 4 280886550484018 Gc1m4_0_1m4 0 1 :=
  ⟨15, 0x643504385431542115414320532065241438153054201529154005290540, 0, 0x30308c040, 0x0, (.X 66 0x18530108530104334100334000d0000c234100234100c14000d08030214134508100c08008a30104720100c08028218130608100a0800832810863410060800841810061001081812830411091810012800062800012000081c000b28000910000920000c2c000c28000304000c04000918000c18000d18000c14000d14000614000c38000c2c000910000100000d00000328000c28000128000628000b2800092000012000062000052000042000011c00041c00081c0003080006080005080004080000080 2 1 8 (.L 13 0x628000620028118120118100118018204100118000108018c04108c04100c040302041001080 10 6) (.L 7 0xd000341001001340001000342041002041001080 0 13)), by decide +kernel⟩

private theorem c1m4_0_1m4_0_1 : Ce 9 130 3 5 280959565980995 Gc1m4_0_1m4 0 1 :=
  ⟨24, 0x853175310634653164317634154526395430264026506430653065412548064005321640163405481639165006390650, 0, 0x3c308f040, 0x0, (.X 153 0x4031411880c11480c10080c02040c134e28100a38038d2812d228148c2812cc28101228000a30048b28130b2810031001020c101010010240100a34028334100a2c02832c13cb0c10cd3010102c000b0c04022c10c22c10033400c23410c63014061410c61414021810c218108610100810110720128934118c3c10522c14122c10d22c10d230100934000a2c034b2412892c11092c10092c02cf24128638134e18128818124b34101008008340134b30124c2c118c2c114c2c100710000610000e18000a2000081c000818001230000a30000930000e20300e18300c38000c18000c0c000c14000b0c000c3c000f1800081c00071000122c00012c000c2c00102c000f2c001228001204000a04000a24000a20000144001230000a3000093000124000014000093c000c3c00171c00081c000a38000c3800165c20145800075400122c00012c000c2c00102c000f2c00022c000a18000818000c18000f18000e18000218000b18000100000800000b0000144c00104c00120c000a0c00010c00110c000c0c00100c000f0c00020c000b0c000934000c34000e34000234000b34000634000034000814000c14000b14000614000014000a100009100008100007100006100000100005100 5 3 7 (.X 12 0x4b1410cb1410501412d01410d014100114001014000b1400431414031412c3141003140 5 6 12 (.L 10 0xb0c02c60c10060c018c0c100c0c00c530100c14030614100b180006140 3 11) (.L 32 0x34034100100100000134000a04134a04100a04028604100a00028400100010000b10128634100b10000a1801062c128b18104b18134b18100118000f18000b1800063400431813c31812c31813431810011800060c00451810c5181006140 13 0)) (.L 22 0x1100040101000100105001001000001100000140005041105041001141001140051141050101010100105401001140011140010140043141443141403141003140 4 1)), by decide +kernel⟩

private theorem c1m4_0_1m4_0_2 : Ce 9 129 3 5 280959565980995 Gc1m4_0_1m4 0 2 :=
  ⟨16, 0x1548653154307634643126516430264025486530654175452639265016391650, 0, 0x3c308f040, 0x0, (.X 70 0x1c81410881410081402021410050801430810433c100f00000f0c00023c10c23c100f0800050802821c13c70811470810070801c608100a0800832810891c100f0c00c83c10c22013c80812830410071800862411c91811cd18104c18100c18000118000128000a1c000f20000d18000f00000c04000004000e28000b28000128000920000f20000d1c00091c000f1c000a1c00081c000e14000b14000114000814000714000d18000918000c18000118000b0c00010c000a0c00050c0009080000080008080007080006080003080005100 2 1 16 (.L 14 0xa1c00071802811c11811c10011c01c80410012000011c02050411c5041001140202041142041001080 7 10) (.L 7 0xf0403c004100f0400000403c2041002041001080 1 15)), by decide +kernel⟩

private theorem c1m4_0_1m4_0_0 : Ce 10 261 4 6 281032581477972 Gc1m4_0_1m4 0 2 :=
  ⟨17, 0x26557651375036582750165837606540754027443749764087442749276017491760, 0, 0x483092040, 0x0, (.X 85 0xf0803c30810ca2010032c00cc2c12cc3812cd28118c1c10cc1c12831813031811431810cc2012cc20100a3400031403452810ca14100a0c00c22810c23012cc08130e2811ce28100d1403491412852010c52013481411c81411841410c41410080c000614000314000510000920000914000c2c000e1c000a38000a34000934000f30000a30000e30000f04000100000a08000c08000008000a20000920000e30300e20000d20000c20000a1c000e1c000c1c00001c00081c000140000f0c00010c00020c00060c00080c00100c000f2c000e2c000d2c000c2c00002c00082c00072c000a140009140006140008140007140003140006100003100005100 3 7 14 (.L 20 0x12c00402c10002c02c70010010000012c00001c00070412c70410011c10011c00501c10432c10011c00074000032c00431c14031c12c70c10070c0 11 1) (.X 12 0x2851c10c51c12861c10c61c11461c100a1c00061c00071402831c11831c11431c10070c0 11 2 34 (.X 11 0x8c3c100f3003023c10432c100f0800002c00032c03cb0810022c10c22c10022c0 2 1 20 (.L 16 0x80c02070c10081c020c1c10080c01c330120c0c11cc0c100c0c00c130100c04030f04100f0403c2041302041001080 3 8) (.L 7 0x2c02c10010010000012c00020412c2041001080 11 0)) (.L 21 0x81c02031c11cb0c11c32c10080c00cb2010032c00ca2c12cc28128e2c100a30000e2c00082c00072c030b28138a2c120a2c11ca2c100a2c02822c10022c0 7 8))), by decide +kernel⟩

private theorem c1m4_0_1m4_1_3 : Ce 8 1 2 4 280886550484018 Gc1m4_0_1m4 1 7 :=
  ⟨15, 0x543154211529743564205420642164355321432014387524732165246321, 0, 0x2c308b040, 0x0, (.X 67 0xc12c10081410081401402010012c00022c02802c10402c10802c100500000b0002801c11470012c70010012810082c100a0000092810050000091410070001c60012810c10072801c52812c52810012410063010071801ce1811cd1810063000082c000d30000638000d38000124000a0c000814000714000a14000314000a04000304000834000734000634000308000738000638000d38000330000630000d3000082c00072c00052c00022c000a240005240001240008000007000006000001000002000005100 11 3 15 (.L 8 0x31401400c10030000020c100308008b0c100b0c10032c0 5 3) (.L 18 0xd3003073410073400072800073002801c13001c100c0001cb00130b00100a00000b28100b00000a2c000c2c02832c13032c10032c0 12 13)), by decide +kernel⟩

private theorem c1m4_0_1m4_1_1 : Ce 9 129 2 4 280955269960754 Gc1m4_0_1m4 1 7 :=
  ⟨16, 0x6435642174351438632043205320542015295421543153217524732165246321, 0, 0x2c308b040, 0x0, (.X 64 0xe28100a3803802810002802810013c12c12c10c13410c10c710100234000d04008034104034100034000e34100028000f04028f00134f0010403c10003c03c400100f1003c61013c510100e34000f1800063800061400071000031000061000051000000800070c000b0c00020c000b3c00003c000328000f28000f18000038000a38000638000b24000a24000f14000614000234000f34000e34000a30000b04000004000304000a040009200001200007100000100003100006100005100 3 0 22 (.L 3 0x32802800c10000c0 10 3) (.L 16 0xb3c000f1002c33c11033c10033c03c00c10000c000d0c10033403420c10020c00033c00800c13c00c13400c10000c0 15 11)), by decide +kernel⟩

private theorem c1m4_0_1m4_1_2 : Ce 9 65 2 4 280955269960754 Gc1m4_0_1m4 1 8 :=
  ⟨23, 0x5246321752984211438642104228435642043201529652454207420542153216435742154318524832175247321, 0, 0x2c308b040, 0x0, (.X 160 0x28d54128d44155134101134045534128d2012815410002802810011070410083402d52010552013552012c55010455010013c00453c12c52010452013c52010153403c65413465410151800072c00070401875412d51c10551c101534054e3410554414130810c24c101538054b3813c50012c01410401410071801c41815472010072012c72010472010c72011881c10150402c05410405415511411d114140d2813cd2811481010002c00012c12cc1c104c1c10cc1c150a2c104b2810cb2811c84410103400053c00104c00054c00111400085000111420114c20084400081800084000081400032400081c000b28000128000a0c000e24200a38000834001134000a34000e3400071000051000152000151c000c1c00081c000850001544000844000744001500000800000700001100001518000818000c2c00082c00072c00150800070800000800164000151400081400071400141400111400001400021400024c00104c00054c000c04000804000704000004000b04001428000b2800012800083c00143c00063c00023c00103c00053c00133c000b38000a38001234000834001134000634001034000a34000f34000e34000c0c00080c00070c000b0c00020c00010c000a0c0001240003240008100007100006100005100001100 1 5 24 (.L 80 0x150c00d05410100c05454010c540101014014040154240100240114240101540054f40100040000a40101540040a5410100c040a0c100240040f08140f0010153c00003c00023c00103c001528000028001028000a3c000a0c05482810082814082813c82810c82810082805412812012810c128100128028504121100100144129104100744104744100528028b1410074404451c15471410071412c71410871410471410c71410003c00023c02153c10153c10953c12953c10153c03c554101014001514000714000b1400050c00051000080400110405411411c11412c11410c1141101141205041445041005040 3 21) (.X 21 0x50f0c100f0c03d30c10130c04c50c13c50c15052c10082402c12012412010c13c100b1400050c00080400013c02c11410c11412050415050413c5041005040 20 8 36 (.L 10 0x32402540c10140c00142400c1501241501014040048501248501008500 9 3) (.L 8 0xb0c02d40c10142c00140c02c85010c85010140c0008500 3 11))), by decide +kernel⟩

private theorem c1m4_0_1m4_1_0 : Ce 10 321 2 4 281023989437490 Gc1m4_0_1m4 1 8 :=
  ⟨22, 0x6420742065245320542014387529842163211529542153216421843564354320742154318524832175247321, 0, 0x2c308b040, 0x0, (.X 156 0x4461c14462411c918134918100918024d18128c18128b18130b18100b1800063002ca18130a1814411c100634018134100a18010a04144128118128104c2c104d2c12944410c23813c14c11414c104d2411493410011c000634004d1c118734101428000128000734050d28104d2811ca3410cc28104c28108a30100a30134a3010143404c15013415010453c100134004034134a2c114b28100120004520124520100a1c028b1c10534413d14c12064411c644120500104014100a18020428118428114b10128b24110b2412841c13d244100814000e1400091400123c000350000938200914200b24000b1c000b14001118000918000614000a1000051000124400020c001550201154001150000350001104000304000b0400140400123c00113c000b3c000228000328000b2800012800114c00034c00154c00144c00014c000b24000a24000220000f20000920000b1c00091c001218001118000318000b18000118001018000918000818000718000238000838000200000100000a00000234000b34000a34000934000734000034000b14000f14000a14000914000814000614000e14000014000d14000330000b30000130000a30000630000b10000110000a100009100008100007100006100005100 9 1 23 (.X 27 0x31403c80c11480c100320020e0c10033802050c13850c13c54c10111400031400131403c50410050414411410c11414c114100b5005012c10c120100b0400012000011402c9041209041149041001240 5 15 15 (.L 17 0x143c05033c10033c00143c00c13c15013c10013c050b3c104b3c100b3c00c53c12c53c10453c104014100100000014000f140 15 20) (.L 17 0x13c00543c10143c05033c10033c00013c00d33c15133c10533c15113c10113c000f4c04453c10453c14c53c10033c000f140 15 1)) (.L 72 0x318018d0c10033403420c10cc0810020c00023000c80813080811853410cc34118c34100d30008030134030100030030800100220000320000800000830008a2010ca20100a20130a20100634000220000a2000080000073400112000111c020a4411ca4410c118134118130118100118018504101128000a20044528120528104a14118a14134a14100614018d14101114045314100614000a14001314000d1400051002811414c114134114110114144928118928114928118a24100918000114000a240009100189041149041281241101241001240 6 3)), by decide +kernel⟩

private theorem c1m4_0_1m4_f0 : Ce 8 65 2 4 280886550484018 Gc1m4_0_1m4 2 0 :=
  ⟨32, 0x75291541053163205320732154217421543115316421632153210422053064357435743873200540152965240423052964207524432054201530143874201540, 2, 0x2c668b29430b00c20c, 0x76011000, (.X 266 0x1414015050134628104628150f4810170005c20010424810024816113010020000040815103c14975813492c17092c10144005134014904c10104c04d740128344164824170920141350108704164b20158b2016932c16132c15132c128b4c124b4c118b4c100708009c1c129b0c13514813114810d14817114816d148169244100408045b10109b1012c46c11846c12d95416984816584815584814526015136416194c15594c14194c12ca10124a10118a1013042810c428100d7403497414c91812c90412090417490414851011050811c508104508100d08000d04000504000b6000181400125400120800124000123c000424000d24001c24001724000a24000920000918000904000a44000344001624001620000d4800034800126000125c001244001214001208001e7400097400034430036c001b08001948001960000a4c00167430164c00094c00064c000b2400092000091400126000185400197800192400192000156020195400194000175800167800162400126c00116c000974000b0400071400041400046c000404001c08000b4c00194c00174c00094c00090400080400070400050400043400043000042c000d2c000b6400040c000d0c001a60001960001260000b70000370001270000b5c00195c00125c000428000d28000b28001c28000b5800175800127c000444000d44000c44000344001244001c44000b78001978001878001678000d24000b24001724000a24000b20001920001c20000a20001620000920001e74000974000874001a54001954001854001a5000195000165000155000070420041c001c1c000a1c000418000d18000b18000a18000918000414000d14001214001814001c1400171400091400071400061400046c000b6c00036c001c34201c6c000a6c00116c00066c00056c000d08000308001208001808001c08001708001508000508001b08001940001240001740001140001440000540001a4c000b4c00194c00184c00174c000a4c00164c00154c00144c00064c00123c00113c00103c000938000404000d04000c04000b04000a040009040008040007040006040005040004000003000002000001000 18 4 13 (.X 48 0x31120155270151270155210151210100c20020a30104a30101220024a48120a48104a48101120049128134a44124a44120a44118a44104a44101270000c28000a44034a48170a48124a48104a48131228145228151228149110128444104444111b48129b4816126c15526c15126c10046000044400122800126c06121014521015521015121012844816c4481004480 27 21 13 (.L 66 0xc20000000500b0000122c14972c10172c10120000034810034800ca4810032800cb28100c20031220100b0c000b5c00d22c15d22c12922c10122c128b48120b48100b4802dc48148870149c20101220049620101c20001620021670149c58121c58100b0c00da2c10d868101a60001a2c001a0c001a1402dc6810dc68115c68101a70001c58069470159470100b70001c5006957012d57015157010036000db60100b4802d548100b54001c5400186c00146c02db54149b54171b5416156c15156c10156c0 8 12) (.L 142 0xb6002c860121160101844044160160804101820001120000804060c20144c20104c20100c2000000050032c12d800100b0002da0012d80c100b0c02da0c10c268100268101a0800846816190410c260100260169808121d60100468069810100460010560101874001814001808010d60174d60114d60108d60100d60061934161e74101e74074178101e04079604104958101624001604024d58104d58134964104964101924001804024164161904100d58000b0c064b34158b3410cd2c100d2c000d6402d434165434100d50034950100950065324151324100b00001604001e0403412c10012c164b04158b04178b0410094c000b0400190402414c12d30416530410130404da0415102412414016520416120414120414d204165234161234151234104d48100d48001204034948104948100950050f24100c0400100403110414910414110410122400094000093c04912414112413d124101124049134124d44104d44100d44001104034644104644100468001a04001118010668104668145a18101a18000004400a50028450100450051510100454010254101508011b54109b5410156c0 24 11)) (.X 14 0x1818019b6016126c100b4800122800122400121800126c02c44812844812444811844816c4481004480 19 10 12 (.L 29 0x1440040a50100a50000004501a18069818101a18018b68101818018b60101a2c000b6006922c16122c12d94812d360100b4800194800184c02d34816534816124c100a50000a4000124c051328141328148a4c100a4c0 16 20) (.X 17 0x28b54118b54100b5400151802ca54118a54151324155318151318100a5400094c00064c055328151328124a4c118a4c100a4c0 6 18 32 (.L 21 0x171405c91410172400091405d2241152241012240494241009500014140246501146501014140012500014180006140246481506481512181152181012180 5 23) (.L 9 0xa500292501012280012500295481515481012540546481012180 20 10)))), by decide +kernel⟩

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
def Gc1m4_12m4_1 : List ℕ := [129767388074512, 92405466518032, 129803055321857, 92405466518032, 134375886848529, 134374529028864, 92418351383312, 134185566130961, 134152548589824, 134186891476994]

private theorem c1m4_12m4_1_0_3 : Ce 9 1 2 6 281442027337266 Gc1m4_12m4_1 0 5 :=
  ⟨10, 0x4729573057245729763186355731563847314638, 0, 0x2c308b040, 0x0, (.L 37 0x61401481810081800081401832011432010032002070c10031c01c00c10030000c90010090000012412020c11c20c10030800c00811c20010032410030002410c10010c10090c00090400030400081c0008080007080003180001000007000002000003043003140006140005100 5 6), by decide +kernel⟩

private theorem c1m4_12m4_1_0_1 : Ce 10 33 2 7 281446590744370 Gc1m4_12m4_1 0 5 :=
  ⟨11, 0x48295824673868315735973587315831573848314738, 0, 0x2c308b040, 0x0, (.X 39 0x1832010091002022411022410032000021002020c12430811830811030810090c00030802400c10800c11830010030000010c100a0c100a0000c128100128100a0c000318000a0400030400092000090000010000080000090800080800000800070c3007043007100003100006100005100002100 6 3 25 (.L 13 0x6000009181009180006000242181002181006080244181084181006100003181103181003180 0 6) (.L 14 0x6080089181009180240181006000006080248181008181088181006200203181083181006000003180 2 6)), by decide +kernel⟩

private theorem c1m4_12m4_1_0_2 : Ce 10 17 2 7 281446590744370 Gc1m4_12m4_1 0 6 :=
  ⟨10, 0x5829682997358731682468306831673858315738, 0, 0x2c308b040, 0x0, (.L 35 0x61001881010081000061002031011831010031001050c10031401400c10c41410030000c90010090002410010c21010030800c00811420010030000010c1003240003200003040009040002140003043003180008180007180002000001000005000002100005100 4 6), by decide +kernel⟩

private theorem c1m4_12m4_1_0_0 : Ce 11 81 2 8 281451154151474 Gc1m4_12m4_1 0 6 :=
  ⟨11, 0x592968357931a8359831783869246931683859315838, 0, 0x2c308b040, 0x0, (.X 41 0x41801821011431010831010021800831810040c01000c124300100300000a0c100328114324108324100a0000012810050c01021410c21410030800c00810030000010c10051000090c00010c00012800032800050800040800091800031800080430080c3008180007180002180005000004000001000002000 3 9 28 (.L 14 0x40001090010042401022410090800090001052410852410052410052401432410832410090000090c0 0 4) (.L 13 0x90000042410042400090001022410022410090801062410862410091801832410032410090c0 0 9)), by decide +kernel⟩

private theorem c1m4_12m4_1_1_3 : Ce 9 16 2 6 281442027337266 Gc1m4_12m4_1 1 1 :=
  ⟨20, 0x17304724762157295731863576314731732087240730862173211731062207241729163807290638, 0, 0x543095040, 0x0, (.L 67 0xb1802d31811834c100b1801812c100b0402c20410130c00020401814c10c14c10930410130400020404c904108904100904004a2410092802402810002802810014c11811830410404c10802410402412450010c24c125308100604000718000014000928001300000c1c00091400081400094c00084400132430132c000908001308000b08000900001300000200000b48001140000f30300f34000e34000c1c000718000b04000004000a0400060400091400081400001400020c00070c00060c00010c0005100 6 11), by decide +kernel⟩

private theorem c1m4_12m4_1_1_1 : Ce 10 34 3 7 281446608570179 Gc1m4_12m4_1 1 1 :=
  ⟨19, 0x834084007321834184058342840174527318430173198349731683987311839174808390748, 0, 0x603098040, 0x0, (.X 73 0x2c82813c828128804100a20000828200120000920004e2013ce20124e20100e28000e20028338120338100b24024e2c13832c10ce2c100b38000e0c000e2002c13810c13812013813ce04100e0403910410110400474410111c04411c10403810c238104044101044101000001138000e0000114000111c001000000c44300c38300930001138000b0c001140001048000b04000304001018000b28000328000128000e3c001100000e00001000000100000e24000f24000e08000308000934000930000b20000320000120000a2000092000011c0006100005100 15 14 12 (.L 13 0xb3c02c13c100b3c00013c02c83c10483c100f2002c93c12093c100f24004e3c124e3c100e3c0 15 11) (.L 14 0xf20020b3c100b3c02c13c10013c000f2002ca3c104a3c120a3c100a3c028e3c120e3c10013c000e3c0 8 15)), by decide +kernel⟩

private theorem c1m4_12m4_1_1_2 : Ce 10 33 3 7 281446608570179 Gc1m4_12m4_1 1 2 :=
  ⟨20, 0x97456839873197310834073208402840583484305841874168412841843198342839274818391748, 0, 0x603098040, 0x0, (.X 55 0x28404130010100638018138100010000e0401010013800410c230118030104030100600000118110118118304130d38100604000610000614000524000c38000d3800003800072430081c001038000c08000c3400084c001044001244000c00000200001038000d38000f38000038000c34300c28000228000b28000614000604000004000a04000610000a1000011000052400081c00020c00060c00050c00010c00040c0 0 12 25 (.L 18 0x628028c18118330100628018128100a04028204100c0c00020400c130108c04100c18000c04018e30104e30100c38038030100c000 10 6) (.L 22 0x628028c18118330100628018128100a04028204100204008c04100c18000c04000c0c01843010443010c430100c10008030118030104030110030100c0c000c000 10 6)), by decide +kernel⟩

private theorem c1m4_12m4_1_1_0 : Ce 11 69 4 8 281451189803092 Gc1m4_12m4_1 1 2 :=
  ⟨25, 0xa85539512951394998517951a841a949084269511950095039506944a9449541984179492950954029442949285819491858, 0, 0x6c309b040, 0x0, (.X 83 0x40d28114a0c100a3401802813402814002810002802810010014000404010c61010461015801810401815835411835410c218110954101034118d40100e3410160000015811072411081c101604001758301724000954000a3400093c000040000640000d4000133c30144c00081000093c00124000061400051000172400160c00003800030800122000146000032800091c00081c001754001654000954000354000018000218000034000e34000634001604000004000304000a0400150400144c000040001240001140000d4000093c000314000c38300c18300c34300c14000b14000a140006140009100008100007100006100005100 6 3 12 (.L 10 0x140040604100640004a18140a18100a180006040283181043181003180 16 1) (.X 13 0x1065410161401465810031400161800151800060401460c11060c1583181543181043181003180 4 6 15 (.L 13 0x161005811010161000011005831010431010031005851010c5101005100046101146101006100 4 22) (.L 14 0x31000d61010161005811010031000011005951010d51010551010151000c6101546101001100006100 4 3))), by decide +kernel⟩

private theorem c1m4_12m4_1_2_3 : Ce 9 1 2 6 281442027337266 Gc1m4_12m4_1 2 5 :=
  ⟨18, 0x863557244724163856207620463546205320872476314731573176214760572963204729, 0, 0x601098040, 0x0, (.X 141 0xa20000a3c03c72810072802901c134508100740040d1c100d1c00074003491c14091c10472413c724100d2400092000072401c02410072400092000090002c624120624100624100624024218100218008118100d1400811413411410060400050400070001800411400411c10010032400c02410490010090000022410022403410812810812410810020400010000840410040412400810090000401412450010401811c60010073c01c13c12413c100110004210124a4012c508108a3411ca34128d40124d4013470810851810451812451810061410812811c12810051c10471412cc34100600000b14000614000500000718000518300714000d24000d3000022c000c2c00021c000d1c000b1c00111c000d40000218000b18000718000d28000728001028000214000b14000714000614000204000d04000704000604000a34200a04000504000210000110000b0c00100c000224000d24000b24000724001024000624000a24000524000124000a3c00013c00033c00093c000138000d20000c20000b20000620000a200009200002000007000006000005000001000004000003000 9 11 9 (.L 18 0x100c040a0c100a0c028f0c10033c03c10c10100c00010c04090c12890c10490c13c90c140d24100d24000324034b2410cb24100b240 3 16) (.L 18 0xb2802822c100b2800872c12872c108b1c100b1c008d2c11cd2c128d2c100d2c03482c12882c10022c000b2000892c12092c100b240 10 11)), by decide +kernel⟩

private theorem c1m4_12m4_1_2_1 : Ce 10 33 2 7 281446590744370 Gc1m4_12m4_1 2 5 :=
  ⟨14, 0x18298321682947386738173887214831683197358731582973204829, 1, 0x6c109b0402c524b18a, 0x6400, (.X 39 0x604018004104518100004000b0400070412c70410070400421c10422c128c18124c18104018104314100c18000704000d30000a30000930000018000518000c1800022c00052c00021c00001c000b1c000204000a0400000400090400050400080400060400070400051830050c00010c00040c0 11 9 26 (.L 5 0x918018124100904004b2410092c0 6 9) (.L 6 0xa04004628100a18000000514b2410092c0 1 10)), by decide +kernel⟩

private theorem c1m4_12m4_1_2_2 : Ce 10 17 2 7 281446590744370 Gc1m4_12m4_1 2 6 :=
  ⟨13, 0x8721683147386738182948311831173887319735682973205829, 1, 0x6c109b0402cb24b1ca, 0x6400, (.X 36 0x2861c12461c10022c01cb0410812c10012c00402c100004000204000c04108c04100c0400423010442c100718000030000c08000004000a04000c0400090400020400011c00011000002c00022c00012c00072c000b1c30042c000a1800091800081800071800011400040c0 2 9 26 (.L 5 0x91c01c1241009040042241009080 7 9) (.L 7 0xa04004728100a1c00000050092c02c2241009080 1 10)), by decide +kernel⟩

private theorem c1m4_12m4_1_2_0 : Ce 11 81 2 8 281451154151474 Gc1m4_12m4_1 2 6 :=
  ⟨14, 0x48381929793149317929982118389831a83593217838692983205929, 1, 0x78109e0402cb0cb28d, 0x7400, (.X 36 0x12802800410462810000400012400080412480410012000422013442810c42810422410042800010c000434000004000d04000108000b24000224000430000b28300b1800011800002800042800012800062800002000012000022000092000011c00061400040c00010c0 3 9 28 (.L 6 0xd04004a34100d2800000052c90c10090c0 1 13) (.L 5 0xa0c02810c10010c00490c10090c0 3 10)), by decide +kernel⟩

private theorem c1m4_12m4_1_f0 : Ce 9 1 2 6 281442027337266 Gc1m4_12m4_1 3 0 :=
  ⟨30, 0x173107248635632006380622472417307620462057241638562007307320573147318621732176317621472957298620172907318638072987240623, 2, 0x61a1d8688545495099, 0x54021001, (.X 256 0x1a1c068a1c11533c11db60101b1c01ca6c15c01413c01416ce34168e34124e34160e3411ce3411414c14130416da50161a5010481c10081c13d06016da44161a4411535c10135c14174c10170400013c05c60413c604141648114210104b20100b2012000411c00414c100161a5c12c96c15123c14523c10174805da48151a48145a4814994014186414d15015d444148f5c140f5c16c91c11401811001810801815c60013c60011493012c93012893011c93015d51813d518138d2016d830129830141830124c60124b1411cb1410452c10052c16ca38168a38124a38160a38100e00000500000d00001400001a00000400000b0000020000080000110000070000061400060800060000014000054c001304000520000804000530000654001b60001840001640001700001300000100001100000f00001344001444001400001a44001a00000d2c00042c000b24000b20000b04000b1c000d20000e60000e20000a1c000a00000d60001460001960001a60001260000a60001844000c6000150400154400184000164030163c00063c00153c00123c00183c00103c000600000400000e6c001718001714000614001754000654000e34001b34001750001b50001b3000174c00054c00154c00144c000e68001768001b68000d68001444201468001648001448001948001a48000510001d10301d2c00052c000d2c000c2c00042c000e34300e28001b28000528000c28001a28000e24001b24000524000d24000c24000b24000a24000e60001b60001c60000d60001460000c60001960001a60001260000a60000960000608000508000408000e20000520000d20000b20000920001704000604000504001504000d04001404001304001a04000b04000a04000204000804001744001b44001544001444001344001a4400124400184400174000164000134000194000124000184000173c00163c00063c00053c00153c00143c00133c00123c00013c00113c00103c000e1c00051c000d1c000c1c000b1c000a1c00091c00081c00011c0006000005000004000003000002000001000 7 27 9 (.L 89 0x240040c08100c08008430100c10030610100610010218100608009018100640000240018140108140100140018130140c04100c04031b04100240041908101908000000501b0406cb04108564100b0400582c101804004a60100a04060c28104c2812c56c10456c101b14000c28000c0406cc14118530110530128530108530104530100530031814165814149814101b2c014b30110b3016cc2c160c2c100c2c00056003182c114b60100b6002cd60100d6001486013486012c860101820020e60100e6003876011476013476012c76012076013896011496013496012c96012896012096011c960100960061b2411473012c730160c1c100c1c00181c02476c131b1c161b1c101b1c0 16 2) (.X 27 0x8540101804060c04101800001000060c00140c00100560000540060c14140c14104530100530100530031b14100c00031b00100c04031b04101b14001b04001b0001476c10476c10076c101a1c001b1c0 15 18 21 (.X 27 0x4060101a0400406816da00161a0016ca00168a00160a00101804001b00001a00000a0000406016d800169800129800101800061000101000000240100240041908101908000000500548014f4810123c0 8 26 9 (.L 56 0x1800061100101100045b00101b44044e6c100e6c101844044e60100e60100e6c000e6006c038160038100e44000e0004543810143814546c145460144d6c100e50001b50038d5016cd5016d80013405016140010140006d800151800134150100150101404051804101460050d60104d60144d60100d60101b34000d6006c034160034138d00100d50000d04000d44000d00051a34105a34145a34101a34100d68034868101a200 0 24) (.L 7 0x1a1c01ce68100e68001a1c038868100004401a200 7 26)) (.L 48 0x56000054006171414171410171400056005d21416121414121415c54810054800000040190806500810024000814010014004180410180400556010156005516010184405536010536014536016105c10574010136004d46010174000146004185c15576015176014d76010576014576010176005cf60154f60150f6014cf60104f60144f6010183c06123c10123c0 24 5))), by decide +kernel⟩

private theorem c1m4_12m4_1_3_3 : Ce 10 32 2 7 270451474466610 Gc1m4_12m4_1 3 1 :=
  ⟨16, 0x8320183008301735982448241831072208249721682987211829173808290738, 0, 0x603098040, 0x0, (.L 94 0xf2803cc28100c28030928100a24028224100224008e24100c3c03ce30138330100c0c000e2400ce30124c38124a08100c2803032812432810c128100228000a0402810812410812820410032800022800ce28108e28100c38000338000e28000e2400020403013810c138128138124138108e04100e04000204038d04108d04100d04028b04134b04100b3403402c100b0002c10013800413400410083410883410c238138f28108f28130304124304108e34100800000808000b34000834000e34000818000c0c000800000038000e34300f38000808000308000f08000e08000b28000328000f28000e28000834000034000e34000234000c24000324000c04000b04000304000004000a0400090400081c0006100005100 10 15), by decide +kernel⟩

private theorem c1m4_12m4_1_3_1 : Ce 11 66 3 8 271555567327299 Gc1m4_12m4_1 3 1 :=
  ⟨24, 0xa9391941294059347941a83198310832194009409430a9342939793919345941294194319841a8451939184809390848, 0, 0x6c309b040, 0x0, (.X 98 0x24e0c134e0c124f2c10033803800c100b3c00033400030002c33c124f0c134f0c100f0c124a2c10030000c100100f0c000f0410c13c10013c03ce04100138004c38134c0c100e3003813012c23c10c23c104f2415832c10832c10403812862c12462c104f3810403c101038125128100e30001604001038000758300718001000001048000f00000f34000934000944001244001038000f38000d38000b18000a1800081800105c00160400162c00012c000b2800160c00010c000b0c000a24000f24001048000f0800030800153c301538301534001434000f3400033400093400132030054c000a44000944001244001000000100000f00001038000f38000938000d38000038000b1c000130000330000d30000b18000a180009180008180007180005100 9 3 13 (.L 3 0x9340343241003240 13 9) (.L 12 0x32400d624101624058124100124000324058b24104b2410cb24100b2402c3241003240 9 3)), by decide +kernel⟩

private theorem c1m4_12m4_1_3_2 : Ce 11 65 3 8 271555567327299 Gc1m4_12m4_1 3 2 :=
  ⟨22, 0x794109340832294009400939a83179399831a845943059345941984129819431a93429412939284819391848, 0, 0x6c309b040, 0x0, (.X 77 0x841c14d11414801c10021000881010081001012010001c00130400080401c10014c00412000410054404c01414801414401410001401500010100000014010404811004812091010c24810001001c40410011010431014914c10134410011000004c00054400061000134800091000134400124400091800004c00133c001014000920000020001524301520000048001244300b4800001c001350000808000b08001208000708000044001344001244001004000004000804000704000f34000e34000830000b2800091000061000081000071000011000060c00050c00020c00010c00040c0 4 18 12 (.L 10 0xb0802c708100b1c00070802d21c10921c10021001c4481092101012100 2 11) (.L 11 0x54801534810134804c14810054800120401434810434810120c00c4481012100 18 5)), by decide +kernel⟩

private theorem c1m4_12m4_1_3_0 : Ce 12 133 4 9 272659660187988 Gc1m4_12m4_1 3 2 :=
  ⟨19, 0x29553a49b9418a49a9410942ba492a44ba440a503a502a500a496a44a5402a4929581a491958, 0, 0x78309e040, 0x0, (.X 59 0x34928100a2402412811060c12400414472c10472c10c72c100d0402803410403414834411c34410002800062811c628110a1810c21c10001800011811c11810401c11c934100d24100a24000d24000b1c00001c00021c000034000734001034001244001204000004000a0400110400120c00020c00110c00010c000a18000118000318001038000f38000024000724000d24000d30000b10000a1000081c3008243008100007100003100006100005100 1 7 7 (.X 16 0x2c74410074400031004431c12c70c11070c10121001074811c34814434810c74810121c00070c04811c10c11c1007040 7 11 15 (.L 14 0xb0c00d22c10122c04812c100b04000b0c04912c10512c10d12c100b4404472c10c72c100b04000b1c0 3 11) (.L 13 0x1204048b0410122c000b0404832c10432c100b0c04842c10c42c100b1000472c11072c100b1c0 1 18)) (.L 7 0x734034a1c100a1c00073402811c13411c1007040 13 7)), by decide +kernel⟩

private theorem c1m4_12m4_1_4_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 4 6 :=
  ⟨7, 0x5720472073201738682458249735, 0, 0x542012040, 0x0, (.L 12 0x60001820010020000010810021800020400020000060000010000051820041400040c0 0 6), by decide +kernel⟩

private theorem c1m4_12m4_1_4_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 4 6 :=
  ⟨7, 0x582048208320183869245924a835, 0, 0x542012040, 0x0, (.L 12 0x60000021810000800010810060000010000060800010800000800051820041400040c0 0 6), by decide +kernel⟩

private theorem c1m4_12m4_1_4_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 4 7 :=
  ⟨7, 0x682048208320183879246924a835, 0, 0x602015040, 0x0, (.L 12 0x1801820010000800010810000400000800010800001800021800051820041400040c0 6 0), by decide +kernel⟩

private theorem c1m4_12m4_1_4_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 4 7 :=
  ⟨7, 0x49209320193869207a246a24b935, 0, 0x602015040, 0x0, (.L 12 0x30000c20010020000010810030800060c2006140005100002040003000002000001000 0 3), by decide +kernel⟩

private theorem c1m4_12m4_1_5_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 5 6 :=
  ⟨3, 0x682497355824, 0, 0x541092040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_12m4_1_5_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 5 6 :=
  ⟨3, 0x6924a8355924, 0, 0x541092040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_12m4_1_5_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 5 7 :=
  ⟨3, 0x7924a8356924, 0, 0x601095040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_12m4_1_5_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 5 7 :=
  ⟨3, 0x7a24b9356a24, 0, 0x601095040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_12m4_1_6_3 : Ce 10 32 2 7 270451474466610 Gc1m4_12m4_1 6 1 :=
  ⟨8, 0x17380738183048248320182908290830, 1, 0x68201a0406021d8046, 0x1003, (.L 19 0x50801470810070800000040060400401810050801410810050400801410401410051c00020400050000060000010000050030050c00040c0 2 5), by decide +kernel⟩

private theorem c1m4_12m4_1_6_1 : Ce 11 66 3 8 271555567327299 Gc1m4_12m4_1 6 1 :=
  ⟨10, 0x848184819402940083294305934193909390940, 1, 0x74201d0406c221b049, 0x1003, (.L 21 0x22000000040022000872010021c01c10810011c00801c10401c10090400402410090000020400000400001c00081c00060030061c30061000001400040c0 8 2), by decide +kernel⟩

private theorem c1m4_12m4_1_6_2 : Ce 11 65 3 8 271555567327299 Gc1m4_12m4_1 6 2 :=
  ⟨9, 0x294028489430593408480939293919390940, 1, 0x74201d0406c21db0c4, 0x2003, (.L 21 0x70800000040070800881c10c11010040401000410080802010810080400802010402010080000080030081800081c0006140000100003040000040002040 2 7), by decide +kernel⟩

private theorem c1m4_12m4_1_6_0 : Ce 12 133 4 9 272659660187988 Gc1m4_12m4_1 6 2 :=
  ⟨16, 0x3a506a4409583958b9418a49a9413a49a540ba440a4909420a442a491a490a50, 1, 0x80202004078831e14d, 0x3003, (.L 39 0x71001c81010072000042001cc20110c20100c2000000041c52011c61411c01010053401403410011410043000001c000730000010000710000430000f00300f1c000e1c00051c00001c000010000b10000034000730000430000b24000a2400052000072000051800071800050400000400040c0 4 7), by decide +kernel⟩

private theorem c1m4_12m4_1_7_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 7 6 :=
  ⟨28, 0x5829673808241829872168291830173868306824832008308720473557355824672048244720873197217320572007229735683198245831, 0, 0x601098040, 0x0, (.X 199 0x14b38114138100e2c038d2c114b3410013803800410400c10c60410011800000c01830410010c10010c00580c10180c00c76010181c06011c134b1812062c100b34001a3401803412c034114034168034100f30160f3012061410c61410124c16031c10011c00571c16171c168e34118800150a4810080c16080c100f48100b14101428051128100e68000b68138b68134b6815c80411c80411880410c80416165c100b24100048000b48118b48114b4816022015080816025810065801885815085814d21411854816123010002c000f2c138f2c134f2c12c65012865012041c10c41c10180802020415c20411c20410c20416010810013c16013c104008101848000b48000b14000548000c24000b2400052400181c000f04000f60000f30000f2c000f4800003800026c00066800062800092c20091420062400081000040c000710000440000f04000100000f60000160000060000120000020001820000108000008001808000200300808000f30001830000c4c00015c00185c00085c00025c00081c00021c00171c00006c00026c000f38000138000038000118000018000818000f2c00082c00062c000114001814000814000c14000614000b14000850000250000650000b50000f48001848000c48001348000648000b48000548001368000668000b68001910000810000710001858000858000258001758001540301544001344000644001444001244001328000628001228001128000440000f34000034000834000e34000634000124000c24000624000b24000524000a2400000c00080c00020c00070c00060c00050c00040c0 5 24 14 (.X 71 0x964c15944c124a4c10135005114c10135800134400132805064c15864c14464c12864c14d24414d25010131804da18150848100668068d18100c3800133803053814c538100e14000634038d1411853410053404852013481414d218120648150648144648100814000648001448015220118848150848118834100848000834048b20134b20148b5010082c000b5002022c15022c10002403050014c50012450010022c00001402c5081002141000300002301001241002300098301245041001141001140002140305601058141098141018140 19 0 16 (.L 7 0x26c00936c10024c00136c00804c16c04c10004c0 27 2) (.L 14 0x1324024c4c100c4c03054c130e4c114e4c10133800131400132403004c13804c11404c12404c10004c0 9 19)) (.L 13 0x21400811410011400431410021400050c00801410c01410001400181410981410d8141018140 5 2)), by decide +kernel⟩

private theorem c1m4_12m4_1_7_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 7 6 :=
  ⟨24, 0x9240930193093204924a82119297929982193217838a8355820482008221838983179314838493183206931a9245931, 1, 0x6c109b0402c634b105, 0x7400, (.X 123 0x4030100c0000013013030410010c11010c10013000010c03090410c90410012400512410112402524412c10010124404814412811010c70014824412424410c21013032c10073010011000401010120400110804820413020412420410c20414410814870813070812470810c70810100c00c74010c718114e10144f48108f4811cf4811c94810400813ce44101138000108000200000210000010000e10000c2400090800090c00091c00021c00001c000608300600300610300718000740000e3c000e1000050c001244001104000b04000b30000128001224001624000c24001724001558301550001208001108000108000c08000908000100000c0000020000144c00121c000c1c00091c00021c00001c00113800071800074000064000123c00113c00023c00073c000e3c00103c000d14000a14000e14000110000210000010000e10000d0c000b0c00010c000c0c000a2c200a0c00090c00020c00080c00000c00070c00060c00050c00040c0 3 4 11 (.X 4 0x14a10100a1002831010040c0 5 10 10 (.L 12 0x100c00cd40100d40000d0c04063410c63410cd18100d18000000400510010a14100a140 3 16) (.L 12 0x640040d18100d18000000400d4004033410051001031413450c10050c00ca14100a140 16 6)) (.L 13 0x108008b04100b04004c2c100b30000b0803002c10802c100b0002c30010000c00040c10040c0 2 1)), by decide +kernel⟩

private theorem c1m4_12m4_1_7_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 7 7 :=
  ⟨23, 0x49249320193019296820482098217929a8210924a8350930983118384838082278388320932149317931a9246931, 1, 0x6c109b0402c218b0c8, 0x7400, (.X 112 0xc114114c00104030100030000504000130114c04100c04030e0410533814810c14410c148100100e4c03814c10010c01400c10400c114a00131148114a04100a30104a3012040c100e0404d038105038104a4011891c100f14014a3c11ca3c11ca0810422810400811852413054414044c130738100e4c000a1c001244000e1c00091c00021c000c1c000b1c00142c30155000114820111400081400051800131000000c00040c000e1c001654001550000e4000104c00124400103c001220001120000014001214000914001114000814000008000f08000e30000030001230001130000530001010001310000810000004001004001304001204001104000804000504000204000028001028000f2800052800020030020c300228000c28000128000e1c000d1c00091c00021c000c1c000b1c000a1c00091800081800051800071800000c00050c00040c00010c0 1 18 20 (.L 3 0x12300301481012040 12 18) (.X 18 0x4520c12120c10c01410001400120c01520010c04810004800024810c12010c14410120800014810814810c1481452041212041012040 8 17 10 (.L 11 0x71801cf18100f1800071803c21811c21810021800000040080c00d1201011200 6 7) (.L 12 0xf1803c218100218000000400f1803c51810080c00c5201188141008140151201011200 6 15))), by decide +kernel⟩

private theorem c1m4_12m4_1_7_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 7 7 :=
  ⟨24, 0x8a290a301a300a24a3204a2419384a3149204938b92193206920a9318a3109228938b935a921a3211a297a31ba246a31, 1, 0x78109e0402c91cb40e, 0x8400, (.X 123 0x40130104018100c04000018030604100118100118018d0410433413c14012c14012c100130a04101004030040104040130900100d0c03410c130a24100d0403420412820411820410863413844012c81811c81812d12011d12010853410c53411883410173003065c101718000a1815ca18124a18108a1812cc4411cc4410400811440c11855c100b20001120000818000d20000d0c00040c000534000518000f2c000c1c000c38001010000008000204000818001714000534000f2c200f30000030000f2c000c2c000c44000b44000028001728000c28000040000c40000024001724000c24000900300940300908300a24000d20000b2000112000085800155830154c000510001010000850001348000c1c00111c00081c000008000508000d08000a08000f04000004000c04000b04000a04001004000204000f38000c38000b38000438000738000018000518000d18000c18000b18000a1800091800081800071800021800050c00040c00010c0 11 0 19 (.X 7 0xc4003cb40130b40138b40100b4004002c10002c0 14 15 10 (.L 11 0x71801971c10171c00071805c91c11891c10091c000000401038040f38100f380 6 7) (.L 12 0x171c05c91c10091c00000040171c05cc1c10103801ce30140c38100c38030f38100f380 7 23)) (.L 9 0x204008b04100b0400462c100b08000b1800802c11802c10002c0 1 2)), by decide +kernel⟩

private theorem c1m4_12m4_1_8_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 8 6 :=
  ⟨12, 0x673818294831683197358731832147381738682958297320, 1, 0x2420090402c82cb244, 0x6400, (.X 26 0x10524100008000220024800108800108020100020000120100620100b0000002400000800002000092000022000091400000400080400052800001800082430081800071800001000051000000c0 8 11 17 (.L 5 0x10000910100910000000500b200 4 0) (.L 12 0x10000910100910000000500b2002022c100b0800802c100b0000082c10882c100b200 4 0)), by decide +kernel⟩

private theorem c1m4_12m4_1_8_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 8 6 :=
  ⟨12, 0x19291931a835483898314931793118387838692959298320, 1, 0x2420090402c50cb188, 0x7400, (.X 25 0x1810010070410060000070401810011c004120a18100a1800000c000a20000a2c00051830051c000a1800072400080000070000060000070400060400000400050800000800001000000c0 3 0 34 (.L 8 0x80000062010081800000051420c10020c00800c10000c0 0 8) (.L 3 0x10c00400c10000c0 3 1)), by decide +kernel⟩

private theorem c1m4_12m4_1_8_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 8 7 :=
  ⟨12, 0xa83578387931183898314931483893211929792969298320, 1, 0x2420090402c928b185, 0x7400, (.X 29 0x90800020000802411890010890010090000012410072411441810041800091800050000012400091830091c000b1c000918000418000908000414000100000a0000090000080000070000060000020000050000040c0 5 6 13 (.L 9 0x200000a08100a08000a00008928100928100a240000004006140 0 2) (.L 3 0x5000006141006140 0 5)), by decide +kernel⟩

private theorem c1m4_12m4_1_8_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 8 7 :=
  ⟨12, 0x893849384a318a31b935a9311938a3211a297a296a299320, 1, 0x2420090402c82cb24a, 0x8400, (.X 23 0x24100100604100118000900018004124100128424100424000904000808000428000b00000900000100000200000a0000082430081800011800071800001800001400040c0 0 11 6 (.L 8 0xa0000092810092800000052022c100b0800802c100b000 0 10) (.L 3 0xb0400402c100b000 1 11)), by decide +kernel⟩

private theorem c1m4_12m4_1_9_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 9 6 :=
  ⟨24, 0x472097388731683108244831972197356829732017381831083118298321682487209720072387219824672057200722, 0, 0x602018040, 0x0, (.X 91 0x15000140000425010025010025005150810025400885410c91015000410155014004411404410c04415400810085400050000000c05402011480010c80012031411050c10010810ca2410110000150000100000140000080000012010080000422010022010050c00081400011400055000051000052c000c2c30093000090c000614000a2400094800091000080c000718000204000804001448301550000200000a2400022000021c00170820170420173800025400114000154000020400080400071800155000055800110000020000150000100000010000140000004c000948000910001110001010000f10000e34000a3000093000052c000a0c00090c00080c00070c00060c00050c00040c0 5 17 2 (.L 9 0x40c01100c10100c00040c04110c11110c10110c00c5441011140 3 4) (.L 9 0x5500501141001140005500040141500141005000011141011140 20 5)), by decide +kernel⟩

private theorem c1m4_12m4_1_9_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 9 6 :=
  ⟨32, 0x835492418380931093079310823092993211929193198217929a8218320a835493198316931483848207838932019307820a924a82098200924682058200822, 1, 0x6c201b0402da28b3cc, 0x7400, (.X 176 0x4d818104d3c144d3c130d3c12cd3c100b30134b3014d66414d660100648048518131d0010194804856414871412ce6814801c104e34144e3412ce3413153c168e00134e0011c200164200128200134e4010503812d03814d12c13912c100108140108155340101344001340000e4c144e4c140e4c12ce4c14144c14d44814d75810404010804012c04014804013117414d91810002c00012c10016400136400190800195800195400193400191400001c00000800002c00074800051000004400007400006800004000003800003400004800071400071000010800000800070800022800012c000b2800006c000164001440001448001918001908001914001938001130000b04200b1c200b0820112c00086c300920001970000f54000f34000e3400175800157030175400144c00174c00010000001c000144000044001f6400136000007400117400097800136800006800144000014000004000131800191800181800173c00113c000130000030001130001d3000197000006c000108000008000708001008000714000614000138001338000038001138001938001a3c301a34301a3800103800012c00002c00112c00102c000c2c000e2c001758001358001958001858001754001354000f54000c54001654001448001348000048000748001048000034001134001034000f34000e34000028000c28000228000b2800092000071000061000051000000c0 18 25 34 (.L 19 0x101804131811994c10136400105404d06414d94015594010101804121810131801924c10194000134800064804126414d9481199481019480 6 16) (.X 17 0x4e64100e64140e641001641401641381641001640019400019380040641400641380641000640019400012641412641019480 13 1 18 (.L 14 0x234008034135008101008008d401000340010340019341419341019340002340641341081341001340 13 2) (.X 11 0x3013c100f2c03cd2c13cd4410013c001134000b3403cd0414413412c1341001340 11 12 10 (.L 19 0x2802930010130004da00100068001328000028000a6814da28101a28101a28000000428c00100f3000113013d130101130044b30100c2c0 10 0) (.L 17 0xb2802d32810132c00130004da00100068001328000b28000a6814da28101a2812da28101a28000000400f3003cb30100c2c0 10 11)))), by decide +kernel⟩

private theorem c1m4_12m4_1_9_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 9 7 :=
  ⟨21, 0x792948204931a838082393217924a924a82098209821a821a83598311929793183201838782068200822, 0, 0x6c201b040, 0x0, (.X 109 0x11400001400421410021410021401470810021c008e1c100140001000004e40100e40128634114004128640114640118a24100d24024c34124b3010071411c00811820010010810103804043810043800073801003811c03812890012c024120024100400000200000700000024000020000014000038010138100138128f18124f1810003800423811023810023810022c100a40000440001018001014001030000f18000024000c2c000f48000a00000a24000a2000013800010800020000023800022c000548300714001428000d28000f2800011000130420130820044c000440000108000408000f4800021c000d18000f18000a18001018000218000100000400000200000700001044000d30001030000f24000a24000024000138000438000238000d2c00022c000c2c000a2000072000002000092000071400061400001400040c0 0 16 9 (.L 7 0x10140141401001400010140040401140401010000 5 16) (.L 16 0xa20028d20100d28000d20028934120934100d24034624100624024018118a00100a000006000290001190001010000 8 10)), by decide +kernel⟩

private theorem c1m4_12m4_1_9_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 9 7 :=
  ⟨32, 0xba291a300a31b9384a31b9358938b92149381938492093207a311a3109237a24b9208920ba24a9200a30a3204a24a921a931a3218a311a298a29792069200922, 1, 0x78201e0402c564b6d7, 0x8400, (.X 209 0x5540c11405412043415d36c15536c16c00416c050101834061034101514014a54154028100a1400002806004012900010100000014010474c15c74c15474c15054c10106006024015c66c10140c05070c15870c15470c10155c11d55c128b0010100006420014020014420011020010010816010812113410401c15c01c15401c16da0014da0010da0010005401d504161504100154101a0c06880c108060168060140c3412061016061010c61011886016c76814c76810c76810071415071412871410145411d454129454161454159454100844000744000144000244000d4400114c001110000f44001d44000f30000d30001274300648000610001460000160000260001854001810001004001908000108000e3000195400015400066c001b4c00131400001c00002c00005000000800006c00006800004c00005400001400006000150420150820153820145400074400074c00056c30054c30071400070c00060c00002c00190000001c00007c000818000050000750000648001028000028000728001428001e2c300a7800100400000400070400140400190800100800000800010800086000006000066000146000016000026000195c00005c00075c00065c00145c00015c00006c00076c00066c00146c000758001458000868000068000768001868001b68001034000834000f34000f44001d44001c44000d4400004c00074c00144c001b4c001a4c001954000054000754001454000a54000154001854001754001654000014000714001414000a14001314000810000710000610001210000210000d10001110001030000f30000e30000d3000002c000a2c000a2400080c00070c00060c00050c00040c0 4 24 2 (.L 16 0x1a34034868101a0c02046810c468121a1010da10100834001a34021834169834101834001a100344601698101018100 13 26) (.X 16 0x74410474410014411c14410074400014401c04410404414441c10004400071004440011c0101000100018101018100 19 1 9 (.L 9 0x24c00804c10004c00114c10024c00114c00814c14414c10014c0 19 2) (.X 11 0x5c16c16d350101b5406d35410016c00144c00135406d30415014c15414c10014c0 21 23 10 (.L 24 0x150c05590c10000c00c50010195400190c00001405456410c56410191415591410191400000046570010d65410176c00145c16d45c10145c05155c16575410165400150c0017540 3 21) (.L 12 0x150c05590c10195400190c05456410c56415591410191400000040176c06d55c1017540 3 21)))), by decide +kernel⟩

private theorem c1m4_12m4_1_f1 : Ce 10 33 2 7 270451474466610 Gc1m4_12m4_1 10 0 :=
  ⟨33, 0x73507381831582448245720472007230831083018308720832097208321672017389735972173208731683107229829182998244831583187210829582968294829, 5, 0x6cd09b3406885da0d76112986ca6084180df24134908d, 0x54021006650910016508, (.X 308 0x44d08100d08000000565550110d44104d44121570134c1411c01014502811c800171920128d6c130d6c134b1812907017545c11d45c15545c100f0401c11013c404100d04044c04134c0413cc0415ca38141f5c15ca7c128d68130d68110364108364104364100364171a44118c28114c28104c2814d44014505016d050169050144e10134e10128e10120438104438171a6c11080c10880c10480c10080c16400411c00410c00417551c15151c17151c15951c120754138a3c134c2c12965015545810107004147015d47012135415154c15476411191c10591c10191c14165c129758175b44104b1411122010522016484812194c16194c12000816400810c008114600144d4016cd40168d40170d4010190400190000084c000864001164000d64001b6400196000191c00191800195000191400194800196800197000193000191000190c00190800194c00085400195400075400154c001960000800000700000300000838001138000d3800115400116c001168001d68001b6800075c001e60301e4800060000061400050000062c00052c001128000d28001b28001f28000a40000a18000a3c000a14000a68000a30000a58000a38001a44201a6c200d68000d70000d10000d38001550001570000a5c00175800084800064800121000120800120400165c301458000530000c04000b18300b14300c2c00144c000a3800043800084400117400083400113400116c001d6c000d6c001128000d28001b28001f28000864000d6400196000081c001d1c000d1c00191c001140000d40001b40001f40000a40000d18000a18000718000854001154001d54000754000a3c001150001d50001b50000a50000750001050001550000878000d14000a14000714000614001980001d5c001f5c000a5c00105c00155c00145c000848000648001e48000868001168001d68000d68001b68000a68000768001068001468000870001170001d70000d70001b70000770001570001470001770001a70000830001130000d30001b30000a30001930000630000f30000530001a30000810001110000d10000a10000710000f1000121000080c00190c00180c00070c00040c00080800050800120800040800030800105800155800145800175800084c00074c00154c00144c000804000704000504001204000c04000404000304000204001138000d38000a38001038000f38000438000138000d2c00062c00052c000c2c00012c000a240008000007000006000005000004000003000002000001000 6 13 13 (.X 35 0x9244144d48168d48144d04108034104034101b3003056c101114001b14045a1416da1416da30100568001268001a30014668148668130668101148014644148644100d14000d48000d00001118001b18000668014634148634100634144d1816cd18168d18100d180 1 25 32 (.L 114 0x83802033810033803970c10170c05df0c101f0c00000450c77c10d838101f1c07d71c10075c00170c01d95c10d95c120e4010183800103806133814133810133803844c10044c01014c10084004132011084c10484c11024c10084c02004c11004c10804c10404c10024c00130000854c10054c10054c001304001338014a4c110a4c104a4c138a4c14d52812975411d55c10155c05ca54155428100a54000a50000a4c00195c05592815192814d92815ca64100a6400195c028e6415ce64100a4c02814c140d20100834021234148234135120135108120444108444101110010144110844108844104844100844045a20100868021268120034101938038f6414d914100d0003590014d900100d48001268035948169948101108000d0804590813590814d90810193c00191400194800190800190000110402816413c16411416414816410816410016414590414d9041019040 14 8) (.X 31 0xa64028e6410170c05ce0c100a1c028e1c10082800085c028e2015ce2011c83810c83810083800193800033802073816473810c73810073803841c10071001d31013840c10040c00044c01d91010d91014d9101101641381641019040 28 16 25 (.L 79 0x1164064a44101128045b28100008429b64101b6406ca64101b2804452816c528164528100a14015928101914029a64115a64114728100714029a1c115a1c101968000768045a2816da28164a6811ca68100a6804462816c62816462811c628168628100a18014664129918101918028d64118d64114d64134c6416cc64128c64168c64100d64001930034a64130a64164830100830030a20118728100718064734128d1c118d1c114d1c100828000a64000d1c020728164728134a1c100a1c02971c10075c01c35c10170c05df0c101f0c00000455d61c10075805901c100840000740021c4011dc401010700 25 17) (.L 64 0x1070070840100840000004400870041720171720101f0c00085c07d70c10000c40c77c101f1c00170c07d71c10c75c10075c05ca1c11d55c100a1c00155c01d52815ca54100a5405512811dd5c155d5c101128000008401d5c001b2805ca74145d2816dd2811dd28155d28101d28075a28100a68045c28175c2816dc2811dc28155c28169c2814542817542816d42811d428155428169428171428175c5c11dc5c155c5c129770100a50029050100a70001770051c4012907015d0701010700 28 16))) (.L 9 0x508008d14100d14000d08014034100010400d00000634100d180 2 5)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_12m4_1 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : i + 4 ≤ j) (hc : n = j + 4) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_12m4_1.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_12m4_1.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_0_3 H0 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_0_1 H0 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_0_2 H0 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1m4_12m4_1.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_1_3 H1 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_1_1 H1 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_1_2 H1 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc1m4_12m4_1.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_2_3 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_2_1 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_2_2 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_2_0 H2 o o'
  have H3 := snoc H2 R2
  rcases Nat.eq_or_lt_of_le hb with hb | hb
  · exact gf e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_f0 H3 rfl
  have R3 : Tru n d b i j (Gc1m4_12m4_1.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, i + 3, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_3_3 H3 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, i + 3, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_3_1 H3 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, i + 3, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_3_2 H3 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, i + 3, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_3_0 H3 o o'
  have H4 := snoc H3 R3
  have R4 : Tru n d b i j (Gc1m4_12m4_1.getD 4 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 3 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_4_3 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_4_1 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, i + 3, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_4_2 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, i + 3, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_4_0 H4 o o'
  have H5 := snoc H4 R4
  have R5 : Tru n d b i j (Gc1m4_12m4_1.getD 5 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 3 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_5_3 H5 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_5_1 H5 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, i + 3, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_5_2 H5 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, i + 3, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_5_0 H5 o o'
  have H6 := snoc H5 R5
  have R6 : Tru n d b i j (Gc1m4_12m4_1.getD 6 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, i + 3, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_6_3 H6 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, i + 3, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_6_1 H6 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, i + 3, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_6_2 H6 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, i + 3, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_6_0 H6 o o'
  have H7 := snoc H6 R6
  have R7 : Tru n d b i j (Gc1m4_12m4_1.getD 7 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 3 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_7_3 H7 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_7_1 H7 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, i + 3, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_7_2 H7 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, i + 3, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_7_0 H7 o o'
  have H8 := snoc H7 R7
  have R8 : Tru n d b i j (Gc1m4_12m4_1.getD 8 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 3 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_8_3 H8 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_8_1 H8 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, i + 3, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_8_2 H8 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, i + 3, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_8_0 H8 o o'
  have H9 := snoc H8 R8
  have R9 : Tru n d b i j (Gc1m4_12m4_1.getD 9 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 3 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_9_3 H9 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_9_1 H9 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, i + 3, k, k + 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_9_2 H9 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, i + 3, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_9_0 H9 o o'
  have H10 := snoc H9 R9
  exact gf e [0, i - 1, i, i + 1, i + 2, i + 3, j - 1, j, j + 1, j + 2] (j + 2) c1m4_12m4_1_f1 H10 rfl
def Gc1m4_1_1 : List ℕ := [92405466518032]

private theorem c1m4_1_1_0_3 : Ce 8 0 2 5 281440416720178 Gc1m4_1_1 0 1 :=
  ⟨19, 0x7624652146297521062405220630163046316531753563211631632046241629153806290538, 0, 0x483092040, 0x0, (.L 69 0x518014b1811832c100518018114100114014204100b0c00010801812c10c12c108b04100b0400010802cc04108c04100c04005230100c4803004810004804810010c22c10402c12c018104d30130008100018000118118304100134030d00104034108b30100118000c48000718000034000c34000a1c000f34000f4400003000002c000c2c000a24000004001204000008000c08000b08001140000f34000e34000034000c34000b30300b14000114000214000a1c00011800071800092000010c00020c00070c00060c0005100 6 5), by decide +kernel⟩

private theorem c1m4_1_1_0_1 : Ce 9 2 3 6 281444729517635 Gc1m4_1_1 0 1 :=
  ⟨26, 0x76418645263017402740573486308734843074300740863107340632174127417431574116307631273957391739164807390648, 0, 0x543095040, 0x0, (.X 129 0x40f0c11c014100014000f0c01430013c00c100b4004162c10000c02c35811d60c10160c14110c10c24014120414120810110c00d64410020c01c20410c10810000c00d20010024800964810164810164800164400160c00010802c15814815814415810c158109604101604000108058f04108f04100f0400523c100f4805804813c04810004804810011c61410534410d34415812c10c21c10405810c25811c41411841410403c108c3c100c3c10524c10d24c10963c12c314100b04000a2c300a24000510000f48000230000030000824000810001344000f30000e3000192000196000163c00161c000b0400071800014c001608000f08000708001600000f0000070000010000075c000638000148001348001644000144001344001640000f4000014000024000155830153c301540001240001140000824000a24001050000b0c00010c00130c00020c00120c00110c00100c000f30000230000030000e30000d30000b14000114000614000a140009140003140008100007100006100005100 3 7 13 (.L 29 0x174005cb40100b4004012c100b0400014002d70414170410015c00174000075c20071400015c01411c15c704114704100b5c00070405c72c104b1c100b1c02c31c100b1c00070c02c51c10c51c10071401431c10070c0 16 23) (.L 3 0x74004031c10070c0 16 7)), by decide +kernel⟩

private theorem c1m4_1_1_0_2 : Ce 9 1 3 6 281444729517635 Gc1m4_1_1 0 2 :=
  ⟨19, 0x5734573976315741873474312741743027408739863107400632764186452739264817391648, 0, 0x543095040, 0x0, (.X 56 0x2ce0c12ce04138028130028100c18030118100118000e0002800411800413810010c228100c00000130128718104330100018000718000a1c000a00000a18000818000c04000b08000a1c300b28001020000d30000e2c00122c001044000f34000b08000d30001020000f14000e04000b04000c04000e0c000b0c000d0c00020c000c0c00010c000b28000228000a1c000200000100000a000009180008180007180000180005100 0 10 21 (.L 19 0xb2802cc28100c28030328100b3003012c100b0402c204100204000328008a0410c128100c28000128030628104628100a18018028100a000 10 11) (.L 26 0xc0c030b0c100b0c02ca0c100b3003012c10c12c100b0402c204100204004a08100b0802ce08104e08100e08000128000328008a38104e2810ce28100e28038028108028104028100328000a000 3 12)), by decide +kernel⟩

private theorem c1m4_1_1_0_0 : Ce 10 5 4 7 281449042315092 Gc1m4_1_1 0 2 :=
  ⟨24, 0x84407420850185038506844984497552850854097418741875128446851285168493851854138492849275818491758, 0, 0x603098040, 0x0, (.X 82 0x3910c15954410154405404413c04410004404410012800410164404415813c120128710128c1c10160400405813c31012031010145410403c12851010cf2810165413d55810c23c100804000710000620300614000510000724000914001544001558000f58001600000e28000b24000a3000153c001758001558000d5800155000080c001500000f0000160000140000034400135430133c301350301338000f38001238000338001138000f08000308000804000304000004001104000b40000f28000728000028000e28000d30000730000a30000724000b24000a140006140009140008100007100003100001100006100005100 3 15 15 (.X 13 0x28f10100838038f20100f20000f04000f1000033802033c10433c11033c138f0c128f0c100f0c0 10 15 15 (.L 13 0x828020128100828000128020328104328100328020e2810ce28100e28038f28104f28100f280 10 8) (.L 14 0x32800c82810082802012810032800012802042810c428104428100a1000cf28110f28100128000f280 10 3)) (.L 10 0x1604058f04100f5805913c10513c100f44000f0404433c10433c100f0c0 1 22)), by decide +kernel⟩

private theorem c1m4_1_1_f0 : Ce 8 1 2 5 281440416720178 Gc1m4_1_1 1 0 :=
  ⟨26, 0x6247521053875387624052363216521462475201631063065201630632075354520462953200629052215380631463116296531, 1, 0x481112197, 0x1000, (.X 189 0x540014a40100a40040d28100a34028034100d0003490010090000022414540410112c100908014724108724100724138d5410544010070801c808134c3811584810526014945412d550145550101100000744100b5402d05410554016053812ce1411c944148650141418134b3015540c14140c10081c01c02011c00811400812020010c200101110044b1013855c14811810c60412cd40160528154848150848118848104848144710100308000300000b5000095000155000142000141c00141800144800144400144000140800140400140000150c00140c00144000064000100400153800091400055c000500000f0c30133c001520000818000804001534000d40001544001140001104001804000a14000e14000714000560000508000500001308000808000934000944001260000e14000e30001214000b10000c38300b30000308001140001400000800000200000b54000b3800155000152000091c00141c000918001518001418000818000a48001548000848000648000b34000934001534000e34000b14000a14000914000e14001914000714000a60001260000560000b44000944001544000744000b1000071000150c00140c00060c000b40001540001440000640000d4000114000133c000e5c00055c001458001308000808000708000508000308000904001504001404001304000804000604001204001104000304001004000f04000b30000e30000d30000b00000a000009000008000007000006000005000004000003000002000001000 16 10 15 (.L 61 0x50800891410091400050802541410941410140801475010875010095002405011c05011405012461412411410090402400411400410091800010002401811401810460010060000051810141c00140000061400050401c550100550119414105414101414015850101460051560161250101560061254101548001448055048151048101560001460055060151060101414000614000504051014119014105014160540101240000540048a40114a40160a40100a400 2 5) (.X 54 0xc63815ce1810c61413850c10d43811955c10061401951410155c000e18000e40014e5415ce5411953810d538141538101538038554154b14100e50000b1400151400050c03855012d41415541410d414100e50001414039850115850144b0011400c100b0000110002d00014500010030002d40014540010d400141400101460001400014a50160a50100a50100a50001840001000051028160a40100a40100a400 3 6 9 (.L 13 0x110004410010110400010004440410040410040400000040065c05ce18100e1803831810060c0 0 17) (.L 36 0x34004180c10180c00c66010066000184001816010c160140160101804060504105214101214048614104640100504004314100340014e0c140e0c10061400066000064000c638114e18160e18140e18100e1803971810065c00000050461010030400460c10061000060c0 16 3))), by decide +kernel⟩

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
lemma Vv_s : ∀ g < 3, ∀ s : Bool, (s = true ↔ Vv (4 * g + 0 + (if s = true then 1 else 0)) = 1) ∧
    (s = false ↔ Vv (4 * g + 2 + (if s = true then 1 else 0)) = 1) := by decide +kernel
theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro n N hn d b K W bd rev tri anti isl fit full i j hij hj branch x y hxy hc
  obtain ⟨branchL,branchR⟩ := branch
  have e : Env n N d b i j x y := by
    refine ⟨bd, rev, tri, anti, isl, fit, full, hij, hj, hxy, fun s k p h1 h2 h3 h4 h5 => ?_⟩
    obtain ⟨u, v⟩ := hc s k p h1 h2 h3 h4 h5
    have q := Vv_s (if k < i then 0 else if k < j then 1 else 2) (by split_ifs <;> omega) s
    exact ⟨fun h => (u h).trans q.1, fun h => (v h).trans q.2⟩
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with ha | ha | ha <;>
    rcases (show j = i + 2 ∨ j = i + 3 ∨ i + 4 ≤ j by omega) with hb | hb | hb <;>
    rcases (show n = j + 3 ∨ n = j + 4 ∨ j + 5 ≤ n by omega) with hd | hd | hd
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact c1m4_0_0 e ha hb hd
  · exact c1m4_0_1 e ha hb hd
  · exact c1m4_0_1m4 e ha hb hd
  · exact c1m4_1_0 e ha hb hd
  · exact c1m4_1_1 e ha hb hd
  · exact c1m4_1_1m4 e ha hb hd
  · exact c1m4_1m34_0 e ha hb hd
  · exact c1m4_12m4_1 e ha hb hd
  · omega

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3.sol
