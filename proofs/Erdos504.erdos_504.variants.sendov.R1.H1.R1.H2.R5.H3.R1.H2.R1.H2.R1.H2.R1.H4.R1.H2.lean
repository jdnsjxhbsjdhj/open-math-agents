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

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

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


def Gc1_12m4_1m4 : List ℕ := [129767388074512, 167155077272081, 129754502078720, 134204071346178]

private theorem c1_12m4_1m4_0_3 : Ce 9 128 1 5 280956425495841 Gc1_12m4_1m4 0 4 :=
  ⟨10, 0x4620461436194619752565214621452836213528, 0, 0x203088040, 0x0, (.L 38 0x61001091810091800091001832411032410090c02480c10080c02000c10000c00c70010001c00011c10c92012431810c22410020c00c00812020010031c10000c00010c11c10c10022400022000092000020000080000060c00031c0000040003040007040006100003043003100005100 4 6), by decide +kernel⟩

private theorem c1_12m4_1m4_0_1 : Ce 10 272 1 6 281029708379681 Gc1_12m4_1m4 0 4 :=
  ⟨11, 0x37195628471446255721862576214721462837213628, 0, 0x203088040, 0x0, (.X 43 0x1c32410081002422011022010032400021002420c11c30812030811030810030800032000800c12000c10831c12431c10031c10030000010c100a0c100a0000c12810012810c22412022410070c00022400030400022000092000032800012800020000090000010000080000071000031000021000060c3006043006100005100 3 7 22 (.L 14 0x80000072010072002021c10070800070000891c12091c10091c10072400831c12431c10070000070c0 0 8) (.L 13 0x80000072010072000070002021c10021c10070800841c12041c10071000031c11031c10070c0 0 8)), by decide +kernel⟩

private theorem c1_12m4_1m4_0_2 : Ce 10 264 1 6 281029708379681 Gc1_12m4_1m4 0 5 :=
  ⟨10, 0x5714572047195719762186255721562847214628, 0, 0x203088040, 0x0, (.L 36 0x52001462010062000052001832011432010080c02090c10090c02400c10000c00070c10001c00011c12031810c22010020c02420010c00810000c00010c10010c00090000061400000400070400090800000800092000022000070c00060c00030430050c00010c0005100 8 5), by decide +kernel⟩

private theorem c1_12m4_1m4_0_0 : Ce 11 552 1 7 281102991263521 Gc1_12m4_1m4 0 5 :=
  ⟨12, 0x682148195725872197255814671057105821572848214728, 0, 0x203088040, 0x0, (.X 48 0x1841410041400041420040001030010001400031410030000ca00124a0010002800012810031400c41412441410032811032410062002041810042001032010031000c21010030800c00810030000010c100304000610000600000100000400000328000128000320000420000b0c300b04300b20000324000a2400082400081c0006140004140000140004080000080 9 3 24 (.L 13 0x6240180241006240000240184241004241004240188241108241008240003241203241003240 9 6) (.L 14 0x6240180241006240184241004240000240185241105241005241009140103241143241000240003240 9 6)), by decide +kernel⟩

private theorem c1_12m4_1m4_1_3 : Ce 9 8 1 5 280956425495841 Gc1_12m4_1m4 1 8 :=
  ⟨21, 0x61936147210621005280614062005128511751146196511751065104510521035108614852576147525, 0, 0x243089040, 0x0, (.L 92 0x1224024b4812c148101224004048124048100100001200004300148300100b04000b4800030000432c14832c100b0c100b0c00030002cc0c100c0c100c0c00d430101430030d5010402c101434030d0c15033410033403450c100b3010c22c10031400d01410cd3013020014880c12010c14810c10cd40130d0810c23410080c00143000081c001034000c34000534000234000718000e34000848001138000418200510000534000e34000718000804000b3000084800014800080c00140c00010c00120c00114c001014000314000b00000100000c00001200001138000b08000c08000308000008001034000c34000534000f34000e34000234000b30200b24000024000a2400081c00011c0007180005100 9 18), by decide +kernel⟩

private theorem c1_12m4_1m4_1_1 : Ce 10 264 1 5 281025144972577 Gc1_12m4_1m4 1 8 :=
  ⟨20, 0x6206210361405285210351005120614951175114619061965114510751065108614852576147525, 0, 0x243089040, 0x0, (.X 74 0x28220100d1400050003421412821410021410021400022002820c114308120308100d0c000308034f0c108f0c10033c00c23c11c80c128320108320100d1400c23411423410402810c228114228108314120314128b3410c114120114100314000520000510000610000d28000d3c000e18200f38000d08000d2c00001c000d4c00124c000d3c00033c001244000f40000d2c000a2c000d08000a08000308000f08000304000314000114000320000120000520000f38000a00000200000100000d30000a2c200a1c00031c00091c00081c00001c0006100001100005100 2 10 7 (.L 23 0x51c01ca1411412810051c01431c10031c01c00c11c300100300000a0c100a0c000a04000a1400c828104828114828100a2000c228114228120228100228100a04000a080 7 5) (.L 18 0x51c01ca1411412810051c01c01411430011c300100a04000300004328100a0c100a0c000a1400cd28114d28100d28034228100a080 7 5)), by decide +kernel⟩

private theorem c1_12m4_1m4_1_2 : Ce 10 136 1 5 281025144972577 Gc1_12m4_1m4 1 9 :=
  ⟨21, 0x751176149650951186198511852896190619062036146210651146190512052852109614952586148525, 0, 0x243089040, 0x0, (.X 102 0x20f4c140f4c14c13c12110413d104141104140f4c100144044204100108000f4c008f04140f0414c13c100838020138104f3812124c12120414c148100148004f48140f4810010800430810013c000f48000f38008f0c10433c14833c13833c10033c03d10c10034400cc4410113004423010023003c20c14020c13030814460c10031800030801840c10840c14834c10c23c10031000c610104f4014cf4010403c14c03c14830410014c10c24410c21814460810060800113000061000030400111800062c00012000112000113c00083c00034c00014c00084c000308001108000608000f0800144420143c200850000348000148000848000f48001348001140000840000f40000240000100000f00000338000138000634000330000b24000a2400081c0003100006100002100005100 16 8 33 (.L 13 0x103803834010034000103800c14013814010d2401001400012400048401488401388401008400 14 16) (.L 8 0x134004d24010134000124004c8401488401012400008400 16 19)), by decide +kernel⟩

private theorem c1_12m4_1m4_1_0 : Ce 11 648 1 5 281093864449313 Gc1_12m4_1m4 1 9 :=
  ⟨21, 0x761485287511461905280620361462100614a51185110512521095118619651106199614952586148525, 0, 0x243089040, 0x0, (.X 74 0x14404104018150c1811c21010021002820c11c20c11820c11030810032400030802480c10880c10402815002810c22810032000c92010015014c15010c22410c21c150f3011cb24100f50000f24000920000908000a08000a1c00091c000a1400051800092c00072c000004000150000f3000010c00140c00014c00144c00034c000028000f24000c2400122820121c20122c201214001114000114000a14000320000920001020000a1c000f34000e34000018000c18000a1800051800092c00072c000308000a080009080008080007080006080001100003100005100 7 3 6 (.L 3 0x91c02431c10031c0 7 9) (.X 22 0x18a50100114001428014a04118a04150128101314014a4c15014c12814c104a4c10012800132800432814c32810032802870c10031c00c41c10071001031c10031c0 6 10 19 (.L 14 0x11800531810131804c31810011800031800541810d41814d418101418004a18150a18100318000a180 6 1) (.L 13 0x131804c31810031800131800c11814c11810011800451814c51810051800ca18114a18100a180 6 19))), by decide +kernel⟩

private theorem c1_12m4_1m4_2_3 : Ce 9 128 1 5 280956425495841 Gc1_12m4_1m4 2 4 :=
  ⟨15, 0x52875254621761465214614651045113511451035103614461936195210, 0, 0x182006040, 0x0, (.X 81 0x50c00040c014a0c110a0c100a0c02800c100a0c00c428100a10010928100a2402452812801410011c01ca04118128100128028004118814100a1401ca30114c2812801011c230114c08114008100c08000c14000008008030114030104c00108c00100c00000130118130128c0410c414100a1c014a0811c22811052410081400091400091000051000001400041420001000000c000814000c00000c04000004000c08000008000c28000028000128000228000038000a34000c1c00011c00021c00082c000814000014000a14000914000010000a1000091000051000081800011800021800071800000c00050c00040c0 6 5 11 (.L 17 0x218008a18118728100a1c028c1c100718000718300c1c00021801c630108c18100c18000a180305181085181285181005180 6 2) (.L 17 0xa1c00061c20041801c628110a18100a1802831810060c00c41810041801091810091800060c02451811051810c5181005180 7 10)), by decide +kernel⟩

private theorem c1_12m4_1m4_2_1 : Ce 10 272 1 6 281029708379681 Gc1_12m4_1m4 2 4 :=
  ⟨16, 0x3611862536254714062837214628572137145628762147213610471937196210, 1, 0x182006040208188109, 0x5400, (.X 115 0x24b14118b1411c50413c11410011401c00411400410c00412431c10440012840010ca0411c810100810100a0c000a0000c228100228100228028408100b0800022000021400021002c008120008114008110008100b0800020c00020002c40810c40810040810400c10800c11400c11000c100b1000071000040001440412c11013c11011c11010011012c52011c52010052010071400401c12001c11401c11001c108428104a1010012c00402c12402c11802c10090c000c0c000110000a10000810000d1400051000090000070000060000030000012800022800013c00023c000b24000930000b20000220000134000f3400091c000b18000918000114000b14000214000914000828300810300814000e14000d14000614000110000b10000210000a1000081000051000090c000c0c00070c00050c000100000b00000200000a000009000008000007000006000005000004000003000 0 9 2 (.X 27 0x34118100118000f1800061400441810841813c418114418100f2400091400061000842413c42411c42411442411891010021800091001890811022410022400091000802411c0241140241100241009000 9 15 11 (.L 29 0xd18018534100d14034f14118f14100f1403c71410013c03c70410431c10071401c31411c50c100f1c00010c00050c01c33c104f0c114f0c100f0c00cc3c100f30000f1c000f1803093c11c93c11893c10c93c100f240 6 13) (.L 15 0xf1401423c10023c00843c100f1400863c11463c11063c100f18000f1000893c11893c11493c11093c100f240 5 15)) (.L 17 0x218008b18100b1800021802c81810881810081800000041892c100910010a24100a2402c024128024110024100a240009000 6 2)), by decide +kernel⟩

private theorem c1_12m4_1m4_2_2 : Ce 10 264 1 6 281029708379681 Gc1_12m4_1m4 2 5 :=
  ⟨12, 0x721107198625372157213628062856287621571947196210, 1, 0x182006040207108206, 0x5300, (.X 27 0x18b2010070800020000801c12070010870010070000011c10031c100400000b2000081c000b18000704000b2800070800072030070c00090c0008000007000006000001000005000004000002000003000 6 8 10 (.L 9 0x2000004081004080004000087101007101007100000004008180 0 2) (.L 3 0x6000008181008180 0 6)), by decide +kernel⟩

private theorem c1_12m4_1m4_2_0 : Ce 11 552 1 7 281102991263521 Gc1_12m4_1m4 2 5 :=
  ⟨12, 0x821108193728072838216821972587216728581948197210, 1, 0x1820060402060c81c9, 0x6300, (.X 24 0x1c10010040410011000070001000411c100124b1c10000c000b1c000b24000704000218000b2800070000090000010000020000080000011000061c30061000051000001000000c0 3 0 26 (.L 8 0x90000072410072400000051820c10020c00800c10000c0 0 9) (.L 3 0x10c00400c10000c0 3 1)), by decide +kernel⟩

private theorem c1_12m4_1m4_f0 : Ce 9 128 1 5 280956425495841 Gc1_12m4_1m4 3 0 :=
  ⟨30, 0x751145103510852575256521052836140620852885114621051206147510461436215210651165104619861462100513851006216211061936197614, 2, 0x24868901918930604c, 0x87014302, (.X 225 0x111004571010171001035c10170c05cc0c101c60061270160d70101c48071b4810186c001b48060d6c148d6c100d70000d6c000c0c070c3416cc3410cd30100d30000c48034130148130100c0400000052c600169834131834145834108028154a0010030410070001cf0014532c108b4c104b4c10020c14d16811892c10892c10092c104b6410040c15ce2810061013184814584813115414d15415d15415d638100c24031824145b70161b7012421812860811061411480015c758168c6c144c6c160c6c11ca3c118124108124100124104d4813875413075412875414551c100d18001c18000a18001818001b1800081800121800061400060000061000040000040c000308000300000604000204000100000c4c001308000d0c000d04000d48001204000d44001a44000c44001500000d18000918000e00000a0800134400116000115c00116400114800116c000c18000b64000b1800123430184800181800115400151c001218000610000608000604000614000304000a00000d68000e70000d30001a30001c30000f14200f28000e28001c28001a4c000c4c000b4c000d44001a44001c44000c44000b44001344001d4c200b74000d60001a60001c60000c60001160001a6c001c6c001b70200c6c00116c00186c001a5c000c5c00135c00115c000b24001824000e58000c64000b64001164001864001764000d20000c20000e54000c54000a54001154001754000d48000c48001148001848000f1c000e1c000c1c000a1c00111c00171c00161c00151c000818001418000814000614000d0c00040c000b08000a08000908000808000608000408000308000d04000b04001304000904001204000304000204001140000f00000e00000d00000c00000b00000a000009000008000007000006000005000004000003000002000001000 0 23 35 (.L 89 0x1218049b18101b1800121806d11814911810116c06cd44118d44101148035c44149c44119c44101c4407064416da18101c1806981817181814581816d818101a6c06cd68118d68100d68000d44068634144634160d18148d18100d18034c18168c18144c18160c18148c18101a18000c18001818069118131118161118134844100d20018830134c20144c20100c20031120101120045320101a1800111802064c16931814531810131801884c10132004da20130034101a2000000442004c11804c13404412004411804416510010130000110004d500145500100d00020030118030134c0014cc00144c00164c00154c00100c0000150003170014d7001457001657001557001017000 6 18) (.X 13 0x69720145720145728145738100e5c000a5c03805c12805c12005c10805c1457001657001017000 7 23 18 (.L 32 0x100005900101900000004501a2006932010010000110414530410132000130402024c10424c10130804d108108b44104b4414d120100b4400110800110402c04412004410804410404410110004550010150005570010170000075c10171c0 0 1) (.L 57 0x1900000004501a2006932010132004d52010085402055410151401445410151005511010111001024410132002024c14530810130800110801025414d508145508101508055708101708008a5c12805c101108008a44100a08045528109528100a5400150800170002805412005411405411005410805415d500101500065100155100128e54100e54100e54055138100e44000a4400110003874412874410074410111c04571c10171c0 0 25))), by decide +kernel⟩

private theorem c1_12m4_1m4_3_3 : Ce 10 256 1 6 268935080474145 Gc1_12m4_1m4 3 5 :=
  ⟨30, 0x962807207210861196115719061337149714961087148610572176215714962576108625361006286210071437210721071976117211561046100612, 1, 0x6020180402553894cc, 0x9801, (.X 136 0x44001104000244104244101108045008101008008f4011174c11055c15c06415406411190014400414010810010810890010170000005400004c05d60015560014d60010005805cf58100f58144c0010103c000f0004013c10013c100f0000023c10423c110314104c40108c4014503012ce30104e30108e30159354100b00000b3800012c13812c164038104038108038158d4c10173c00175800175400174400170400174c00171800050c00171400003800003000000800002400060c00171000070c00174400004400001000043000022400040c001718001774000b00001900001c00001714000614001750000f58001c6c00166c00175400165400111c301044000044000b38001938000038001a64201a10001910001810000510001634001004000b04000f04000004000e0400174c000b4c00164c00154c00044c000d4c001250200d48001348001030000b30000030001130000e30000430000130001008000f08000008000e08000d08000108000c08000b04200b08200b24000024000a2400022400002000070c00060c00050c00040c0 12 19 13 (.L 15 0x110404570410174400170404405c10405c10170000195c10176405d564101954064e541015380000004013300 1 17) (.L 10 0x1001130010004c000b4c100b4c00044c02cc4c100c4c110c4c1013300 4 0)), by decide +kernel⟩

private theorem c1_12m4_1m4_3_1 : Ce 11 544 1 7 269008363357985 Gc1_12m4_1m4 3 5 :=
  ⟨38, 0x68190814072597110821072858190819a81468214821a7115821481987113821821138190713a710381408208210371067289725872172104728a72567105814981497108710571047100712, 2, 0x6c201b04021c3486c925d20914c, 0x6400a901, (.X 256 0x4c268174268101a1406861411585c17a26816c12815dd14169f6011587c16977c100e2005813816c138164138120138194e04168e0816801811556011555015d374115460101a1806821816157815d57818957817d578115e5413803017012415812416c124120124194a38130a38168a38120a3810001807820014c200118200174200114200100e0003810013410010810017000413000415800416c00416400415da0010806815173017080015880016c800164800168020124020104020102528038b94100b94128b94104b94118314125558100118170c20158c2016cc20164c20155788170b30158b3016cb30164b3010174c00136400130800137400131400130400214c001348000550001a08001a28000e0000215400151400050c00044820040c000e68001e6800226800173000170000176800165000166c001864001664000b58000b6c000b64001c00000c00000b00001600001b00000064000008000020000068000040001e5400165400155000070c000d04000604000204000e04001a28000a24000a0400103c00185c00226820178800179400257000187c00177c000e30001730001c30000e2c00252c001c58301c6c301c64301c2c000c2c001878001778001f78000c58000b58001e84000c6c000b6c00166c000e00000d00002400001c00000c00000b00001600001b00000e68001868001768002268001f6800006800004000234c00214c001864001f64000c64000b64001664000064000e08001e08000008001a08000608001854001754002254001f54001e54001654002154000e1c200e08200e04200e28000c28000b28002028001b28001a28001774001e74001374000274000e14001814001714001f14001e14001314000614001914000214001514001d14000d24000024001524000a24000510000e20001c20000c20001620001b20000020001a20001920000a2000092000185000175000165000155000055000134800113c00103c000e04000d04000c04000b04000004000604000204000a0400050400090400080400070c00060c00050c00040c0 22 14 7 (.X 17 0x6190017d900100064000264101908008164108e64101904065604165608100e64001608001604065638108e58104e58100e580 5 14 33 (.L 35 0x190400536410136400130406404c10404c10004c001a4c101a4c04dd68101a7406887414c568174568101d2000000040056410456410191403011410011416411414c50410050404c500130014164014104014100014001a14030e14100e14168e14164e14100e140 1 25) (.L 40 0x550050c14100c14000000501d20021a74101a74075e68101e68068078179868168074120074101868068060100550014050161f68179f68101f6806807c16170017d700179700151700101800001700001f00001e0000005006050015c50017c500178500174500150500100014030e14100e14100e140 20 5)) (.X 20 0x2415810160402416c159b04101b28001b04028e6c104e6c12886c12486c10486c101b2002485810485816d620100e6c00162006d638120e58100e580 1 9 6 (.L 14 0x2524095c24101c24024d70100d70000004401b2406ca24102524000a240941241281241025040009040 9 37) (.L 18 0xd00036500102500095c00100d94000d00001c00095c34101c34100d70100d70000004401b2406d62410162405812416c1241009040 0 13))), by decide +kernel⟩

private theorem c1_12m4_1m4_3_2 : Ce 11 528 1 7 269008363357985 Gc1_12m4_1m4 3 6 :=
  ⟨30, 0x3710a71082103814971168190820081468218721a814a71187109710a7280713721007286814a7259725382108199814871108218211671057100712, 1, 0x6c201b040253289189, 0xa901, (.X 131 0x54001504000254104254100254055408100250008b50114e1810c52411520013804814c048114738115318121424114e4c11431c11870c100b5005002c100b0002c10015400411840c12141415000813820011820014c200100108100b0000022c10422c104a24118e10148028104028101454100238000e04000610000738000e18000e14000e54000e4c000e1000005000005400002400070c00060c00040c000a0000004800022c000200000204000b04001c3800107020114000052400054800170000050000080c00004800050c001b5c001108001d08201d04201d34001c3800073800022c000818001118000718000218000e18001b68001948201914000814000714001814000614001700000200000a00001600000850000250000550000050000054001520301454000824000a2400052400002400142400024c000e4c00064c00054c000a48000548000048001140000640000e3c000710000e10000610000d30000204000b04000604000a0400000400090400080c00070c00060c00050c00040c0 9 6 15 (.L 15 0x1504054e04100e54000e04054038104038100e00001238100e48039348101348048a4c100a4c0000004006240 1 21) (.L 22 0x50001460010081400050002091410091410082400090c01491812062411462410c6241006000006240001181241181006140006040149181009181049181006240 0 5)), by decide +kernel⟩

private theorem c1_12m4_1m4_3_0 : Ce 12 1104 1 8 269081646241825 Gc1_12m4_1m4 3 6 :=
  ⟨35, 0x7919b828b91959217921092069214810b8103921b82538107828b8115828a825a811921039148210082898119821b9140813921109210919a8107810a9149810681058100812, 2, 0x78201e04024b60911321e5887d4, 0xba017500, (.X 220 0x2c254155708189b14134710188f04134a10188f6c13570415570411cd5417c05016405017005018801413472c15096417c00413000417800414c00417000413482812820011c20010001000031010150800985416580015406010806010015013dc7c101c7c15d23410123410523413492010223c06cc8813cc88100c88114c88104c8813de70101e70165360134f5c154f5c148f5c13cc78100c7815d54813d548101548105548134b1010050c10021413491c100108134a2c164c4c100d28000c28000b28000a70000a08000a04000a10000a1c000a20000a68000c00001300000200000014000060001754000f5400150800150400151c00154800092000091c00066820060c00040c001500000d54000d4c001254200d48000d00001f64001924001f70001970001e70001b1400021400050c001604000204000504001708001704001f00000c00001e00001900001300001c00001200000200000060001d00000d88002230002278001e7c301e64301e70300c78000d5c000d2c001f64000c64000c6c000d3c001f3c000c3c001e3c00176c20170820171420170420173c001b3c001174000d54001754000f54000f50002128000c28000b28000d4c000c4c00194c000d24001924001424001f70001e70001970000f70000d48001748000f48001548001708000b08001508002000001f00000c00001e00001900001d00001500001400001300001c00000200000c14001614001b14000214000014000a68001960001560001360000260000060000d04000c04001704001604000b04000f04001504001404001304001204000204000004000504001140000f38000d10000b10000a10000610000110000d20000920000d1c000c1c000b1c000a1c00091c00021c00041c00081c00060c00050c00040c0 20 31 19 (.L 17 0x160405a20410220400161400458815a214102214089e14101e14002258001604015678189e58105e58101e58000000401f500 1 22) (.X 7 0x7d950171950101950001470065f50171f50101f500 7 0 36 (.X 19 0xc28104c28130128100128100c28000a04030028104028128404100110004010128730100a00000010000c1c02870011070013001c10001c0 1 28 12 (.L 10 0x1f3c03d47c100f5007c15013c150101f0400140407dc04151c04101c040 15 31) (.L 9 0x200009c00101c00000a70100a70001c08028170108170101c040 0 2)) (.L 21 0x110004d10100d10000110035310105310101310000004504034134b04100b60000b0406152c10552c100b5402c754100d0000151c03470015401c10001c0 4 1))), by decide +kernel⟩

private theorem c1_12m4_1m4_f1 : Ce 10 272 1 6 268935080474145 Gc1_12m4_1m4 4 0 :=
  ⟨33, 0x71496103714861136105610571947197610861076215721371947213721721062104610862506280612961107209625971472110719061306258714761107610721, 3, 0x2482490ce61b3183cc19a406510, 0x980154035302, (.X 281 0x73403501c100f5805933c100f4c001b4c03dc4c16dc4c13dc5814d26c16d04c15923c14d23c101c58001c4c05927014d270100740001c48000f48001b4801d24017104813d04816d04810104c00104804d44014944010105000000051984412190812076415903c161e34144518110518121468101e3403517814154814165413cd30148e30131c6c14164c13164c101068041668131668131070159070139070120750134c28108b30104b30128c2c138c2c124c2c12196814963814d25011c23810023811dd2c119d2c139d2c10d12816112817903413d03412c26812146411c27411827410852016852016452015052010452012061c11461c10c61c10871816871817471814580c11836011436010401412050010c500101114001c1400081400071400061400101400050c00053c00055800050800056800056400056000056c00055000050400054c00054800050000062c001030000c58000c38000c04000c4c000c48000c34000c2400057c000328000800000500000300000c2c000c2800081c00085000066000177c20185c00112800113400071800070c000708000768000764000750000700000f6c001c30001c3c001c6c001030000c3c000c6c000c34000c2c000b74001d2c20027400023800144c00074800144800134800154800036000186c00164c00164800020000010000117800081c001118000818000718001e40001c3c201c6c201c40000814000614001014001c3000203000103000061000051000110c00080c00070c00060c00050c00072c000c2c001c3c00103c000c3c001128000c28001c58001058000558000c58000f58000808000708000608000c08000b08000868000768000668000b68001668000268000864000764000264001a64000774000b7400027400105400154c30154830165400087c00057c001160001e60000660000460000360000a60001c38001038000c38000b38001638000238001d38001c6c00106c000c6c000f6c00186c000850000750001a5000195000035c00185c000804000604000b0400104c000c4c00164c00144c000748001048000c48001648001548000e48001448001348001134001034000c34000f34000a34000e34000c24000b24000a240008000007000006000005000004000003000002000001000 10 8 1 (.X 18 0x53000052c030a1412ca14100630030a1810082c02ca20100334034a0c12032811832810052800032801882811482810c8281008280 11 5 1 (.L 56 0x56c014c6c100c6c06cf30100004430f1410053c03cc14100c3c01533013d33016d330100c4c04c53010054c031c1414dc14101c14014c7013dc3016dc30101c3007123011523013d23016d230170e14101c38071238115238100c48000e4804d21413054813854810054803101413901414d01414901417161414161413161413d614139614101014000558000538040c14158c14138c14100530000538030b14138b1410052c0 27 5) (.L 28 0x33403470c10070c01ce0c134e0c100338000008500824024b20134c1c11c230100730000c0801c630108630100630030b18120524130b1c10052400082c00072c00062c024b1412052c11c52c11852c10052c0 13 3)) (.L 76 0x338000008500824024b2010082c02062c10062c02cc1811823011802c100b0002ca00100a00000128100a04028c04119a2c100b6802cc68100c08000c68000c0401883010883016883010483010083000082c030a2012ca20100828021f28100a7c07c528104528100528100528028d1410033803800c10053403581410056000030001406010d800101800000460100460061110101110010644101800010660100660101118000660044a18160a18104628100628104630100630018830114834100834000628030a20134a20124a2011882811482817c8281048281008281008280 14 3)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1_12m4_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 1) (hb : i + 4 ≤ j) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1_12m4_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1_12m4_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_0_3 H0 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_0_1 H0 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_0_2 H0 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1_12m4_1m4.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1_12m4_1m4_1_3 H1 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1_12m4_1m4_1_1 H1 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1_12m4_1m4_1_2 H1 o o'
    · exact gs e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1_12m4_1m4_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc1_12m4_1m4.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_2_3 H2 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_2_1 H2 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_2_2 H2 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_2_0 H2 o o'
  have H3 := snoc H2 R2
  rcases Nat.eq_or_lt_of_le hb with hb | hb
  · exact gf e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_f0 H3 rfl
  have R3 : Tru n d b i j (Gc1_12m4_1m4.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 3 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_3_3 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_3_1 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, i + 3, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_3_2 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, i + 3, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_3_0 H3 o o'
  have H4 := snoc H3 R3
  exact gf e [0, i, i + 1, i + 2, i + 3, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_12m4_1m4_f1 H4 rfl

def Gc1_1m4_1 : List ℕ := [129767388074512, 129784549998594]

private theorem c1_1m4_1_0_3 : Ce 8 0 1 5 281437461832993 Gc1_1m4_1 0 4 :=
  ⟨10, 0x3619652175254619461442114621452836213528, 0, 0x203088040, 0x0, (.L 39 0x81002061010081000061002031011831010031001050c10031401400c11420c11020c10020c00c00811420010030000010c10090c10090000c12410012410012400010c00032400030430080c00010c00081800031800012400032400010000020000081c0002140000140002100006100005100 4 8), by decide +kernel⟩

private theorem c1_1m4_1_0_1 : Ce 9 16 1 6 281442025240097 Gc1_1m4_1 0 4 :=
  ⟨11, 0x37195721462586254714562876214721462837213628, 0, 0x203088040, 0x0, (.X 42 0x1431810831810060c01800c10061001831011821412031410050c00040801820c11420c11030810032010832010030800c00810000c000a0c10002800012810000c00010c12810c100614000600000500000a0c000320000004000a0400030400090c30090430091000031000081000041c0006080005080000080004080 8 3 22 (.L 13 0x6200180201006200000200182201002201008080184201084201008100003201103201003200 8 6) (.L 14 0x200006201006200182201000200008080185201005201085201005200143201083201000200003200 8 0)), by decide +kernel⟩

private theorem c1_1m4_1_0_2 : Ce 9 8 1 6 281442025240097 Gc1_1m4_1 0 5 :=
  ⟨10, 0x4719571976218625521157145721562847214628, 0, 0x203088040, 0x0, (.L 37 0x51c01c81410081400051c02031411c31410050c01440c10031001000c11420c11020c10000c00090c10090000012410020c01020010c00810000c00010c10010c00081400081c00090400000400050800000800090c00080c00030430070c00010c0007180005100000100002100 7 5), by decide +kernel⟩

private theorem c1_1m4_1_0_0 : Ce 10 40 1 7 281446588647201 Gc1_1m4_1 0 5 :=
  ⟨14, 0x37106821972587215814671072100728572548195821572848214728, 0, 0x203088040, 0x0, (.X 53 0x832410002000090c02030012400c10000c00c40011440011432010092802422812870810032000021c02420c12020c11c30810022801ca0c10832810001000011010831410030800c00810000c00010c10031000010000002400010c00031400000800090800031c00021c000d20200734000328000c04300c0c300c28000528000228000728000b280000200009200002200007180001100003100005100 5 3 25 (.L 13 0x914024014100014000914000214124214100508024a14108a141005280003141283141003140 5 9) (.L 14 0x5080089141009140005080240141080141000140008141248141005200083141203141000140003140 2 5)), by decide +kernel⟩

private theorem c1_1m4_1_1_3 : Ce 8 0 1 5 281437461832993 Gc1_1m4_1 1 4 :=
  ⟨25, 0x614651076147510052852106511751106207528051346146210361436190621621146193621462175256521451035100512, 0, 0x442011040, 0x0, (.X 100 0x11400001400421410021410021401430810020c008d0c10431410031410c00810010810c10812871012924410071001031c11121c13804415804410010c00cb04100b0c00402c10c02c100e0000005800002c000d0c038d00158d0012cd0010c034100034000134100034004234100234135638128e58144010100138000e28000e1400000800001000000c000e5400004400175400121000001400001000000c000138000100001244000044000060000e58001758000108001708000008000134000e3400163400023400122800112800162800121c000a1c000040000e5400175400165400001400010820014c00144c001210000010001110001030000e3c000e2400012c000d2c000c2c000a1800092000062000010c00000c00020c00070c00051830050c00040c0 22 17 1 (.L 11 0x1610058a10100a100111281011280016280016100296441291581111581011580 4 22) (.L 11 0xe14014138100138000e14004038114038100e00001138100e440396441011580 5 14)), by decide +kernel⟩

private theorem c1_1m4_1_1_1 : Ce 9 16 1 6 281442025240097 Gc1_1m4_1 1 4 :=
  ⟨27, 0x862847210720372156100714061376108610621036284714562806288625721037147621871457218611071976115719461036100612, 1, 0x5020140402073885d0, 0x5300, (.X 169 0x510c101400000f5010c52010d15811c00415c00410475c10496415c04010014015c04414110012001810c25816490015c90010110c044c0c158c0c108c0c134c0c100c0c104c0c10070401cb04101404050f0410143c05113c10402c10072c00113c000b0004403c10403c12cf00100f0000013c124550164550100c0c004c2410c93012c91c10091c11840c13040c100f0002020013c20013820011420010010813010812d80011803010803010403013c14412510412d10413510413110410115000195000141400144800134800061400164c001608000e08000f04000e0400020400090000060000020000003000000400190000195c00170000075c00070000110000015820010820110400164c00180000060000090c00094400114000115800076430075c30091c00096400095000115000113c001038001638000914000814001914001414000610000808001608000f08000e0800050800092c00112c00072c00182c000f2c00113400095c00115c00075c00195c00084c00164c001468000900001100001000000700001900001800000600000e00000200000b00001700000930001130001630000630000430000230000d30000030000054000848001448001348000904001104001004000f04000e04000204000b04000d04000004000c04000b2800090c00080c00070c00060c00050c00040c0 6 8 5 (.X 17 0x9501241501001501009500014040240501040501505241009140014000240141505001005000006141006140148181008180 2 25 15 (.X 8 0x115c04415c14015c10170405d9041019040042641019080 1 16 7 (.L 17 0x10c004e0c100e04000e0c00473810c73810073800000040105c05d14010114004414013900410cd04100d0400010c0010040 3 1) (.L 18 0xe0c03800c10000c00070c10d61c10161c000700000e00000e0c058e1c100e1c10073810c73810073800000040105c05c1401010040 3 14)) (.L 5 0x19500500641019000002641019080 20 25)) (.L 8 0xc0c00c83010083000080c03062010c62010c8181008180 3 12)), by decide +kernel⟩

private theorem c1_1m4_1_1_2 : Ce 9 8 1 6 281442025240097 Gc1_1m4_1 1 5 :=
  ⟨25, 0x628372137140625572107147210072007217621571436106210061376108610571972118714862586117611561046100612, 0, 0x502014040, 0x0, (.X 111 0x150001400004250100250101408050f08100f08008e3c11870c12c210110d08100610010e18110038104f50100f3803803c150f0013c004150004110c3411cb1810cb18100e1001023810003802c20013820013c008100138138204100108114010108010100d10000c1000021000012c00072c00062c00142c000b08000b0c000b24000100000f00001400000014000010000638000b40000a24000044000138000108000e08000d08000c10000718000740001244000a0800000800004400001000050c00040c000d04200d08200d3000183000013c00171c00071800145c300f5000164800152c00062c000628000100000f00001400001300000138000638000f14000014001244000044000740000b40000108000d08000f08000a08000008000e08000d10000c10000010000510000210000624000b24000a2400080c00070c00060c00050c00040c0 11 1 10 (.L 13 0x50c00c61410061400060c01441810c418100610018b10100b1001002c100b0000012c10012c0 3 5) (.L 7 0xb0000142c10142c000b0005012c10012c10012c0 0 11)), by decide +kernel⟩

private theorem c1_1m4_1_1_0 : Ce 10 40 1 7 281446588647201 Gc1_1m4_1 1 5 :=
  ⟨33, 0x381407259710871068148210072867284819981408216710071382116819081968210820081437287210371048219711871197253821872158213819571047100712, 1, 0x5c201704021064818d, 0x6300, (.X 199 0x2cc4815d848101028101724025c5c13441810441813041810041814945c15d36010123003054812c54810054813451010451013051012c51010051015020015c200144200100108101c2402557011460c11060c14482415d14c121344114b34100b3411cb3410121c02484811c848124254100540100224008724100b14000b00000b1c01412c10012c11c12c114c2c100c2c11cc2c13471410471411851c14851c12851c13401c10401c10801c12401c101448001404001444001408001428001410001e50001524001124000224000100001e74001770000600001000000c00000a0000090000050000001000001c000f0000141400157400157000150800010800020000192c00012c000b00000900001b3c001e5000145c00140400140800145800174c000d30000130000b54200b04200b08200c2c00134400136000135800132000060c00061000092000081c00206c001f50001e5c00145c001e7400157400177400064c00174c001570001770001748001048001b3c000d04001704000630001a30000d30000130001444001744001344000d2c00192c00012c000c2c001760001360001260001508001708000108001108000628001028001358001158001524001224000224000614000d14001414001018301028301010301014001214000114000c14000b14000a14001320001220001120000920000600000d00001000000f00000100000c00000e00000b00000200000a00000900000500000610000c1000051000001000061c000d1c00011c000c1c000b1c00021c000a1c00091c00051c00081c00001c00060c00050c00040c0 18 23 21 (.L 11 0x91c01d72410172405d22410122402404810171c00120001d25c1017481017480 7 9) (.X 21 0x55011415010015010140400141400405011405015170410170400405c10140000170005110015d10010110000094410112404572410172402525c1017480 0 10 3 (.X 11 0x34018104018130018134718104718130718118a1c100a1c01c028118a00100a000 4 0 36 (.X 25 0xb0c02c50c10050c014c0c10c61413411811411810c42c100c0c01843010c430100604000c10000b1001840413011012c11010011000421010021000401013001012c0101080101000100 11 25 4 (.L 8 0xd30030634100634000000541264101948048b6410192c0 12 13) (.L 3 0x190c00cb6410192c0 3 25)) (.L 3 0x14100500101000100 4 20)) (.L 3 0x1428050028100a000 10 20))), by decide +kernel⟩

private theorem c1_1m4_1_f0 : Ce 8 8 1 5 281437461832993 Gc1_1m4_1 2 0 :=
  ⟨30, 0x461436140619062145283528621136194619362146210614062045100510521035100651052862107510761465100513752875116521651105127525, 2, 0x213648518450051341, 0x43004301, (.X 235 0x21a30130404165750161750110100121754100f2803cb2811474011dc2c101c2c02ca70119c2816dc28119608139350105350100e54001500038354100354128d4013834c10434c144720100828028920140d70128724121654100254121d70119d7016dd70140a44174a4411ca44134a44170a44100c24030624128e34121b5c11176c10976c15c210158210154210104408140144134144110144129104159b1817466c11c66c17066c12866c140b04134b04170b0414412c131a1815c62016862015862013062015462011462017481811c818140e2c134e2c170e2c10046c001718000818001a18001018000e18001d18001418000718001618000d18000c1800031800067000062800066c000608000654000844000f04000e04000c0400040400030400012c000100000624000868001a18001d6c00101c00077000072800076c00166c001004000d64000d04001404001304000a2c00176c001708001754000200001104000404000a04000204000724000a24001720001768000868000840001140001038000874001174001074001750001a50000e5000081c00111c00101c000858001458000e4c00144c000834001134001034000d40200e34000830001a30001710001610000c10000e0c00135030130c000818000e18000318000870001170001070000e70001d70000770000d70000828001128001028000e28001d28000728000d28001c2800176c00086c001a6c00106c000e6c001d6c00076c00166c000d6c000c6c00066c001c6c000a6c001708001608000408001b08001764001a64001064000e64000d64001760000e60001754000854001654001354000454000354000254001104001004000f04000e04001404001304000d0400040400030400120400112c00102c000f2c000e2c000d2c000c2c000a2c00012c000824000724000624000a240008140007140006140004000003000002000001000 11 10 18 (.L 98 0xa04029b04100a6c001b04028c6c104c6c100c28028b3016cb30100c2c02d130100c04030604100604018504101028040828101130030944101b2c06c72c128b2011c82c13082c16cd2c100d6c000d2c06d13412d13411880410076c00072c06c11c12c11c101b0401d00416d00411500410101400106c00102c06d14010514012d14010082c00114000113400116c00112400512012d12014084413484413084416c844124844100844000114044120118804114804100804020704121d44101174044174121d04101d0400070404414017500411d004115004101004044134100000421c44141c44175c44135c44101170000d04044170121c04141c04175c0411dc04135c04101c04020a04140a04174a0411ca04134a04170a04100a04004b28100a2c0 1 10) (.X 16 0x18804101b0400516c10081000080401112010512016c844100844044b20100f18018a3c10082c03cb28120a2c100a2c0 6 15 25 (.X 12 0x6863816c638104e18138318104318100e1800031803811810c118100604004f18100f180 25 14 19 (.L 19 0xe6003946010146000000454d564100e5005173810173805db38100e6c05da38151a3816da38101a3800195405d938169938154e64100e640 24 14) (.L 31 0x1018040118104d18100d18001004018134140d04100000400d04041404135404119404101404004650101050001434001418040e50134e50118e50100e50039950101050051940101434051934101464040e64150e64134e64100e640 6 16)) (.L 25 0x1500054800100854000800054420100420100810021b1010045405561010161001015810046c01016c15820416c204101604001b0400020405860416c604108604100604004f18100f180 0 21))), by decide +kernel⟩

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
  exact gf e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_f0 H2 rfl
def Gc1_1_1m4 : List ℕ := [167167962173697]

private theorem c1_1_1m4_0_3 : Ce 8 0 1 4 280886363837473 Gc1_1_1m4 0 7 :=
  ⟨17, 0x4286425341064105410541154216411421074255211351935217514721165146211, 0, 0x38308e040, 0x0, (.X 101 0xa38028438100e10038810100810010520100f0403c60412011810462c10011800401810402410081401853c120f14124a10120a1011ca10100f1400c52c10452c13cb1412883811c83810833413410c11c92c128b24118b24110b24114a3c100334000d30000318000118000314000114000e3000061000051000091c000838000a14000a10000b28000b24000a24000a20000920000b1c000a1c00091c00081c000b0c000a0c00080c000a40000840000740000a38000838000738000338000b3c000a3c00093c00083c000b04000804000304000b08000908000708000308000b18000918000318000118000218000334000134000e30000130000d30000b14000a14000314000114000614000900000100000600000b10000a100009100008100007100003100006100005100 1 11 17 (.X 7 0x90c00091800c124118124100904024b04100b040 6 8 3 (.L 42 0x33803870c10033801ca0c138a0c10073800c41c13841c100710000a0c01031c12870c10070c00c21c12900c11d00c10034000c24010070800100801c30814030810030800860c11c90810832410031800031002880c12480c11c80c14080c11880c11080c10080c02892010c9201189201109201009200246201008180 14 3) (.L 3 0x6100108181008180 4 6)) (.L 30 0x30800c70810070801c90810090800070c00832411c90c10090c024f0c10033c01cb0c13cb0c10030800cb08100b0c000b0800cd2c108d2c10033c00c13c10090c00c12413c904100b3400090403412c124b0413cb04100b040 2 3)), by decide +kernel⟩

private theorem c1_1_1m4_0_1 : Ce 9 128 1 4 280955083314209 Gc1_1_1m4 0 7 :=
  ⟨18, 0x642535195410641054210519341035210428421054116411521174257514721165146211, 0, 0x38308e040, 0x0, (.X 127 0xd2c03452c12c81411cc20114c2013472011472013072012872010052c000720000c2002c81411c520130520100b2800052002c828114a20100a2002902012c12812850410401812101c13482c11082c114b2010451c10c51c10851c10052c014e2c101020020d40100114000538004014138014118d28110d28120d28128d1c134a40104c1410cc1411c530134a14100e0000c13810013811061c13471811471812871810061000011400102800033800071800074400053000050c000528000d28000b38000f38000d1c000704000d40000740000d18000718000d14000714000114000614000730000130000530000d2c00012c00013c000b3c000d10000710000610000b10000d44000744000644000d0c00070c00010c00050c000c0c000b0c000d28000728000128001028000628000528000428000328000138000b38000f38000338000100000600000500000d20000720000120000620000c20000b20000420000320000a200009200007080006080005080004080003080 3 7 15 (.L 57 0xd0c034b0c100d0c000b0c03440c12c40c100b1002ca1010ca1010042802c51012851010051000040c01421010c21010040801030810030803450c10850c11060810050c00032803480c11480c11080c12880c10032002060c12062810062000c51812051810851811061410061400060c00062801411810c11812811811412010c120128120100118000120018704120704100704004e1c10073800431c13831c11870c12070c10070c0 3 13) (.L 17 0x30800c40810040801060810060800040c00831811060c10060c01910c10110c00030801870c11070c14470c10870c10070c0 2 3)), by decide +kernel⟩

private theorem c1_1_1m4_0_2 : Ce 9 64 1 4 280955083314209 Gc1_1_1m4 0 8 :=
  ⟨32, 0x35418410842804136410641165210428341075210541852074116425541185403425651454107410542152116211842535198521421035218514821175147211, 0, 0x38308e040, 0x0, (.X 222 0xb5c02c45c10171005c51010012000011800015802000411800415800415ce2810172400091405c124114124101700000014000e2005ce00114e0012003816554013894410404c119300100a04000a38004028138028100124000930004024138024130024141264125a4c10003800013810132015030414030412914c118d38158d38134e0c15033814033815033014033016515410194406524410003000013013813014c81810124002874814074810051001471010121c00071404c72c148b1c114b1c12842c10042c12442c11c42c120b10118b10114b1012c55c14c55c12055c11855c14d11c14911c138744101470001e70000330000a0c000a04000a38000e1c000334000e34001b78201b30201b34000d30000a10000010000910000210000710001734000b1c000b18000b10001314001714000540000b7c000b28000b0c000a0c000f0c00140c000b4c000a4c000b5c00035c00135c000b48001948000b04001f04000a04001404000304001704000b00000a00000f00001400001300000100000a38001438000338001738000138000b24000a24001324001224000024000b20001f20001320001720001220001e70001470001d70000e6c001368000968001408000308001308000008000908000808000334001734000e34001b34000b1c000a1c00131c000e1c001544000a44001344001244000e44000944001a4c201a44000744000b18000f18001718000818000218000d18001958001358000058000858000d58000658000b14001814000314001314001714000114000e14000814000614001614001540001440000340001340001240000140000e40000740001140000540000f30000330000130000e30000d30000b10000a100003100001100000100009100008100002100007100006100005100 6 3 16 (.L 46 0x30030f00100f0000003800003000001003c300138300130300110300100238100300000e0800021000020c13830811030810030800c608138608100f0c00021803c60c108318100f3003c63010063003011810031800011800ce18104e18130e18108310130d18100f0c000310000e18000d1803c60c11060c1043181383181083181343181003180 12 0) (.X 1 0x3180 8 14 14 (.X 28 0x5861411571817cb30110b30100b3003012c100c10030110101f3003017c100b04001f0400011002c80417c80415880411080413012010171801885c10172000012005883810ce2015ce20104e20130e20100e200 5 20 34 (.X 1 0x14140 8 3 16 (.L 77 0x131404c31410131400c04c11404c14d70010135c04c35c10035c10135c001314000b4c04c02c10035c000314000b0000003805c00c11400c12c30013830014c92c10092c101700000038000014000010000210100b4c000b7c001f3007cb30100b3002c430100c10000910130910100b2400093000091005c90c11490c12c32413032411032410034c00030000032400021004c20c10020c12420c11030810170000001400001002c80010c80015c80011480011080010002000030800021000022010c808110808100b0c00031000080800081802c80c14c80c11080c1083201183201003200 5 19) (.X 11 0x5031414031410003004c83010083010030000031400080c11480c1303201003200 0 3 3 (.L 5 0x131404c0141000140143001003000 5 19) (.X 16 0x54004141414143814140410140400143800141400143004c0501040501380501140501300501014000503001003000 19 20 32 (.X 13 0x3014c14503810103003814013014010014000534010130400134000544c14144c13144c10144c0 16 22 31 (.L 21 0xe58039158100e5800115800161400195820194003905814505811505816564010164004535814135810135800194004d0581390581150581656401016400 22 14) (.L 12 0x164004135810135800164004cc58140c581016300301581001580050581310581016400 16 22)) (.L 3 0x131401544c10144c0 5 19)))) (.L 17 0x30800c80810080802050810081802031810032000031800021402050c11850c10831410031400021400d4141094141014140 2 3)) (.L 55 0x171005c81010172000081005c32011032010031002050c11050c10035c05cb0c120b0c114b0c100b0c00031402c80c11480c10032000ca2015ca20100a5c00ca2c15cb28120b28100b2802d228100a48028948101224048824100920021324100a20021328100a4c00132402814c12414c11012010011002050411050410c11410011404c80411480412812010c120124120100120028e2010ce20104e20124e20100e200 4 23))), by decide +kernel⟩

private theorem c1_1_1m4_0_0 : Ce 10 320 1 4 281023802790945 Gc1_1_1m4 0 8 :=
  ⟨30, 0x951904120520741005196425641104289411841152106410651475195411521162113521741135195421842542103514541034108514821175147211, 0, 0x38308e040, 0x0, (.X 206 0x3991c124f1c138f1c164f1c130f1c100f1c00076403ce1c164e1c100738038c1c10073001c430100c10030910100130030004130e4411d138104d28104040144040104e3c10593c10402c14402c141344100138001138004d38144d3811d52c10013400403414403410c250100b50164b50164f2c100910000c1002461013061012ca38104e28134e2810ce2812093011c93011893012c930101a00000168140544104a3c11ca3c12cf2812cf2413093c124c38100e30100044068144100144100918000630024718130718100728038a2411c928100b2010593814593810d93813ce64150e6412ce6411841c12471012071014464c124c28101a0c00064400126820121400111400151c000138001138000128000328000610000510000e64000e0c000e28001570001340001c6c00136c000030000e30000c2800092800152c00082c00142c00072c00071000051000093c000f04001a0400092000010000091c000f1c00011c00151c00081c000718000808001244001a44000144000744000644000938000f38000138000038000238001138000034000e34000f64000164000764001164000e64001570001d7000064c00114c001c6c00136c00090c001a0c00010c00070c00020c00110c000e0c00190c000850000050000250000e50000930000f30000130000830000030000730001130000e3000033000096000175420175020172c200f5c00075800092c000f2c00152c00082c00002c00072c000e2c00142c000c2c000f40000840000040001340000b40001214001114001014000928000f28000128000e28000d28000328000c28000b280009100008100007100006100003100005100 20 3 35 (.X 34 0x40b44100f6803cb68100f0400112c03cb04140b0416812c14412c13ca04100128004b2810012c000b2806832c10432c12832c12c86812c068168300101a2000000c00032c06832010080c12c80c14080c10080c00000c00032c02140c10140c12d40c1003500 16 11 16 (.L 14 0x140005a40101a4006834010014000034006914010514010d140101140004b40144b40100340000b400 16 1) (.L 13 0x1a40068340101a4000034006814010c140100140068f40104f40100f4003cb4010cb40100b400 16 26)) (.L 62 0xc1003081010081001032010031002090c11090c10083000090c03032012480c10080c00c22010080802030810020c024e0c108e0c100e0c00033002470c12070c13870c13070c10070c038b1c10cb1c11cb3013811c10c11c13011c13911c10d11c13111c10074401cb4410011c01cb0410072c004e2c11ce2c144e2c100e2c000c2c03812c13012c10012c00112c00432c14432c10592c11d92c14592c12d40c10192c02d46410d95010032c00195002d40c1643501003500 4 12)), by decide +kernel⟩

private theorem c1_1_1m4_f0 : Ce 8 64 1 4 280886363837473 Gc1_1_1m4 1 0 :=
  ⟨27, 0x641074107211041304255211751405143519741154116411542135216425621154100519052065143410421004123514042865215210, 1, 0x39460e1cb, 0x7600, (.X 254 0x161001025810160805950810171801835c10035c101508008554100e18038d18100d18001514018534154d14100d1403521411c95815094011c94011d75810431c10170005c500124a0016152415095411c95416541c15972413895c13495c10100402cc04140c0414522413d22415953412d230100c4803104812524015124011d240115240138f44134f44148f4416042012021412d548128308154d38114e34144e34140e34110e3413ce34108e34101214055238114e48138d4810170c00030805c50c11050c10850c11c02011402011080012040813844412044416111014111013d110124728104a1c13051813851814451811051810851810051811460c12000c10800c10400c12430011c30013903c13503c14903c134e30148e3010081c000948001448000748000c10000e1000081000061000051000040800040400151c000d4800095c000d5c00171400090c00070c00094400054400111000113c000954001550001534001548001540001538000e34000e5c000e48001764000a18000a0c000a0000064400060c001140000f4420103c00101000043c001110000200000100000a24000954000950001550001a64200a68001560000c38000938001538001438000c34000934001534001434000e3400095c000c2c00152c001464001764000a1c00091c00151c00141c001a1c000e1c000d1c00171c00191c000948001548001448000e48000d48000b48000748000c18000a18000e18000718000c14000914001414000e14000d14001714000814000714000614001844000e44000d44001244000644000544000958001558001758000b58000758000c40000940001540001440000e40000d40000740001240000540001140000c10000e10000d10000810001310000610000510001110000a0c00090c00080c00070c00060c00050c000e3c000d3c000b3c00123c00113c00103c000e08000d08000808000608000508000408000c04000a04000b04000804000404000304000a000009000008000007000006000005000004000003000002000001000 0 2 16 (.X 20 0x171001085c10172002025c12471010144400141004485011085010071005072011081c10481c10081c02021c10170800070805c00811c0081002000 17 20 35 (.X 43 0x402c100b0000072c119134115134111134119138115138111138155414141414114454154910114434114438114440125010155010139010135010101510000d10001010055410135410141410100b1c000000500910011124101460001414001410000944000e44000d440611501151501111501254441394441354441014440 0 11 3 (.L 42 0xe18038718100e1c000718038c1c118c1c100c1801cd30118d30100c34030734100c1c01cb30100c2c03072c100b1c03951c12d51c13041c15441c13841c13441c15471013471010151c000d1c03051c15451c13851c13451c11051c10071400071001501c11101c10074004011c10070401cb04100b0400402c100b000 6 14) (.L 9 0x93c02443c10093c00043c02403c11003c100f0003cb00100b000 15 9)) (.L 50 0x171005c61010061005cd10118d10100d1001173415c234118234100d0801021813460815c608100608035708119708101718018e5c110e5c108e5c100d5c03855c13455c11055c10855c100e5c00171400170803845c11445c10845c134708134710100d1c03451c11051c10851c10071400070801441c10841c10171000071005c91011c9101009100111241009440254441014440 4 23)) (.L 89 0xb0400472c100b1c00000050146006085010142005192010086406572010172002045c100b1c02d61c10075800171001c45815d61010161005c910158910158d10100d10011134100d44011124134944101460050960100960000944000910060824144824110824100920020224158910100908024a08128708124708100a24000a0802442810842812871015c71010091002451010091402481411081410171c00092000081400070802472015072015c72016472011472011081c10881c10081c00070402041c10441c15c71010071001ca10100a1002861011c32010061000080c02831011c31011831012040c10040c02801011c01011801011401010c0101004000102001002000 1 11)), by decide +kernel⟩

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
def Gc1_1m4_0 : List ℕ := [129767388074512, 129744302625536, 129767388045824, 129797434900482]

private theorem c1_1m4_0_0_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 0 4 :=
  ⟨14, 0x36193614651146196521462046140512621006204621452836213528, 0, 0x203088040, 0x0, (.L 52 0xa2402482810082800082402832012432010c22010080c00c72010020c00080c00070c00800c12000c11c00c10030000010c100a24028b24100d0c100d0000c13410013412462c100134000304000334000304300324000a2400062400061000051000062c00022000081c000b28000328000304000334000134000530000624000b24000324000a240002000008000007000001000006100005100 9 10), by decide +kernel⟩

private theorem c1_1m4_0_0_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 0 4 :=
  ⟨19, 0x3714721007207211071946255761371906125719761147144761762157214721462837213628, 0, 0x203088040, 0x0, (.X 78 0x3011410421410811410033410071801c01813463010013000063000063020060003431810031810021400060c01430811820c100204004b08108f0410030000022c000b0c10832c10032c10020c00c00810030000010c100b0000c12c10012c108814114a20100a1400102800013c00013000012c00010c00060c00032c00114000031400040430040c30051000023c00013c001244000218000718001140001028000130000630000f3800010c000d0c00060c000214000114000d14000614000a14000c1400031400012c00032c000220000a200005200009200002000001000007000006000005100 6 13 17 (.L 7 0xd00000734100734000d0001c634100634100d180 0 13) (.L 7 0xc14030d14100d30000d14030634114634100d180 5 12)), by decide +kernel⟩

private theorem c1_1m4_0_0_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 0 5 :=
  ⟨14, 0x7200612721037144719571476217611521157195721562847214628, 0, 0x203088040, 0x0, (.L 53 0x71401c31410c21410071401c41410051000831411031410031401480c10032000030800031402000c10800c11400c10030000c90010090000012410030000010c12020011420010071001c61011cc18100730000304000d30000710000b3400090c00030430070c000718000d30000730000630000020000b280009040003040000040000080008080000140008140002140007100003100006100005100 5 7), by decide +kernel⟩

private theorem c1_1m4_0_0_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 0 5 :=
  ⟨16, 0x4819572538148210682108208721071287116819672858145821572848214728, 0, 0x203088040, 0x0, (.X 50 0x91001431012431011030811020c10031001000c114338108338138f0010000c00033c100f0c10090800832410050c00c21411021410020c00c00810003c00013c10000c00010c100920000a2000050000000400013c00050800000800090800010c00090c000f0c000938000f38000338000a30000d30000b04300b0c30092c000a200009200007200007180005100000100002100 14 3 24 (.L 13 0xe10010038100038000e100002381102381002380089381109381009380003381243381003380 4 14) (.L 14 0x210008e10100e100100381000380002380005381085381105381005380143381083381000380003380 4 2)), by decide +kernel⟩

private theorem c1_1m4_0_1_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 1 4 :=
  ⟨23, 0x6203510051246194651621052100528651005250513051165113621365165213619621106210619461446213614, 0, 0x101084040, 0x0, (.L 225 0x248048d08100d08008834100834000d08000d48020934108934148934100934024634100d18018134100834000134000d1802003410403411803410003400103410071810013400014c000d4004d00413414014c14010014000071800464010101811d018134440101010001018010940118940134b04141400134b0012ce00100d48001238134e48100e2c000808000e4802520812120813824810002c02c100100940001018024840110840118840100948000e4800004800024800092000081000084800084820083c00090800024804022013c22012480814880813c80811870010002c00080800005000001c00802010480015080011c80014880011880010080000012011812013d00810080400012c00024000023c02020412c20414010813c10810010000010800110410910410074812544010072012ce0012091812150810110400404412ce0813d10814470410070414070413c70410954010104c04074c10001c05100011d00013452412011811c11811890410131c04ca1c118a1c10144c02475014c75012941c100e00000e08000e30000c2c000c1000051000092000091400091000094800091800090400011800111c00091c00012430011c00141c00131c00113c00095000085000144000165000141c001158000920001520000904001104000804001100000800000e00000100000a50000950001650000850000e34000e30000d30000914000d14001508001108000e08000108000008000940001540000840000140000040001440000240000a4c00014c000910000810000d10000510000a1c00091c00111c00081c00011c00141c00101c00131c00094800084800004800024800074800113c00083c00013c00103c00073c000e2c00002c000d2c000c2c00022c000a1800091800081800011800071800050c00040c0 18 2), by decide +kernel⟩

private theorem c1_1m4_0_1_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 1 4 :=
  ⟨17, 0x7207210562807197211361036287621062837216210061257197611471457213714, 1, 0x1010840402013881ca, 0x5300, (.L 55 0xa18018728100a1c00000050071801821c10021c01c108108b04100218000b0401810812c204138204100204004f0811811c128c1c10422c13c904118904108b18100f0400403c100f2400073000011c00052400011c30090400023c00022c000540000f40000524000f24000f00000204000f0400090400000400011c000238000a30000730000d30000218000b18000a1800091800081800011800071800050c00040c0 6 10), by decide +kernel⟩

private theorem c1_1m4_0_1_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 1 5 :=
  ⟨19, 0x3721361006280719476137147621061246107210562872116210362876115719571457214714, 1, 0x101084040201208485, 0x5300, (.L 63 0x614019214101214000000501218048e18118238100e08008038100e00000138100138000608038204120204118108100100000108000904108904100124004024118148118a08138a08118c04114748101238000a08000628000614000748001204001218000118000148300130000630001238000138000638001128200644000640000628000e2800073c000100000e00000d24000124000024000c2c000b10000108000608000a0800000800090800080800071400061400040c0 5 6), by decide +kernel⟩

private theorem c1_1m4_0_1_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 1 5 :=
  ⟨19, 0x3814371047100728821048713821872107126819871108198211721037286728581468214814, 1, 0x1010840402010c8304, 0x6300, (.L 61 0x510014c10100c10000000514130100530030d14114234100d08008034100d0000013410013400050803420410c204114108100108000100008e04100e04100138004038110630115008135008114b04100240000510000504000534000134001238000138001140200544000508000108000e08000540000d4000024000053c000100000d00000e00000200000630000530000130000d3000052c00013030012c000a2c000a2000092000061c00061000051000020c0 4 5), by decide +kernel⟩

private theorem c1_1m4_0_2_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 2 4 :=
  ⟨16, 0x4528351136146210052806206511051235255210361946196521462136213510, 0, 0x202008040, 0x0, (.X 104 0x3850c100f0800000800040801060810060800050c00851810c61410061001831010042001080c11032010061401411811830810001401c100114100118004100d20020334100004000034000d0c03430013400c10000c00c20013c00810053810021410c214138508100008000108114108100d0c00cb34120b3410060400401810c600120910100b3402cc3413462c100504000708000508000108000b20000f0000000400070c00010c00040c000320000204300308000a20000b2000063c000600000634000a30000320000a20000920000738000b1800063c000600000f00000e1400070400060400000400050400063400003400070c000b0c00060c00000c00050c00010c00040c000b30000d30000a30000424000b20000320000a200009200007080006080000080005080001080004080003080 3 14 32 (.L 28 0xf0800863c10063c01813c10813c100f0400403c100f0003c700100f0403c704100f0803c70810031c10431c10831c10073c00070003c21c10021c10070801ce0810073c000e0800070c00833811ce0c100e0c0 2 15) (.L 7 0x34000e34100e00000e34000338134338100e0c0 13 0)), by decide +kernel⟩

private theorem c1_1m4_0_2_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 2 4 :=
  ⟨15, 0x761107200612071472103714062876215721362846286210472137213610, 1, 0x202008040202108045, 0x4300, (.L 59 0xe34038734100e34000734038c3411cc34100d30034830100830020a30100c2803072810072801ce28100e28028c38138c1c128c1c100e3000073400073000072800071800011820011400431410050c00c11410011400000050801010401410010c00400c100100000400000300000e1c000734000d20000e30000730000d30000830000728000d28000828000c28000c2c000a2400010c00050c00080c0007180001000005000004000002000003000 13 14), by decide +kernel⟩

private theorem c1_1m4_0_2_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 2 5 :=
  ⟨12, 0x562806123721362876210628621076115719572147213610, 1, 0x2020080402022c8248, 0x5300, (.L 31 0x81401492010092000000050882c11422410091402401412402010802011470810002400012410010000012400002000000800090800020430022430021c00082c00072800042800001400091400081400021400071400061400040c0 5 8), by decide +kernel⟩

private theorem c1_1m4_0_2_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 2 5 :=
  ⟨13, 0x3821682187210712871168196728372872100728582148213710, 1, 0x20200804020b188305, 0x6300, (.L 34 0x414010c14100c1400000052c518130110110a0411422c110130114130108014104014100404004010100a10000430000a04000404000c0400020000040000010000022c000b08300b30300b04300a2c000a2400082400081c00041400061400001400040c0 5 4), by decide +kernel⟩

private theorem c1_1m4_0_3_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 3 4 :=
  ⟨18, 0x452865203621651005134614462165216211062106196511461952100528451035100512, 0, 0x4c2013040, 0x0, (.L 74 0xd2c03402c100b0000022c100234100d08000b08034a0812ca08100228008c28100a34100d28028034100134128134100d04034004100d00034c00100c2802ca00108028104028130028100b00000028000c00000230100130100d00034600100108130204100d2c000d08000d04000d30000d28000d2000092000093c000b3c300b28000d28000200000028000d2c000d20000920000d18000d40001140000d3800093c000e08000204000d30000230000130000b00000600000200000100000b2800022800012800002800010820011000091c00081c00061400040c0 11 13), by decide +kernel⟩

private theorem c1_1m4_0_3_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 3 4 :=
  ⟨22, 0x720721037147611062507195610061376100628562847215719372157213628762162104714461036100612, 1, 0x5820160402072c8206, 0x5300, (.X 122 0x53810453810013811413812001811c018110720110528100e04028004138004120004129038100538028500120500138014100504000e0401430413830410003803830010400c100e0c03840c10051c11051c10011810050c00040c014c0c110c0c100c0c00c030100e0c00000c00c20010010810010c10091001052410091401522410c110114404100038039200114048101238001038000e10000538000a38000a2000081c000e3400091400001400052800052000072830072030051c00003000002800002000001c000f34000008000204000304000054000014000048000b10000e1000013c200108200404000018001454000054000030000914000014000c1400144c000948000048000548000028000528000a4000000800062c001138001038000f34000e34000610000c10000510000a10000b10000020000520000a2000042000091c00001c00051c00041c00081c00020c00040c0000040006040005040002040004040003040 1 10 12 (.X 7 0x18120120a10100a10000804010128120a04100a040 1 6 6 (.L 12 0x91c024b1c100b1c00000040092c02442c10062002041812c6101006100101181006040 7 9) (.L 19 0xb1002c91010091001062411091810091802471810092c000b1000061c02472c11072c118b1c110b1c100b1c0000004006200201181006040 4 11)) (.L 9 0xa08008028100028000e28100a08000a38008128138128100a040 2 10)), by decide +kernel⟩

private theorem c1_1m4_0_3_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 3 5 :=
  ⟨22, 0x3721062862103610072072103714761157197620562857140613761007217211071976215721561046100612, 0, 0x582016040, 0x0, (.L 70 0x90c02400c10000c00c20010012410090402400410020c00c408100024024a00100408000a00010a0810022810042800801012801010040c100128100108128204100024024e00100a24000e2400090400090c000724000a24000920000718000228000220000204000a0400065400020000120820120420134800040000035430040c00000c00110000071800040800065400144c001348001044000228000400000200000e0000110000103c000930000e34000c2c000204000a0400000400022000092000071400061400040c00000c0 3 9), by decide +kernel⟩

private theorem c1_1m4_0_3_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 3 5 :=
  ⟨24, 0x872008216821081968198711672807135821872137103821472848210728821008207210381487106710571047100712, 1, 0x64201904021544828b, 0x6400, (.X 148 0x4e40100e4013814010014010103800100403804010404010100400100000474010074010101c04141c11c54010101404041410075001d35014563013012c12812c13011812811810075005091c11c04c10100000130004120014d200150024101318018e4c10144c000e4c04d23814944013d44013944010481c130004128004104e3c118e3c10462010101404061410130004803810403813ce00130e00128e0014ce0015020011c81410010810401c12401c100f30000c58000f28000c2800153c301530301528301538000f38000e30000e28000e4c00104800103c001038001050001018000200000f00000e00000c00000a0000090000174000101c00101000070000120000040c00061400115c00174000081c001010001538001238000f38000f30000e30000250001050001250000f50000e50001158000c58001458000f28000e28000c28000804000204000704000e04000b0400072400154c00124c000e4c00144c000200000700001200000f00000e00000c00000a00000100000900001118000818001018000f18000e18000d08200d04200d0c200d18000c18000b18000a1800011800091800081400071400041400061400040c0 1 15 15 (.X 12 0x2c130130f18100a1802c128118128100f18000c04000a0401813c130f04128f04100f040 6 17 3 (.L 12 0xc18030b18100c2c000b18030a2c118a2c100b2800000055534410114c04c6441011180 6 12) (.L 3 0x11300306441011180 12 17)) (.L 9 0x200008f00100f0000103c10023c00103c00813c14013c100f040 0 2)), by decide +kernel⟩

private theorem c1_1m4_0_f0 : Ce 7 8 1 5 281471821571361 Gc1_1m4_0 4 0 :=
  ⟨22, 0x620452846200528051265104510051305253621062165214621061965116211461946145210351062103614, 3, 0x1091042404cf453091209088302, 0x430143034302, (.X 195 0x831414433810ca38144a38100338000a3800d13812913813882810ca20100a2000d120129120100844045520100414010e14101138000e14020e54145538115538101538038854100854054120100804020b04100b0402c40412040412833c10085405452013110c13861413d24410ca24148a24100a24114930100a0002920012520015503814c630128c18124c1810031400021400d114109114155114100844001138001114020744138744114744100a1401872811472810111401d128130a44124a44114a44100814014b2014430814801010120003c348100348110e20104e2014ce2011c83811883810cf10110f08140154110e2c114b3814810011462c101004000438000c38000a38000238001538001038000e04000e3c000b38000420000b18000818000438000838000e18000e1400043c00023c000c38000c1800033800035000033c000300000a38000a1400153800073800113c000b38000b1400103800103c00071800061400064c00040c000330000328000c2800040800023c200308000324000c24000930300a24000420000320000c20000b20000a20000920000348000a48000948000a1c00081c000344000c44000a44000244000944001244001544000744001540000b38000838001038000350000850000404000804001204001504001004000c18000b18000a1800091800081800071800141800044c00084c000e4c00144c00064c00043c00033c000a3c00023c00123c00113c00103c000e34000c14000b14000a140009140008140007140006140004000003000002000001000 9 2 11 (.L 24 0xe3c03913c10113c03c244100004444238100238009138100244008c44138c4413cc44100c44044e30100c38038330100330000c3c00c23013c230100c080309081000005002240 15 14) (.X 72 0x2914c14c42814c44410032402831014431012440c14c40c10091402441411031410031400c41410114c04c44410d22410094802444810040c00044800044400ca10148a10144a10114a1014c428100428010f28100428000444028910144910100a3c010f2412893c10ca18100a18028318128320100320000318000c14020c0c118c0c11433010033000c23010c21811021410084c04c42014c43010043000042003091012091011491014c424100424000008400c0800021800021400093c00090003090811890811490811022413c2241002241002240 19 4 6 (.L 25 0x141805031810035005080c11880c10085000d320151320120a4c10034c000a4c00c54c12854c10131401494c10094c00084c001314024c4c120c4c114c4c100c4c03044c12444c10044c0 6 20) (.L 10 0x91402531410094c02434c11434c10034c00131400c44c11444c10044c0 5 9))), by decide +kernel⟩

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
def Gc1_0_1m4 : List ℕ := [167180847075857]

private theorem c1_0_1m4_0_3 : Ce 7 0 1 3 280813550715681 Gc1_0_1m4 0 6 :=
  ⟨17, 0x4140328421032105310041942114321521003126311431153116414632554145325, 0, 0x34308d040, 0x0, (.X 64 0xc21c12c21c10832c10012012010c118a2c110a2c10c21810c210100a0002890011852811052810052810041810080c000800000838000210000734000718000610000e34000418200510000500000b2800101c00090c00080c000838000718000914000614000830000934000734000334000f34000e3400032c000908000708000308000608000d08000804000304000c04000928000628000528000b28000610000510000210000a100009000008000007000006000005000001000004000 0 10 7 (.L 23 0x90802430810090c000308024d0c108d0c10033403470c10070c01c60c10cb1810062c02c31810031801840c10031001842c10cb10100b1001002c100b0002ca00100a000 2 9) (.L 23 0x80002030010030000040c10031000030001060c10060c10031800cb1810062c01872c12ca1810072c00062802ca1c11872811870010072801c028100800000700000a000 0 8)), by decide +kernel⟩

private theorem c1_0_1m4_0_1 : Ce 8 64 1 3 280882270192417 Gc1_0_1m4 0 6 :=
  ⟨16, 0x7311521143110419421153110328031204144310321053106414632554145325, 0, 0x34308d040, 0x0, (.X 56 0xc22012833010c22410c228110228100b38108a38100210010008100210008310100010000110104028100d2c11010c100310000520000610000a08000f20000510000604000e28000614000114000a14000a3c200a34000f2000052000010c00050c000e00000100000a00000500000d00000130000330000524000024000e2c000d2c000c2c000a0800050800080800030800000800090800081c0006100001100005100003100 5 10 13 (.L 25 0x1001030010001000030000020c10090c10032400030800050c12450c10850c10050c01480c10080c020a0c10cc28100a0c000a3000c128130128100128000a20004528120528100a140 4 0) (.L 24 0x50c014e0c100e0c00c23810cc38100e14000e30000e08014038130038108038100030000b30100e30000c2c000e0000002c000010000a10100a10010528138a14100a14100a140 3 5)), by decide +kernel⟩

private theorem c1_0_1m4_0_2 : Ce 8 32 1 3 280882270192417 Gc1_0_1m4 0 7 :=
  ⟨24, 0x532503284321531143105310041432106419041954306430042104316310421143116311031273117414732564146325, 0, 0x34308d040, 0x0, (.X 96 0x3821410c21410003403410010833810003000013011083810c63c10463c13460013060010401810c21010c21810cb28104b2811072010ce2c104e2c100610101014000d18000c18000218000610000510000324000a0400032c000b0400141820141020141c000710001224201348000328000d28000a1c00082c00081c00151c001340000b2800083800085400155c000e0c00150c00003400033400003000033000154000034000164000134000082c000e2c00032c000328000d28000b2800150800030800100800081c00151c00141c000a1c000018000d18000c18000a1800021800134800111400101400021400063c000004000e04000304000d04000c04000b04000a040003240001240008100000100002100007100006100005100 2 3 24 (.X 45 0xc3430033000c63010033400c63413c634100d18000c1803411813011813c604100a24024128100a0403c62810462813400c13000c10000c000a1800060400060c12831810431810000c00031800040c11840c10031000ce10100e10010538100e1401050c13831411023810031401500c100340000e0804020c11820c11020c1383081003080 15 10 8 (.L 8 0xd3c03433c10033c000d3c00ca3c134a3c10033c000a3c0 15 13) (.L 10 0xf2402433c10033c000f2400c13c12413c100f04004a3c124a3c100a3c0 9 15)) (.L 7 0x154005434010150c00034005420c14020c1003080 16 21)), by decide +kernel⟩

private theorem c1_0_1m4_0_0 : Ce 9 160 1 3 280950989669153 Gc1_0_1m4 0 7 :=
  ⟨24, 0x42084195311031283113210032842106311641954145210431053106210043104214311041942117414732564146325, 0, 0x34308d040, 0x0, (.X 91 0x2c10010c24c13c314100124114324104f3810cf3810c25010c23c100d0002413410013413c134138b34104d2c10cd2c13d35010944c10472010451c10403c10922c10122c13902c10090000090c00091400025000143c00144c000c24201030001750001038000d2c000b0c00023c00144c000f4c000c28000b2800174000104800024800012400175000165000025000013400093400020000010000120000090000103000102c00012c00122c000d2c00153c20154c20151800023c00003c000120000f2000020c00010c00120c00090c000d0c000b0c00011c00081c00024c00144c000f4c001244001038000b38000f38000d28000c28000b280001140009140008140003140007140006100005100 5 15 4 (.X 26 0x38f34100d3c038f0413413c10092002012410402413402410090002430010000c000f0c12450010c500100120004f20138f2010013c000f20000f0c00001400453c12053c10c53c100f14100f140 14 15 13 (.L 14 0x138004938100938024338100138000338004d38124d3810cd38100d38004f38134f38100338000f380 14 1) (.L 13 0x93802433810093800033802413810c138100138004838124838100838020f3810cf38100f380 14 9)) (.X 5 0x34c04cf0c100f0c00c53c100f140 3 2 27 (.L 12 0xc00120c10000c00002c00032c10120c00000c000b0c04820c10020c12c20c10020c0 3 0) (.L 11 0x140c050f0c10143c05023c10140c00034c03c30815020c13c20c14c20c10020c0 3 20))), by decide +kernel⟩

private theorem c1_0_1m4_f0 : Ce 7 32 1 3 280813550715681 Gc1_0_1m4 1 0 :=
  ⟨25, 0x6419521064145310631043106325621042100430042063280313321003120328531153250419631154140421432143114211, 1, 0x35648d107, 0x6500, (.X 148 0x14130100c04031404101404004050101400051100101100000644124200100728114a3c100a3c02893c11c93c100f2403d32410132402504c114e3c124e3c13d310144e2813ce28104528138a14128e40111038100644044318114a48124b4c145610151610144c18138a2410070003000411410011c10013060011060011030010110c044c0c110c0c10021c100438001124001228001128000b28000a24000a38000a1c000a08000a14001150000644000a38000c44000c08000814200804000704001010000c58000c10000c50000a0400050400174420105c00102400103800044c000c0c000c04000c0000040c000204000600000400000300000200000100000c18000644000c2c00102c000c50001150001828001228001028000b28001214000a14000c5800115800145800155c00105c001510000c1000061000111000101000141000161000155020154c00104c000b4c00044c00143c00133c001224001124001024000b24000a24000f24001138001038000a38000f38000938000a1c00091c000c3400060c00040c000c08000b08000a080009080007080008040005040007040002040006000005000004000003000002000001000 15 4 12 (.L 46 0x41c000000501258048558100558058c14100558014f5810163c05943c10143c050c3c100c14000c3c014a3013ca30100c2803112810112804462814895810062800043c03042811842814442813ca1011ca10129010101028028940144910140910144424140424158424100a1000042400041c028f10124f1011cf1013043c15043c15843c10043c0 7 4) (.X 13 0xc28028f30100a58000558028f58114f5813043c15843c100424024e10110f38100f3800043c0 5 12 0 (.L 9 0xb08008c2c100c2c000c0802ca30108a30100c28028530100c140 2 11) (.L 25 0x42402401010040000071010041c000000501258048558148a58124a00100128100a58000a04000a00058c28104c28100c28128500100c28000558000500028530158c14100c14100c140 9 4))), by decide +kernel⟩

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
lemma Vv_s : ∀ g < 3, ∀ s : Bool, (s = true ↔ Vv (4 * g + 0 + (if s = true then 1 else 0)) = 1) ∧
    (s = false ↔ Vv (4 * g + 2 + (if s = true then 1 else 0)) = 1) := by decide +kernel
theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro n N hn d b K W bd rev tri anti isl fit full i j hij hj branch x y hxy hc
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
  · exact c1_0_1m4 e ha hb hd
  · omega
  · omega
  · exact c1_1_1m4 e ha hb hd
  · exact c1_1m4_0 e ha hb hd
  · exact c1_1m4_1 e ha hb hd
  · exact c1_12m4_1m4 e ha hb hd
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H2 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2.sol
