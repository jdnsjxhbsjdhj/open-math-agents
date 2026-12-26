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

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4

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


def Gc1m4_1m34_1m4 : List ℕ := [92405466518032, 129767388074512, 167155077272081, 92568676221697, 129771683041808, 129754502078720, 167155077218306, 167356924007168, 167355582829073, 129755257164288, 167170881475089, 167136823661073, 167185897148673, 167335465853184, 200345226695424, 167359627252224, 167352629056256]

private theorem c1m4_1m34_1m4_0_3 : Ce 10 272 2 6 281029710476850 Gc1m4_1m34_1m4 0 1 :=
  ⟨21, 0x872473211731473157318635763117304724732007240730062296218621572976211729163807290638, 0, 0x543095040, 0x0, (.L 69 0x122c02cd48148334100d0c00c13410122c02c248100248008d48100d48034948100d0403490410090400094800542414942410095002405010005005010010024804800810004803414810014812414815014814830410402410403410c23410082410144800014800095000134800022c000020000920000d00000d24000024000d0800000800114c00000400140400144800134800014800020c00130c00010c00120c001044301038000f38000d24300d2c000c2c00022c000a2000002000092000072000061c2006100005100 11 18), by decide +kernel⟩

private theorem c1m4_1m34_1m4_0_1 : Ce 11 546 3 7 281103011186499 Gc1m4_1m34_1m4 0 1 :=
  ⟨20, 0xa83907322839174598341834084028400431184058348430a7319731683987311839174808390748, 0, 0x603098040, 0x0, (.X 84 0x38a44144328138d0c128d0c120d0c138a44100d0c03400c100300001128038a0c100a0c144328120b0c10032c038a2c10ca2c101020020a4014434012834010ca4010030000c100101028000328000b2804012810c12812c128100a04100a04028d04100d04004f34100d3c03413c144a3810ca38104a3814422810c22810402812c10c104034140344108344135200100048001140000d3800110c00100c000d0000032c000d3c000d28000e28000028000b28000308000a08000d48000748000048001348001104001004000304000004000b04000f04000d20000e20000320000c34300c28300c20000b20000a2000092000061c2006100005100 10 14 13 (.L 14 0xe0c00d038101038040138100e0c000e0404113810d138105138101138044a3810ca38100e04000e280 3 14) (.L 17 0x1004040e04101038000e04040338104338104b38100e0c000e2c04083810c83812c838100e2002ca38104a38120a38100e280 1 16)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_0_2 : Ce 11 545 3 7 281103011186499 Gc1m4_1m34_1m4 0 2 :=
  ⟨21, 0x9731873168392840583484309834a83908402841843158416841974587410732a7312839274818391748, 0, 0x603098040, 0x0, (.X 58 0x14c38100c3803003812c04413804413801410c24410003800011403810014400411400410022c02c00810002c00012c13812c12c304100530144c1410001400012c000b38000c38001114000c14000b2800051000030800020000030400000400032c00012c00024400004400003000113000141020144c00134800023c00113030113c00103c000338000138000b38000014000d14000c14000328000928000b280008243008180007180005100 17 11 10 (.L 13 0xe1403911410111401414410014400113800434413834410034400cb44104b44138b44100b440 5 14) (.L 19 0x1114014144101114004e44114e4410014400113800434413834410034400cb44144f2c100b3c03c22c10022c000b3c00912c13d12c100b440 5 17)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_0_0 : Ce 12 1093 4 8 281176311896148 Gc1m4_1m34_1m4 0 2 :=
  ⟨25, 0xb841694439513949a9442951a841794998419541294429500950084209449540395069517951a85598512949285819491858, 0, 0x6c309b040, 0x0, (.X 83 0x2540c12cc50101430034050130050100b5005012c10005005010013915410012c00402c13414c15014c139044104d3810cd38100b3015423410c23410403410835414c35412cc34144f54138f54101430000b00000d2c000d00000d30000b3000182c00126020104800103800093800083430083030092000113c00014c00144c00093400182c000154000100000d00000b00001544001140000d0800095c00095000015000153c00113c00164c300f5800014c00154c00144c000f1c00090c00010c00150c00020c00140c00130c001048000938000d38001138001038000f38000d30000b30000030000b2800092000061c3006100005100 20 13 36 (.L 7 0xd2c02c134100134000d2c00543412d434100d500 11 13) (.X 16 0x38d5410094c024d4c100d5400090c05433414c334124d0c138d0c100134000d4c000d0c00543414d43410d434100d500 14 13 15 (.L 13 0x133804c13810013800133800433814c33810033804c93810c938100938024d38104d38100d380 14 19) (.L 14 0x33800d33810133804c13810013800033800553814d53810d538101538054d3810cd38100138000d380 14 3))), by decide +kernel⟩

private theorem c1m4_1m34_1m4_1_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 1 5 :=
  ⟨10, 0x5730572447295729863576315731563847314638, 0, 0x2c308b040, 0x0, (.L 37 0x61001091810091801832410090c02480c10032002000c10030000c70010070000011c10091002431010031c10c92010c22410030800c00812020010030001c10c10010c10070c00060c0009080009200002200002000008000007040003040000040006100003043003100005100 4 6), by decide +kernel⟩

private theorem c1m4_1m34_1m4_1_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 1 5 :=
  ⟨12, 0x482968315735572067205824873197355831573848314738, 0, 0x2c308b040, 0x0, (.X 48 0x32412481c11881c11c80010081c00081c20002000032012432010081400051802031411831410000c000b0c10032c10c81810031c00c81c10032000c22010030800c00810002c00012c10000c00010c12c10c10032400002000000400030400001c00081c00000800080800032c00012c000a0c300a04300a140003140009140008140000180008180007180005100 9 3 24 (.L 13 0x9180180241000240009180008241188241009200205241185241009140003241143241003240 6 9) (.L 14 0x1800091810091801882410002400092000072412072411872410091c02032411c3241000240003240 6 0)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_1_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 1 6 :=
  ⟨10, 0x6829582968246830873197356831673858315738, 0, 0x2c308b040, 0x0, (.L 35 0x51801491810091800051802431811431810031800c71810070c01c00c10030000c80010080000012011832410c21810020c00c00811c20010030000010c10070800012000091400010c00090c00080c00030430050c0007000002000001000007180002180005100 6 5), by decide +kernel⟩

private theorem c1m4_1m34_1m4_1_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 1 6 :=
  ⟨11, 0x59296924783868357931a83598316931683859315838, 0, 0x2c308b040, 0x0, (.X 41 0x2032410832410090c02400c10091002431010021002420c11030810031c12031c10831c10032002422010c22010000c000a0c100a0000012810030800c00810000c00010c100a04000100000024000a0c00010c00070c00002000092000000800090800080800071000031000021000060430060c3006100005100 3 7 28 (.L 14 0x90800872410072402401c10001c00070800081c12481c10881c10072002031c10831c10001c00070c0 2 9) (.L 13 0x72402401c10001c00072400021c12421c10070802441c10841c10071000031c11031c10070c0 9 7)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_2_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 2 9 :=
  ⟨21, 0x173007307320472457295620462016381729762186219621632006220724762086209724963587248635, 0, 0x30308c040, 0x0, (.L 81 0xb1002ca10110128100b1001032c100b0c02c00c100a0400000c010328104328100a0c100a0c00000c02890c10090c10090c00cc24100930024230100c0802820c12420c13030810402810030800880c10080c00c72010c228110228100a2410831011010c10072410c72410c21c12470810093000031000001c00091c00072000070800051000131c000a08000720000a00000a2400002400144c30144800053c00131c00001c00091c001244000a24200a2c00002c00102c000e3c200e20000d20000720000c0c000b0c00080c000510000310000a080009080007080008080003080007180000040005040003040004040 4 11), by decide +kernel⟩

private theorem c1m4_1m34_1m4_2_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 2 9 :=
  ⟨21, 0x1729073017300724a6218621572976217320472456208620762006221638462063209724963587248635, 0, 0x30308c040, 0x0, (.X 68 0x1d05010002400022413c22410144001c25013c25014025010140800090803c20c15030812430810031c00030801c40c10840c10031000c71010403c10c21c13d01c10874012410c10c23c12423c108324100324000920001440000a2000073c00070800074000071000052820051000131c00003c000304000004000350000150000740000f40000324000124000308000708000008000f0800100800124c301230000744000034000f40200f34000e34000c2c000a200001200009200003100007100002100006100005100 1 15 24 (.L 10 0x73c01c33c10073c00d43c11d43c10033c000f5000c13c15013c100f040 15 7) (.L 9 0x934034024100024000934000f24134f24100f2402413c100f040 13 9)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_2_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 2 10 :=
  ⟨22, 0x1729a729862157291638632006229729963807301730732047248724a62196217621a760a724a63597249635, 0, 0x30308c040, 0x0, (.X 104 0x1462013862012011811870413870410070401c204138620100108000818038604108604120118104634114420100108000d1000840412011013411010011000461013861010011800063400061000431813431811031810031801870c10070c01d50c10075401c25410150801c20c11820c13820c15430811030810030800900c10100c00cf4010c21811060812063810463810c23c12001810401810012011012010c21c110708108f1c11030410103c000f0800071000060800061400053800080400075400010c00150c00100c00071800010000060000073c00143c000c3c00103c00081400131c201318201314001214000614000738000638000538001044000708001008000308000608000f08000e08000134000334000b30300a2c000a240008100007100001100003100006100005100002100 4 14 33 (.L 7 0x538014838100838000538020438114438100e100 14 5) (.L 11 0xe34034338100338000e3400c13813413810013800443810c438134438100e100 13 14)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_2_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 2 10 :=
  ⟨36, 0x17305731562046208620b62116385729b72907308621b638b6200622b63563200731962087240623763186357320762047249729172917314731762196217321a724a63597249635, 0, 0x30308c040, 0x0, (.X 160 0x402811424811422410090802430811420c12820c10024800964810164804835810160c00020c05940c10940c10441810140c00d650128b44124614128d3014821410c214149024118424114424104910148144114144104014128d2c10164804955810d55810513012cc44128c4411884c12434810834814034815434811842010481010c254104920115e5810504c10d04c10165400021400165000160800161400094000131800130400011000084c000818000804001678001e1400094800120c000c48000d28000c44000c0400197820191420066400062800165400166800124000014000100c00134000130c00174000091000084c300810000710000610000920001650001678002368300d8c001f48201f5c201f30000d30001608001408000c8400084c000948000c4800221c300f88000918000818001318002084201480000d2c000c2c001f44000c44001244000b44000014001e1400021400061400147400067000166c000904000804000004000c0400130400120400060400110400166800066400094000184000134000174000014000165400025400090c00140c00020c00130c00120c00110c00010c00100c000f38000d28000028000c28000228000628000b280005280009100008100007100006100005100001100 3 5 9 (.X 26 0x28544101218018548100c1400111400060403011414811414411411850412850411930410130400454c10121400050400050c04891410491410c91410091400131402431414c31414831410050c0 10 5 21 (.L 17 0x12800522810122804832810012800032804912810512810d128148c28100c280011280305281445281045281003280005280 10 1) (.L 13 0x122804832810122800032804812810c12810012804862810462810062801852810c5281005280 10 18)) (.L 3 0x161405831410050c0 5 22)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_3_3 : Ce 10 272 2 6 281029710476850 Gc1m4_1m34_1m4 3 1 :=
  ⟨33, 0x963807310724862056204620163847240623062296350638762073206320573176314731572996218621863573217621173193201729872496209724173007300729, 1, 0x4200104030358c14b, 0x9802, (.L 210 0x11401430410010c00cd0410070c000d0400cd1c10473413431c100d0c01d60c13560c10160c00000043411c10c40410070400011001d80411180410180400075800566011d858101858058d6010073400183401df34161f34101f3407c03411c65816065810c658100658000034000d0c058d1811c63416063417c63410063410c63410063403571811895c10065c00172401805c12405c10003400005c00011003410015c100110004100004005500100a2412d914134a18124a1811c01812860010192c02d36410132c04c92c159734124d5c12d26410132402404c10150000004c05420014c20012880012480010005c00015c135704134e2810180400406011d80014d80010077c01d87c10000801420410010811807c10024c11530813493816541414d41410941410062010015411c46010181010575410071000011400076000181800180000184c00181000187c00002000155c00170400175800181000001000150800087c300a20000634000d5c001704000108001d10201d50000204301308001414001948000628000028000f28000d24001724000c34200c24000b24000a2400092000187c001880000718001818001f18000700001800001f00000600000e3400155c000d5c000704001504000004001704001c50001d5000195000004c00194c00144c001778001d14001914001414001314001b70201b48001a48001948000710001810000010000758000d5800175800015800150800000800010800140800130800132c00122c00113c301140000b40000e28000628000028000d28000f28000e24000624000024000d24000c24000b24000a24000620000020000a2000092000070c00060c00050c00040c0 5 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_3_1 : Ce 11 546 3 7 281103011186499 Gc1m4_1m34_1m4 3 1 :=
  ⟨35, 0x2841843168415841a7450834a748a731683997315730a730a834073308415839973067302748a430284087418731974507320748283998347430843087305834184008400839, 1, 0x420010403d678f1cb, 0xa902, (.L 251 0x70401d604101604059b04101b04000f58004f6c159b3c16d63c101b5806de5813de58101e5800000042d31c101e3c03d57816c13c158f04100f0403d504101504004a54101578001528079b54129b5410156c001b3c05546c13d46c154028101b5005006c129b0015487813c878158878101b58001b0000087805486c15086c13c86c15886c10086c179b20101b2006c120101b00000a0000080406c10012810012000410000400490012c51c10143c07973c15173c10074c04c31c12c31c10052c000b0c014c2c10cc2c10130c000c0c04d00c13100c13c020101340000c4004c540130540120050101e5c05ca7811ce04100a5c03d75412955c10100c04c50c13050c14050c11c538100c1401533014133010d33010131406d32011c84c11484c14084c10c84c12c60c14da2c100c1404c01413001410081400084000080c03c22011422014022010c22010022000050000002402000813c20011420012420010020000010814cc6c15d55013841c11441c10c41c10c640101a2c02cc6810150402805410405413d500115500108e40100124100a00000128124a04178a6c104a6c168d2c10070400084c00074c001300000a24001b20001520000f5c001e28000a0400153c001550001f4c001b2800151400150000196c201930000c2c000224000204000e0400155c00071000125c20121000111000051000040c00060c000a04001520001b7800081c000748001550000850002250302284001f8400088400023c00083c001e3c001a3400207c302034000238001f4c001b4c001a4c00084c00074c001b28001e28001d28001570001b30001a30001930001330000214000814000714000e08300e04300e1400184420066000155c000f5c000858000758000f58001500000200000800001400000f00001300000c00000500000710001210000e10001110000510000240000e40000c40000640000540000204000f04000e04000a04000004000d2c000c2c00062c00052c000224000a2400012400020c00080c00070c00060c00050c00040c0 1 7), by decide +kernel⟩

private theorem c1m4_1m34_1m4_3_2 : Ce 11 545 3 7 281103011186499 Gc1m4_1m34_1m4 3 2 :=
  ⟨36, 0xa74827489730084128416839a730a8340748573017480840a430a745073208345841684197458741073328391839a731843187319731843074309834583487306730284018400839, 2, 0x420010403dc58f19160d65801b, 0xa9021000, (.L 233 0x1818019c60101870070c60101830001c5c061730170c5c131c5c100c7003167015d67015dc58101c5800000447176013185c10185c05cf60100f6000175806163c15cf58100f58058c3c100f30000c5c03e03015e030100c8008003013ce58170e5815ce58100030000c70000e58000e3013ce30180e30170e3015ce30158c38100c38031538138a54101538001528038054128054100054000030055800131800100060061b0010006c000000518544101114018844114844101120044a20100828028d2010193400083406423412023410023400813415dd58101d5805997410197406407410016c14621410005400195410006400016413416412003410803410006000016013c160118160128e0015c038118804100220138930120418104418114418100134020f34104f34128c54138080102214014788100f04020f0015cf0010403c10205c05cf80131558128e3413156016d560128b38124b3818881415dd3c100f7412ca2410003c000f80000f38000f34000074000f74001d5c002174202110000418001818001564000c3800040c00156c001558001560001530000c24000f20000f5c001a0c200768000714001804000204000f7400041400040c001528000c28000b28001128000930200a2400233c00003c001564001560001530000080000f8000224400002000222000112000221c000038000f38002038000b38000008001908000260300204300808000074000f74000004001904001804000804000204000e70002110000810000110002118000818001c18000418001f80300b7c000e7c000028001e28000c28000b28001128000e2800005c00185c000e5c001d5c001c5c00156c00186c00016c000768000b4c001558001958001858000c5800175800155000124c301240001140000034000f34000834000e34000a34000c24000b24000a2400081400071400041400061400040c0 6 24), by decide +kernel⟩

private theorem c1m4_1m34_1m4_3_0 : Ce 12 1093 4 8 281176311896148 Gc1m4_1m34_1m4 3 2 :=
  ⟨38, 0x6951185808583858b841b858084209447840a84069449840395069497949a855a84198410950b8550951b840194908439541b94495403951a944b54039499851795185406840295019500949, 2, 0x4200104048c4922566cf91b023, 0xba021000, (.L 279 0x1324024c4c10133003214c101384000c2004c884132120184c20100c84085230121230101230000004401220020e4813084c185320101320020e4c10133804df38101238000e7c04a13817e138100e84002120039184121184101184044084138f7c138f48130f48120f4810123c04a13c17e13c100f84000c8400008404478413c78413878413078410078412078410211c08531c100f7c000f8407d33c18533c10133c00131c00008403c04c11c04c18530010130004e30010230000018c102304159824102300000000501824061b24159b24160b24158b2410186c06046c10112004502011d02011c04412424c11cb2010166c00162c06d45812d45811d584100b5006d85012d85013c19013e40413937c10130003814c10014c159760160b6c150b6c101810060b1014df8410182c000b50060f2c150f2c11cf2c15a26c13cd60124d60120e3c13c734124734154d1c13ca34124a34100f9003c29013c728124728100f2c024b0813c22c185f4811ce4012103810175805c658101b24000b2406dc2412dc24101b8806cb88100f0803c108100e0400403815945c140e44100f0400403c10803c13545414df8c16da7012da7016c488101020001038000f38000e00000e20000e1c001138000f28000a2400103800101c00183c001824000f34000a44300d28000d24000d1c001c40201c6800211c001324001304001308002408000108001894002534001d6800127c00237c001f8400158400137c00022c00222c00194c301904301908300b6400059430061400037420040c001f8400165000158420155000185c00189400183c001138001038000f38001834002534000f3400138c001c6c001304002404002304000d54000f3000130800240800010800168800137c00127c00237c001c2c000f2c00162c001b2c00022c00222c001718001618001100000f00000e00000100000200001b10002210000b10001284001584001f84000e80001f78001c68001d68001b68000b68000f28000d28001c24001824000d24001b24000c24000b24001a24000a24000b64001850001750000f50001650000d50001550001320001020001220000f20000c20000b2000111c00101c000f1c000e1c000d1c000c1c000b1c00001c000a1c00091c00081c00061400040c0 9 19), by decide +kernel⟩

private theorem c1m4_1m34_1m4_4_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 4 5 :=
  ⟨8, 0x73211729763186355731563847314638, 1, 0x30308c0402c308b040, 0x5401, (.L 12 0x20c00000040000400070410070000070400000400020c0003043003140007180005100 3 2), by decide +kernel⟩

private theorem c1m4_1m34_1m4_4_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 4 5 :=
  ⟨9, 0x832118296831973587315831573848314738, 1, 0x30308c0402c308b040, 0x5401, (.L 13 0x30800000040000400080410002000000400080400081c00030800060c3006043006100005100 2 3), by decide +kernel⟩

private theorem c1m4_1m34_1m4_4_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 4 6 :=
  ⟨10, 0x8321182948318731973547386831673858315738, 1, 0x30308c0402c308b1c4, 0x6401, (.L 18 0x20c00000040071001011c11091c10011000401010072400070400091000092000031c30030430060c00020c0006140001000004000 3 2), by decide +kernel⟩

private theorem c1m4_1m34_1m4_4_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 4 6 :=
  ⟨11, 0x1929493179319831a835932148386931683859315838, 1, 0x30308c0402c308b244, 0x6401, (.L 19 0x20c00000040091001012410011000401011052410052400012400010000052800080430082430080c30081c00020c0007180005100000100 3 2), by decide +kernel⟩

private theorem c1m4_1m34_1m4_5_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 5 5 :=
  ⟨15, 0x472446215731163886354635763176208724462056205724572947296320, 0, 0x242009040, 0x0, (.X 85 0xc430100538030838114838100e20020b3812000c100b3803852c10052c000e2002c81413852010c52010052000000c01432010080c10080c00c42012001013802c134710100420010120134120100110000120010004120004100c08000c10004c0011403010803011003013803010c030100830100030000130134130120c0412c01412001410050c10c41410071000040c00051000050c000010000038000920000030000004000c0400051020001400002c00052c000008000c08000010000710000510000134000734000234000038000538000d24000020000c20000120000520000b20000220000420000a2000092000071800000c00050c00040c0 8 9 26 (.L 3 0x90c00c8241009200 3 9) (.L 24 0x40c010d0c100d0c00c534100534014e34100434014c34110c34138c3410cc34100c34030234100534000234000d38000d0c01483410883413883410c834100d200349201009200 3 4)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_5_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 5 5 :=
  ⟨12, 0x673818291738483168318731973583214738582948297320, 1, 0x2420090402c72cb203, 0x6401, (.X 23 0x62012c42010c42010080000012010000c00042c000120000420000100000b0000080000042800002400070800000800081800072030071800001800061400040c00000c0 0 11 9 (.L 8 0xc00080c10080c00000051c22c100b0800802c100b000 3 0) (.L 3 0xb2002002c100b000 8 11)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_5_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 5 6 :=
  ⟨12, 0x973568316738483187314738173883211829682958297320, 1, 0x2420090402ca24b206, 0x6401, (.X 26 0x18420100228000200008028108a00120a00100a00000128100728100228000a04000a20000420000a20300a1c000b1c000418000200000a0000010000090000080000070000060000050000040c0 6 8 12 (.L 9 0x900000224100224000900008a24100a24100a240000004008180 0 9) (.L 3 0x6000008181008180 0 6)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_5_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 5 6 :=
  ⟨12, 0x783818384838a83549319831932119297931692959298320, 1, 0x2420090402c32cb1c9, 0x7401, (.X 24 0x1c10010060410070000060401c10011800412451c10000400090000070000002c00002800091400071400031c3003180008180000180007040000040006040005100003080000080 11 0 26 (.L 8 0x90000072410091c00000050c22c100b0800802c10002c0 0 9) (.L 3 0xb0400402c10002c0 1 11)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_6_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 6 9 :=
  ⟨17, 0x86359635072496218621073017307621572917297320472463201638972487240622, 1, 0x30200c0403023cc050, 0x9802, (.L 40 0x100400000050023c03cd08100234008734100d1c03401c10001c03400811c20010020003c408100408100408008010104f4010403c10803413c034100d1c00040800043c000f34000f40000400000200000f00000d00000e00000b00000c34200c24000004000a2c30062800092000021c00061400040c0 1 16), by decide +kernel⟩

private theorem c1m4_1m34_1m4_6_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 6 9 :=
  ⟨18, 0x16386320a7241729a6218621a63586357621572907240730173047247320972487240622, 1, 0x30200c04030f2cc04a, 0xa802, (.L 41 0xa04000000500f2c02cd3c100f3403ce34100d38034f38104b2812c03c13403c13c20010000800100810100800804010402c10023c13423c12c034108034100d3800114000004000002c000f08000008001008000034000b34000f38000c34200c24000b2800001800000400092000001c00051830050c00040c0 1 10), by decide +kernel⟩

private theorem c1m4_1m34_1m4_6_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 6 10 :=
  ⟨18, 0x163807301730a6358635072463208724a621862173204724172976215729a72497240622, 1, 0x30200c04030238c28d, 0xa802, (.L 41 0xd28000000500e08038908100908008524100914024214124008100008038b08100b08100b0800802c128e34138128104038138024108024100914000024000e2c000e00000b00000b44000040000004000e24000024000f40300f1c000e34000030000b0800000800012800082420042000071800021400040c0 10 13), by decide +kernel⟩

private theorem c1m4_1m34_1m4_6_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 6 10 :=
  ⟨19, 0x863516388724b635073017300724b6218621572976217320472417296320b724a72497240622, 1, 0x30200c0403033cc412, 0xb802, (.L 42 0x1240000000500f0c03cb0c100b0c02c50c10052c02c21412c008100008000408140f4810040800801013c14010c02c10802c10403c12c03c10020c10123c000f0000040000000400044400014000052c000f2c00002c000038000d38300d1c000030000a2c200a2000092000071800050c0005080004080000080003080 16 18), by decide +kernel⟩

private theorem c1m4_1m34_1m4_7_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 7 9 :=
  ⟨5, 0x76215729962186219724, 0, 0x74201a040, 0x0, (.L 8 0x400020410020000020400000400010820011000040c0 1 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_7_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 7 9 :=
  ⟨8, 0x9635a63576215729972496218621a724, 1, 0x74201a04030018c0c7, 0xa902, (.L 24 0x70c00000050c21c10070c01c10c10001801820010020000010c00010810c20410020c00800c10400c10020400021c00011c00010820011400020000010000021800051000000c0 3 7), by decide +kernel⟩

private theorem c1m4_1m34_1m4_7_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 7 10 :=
  ⟨6, 0x862157297621a6219621a724, 0, 0x80201d040, 0x0, (.L 9 0x400020410020000020400000400050820050420050c00040c0 1 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_7_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 7 10 :=
  ⟨9, 0xa635b635862157297621a724a6219621b724, 1, 0x80201d0403001cc0c8, 0xba02, (.L 25 0x80c00000050080c00c12010c22010001c01c20010010c00000800c20410010810020c00400c10800c10000400080400000800080800070800010800060420060820061000051000000c0 3 8), by decide +kernel⟩

private theorem c1m4_1m34_1m4_8_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 8 9 :=
  ⟨3, 0x963586388635, 0, 0x74109a040, 0x0, (.L 5 0x40042001002000002040000040 1 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_8_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 8 9 :=
  ⟨3, 0x963586388635, 0, 0x74109a040, 0x0, (.L 5 0x40042001002000002040000040 1 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_8_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 8 10 :=
  ⟨30, 0x57618724476186218730062386354638973186201638a731632057317631762196214731572996205638732117290635a72497309638a63586389635, 2, 0x80109d0402d024b31630508c717, 0x5401a802, (.L 494 0x1644058c44100c44030844100844020d44100d44044a34100a34029534159530130354101630000004524140144230100230030808144220100834009020135020145020101020004240120240134240144240101008040b08120b08130b08100a54000a68059a54129568154f68168f28109540145540101024040f2414152413d524101654000a54000954058454128454124454101668058168101510040404168404158110124110154110100168000110068e04110e0410013800433810022c00832c140f34128f34154f34140f0412413c131d54154374101024024340154340169b28100a6c028f6c168f6c100d4400166800093c000f38000f34000f68000f2c000f6c001b6800100c001b0c001d6c301d0c000c0c000b0c040f0c16cf0c174f0c130f0c12cf0c100a3c000f0c02953c10553c13553c16953c10d53c140f54174f54130f54100f5403c65410065400156800150c018e54168e5410ce54100638000e54000e0c01803815403810c03810003800101001840013840010c400140010154010105910101604000124000108000164001910000a10000610000464300010000e10001a1003040812821011821010021013821015421016821013080c10080c02070c168728100220000a1c00070c02070812821c10c21c100e0c03850c12c50c10076806971c10063803851810171c01c55c10060000001000000c01850011050010c50011c50811853c10c53c15cf14108f14100f14138f1413c52811c52816852810021c000210000a14001714000f14000614000014000e1400056800052c00050c01c50811050812821415c21413c21411821410021413821416821412c21410c21410021400000044081010c51c11581811083811473815d27017144814915010144400910414014415014410014403820416820414420417144811482c14023410174804815c14825c140f0815cf08154f7410177007195c10084402034413034410813c13413c15883010883011083010c83010014800144800424815024810cd54100600000654008d18100d18154d1810093c02593c10993c13593c100f6400193400001005c06413c064134064111900100a44044228100a54000e54001568028254138254168254144254101654000954000d5400150c05815412415410815413415410c154100634028334120334118334100d0c100a0800022000021c00021800021400021000090c000d0c00110c02830812030811c30811830811430811030812420c13420c14420c10100400013c00013800013400015400016800190004000415c00413c00413800413400415400416800416410010020c00010000c008104200164200108d68104958100264008164108f30154f30144f30108d38120e3410170400405c108f40100f40134f40154f40144f4016503c134b3c108f2c13ce6816ce6811ce68120c40164c40110c4012d030164e5c10025000815010000c00810c10010c11472013881c16881c134e2c100814000810001930001d30000c10001030000f54000f30000f2c00081c00083800083000082c001444000d6800160400162400012400100800170800010800090800103030103c00173c00093c00023c001020001620001064000164000964000f64001c64000f6c000a1c00081c000f74001000001700000100000200000f00001738000238000f38000838001938001b38000738000038001034000234000f34000834000034000e34001054001654000954000254000f54001d54000054000d54001030000230000f30000830001930001d30001530000a14000f14000814000714000614000e14000150001c50001668001768000268000f68000868001b68000068001a34200e68000d68001010001610000a10000110000910000810001910000610000e10000c10000510000660000560001748000248001044001644000a44000244000f44000d44001544000c4400144400134400124400102c000f2c00082c000e2c000d2c000c2c00052c000a0c00010c00090c00080c00070c00060c00050c00040c0 17 22), by decide +kernel⟩

private theorem c1m4_1m34_1m4_8_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 8 10 :=
  ⟨32, 0x5761a724a72957319731476186355638a731163896209621972947247630632087245621862146389638873076311729462197304731a6217321a63586389635, 2, 0x80109d0402dc60b14c31e08c3d9, 0x5401a802, (.L 509 0xc4003054010054001434010100c00c44010d01010101000040c04151010d510101010001510011454100c14000004570960101454055b5011135410156c00154c055b4c161b2415096c14c96c10096c02476c10186c00156c00076c06066c15466c11c66c10066c06111816d118100644018d4411823411414010c140141604105858160270101c08071808170d60124d60118d60100d18019334109334101834000d08000d4c000d4400010c06013410813414c13414413410cd04100d04034704170934100d2405495013542417090815494c10150c00c65414ca18144a18100d1c03491c100d1c000704000718000e1c300e2400091c038b2411cb24101c6000185800180807116015916013516012516010916016d16010ca04101424001824000e24000d2400091c00094c000968001f6830157c00156800150c07c95416895410c954101424000e24000b2400152400091c00094c05062413862412c62415462411c62410862414c62410091802401816c01810180400160400010800014c000140001844001644000244000a04000a4c000a44000a18001418000e18000d1800151800062830001800071800064c05021813821813421815421812421810021811c21814c21816c218125e54125e2c100b7800157800097800060802c278154278124278119e08101e0800000046403c13d20011833815415012415011815013540416160810076c00531c10931c16d31c109338100e4c00074c038b4c154b4c11cb4c100b4c04dd2c101d2c07572c10172c054b5015d42c10142c00141800146c02d15015515012515011915016d15013544410144405134415900411d00410900410160400014005820411c20414020410004805005c14970010170000115c15d04415904410904410514010164400114005824414024411831c101404051304104a58128f5816503c15903c10103c10163c00123c00103c05823c14823c14023c10162800023c05822813ca0811852413091414091414026410174404425c14cb18100a0800812814022417090810812414c12410074000100c01cb40114b4010cb4010154c00156c00154000425414c25416c25414425414025410142c05042c154b1010cb10101d2c00172c000b4c000b40000b10000e08001508001e0800070800060807422c15c22c14c22c14022c11022c138b08154b08178b0811cb08118b0814ca24100a24000a4c00001802402814c028118a00100a0002810010004c00003c04d10013d100161058140224170908101824000c2400094c06112413112410912414d124108970129c24119c2414583010104810904810014c005b4c13031412c31411831412450c171934100b0802db0810186c000b6c00134406116c12d16c10916c14db4410016c001b4400406c14406c10090400011400816412590411590410193c001c4400094403d16417194412594410812c128570118570105434145434101404001444004050144050101944000044000244064144100144108144101904004064170964114964100004004200100a0c000a14000614001c1400094c00091400096c000b44001544000a4400014400064400113c000c4000124000101000070c00060c00050c001c64001d5c001858001c34001434001934001834001830000e2c000b54001c28001c14301c24001424001924001824000d24000c24000a24001f24000b78001578000978001400001900001700000900000d1c000b1c001804000b04001504000a04000004000704001c18001818000e18000b18001518000a18000918001e18000718000118001c08001d08001408001908001808001708001608000d08000908000008000108001748001d4c00144c000e4c000d4c00094c00004c00074c00024c001c14001914000a1400091400061400146c00186c00096c00006c00026c00136c001844001744000c44000b44001544000a44000144000644001344001b44000968001940001840001740001640000c40001540000940000040000240001240000540001410000210001310001010000a3c00123c00113c00103c000e0c000d0c000c0c000b0c000a0c00090c00080c00070c00010c00060c00050c00040c0 16 12), by decide +kernel⟩

private theorem c1m4_1m34_1m4_9_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 9 5 :=
  ⟨23, 0x16388621173196389620062357246320962176215729172997249635863557317631862087247620562006224620, 1, 0x108004030a24c108, 0x9802, (.X 116 0x110404430410001c00070400021c10421c134b1011c10010021c01c60811cb4413ce3410110c04420c100244000218045008119008108818100044045000108920101140044f40100f4000101803c140118140128138134e0413812410812411c904100f38000e2c000f04000904000e0400070400011800100402c20414020412820410c20414020010400813c04010404012461c100f44001444000d44000b4400111c001244000240000204000008000040000f38000f3400054820050c000f44000e0400071800020c00000820003c000f58000510000f10000f38000938000f34000434000e3400153820153400000800090800142c00042c000d2c00022c001344001244000b44000f20000920000d2000022000091c000b1c000040000f40000240000004000f04000904000e04000d04000204000704000d30000228000b2800091800021800081800071800011800050c00040c00020c0 1 17 36 (.L 28 0xf3403c434100f1000043403c810134810100420000000500928024e28128b24100e2800092c028b38124e2c100e2c03812c12d43810143803815013c134101404000d04000b0405110413510412d1041011040 13 15) (.L 7 0x111c01c04410004400111c00014411c1441011040 7 17)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_9_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 9 5 :=
  ⟨35, 0x97210824a720a73867384824183118295824832108319735a82447380723a7211738732087216831a73587318320083048316829183058319824672097208720572007224720, 2, 0x108004031638c1972cf78b295, 0xa9026401, (.X 227 0x112411c15411c100154d28100d2816504c16d04c154e3410002800001c028c0011cc00100130100d00035a00100130000d68031a04134168100168100168004068130f28144f2811cf24141b5014130415814c15014c101124001724145724138d1c104d1c130d1c13c83013483012883011c83013805413405410405410172406505c12505c130b0410016805820415020416820413800810400813cb20134b20128b2011cb2015d100135100131100119b64159b64151b6414196c15413810013810813814c138130d3c12cd3c144d3c120d3c179928155928124d5c10141c001b4c001344001050000d5000165000140000146c00140800142800146000144400141c001c60301c6400066400195800195000196c000e04000d0400010800014c00014400205000192800011c000a1c000f28000f1c000f2c00012c000b28000b20000b1c00048020040c000f28300f1c300f34000d30000d50000d2c000d28000d24000d20000d1c00010800014400082c300c2000012c000c2c00192800014c00050c001c64001e6400066400224c202240001740001940001734000f34000e34001004000e04000d04001958000610001e54001954000e54000d54000154000f30000d30000130000184001650002050001f50001700001e00000e00000d00000100001500000c00000c74000f2c000d2c00012c000c2c001c6c00066c00196c00106c00166c00146c000e08000108001608000008000c6800006800026800194c00104c000e4c00014c000f28001928000d28000c28000b28001460001744000f44000644000d44000144001644001544000c44001444000014200008200044001344001244000a44000f24001024000d24000f20000d20000c20000b20000a20000f1c000e1c000d1c00011c000c1c000b1c000a1c00091c00081c00060c00050c00040c0 7 30 18 (.X 8 0x152800000053ca78155e28101e2803c778128778101e1c0 19 20 3 (.X 20 0x38d50104d50100d50144d50138050134050104050100e50000d50001400001444038150134150100150144150100e5000015003935010535010144c0 17 10 12 (.L 3 0x1544054a44100a440 17 21) (.L 22 0x21c00811c11ce08100e08008738100e1c00011c03941c10541c10141c00021c05001c10801c10001c01ca0011ca50101428101428000028051128101128100a440 7 2)) (.L 35 0x1944044664100664000644065718145718165644144164101718000004500e58039358101644044158159b38100e6c03936c16500410190400100400015806540414140415940410536414536410015000194c00164c001b4c00535016544c15944c16d44c10144c0 17 25)) (.L 16 0x1e24024f78100f78000000401528028754101e24024078101e0000151c03c778100778124778155e1c101e1c101e1c0 9 30)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_9_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 9 6 :=
  ⟨32, 0x972087201830472048246829a738183118299824a824872197219735a7356831a72108248731083108300723a720732017388320682483214831672007225720, 1, 0x108004031544c592, 0xa902, (.X 150 0x840001004001000020240104240100240100240040d08100234008534158450140100151728150a5812813c15413c10100004060013410813c144100118100640000604000a04000d14018504128504134114100114004014104008105654101604005e5812135010535015971015045c120d40118d40104d40120f4c104f4c104278100114004214100214101628001028000a54000a00000a14000a30000804000204001104000d0400183030046000045800083c000f4c000f04001104001004000828001028001e5800020400021400020000001400060400133c20144c001404001428000a5c00045c00040c00063400100c301034000f04001304000d04000a3000012c000a24000808000848000460001f24201f78000278001f58000858000458001e58001d2c300674000840000640001c08201c0020087000066c000850001250001a5000045000165000082800162800192800045c00185c00165c00145c000a5c00083c00113c001654000a5400084c00144c000f4c000834000234001234000634001034000804000204001104001004000f04000e04000d04000a3000012c000200000600000100000a2400081c00021400061400001400040c0 10 8 13 (.L 24 0x1650050858100858001650021258151258101258000000501154044f54120150154a44101128000f54044f28154a3c100a3c00140403c128150a04100a04050a201048281008280 20 22) (.L 10 0x1000040a00101028000a00040128100128100a040408281048281008280 0 16)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_9_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 9 6 :=
  ⟨37, 0x183809311930093093200924a8209820b82049247820692448200823b83858381929b8217838b924a924a82119319821b8359321792979318320a8359831693149315931682008225820, 2, 0x108004031130c4072c948b0d5, 0xba027501, (.X 240 0x2060c14d86813544411815411805411405411005410c05415400410c10015640414d80812051010051015c14c14414c12061413061410061416011c11470410c704100600019b0010016c10066c00016c06d90410016400406411c86014c86013062810533415489012891410066c01886c10486c12cd1c13574414c13014813013026814c26814cb50134b5014542c14142c12cf4c10016006d80010406012cd3c10016405c20415020416420414820414420413010814c10810400811461c10c61c154b10148b1010085c00065c00155c00170000174400170800173400171400177000235c001e70201e7400142c00112c00102c000e8c300e2c001a74001900001a08001208000008001a60000060001808000b1000051000050c00040c000524001a4c00144c00136000130800240400070400013000016000010800011400010c00085400080400085c00084c00086c00080000186820180020180820086000080800060400065c00062800061400091430091030090c30062400060c00014c00133c000184000f4c200f34000d2c000b1000242000081c00081800071800245400085400065400240400080400070400060400150400155c00235c000630000130000c68002284302280001e74001a7400084c00014c000c4c001a4c000184001548000148000c4800086c00196c00206c000800000600001500000100001900001b00001744001a4400144400017c001e40001440001d4000062800133c001770000860000760000160001a60001360001b60000060001160001060000808001508000108000c08001a08001408001908001308001208000008001108001808001438000734000134001434001334001134000a34000f3400175800152c00142c00132c00122c00112c00102c000f2c000e2c000d2c000814000714000614000114000c14000a14000810000b10000510000624000a2400052400080c00070c00060c00010c00050c00040c0 5 18 14 (.X 10 0x1445410c45410151400151001435411035410150c0000005245481012140 17 12 0 (.L 42 0x182c02d06010106000102c06074012c74012d160100740000004500c4403134416012c10532c16132c10134400132c04544c12d44c10144c04c150150d0412cd0410015000013400012c00116005110413510412d10414c14416014414c24416024414da44161a44100144001a44001108004c44168c44108c44100c440 11 24) (.X 21 0x2065c15465c10465c10065c11805c10405c10085c00065c00155c00170002015c11815c15415c10015c10015c00535c10174c05d14c10134404cc44100c440 5 23 34 (.L 16 0x8140215141008540202541008140545081202141542141002140081141001140217141557141057141097141017140 5 8) (.L 20 0x80c02150c15442010081002151010085402005411005410c05410001000000c05450011050010c50015401410155c00001405455c1017141017140 3 8))) (.L 17 0xa2402922410122400000040150c00c454101228028c48155210100c480012100305481285481105481245481312141012140 9 10)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_10_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 10 9 :=
  ⟨6, 0x862176215729963583218635, 0, 0x541095040, 0x0, (.L 11 0x50801410810010800400810000400050400000800050800010800051000040c0 2 5), by decide +kernel⟩

private theorem c1m4_1m34_1m4_10_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 10 9 :=
  ⟨6, 0x862157297621963583218635, 0, 0x541095040, 0x0, (.L 11 0x50401420410020400400810021400020000020400050400000400050c00040c0 1 5), by decide +kernel⟩

private theorem c1m4_1m34_1m4_10_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 10 10 :=
  ⟨35, 0x472476315731473106381731073017305620732086207620962186218635732157291638a62146207621632087240622a7291729a72407310729a638a6200623a63583219635, 2, 0x54109504030808c31454945519e, 0xa8021000, (.X 167 0x9620101620010840109020159020101c18071e18101e1800000051894011094011827814091c13493810102004092013503813423813883011c14010102400093402090811890814422414022413422413832014020412550810550813950810025400022400023805410812410813810813890c131b7013081011c62412431011c31010100400424013196c101930065830140b08109654140b70178b70110318124e5416576010020400400815532410532413932410090c00080c000e0c00060c00040c00102400103400070c00091000061000040c00022c00102c001e2c00094c001d1c30137400181020185c001c2c001c30001c6c001f4c001a5c001b7030196c00207c302180001338001e2c001034000f68200f34000e34001108000240000254000258001058001558001988001484000278001c78002180001f4c00154c00094c00022c001c2c00102c001e2c00097400137400020400100400150400130400092000196c001c6c000200000100001960001a5c00195c00185c00193000083000183000173000091c00011c000238001038001540201558201538000938001438001338001238000138000838000c38000918000c18000718001134000234001034000934000c34000f34000e34000910000810000c10000610000b2800090c00080c00070c00060c00050c00040c0 14 12 12 (.L 31 0x1c1807101810101801874010101c04041c10071001c610100610019c10101c10010870101c20001c18020c70118c70110c70101c30071030101030001c20030840110840171020101020040220100220000004401430050e30100c380 6 28) (.L 3 0xc34034e30100c380 13 12)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_10_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 10 10 :=
  ⟨37, 0x5731472407240622b635b6384731762107307320173017310623b621a6215729862107319621732176208620b6201729b724763106388635562046208724072916386320a63583219635, 2, 0x54109504030c80c18954d11514a, 0xb8021000, (.X 208 0x38c5c18173014450c101c1400050c070a1410ca14100a14000000538d5c101730080d3015cd3015cd4c14d25c118c38128d1415cd1410110c00d54410173402823418023415c23411023410c25410c22412540815540813540810025400025000023405410815010813410814c14810920410120400424815510413454c10965c13565c13525815e17017101810110c00c944100944045d2410925013544810544810094400020404412410890410090400402410a05c118d44114d44151134149134159134105134141a7011994411594410150c008b5410cb5415e18014d838115838135838118d64114d64141b68155d50145d50172128101814001838001360001918001914001c1800173400194c30194400064400054400113400217000212800218000215c000248001748001758001258001448001e44002170001c68000b54001a70301b6800145c201448201458201474001814001834001360001838000538000e34000f3820103c00247830242c002170002128001c28000b2400236c000b08000a08000908000b54002188000950000250001550001c40001b4000218000028000097400157400147400101800191800215c00025c00205c001f60001360001914001314000614001814000248001448001748000638001838000538000900001020001544001444001e44001d44001944000644000544001244001c68001b68001068000210001934001334000634001834000534000e3400113400025800175800125800115800090400020400150400140400130400120400000400110400103c00063c000630000e30000d30000b0c000a0c00090c00072020070c00020c00060c00050c00040c0 12 32 11 (.L 9 0x110c00c64410064400060c04491810c9181009180000045020300 3 17) (.L 27 0x1c1407171410171401535c10135c05ce4c10133804c538100538015c38101c38038c70101c14001c30014670138670130670101c1807171810065c001c30018c5c138c5c17173010173005e0301020300 5 28)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_11_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 11 9 :=
  ⟨6, 0x163887246320963597248635, 1, 0x24108904030108c100, 0x9802, (.L 11 0x40c00c01010001000000050011010020400000400011000000c00050c00040c0 3 4), by decide +kernel⟩

private theorem c1m4_1m34_1m4_11_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 11 9 :=
  ⟨7, 0xa6351638872463209635a7248635, 1, 0x24108904030118c100, 0xa802, (.L 13 0x31000c0101004000000005001101042181006080002040003140003100001100003000001000 4 3), by decide +kernel⟩

private theorem c1m4_1m34_1m4_11_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 11 10 :=
  ⟨15, 0x17299621a621862157297621062207240730173047247320a635a7249635, 0, 0x241089040, 0x0, (.L 28 0xc38038130100c04030d04100d04004234104034104230130808100d08000d30000230000204000c38000138000d00000100000220000c20000620000b34200b30200b24000a2400081c00051830050c00040c0 14 12), by decide +kernel⟩

private theorem c1m4_1m34_1m4_11_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 11 10 :=
  ⟨7, 0xb635972416386320a635b7249635, 1, 0x24108904030118c140, 0xb902, (.L 13 0x50c00c01410050000000050011410421810050400060800010800050c00040c0001000003000 3 5), by decide +kernel⟩

private theorem c1m4_1m34_1m4_12_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 12 9 :=
  ⟨33, 0x173086205731762076319638562046207320472417319620972407309635063863201638872447314729862173215729863576210623172907290731932106228321, 2, 0x60109804031448c3885453d5111, 0x98021000, (.L 185 0x131004c21010021001030810020c00950c10150c00c45410151001135410135405544c101310001350054e4c110e4c150e4c10133804c23810023800135003940815540814c250100250009250101250000004400e20020938100938038b24100b3803942c148b50100b5005540812c25014825010131004d110100444000000511244110548150548100250001214054508110508150508148214138a2410850c12463810021400811413c114114b0810022c00812c114b04100b0400011402c00411400410c41410092002072413984c138528100a1412ca1411465412872c12472c10000400020412c204154610125c20118c24138c2415460c161d3810814c14c144100248008148155438100004000b0400120400014400013c000e3000091800063800065400061400061000063000060c000a3800160c300a5800130400133800021400014400013c000d30000654001514001510000a14000a34000a1c00081c001360001d6000204c30206000000800002c00022c000028000b28001f54201d7c000b24000a24000248000b48001304000004000204001204001d38001838000a38001f38000938000638000970001e34301e70001d68000654000e54001c2000066c00196820194000185c000a14000614000e14001514000a34000a58000558000610000e10001510000510000e5000155000055000134400124400014400013c00103c000930000e30000d30000b1c000a1c00091c00081c00020c00060c00050c00040c0 4 19), by decide +kernel⟩

private theorem c1m4_1m34_1m4_12_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 12 9 :=
  ⟨34, 0xa321462097245620a6350638073107294731a62086200623a6380730762047241730732017291731632016385731763186358621872457297321a7247621932106228321, 2, 0x60109804030474c1c954f31569c, 0xa8021000, (.L 192 0x1468052168102168069b84101b8408586c10186c06da6010186806946010146006045010146800141006075016875011075010141c05211c10211c00141006048411c484152110102110085d10101d1000000440091c02431c10070c02481c10c81c10081c01df2016048417611010087c02017c101468051c68101c68000000502110060f84110f8411c50c10c41c184f6c101f0407cf04110f74184f68170f6817423c10423c13c17013da6c17015013c130101d3c03e17411d05010213c05018413c18410023c03c10811c46013c80810210400428414131c100f0402053c10453c11cf1410210400028400028420022000812011480410080402000411400410000400420016d66013d66016966011432010213c001d8408427410d610101d08008174101858000f58001a5800161000160c001b5800183c001868001858000714000f14000e6c30053800176020135c001d04000004000804001c0400013000141c00191400131c001378001340001404001c04000130001150301140000b64300b2800050c001d84000284001b84000200000220000920000020001470002078200d8000181c00131c00183c00023c001b3c00073c00077c000f7c001868001b68000768000f68001378001d04001404000204000004001c04001858001b58000f58001a58001914000014000814000714000f14001810000710000f1000161000135c00075c001654001440001340000740001240001140000f38000538000d30000130000928000b2800090c00080c00070c00060c00050c00040c0 26 20), by decide +kernel⟩

private theorem c1m4_1m34_1m4_12_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 12 10 :=
  ⟨35, 0x47245620972473204620632076208620862117308724a72476211731863557295731763116380638a63507300729a638a62017290623a6210731962173214731a32106229321, 2, 0x60109804031738c61454941530f, 0xa8021000, (.X 182 0x3805c12971c13875c10170000015c100c34034f30100f3000000053093c10170405c90415c938100e2403091c12891c13872410472410075c01c95c11c91810072401c12413c124100e00000538125a1c12414011801c12401c10050800811411050412450410050410050400090400070001000411400412400411c100161728160910100424118c2412566811020411135010144c04d15011161412561416193412535815164c165c6012444c100100004200171f64100e00000238100e0801c13810813811c13413c13410813411882812482810051c104714128830100724000c20000620000920000704001004000f04000e04000504000100000c28000a24000a20000620001834000d04001934001b28201c6c000704000714000e14000768001810001518300454001934301f64001870002170001f70001e84201e74001a1c201a1420166800042400040c00134400120c30124400073800185c00183000227c001870002170001f70001458001810001610001880001780001f64001c64001074001e74000c18000714000e1400161400041400186c001c6c001828001728000c2800045400164c00044c000768001668000f34001934000708000e08000408000508001824001724000c24001624000424000624000a24001524001324001444001344001244000704001004000f04000e04000d04000204000c20000b20000620000a2000092000070000040000060000050000020000010000040c0 4 24 18 (.L 35 0xc3403473010073003061c10071801ca18100628018c28100c28030d28100a34029734101734000c3405d83413183412983410183403426010180806200810200800878010078000173408171c12971c13475c10075c01ce5c100e5c0000044018500504601018100 13 12) (.L 3 0x18040044601018100 1 24)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_12_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 12 10 :=
  ⟨35, 0x462047247320b638173163201638862157315729473147291730073076217631063886355620b6359621b32106230731b620762017297321b724862007298724a32106229321, 2, 0x6010980403063cc0d1548715112, 0xb8021000, (.X 196 0x3cd1812863410151005521010121000000051084812883411083411883c13482c13c22010063403c818134818171720149720121408120e34100808020f0812017015c170121b3814991c12014811c14816414815c14814916410194406534415490c100f20020d3c10083402013410595c10080405072016c72010472013872010c81c11d444105464145464100f3403c234154234150e0810023400023420023800813813413810140400190400013800015c05000411c00416400413800415c00410083400010000013405020411c20416420413820410020415c20413420410875c10075c10815414815410c628120c28110c2811d46c125654100f0800813c128c2c12c420126058100830000c2c000c10000a20000a30000a1000052820091400090c00085c000f0400150c000940001b38000764001404001438001444000170000138000100000148001654000a3000075c00070c000c2c00185c000154000a20001420002240201d88001b3820146c00141c00081c001b1c000a18000818000958001408000808000708001464001364000764000264000f04000204000980001654301680002180000a30001f30000830001e2c300778000760001d70000170001438001b38000738000238001400000700000200001900000100000e0000082c000c2c001a6030136800091400085c00075c00025c00195c00185c00005c000954001654000154000148001548001444001344001244000940000f34000234000e34000b34000a10000810000c10000b10000a0c00090c00080c00070c00060c00050c00040c0 3 7 14 (.L 3 0x120c04870c10070c0 3 18) (.L 31 0x1510054d10100d10010b34100b34034a2c100a2c02c428100a10011528100a5402865410065400151002835411835411035410150c054d0c100654000d0c054d1812863410c634100634034f18100f1800000440110c04470c10070c0 4 21)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_13_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 13 9 :=
  ⟨32, 0x96384620863557299620072476315731473117308620963586211638062207309621063856200731762106230729732117311729732076204724972487246320, 2, 0x4200104054649524e30250c05d, 0x10009802, (.X 162 0x23c03d40810025000000047400413c00410404414050410401411402814402812820010010811804811034810120c04800c12803812403814501410454011054010426c15000811820014850c149640100a2411933c114404128110118110130918118b4c10022812cf4415113c14113c148e4012862012462012c81814c818141138101b28000a14000a08000a04000a24000a10000c2800092000073030081c00081800014000004400113800003c000c28000a00000a24000a20000a18001720000f18000f4c00124400144400114000113c000418001b2800000400003c00000c00185c301960000b44000b3c00133c200b4c00156c20151000114000164000011000043400040c001b28001f28000c28001214001b08000a08001d00001e34201e00000a00001200000500000200000050001d64000b70001244000544000044001444001b04001504000a04000504000204000004001168001258001640300558000c24000a24000024000124001960000b2000092000172000124000054000114000164000081c001510000510000110001010000b3c00003c00143c00113c000b4c00084c000f4c001238000038001138001038000f38000434000c18000b18000a1800021800001800011800091800081800071800041800050c00000c00040c0 8 17 12 (.L 44 0x1218000004400938039024100940040f2410093c024c3c100c3c030a3c100a3c03ce28100a38039028100a40029b40101b4006c24010024000094006c140128140108140124140100140040f0410024000013c040f0810423c10023c03063c12863c10863c12463c100f1804911813d118118b44100b4400111802c8441188441011200 6 18) (.L 40 0x1118001018044418140418101118000418045218141218111218101218000004400938039024100940041124101124024144100940045004124140145010101010041110100140041104104544110544100544001104001110014a44104a44110a44100a440011240011180288441248441188441011200 6 17)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_13_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 13 9 :=
  ⟨33, 0x46204731573186357631862117317321572976210724a6210638a635062216380730472417307320a638073156200729a6207620862017290623a724972487246320, 2, 0x420010405454552543034cc05d, 0x1000a802, (.X 144 0x150c05530c10130c00000047400415400415032415021010514811114811cd44115b54104d4011cd4015020c14c20c11576c10055c05da1410432011411c11011c11404410404411004415d96814d25410403411003411420011020015000814c00812c914155240135048141250100108100510000010000b1000091000040800081000051c00011c000710000620200718000554000054000728001448001348001148001548001004000110000810000004000054002028200080000010001a5c00195c000728001048001448001548000e40300e34000734001234000710000d10000408000b10000568000500000074000044000504000004000564001a2c301a64001b5400005400197c00005000105000155000008000004c00154c00052c000524000124000b24001e7c301e70001d70000120001b54201b5c00055c001a5c00195c00185c00051c00101c00011c001148001048001648001548001448001348000034001134001034000134000f34000e34000734000510000110000c10000b1000091000081000072800050c00010c00090c00080c0001180007180005080000080001080004080003080 9 21 10 (.L 31 0xb2402552c10152c02c45410151005541010141005101010101001084010102002034010100c02014011014010c14010100404150410015400100c00435414150c10152400150c02c55412455411055410c5541005540149541015240 9 11) (.L 33 0x74804851c10051c00054801d11414911411c54410054400000440142405102410102402414014901c10101c04121c101004041204104d4811cd4810014800074800123400444811c4481344481012100109481010240009480415241495241015240 18 7)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_13_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 13 10 :=
  ⟨33, 0x4620063557298621a6200724063856205731862086354731872417307620472407317621732117310623072973201729073076311638a6210622a635a72497246320, 2, 0x420010405491952da3020cc516, 0x1000a802, (.X 165 0x2821c10070800021401c30811430810020c00000042005015805015027013002812402815062812c068125d14114004128004150610104610130610140b24128b24150018104018130018124018124f7413ce24174e24150a2011c82813020012c20012420012800810c008100108128108100230129250121100128810128c2c101400000150129404101a2012046812041410c414120a44101430001030000030000230000c2c000c28000c24000c7000103000144800177020125c00142000081c000524000d40300e34000e24001948001d14000014000044000810000710000610001a1000040c000510001228000e5400072800140000080000206420200000081c000f38001408000008000708000e34001404000004000204001d14200f74000e74001430001030000030001f30000230000018000718000f78000014001d14000614001470000270000c70000868000068000810000710001b10000610000510001a1000194800144800185430076000142c00102c00002c00022c000c2c00084400004400145c00125c000058000758000e54001428000828000028001320301328000728000228000128000628000428001228000b28001128001024000024000f24000724000e24000224000d24000c24000b24000a2400080c00000c00070c00060c00050c00040c0 9 5 9 (.L 55 0x624000004401a2c06882c10082c02052c10052c02d014101014040c14100c14014330100c0c00c830100c0c03060c12451810c518100614018a14100830031c2010087007022010080800082c00942013142017142012d420101420020450100528050a1011442810141000042805011012811010011001050410080800011400052802050810421412821410021400062404091410891413091412c9141185241005240 9 6) (.L 26 0xa24028724100724000a2401c624128624100624000004401a2c06882c10082c02052c10082c02cc2011c428100830000428020430128c10100830000c1002053011053013091412c9141005240 9 10)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_13_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 13 10 :=
  ⟨31, 0x47318621572973211731762186357631573107310623b638b6201730872407291729b72447247620732006381638b621b6350730b7290622a72497246320, 2, 0x4200104054e2153c930d18c418, 0x1000b802, (.X 163 0x70801c608100734008d1811c634100634000000439d1c14066014091814080c128f38128d3c110c2c14082413c82414002013c020138020138f5411823412c23412823410c234141114140a44140d4812431410031412850c12d00812900814002813c028138028134028114a0011800812800810c00813c200138200134200175b38165b3810100000014016d974100108110a3011831c11431c16470c101448001454001a54301b68001b3800073800000c001b7800101400051000111400090c00080c00070c00060c00050c00076400190c001678301758000c2c001114301128000528000b28000a10000a0c00010000000c00070c001b74000920001b78001454001d1c001b68001b64001d1c201d64001c6400076400103c00153c000918000718001818001004001b38001538001a38001938000f38001034000f34000e3400185c00091400111400175800102c000d2c000c2c00144c00154c000b4c001008000f08000108000e08000d08000b08001048001448000f48000e48000d48000b48001348001028000828000f28000e28000d28000c28001128000528000b28000228001000000800000f00000600000100000e00000d00000500000200000a00000710000c10000510000b10000a1000090c00080c00070c00060c00050c00000c00040c0 3 14 11 (.L 28 0xa0c00ce28100e28000e0c02883810c83810083800000440093c02453c100f1401433c100f0c03c00c10c500100f1403d01410101410101401434010100c000a0c040d0c128d0c100d0c03ce0c134e0c100e0c0 3 10) (.L 81 0x151001145410151001125410141001125015544810145405135415154c10154c00144804d25415154810154804875411075410151c054f1c101548054f4810073c000f4801c53c14853c100f1401493c10093c00000455131010131004d210101210010548100548048d1414cb10148b10100b1001072c10072c02ca1c100f14000d1403d01413501414901410101401434010072801c328140a0c10100c000a0c04020c12820c10020c00c70810072c000708000728000d1402cd1c108d1c148d1c128d1c114734100734000748054e1c13ce1c134e1c148e1c12033813990c10073800190c02033811c338164e0c100e0c0 4 21)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_f0 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 14 0 :=
  ⟨36, 0x862157299729573193218635963807317631962006230729862006220638963517301638473176219621472917318321972473215620572463207620462017290730872473204724, 7, 0x6167d858c54c51531e24b5092de30b58c0960162405855444956152621c9387, 0x980c980a980b9806540910005405, (.X 277 0x96c06e02412456c100980024580101b1400201406d11418111416d12418112410112400111402474411474410111c044e1c10073800000051810c108a40159b44141b4411db44151b4410c80810078801db8810c12011103c14192c13ce2814186410c100140a30178a3013e238145b7815871416c71414190815930411060013507812907815872416c72415472415834c13d08816196811196815920010120002520411520412014810014812474811474810074812dc3414046017181011062010d34812450017d650140a1016442812c428108428114920168b0811021810460814950c10d65416997012d970140f5817cf5815163c10d63c140a34110800108800101a6400116400096400196c00196000192c001908001934000d2c001c64001c34001c2c000308000d70300d28000b28000428000228001c6400106400191c00196000193400191000192800162400161c00166c00167800165400165000161400160c00164c001648001164001138001128001180000810000808001a64001a60001a1000163c000f10001b88002044301b8000165000176820065c000610000608000604000600000700001644001640001140001624000920001a64001c6400161c00111c00091c00191c00233c20108c00166c00116c00106c00096c00196c00076c001a60001c6000106000196000163c00103c000f7c001678001178001078001b78001654000954000754001b54000f54001138000f38001088001b88000f88000e88001684000918000818001c34001034001180001b80001030001f30001e30001a2c00112c001c2c00102c00192c000d2c00065c001650001150000750001b50000f50001f50001e50001614000914000814000524200714001b14001974001a10001c10001010000810001910001b10001810000610000d10000b1000160c00080c00150c00060c001a08001008000808001908001808000608000b0800170800040800160400090400080400060400050400030400020400034c00130c30014c001648000948000748000f48001548001448000548000348000148001348001128001028000f28000e28000d28000c28000b280004280002280009000008000007000006000005000004000003000002000001000 4 15 30 (.X 18 0x6445816585016440c10185000180c050f6010cf60101608058f0810161000141000040c06043c10843c158f10150f1010cf10100f100 0 18 21 (.L 59 0x1614000008501614025158115158101644001624045958125958159524100954025954159444101150045950101164058764144764154764150764100964059b64125b6411db64155b64151b6410191c00196c00195400195001d66416d66415566415166416445016446c151b10101b1000141006d61015161010161005831010166400195405836415436411190c10190c00040c06580c11180c10180c00d5601018540000045004480100481012000 5 22) (.L 62 0x141000040c05081010c81010081000141002121015121010d21012044810044800000440185405436016025410180c00150806020c15430810030800d60810860c10160800060c00865810d61811880c10880c10080c00885815162010d62010161801895810162000162402055810000840161402405812005811805811405810805812415812015811815811415810815810015812000c11800c10800c15830010160405920410160000030000404815920010d2001012000 4 20)) (.X 41 0x68b3c150f2c10180c00d56010185400000456045415561014961011105812905810164000163400162c00162804045816445813445812c45812845812c450158f34158f28100f34000f2c000f2800161000151000141000044806843c17043c16043c13443c12c43c12843c158f10154f10150f10148f10100f100 11 13 29 (.L 65 0x1e08079008101008001e08040c08178c08100c08009930101930000c08000c28041630165630179630109630129630101630031f5810001850167c05947c101f5007cc50100c50059e30151e30100014401e30030a78101140058b40144b40108b40158a64130a64101928058a2c158b28164b28101178001e2800102c000b28044b78140b78108b78128b78141e2c129e2c101e2c00001050160800000c500b50050f2c101664058d6410193400162c000f2c058b34164b34158d2c13cd2c100d2c0 2 30) (.L 31 0xf0c00d83c10183c061c3c101c3c03da70101a70071868101a60060368101a0c068b0c10180c000b0c06820c16020c12c20c10030800cf08100f08000b0c068b3c108b3c10cf2c100f2c03d42c100b50000010401e2c078d2c100d2c0 3 15))), by decide +kernel⟩

private theorem c1m4_1m34_1m4_14_3 : Ce 11 513 2 7 105181132916530 Gc1m4_1m34_1m4 14 5 :=
  ⟨3, 0x582497354824, 0, 0x48108f040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_14_1 : Ce 12 1057 2 8 122846601844786 Gc1m4_1m34_1m4 14 5 :=
  ⟨3, 0x5924a8354924, 0, 0x48108f040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_14_2 : Ce 12 1041 2 8 122846601844786 Gc1m4_1m34_1m4 14 6 :=
  ⟨3, 0x6924a8355924, 0, 0x541092040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_14_0 : Ce 13 2129 2 9 140512070773042 Gc1m4_1m34_1m4 14 6 :=
  ⟨3, 0x6a24b9355a24, 0, 0x541092040, 0x0, (.L 8 0x2000081001001080001000040081042001001080002000 0 2), by decide +kernel⟩

private theorem c1m4_1m34_1m4_15_3 : Ce 11 17 2 7 105181132916530 Gc1m4_1m34_1m4 15 10 :=
  ⟨8, 0x87206720472017387320a72068719720, 0, 0x84109e040, 0x0, (.L 11 0x400420010020000020400000400000820001c00071800051820050c00040c0 1 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_15_1 : Ce 12 1041 2 7 105249852393266 Gc1m4_1m34_1m4 15 10 :=
  ⟨8, 0x87206720472073201738a72068719720, 0, 0x84109e040, 0x0, (.L 11 0x10800400810010000010800000800000820001c00061c00051820051000040c0 2 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_15_2 : Ce 12 529 2 7 105249852393266 Gc1m4_1m34_1m4 15 11 :=
  ⟨9, 0x972087206720472017387320b7206871a720, 0, 0x9010a1040, 0x0, (.L 12 0x10800400810010000010800000800080020080820081c00061c00051820050c00040c0 2 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_15_0 : Ce 13 2577 2 7 105318571870002 Gc1m4_1m34_1m4 15 11 :=
  ⟨9, 0x972087206720472017387320b7206871a720, 0, 0x9010a1040, 0x0, (.L 16 0x800810010010000010800420010400810010000010800000800080020080820081c00061c00051820050c00040c0 2 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_16_3 : Ce 11 17 2 7 105181132916530 Gc1m4_1m34_1m4 16 10 :=
  ⟨6, 0x87216829a721a82497219824, 0, 0x7c309c040, 0x0, (.L 11 0x20400400810020400830410030800000800030400000400010c2005040005100 1 2), by decide +kernel⟩

private theorem c1m4_1m34_1m4_16_1 : Ce 12 1041 2 7 105249852393266 Gc1m4_1m34_1m4 16 10 :=
  ⟨6, 0x68298721a721a82497219824, 0, 0x7c309c040, 0x0, (.L 11 0x10800400810010800830410030400010000030800000800010c2001100005100 2 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_16_2 : Ce 12 529 2 7 105249852393266 Gc1m4_1m34_1m4 16 11 :=
  ⟨7, 0x972187216829b721b824a721a824, 0, 0x88309f040, 0x0, (.L 12 0x10800400810010800830410000400010c00000800030800060420060c2006140005100 2 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_16_0 : Ce 13 2577 2 7 105318571870002 Gc1m4_1m34_1m4 16 11 :=
  ⟨7, 0x972168298721b721b824a721a824, 0, 0x88309f040, 0x0, (.L 18 0x10c00400c10000c00c10010000400420010020400000c00830410010c10020000000400020c00010c00060420060c2006100005100 3 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_f1 : Ce 11 529 2 7 105181132916530 Gc1m4_1m34_1m4 17 0 :=
  ⟨38, 0x48249721a8290831a738a721a7350723982497200829183083206824a7205824872093215829482918291831a321a82408300738483168319735672087216829732017380722472083218731, 9, 0x6147d850924e7c93896c33db0d430e0cc7437e039c91d6111186cc0032000c205a6c135b246149485, 0xa90aa90ba90ca906a9101000640910036405, (.X 342 0x131001054c100404010504120200100200000b08100b20100b20000b0800050402052c10852c104b14101210000b1401054812d21414d214119214101214000000514a2c110a2c12c90c119e7411917811d43c17593410061401401811001815248013565412415011c15014478016d66414566417966413595810c220100220165b4410091802c024118024175968104724100b0412ca1815124c17924c13d24c16d858145858179858165e6c159e6c19071812471811402811002813c334164d0c12c01c15014817814813c148110c34134330111a34145b8815014413c14417910413910410074400134400064401d04414d04411904410c50810050814e27811a27816de5c145e5c189e5c14d088119088118e7415ce74165d3811c14014c14011814013c37c119e38105e3816d56014556017956016957416557416dd54145d54179d54139d5413438017c38011e00c13e00c101388000688000b78000878001378001278000678001b78001178001e14001e88001e08001e38001e04001b5c00115c001e5c001180001b60001160001e60001d54001c5c201c54001b54001154001e54001754000e54000b0c00090c00050c00200c00040c00037c000330000300000860000854000808001d34000d68000d0c00080c001d78000878001e60001e08001e58001e38001e54001e0000248000124400078000070c000d64001e64001a34301a6400191000050c000220200508001e5c000d0c00190c00040c00030800033000200c001e88001088000854001954001854001654001104001088301004000e04000600001e00000100001490000b28001424000b2400242400141c000b1c00248020241c00091c00144c000b4c00074c001448000b48001348001d70001d18000b18002418000a18000718001318001218001d6c001d44000744001344001244000644001b44001d78001b78001178001d14000b14000a14000814001114001e14000d68001d64002564001b64001164000d64001a64001480002480000780000b10000a10000710000d10000510001a10001910000860001b60001160001d5c001b5c00115c001e5c000b0c00090c00080c000d0c00050c00230c00200c00040c000740001340000640001140001388000688001b88001188001e88001088001e8400077c00207c00047c00037c00080800050800030800143c00073c00133c00123c00203c001f3c001b58001158000d58001958001858001d38000638001138001e38001938001738001d54000854001c54001b54001154000d54001a54001954001854001754001654000e54001404000b04000704001304001204000604001104001004000f04000e04000d30000430000330000b00000a2c300a000009000008000007000006000005000004000003000002000001000 4 19 19 (.L 93 0x87802037810c278101e0800080c02020c178308100008400308020b0c178b0c108b0c100b0c00de2c100b7802c57810c57811407810c078108078101e14001e00014378100378101e0c00cd78100d78079b34101b34035a6c10000456dd68101d68001b6807516816d16816d13417913413597813596c16996c101134001168001b64001e6403594416994416d164179164101164065444101134034f4410146406445010113c04433c13433c10144404435010140c00033c05010c13c10c10147c001f3c05017c13c17c101410000304001f0405011010c40417c40415077c13c77c10477c17c31c10070c00110c001e0c05130c11d30c14530c17930c13d30c10530c10130c00040400c44c1513101053101013100 30 8) (.X 36 0x1134034c44101b34034c6c145b30101b3000000c50111001054410511410111404411410050402c61414461410461410061411441812c710118710144710104710100b1002d21014521010071000121000061000040402d31011d3101493101193101453101053101013100 32 17 0 (.L 57 0x1e0000087810087807832010032010080c02020c100008400308020b0c178b0c108b0c100b0c00de2c17842c12c110100178111e04101e0412050c10850c10d114100b78001e0402c57811057810c578104578100578145e14101e14001e10001e0000110c014378110378100378145e0c101e0c00e078101e80001e10001e0c080d78110d7810cd78100d78079b34101b3406d13417913410113400110c03604410e0441791801011800 0 30) (.X 27 0x1d50052474101d90090974101d24024674101d1805247412647411a474101d9005ce8017e03810001053917c10033803910c10110c00117c00203800e04417e04416d18015d1801891801391801011800 3 29 12 (.L 38 0xd80035b80101b8006e280102088081788101788089b5c101b5c06cd5c100d5c05ce3415ce80101b34000d3806dd3415dd34139d3415d534100d54034354101d3403437417590c15590c101d0c00190c000354002038074e0c164e0c154e0c134338180338100338034374100014401d0c0 32 13) (.L 34 0x33c00df3c101f3c03d47c10147c000020401424050124100904004e2410493810093800001c501f3807e03810203808033810147c07e05010148000033c08035010001840140c051d0c101d0c00c574101d1400140c000338014374151d0c139d0c101d0c0 15 3)))), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c1m4_1m34_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : 2 ≤ i) (hb : i + 4 ≤ j) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc1m4_1m34_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc1m4_1m34_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_0_3 H0 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_0_1 H0 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_0_2 H0 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc1m4_1m34_1m4.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_1_3 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_1_1 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_1_2 H1 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc1m4_1m34_1m4.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m34_1m4_2_3 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_2_1 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m34_1m4_2_2 H2 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_2_0 H2 o o'
  have H3 := snoc H2 R2
  have R3 : Tru n d b i j (Gc1m4_1m34_1m4.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : 0 ≤ k := h1
    replace h2 : k + 1 ≤ i - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_3_3 H3 o o'
    · exact gs e [k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_3_1 H3 o o'
    · exact gs e [0, k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_3_2 H3 o o'
    · exact gs e [0, k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_3_0 H3 o o'
  have H4 := snoc H3 R3
  have R4 : Tru n d b i j (Gc1m4_1m34_1m4.getD 4 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_4_3 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_4_1 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_4_2 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_4_0 H4 o o'
  have H5 := snoc H4 R4
  have R5 : Tru n d b i j (Gc1m4_1m34_1m4.getD 5 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_5_3 H5 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_5_1 H5 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_5_2 H5 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_5_0 H5 o o'
  have H6 := snoc H5 R5
  have R6 : Tru n d b i j (Gc1m4_1m34_1m4.getD 6 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m34_1m4_6_3 H6 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_6_1 H6 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m34_1m4_6_2 H6 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_6_0 H6 o o'
  have H7 := snoc H6 R6
  have R7 : Tru n d b i j (Gc1m4_1m34_1m4.getD 7 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m34_1m4_7_3 H7 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_7_1 H7 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m34_1m4_7_2 H7 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_7_0 H7 o o'
  have H8 := snoc H7 R7
  have R8 : Tru n d b i j (Gc1m4_1m34_1m4.getD 8 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m34_1m4_8_3 H8 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_8_1 H8 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m34_1m4_8_2 H8 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_8_0 H8 o o'
  have H9 := snoc H8 R8
  have R9 : Tru n d b i j (Gc1m4_1m34_1m4.getD 9 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_9_3 H9 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_9_1 H9 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_9_2 H9 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_9_0 H9 o o'
  have H10 := snoc H9 R9
  have R10 : Tru n d b i j (Gc1m4_1m34_1m4.getD 10 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m34_1m4_10_3 H10 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_10_1 H10 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m34_1m4_10_2 H10 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_10_0 H10 o o'
  have H11 := snoc H10 R10
  have R11 : Tru n d b i j (Gc1m4_1m34_1m4.getD 11 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m34_1m4_11_3 H11 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_11_1 H11 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m34_1m4_11_2 H11 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_11_0 H11 o o'
  have H12 := snoc H11 R11
  have R12 : Tru n d b i j (Gc1m4_1m34_1m4.getD 12 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m34_1m4_12_3 H12 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_12_1 H12 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m34_1m4_12_2 H12 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_12_0 H12 o o'
  have H13 := snoc H12 R12
  have R13 : Tru n d b i j (Gc1m4_1m34_1m4.getD 13 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m34_1m4_13_3 H13 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_13_1 H13 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m34_1m4_13_2 H13 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_13_0 H13 o o'
  have H14 := snoc H13 R13
  rcases Nat.eq_or_lt_of_le hb with hb | hb
  · exact gf e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_f0 H14 rfl
  have R14 : Tru n d b i j (Gc1m4_1m34_1m4.getD 14 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_14_3 H14 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_14_1 H14 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_14_2 H14 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_14_0 H14 o o'
  have H15 := snoc H14 R14
  have R15 : Tru n d b i j (Gc1m4_1m34_1m4.getD 15 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m34_1m4_15_3 H15 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_15_1 H15 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m34_1m4_15_2 H15 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_15_0 H15 o o'
  have H16 := snoc H15 R15
  have R16 : Tru n d b i j (Gc1m4_1m34_1m4.getD 16 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m34_1m4_16_3 H16 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_16_1 H16 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m34_1m4_16_2 H16 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m34_1m4_16_0 H16 o o'
  have H17 := snoc H16 R16
  exact gf e [0, i - 1, i, i + 1, i + 2, j - 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m34_1m4_f1 H17 rfl
lemma Vv_s : ∀ g < 3, ∀ s : Bool, (s = true ↔ Vv (4 * g + 0 + (if s = true then 1 else 0)) = 1) ∧
    (s = false ↔ Vv (4 * g + 2 + (if s = true then 1 else 0)) = 1) := by decide +kernel
theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro n N hn d b K W bd rev tri anti isl fit full i j hij hj branch x y hxy hc
  obtain ⟨branchL,branchJ,branchN⟩ := branch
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
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact c1m4_1m34_1m4 e ha hb hd

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4.sol
