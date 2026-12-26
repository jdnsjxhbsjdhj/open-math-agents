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

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1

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


def Gc0_0_1m4 : List ℕ := [167137898451201]

private theorem c0_0_1m4_0_3 : Ce 6 0 0 2 280740537250320 Gc0_0_1m4 0 5 :=
  ⟨21, 0x521852003211020331015304421542013201521502025201210031004304420032005310510143104101, 0, 0xc3083040, 0x0, (.X 106 0x2c000d2c12433c12ce00100e0000d03810103810112804472810c224100e14038414100e40038c40144c2410cf1413881014123813d14013c614138a2412ca24138d24100d24100e28000828000b28001124000a24000d2c000d24000e30000d24200d30000c24000c4000104800034400113000113c00053c00084400074400114000114c00114800113c00054c20051000113000034000114000103c000810000b28001148000c48001048000a48000a24000e2000020c000e34000e00000d00000344000e30000d30000340000040001140000c40001150000e2c000d2c00114c000614000e28000828000728000b28000e48000848000c48001048000a4800033c00063c00113c00103c00053c000304000004000504000f04000224000e24000d24000024000c24000b24000a240008100007100006100005100 9 15 19 (.L 24 0xe40000e14040f38114f38140e3c13831410031401410c10050400cf04114f04100e3c000f0403803c10403c10003c000b3c100e3c00003c000b3c03893c10093c12c93c100f240 16 14) (.L 11 0x848021148100844001148020a44148a44101128028944101124044f24100f240 18 8)), by decide +kernel⟩

private theorem c0_0_1m4_0_1 : Ce 7 32 0 2 280809256727056 Gc0_0_1m4 0 5 :=
  ⟨21, 0x620042015215020362184304320031006201421521003201020232113101530442005310510143104101, 0, 0xc3083040, 0x0, (.X 111 0x248001204008048104048100048048b00120b00114308100b0000062c10462c10062c02c91814cc2014494c100b1002ca10148a10101348101120044e2011872c14c644100644100e20038a20110f14120f14100f20020e3c144f38120d38100b20000a20000c20001330001348001330201324000b2400062400061c000644000544000a44001124001444000510001138000f38000450200e10000a38000a10001320000b20000c20000a2000081c000544000a4400113c001124001444001138000d2000060400111c00091c00131800050c001330000b2800064400054400144400030800053c00113c001300000600000b00000200001324000624000b24001348000b48000a48000248001140000d38000a38000f38000510000a10000f10000e10000b20000d20000c20000a2000061c000b1c000a1c00091c00081c0006040005040000040004040 0 5 16 (.L 30 0x1124024b44100b24000b44000b1004402c11002c12d20010004800121002c1101001101481101004040105041005040011000040141445001105001005000012141105481005480482141005080080141480141105001005000 9 17) (.X 6 0x1510014404c1013000011000445001005000 8 0 16 (.L 11 0x111c01ca44100a4400111c02884411c84410112004532010132004c0201000200 7 17) (.L 3 0x5200140201000200 8 5))), by decide +kernel⟩

private theorem c0_0_1m4_0_2 : Ce 7 16 0 2 280809256727056 Gc0_0_1m4 0 6 :=
  ⟨25, 0x4215530962156218020263094201321152013201430432005200210031004200530431016304020362016310610153105101, 0, 0xc3083040, 0x0, (.X 177 0x48138104048120e4c118e4c114e4c100e4c03944c12144c12005c150e1412ce14128e1410012014012011844c10c44c11821010c210150818104040104838150e20128e20101314010f1414cf14148f14140f1412053c11853c10831812060c10c63010053c01513c15135c14cd3812c930120e24100e50001414038a50130a50114a50124a5014ca34130d28100c18000c14000824000c24000524000e34000d30000930200d24000d2c000c2c000b2400045000144800144400145800142c001440000e14000814000c14001114000614000b14000524000e28000828001328001428000c28000528000a2400081c00011c00071800071400070c00083c00013c00063c00053c000d2c000d2800074400113c001114000b24000a24000e34001700001710000010000e2000174c000d4c00044c000e0400000400080400175000045000135000151c00001c00041c00081c00011c000048000448000748000d30000830000130001844001444000744000e18000818000118000718000c18001118000458001458000e2c000d2c00082c00142c000c2c00112c00062c001740000040000440000740001640001514000e14000814000714000614000e28000d28000828001328001428000c2800043c00083c00133c00013c00073c00123c00113c00063c00103c000e24000d24000824000c24000b24000a2400000c00080c00010c00070c00060c00050c0004080003080 15 7 6 (.X 41 0x105810050c02051c11851c11071414871414071410c71410072c00071405111c12d11c11511c101010121410159410148450140450101430001424030b50124b50100744010f1c148f1c144f1c140f1c10473c10145800142c00045000044000164000044800043c00133c00121020124020123c00103c00073c0 18 20 12 (.X 21 0x1831014161411c52c11c55010040c00161400c510150414158414100414000b1401141412d41410141401475012d41c12941c10141c01d2501152501014480 5 6 13 (.X 88 0x52801472810072802891c12891411c52410072400052401cf24114f2414c41414c40c14c41811881011481010c81015c42011442010042001162011145c114f4c10133c000f2404c83c12483c10175005d05010085800083c00144005d02015902013d02015084012413c10013c03d00414c80c10080c05c00c12000c10000c00c60010002000072013c72012881c12481c12411c124c04100858020658100c0c03010c10013001c60413060413c60410c60410081c02101c10011800084000014000074000501815901812064010464011c64010001800064000161814161810001800065800064000c6101004181584181404181004180105181585181206141306141006140 5 19 20 (.L 3 0x132802854c1013140 10 19) (.L 19 0x83003172010172000173002035c13035c15d33010170c05d30c10c64c10133003034c10133000131800130c03054c11854c10c54c1013140 12 8)) (.L 37 0x1014014c4010101403144011544010144004005010004000005000002c05080012c80010002000085000082c00072015072012c720100c4004013010081c000130020c1c150c1c12cc1c10473015073012c73014073010073002061c13061c10071801c51811c530100c140006140 5 16)) (.L 30 0xb1402d414100b1405111412d11410111401544415064412c644101118050b18144b1811462c10062c04541812d418101418050518100614001414000524051214125214101214014e48100e48039448125448100e480014480 5 11)) (.L 10 0x111401474410074404551c10151c01c55410154400151400071400073c0 5 17)), by decide +kernel⟩

private theorem c0_0_1m4_0_0 : Ce 8 80 0 2 280877976203792 Gc0_0_1m4 0 6 :=
  ⟨31, 0x4310721852014200621572003100730902023200430452005304210073040203620143205309420142155320720132116304310132016310610153105101, 0, 0xc3083040, 0x0, (.X 197 0x3834013175010145c05165c13185015d85017807015007010407014807010c238118238144838118f10100148101e50158714114a68101458000f5800164000161805155813d55814155811955810155805985414c60c10831810017813853c12053c118f14138858110858100a1401472813841412841412041416915415915413d45414145411945413155015d550100e44000844001a58001644000e20000f20000858000844000e70000d70000970001a70000e10000c10000b38200b20200b70200b10000a10000810000714000510000f44000f40000f18000f14000f10001318000f6400155000153c001b4c201b6420156c001540001518001544000e58000858001a5800164400161c001610001460000c6000185800185c000d1000091000061000143c00061400153c001560001544000f44000f40000f1c000f18000f10000f64000710000f14000714001550001e5000143c001434000e08001530001e00001e04000004001e24000d24000124001560001460000c60000e20000e68000268000a68001858000858001a5800014c00094c001448000d48000148000948000f74000e70000d70000c70000070000970001a7000020c00010c00090c00156c00146c001544000e44000844001a44001644001540001440000f40000340001140000f6400155c000c5c00185c00165c000f1c000a1c00161c00111c001518001418000f18000d18000118000918001318001218000318001118001018000e14000f14000814000714000614000e10000d10000c10000b10000a100009100008100007100006100005100 22 15 35 (.X 19 0x1140045640101640040f5813c45811445810151405561415881410081405883c114f20100f2000161400161002163c114f58110f58100f580 16 14 32 (.L 45 0x614015a18101a18001a14019568115568101568000268069108101568068e54101538000244000e18008644139118169118101538038654114654101518000614055618139618169618115618101118008e44168e44118e44101618055638145638168e58118e58100e58058f38118f38100e3c000e1803d038159038145038119038100e400 5 6) (.X 54 0xc624110624100d2400094c00090c000934300918031c2414dc2410dc24119c24110634100d18019c34100d30035430131c50101470000d70000970051270135270125270171e24131c0c101e7002417817017810130c07014c10c14c10014c04c60410c604101e04000170001270001c0c00017830011800467014c67014867010c670105c18101c18071a18101a18001c18068e18170e18100e18019038100e400 9 12 12 (.L 7 0xd10034c10100d30000c10034930110930100c240 4 13) (.L 7 0x130c04cc0c100c4c000c0c04c93010c930100c240 3 19))) (.L 7 0x111c044f1c100f44000f1c04563c11d63c100f580 7 17)), by decide +kernel⟩

private theorem c0_0_1m4_f0 : Ce 6 16 0 2 280740537250320 Gc0_0_1m4 1 0 :=
  ⟨20, 0x42015218520031014310420052012100510153040203531032004304020231004101321132014215, 1, 0xc82c33c3, 0x5400, (.X 92 0x30000100c10c100114240128534104d14114628140a1810100004020014092812533412414c13414010014010d004100914000614024414118414100c14000d24000d14000d4c000d04001334201304000100001008001004001024000124000a24000930000920001124000e44200738000730000d14000214000114000c14001124000610000510001028000224000124000a24000930000910001024001018000710000b3400103400100c000d4c001008001004000d0400030400130400020400033c001028001224001024000224000a24001124000730000230001018000718000f18000a18000738000638000d14000214000c14000b20000a200009200007100006100005100003000002000001000 5 9 18 (.X 20 0x18f0c10033c000000500b20020a2c140114100b2802cd28114d40101034000d28040934128934100d240010140001140345241409141049141009140 6 16 7 (.L 3 0x6140150181010180 5 6) (.L 7 0x60000031810031800060000d0181010181010180 0 6)) (.L 7 0x9300302241002240009300085241305241009140 12 9)), by decide +kernel⟩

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
def Gc0_1m4_0 : List ℕ := [129806024889105]

private theorem c0_1m4_0_0_3 : Ce 6 0 0 4 281471537337360 Gc0_1m4_0 0 3 :=
  ⟨19, 0x5411250951002504541041003504351054003418040351010402350954013400351124002511, 0, 0x483092040, 0x0, (.X 135 0x1922013522010122004862011c834148d20118d2012413c13d208100d2000cd18120634108634100634100134148d04118d04114d0414824410c244144548108324100d1400011404861413461410461410062000061402041811441812cc0412463c10123c00063c00023c048d3c118d3c108d3c100d3c03d03410062002101813d01813464012470014400811420010433010061400921810121811521810001c001220000d2000080400080800080000084000080c00081000081c00082800110000001c001108000200000c0c000328000904000c0400010c001220000200301208001200001214000d2000010c200d04000d3c000d0c00084000083800081000091800121800093400123400063400092c000c2c000904001204000604000d04000c04001244001208000608000d08001108001200000600000d00000100001100000200000640000d4000121400111400021400001400093c000d3c00013c00103c00093800083800090c00060c000d0c000c0c000b0c00010c00020c00082800032800091c00081c00001c0006100005100 13 9 1 (.L 61 0x1214048b14100b1402c21410122c000b0804912c10912c14432c100b44000b0c04412c10812c11412c10c12c100b0402c904100904004f2410093c03c22412c90812cd14100b4400110c02cd44104d4410cd44100d14000908000b08000214044234114234124d0812cd08114d0813cd08135244100d08001244009134148d44100108044004108004100114004014100d44000100000014044034104d00114d00100d00000734100d1c03cd2412c93411c9341009340 5 18) (.L 42 0x60c01880c10080c01822010c22010c80810060800881810080801812010812010080400c11812060410060402001810401810c018105220100600048020108020118800100800020d00101204000108000d0000000c04800410800413410010c10010010000090410000c00090c100900004d24100d2410cd241009340 3 6)), by decide +kernel⟩

private theorem c0_1m4_0_0_1 : Ce 7 8 0 5 281471805777168 Gc0_1m4_0 0 3 :=
  ⟨23, 0x36046500250125154518050365104611260935150502651165014609450051006100265126043500361125002611, 0, 0x543095040, 0x0, (.X 137 0x14b10130744130b4411cb4410111c00112c01cc4412cc4411412012023410c23412c10c110b08114158100c44044630100210000b1000871012c71010051000071000c730108c1c100c1c110c1c12011010c11010cf2c10111804471813070412c70410011c150e0812c23813800810c23c100c44044a30108320158320108b30100b3013061015133410024c00023800020000003800001400023c00003c00111c00024400004400022c00002c000f08300f00300f2c00112c000d2c000c0c000a44001544000c1c00081c00031c000710001140000c2c001118000130000c08000120001520000158001558000858000c28000100000c0000020000140000024c00144c00004c00010c000c0c00020c00080c00160c00023c00003c00023800143800003800154400153400023400143400133400012020010c20011c000c1c00021c00081c00001c00031c00124000114000012c000c2c00022c00002c00032c000f2c000e2c000d2c00072c000c18000718000114000214000814000014000714000b14000a240001100008100003100007100006100005100 8 2 10 (.X 31 0x50e2c100e2c00021c02c738108e1c100e1c03801c14c01410001c00001401c10011410010010000020410162c05832c10032c03420c12c20c11020c10010800150800020c00021000480815480810c8081108081342201102201002200 13 2 18 (.L 18 0x134005634100134004434100134001634000d10004334158334110334100334058b3410cb34100d2c000d1002c2341102341002340 13 1) (.L 42 0xb1002d41010141001055011405010140000142c00025012c25011025010025005130810001400024c00141400071400051004c50815021411c214110214100214001314008d14150d1414cd14100d14015634101634058334100334000d1405883410c83411483415953410153400083405423412023410c2341002340 4 11)) (.L 42 0xc0c00c230100c08031108100244030144108144100144044c0410c13010014400013000403010c030144030100c0003110010804410004404470010001c01c100100100000204100f0414470810021c10013c00433c10010800021c00000c00033c00430811c30810020c13c20c10020c00480810c80811c8081002200 3 12)), by decide +kernel⟩

private theorem c0_1m4_0_0_2 : Ce 7 4 0 5 281471805777168 Gc0_1m4_0 0 4 :=
  ⟨21, 0x250065106101050326046100650146104604451835180502360926115100651146094500461135003611, 0, 0x543095040, 0x0, (.X 131 0x2464411464412454411854410064400054401894411494410094402444411540c10c62410091810832c100944044f2410011812460411460411060410111004451010061000040401891010491010111000091000051001052410052411091411465011c12810012812001c11001c10401c10c214124508118508118130134c04110200124e10134b2813030410034400054400113c001104001244000748000700000808000708000200000c0c000c04000304000b0400035000054400051000021c30020030050800050000031800140c20140420065000064400062800060400091400134400090800090400090000113c000c3400090c000c0c000d2c00032c00081c000b4c000748000918000c1800031800035000065000093800091400031400061400141400134400124400093c00103c000710000e10000510000d28000b28000628000908000808000308000708000608000508000408000904000c04000304000b04000604000504000a040009000008000007000006000005000004000002000001000 1 5 18 (.X 26 0x34c18100c1801853010071001011c12811c10081802001810070400060001c004118100110100128100118900100900000124100c140009040001000301141245041105041085041005041005040 1 10 4 (.L 19 0x408010a08100a08008828100828000428000a08020028110028108028110a00100a00020628100628100628000428018128110128100a040 2 4) (.L 35 0xd10034610100d18000d10018134110134100d04034b04134a10100610018110100b0402c204110204100428000b0800020401022812ca08104a08100a08008828100828020028100428000a08000a0002072811072810872810072810072801c128100128100a040 4 13)) (.L 42 0x90002410010010000020410090402510410910410110402424410424410110800022414490810090804432410832410032410864410090c02510c11834410434410060800020401830810430810110800034400030800030004450c10850c10050c10031400cc14100c1403011410c1141445041085041005041005040 0 9)), by decide +kernel⟩

private theorem c0_1m4_0_0_0 : Ce 8 20 0 6 281472074216976 Gc0_1m4_0 0 4 :=
  ⟨23, 0x27047600570956007601710006036101260047043618761161000602571146152615361537094600471136003711, 0, 0x603098040, 0x0, (.X 149 0x1803011800412ca40124a40128b40124b40100b40000a4002c94012894014c21c10c21c128b0812880010401414c82c10c82c128b2014c22010c22010102404112410013810012811051810013010834c10102404142410105000142404c92c10c92c10492c108b24150b24100b24101140040a4414492814ca2410ca24104a24125250100240000a4000105000100000154000135400130c000d04000304000e0c000e04000218000214000210000200000600000220000800001328000e4c200e0c200e04200e28000a40000a0c000a30000a04000b1c000b08000b50000808300800300b20000b00001324000224000a24000324000904000900000b40001140000b2400122400112400103c00132c000b1c000b08000708000218001354000714000214000614001328000b28000228000e2800112800115800154000130c000b0c00020c000e0c000d0c000a0c000d30000a30000b50001250001324000b24000224001224001124000a2400032400063c00103c000b20000220000a20000b04000e04000d04000a04000304000c04000904000b00000700000200000600000500000a000009000008000001000007100002100006100005100000100 0 1 9 (.X 25 0x40a08140b04140b0c100b0c02c20c10020c00c10812c80c10ce20100228008028140a00100e20020038100b04000204000e00000a0000030002c00410800413810012810010c1001001000 0 16 31 (.L 22 0x22400832410032402500c10022400100c02500810c24010024000814012414010100400c12414090410090404002410c0241040241009000080401250001010000 9 2) (.L 3 0x10040040401010000 1 16)) (.X 19 0x1c24c14c32c101308000b0c04c30812c20c11c20c10020c00c108110204100a10010028100204000a000080041100041281001301001001000 3 7 19 (.X 25 0x3011810060401850411850810021401410813010811851011411010070000020400050400011000011c108704114704110704100704030d1c104d1c10073400070403431c10431c10070c0 1 12 3 (.L 13 0xc10010730100730000c1001c030110030100c00000a30110a30100a3001c130128130100c040 4 12) (.L 14 0x210008c10100c10010030100230000c00008630100630110630100630018130100130100230000c040 4 2)) (.L 7 0xb1c02d31c10131c000b1c04c31c12c31c10070c0 7 11))), by decide +kernel⟩

private theorem c0_1m4_0_f0 : Ce 6 4 0 4 281471537337360 Gc0_1m4_0 1 0 :=
  ⟨17, 0x25045100340024000402410051012511040341015401350954113511241554003415, 1, 0x48e0d2349, 0x3200, (.X 112 0x10b20130b2013042012c420108138100138104e34100440010c4010103000082c040b30120c2c124c2c110804110b38130b38104e2c10102c040f2c104f2c12c40c110b34130b34100420020c1010c430124430100c20020630100c2002cc3c120f30130f40100320000e2000062000082c000824000120000e04000e34000d38200d2c000420000c24000e0400013400012c00102c000e2c000c2c000e20000f04000308000330000324000430000424000400000f30000f20000620000c34000120000c2c00082c000828000a2400081c00103c00032430040c000438000408000308000f04000e04000204000430000f30000330000e30000630000120000434001034000e34000134000c3400042c00102c000f2c00032c000e2c00012c000c2c000d2c000828000424000324000224000c24000b24000a2400021c00081c0006140004000003000002000001000 2 4 32 (.X 14 0x35008110b04100338004e1010c43810043800012c03811012c4041004040010080042101404081004080 0 4 35 (.L 20 0x204004d08100224000134000d24008434104434124434100434010234100234010934108934100d2400000050033800c038100e000384001004000 1 2) (.L 30 0xd24024134100124004e24100e24024d38100134000d24038434104434124434100434010234100234010934108934138d24110038100d2400000051000410033803800c100e0000010000801010c4001384001044001004000 9 13)) (.L 51 0xc34034930100c24030824100824024b2013032012c320100b2402cd24100d24000000500320038c0c120c0c12cc0c12433010033000ce30120e30124e30100d24034124100134000124034404124404100e3003083812ce20100404000434000338000e20000e24004e10134e1010c438120438124438100438010238100e2403822410033803820c100e0800c4081384081244081004080 13 12)), by decide +kernel⟩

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
def Gc0_1_1m4 : List ℕ := [167146487337489]

private theorem c0_1_1m4_0_3 : Ce 7 0 0 3 280813333594896 Gc0_1_1m4 0 6 :=
  ⟨22, 0x2404410064306318630053004301030253016301240943113100430023000303241141016404631554045315, 0, 0x103084040, 0x0, (.L 101 0xf4003c040100f4000004003d34010134010134004014c101304000d4c104d4c101334000d0404c334104334100334034c0c10033000c63010403414cf00100630030318130b1810c23010c23410004004020010134000024004c340108340130f2c14010c14c304108e30100b1800031800063000034000111800104420084000031800111800081c000b18000610000630000234000d3000091c000238000e30000b14000510000f00000d30200f34000f30000938000e5000081c000a14000b3c00133c00130c00020c001300000f00000200000938000238001550000e50001334000f34000234000034001304000304000804000004000318001218001118000340000840000140000b30000f30000230000e30000d30000028000b14000a1400091c00081c0006100005100 16 15), by decide +kernel⟩

private theorem c0_1_1m4_0_1 : Ce 8 64 0 3 280882053071632 Gc0_1_1m4 0 6 :=
  ⟨19, 0x2315240923003100530043004301530103027301310173000303410024046404631554045315, 0, 0x103084040, 0x0, (.X 89 0x18c28128918100918024a18100c2800c63012863010463012cc18124c18100c18000b1803081812c818100a1801832810032802c20c12820c10402c120c2c100328000a04000a1800c528104528118528100518018f1413092812c92811410c13810c114a3c100c18000f18000918000718000338000e1c200e3400103400103c000f18000918000b08000b24000c24000504000b28000228000f28000a24000818000330000830000848000c00000314000338001034000e3400082c000b24200c2c00002c000c4400103c00053c000308000b08000c28000528000f28000228000304000c04000004000504000e04000d04000c24000b24000a240003180008180007180001180005100 1 12 15 (.L 17 0xb2802832c10032c000b2800c62c12862c100b1802c11812811810011800c128118a04100b04000a0402cc04128c04100c040 10 11) (.L 11 0x2c00032c10030000032c000c0c12cc0c10033000ce30100c38038130100c040 11 0)), by decide +kernel⟩

private theorem c0_1_1m4_0_2 : Ce 8 32 0 3 280882053071632 Gc0_1_1m4 0 7 :=
  ⟨31, 0x7318310053155300730163014301530141010303741073006300743024096411241143115411430023150302230054047411410024047404731564046315, 0, 0x103084040, 0x0, (.L 299 0x1204004f48100f48000f0404913c10513c100f4403c244100f4400110803c64410864414431810031800d418101418050e18100e18039018101018040d18101118000d1803981814581813581814181810181800c71815071814471816071814071810181c06131c138c18140c18118c34100e30000d30018c6013983013583014183010141800071800101805091814491811c918140918100f08000318000f18000e18000d18000918000e30000d30000c18000c3c200c18201830001818030a60118a6010131c01d14c10112400134400182804584c12936010136006114c10134404d24410142402415011c15010124400112400140404814412414411c14415110410110402594410994410594416101c10094002414011c140101004025940105940101164001940001904044364140364104364100364065a0c10036800d56811841c10403c155768141c30104064101830031c60129c6012435010c218101c40071840165840160d38130d38118d38145a0811851014434816031c10156806835416150c15585c10d54011d54010554010c96810136006154c16165415d65410c26414590810032400c224168908125a64124d4015011c14c11c14411c124704151638128d70140d7015030414c304144304118b1c10091c01c524134e40101344000e5800185800150c00155000154c00156000151c00156800150400154000034000074000100400155800145800154c000348001348000e40000e58001b4c201b48201b2c000b1c000710000908000918001438000e34000d24000d30000d28000d40000d1800190800156800116800176800082c00081000096800196800071400157800150c00155000035000154c00034c000348001348001438000f00000344001444001344001c34000e34000360001c60000e60001160000d6000176420176820185c001124000d24001c30000e30000d3000087400097400082c001b2c001c28001328000d28001828000c2800006400116400186400096400151c00031c00141c00131c00111c00181c001b1c000b1c000308000f08001108000908001908001168001768000968001968000268000340000e40000d40001840001940000740001558001458000e58001858001758001504000304001404001304001204000004001104000704001004000f18000e18000d18000918000c18000b18000a180002180009140007140006140008100007100006100005100 1 18), by decide +kernel⟩

private theorem c0_1_1m4_0_0 : Ce 9 160 0 3 280950772548368 Gc0_1_1m4 0 7 :=
  ⟨30, 0x831851000303830024118409030243115315410173015301640924098404630183014301530041002404430031002300540461007404731564046315, 0, 0x103084040, 0x0, (.X 164 0x45814101814015760100e1003831015cd6c15cc6c101b3403426c10035c00173000c25c16c25c13025c16d24c160a14144a14130f0816ce34138114110114130f0410ce44104e4416cc3813530810ce4c16ce4c14ce00104038130e0810c23816c238101b5c00171406ca5c114a5c10026c008f6c131b3c16081414481413905010d44010544010023c00833c10973414cd5c130d5c16cc48138c4013d03010503010db50105b5014946c13946c14d46c13146c10144000143000036c00146c001b3c001b04001b34001b30001b68000b6820082c00081400034000103c001004000818001b28001b3c001b04001b34000010000310001b68001064000718000a14000d5c00135c000e30000d3000173000081800020c00035000086000144800084400184400034000144000036c00146c001d6c001828001128001c10201c2800033c00103c001b3c000038000238001438001138001038000004000304001404001004001b04000f04001b68001464001664001064000234000e3400004c00024c00144c00124c000e4c000d4c00082c00025c00185c00075c000a5c000d5c00165400023000143000123820123420124c201230001130001030000f30000e30000130000d30000314000814000a14000114000b14000a240008180007180000100003100001100005100 19 3 36 (.X 35 0x44e14100e14000130014138144e04130e04131004100c10030e10138110114110104010131404101404004e50101004004e4010000400001000430011030010000c001438001038000e04000e0c15033814033810433811033810000c00033800130c13930c10034c0 14 17 13 (.L 13 0x111001034410034400111000c144110144101104004c44110c4410113000ce44130e441011380 4 17) (.L 14 0x11000511010111001034410034400110400c544104544110544101114004e44114e441003440011380 4 1)) (.L 7 0x135c05db4c101b4c00135c06c34c15c34c10034c0 23 19)), by decide +kernel⟩

private theorem c0_1_1m4_f0 : Ce 7 32 0 3 280813333594896 Gc0_1_1m4 1 0 :=
  ⟨21, 0x240924046404630041012411310041006315630123005404430053004311430103025301531503036318, 1, 0x112304242, 0x6500, (.X 121 0x1010010e40100628018f28100f28000e40028e3c140f3815012410432c10450c100f3803943c100e5003865011065012c948110948150f1813863c11063c12442c13042c114b10101408005414108550150608118e28110e28100910000110024d10104d10100540000f40000504001204000f04000b04000a04000e0400140400014000110400074420081c000604001204000904001104000e04000d04000610000e10000c10000408000a04000a10000a20000950001404000140000b04000b10000b0c000a38000610000c10000408000f50000f40000f1000051000032c20050c000508000934000b10000e10000d10000a2000122400063c00052c000628000638000f38000a38000650000550000950000f50001334000934000b30000604001204000904001104000540000f40000140000610000f10000b10000a10000e10000d10000c1000050c000b0c000920000a2000091c00081c0006080005080004080003080001000 2 20 3 (.L 35 0x110004a10100a04028604110604100a10028f10104f10100f1001013c118f04100f04018e0413ce04110e04100604000e04018404138404100110010b04100b0400522c10122c02cc4810123000000042c30410010c00c2041009080001080254081054081014080 4 1) (.L 31 0x1410010950100950000910050224110224100908000000501230030b4813044810121004811015011010122c04812c110b04100b0402c4041001100050101010100505101045101405101005100102141014100102501154081014080 4 20)), by decide +kernel⟩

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

def Gc0_1m4_1 : List ℕ := [129767388074512, 129754502124032, 129806024835074]

private theorem c0_1m4_1_0_3 : Ce 7 0 0 4 281432882631696 Gc0_1m4_1 0 3 :=
  ⟨10, 0x2509350435103509641554113511341825112418, 0, 0x143085040, 0x0, (.L 38 0x71001061c10061c00071001831c11031c10031c01c80c10080c02000c10000c00090c12020c11c20c10030800c00810090000012410000c02410c10010c10072010021c10090400010000080000090c00010c00031800080800000800081c00001c00021c0003043003100006100005100 4 7), by decide +kernel⟩

private theorem c0_1m4_1_0_1 : Ce 8 8 0 5 281437446038800 Gc0_1m4_1 0 3 :=
  ⟨24, 0x751546116501460976097501365145013501651146512651261036103604610025000502510026093611351826112518, 0, 0x143085040, 0x0, (.X 103 0x3003410113413d134100d00000d4400113420004400034413c344100e28038328100328000e2402890c138324100c24024230100344000e0800023c00023002820c14420c12420c13830813c30813030812430810032800030800033000032402800c10800c13000c12400c100e4003944010000c00010c10040c13000810001000011010c110100818000718000614000344000310000304000110001218000e50000e0c00160c301604300e58001254000b20001738000e34000b1c00081c000d00000e50000e0c000e58001454001254000028001440000e08000008000a08000818001318000718001218000d4400004400034400024400033c00103c000e30000d30000730000030000330000230000b24000724000024000a240002240008140007140006140000040003040003100001100 15 14 8 (.L 14 0xd30034f30100f3003033c100d3c00103c300e40000d3c00033c040f38134e3c10ce3c130e3c100e3c0 12 13) (.L 38 0x714014b1c100b1401c82c11482c100b2002c72010081c01c520100b1c02c91c10071801462011c818100b24000b2000081c00081800061400071400072401cc24100c24030f24100f3003033c10033c00ca3c100a3c000f2402823c12423c10023c028e3c108e3c130e3c124e3c100e3c0 5 7)), by decide +kernel⟩

private theorem c0_1m4_1_0_2 : Ce 8 4 0 5 281437446038800 Gc0_1m4_1 0 4 :=
  ⟨10, 0x7515460965114604461036094611451836113518, 0, 0x143085040, 0x0, (.L 39 0x71401c81410081400071402031411c31410031401460c10060c01800c10000c00c40010001000011010c51811432010c21410020c01820010c00810000c00010c10010c00031000030430070c00081c00091c00001800000400000800060800080c00070c00010c0006140002140001100003100 5 7), by decide +kernel⟩

private theorem c0_1m4_1_0_0 : Ce 9 20 0 6 281442009445904 Gc0_1m4_1 0 4 :=
  ⟨12, 0x470456005711460086153709761146154711461837113618, 0, 0x143085040, 0x0, (.X 50 0x2c82811082812880010082800032800082820080002880c100320100b1401482c11060010081402031410032000081000c22011022010030000031810060c10831010020c00c00810060000011810030000010c10051000060c000220000b20000604000304000200000b00000800000100000b2800082800002800090c3009043009140003140008140007140006100003100005100 4 3 22 (.L 13 0xb1002c010100b1000001002c81010081010081002c5101205101005100003101143101003100 4 11) (.L 14 0x810020b10100b1002c01010081000001002ca10120a10100a10100a100203101283101000100003100 4 8)), by decide +kernel⟩

private theorem c0_1m4_1_1_3 : Ce 7 0 0 4 281432882631696 Gc0_1m4_1 1 3 :=
  ⟨24, 0x510064015401040264153511541125112541651051010403540064182504650464004100354135043509340025092400, 0, 0xc3083040, 0x0, (.X 269 0x2800092810122804832810092800032802462810c62810062802871810071801931c10022000852012871410081400071402041411c414120510100214001014000114000814000714000510000f1420063c00051001843c114f10100f1001093c12872410131c01c44c11c41813c41814c61010091c00093c01d12413d12411004c10080000094400090000130002404412510014d10010110000131000061000044414d11011911012513c128e18100800000c20128c2011c22410022400111c00111002510811c24411024410131001c24c11024c14c60814460811500411833813900c100c00000d3010024400814411c144128e0c100204008604100e0c03860c10100c04120c10140c00d25010024c00924c11d24c10024800144800134800121c00120c00031800864815064814c64811c64810c64810521810d218100144000e1800121804460413811814811810011804c600144600104018100944044624138d0c10031805110c11910c100f1001801013c010104c1c15114814d14811914810093c000918025418118210124b1c118b1c145204138d40128d40100d00038d0410013412400811020013810c15172410d240105048128b0811822c101034000134000d0c000130000c00000e30000d30000830000c1c000c00000b1c000810000710000510000e04000130000e34000d3000022c00021c000210000200000010000e4000100400103400101400104800014800021800091800000820001800144800144400124030124400110c000710001418000b18000718000224001458000e40000e04001004000e34001034000134000220000e30000d3000083000145c00095c00024c00144800104800014800134800024400144400014400134400124400165400022c00092c00082c00021c00091c00081c000c1c000b1c000e0c00100c00010c000d0c00120c00110c00150c000200000900000100000800001300001100000218001418000918001318001218001118000b1800071800001800093c00113c00003c00063c000214001014000114000814000f14000e28000d28000828000c28000b280007280002100009100008100007100000100006100005100 10 8 10 (.L 16 0x10280401281001280052281010280405281045281001280012280042281482281002280005280088281148281008280 10 16) (.L 10 0x510014a10100a100100281000280005280008281148281108281008280 4 5)), by decide +kernel⟩

private theorem c0_1m4_1_1_1 : Ce 8 8 0 5 281437446038800 Gc0_1m4_1 1 3 :=
  ⟨23, 0x46114500610175187515460965000503750061002604651126112518451851000502650175013609350026092500, 1, 0xc3083040156205289, 0x4200, (.X 52 0x1cb2810111c01cb44100a1c01c12810011c00401c12542812142810142800143c000f38001038000f3800105400143c00091c00081c00005420070000142800012800061c00061000051000115800112c00162830162c001428000128000b2800142400142000105400143c00133c000b48000634001114001038000f38000d30000b1c000a1c00061c00091c00081c0001000007000006100005100 7 8 2 (.L 8 0x91c01ca24100a2400000055912010112004472010081c0 7 9) (.L 3 0xa2002872010081c0 8 10)), by decide +kernel⟩

private theorem c0_1m4_1_1_2 : Ce 8 4 0 5 281437446038800 Gc0_1m4_1 1 4 :=
  ⟨22, 0x2500650026046100451875007518251805036101261151000502651146117515750165014609450036093500, 1, 0xc30830401474452ce, 0x4200, (.X 88 0x2480410472410090c02470c10091c00031c024a1c10ca1c100b28000a1c00090400012002c12811c128124a04120a04100a04004028100a0c02860c138c2c10060c01840c12872c10c624144a2410c81810472012881c12481c100b30000d30001034001440001034001408000d30001508201528000a38000a44000a0000062400092000091c000b30000b1c00011c000a2400122400080c00072c30081c000628000b28001528001408000a3800144000124c000624000a24001224000a44000944001034000f34000a00000914000b30000e30000d30000b04000004000620000a2000092000012000080c000b1c000a1c00091c00011c00081c00031c0006100005100003100 17 9 2 (.L 3 0x11040049441009440 1 17) (.L 8 0xa38028b38100b3800000050111c01c34410110c00c9441 14 10)), by decide +kernel⟩

private theorem c0_1m4_1_1_0 : Ce 9 20 0 6 281442009445904 Gc0_1m4_1 1 4 :=
  ⟨27, 0x371186155709860176010603861871018704860056007600270471000602571147112711761156182618260061004709460037093600, 1, 0xc308304014b1c5246, 0x5200, (.X 66 0x910024110110a24100110004010101810010860110b28105a2411082c11932410094c00154c00154400113c00103c001544000c10000710000610000010000540200500200510000c5c00182000175800154c00094c00103c000c10000b28000a24001a24000b60001a04000904000c5c000b28300b68300b24300b2000192000182000185800175800154c00094c00155000131800124400010000123c00113c00103c000c34000e34000c10000b10000a100009100008100007100006100000100005100 7 11 5 (.L 11 0x71001d810101810060b10100b1000181c00071001072c160b1c110b1c100b1c0 4 7) (.L 4 0x6100109181009180000005 4 6)), by decide +kernel⟩

private theorem c0_1m4_1_2_3 : Ce 7 0 0 4 281432882631696 Gc0_1m4_1 2 3 :=
  ⟨20, 0x35092511640135116415410051016418541135045400540164000403650425045100340024000402, 0, 0x482012040, 0x0, (.L 95 0x1018040118101018000118040018104018100018001118101118018544101114044814100814014720101000001004000240104240101008040b08118844120614100b0802ca0810081c02061c100b2802c028114044100b40104b40120d1810002802820011820011420012c00812810010810012c004140004100834000818000d1800111800101800011800060800071800091c000908000a08000a04000108000b00000008000718000608000614000108200e04001100001118000d1800011800083400084400084c000d48001048300b40000e00000b00001100001000000b3c00091c000e04000b04000004000a04000d18000c18000908000b08000008000a0800010800091400081400071400061400021400000c00040c0 6 16), by decide +kernel⟩

private theorem c0_1m4_1_2_1 : Ce 8 8 0 5 281437446038800 Gc0_1m4_1 2 3 :=
  ⟨23, 0x61002604750175155100361126116501461165114609251861017604750075180503451865004500350025000502, 1, 0x54201504014e14540b, 0x4200, (.X 133 0xd18100118134118100118000d18004018134018100018001418101418018950100950050f2410093c02483c124250100f2003c62014012c12c100140004138d00140d00130d00100d44104d4410533413c62411820010031410404c10020c13ca18150a1814d204135204108050128f50100108150108100a3c000a18000f18001118000218000118001418000818000810000918000818000d1800021800040c00020c000204000a1800010820010c20120400002c000250000150001418000a4000114000102c00004400004c00000800003800004800040c00012c00003400004000000c000050000150000e44300e40300e34000d40000d30000118000d18000014000a3c00093c00005800165400092000004400004c000048001348000910000810000008000908000038000004001304001204000204000050000a50000f50000250000150000034001134001334001234000e34000134000040000a40001140000d40000f30000e30000d3000002c00012c000a1800091800081800071800000c00050c00040c00020c0 17 0 26 (.L 25 0x530014030100030030e00100014000530000038000e14130e1410053810053800000040102c02c14010014004110410110400424410404012c0401011080411001080441040441000440 12 5) (.L 3 0x11180180441000440 6 17)), by decide +kernel⟩

private theorem c0_1m4_1_2_2 : Ce 8 4 0 5 281437446038800 Gc0_1m4_1 2 4 :=
  ⟨21, 0x751575012500510026114611751861012604610065007500050376044604651165014609450035000502, 0, 0x542015040, 0x0, (.L 95 0xf2002003c10003c00023c10022010023c00022003c50812050810021400861410052011412010012010052000080401402010402010002000132010132002074c10131c04c41c10041c01c91011c04c12044c10061401411810042401082411400812020011c20010810011400410053c11081c104218110d20100220000420001320000520000920000f2000081c000804000434000d20000920001034000200000a24000500000f4030053c00130000020400060400132000052000080400021800022800044c000214001414000200001300000500001208201204201244000044000a2400043400103400053c00003c000e20000d2000002c000c2c00021c00041c000a1c00091c00081c00020400060400050400000400040c0 8 15), by decide +kernel⟩

private theorem c0_1m4_1_2_0 : Ce 9 20 0 6 281442009445904 Gc0_1m4_1 2 4 :=
  ⟨25, 0x7101570986188601060336182704260071006100561856007601271157117611471137118615870476008600460036000602, 1, 0x60201804014a3851d3, 0x5300, (.X 155 0x950124150100150101424001404024050104050101400001550101550050554101514054c14114054100530030314100c0c03140c118d3811823411800810810012c00412000411c00410090402520412c04c11c04c10014c101718018c5c15585013185012c60012060011c60010801813801815c91812c91812091811c918160c54101224024f4810123c00504813d04811892810140000050000404013c04015100011500014055013141410183000185000155000143000142000140400140c00040c000234000d1000020400123c00110820113420110420113c00020000090000003c000018001550001414001424000c18001440000540000b00000b20000020000b1c00001c00081c00140c001500001000001854001850000234000e34001414001830001530000530000c5c00182c000b4c001728001240000540001424001724000b24000a2c300a20300a1c300a24001458001500000200000e00000b00001300001000000900000b20000920000020000b1c00091c00001c00081c000d1000051000120400140400020400130400100400090400000400123c00113c00103c00093c00003c000218000e18000d18000c18000b18000a1800091800001800081800071800050c00040c0 8 2 15 (.L 5 0x14200500201000200002201002200 8 20) (.L 21 0x1718018e5c100e5c000e1805ca38118a38118e28100e2800000040131c01cb4c100b4c04c12c14c11c100b0400070402c80411c8041008040042201002200 6 23)), by decide +kernel⟩

private theorem c0_1m4_1_f0 : Ce 7 4 0 4 281432882631696 Gc0_1m4_1 3 0 :=
  ⟨21, 0x250451002509641864012418040354015101251135110402350941002400641554113400640065045400, 2, 0x4832521890c80c3486, 0x32023201, (.X 121 0xb3c03c62c100b0c02d20c100b1802d21810c64810064800000050c72012473812443811c438100738000e1001c938110938100938025038101038038140101004040d0410494010081c00c42011c420100134034204100234034e08100904000938005324139324124a2c11ca2c12442811c42813cc2c12460c11060c138d40134c38124718110718134e0414c138100b30000d30000b38000338000738001038000e34000e3000023800020000030000031800031c000f1c00060c200718000324001038000338000e10000a2400091800091000091c000940001304001338000238000738000138001034000e30000e10000b28000b24000324001324000a24000b1c00031c000f1c000a1c00091c000940000318000f18000918000718001350001304000204000b48000238001138000138000834001034000134000b30000f30000e30000d30000310000a2c300a100009100008100007100006100005100003000002000001000 6 11 6 (.L 5 0xf1c03cb1c100b1c01c62c100b180 7 15) (.L 18 0x33803890c10032400c62410000440091800cb24118b24138b24100b24024e2c100b3803872c100b0c000b1c00c62c11c62c100b180 14 3)), by decide +kernel⟩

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
  have R1 : Tru n d b i j (Gc0_1m4_1.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_1_3 H1 o o'
    · exact gs e [i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_1_1 H1 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_1_2 H1 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc0_1m4_1.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, k, k + 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_2_3 H2 o o'
    · exact gs e [i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_2_1 H2 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_2_2 H2 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_2_0 H2 o o'
  have H3 := snoc H2 R2
  exact gf e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c0_1m4_1_f0 H3 rfl

def Gc0_12m4_1m4 : List ℕ := [129767388074512, 167133602435585, 167129307468305, 134165434585616, 134165434556928, 134199793185553, 134156844597251]

private theorem c0_12m4_1m4_0_3 : Ce 8 64 0 4 280883126817808 Gc0_12m4_1m4 0 3 :=
  ⟨10, 0x2509350935043510541164153511341825112418, 0, 0x143085040, 0x0, (.L 37 0x51801481810081800051802031811431810031801870c10031c01c00c10030000c90011c20c11820c10030800c00811c20010090002410010032410030002410c10010c10090c00020000032000090400030400000400030430031400081400021c00001c0002180007180005100 6 5), by decide +kernel⟩

private theorem c0_12m4_1m4_0_1 : Ce 9 136 0 5 280956409701648 Gc0_12m4_1m4 0 3 :=
  ⟨11, 0x26094518360435154611751565113611351826112518, 0, 0x143085040, 0x0, (.X 41 0x81000832012432011032010032002000c10021001030812020c10090c01c22410c22412022410831c10031c10020c00c00810000c00010c100a0c100a0000012810c12810022400012800020000090000010000070c00010c000a0c00022000092000002000021000071000060430060c3006100003100005100 3 7 19 (.L 14 0x22000872010072002001c10021c00070000891c10091c12091c10091c00831c12431c10070000070c0 8 2) (.L 13 0x2002070010070000072000021c12021c10021c00841c12041c10071000031c11031c10070c0 8 0)), by decide +kernel⟩

private theorem c0_12m4_1m4_0_2 : Ce 9 132 0 5 280956409701648 Gc0_12m4_1m4 0 4 :=
  ⟨10, 0x4609360946104604651175154611451836113518, 0, 0x143085040, 0x0, (.L 36 0x51c01491c10091c00051c02431c11431c10031c01c60c10031801800c10030000080c11c32410c21c10080002010010030800c00811820010030000010c10030400090c00080c00091400030430031400080400030400021800021c00061c0001000002000006000005100 7 5), by decide +kernel⟩

private theorem c0_12m4_1m4_0_0 : Ce 10 276 0 6 281029692585488 Gc0_12m4_1m4 0 4 :=
  ⟨11, 0x37095618470457114615861576114711461837113618, 0, 0x143085040, 0x0, (.X 41 0x1832410081002422011022010090c02420c12030810032002000c12431810831810031810021000831010030800c00810030000010c100a0c100a0000012810c22412022410092000090800080800031800030400032800012800090000080000020000010000031000021000070c3007043007100006100005100 6 3 21 (.L 13 0x8000206001008180006000202181002181002180204181084181006100003181103181003180 0 8) (.L 14 0x2180088181008180200181002180006000209181089181009181009180243181083181006000003180 6 2)), by decide +kernel⟩

private theorem c0_12m4_1m4_1_3 : Ce 8 4 0 4 280883126817808 Gc0_12m4_1m4 1 7 :=
  ⟨12, 0x741564150402610025045100540135097504740165046401, 0, 0x83082040, 0x0, (.L 43 0x500014800100800000120104020100520020a14100a2002002810010000080000430012030010030000020c10cb0012010c10032c00c22c10892c100320000a20000b0000020000081800010c00092c000528000120000320000a20000308000908000b08000008200500000b00000a000002000009180008180007180005100 0 5), by decide +kernel⟩

private theorem c0_12m4_1m4_1_1 : Ce 9 132 0 4 280951846294544 Gc0_12m4_1m4 1 7 :=
  ⟨16, 0x402640064157415540135095400340041002400510025047504740165046401, 0, 0x83082040, 0x0, (.L 45 0x34034300100300000c0c100334034e0c100e34038b34100e2c03802c10033000c23010013810000403810c10030410c03010030000c200100338000e2400092000062020071800092000000800033800003000003400073c00053c000e24000304000e0400090400000820002c000d2c000308000008000c08000b280009200007180005100 13 0), by decide +kernel⟩

private theorem c0_12m4_1m4_1_2 : Ce 9 68 0 4 280951846294544 Gc0_12m4_1m4 1 8 :=
  ⟨11, 0x65047418841564017509350954018504840175047401, 0, 0x83082040, 0x0, (.X 40 0x91001012412802410402410002402430010002800012811812812412810c01810401810000c00c80010080c00c22010011000401010000400030410000c00c200100800000018000a0c000a04000304000a240003240001240008080000080003080007002007082007100000100006100001100005100 6 0 15 (.L 14 0x12400462410062402431810060c00060400ca18104a18124a18100a1802801810401810060c0000180 9 1) (.L 13 0x32402460c10060c00062400c11812411810060400441812441810061000c0181100181000180 9 3)), by decide +kernel⟩

private theorem c0_12m4_1m4_1_0 : Ce 10 324 0 4 281020565771280 Gc0_12m4_1m4 1 8 :=
  ⟨19, 0x8415410024003400350954016401740054006400750904022504650451008504840175047401, 0, 0x83082040, 0x0, (.X 66 0x14434100d1003451012061412120c13411412011412c11410402012041810120c00c248100d0400403410c048120a14118a1410000400030410000c00c200100b0c000a1400092c200a24000a3c00120000020000103c201140000c08200c00200d30000510000d20001220001208000d0000120000080000020000111c000828000818000a18000d04000b04001140000a3c000d38000d14000b14000a14000614000114000d3000020c000b0c00010c00050c000a240005240008100007100006100005100 5 8 17 (.L 7 0xd04034804100d200008040345201045201008140 1 13) (.L 10 0xb0400482c10082c02c32010080400080c02c52010452010c5201008140 1 11)), by decide +kernel⟩

private theorem c0_12m4_1m4_2_3 : Ce 8 4 0 4 280883126817808 Gc0_12m4_1m4 2 7 :=
  ⟨23, 0x74187400541135116401240074014100540135093400040225045400640004035100510125117504741565046415, 1, 0x43081040083402052, 0x7601, (.L 54 0x14800000050100c00c74010404810101c04031c10cb40100b0c00c22c100b0c00c62c11810c10101c00070c00051c00151c00051000085420092000022c00131030144c000c2400102c00060c00005000000400101c00161c00151c00051c00144c000048001240200e48001130200f4400102c00022c000f2c000e34000c24000124000118000b1800062800012000092000010c00020c00070c00060c0005100 18 1), by decide +kernel⟩

private theorem c0_12m4_1m4_2_1 : Ce 9 132 0 4 280951846294544 Gc0_12m4_1m4 2 7 :=
  ⟨24, 0x240064005400340041000402840164013509540151002504251135115411510184188504840004037504741565046415, 1, 0x43081040086442050, 0x8601, (.L 64 0x1004000000501118018444144f1010111004431014520c10034800c248104040144e3c13c81014431814410c14810c105244100148004d4810083c001110000810000610000310000f1000051000161420165400155000024800111000081000175020135c00060c001604000d0400030400030800082c00165400015400083c00113c001550001348001148000d48000248001000000100001138001044201038000f38000d30000a2c300a240000240008100007100006100003100005100 1 16), by decide +kernel⟩

private theorem c0_12m4_1m4_2_2 : Ce 9 68 0 4 280951846294544 Gc0_12m4_1m4 2 8 :=
  ⟨25, 0x6400541135112511540034002400841884000403410064155101840164016504040251002504540135098504841575047415, 1, 0x430810400832c224a, 0x8601, (.L 63 0x928000000500b0c00cf2c12812412c90c13ca2c128c3c130528100b3c02482c13c82c100f2002033c104d2810032000c220104034100920000f2002472013c72010033c000f1c000c3c000c14000c54000b3c001654301758000c3c00103c000d5c000d0000184020146000020c00090c000c14001758000c5400144c00090400000400124c200e48000b3c00113c000c3c00033c00103c000220000b20000e20000d28000b28000c28000a2c20052800091c00081c0007180005100 10 9), by decide +kernel⟩

private theorem c0_12m4_1m4_2_0 : Ce 10 324 0 4 281020565771280 Gc0_12m4_1m4 2 8 :=
  ⟨26, 0x35119504940024004100250451002511510154116415040294016401350954016504640034005400040394188504841575047415, 1, 0x4308104009834224c, 0x9601, (.L 72 0x93000000050183403436013012413490c104f30101834034560100534024e34114e3410053803831410033800c23810093800053802533811533810403c10181400031400053400171400085c20081800071800053400161c201654000e08000e3400181400031400054c001714001538000e4c00054400124400071800194830106400180c00090c00181400171400031400165400153800094c00144c000e4c00000400090400092000054400124400103c00003c000c3c000308000e08000e34000c34200c28000b280009180008180007180005100 12 9), by decide +kernel⟩

private theorem c0_12m4_1m4_f0 : Ce 8 64 0 4 280883126817808 Gc0_12m4_1m4 3 0 :=
  ⟨30, 0x240164002415740164013415540174007504650451000403741835045400250425412400340031002509641535090402351174155101410054112511, 1, 0x55101508, 0x7602, (.X 237 0x2821c13813415d55016945411945410070802472010c72011881c10881c11810011010010810010081c02171c15075c15475c15066815da1812891c12046816861012196814996811c12010012015120c16434815c34810d764120c2c110c2c134c2c104c2c15031c15431c12011411811413811411011410811412cc38100a24028524104524174914160f2c10065000064805131814931811d25415d25410d254100e14000e04014238104238100e34000e08039308101034028c40134c40140c08120230110230104230161b7410063803821813021812c21814c608128b40108b40130b4012401412850011c50010070c00170c001a4800074800174800144800054800034800024800014800154800124c00123000122c00120000164800140c000354000348001c58201c3c000248000a2c00102c001030000c2c000900000300000914001b14000500000818000610001a48000f2c000608000e08000c2c20023000022c00070400060400050030050400014800010000063000062c00060000144c000a40001874001a64001d2400186c001d6c001a2000192000183c001c3c000a1c00091c000a18001a18000818001a5c00196820195c00085c00075c00065c001038001c50000f50000750001750000a14001814000914001b14000814000714000614001a10000810000610000510000834000e3400053400043400190c00070c00170c00140c000a08001008000808000608000e08000508000408000d08000a04001804000904000804000704000604000504000404000d0400020400075400175400145400035400164800144800034800154800084c00064c000e4c00144c00024c001244000a30001030000830000630000e30000430000d30000230000130000a2c00102c00082c000f2c00062c000e2c00042c000d2c00022c00012c000c2c000a000009000008000007000006000005000004000003000002000001000 20 8 28 (.X 29 0x20248118248110248104248120148118148110148108148100848000448000248000148020648110648108648104648100848000648000448021a48119a48111a48101a48049568101a540684541004540000004008500 12 5 11 (.X 104 0x4234100d08009034108434135010110834108834100834000434000d08000d30001034040b34101034000d2c040e3412ce34110140100e34034138100e04000e30040c04138c04138130101010001008000130010140108140131004101004000e2c040b0413812c101004040a04104928124028100a24000a00024728100728101010040b1010042c02c910104628100a1c02861c10071801851c10071401c21411c508100a1800061402891811491811881410081401492010012c02012411812411012412890417490412c90410092000091800091000090400050802022411822411022410422411490810090800070002400811c200100918024018124020100910024010100800000600000400000200020c00118c00110c00108c0010092c02cc24100e14000c00038c141245301005301005300 12 24 9 (.L 34 0x1d04005874101874001d04060574104574101d14075b14101b1406cd14101b3400053406d834115834134160101804014e60104e60115838101838038c60101834001830035060131060101060040b6010183800182c040c60138c60134c6012cc601018300 1 29) (.L 7 0x12c02d80410180400182c004c6012cc601018300 11 1)) (.L 54 0x548048614100614014b18148b1812c84810082c04852012c520100814020414118414100510015210100548020c48118c48114c48110c4810123002cc1812063011063014863010063004801813001812c01810060001404811920010120001424810024810062c008b48130b4812122c11922c10122c04812c10012c00452c100200000b00008c0012cc0010050800052c000c00008c1412cc141005301005300 18 5)) (.L 38 0x174c05c84c10084c04d420100000500454011a54101a5405526810174c04d45c14d42010085002035010140c05060c101a4806864816865411065410175000d71814971815065c14c65c10065c00060c05d41810d41815541814941811880c10080c00065000d42014d4201188501008500 19 23)), by decide +kernel⟩

private theorem c0_12m4_1m4_3_3 : Ce 9 128 0 5 267762270168336 Gc0_12m4_1m4 3 4 :=
  ⟨10, 0x3609460965117515460446104611451836113518, 0, 0x143085040, 0x0, (.L 35 0x71001c81010081000071002031011c31010031001050c10031401400c10000c00090c11032010c21010030801420010c00810090000012410000c00010c10090c00080c00090400000400030400001400081c00030430031c0007180000080005080005100002100 4 7), by decide +kernel⟩

private theorem c0_12m4_1m4_3_1 : Ce 10 272 0 6 267835553052176 Gc0_12m4_1m4 3 4 :=
  ⟨11, 0x37094615571186157611561847044711461837113618, 0, 0x143085040, 0x0, (.X 40 0x61001821011421010060801830811030810031001000c10031400c21412421411021410032410832410030800c008100300000a0c100a0000012810030000010c10012800060c00010c000a0c00062400032400010000080430080c30062000001400061c0000100005100006080000080005080004080 9 3 21 (.L 13 0x100109001009000009100002241102241009080106241086241006240183241003241003240 4 0) (.L 14 0x4080089101009100100241009000009080005241105241085241009140143241083241009000003240 2 4)), by decide +kernel⟩

private theorem c0_12m4_1m4_3_2 : Ce 10 264 0 6 267835553052176 Gc0_12m4_1m4 3 5 :=
  ⟨10, 0x4709570986157611571057045711561847114618, 0, 0x143085040, 0x0, (.L 35 0x61401881410081400061402031411831410031401440c10031001000c10030000c90011432010c21410030800c00811020010090000012410030000010c10080c00090c0009040003040004080008180003043003180007180004140002140001000004000002000 5 6), by decide +kernel⟩

private theorem c0_12m4_1m4_3_0 : Ce 11 552 0 7 267908835936016 Gc0_12m4_1m4 3 5 :=
  ⟨11, 0x58046718480957156811871197155811571848114718, 0, 0x143085040, 0x0, (.X 40 0xa14014228108328124328100a0c01c30012800c10000c00080c10831c12431c10090c02822410c22410021400831410020c00c00810080000012010000c00010c100228000224000a24000200000a0000090000070c00080c00080400000400030400021400071400060c3006043006140003140005100 3 7 25 (.L 14 0x21c008a1c100a1c02801c10021c00070000891c12891c10091c10072400831c12431c10070000070c0 7 2) (.L 13 0xa00028700100a1c00070002821c10021c10021c00851c12851c10071400031c11431c10070c0 0 10)), by decide +kernel⟩

private theorem c0_12m4_1m4_4_3 : Ce 9 128 0 5 267762270168336 Gc0_12m4_1m4 4 4 :=
  ⟨21, 0x260461002611850125157515650175014609260925013609510036040502651145183518461136112500, 1, 0x142005040142105043, 0x4303, (.X 114 0x500830108010128b14100b1401482c10143001c03015003011061410c61410003003090010002400022410401c14812012c12011c80412050410083002053010080400084800082c01c02010402014802012c020114800101414014850100124100024000b24128b0410012c11412c11081810c81810023010085001d32015132012064c10004802d20410014810070000001000000c00080000085000081800081000080c000614000644000818001318000d44200e3400022400084c00081c00131c000800000700000850001350000050000804000004000008000848000148000818001318000e3000023000012c00122c000814000014000114000204300248300214000614000c14000b14000644000b40000540000c28000b2800102800053c000e34000810000010000610000510000124000224000c24000b24000a2400080c00070c00000c00060c00050c00040c0 3 0 35 (.X 16 0x40b10100b1001032c110314100b0c00050c02c10c11410c10431c10010c000b0c01c00c10400c12c00c11400c10000c0 16 5 31 (.L 23 0x72801c128100128004928100728000a2401c02812402810002800142810072800002800142801cc28100c28150c28101428000c280505281305281005280290141005400 10 7) (.L 3 0x10100105401005400 4 16)) (.L 10 0x80c02120c10080c00120c02010c14810c10010c00400c14800c10000c0 3 8)), by decide +kernel⟩

private theorem c0_12m4_1m4_4_1 : Ce 10 272 0 6 267835553052176 Gc0_12m4_1m4 4 4 :=
  ⟨23, 0x86159601860157092709370957112711060276113100360076013704361856182760710061002704471137112600, 0, 0x142005040, 0x0, (.X 156 0x24b0412c130100c48049130100c44044030100c0003010013c10c10cd04100d48048e3411ce3413c00c104028100a00029100101100000244100f2403c024104024108b2013823c11023c131244100b0803820411020412c108139008111008100d0c03440c13c40c10440c10040c00c510100e3c000e48000e04000e0c03c43814843810443812043811c43810c438114e10100b0400402c10802c104d28100c48001210030148134148110148119204100f0001013c10013c148f04101100000144100110004010128400138d40110d40100c2c000b00000900000800000700000f48000f04001204001108000f08000108001008000a1000081000041c00002c20040000040c00103c301004301008301034000d04000e08000e10000c44000e40001634000e34001034000e54000c2c001128000d28001454201428001328000e3c00063c000624000b24001148000d48000648000f48000c04000e04001104000d04000a04000f04001204000e14000e20000b20000e08001108001008000f08000108000e10001010000d10000a10000f10000110000510000810000210000e1c000d1c00081c00041c000c00000b00000a0000090000010000080000020000040000070000060c00050c00040c00000c0 8 1 10 (.X 27 0xd1c00061c03521c11921c10121c01c848124b04100b04004c2c11c800100c2c00122000080002c830148c20100c20100c200311201011200442201012200008080301201441201481201081201001200 1 6 6 (.L 19 0x40c01060c10060c00c018100610010f18100f1810cf1810060003c91810091810063c00062403c11812411811011810011810c1181006040 3 4) (.L 17 0x61c01cd18100d18034a1810062800061c02801811c0181006000011181011180006280441181341181281181001181006040 7 6)) (.L 10 0x810010f2013ce20100e20000f2000081003812013c1201101201001200 4 8)), by decide +kernel⟩

private theorem c0_12m4_1m4_4_2 : Ce 10 264 0 6 267835553052176 Gc0_12m4_1m4 4 5 :=
  ⟨23, 0x57099601760186018704261837042704710061003618060236153711271176118615561876005600571147112600, 1, 0x14200504014214524c, 0x5303, (.X 76 0x28930114c24100000528144109114130b1c114b1c128314124134120134134204134124140124104040104044108044130d2c114d2c13470812840c100d04004034100d2c000b1c00152c00004000135420144c00040c000b1c00000c200034000d30000044000c44001650000004000d04000d14000c14001114000d2c000c2c00152c00052c00144c001210000040000c40001140000128000428000d24000124000a24000d20000120000920000008000d08000108000b38000f38000d1c000c1c00051c000b1c000a1c00091c00020430022430022030021c00071800050c00040c0 12 13 16 (.X 14 0x51c02891411c914100c1c00052404093012893011c930114c24140c24100c24024d3011cd30100d300 10 12 9 (.L 7 0xa1c01c528100528000a1c014c2811cc28100c280 7 10) (.L 7 0x1128045028101128001028044c28140c28100c280 10 17)) (.L 9 0x920020c24100c24000c20024d30120d30100c24000c20000d300 8 9)), by decide +kernel⟩

private theorem c0_12m4_1m4_4_0 : Ce 11 552 0 7 267908835936016 Gc0_12m4_1m4 4 5 :=
  ⟨21, 0x3715a7019701810028046811870168099715370038040702371838118711281167187100581148112700, 1, 0x14200504014f1051c8, 0x6303, (.X 80 0x5071015072011081c10000053cb1012091811091810c21410c11410c21c10075012c23c11cb2810072c01c02c10802c10c60810011c12811c10c11c10402810010c00400c120324110324100b1000080000002c00002800080c00002c20000c00040c00091800090c00092000080000000400070400002c00094c00075000000800070800094400091800081800071800141800021800124c201238000714000114000214000910000810000b1000061000114000023c000f1c300f04300f08300f1430063c000e34000630000828000028000b2800090c00080c00000c00070c00010c00020c00060c00050c00040c0 7 8 36 (.L 7 0x50c01480c10081400080c01472010c72010081c0 3 5) (.X 19 0x5071011081810081800071005072011872011081c10081c01c32010080000082800080c00072015072011872012872010c72011081c10081c0 20 8 16 (.L 7 0x6100194101014180014100188501108501008500 4 6) (.L 7 0x280014281000500014280008501288501008500 10 0))), by decide +kernel⟩

private theorem c0_12m4_1m4_5_3 : Ce 9 128 0 5 267762270168336 Gc0_12m4_1m4 5 4 :=
  ⟨27, 0x750165014609610145182604851861008501751505038500251865112611250005026500750076043651450051003500460436044611, 1, 0x50201404014058530e, 0x4200, (.L 87 0xe10010c38100e30000000500c1003061011021810060800811810011800401810021000060001000811820015820010010000030413973011003011820410060800000c01830811030810020c10850c110d00100c5c00174000103c00083c20092000091400050800050c00020c000e10000b14200b0c200b1000040c00103c000a10001740000c00001328001228001a48201a64000118000914000108000508001960000920000630000e5c000c5c001740000258001354001050000600000030300d00000200000c00001328001228000d4400103c000610000e10000d10000210000c10000b10000010000a1000091c00081c00010c00060c00050c00020c00040c0 4 14), by decide +kernel⟩

private theorem c0_12m4_1m4_5_1 : Ce 10 272 0 6 267835553052176 Gc0_12m4_1m4 5 4 :=
  ⟨27, 0x860186007600870426185600760157099600060396185618260036003761710127047100271186156100761106029601470437045711, 1, 0x5c20170401403c5216, 0x5200, (.L 80 0x1618018858101620000000518020100620020218100608018008100220020c08100c08008130100130030004100100000030004d0013cd00130d00108d00100034030d08100234108e18118500108d38108918118424158b20100b20000f34000234000e34000418000b4400124400040c000130000030001a0c201a5000194820196000156000162c00195c00185c001618000018000e54200e34200e1800041800144c000b44001244000108000008000e08000608001140000134000f34000c34000e34000234000020000c20000b20000620000424000a2400062400022400002030001400071400061400040c0 6 22), by decide +kernel⟩

private theorem c0_12m4_1m4_5_2 : Ce 10 264 0 6 267835553052176 Gc0_12m4_1m4 5 5 :=
  ⟨26, 0x86159600860056187600710126187611260027114761460056006100960186015709760106039618060227047100570447045711, 1, 0x5c2017040140585413, 0x5200, (.L 83 0x133003104c101340000000531240101030040f3013023c100f0800813c10013c00403c13c23010003c000c0803c200130008100004000e04100d58100e00000f08000238100e08130e0813ce08131200100e00000d3814d440100034000234138d08130d0810103c001050000040301200001240000750000e08000d08000d30001264001200000e0400076000124000176020155c000e34001634001534001350000750001050001330001230000e30001138201134201130000030001030000530000d3000052c000e3c00003c00013c00103c000c3c000e08000008000108000d08000c08000a2c200a2000092000071800050c00040c0 12 19), by decide +kernel⟩

private theorem c0_12m4_1m4_5_0 : Ce 11 552 0 7 267908835936016 Gc0_12m4_1m4 5 5 :=
  ⟨27, 0x2700a718a70048716700970168098701871197158700980497007100a701070281002804281107032718810147006718580448046811, 1, 0x68201a0401400c5206, 0x6200, (.L 83 0xd18034818100818000000534020100d20020234100d0803400810022002170810025c00815c10015c05c00410010000005c00440010840015c40010c40013520010001003440815c408100210108a34134b2811852010081400071400181c000e6020103800071400164000021000040c00085c000814000800000d2c000c2c001a58201a10200d68000d48000108000d08000d2000191c00181c000d18000d0000002030120000020000080000015c00085c00005c000d28000228000110000d1000021000171000164000153020154c00144c00103c001244001038000f38000d2c000c2c000a2c000a2400081400071400061400040c0 6 13), by decide +kernel⟩

private theorem c0_12m4_1m4_6_3 : Ce 9 128 0 5 267762270168336 Gc0_12m4_1m4 6 4 :=
  ⟨32, 0x46093609851885002611610145006511461025152604460445187604860465002500750065103604351561005100350005026501751585017501461136110503, 1, 0x2000040091102483, 0x8701, (.X 282 0x3c97c12192c12d64c12195817c96412d92410164c02d94c15994c11804810195800164c065b5814db58121b58160f6412d93c16092017c92012416c12580410061010192c000b4c06412c13c12c14c12c12012c16406c13c06c12006c11031410050c111a0015827c12071410451c10051c111e6811471014471010111c044a1c101f2406457c13c57c12457c12057c13562c15d42014da6c101854060954114954111f78164f5410181812924416093c11493c150f2411820016020011420011c20010c20017c20415083c154f20101548001524054a24150a24131038101f1401467c11067c101b0006400413c00414c00412000410810016010016c10010151c02c72412872415491c12091c10981417d81410581412d06415906413506414192013992015192010860c101a6c001a78001900000600001a00001b00000f0000010000040000004c000020000044001c00000e7020103800194000193800195000192000142000193c000f20000f30001900001800001c00000f0000002000004800004400081c001924000f64200f20200f2400152400094c00092000091c001a0000040000040c00051c00041c00091c001a6c001b0400011c00026c00025800020400027800020000021c00061400061000031020060c000a48000a44001800001030000e30000a1c00021800026c30020430026000196000066000195c00194000027c00067c00187c00182c00102c00026c001a6c000258001058001f58000b58001b5800193c00183c001938001738001038000b38001954001754001054000f54001528000204001804001f04000b04001b04000278001f78001a78000178001950001750000f50000a50000214001914000614001814000f14000114000610001f10001a10001e10000510000200001d00001c00001a00000100001924001824000b24001b24000f24001524000a2400012400142400052400194c00174c001a4c00004c00094c001920001820001020000f20000e20001520001420000520000920000648001048000e48001548000a48000048001734001034000b34001634000e34001534001434001334000a44000044001244001030000f30000e30000830000d3000021c000b1c000a1c00011c00051c00041c00091c00081c00020c00060c00050c00040c0 9 27 3 (.L 112 0x177c07c25c10025c009e5c10995c17995c10177c00173800177800885c17c85c13885c17885c17d72010172005cd2010195c05cd64121934101934065434101434050834100834020c34100d30030f34100f3403d53413575410177c00175407c95c15495c135054178264100264009f6416567c154840100f34034b3c135630134b5410172405d32410094c04cb24134e30134b50101f5800163007c85813085815c838130838100b3c000b54000b50000b24001020001620000e2000083403c82c15482c15082c12482c140b20158b20138b20134b20100b2002582c12182c15d424101820001424021460125850100b5404195412d95410195400182c00185005586412d96015196010196006026417c26410197806487810026406480817822016487c15887c100220001f2000812017c12017812010012007cf04120f04100f04005b3c101b3c03c96c101b240 31 23) (.X 10 0x20000220100220008120100120009b20105b20101b2002096c101b240 3 21 2 (.L 25 0x1c00011c10011c00481c10081c10081c00402011c02012050010052001c50410011412011410011400401412001410050000001c01440011c40010040000111010044400000044950c1 7 0) (.L 28 0x81c02011c10011c00081c00401c12001c10001c01c40010040000111011030010000c00044400120c10000040120c00c64810120c04950c10064804951810c65410065401855410151401835411435410150c0 7 8))), by decide +kernel⟩

private theorem c0_12m4_1m4_6_1 : Ce 10 272 0 6 267835553052176 Gc0_12m4_1m4 6 4 :=
  ⟨29, 0x96009618970486005600760026183618561826003600860171012704870471002711571186159601961561000602760157097611471137110603, 2, 0x200004014b50531609a242391, 0x52009801, (.X 143 0x2430011830012450c118a10124e6815071813804011cb04118b0414054411965413862414052811934811935811c32c11832c10c824124620100e18038d18100a1002851015803011820010c20010003000810013010010c10015800415400414800411874c110328101014000900001600001500001000000068000048000004000030001c0000197020195c00185c00134800090000075400075000136020134820074c000748000b18000a1800060c000038000068000048000918000818001318000218001218000604000718000e3400063400000c00020c00010c00040c000920000b1c000754001654001c00001600001b00001500001000000a4400104400075000103800003800193800074c00164c000068000e6800195c00185c000e5c000008000748001548001348000b18000a18000918000818000718001618001518001418001318000218001218000b04000704000004000204000604000a14000914001014001124201114000b10000510001030000230000130000f34000e34000634000b08300b04300b30300b0c000a0c00090c00080c00070c00020c00060c00010c00050c00040c0 12 22 6 (.X 12 0x1500000254101508008154155608101504055604101608001604008c58104c581016300 1 6 2 (.L 19 0x1038038a40100a40029140101044000a38001038040e441291381411381011380000005009680680241009000246001000180001181006040 14 16) (.X 9 0x150000065410465410151800001805411810011811c6041006040 18 0 8 (.L 11 0x75401c15410070401d2041552041012040042481002480080481040481000480 21 7) (.L 3 0x12180180481000480 6 18))) (.L 13 0x1410050610100610010b18100b1800141800141001942c118b50110b50100b500000044016300 4 20)), by decide +kernel⟩

private theorem c0_12m4_1m4_6_2 : Ce 10 264 0 6 267835553052176 Gc0_12m4_1m4 6 5 :=
  ⟨35, 0x27042709710071019600960161018600370997048601870476012615261851005618861536000602476196154615271157097600560057047611460061002600571147110603, 2, 0x20000400997425d81424852d4, 0x98015200, (.X 255 0x2841411012c13101012c634120d1813084017576412995c101254049530148c54114c54128c5411831413081415da2815cf74100e28000a10039128115128111128101128028644128064114824101254030848154848100c20000c48020130148130114130140130128130110130120f34174f34101874131b20155b2011840c12043c11443c130f1012964410166012966015e168114724100f5c05e03c13c20413420412820411020413c20016020013420017420014420015820012820011020015002c16402c11402c14002c100b0002c10010810012000414800411400414000413c60816060813460817460814460815860811060811481c100058000028000010000004001400001900000800000b00001200001d00000500001700000040000078001b7820096c00215c001f0000092000086c00081c00081400051c00084000054000050c001d0000212c000e2c000b7c000e04000b0400020000025400020400141000081000121000051000001000101000032020031420034020040c00205c000f14000f08000f04000f7400022c30020430060800062800091c000f1000094c001a84000f34000f30000f18000e18001818000d18000c18000f20000920000d2000062000212c000e2c00192c000d2c00062c000f8000228000096c000c6c00086c000948000848000f74001874000d74000674000f14000914001414000e14001914000614000814000e44001844000644000544000f08001308001808000d08000608001d08001108000b7c00095c001a5c00215c00195c00205c001b5c001400001900001c00001200000200001f00001700001440001940000840000540000078001874201858000658001158000258000954000c54000b54001c54001b54000254001a28000e28001928001828000c28000628000228001728001628001528000f10001410001310000d10000c10000610000810000b10001210000510001110000210001010000f04000e04000d04000c04000b04000204000004000a0400040400091c00081c00051c00060c00050c00040c0 0 29 33 (.X 18 0x2c01010013c100f0400001000403c110f00110d2c13cd04100d2c000d0402c034104034110d00100f00000d0003dd00135d00101d000 0 5 34 (.L 74 0x1410010b5010142c00000050934810134804894c10094c04c224100908025508149508100254008a5410134804c448101210048c10101528028554100c10000554010530154c14100c14030614100614014718114e54128e54100e54054c38114e30100e30038630110630100c1800061c03081811c818100620018220130138154b38100e2c000b1005052c13852c11052c100b14000e0402c11413850410050400090800080800421412450812050815102c12c04015452812d94014056410191400050800052806401412c0141080141280141040141405001005000 4 20) (.L 3 0xf1403c0141005000 5 15)) (.L 17 0x172805d12812804412910010110004580010180000115c00172800176014585c12985c10185c000004501974064074101d000 10 23)), by decide +kernel⟩

private theorem c0_12m4_1m4_6_0 : Ce 11 552 0 7 267908835936016 Gc0_12m4_1m4 6 5 :=
  ⟨27, 0xa718a701a7008100a8044700681127007100680967189700670028048700070297158711870197014718281198048101581148110703, 2, 0x2000040096642107154405046, 0xa9016400, (.X 155 0x1664058d64140b24124e4013445814122c104b48164b34100b3402d234125538100a2c104a2c100864101634001234035748148b5c13572c12d35412535412020012c20012820010492810892812d24c12524c10892010c828134c1010c81c15401411831410001401410010810015400411800412030011000c10080c00050c00150000080000005800000400006400001800001400000c000060000f60200f30000430001538000e3000154c00152c00132c001548001354201338201348000b4800064800123400124000150000040c00005800001000006400012c000b28000b24000b64000060000b48000008000108000b0800112400090800000c00050c00154c00006800076420081c00005800000400152c00132c00172c00012c000864000b64000060001518000018001538001548001348001748000148000b48000648000114000828000728000128000b28000844001444001734001634001234000f10000010001610000d10000b40000e40001240001524000824001404301414301408301424001324000124000b24000e24001224000a24001124001024000f30000e30000d30000430000808000008000108000b08000a0800090800080c00000c00070c00060c00050c00040c0 11 1 2 (.X 4 0x2c048b0410012c10012c0 0 21 3 (.L 3 0x152c02c0541015000 11 21) (.X 17 0x195141015140001480141541195041495041015040042541040181140181015080000180040541140541080541195001015000 6 21 3 (.L 14 0x10240251401011400010240454401254401014400000004001180045181006140055181155181015180 9 16) (.L 13 0x10240251401011400010240454401254401014400000004001180052181006480495181015180 9 16))) (.L 15 0x40c00ca10100a1000040c02871010c710100710000004501664058064100064064b0010002c00012c10012c0 3 4)), by decide +kernel⟩

private theorem c0_12m4_1m4_f1 : Ce 9 136 0 5 267762270168336 Gc0_12m4_1m4 7 0 :=
  ⟨31, 0x8518850086040503760446112609361125152611610065017501460925018501651105027515750065008515260436042500450051004610460461014518, 4, 0x5c24168c5026541d91591855c60196c05db, 0x8702430543044306, (.X 267 0x58910114d30154e34135a7013da7014dc68114938158e2413841814441813041810160005850014db70145b70114d24118d24158e30154e3016d23c13123c14123c10523c11443411843410160000155811850814cf34130d3c168d3c124d3c110e5c124e5c110e64134e64130e6415941013cd20100d2000881013442012442010042001142013d42013976014185c15994415594416155c14c16c14816c14416c171b04161130100444001130010e44134e44130e44118e4410015413134413d344100d6c000d6806d434169434109434121434110d5013cd50141348105348110a2c118a2c158a1411052811852810130400110400015400056c00136c00046c001c6c001b64001b44001b5c001b04001b54001b3c001b18001d6c000b08000b74200b2800043c00052c00050800052800051800071800056c000e6c001c04000534000e34000d30001b3c00043400042000061420041800040000043c00046c001c6c001b18001d6c00185c00185400175400195c00195800195400133000134000133c000e58000e54000d24000d54000d18001b50001a50001458000b08000b18001b04000154001028000a18000d3c00123c000538000510000e10000534000e3400133400043400123c201348001370000470000e6c001e6c001d6c001c6c00195c301954300e64000464000d64000e44001344001c44001944000e60001160000e5c00045c00195c00185c000530000e30001330000430000d30001230001930001368001c68000450000d50000c50001a5000052c00042c001a2c001340001240001b40001140001840000e58000458001958001158000c58001458000b58001058000508000408000308001408000b08001304001204001c04001b04001104000528000428000328001a28000b28001028001628000524000e24000424000d24001724000c24001624000e54000d54001954001154001854001754000c5400105400165400015400042000142000022000133c00043c000d3c00123c00113c000c3c00103c00013c00093c000518000e18000418000d18000c18000b18000218000a180009180008180007180005000004000003000002000001000 9 16 28 (.X 13 0x185581005580016180144581184581004580590101184401004400010180109401189401010240 28 13 36 (.X 19 0x3846c13446c110e6c134e6c100e6c00046c038d6c110d6c100d6c034f6c101b3c06dc3c16dc1013c47010047006dc34110d7013cd70100d700 14 5 18 (.L 46 0x1b54054d6c100d5406c634154634100d18035b18101b1800151806d71815571810171806d91815d918155918100004554e1815593410191801856411855c115b5c101b5c03596c115b64100000501b64064d6c100d6406c534164534154534100534035b1411856c10056c00056400055c000554000e1806ce14164e1415ce14154e141185381005380 21 27) (.L 105 0xc40031140101b4000114006d940145940101940000c4006d540165540145540131540101054030654140654131644101158001154058644154644100d44045934101118001518045918155918101b64000d64001944001940001918034264144264140264118264145908101908000008464e1c10856411c664100e1c01c638164c18155618158b18100b18018c2c118c54100c1802d630141630155630119630100b5803042c15842c10042c010c2c12c53012c210158210100c2c000c5802c230158230140908130e58118e5815823810160803860813460814460813060814060815860812460812c218100408000d08000c08000224000218010e08134e08164e08144e08130e08124e08118e08100e18019638110e58144e58130e58100564000530000e58000e08064e14130e141585381085381005380 16 12)) (.L 39 0x136804cd6810136806944c10135004cc50100c50000d68051a30134c68100c6800000c501c24024f70101c3c071b3c101b3c03cd6c16c13c10013c03cd0416d13c10513c10113c03cd44150d4c16d334145334105334101334000d44000d0404dc3416dc34145c34105c34124d7013cd70100d700 26 19)) (.L 107 0xe44038344100e0c00034400032803990c14590c12990c10036400c26410190800c064108064109900101908000008438d4410036400190000c46410046410c444100444000d44011944135944101928000464000d6400194400192801066413466414466410866412866411c664145918101918000004401718000a1805d01812901810101801884010c01012966410166410195806515810040000115800161014445811845c10045800101805901011844010045c05d810100460010d60100d60000440061034110d40110958100d40001020034f40120f40110c58144c58100c58059030110c40134c4013cc40141830110e60134e60130e60100e6000183003896011096013496013096011095c161724100c4000102000103c00182400172400162401094013494013094012094013c94016102415d0241590241010240 17 14)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c0_12m4_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 0) (hb : i + 4 ≤ j) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc0_12m4_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc0_12m4_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_0_3 H0 o o'
    · exact gs e [i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_0_1 H0 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_0_2 H0 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc0_12m4_1m4.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c0_12m4_1m4_1_3 H1 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c0_12m4_1m4_1_1 H1 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c0_12m4_1m4_1_2 H1 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c0_12m4_1m4_1_0 H1 o o'
  have H2 := snoc H1 R1
  have R2 : Tru n d b i j (Gc0_12m4_1m4.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c0_12m4_1m4_2_3 H2 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c0_12m4_1m4_2_1 H2 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c0_12m4_1m4_2_2 H2 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c0_12m4_1m4_2_0 H2 o o'
  have H3 := snoc H2 R2
  rcases Nat.eq_or_lt_of_le hb with hb | hb
  · exact gf e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_f0 H3 rfl
  have R3 : Tru n d b i j (Gc0_12m4_1m4.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 3 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_3_3 H3 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_3_1 H3 o o'
    · exact gs e [i, i + 1, i + 2, i + 3, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_3_2 H3 o o'
    · exact gs e [i, i + 1, i + 2, i + 3, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_3_0 H3 o o'
  have H4 := snoc H3 R3
  have R4 : Tru n d b i j (Gc0_12m4_1m4.getD 4 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 3 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_4_3 H4 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_4_1 H4 o o'
    · exact gs e [i, i + 1, i + 2, i + 3, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_4_2 H4 o o'
    · exact gs e [i, i + 1, i + 2, i + 3, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_4_0 H4 o o'
  have H5 := snoc H4 R4
  have R5 : Tru n d b i j (Gc0_12m4_1m4.getD 5 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 3 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_5_3 H5 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_5_1 H5 o o'
    · exact gs e [i, i + 1, i + 2, i + 3, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_5_2 H5 o o'
    · exact gs e [i, i + 1, i + 2, i + 3, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_5_0 H5 o o'
  have H6 := snoc H5 R5
  have R6 : Tru n d b i j (Gc0_12m4_1m4.getD 6 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 3 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_6_3 H6 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_6_1 H6 o o'
    · exact gs e [i, i + 1, i + 2, i + 3, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_6_2 H6 o o'
    · exact gs e [i, i + 1, i + 2, i + 3, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_6_0 H6 o o'
  have H7 := snoc H6 R6
  exact gf e [i, i + 1, i + 2, i + 3, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_12m4_1m4_f1 H7 rfl


lemma Vv_s : ∀ g < 3, ∀ s : Bool, (s = true ↔ Vv (4 * g + 0 + (if s = true then 1 else 0)) = 1) ∧
    (s = false ↔ Vv (4 * g + 2 + (if s = true then 1 else 0)) = 1) := by decide +kernel
theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  · exact c0_0_1m4 e ha hb hd
  · omega
  · omega
  · exact c0_1_1m4 e ha hb hd
  · exact c0_1m4_0 e ha hb hd
  · exact c0_1m4_1 e ha hb hd
  · exact c0_12m4_1m4 e ha hb hd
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

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1.sol
