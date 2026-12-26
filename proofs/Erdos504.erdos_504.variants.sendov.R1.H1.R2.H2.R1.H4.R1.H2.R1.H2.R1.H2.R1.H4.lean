import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# A late family (i, j+1) with a late family (i+1, j) is not possible

The proof is uniform in `n`.
1. A direction `d x y` is read as the order of `x` and `y` at each tick (`Zo`).  Only a few cells are used; the ranges between
   them are contracted to one slot (`Lay`, `ps`).
2. Chain rules: the order of the point with third cell `k` and a second point passes from `k` to each later cell of one gap
   (`Tru`, `Tru.of_step`).  Each step has four layouts, and a propagation certificate excludes a first break.
3. The cells before `i`, between `i+1` and `j`, and after `j+1` give 27 cases.  Eight cases have `n < 10`.  In each of the
   other 19 cases the chain rules and one more certificate give a contradiction.  The kernel checks each certificate alone.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1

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


/-! ## Bit operations -/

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

/-! ## Finite configurations -/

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

/-! ## Codes of points -/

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

/-! ## Rules with symbolic cells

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

/-! ## Contraction -/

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

/-! ## From the points to a finite configuration -/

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

/-! ## Meaning of the rules -/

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

/-! ## All layouts -/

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


def Gc0_0_1m4 : List ℕ := [167137898451201]

lemma c0_0_1m4_0_3 : Ce 6 0 0 2 280740537250320 Gc0_0_1m4 0 5 :=
  ⟨21, 0x521852003211020331015304421542013201521502025201210031004304420032005310510143104101, 0, 0xc3083040, 0x0, (.X 106 0x2c000d2c12433c12ce00100e0000d03810103810112804472810c224100e14038414100e40038c40144c2410cf1413881014123813d14013c614138a2412ca24138d24100d24100e28000828000b28001124000a24000d2c000d24000e30000d24200d30000c24000c4000104800034400113000113c00053c00084400074400114000114c00114800113c00054c20051000113000034000114000103c000810000b28001148000c48001048000a48000a24000e2000020c000e34000e00000d00000344000e30000d30000340000040001140000c40001150000e2c000d2c00114c000614000e28000828000728000b28000e48000848000c48001048000a4800033c00063c00113c00103c00053c000304000004000504000f04000224000e24000d24000024000c24000b24000a240008100007100006100005100 9 15 19 (.L 24 0xe40000e14040f38114f38140e3c13831410031401410c10050400cf04114f04100e3c000f0403803c10403c10003c000b3c100e3c00003c000b3c03893c10093c12c93c100f240 16 14) (.L 11 0x848021148100844001148020a44148a44101128028944101124044f24100f240 18 8)), by decide +kernel⟩

lemma c0_0_1m4_0_1 : Ce 7 32 0 2 280809256727056 Gc0_0_1m4 0 5 :=
  ⟨21, 0x620042015215020362184304320031006201421521003201020232113101530442005310510143104101, 0, 0xc3083040, 0x0, (.X 111 0x248001204008048104048100048048b00120b00114308100b0000062c10462c10062c02c91814cc2014494c100b1002ca10148a10101348101120044e2011872c14c644100644100e20038a20110f14120f14100f20020e3c144f38120d38100b20000a20000c20001330001348001330201324000b2400062400061c000644000544000a44001124001444000510001138000f38000450200e10000a38000a10001320000b20000c20000a2000081c000544000a4400113c001124001444001138000d2000060400111c00091c00131800050c001330000b2800064400054400144400030800053c00113c001300000600000b00000200001324000624000b24001348000b48000a48000248001140000d38000a38000f38000510000a10000f10000e10000b20000d20000c20000a2000061c000b1c000a1c00091c00081c0006040005040000040004040 0 5 16 (.L 30 0x1124024b44100b24000b44000b1004402c11002c12d20010004800121002c1101001101481101004040105041005040011000040141445001105001005000012141105481005480482141005080080141480141105001005000 9 17) (.X 6 0x1510014404c1013000011000445001005000 8 0 16 (.L 11 0x111c01ca44100a4400111c02884411c84410112004532010132004c0201000200 7 17) (.L 3 0x5200140201000200 8 5))), by decide +kernel⟩

lemma c0_0_1m4_0_2 : Ce 7 16 0 2 280809256727056 Gc0_0_1m4 0 6 :=
  ⟨25, 0x4215530962156218020263094201321152013201430432005200210031004200530431016304020362016310610153105101, 0, 0xc3083040, 0x0, (.X 177 0x48138104048120e4c118e4c114e4c100e4c03944c12144c12005c150e1412ce14128e1410012014012011844c10c44c11821010c210150818104040104838150e20128e20101314010f1414cf14148f14140f1412053c11853c10831812060c10c63010053c01513c15135c14cd3812c930120e24100e50001414038a50130a50114a50124a5014ca34130d28100c18000c14000824000c24000524000e34000d30000930200d24000d2c000c2c000b2400045000144800144400145800142c001440000e14000814000c14001114000614000b14000524000e28000828001328001428000c28000528000a2400081c00011c00071800071400070c00083c00013c00063c00053c000d2c000d2800074400113c001114000b24000a24000e34001700001710000010000e2000174c000d4c00044c000e0400000400080400175000045000135000151c00001c00041c00081c00011c000048000448000748000d30000830000130001844001444000744000e18000818000118000718000c18001118000458001458000e2c000d2c00082c00142c000c2c00112c00062c001740000040000440000740001640001514000e14000814000714000614000e28000d28000828001328001428000c2800043c00083c00133c00013c00073c00123c00113c00063c00103c000e24000d24000824000c24000b24000a2400000c00080c00010c00070c00060c00050c0004080003080 15 7 6 (.X 41 0x105810050c02051c11851c11071414871414071410c71410072c00071405111c12d11c11511c101010121410159410148450140450101430001424030b50124b50100744010f1c148f1c144f1c140f1c10473c10145800142c00045000044000164000044800043c00133c00121020124020123c00103c00073c0 18 20 12 (.X 21 0x1831014161411c52c11c55010040c00161400c510150414158414100414000b1401141412d41410141401475012d41c12941c10141c01d2501152501014480 5 6 13 (.X 88 0x52801472810072802891c12891411c52410072400052401cf24114f2414c41414c40c14c41811881011481010c81015c42011442010042001162011145c114f4c10133c000f2404c83c12483c10175005d05010085800083c00144005d02015902013d02015084012413c10013c03d00414c80c10080c05c00c12000c10000c00c60010002000072013c72012881c12481c12411c124c04100858020658100c0c03010c10013001c60413060413c60410c60410081c02101c10011800084000014000074000501815901812064010464011c64010001800064000161814161810001800065800064000c6101004181584181404181004180105181585181206141306141006140 5 19 20 (.L 3 0x132802854c1013140 10 19) (.L 19 0x83003172010172000173002035c13035c15d33010170c05d30c10c64c10133003034c10133000131800130c03054c11854c10c54c1013140 12 8)) (.L 37 0x1014014c4010101403144011544010144004005010004000005000002c05080012c80010002000085000082c00072015072012c720100c4004013010081c000130020c1c150c1c12cc1c10473015073012c73014073010073002061c13061c10071801c51811c530100c140006140 5 16)) (.L 30 0xb1402d414100b1405111412d11410111401544415064412c644101118050b18144b1811462c10062c04541812d418101418050518100614001414000524051214125214101214014e48100e48039448125448100e480014480 5 11)) (.L 10 0x111401474410074404551c10151c01c55410154400151400071400073c0 5 17)), by decide +kernel⟩

lemma c0_0_1m4_0_0 : Ce 8 80 0 2 280877976203792 Gc0_0_1m4 0 6 :=
  ⟨31, 0x4310721852014200621572003100730902023200430452005304210073040203620143205309420142155320720132116304310132016310610153105101, 0, 0xc3083040, 0x0, (.X 197 0x3834013175010145c05165c13185015d85017807015007010407014807010c238118238144838118f10100148101e50158714114a68101458000f5800164000161805155813d55814155811955810155805985414c60c10831810017813853c12053c118f14138858110858100a1401472813841412841412041416915415915413d45414145411945413155015d550100e44000844001a58001644000e20000f20000858000844000e70000d70000970001a70000e10000c10000b38200b20200b70200b10000a10000810000714000510000f44000f40000f18000f14000f10001318000f6400155000153c001b4c201b6420156c001540001518001544000e58000858001a5800164400161c001610001460000c6000185800185c000d1000091000061000143c00061400153c001560001544000f44000f40000f1c000f18000f10000f64000710000f14000714001550001e5000143c001434000e08001530001e00001e04000004001e24000d24000124001560001460000c60000e20000e68000268000a68001858000858001a5800014c00094c001448000d48000148000948000f74000e70000d70000c70000070000970001a7000020c00010c00090c00156c00146c001544000e44000844001a44001644001540001440000f40000340001140000f6400155c000c5c00185c00165c000f1c000a1c00161c00111c001518001418000f18000d18000118000918001318001218000318001118001018000e14000f14000814000714000614000e10000d10000c10000b10000a100009100008100007100006100005100 22 15 35 (.X 19 0x1140045640101640040f5813c45811445810151405561415881410081405883c114f20100f2000161400161002163c114f58110f58100f580 16 14 32 (.L 45 0x614015a18101a18001a14019568115568101568000268069108101568068e54101538000244000e18008644139118169118101538038654114654101518000614055618139618169618115618101118008e44168e44118e44101618055638145638168e58118e58100e58058f38118f38100e3c000e1803d038159038145038119038100e400 5 6) (.X 54 0xc624110624100d2400094c00090c000934300918031c2414dc2410dc24119c24110634100d18019c34100d30035430131c50101470000d70000970051270135270125270171e24131c0c101e7002417817017810130c07014c10c14c10014c04c60410c604101e04000170001270001c0c00017830011800467014c67014867010c670105c18101c18071a18101a18001c18068e18170e18100e18019038100e400 9 12 12 (.L 7 0xd10034c10100d30000c10034930110930100c240 4 13) (.L 7 0x130c04cc0c100c4c000c0c04c93010c930100c240 3 19))) (.L 7 0x111c044f1c100f44000f1c04563c11d63c100f580 7 17)), by decide +kernel⟩

lemma c0_0_1m4_f0 : Ce 6 16 0 2 280740537250320 Gc0_0_1m4 1 0 :=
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
def Gc1m4_0_1 : List ℕ := [92405466518032]

lemma c1m4_0_1_0_3 : Ce 7 0 2 4 281436306297906 Gc1m4_0_1 0 1 :=
  ⟨17, 0x54205320652454316435153005306421542104220524532115311529143805290438, 0, 0x3c308f040, 0x0, (.L 69 0x40c00c21010021000023c03ce0813c23810020c01010810c108100238008b38100b3800010803812c108b04100b0400010802ca04108a04100128004e28100e2802c03812803810003803810012c004108b28110304100210008510108d1410402810802812870010001c000e28000b2800023c00072800002c000004000008000b08000b28300b3c00103c00023c000138001038000f3800011000051000053400023400001c00091c000d30000028000b2800022800072800092000052000071800010c00050c00020c00040c0 3 4), by decide +kernel⟩

lemma c1m4_0_1_0_1 : Ce 8 2 3 5 281440602318147 Gc1m4_0_1 0 1 :=
  ⟨20, 0x26407639163465307634643004312641263916411640064064310532754565411639154806390548, 0, 0x483092040, 0x0, (.X 85 0x4492c10092c02c32414490c138d2c138d0c12c33410033400c93410090c00093400c124134124100904024804100804004f2010083c02063c10063c03c11812060411803c12003c100604018404100110000f0001800411000413c10010c94410494410c22412c22410402410832c13432c13410c10402014472c100900000920000610000620000e44000128001324301320301338001218000908000920000620000e40000e44000944000744000e0c00020c000e3400093400033400103c000c28300730000304000d04000f04000e2c00072c00032c000d2c000c2c0003280001280009000006000008000001000007100006100005100001100000100 3 17 6 (.L 7 0x12802910410110400112800434412834410110c0 10 1) (.L 7 0xe2c03912c100e4400112c03834412c34410110c0 11 14)), by decide +kernel⟩

lemma c1m4_0_1_0_2 : Ce 8 1 3 5 281440602318147 Gc1m4_0_1 0 2 :=
  ⟨17, 0x75450634653076346430654165317531064064312641264005322639254816391548, 0, 0x483092040, 0x0, (.X 55 0x30d04114034100d00014004134100100110004010114810100218018008100600000118118304100400000420000510000520000500000424000230000520300530000a24000118000b28000e3000072800071800021400072c00102c000134000e3400010c00020c00070c000f10000130000230000530000e30000d30000728000b28000424000a240005200004200001180007180003180001000002000005000004000 0 5 18 (.L 15 0x31800c21810021800020c00023000c1081301081181081001080085041001140044141005100100141005000 6 3) (.L 17 0x31800c21810021800020c00023000c108130108118108100108008504100114004d141005340040141080141340141005000 6 3)), by decide +kernel⟩

lemma c1m4_0_1_0_0 : Ce 9 5 4 6 281444898338388 Gc1m4_0_1 0 2 :=
  ⟨19, 0x8749375027518655765137517640374987440642754175400750274427502749265817491658, 0, 0x543095040, 0x0, (.X 80 0x1ca0c12091c10091c000a1801ca2411892810c214100928028124100904024e04124028118028114028110028100028000e0402810013800412400410c21010441411482c104010120b0c124e20100e24001004000918000010000610000320000d40300d2000082c00111830111030111c00091c000714000710000e20000e00000340000e24000024001224000c1c00031c00111c000e04000304000004001004000e3c000e20000320000d2000032c000d2c00012c00082c000c28000328000728000128000b280000180009180003080000140009140007140008140002140000100007100006100002100005100 5 1 32 (.L 7 0x31400d01410031400101400c1141401141001140 5 3) (.X 23 0x920020b2412862411062410092c02c52410091800091000091400ca14124a1412ca1410cb14128b14100314000914000b14000a1400c11412411412c1141281141001140 4 5 15 (.L 11 0xa10028910100910024110100110000a1000431012831010031000c5101005100 4 10) (.L 16 0x81001032010032000031002070c11070c10031c00072000c51c12051c12091010071400091001c4141245101005100 4 8))), by decide +kernel⟩

lemma c1m4_0_1_f0 : Ce 7 1 2 4 281436306297906 Gc1m4_0_1 1 0 :=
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
def Gc1_12m4_1m4 : List ℕ := [129767388074512, 167155077272081, 129754502078720, 134204071346178]

lemma c1_12m4_1m4_0_3 : Ce 9 128 1 5 280956425495841 Gc1_12m4_1m4 0 4 :=
  ⟨10, 0x4620461436194619752565214621452836213528, 0, 0x203088040, 0x0, (.L 38 0x61001091810091800091001832411032410090c02480c10080c02000c10000c00c70010001c00011c10c92012431810c22410020c00c00812020010031c10000c00010c11c10c10022400022000092000020000080000060c00031c0000040003040007040006100003043003100005100 4 6), by decide +kernel⟩

lemma c1_12m4_1m4_0_1 : Ce 10 272 1 6 281029708379681 Gc1_12m4_1m4 0 4 :=
  ⟨11, 0x37195628471446255721862576214721462837213628, 0, 0x203088040, 0x0, (.X 43 0x1c32410081002422011022010032400021002420c11c30812030811030810030800032000800c12000c10831c12431c10031c10030000010c100a0c100a0000c12810012810c22412022410070c00022400030400022000092000032800012800020000090000010000080000071000031000021000060c3006043006100005100 3 7 22 (.L 14 0x80000072010072002021c10070800070000891c12091c10091c10072400831c12431c10070000070c0 0 8) (.L 13 0x80000072010072000070002021c10021c10070800841c12041c10071000031c11031c10070c0 0 8)), by decide +kernel⟩

lemma c1_12m4_1m4_0_2 : Ce 10 264 1 6 281029708379681 Gc1_12m4_1m4 0 5 :=
  ⟨10, 0x5714572047195719762186255721562847214628, 0, 0x203088040, 0x0, (.L 36 0x52001462010062000052001832011432010080c02090c10090c02400c10000c00070c10001c00011c12031810c22010020c02420010c00810000c00010c10010c00090000061400000400070400090800000800092000022000070c00060c00030430050c00010c0005100 8 5), by decide +kernel⟩

lemma c1_12m4_1m4_0_0 : Ce 11 552 1 7 281102991263521 Gc1_12m4_1m4 0 5 :=
  ⟨12, 0x682148195725872197255814671057105821572848214728, 0, 0x203088040, 0x0, (.X 48 0x1841410041400041420040001030010001400031410030000ca00124a0010002800012810031400c41412441410032811032410062002041810042001032010031000c21010030800c00810030000010c100304000610000600000100000400000328000128000320000420000b0c300b04300b20000324000a2400082400081c0006140004140000140004080000080 9 3 24 (.L 13 0x6240180241006240000240184241004241004240188241108241008240003241203241003240 9 6) (.L 14 0x6240180241006240184241004240000240185241105241005241009140103241143241000240003240 9 6)), by decide +kernel⟩

lemma c1_12m4_1m4_1_3 : Ce 9 8 1 5 280956425495841 Gc1_12m4_1m4 1 8 :=
  ⟨21, 0x61936147210621005280614062005128511751146196511751065104510521035108614852576147525, 0, 0x243089040, 0x0, (.L 92 0x1224024b4812c148101224004048124048100100001200004300148300100b04000b4800030000432c14832c100b0c100b0c00030002cc0c100c0c100c0c00d430101430030d5010402c101434030d0c15033410033403450c100b3010c22c10031400d01410cd3013020014880c12010c14810c10cd40130d0810c23410080c00143000081c001034000c34000534000234000718000e34000848001138000418200510000534000e34000718000804000b3000084800014800080c00140c00010c00120c00114c001014000314000b00000100000c00001200001138000b08000c08000308000008001034000c34000534000f34000e34000234000b30200b24000024000a2400081c00011c0007180005100 9 18), by decide +kernel⟩

lemma c1_12m4_1m4_1_1 : Ce 10 264 1 5 281025144972577 Gc1_12m4_1m4 1 8 :=
  ⟨20, 0x6206210361405285210351005120614951175114619061965114510751065108614852576147525, 0, 0x243089040, 0x0, (.X 74 0x28220100d1400050003421412821410021410021400022002820c114308120308100d0c000308034f0c108f0c10033c00c23c11c80c128320108320100d1400c23411423410402810c228114228108314120314128b3410c114120114100314000520000510000610000d28000d3c000e18200f38000d08000d2c00001c000d4c00124c000d3c00033c001244000f40000d2c000a2c000d08000a08000308000f08000304000314000114000320000120000520000f38000a00000200000100000d30000a2c200a1c00031c00091c00081c00001c0006100001100005100 2 10 7 (.L 23 0x51c01ca1411412810051c01431c10031c01c00c11c300100300000a0c100a0c000a04000a1400c828104828114828100a2000c228114228120228100228100a04000a080 7 5) (.L 18 0x51c01ca1411412810051c01c01411430011c300100a04000300004328100a0c100a0c000a1400cd28114d28100d28034228100a080 7 5)), by decide +kernel⟩

lemma c1_12m4_1m4_1_2 : Ce 10 136 1 5 281025144972577 Gc1_12m4_1m4 1 9 :=
  ⟨21, 0x751176149650951186198511852896190619062036146210651146190512052852109614952586148525, 0, 0x243089040, 0x0, (.X 102 0x20f4c140f4c14c13c12110413d104141104140f4c100144044204100108000f4c008f04140f0414c13c100838020138104f3812124c12120414c148100148004f48140f4810010800430810013c000f48000f38008f0c10433c14833c13833c10033c03d10c10034400cc4410113004423010023003c20c14020c13030814460c10031800030801840c10840c14834c10c23c10031000c610104f4014cf4010403c14c03c14830410014c10c24410c21814460810060800113000061000030400111800062c00012000112000113c00083c00034c00014c00084c000308001108000608000f0800144420143c200850000348000148000848000f48001348001140000840000f40000240000100000f00000338000138000634000330000b24000a2400081c0003100006100002100005100 16 8 33 (.L 13 0x103803834010034000103800c14013814010d2401001400012400048401488401388401008400 14 16) (.L 8 0x134004d24010134000124004c8401488401012400008400 16 19)), by decide +kernel⟩

lemma c1_12m4_1m4_1_0 : Ce 11 648 1 5 281093864449313 Gc1_12m4_1m4 1 9 :=
  ⟨21, 0x761485287511461905280620361462100614a51185110512521095118619651106199614952586148525, 0, 0x243089040, 0x0, (.X 74 0x14404104018150c1811c21010021002820c11c20c11820c11030810032400030802480c10880c10402815002810c22810032000c92010015014c15010c22410c21c150f3011cb24100f50000f24000920000908000a08000a1c00091c000a1400051800092c00072c000004000150000f3000010c00140c00014c00144c00034c000028000f24000c2400122820121c20122c201214001114000114000a14000320000920001020000a1c000f34000e34000018000c18000a1800051800092c00072c000308000a080009080008080007080006080001100003100005100 7 3 6 (.L 3 0x91c02431c10031c0 7 9) (.X 22 0x18a50100114001428014a04118a04150128101314014a4c15014c12814c104a4c10012800132800432814c32810032802870c10031c00c41c10071001031c10031c0 6 10 19 (.L 14 0x11800531810131804c31810011800031800541810d41814d418101418004a18150a18100318000a180 6 1) (.L 13 0x131804c31810031800131800c11814c11810011800451814c51810051800ca18114a18100a180 6 19))), by decide +kernel⟩

lemma c1_12m4_1m4_2_3 : Ce 9 128 1 5 280956425495841 Gc1_12m4_1m4 2 4 :=
  ⟨15, 0x52875254621761465214614651045113511451035103614461936195210, 0, 0x182006040, 0x0, (.X 81 0x50c00040c014a0c110a0c100a0c02800c100a0c00c428100a10010928100a2402452812801410011c01ca04118128100128028004118814100a1401ca30114c2812801011c230114c08114008100c08000c14000008008030114030104c00108c00100c00000130118130128c0410c414100a1c014a0811c22811052410081400091400091000051000001400041420001000000c000814000c00000c04000004000c08000008000c28000028000128000228000038000a34000c1c00011c00021c00082c000814000014000a14000914000010000a1000091000051000081800011800021800071800000c00050c00040c0 6 5 11 (.L 17 0x218008a18118728100a1c028c1c100718000718300c1c00021801c630108c18100c18000a180305181085181285181005180 6 2) (.L 17 0xa1c00061c20041801c628110a18100a1802831810060c00c41810041801091810091800060c02451811051810c5181005180 7 10)), by decide +kernel⟩

lemma c1_12m4_1m4_2_1 : Ce 10 272 1 6 281029708379681 Gc1_12m4_1m4 2 4 :=
  ⟨16, 0x3611862536254714062837214628572137145628762147213610471937196210, 1, 0x182006040208188109, 0x5400, (.X 115 0x24b14118b1411c50413c11410011401c00411400410c00412431c10440012840010ca0411c810100810100a0c000a0000c228100228100228028408100b0800022000021400021002c008120008114008110008100b0800020c00020002c40810c40810040810400c10800c11400c11000c100b1000071000040001440412c11013c11011c11010011012c52011c52010052010071400401c12001c11401c11001c108428104a1010012c00402c12402c11802c10090c000c0c000110000a10000810000d1400051000090000070000060000030000012800022800013c00023c000b24000930000b20000220000134000f3400091c000b18000918000114000b14000214000914000828300810300814000e14000d14000614000110000b10000210000a1000081000051000090c000c0c00070c00050c000100000b00000200000a000009000008000007000006000005000004000003000 0 9 2 (.X 27 0x34118100118000f1800061400441810841813c418114418100f2400091400061000842413c42411c42411442411891010021800091001890811022410022400091000802411c0241140241100241009000 9 15 11 (.L 29 0xd18018534100d14034f14118f14100f1403c71410013c03c70410431c10071401c31411c50c100f1c00010c00050c01c33c104f0c114f0c100f0c00cc3c100f30000f1c000f1803093c11c93c11893c10c93c100f240 6 13) (.L 15 0xf1401423c10023c00843c100f1400863c11463c11063c100f18000f1000893c11893c11493c11093c100f240 5 15)) (.L 17 0x218008b18100b1800021802c81810881810081800000041892c100910010a24100a2402c024128024110024100a240009000 6 2)), by decide +kernel⟩

lemma c1_12m4_1m4_2_2 : Ce 10 264 1 6 281029708379681 Gc1_12m4_1m4 2 5 :=
  ⟨12, 0x721107198625372157213628062856287621571947196210, 1, 0x182006040207108206, 0x5300, (.X 27 0x18b2010070800020000801c12070010870010070000011c10031c100400000b2000081c000b18000704000b2800070800072030070c00090c0008000007000006000001000005000004000002000003000 6 8 10 (.L 9 0x2000004081004080004000087101007101007100000004008180 0 2) (.L 3 0x6000008181008180 0 6)), by decide +kernel⟩

lemma c1_12m4_1m4_2_0 : Ce 11 552 1 7 281102991263521 Gc1_12m4_1m4 2 5 :=
  ⟨12, 0x821108193728072838216821972587216728581948197210, 1, 0x1820060402060c81c9, 0x6300, (.X 24 0x1c10010040410011000070001000411c100124b1c10000c000b1c000b24000704000218000b2800070000090000010000020000080000011000061c30061000051000001000000c0 3 0 26 (.L 8 0x90000072410072400000051820c10020c00800c10000c0 0 9) (.L 3 0x10c00400c10000c0 3 1)), by decide +kernel⟩

lemma c1_12m4_1m4_f0 : Ce 9 128 1 5 280956425495841 Gc1_12m4_1m4 3 0 :=
  ⟨30, 0x751145103510852575256521052836140620852885114621051206147510461436215210651165104619861462100513851006216211061936197614, 2, 0x24868901918930604c, 0x87014302, (.X 225 0x111004571010171001035c10170c05cc0c101c60061270160d70101c48071b4810186c001b48060d6c148d6c100d70000d6c000c0c070c3416cc3410cd30100d30000c48034130148130100c0400000052c600169834131834145834108028154a0010030410070001cf0014532c108b4c104b4c10020c14d16811892c10892c10092c104b6410040c15ce2810061013184814584813115414d15415d15415d638100c24031824145b70161b7012421812860811061411480015c758168c6c144c6c160c6c11ca3c118124108124100124104d4813875413075412875414551c100d18001c18000a18001818001b1800081800121800061400060000061000040000040c000308000300000604000204000100000c4c001308000d0c000d04000d48001204000d44001a44000c44001500000d18000918000e00000a0800134400116000115c00116400114800116c000c18000b64000b1800123430184800181800115400151c001218000610000608000604000614000304000a00000d68000e70000d30001a30001c30000f14200f28000e28001c28001a4c000c4c000b4c000d44001a44001c44000c44000b44001344001d4c200b74000d60001a60001c60000c60001160001a6c001c6c001b70200c6c00116c00186c001a5c000c5c00135c00115c000b24001824000e58000c64000b64001164001864001764000d20000c20000e54000c54000a54001154001754000d48000c48001148001848000f1c000e1c000c1c000a1c00111c00171c00161c00151c000818001418000814000614000d0c00040c000b08000a08000908000808000608000408000308000d04000b04001304000904001204000304000204001140000f00000e00000d00000c00000b00000a000009000008000007000006000005000004000003000002000001000 0 23 35 (.L 89 0x1218049b18101b1800121806d11814911810116c06cd44118d44101148035c44149c44119c44101c4407064416da18101c1806981817181814581816d818101a6c06cd68118d68100d68000d44068634144634160d18148d18100d18034c18168c18144c18160c18148c18101a18000c18001818069118131118161118134844100d20018830134c20144c20100c20031120101120045320101a1800111802064c16931814531810131801884c10132004da20130034101a2000000442004c11804c13404412004411804416510010130000110004d500145500100d00020030118030134c0014cc00144c00164c00154c00100c0000150003170014d7001457001657001557001017000 6 18) (.X 13 0x69720145720145728145738100e5c000a5c03805c12805c12005c10805c1457001657001017000 7 23 18 (.L 32 0x100005900101900000004501a2006932010010000110414530410132000130402024c10424c10130804d108108b44104b4414d120100b4400110800110402c04412004410804410404410110004550010150005570010170000075c10171c0 0 1) (.L 57 0x1900000004501a2006932010132004d52010085402055410151401445410151005511010111001024410132002024c14530810130800110801025414d508145508101508055708101708008a5c12805c101108008a44100a08045528109528100a5400150800170002805412005411405411005410805415d500101500065100155100128e54100e54100e54055138100e44000a4400110003874412874410074410111c04571c10171c0 0 25))), by decide +kernel⟩

lemma c1_12m4_1m4_3_3 : Ce 10 256 1 6 268935080474145 Gc1_12m4_1m4 3 5 :=
  ⟨30, 0x962807207210861196115719061337149714961087148610572176215714962576108625361006286210071437210721071976117211561046100612, 1, 0x6020180402553894cc, 0x9801, (.X 136 0x44001104000244104244101108045008101008008f4011174c11055c15c06415406411190014400414010810010810890010170000005400004c05d60015560014d60010005805cf58100f58144c0010103c000f0004013c10013c100f0000023c10423c110314104c40108c4014503012ce30104e30108e30159354100b00000b3800012c13812c164038104038108038158d4c10173c00175800175400174400170400174c00171800050c00171400003800003000000800002400060c00171000070c00174400004400001000043000022400040c001718001774000b00001900001c00001714000614001750000f58001c6c00166c00175400165400111c301044000044000b38001938000038001a64201a10001910001810000510001634001004000b04000f04000004000e0400174c000b4c00164c00154c00044c000d4c001250200d48001348001030000b30000030001130000e30000430000130001008000f08000008000e08000d08000108000c08000b04200b08200b24000024000a2400022400002000070c00060c00050c00040c0 12 19 13 (.L 15 0x110404570410174400170404405c10405c10170000195c10176405d564101954064e541015380000004013300 1 17) (.L 10 0x1001130010004c000b4c100b4c00044c02cc4c100c4c110c4c1013300 4 0)), by decide +kernel⟩

lemma c1_12m4_1m4_3_1 : Ce 11 544 1 7 269008363357985 Gc1_12m4_1m4 3 5 :=
  ⟨38, 0x68190814072597110821072858190819a81468214821a7115821481987113821821138190713a710381408208210371067289725872172104728a72567105814981497108710571047100712, 2, 0x6c201b04021c3486c925d20914c, 0x6400a901, (.X 256 0x4c268174268101a1406861411585c17a26816c12815dd14169f6011587c16977c100e2005813816c138164138120138194e04168e0816801811556011555015d374115460101a1806821816157815d57818957817d578115e5413803017012415812416c124120124194a38130a38168a38120a3810001807820014c200118200174200114200100e0003810013410010810017000413000415800416c00416400415da0010806815173017080015880016c800164800168020124020104020102528038b94100b94128b94104b94118314125558100118170c20158c2016cc20164c20155788170b30158b3016cb30164b3010174c00136400130800137400131400130400214c001348000550001a08001a28000e0000215400151400050c00044820040c000e68001e6800226800173000170000176800165000166c001864001664000b58000b6c000b64001c00000c00000b00001600001b00000064000008000020000068000040001e5400165400155000070c000d04000604000204000e04001a28000a24000a0400103c00185c00226820178800179400257000187c00177c000e30001730001c30000e2c00252c001c58301c6c301c64301c2c000c2c001878001778001f78000c58000b58001e84000c6c000b6c00166c000e00000d00002400001c00000c00000b00001600001b00000e68001868001768002268001f6800006800004000234c00214c001864001f64000c64000b64001664000064000e08001e08000008001a08000608001854001754002254001f54001e54001654002154000e1c200e08200e04200e28000c28000b28002028001b28001a28001774001e74001374000274000e14001814001714001f14001e14001314000614001914000214001514001d14000d24000024001524000a24000510000e20001c20000c20001620001b20000020001a20001920000a2000092000185000175000165000155000055000134800113c00103c000e04000d04000c04000b04000004000604000204000a0400050400090400080400070c00060c00050c00040c0 22 14 7 (.X 17 0x6190017d900100064000264101908008164108e64101904065604165608100e64001608001604065638108e58104e58100e580 5 14 33 (.L 35 0x190400536410136400130406404c10404c10004c001a4c101a4c04dd68101a7406887414c568174568101d2000000040056410456410191403011410011416411414c50410050404c500130014164014104014100014001a14030e14100e14168e14164e14100e140 1 25) (.L 40 0x550050c14100c14000000501d20021a74101a74075e68101e68068078179868168074120074101868068060100550014050161f68179f68101f6806807c16170017d700179700151700101800001700001f00001e0000005006050015c50017c500178500174500150500100014030e14100e14100e140 20 5)) (.X 20 0x2415810160402416c159b04101b28001b04028e6c104e6c12886c12486c10486c101b2002485810485816d620100e6c00162006d638120e58100e580 1 9 6 (.L 14 0x2524095c24101c24024d70100d70000004401b2406ca24102524000a240941241281241025040009040 9 37) (.L 18 0xd00036500102500095c00100d94000d00001c00095c34101c34100d70100d70000004401b2406d62410162405812416c1241009040 0 13))), by decide +kernel⟩

lemma c1_12m4_1m4_3_2 : Ce 11 528 1 7 269008363357985 Gc1_12m4_1m4 3 6 :=
  ⟨30, 0x3710a71082103814971168190820081468218721a814a71187109710a7280713721007286814a7259725382108199814871108218211671057100712, 1, 0x6c201b040253289189, 0xa901, (.X 131 0x54001504000254104254100254055408100250008b50114e1810c52411520013804814c048114738115318121424114e4c11431c11870c100b5005002c100b0002c10015400411840c12141415000813820011820014c200100108100b0000022c10422c104a24118e10148028104028101454100238000e04000610000738000e18000e14000e54000e4c000e1000005000005400002400070c00060c00040c000a0000004800022c000200000204000b04001c3800107020114000052400054800170000050000080c00004800050c001b5c001108001d08201d04201d34001c3800073800022c000818001118000718000218000e18001b68001948201914000814000714001814000614001700000200000a00001600000850000250000550000050000054001520301454000824000a2400052400002400142400024c000e4c00064c00054c000a48000548000048001140000640000e3c000710000e10000610000d30000204000b04000604000a0400000400090400080c00070c00060c00050c00040c0 9 6 15 (.L 15 0x1504054e04100e54000e04054038104038100e00001238100e48039348101348048a4c100a4c0000004006240 1 21) (.L 22 0x50001460010081400050002091410091410082400090c01491812062411462410c6241006000006240001181241181006140006040149181009181049181006240 0 5)), by decide +kernel⟩

lemma c1_12m4_1m4_3_0 : Ce 12 1104 1 8 269081646241825 Gc1_12m4_1m4 3 6 :=
  ⟨35, 0x7919b828b91959217921092069214810b8103921b82538107828b8115828a825a811921039148210082898119821b9140813921109210919a8107810a9149810681058100812, 2, 0x78201e04024b60911321e5887d4, 0xba017500, (.X 220 0x2c254155708189b14134710188f04134a10188f6c13570415570411cd5417c05016405017005018801413472c15096417c00413000417800414c00417000413482812820011c20010001000031010150800985416580015406010806010015013dc7c101c7c15d23410123410523413492010223c06cc8813cc88100c88114c88104c8813de70101e70165360134f5c154f5c148f5c13cc78100c7815d54813d548101548105548134b1010050c10021413491c100108134a2c164c4c100d28000c28000b28000a70000a08000a04000a10000a1c000a20000a68000c00001300000200000014000060001754000f5400150800150400151c00154800092000091c00066820060c00040c001500000d54000d4c001254200d48000d00001f64001924001f70001970001e70001b1400021400050c001604000204000504001708001704001f00000c00001e00001900001300001c00001200000200000060001d00000d88002230002278001e7c301e64301e70300c78000d5c000d2c001f64000c64000c6c000d3c001f3c000c3c001e3c00176c20170820171420170420173c001b3c001174000d54001754000f54000f50002128000c28000b28000d4c000c4c00194c000d24001924001424001f70001e70001970000f70000d48001748000f48001548001708000b08001508002000001f00000c00001e00001900001d00001500001400001300001c00000200000c14001614001b14000214000014000a68001960001560001360000260000060000d04000c04001704001604000b04000f04001504001404001304001204000204000004000504001140000f38000d10000b10000a10000610000110000d20000920000d1c000c1c000b1c000a1c00091c00021c00041c00081c00060c00050c00040c0 20 31 19 (.L 17 0x160405a20410220400161400458815a214102214089e14101e14002258001604015678189e58105e58101e58000000401f500 1 22) (.X 7 0x7d950171950101950001470065f50171f50101f500 7 0 36 (.X 19 0xc28104c28130128100128100c28000a04030028104028128404100110004010128730100a00000010000c1c02870011070013001c10001c0 1 28 12 (.L 10 0x1f3c03d47c100f5007c15013c150101f0400140407dc04151c04101c040 15 31) (.L 9 0x200009c00101c00000a70100a70001c08028170108170101c040 0 2)) (.L 21 0x110004d10100d10000110035310105310101310000004504034134b04100b60000b0406152c10552c100b5402c754100d0000151c03470015401c10001c0 4 1))), by decide +kernel⟩

lemma c1_12m4_1m4_f1 : Ce 10 272 1 6 268935080474145 Gc1_12m4_1m4 4 0 :=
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

def Gc1m4_1m34_0 : List ℕ := [129767388074512, 92405466518032, 129788861772561, 200136132206848, 200124001341952]

lemma c1m4_1m34_0_0_3 : Ce 8 1 2 6 281472092108338 Gc1m4_1m34_0 0 5 :=
  ⟨15, 0x173047297621572976317320472406220730573057245731563847314638, 0, 0x2c308b040, 0x0, (.L 54 0xa14028b14100b1402c31410031400c414100a1401432811432c10031001000c100300000d0c10033410c214100d0000013410020c00c008110200100b2802cc2810030003410c10010c128730100134000304000334000304300328000b28000728000718000c1c000304000c2c00032c000e18300938000334000134000210000c28000328000728000b280009200007180002140004140002000001000004000 5 10), by decide +kernel⟩

lemma c1m4_1m34_0_0_1 : Ce 9 33 2 7 281472360548146 Gc1m4_1m34_0 0 5 :=
  ⟨15, 0x482968316738073568295735472187310722872158245831573848314738, 0, 0x2c308b040, 0x0, (.X 94 0x62c02c31812c31410072c02c21c100c20000c1c000c1802433012033011c33011833010071001c21010033000032c00021c03020c12c20c12430811c30811030810030800031800031400031000800c11800c11400c11000c12cc0010032413032410832411432410000c000e0c10033810000c00010c11470c100e2010ce2010c23012cc0810003800013810c138100338000304000e0400031c00091c000d0c300d04300d1c000718000914000814000614000338000004000304000e04000030000324000008000c08000e2000001c00031c000c1c00091c000d1c00021c000018000318000c1800091800071800002c000c2c00092c00022c00082c000014000314000a140009140008140007140006140000100002100 7 9 15 (.L 10 0x1000091010002400091000022411022410090800872411072410091c0 4 0) (.L 48 0xc18030818100c20030020100818000520118520100814020014100014014600114320100320020b0c10002000032c020b0010c02c100018000b18100b1410002c00092c11892c11492c10092c02472c10072c00062c01c52c11852c100b1401462c10091800062c00071800032400091c000c2410cc2411cc24118c24100c2403002410002400072411472410091c0 6 12)), by decide +kernel⟩

lemma c1m4_1m34_0_0_2 : Ce 9 17 2 7 281472360548146 Gc1m4_1m34_0 0 6 :=
  ⟨15, 0x83018308320482487210722682987316824683058296831673858315738, 0, 0x2c308b040, 0x0, (.L 50 0x71401c81410081400071402031411c31410031401460c10060c01800c10000c00040c11432010001000011010c51810081c02091c124a2010c21410020c01820010c00810000c00010c10040c00030400081c00030430031c00091c000928000938000d38300d30000c2c000600000a2000060800000800080c00040c00091c00081c00031c0006140002140000040004040003040 5 7), by decide +kernel⟩

lemma c1m4_1m34_0_0_0 : Ce 10 81 2 8 281472628987954 Gc1m4_1m34_0 0 6 :=
  ⟨17, 0x79310822093098217929983178386924492419309320683559296931683859315838, 0, 0x2c308b040, 0x0, (.X 60 0x2430812420c124a0c10032402400c10000c01440010c400100010000110100a0c02c22811422810c22812422810022c00832c100310108314108f2c128f2c10020c00c00810000c00010c10010c000310000b3c000b14000b0c000f3800073830071800000800022c00100430100c30102c00000400023c000b3c000028000228000b28000f28000f34000f38000b14000d30000b0c00010c00050c000024000224000a240008180007180001100005100003100 9 5 28 (.L 12 0xb1402c214100b14008a1412ca14100214000a140080141280141000140009141005240 5 11) (.L 9 0xa14028b14100b14000a1402c2141282141002140089141005240 5 10)), by decide +kernel⟩

lemma c1m4_1m34_0_1_3 : Ce 8 16 2 6 281472092108338 Gc1m4_1m34_0 1 1 :=
  ⟨25, 0x731062347317321573176305638763106224620632076215729562017311635073017307620472473201729163807290638, 0, 0x543095040, 0x0, (.L 114 0x91001072411c32410091000c624110624100624024a18100a1802831812431812811810c11810011801820410021800031800871810c71810070c00071800072400020400c11c11811c12411c10870410070400020401c80410880410080400572010401c15c72011c65c11810c10172005c02010402010c21c12070811841c104a2411840810902010102010432810170000015c119704100610001720001704001718001760000a04000a60300a5400165400145830144400170400176000171800031800011800062c000240000040001140000f2c200f3800174c001720000720001760000708000808000a0c00020c000a04001704000304000700000800000100001718000718000318000118000a54001654000354001444001348000840000240000d40000040001140000238000f38000d3000062c000a240003240001240006240007203007100002100006100005100 4 9), by decide +kernel⟩

lemma c1m4_1m34_0_1_1 : Ce 9 34 3 7 281472378373955 Gc1m4_1m34_0 1 1 :=
  ⟨35, 0x68390841873108342841274854301841643007320431843158416748743068340733074568418741084058342840183484308730174507311431184024311839174808390748, 0, 0x603098040, 0x0, (.X 184 0x3ce24100e24039924100f2402533c12533813ce4c100e4c03d94c13994c14ca64124a6410123800194c00192800192403994814d264129264125264101264066048100f4c000f2404c13c12413c10194c001924000f0404816414c16412416413d90410c52c10452c10c214138d4c10dd3016c01410401410006c00016c16016c138d24114d2413ce14138a34114a3410190400406410053010c274101280048f8010403813d980101938128e64114e6411c10c101524000d24001424001324000a2400123c00123800121c00124c001228001224001284001b04001e84301e6c301e5c001758001238000f3800123c001058300f40000f14000e64001908001900001914000f38000014000614000510000c14000f64002064000e64000e30000e14000c38300c14300c28000b28000a14000f80000f38002088001284000f64002064000e64001908000e0000190000197c000274000e3400080c00020c001e5c001550000250001d5000121c00081c00181c00031c000e30000030001d3000086c00036c001204000f04000004001804000304000704001b04001470000e4c000d4c00014c000818001818000318000718001b18000118001468000e2c000e28001928001828000d28000328000c28001328000b28001758001524001224000e24000d24000324001424000124001324000a24001244000f40000f14000e14000214000014000d14000c14000614000b14000a140009140008100003100007100006100005100 12 3 7 (.L 45 0x1570071454101570001550054950101470001a7030146800142405022410022400832410032400c524100224024508109914100914024f1413c12410c124101524000324000124001224001204000124048e04124e04100124000e04000f1400191403850413c114164114100114004314138c04114c04100314000c04014c0c1043301003300 28 21) (.X 56 0x2ce0c128e0c100e0c03800c12c51812c51012c51c11061c10071801c11812061010071000061000061020011800071401850411c11410081c01d820100860021b6012986c10186c06066c100818000810018520110520101b18001b2800081401856c12856c121b1410000c000714001b1400011400061400051000050c12c50c12031411c31416c31410431411831411031410000c000328000314000c0c128c0c114c0c1003300 5 11 13 (.L 14 0x62c01882c10082c02072c10072c00062c02042c11c42c11842c100b1001852c11052c10072c000b140 11 6) (.L 13 0x1b2c06c12c101b2c00012c06c32c10432c10032c00ca2c16ca2c100b2800452c12852c100b140 11 27))), by decide +kernel⟩

lemma c1m4_1m34_0_1_2 : Ce 9 33 3 7 281472378373955 Gc1m4_1m34_0 1 2 :=
  ⟨24, 0x684187416730674887400841073358416839873058340732284084300840743057308431873128412839274818391748, 0, 0x603098040, 0x0, (.X 103 0x44a30100c28030e2813094410112402c144124144100210008c10100c38044130138130124c04100c04000c10004030110030144b24104b2412c930128930104c2410c22c10001002c11010011012ce44128e4410513810402c138a2c130304110304100330000c4400c530144530110530100e28000344001114001138001104001128001124001148000110001138000e04000448300610001538000c00001124000640000c0800114c00075420081c000c24000b24000a24000510000344000c2c000c00000b00000318001740301758000c58000314000c14000308000c08000b08001538001138000b3800144c00114c001148000304001104000004000e0400022000064000053c000c28000b24300b28000228000e28000d28000c24000b24000a2400081c0003100006100005100001100 11 3 13 (.L 12 0xc04000124030b04124b04100c2c03112c10512c10112c000b0404432c10432c10032c0 1 12) (.L 9 0xa10028210100210000a10008b10128b10100b1001032c10032c0 4 10)), by decide +kernel⟩

lemma c1m4_1m34_0_1_0 : Ce 10 69 4 8 281472664639572 Gc1m4_1m34_0 1 2 :=
  ⟨32, 0x79517840695139510951694498403950385868408540084315411950295139492950794995419540294498510944095098410842985078582949285819491858, 0, 0x6c309b040, 0x0, (.X 148 0x2c940100940040624118850150c18100c18030118100850020050124e4012ce40100118050018104018150f2013140c10140003c15010015013140414c14410cf2c104f2c11900414023c10c23c10403c101018001418040718150718150c3c10062013c81813081810834014434010122014c10c13d950131950124d40138d4012cd4012473812c73810193000143000140c001404000144001950000850001b5000140c00140400141c001034001c6c301c44300d70001950001d34000018000f00001978001f74300a7c000a18000f20000848000818000e34000850000f3000083000183c301820301848301830000c2c00167820165400072c000a18000f18000c18000018000818000718000f64000a7c000f20000848000f08001978000938001038000934001d34001034000e34001070000d70000550001950001b50000f4c001a30000f3000193000083000183000133000100c00020c00140c00130c000c0c001754001654001004001404001304000c04000304000f0000080000120000010000104400034400014400091c00101c000e1c00092c000f2c000e2c000d2c000c2c00072c000a180009180008180000180007180005100 20 15 36 (.L 7 0x118018f04100f04000f1800543c11943c100f500 6 1) (.X 18 0x2cf40100f4004033c12cf0c13134410134404434c13130c10130c00cf4c12cf4c100f4c04c13c100f0c000f0400d43c10543c100f500 11 15 15 (.L 13 0x32c00d12c10112c04532c10132c00032c04cc2c10cc2c144c2c100c2c04cf2c130f2c100f2c0 11 3) (.L 14 0x32c00d12c10112c04412c10032c00012c00d02c10502c14502c10102c040f2c10cf2c10012c000f2c0 11 3))), by decide +kernel⟩

lemma c1m4_1m34_0_2_3 : Ce 8 1 2 6 281472092108338 Gc1m4_1m34_0 2 5 :=
  ⟨19, 0x7621472957294731573056380730173073207321172906226320763116384620572447245731, 0, 0x542015040, 0x0, (.X 141 0x4738144f0c100040001018040600144018140018118544101114000018014644101118101118044f1811843c100e1c03821c10010c00c504100f1801c60813c218138218100f0800021c00021803c50811c508118508100114018704114704100f1003c31010021c00011c00831c10431c100114000f0c00070c00040c00831410431414450c10050c14050c13c50c11c50c11050c10050c03820c11420c10441c13c71010831814060c11c60c11460c10021401850014401410801410011000461010c61010101800100c01874010c740114f44110a0410101c00101404051c13c51c14071413893c13493c11d240144f0010113c00093c00110000003c00003c300014001014000f14000f1c00071800071400071000070c00020c00121c00063400060c00042800110000124000004000113c00003c00093c00000800093800023800013800121c000c1c000f1c000018000f18000218000118000718001114000014001014000f14000714000614000f10000710000610000510000934000e34000634000b30300b2800012800042800092000020c00010c00070c00060c00050c00040c0 13 6 32 (.L 25 0xf3803d138101138044038100038001038100f3804433810033814033813c338140e0c100e0c00c138101138000038001038000138044638100638140638104638100e18038d181006340 14 15) (.L 3 0xf3403c6341006340 13 15)), by decide +kernel⟩

lemma c1m4_1m34_0_2_1 : Ce 9 33 2 7 281472360548146 Gc1m4_1m34_0 2 5 :=
  ⟨18, 0x83018308320072218298321483147381738472087318721682973206738582448246831, 1, 0x6020180402c00cb2ca, 0x6400, (.X 55 0x28c2c11002c100b1002c210100b0800021002c70811070810881c10072001c22010070801070010801c10041401071410071401461c11ce1811c420108810100808000b30000e1c00071400081000040c000b00001138000b1c00002c30001c000e1c00104430103c00013c000720000008000808000e18000718000b30000a30000d30000b10000010000a1000091000071000081000021000001400071400061400040c0 10 11 11 (.L 9 0x40c01050c10040c00050c01000c11400c10000c000000400b280 3 4) (.L 3 0xa10010b28100b280 4 10)), by decide +kernel⟩

lemma c1m4_1m34_0_2_2 : Ce 9 17 2 7 281472360548146 Gc1m4_1m34_0 2 6 :=
  ⟨21, 0x182917384831472018304824832047388321732067380722083087318721682958715720682458246831, 1, 0x6020180402c028b48d, 0x6400, (.X 85 0x400070410070810070400831c10431c10070c00c21c11cb0812c04811c90c10022c00090c02c90810c22411cb0c124b0c100224008724100b1402c71410071401461c11c91810021c00801c12c70011030812c308134c48128c48100c4800121000120000020c00072400004830070000071400090c00092c00110c20112c000b0c000b34000b28000920000c48000724000c5000121000020000120000070000040000071800091800132c00022c00122c00072c00092c00112c00042c00002c00020c00070c00090c00040c000b0c001020301038000f38000c34000b34000c28000b280009200007140000140006140002040004040000040003040 4 2 15 (.L 7 0x40044001004000004040002101042101002100 1 0) (.X 4 0x122c04842c12c2101002100 10 11 3 (.L 3 0x1228048b28100b280 10 18) (.L 8 0xb3402d234101234000000500528100a14014b28100b280 13 11))), by decide +kernel⟩

lemma c1m4_1m34_0_2_0 : Ce 10 81 2 8 281472628987954 Gc1m4_1m34_0 2 6 :=
  ⟨21, 0x983148200930783818385820483883205981493149241930932008227929982193211929692459247931, 1, 0x6c201b0402c044b2ce, 0x7400, (.X 73 0x3402c100234001408135408100004000f04108f5010143c14442c13842c15133c10143c05023c134f08130f08150d4c10063403541810071801875011941c11c518101408008050135400100c2c00042c00002c00141c00002c301400001418000748000d3800094830092000141c00140000144c00143c00133c001418000018000008000f0800143400003400133c201334000f34000234000030000f30000d30000748000d44000444000d40000004000f04000204000c04000d3800043800002c000d2c000c2c00042c000a2000092000071400061400040c0 12 2 15 (.L 7 0xc04004030100030000c040002301042301002300 1 12) (.X 4 0xd2c02cc341342301002300 17 13 7 (.L 3 0x112c02cd44100d440 11 17) (.L 8 0xd38034b38100e2c000000500644100644018d44100d440 14 13))), by decide +kernel⟩

lemma c1m4_1m34_0_f0 : Ce 8 1 2 6 281472092108338 Gc1m4_1m34_0 3 0 :=
  ⟨26, 0x56387630073107290623472417301731732076205724462063205620473156351638573176217321763117295729062207300638, 2, 0x54425558054f215508, 0x10015402, (.X 174 0xa30028830100b38000b30038f2c130f2c100e20000c2002c83c138f20130f20100f20000000420550104458100550014950120950110f4412530412903011153c15510414410811020412420410020410150800021005430811030810150c00020c00050c02c50810c50810c21410852012452010870c144e30108e30114e30144d38108d38114d38101424055444111444125150150d24130d2410c610154f50110f50138c3c101030000b5400115400154000153c00151400153800155000155800150400153000152000155c00061000125c300648000b18000b20000b5400155c00151000155800153400152000150c000b1400052800082c30052000050c000f10000b0800130400154000153c00151400150400023800022400023400022000020000021400060c001124001104001030000230000f30000e30000d30000204001304301344001540000b0800110800156000196000021c00113c00155c000b18000b14000214001110001510000f10000610001138000238000f38000538001028000528001150000f50000450001324001124000224000524001558000458001134001534000234000534000e30200e34001434000934001304001104000204000904000648000448001130001030000230000f30000530000430000e30000930000d30000b20000220000520000a2000092000070c00060c00050c00040c0002000001000 1 22 27 (.L 16 0x11080011300084441304441011100002100009300449101089101444241304241004240000044016000001581016040 2 17) (.X 19 0x8554124554141514108d54114d54124d541015140015240015340142541242541342541015080015240081541241541015040556041016040 10 5 16 (.L 39 0xb5402c254100b0802ce08154e08100b3800023802d538109538101538008854138854101520000e2002c80815422013822010022002cc08154c08120c08120954100920054c24120c24100230000930038c54109530125530100b30001530000c2002c530154530120530100530030a141005280 21 11) (.L 7 0x530031014101014000530040a14130a141005280 12 5))), by decide +kernel⟩

lemma c1m4_1m34_0_3_3 : Ce 9 1 2 7 105550500103986 Gc1m4_1m34_0 3 5 :=
  ⟨10, 0x6831173887310722872168294829583148317320, 0, 0x2c200b040, 0x0, (.L 17 0x400030410030000020c10030800030400090830090430091c0000200007180005180003080000080005100003040000040 1 0), by decide +kernel⟩

lemma c1m4_1m34_0_3_1 : Ce 10 33 2 8 123142954588210 Gc1m4_1m34_0 3 5 :=
  ⟨10, 0x4929183879319831082298217929593149318320, 0, 0x2c200b040, 0x0, (.L 15 0x400090410002400022410000800090800000400090400002000070830070430061c00061400041400040c0 1 0), by decide +kernel⟩

lemma c1m4_1m34_0_3_2 : Ce 10 17 2 8 123142954588210 Gc1m4_1m34_0 3 6 :=
  ⟨14, 0x48386838183849317931983108227929982193211929693159318320, 1, 0x2c200b0402c230b28d, 0x6400, (.L 27 0x34000a34100d28000000530008128100134428100204100108000034000d1000000400002800042800012800003000002c00090430092830090830092000072000071400061400040c0000080001080 13 0), by decide +kernel⟩

lemma c1m4_1m34_0_3_0 : Ce 11 81 2 9 140735409072434 Gc1m4_1m34_0 3 6 :=
  ⟨14, 0x1a2969384a318a31a93109228a29a9211a31493819386a315a319320, 1, 0x2c200b0402c230b2c4, 0x6400, (.L 26 0x10000b10100b1000000053000811052c12c100100204100b04000204000b14000d14000b00000200000100000030000a2c300a08300a04300a2400082400081800071800051000001000000c0 4 0), by decide +kernel⟩

lemma c1m4_1m34_0_4_3 : Ce 9 1 2 7 105550500103986 Gc1m4_1m34_0 4 5 :=
  ⟨30, 0x183183210830183087211738473548314829083183206829582973208731583168310735687158714824072367204721682458248720572007224720, 0, 0x1080040, 0x0, (.X 199 0x4020104f20100f2010502013d02010102002014010002002010014901c110f2812ce4410083c02013c11c13c104d38140d38100d3811c14810120400124000121c004f48140f4811cf4810123c04993c11c20414410813c10810400813c008104f34140f34100f3410003c03c900100124100f24000120000124000f1002040412440413c110100a10000110004210104010100f2400502413d024100a1400021412821411032010421c11021c100b0c01831c12c70c10071410871413ce5411953815563810012002190415590413c16413d00010524410594810070c00050c00040c00002000083c00081c00082c00083800081400081000080c000850001d50301d70001670001654001638001538000b38001134000e3400123c000f38000d58300d38300f34000814000b1400014000013c00102000082c00083800021400021c00071400000800001c00001000010800011c00013800013400016400192000083c00102400081800085000080c00070c00060c00124400014000010000000820001c20100000016c000108000008001670001d70001264000164001020001654001954001a6c301a4c00123c00013c00103c00003c00023c00193c00153c00011c00101c00001c00021c000f1c00112c00072c001060001218001718001118000818001518001638000138001138001038001538000f38000b38000228000f28000b28000850001024000024001324001234000134001134001034000f34000e34000830000014000214000714000b14000010000210000710000a1000091000051000080c00070c00060c00050c00040c0 14 1 1 (.L 3 0x8380201381001380 14 8) (.X 71 0x81c00081801cb20118b20100b1801832c10082c000b0c02052c10c52c120b1410082c00072c000b38000b14000a2c200f28000b1403c52812ca14100a14014428100a10028f10100210000f10010f0811423c11023c13c01410023c00001400853c100f14100f1400071001473c110f1c100f1c048d1c13cd1c12c74410111c01c244100734044d0811c234148118100118019504104f5411953c10015400153c00505413d054101054054e40101038040038100234000038044e08134e08100238100238054e041401381001381081381001380 6 7 20 (.L 21 0xf1803d218101218048d18100634035118101118044e18100638044b18138b18100b1802c818100818000f1800063404871812071813c7181347181007180 6 15) (.L 13 0x6140142181002180084181006100101181001180006140047181087181147181107181007180 5 6))), by decide +kernel⟩

lemma c1m4_1m34_0_4_1 : Ce 10 33 2 8 123142954588210 Gc1m4_1m34_0 4 5 :=
  ⟨23, 0x9301930082309311838192919319320492498307838792948389821593198319321793183204931582008224820, 1, 0x10800402c530b0ca, 0x7400, (.X 97 0x475011c05010405010140002010015010010070c12870c11050c11c02810402810075005011c10011c12070410c70412891c101404050204104008101404050b0410042c00142c00012c00042c05072c10472c11072c11071411c12411c40012860c10492c10075000140000140800144c00104c30064000080c00060c00050c00072c00070c00010800011000043000042800010c000a2400081c00075000070000111800052030050c30071400080400070400000400143400015800000800010800155830153c00144c000710000008200010000510000110001210001140000640000f38000d3000043000072c00052c000728000028000628000128000428000c28000724000124000b24000a2400080c00070c00060c00050c00010c00040c0 1 8 10 (.X 15 0x40c01000c12800c10000c00c80010080000022010010c11010c12810c10080800012010812010c8041008040 10 0 10 (.L 15 0x42c010c2c10042c02c510100510000430000c2c010c1411053012c530100530000000400a0c00c0281000280 11 4) (.L 12 0xc2c02c530100530000000400c2c02c430100a0c030a1010c4281004280100281000280 11 12)) (.L 4 0x8500501201008500008040 20 8)), by decide +kernel⟩

lemma c1m4_1m34_0_4_2 : Ce 10 17 2 8 123142954588210 Gc1m4_1m34_0 4 6 :=
  ⟨27, 0x83598204931693109304924082309319320193079299821932119291931783859315838983179317820482018388320682008225820, 1, 0x10800402c72cb289, 0x7500, (.X 111 0x485010085010142002015010405012005010140005010012802416002410072811472810c72810176011576015c01411c01410140405020410400810085c124e6010081c10c81c10100c00c140101404000140050f04140f0410014005c80414080410012010175000140000142800142000140800144c000c4c300e3000144c001728001760000a60000e60000a1c00170400010800010c00175000142800142000143c00146400012000084000075c30072830076030081c00015800115830124400010800010c001a50001704000100000664001464001728000b24000024000938001760000a60000e60001720000120000020000158000840001254000a1c00081c00101c00144c000e3400001400091400124400013c00103c000e30000d30000108000008000b0c00010c00000c000a0c00090c00080c00070c00051820050020050820050c00040c0 10 0 10 (.L 14 0x10800970410170400545c10175000170805005c10805c15ca5010170000142805ca001500281000280 2 1) (.X 10 0x24060114060100060000a14000a0c060a0012402811402810c0281000280 5 9 10 (.L 12 0x100c00cb40100b4004072c100b1c000000400a2402832412c90c10090c00c5241009140 3 16) (.L 15 0x100c00cb40100b40000b0c04072c10c72c10cb1c100b1c000000400a240298241009600285241605241009140 3 16))), by decide +kernel⟩

lemma c1m4_1m34_0_4_0 : Ce 11 81 2 9 140735409072434 Gc1m4_1m34_0 4 6 :=
  ⟨26, 0xa301a304a24a320a9218a29a92009350a3109238920492019388938a9316a318a3193204a311a3149381a29a321692009225920, 1, 0x10800402c930b1c5, 0x8400, (.X 116 0x4b4011c13811c11410404012c04010004001c100140100138b28100b2811c120120928104e14100b4001cb04128b0413812c10012c14012c100e0400403812ce0010014004020411431c101420020b50100b5002d55010014002c154141504104008120b2410483812c838100b40000040000240000a4000114000064430060c00070c000728000a2400072c000b50000b2800091c300928300b24001140000a40000704000e0400010800012800012c000b40001540001340000c20000120000520000020001504000704000e0400190400152c00072c000e2c00012c001864301858001758001550000b50000e14000c14000114000e00000100000b00000500000108000008000728000128000b28000b24001424000a2400133c001340001240001140000610000720000e00200e08200e3c200e20000d20000c20000120000b20000520000020000a2000092000070c00060c00050c00040c0 10 2 20 (.L 5 0xa400401281001280042281002280 16 10) (.X 17 0x1401c10073801ca3811ca20100700000e28000a2001ca001380281200281381281201281001280000280042281002281002280 5 14 10 (.L 12 0x1420020c50100c50000c20050930120930120c24100c2400000040071401ce14100e140 8 20) (.L 12 0x1420020c50100c50050930100c2400000040071401c814130520100520020e14100e140 8 20))), by decide +kernel⟩

lemma c1m4_1m34_0_f1 : Ce 9 17 2 7 105550500103986 Gc1m4_1m34_0 5 0 :=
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

lemma c1m4_1_0_0_3 : Ce 7 0 2 5 281474776458546 Gc1m4_1_0 0 1 :=
  ⟨23, 0x6314538653065315320163063200522165146296521163146316321452006300523462465201629153806290538, 0, 0x483092040, 0x0, (.L 116 0x1008040e08100e40041138100e08044338108338100e0800d138109138138b4410112c03804412c04410034400030804410c10810c14472c10014400010804470410870410011c00072c00461c12c61c11c41811c61014400410c244100038000b3810002c01c12c10012c10432c10071800401c11801c11c510100f1c12cf1c108f1c10001800011812c11811d01410911c12cc3c10051000061000012c00011800071800065800062c000b58300b24000610000a24000e08000f00000f08000718000814000810001328000e2c001008000e30000b30000a24000f1c000100000f0000070000084800010c000038000338000744000044000118000f4c00065800065000155000074000111c30114000012c00032c000e2c000814000714001014001328000f08000708001208000308000e08001108001008000f30000e30000d30000b30000324000b24000a240008100007100006100005100 2 16), by decide +kernel⟩

lemma c1m4_1_0_0_1 : Ce 8 2 3 6 281474794288707 Gc1m4_1_0 0 1 :=
  ⟨32, 0x17411630074106450633063157397631763017402740273974312741263004310630543026480632574176415648563007407430643057341739164807390648, 0, 0x543095040, 0x0, (.L 284 0x1e0c00df78101f78001e0c07c17810c178101e04078f04100f04005a3c100f6806883c100f2002043c100f1001053c178004105000178f7c101000001f3c000f4017d03c10503c16903c101f3c00103c000f1407c63c14063c12063c11463c11063c100f1803d418119150150f4413d12013d44013d11010143c000f68050c3c140c3c168c3c13c91010407813d11410144400112000111405064412064411464411064413d118101e00001e3c00093c000f20000f04000f30000f1400113c00112000111400117830113c301118000f1801062414491813c918151018101018000614000e1400112400093c000e74000914038574125d14101030001074000e74001d14000918040674138674114674125d18100e74001d18001d1403907411907411507410107401907c175f40101a30030368101f4000103000036805034017c34013034016900c10100c00d64010105800160c04015810c15810160410160405870410011c005b1c101a40131a4010403c14585010c25810016813016814017c11c46c11db1014010c16810c10076c01c16c14015011c61015171810013000403013140c101d18019b7410c27814452013c520144d10100d1001063414070010401c114810101118018d44101430051830151b5c11976c10405814160016972012451812051814535011053415183c100c1c10085c00171800016c00076c00176c001b68001b18001b10001f04001f74001074001d6c00144c00127c30127430134800132c000b2800146c00016c00076c001030000030000c2800132c001d6c001b1000176c001768000f3000073000183000081000051000144000112400105800144c00114c00113c001e3c00093c001120000f20001000001e00001600000f00001038001404001f0400100400000400101c00161c00001c00140c001f0c00100c00010c001f7400107400097400145c00085c001e0800160800030800146c00016c001d6c001c6c00176c001068000868000168000368001768001b68001460001160000f60001864001134000f3000003000073000183000132c001418001018000918000818000e1800071800171800155830151c301518000d18001448001348001114001014000914000f14000814000e14000d14000614000c28000b280009100008100007100006100005100 3 30), by decide +kernel⟩

lemma c1m4_1_0_0_2 : Ce 8 1 3 6 281474794288707 Gc1m4_1_0 0 2 :=
  ⟨16, 0x740573406322761063376302740564874307640763157392739264817391648, 0, 0x543095040, 0x0, (.X 61 0xc24024130100b24000b1c02462c11c62c10402410c224100d28000d1802c134128134118134100d04004034134304130304124f3411cf34100d0c00c534118724100130000c08000708000314000c14000718000034000004000b04000b0c00010c000d3c000130000330000b28000128000024000d24000f24000d1c00031c000f1c00093c30091c000738000308000c08000908000708000d14000314000c14000b18000118000a180009180008180007180005100 9 1 4 (.X 8 0x31c01c90c11c934100d2400032403412410c1241001240 6 13 16 (.L 6 0xb28000b34000d2802c634128634100d180 10 11) (.L 17 0xd1c01cb34100d1c02c33411c334100d0c034b0c100b1c000b34000b0c03492c10c92c100b24024d2c100b3402c634100d180 7 13)) (.L 17 0x91c01cc24100c24024330100c1c00c23011c230100308000c0800c10813010810010800032400890410c1241301241001240 7 9)), by decide +kernel⟩

lemma c1m4_1_0_0_0 : Ce 9 5 4 7 281474812118868 Gc1m4_1_0 0 2 :=
  ⟨30, 0x684938516758875067408741084407580742754037588541875168512851384907430851385028508740284408506844084985402849275818491758, 0, 0x603098040, 0x0, (.X 156 0xc220154734134454120004100d1c01c034134a1c101510034054110054110d0c10015405560410402813402810003403450011050013822810c228100a1010015800405813c33810833813972011c63410173803875c134b2812c934128934100014010504100114110d1411c41810461013461011461010c61010151c13951c12875411075412442c100e54000d5403985413585415d238121238100910000134000934000d1c000d18000d14000d0c000d1000013c000d30001238001c3c301c30301270001240001834000134000d14000d0c000d3000114000093400011800061400060c000d1c000d18000054000a54000754001654001154001838001240001924001918000d6800185400115400151000187400000400013c000028000b28001748001838000138000f38001238001950000b24001924000a24000a08001270000e70000020001720000a20001220000220000134000934001b68000d6800001c00171c000a1c00005800191800011800071800005400185400175400115400075400165400144c000114000d1400061400124000114000010c000f0c000e0c00020c000d0c00060c000d30000010000b28300b1c300b10000110000a100009100008100007100006100005100003100 4 3 17 (.L 17 0xa54054128100a54004d28154d28100128000a34004328134328128404154404154110100a0c00011002840c1043101003100 21 10) (.X 11 0x20a38100128000a38004328138328120a0c100a0c000f1002840c13c3101003100 8 10 15 (.L 13 0xf2003c120100120000f2000432013c32010080c03c42010c420100810004a20110a20100a200 8 15) (.L 14 0x80c00cf20100f2003c12010012000080c004e2013ce2010ce20100e20038a2010ca20100120000a200 3 8))), by decide +kernel⟩

lemma c1m4_1_0_f0 : Ce 7 1 2 5 281474776458546 Gc1m4_1_0 1 0 :=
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

lemma c1m4_0_0_0_3 : Ce 6 0 2 4 281474961003570 Gc1m4_0_0 0 1 :=
  ⟨19, 0x531542004351529153104225321542105290423543143200438532014381421153004210530, 0, 0x38308e040, 0x0, (.X 94 0x24100124500100d24024b34101110010744100e10010838100128138f28110544110600110200101214014948100d18144928114928100834000d18000034000024000008000218000014000200300214000510000744001114000824000a24000944000914000904001224000a38000e48300c38000830000838000d1c000d1800083400003400110c000d2c00092c000c2c000f28001228000834000034000824001224000a2400081c000d1c00091c000a44000944000744000a0c00110c000830000f30000008000308000018000d18000218000014000a14000914000714001114000214000940000838000f38000a38000338000c38000d2c000c2c000004000a040009040008100000100007100002100006100005100 9 13 22 (.L 7 0x81c02091c10082400091c020d2411cd24100d240 7 8) (.L 34 0x33803910c138444100338044a0c138a0c100e10000a44000510044428144a10114a10138a10100a14015228101228000a0c000a1000c22811022810ca08100a08008628100a08000a18000a10008028118028110028100028028900100024000d24100d240 14 3)), by decide +kernel⟩

lemma c1m4_0_0_0_1 : Ce 7 2 3 5 281474962056515 Gc1m4_0_0 0 1 :=
  ⟨24, 0x54506340641164126412640163405482548654126390532643165316430543025310533063965301531164005310640, 0, 0x443091040, 0x0, (.X 117 0x1840010091810c24411c24410011410831c100010000110130d14100d1410c42411c424100910144030134c00140c00124614100630000d30018a30134a30100c40000c38000240000600000c0000020000112400022400120830120030094800090000091000061400063800062400061000055000065400135030135430132c000e2c00052400090c00091c000d28000710000404000614000638000624000620000628000c40000c20000654000c38000e2c000c00000920000c28000b28000610000310000810001718000614000550001334000534001130001630001108000654001140000c40000240000c3800112400052400022400050c00140c00020c00090c00132c000d2c000e2c000948001100000c00000200001000000900000620000c20000f20000e2000092000051c00091c00031c000d28000c28000b280006100009100003100000100008100007100006040005040000040004040 0 6 34 (.X 34 0x4421c11c32410090c04420c12420c10140c05050c12450c12451c10021c00831c10031c00031c20050c00051c00020c00c21411c21410c5081005080450141090141005300005080005400300141080141400141146401006400005000400181146001006000 5 17 27 (.L 12 0x90c02510c10112402474410c74410113000110c00111c03054410c54411c5441011140 3 9) (.L 7 0x140c00d15010115000110c05054410c5441011140 3 20)) (.L 9 0xe20020638100638000620038c18120c181006300300181006000 8 14)), by decide +kernel⟩

lemma c1m4_0_0_0_2 : Ce 7 1 3 5 281474962056515 Gc1m4_0_0 0 2 :=
  ⟨21, 0x64115486530254864302639163964312641064054306541653105320634053305452531264015311640, 0, 0x443091040, 0x0, (.X 100 0x1410010013813c54013854010051c000e1c01481c13881c114200128200100b1c10833c101214120f38130f3811500812900814c24010091c000b1c000b0000024c00020000022c300200300240001140000040001240000114000538000548000540000524001414000e30000c50300d30000d24000b1c00001c000a1c00091c000f20000e2000081c000f40000e40000540000528000524000520000d24000d2000002800102800011400141400053c000138000538000f3800054800024400024c000100000200000b00001200001300000240000f40000e40001240001140001340000040000f34000228000528001228001128000028001028000d24000a2400020c000f0c000f20000e20000d20000f30000e30000d30000b1c000a1c00091c00081c0007180005100 15 2 10 (.L 20 0xe44044238100238009338100e4c04c038100e44000e0004503814d038101038100e40038c40101030030f40100238000f40038f0814023c10023c0 17 14) (.X 8 0x38500100500014e00100e00000238100238038f0810023c0 10 5 11 (.L 10 0xe1c03801c10001c00051c10051c01c914100524024a1411ca141005280 7 14) (.L 9 0xe1c03801c10001c00051c10051c00002801ca141005281005280 7 14))), by decide +kernel⟩

lemma c1m4_0_0_0_0 : Ce 8 5 4 6 281474963109460 Gc1m4_0_0 0 2 :=
  ⟨26, 0x36582749265517493750075176406540765176410744075006421541165827447540064306553749754137512641275016411750, 0, 0x503094040, 0x0, (.X 148 0x28f1810063c018d3c13404c10130000014c12901813d01810162013962010092013892010981810015813815816022810013800403810094c161324100634000834001634019034121034159034140658124e34100e3411835c11980c10836013524c12851813c51813166010132016084c101134000838000038000e34000b08000008000a2400150030153830150830095400090000093800090800124c00132400182000084c000844000824000858000850000614000450300510000544001234001134000934000034000e3400064000102800105800103c001034001220001820000844000840000858000850000c2400182400082400054400054000184c00084c00130400122400060c000614000660000c6000036000122000182000124c00184c00084c00065c00035c00185c001264001244000544000640000540000528000b28001028000c24001224001824001324000a24000658000c5800185800085800175800105800130400160400095400053c00103c000a3c000850001300000b00000900000100000938000038001234001134001034000f34000e34000c08000308000b08000a0800090800000800081c0006100005100 13 9 13 (.X 9 0x34e20100838038d2010083402133410133402093414c9341009340 0 22 27 (.X 26 0x2821810060802826011980811985c16025c10172405d824124c60100c60060230128230100c0800180800170803160816160815d608101608028b58108b58100b5800160802c0581080581016000 2 10 15 (.L 14 0x182806172810172805d628101828000a5806062815c628158628100628018228160228100a58000a080 10 24) (.L 17 0x175805ca58101728000a5805d828159828158c28100c2800182803092816092815c928100a24030228124228158228100a080 22 23)) (.L 8 0x16340340581000340588001348001008000216001016000 13 22)) (.L 9 0x844045220101220000844048d20144d201008340209341009340 17 8)), by decide +kernel⟩

lemma c1m4_0_0_f0 : Ce 6 1 2 4 281474961003570 Gc1m4_0_0 1 0 :=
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
def Gc1_1m4_1 : List ℕ := [129767388074512, 129784549998594]

lemma c1_1m4_1_0_3 : Ce 8 0 1 5 281437461832993 Gc1_1m4_1 0 4 :=
  ⟨10, 0x3619652175254619461442114621452836213528, 0, 0x203088040, 0x0, (.L 39 0x81002061010081000061002031011831010031001050c10031401400c11420c11020c10020c00c00811420010030000010c10090c10090000c12410012410012400010c00032400030430080c00010c00081800031800012400032400010000020000081c0002140000140002100006100005100 4 8), by decide +kernel⟩

lemma c1_1m4_1_0_1 : Ce 9 16 1 6 281442025240097 Gc1_1m4_1 0 4 :=
  ⟨11, 0x37195721462586254714562876214721462837213628, 0, 0x203088040, 0x0, (.X 42 0x1431810831810060c01800c10061001831011821412031410050c00040801820c11420c11030810032010832010030800c00810000c000a0c10002800012810000c00010c12810c100614000600000500000a0c000320000004000a0400030400090c30090430091000031000081000041c0006080005080000080004080 8 3 22 (.L 13 0x6200180201006200000200182201002201008080184201084201008100003201103201003200 8 6) (.L 14 0x200006201006200182201000200008080185201005201085201005200143201083201000200003200 8 0)), by decide +kernel⟩

lemma c1_1m4_1_0_2 : Ce 9 8 1 6 281442025240097 Gc1_1m4_1 0 5 :=
  ⟨10, 0x4719571976218625521157145721562847214628, 0, 0x203088040, 0x0, (.L 37 0x51c01c81410081400051c02031411c31410050c01440c10031001000c11420c11020c10000c00090c10090000012410020c01020010c00810000c00010c10010c00081400081c00090400000400050800000800090c00080c00030430070c00010c0007180005100000100002100 7 5), by decide +kernel⟩

lemma c1_1m4_1_0_0 : Ce 10 40 1 7 281446588647201 Gc1_1m4_1 0 5 :=
  ⟨14, 0x37106821972587215814671072100728572548195821572848214728, 0, 0x203088040, 0x0, (.X 53 0x832410002000090c02030012400c10000c00c40011440011432010092802422812870810032000021c02420c12020c11c30810022801ca0c10832810001000011010831410030800c00810000c00010c10031000010000002400010c00031400000800090800031c00021c000d20200734000328000c04300c0c300c28000528000228000728000b280000200009200002200007180001100003100005100 5 3 25 (.L 13 0x914024014100014000914000214124214100508024a14108a141005280003141283141003140 5 9) (.L 14 0x5080089141009140005080240141080141000140008141248141005200083141203141000140003140 2 5)), by decide +kernel⟩

lemma c1_1m4_1_1_3 : Ce 8 0 1 5 281437461832993 Gc1_1m4_1 1 4 :=
  ⟨25, 0x614651076147510052852106511751106207528051346146210361436190621621146193621462175256521451035100512, 0, 0x442011040, 0x0, (.X 100 0x11400001400421410021410021401430810020c008d0c10431410031410c00810010810c10812871012924410071001031c11121c13804415804410010c00cb04100b0c00402c10c02c100e0000005800002c000d0c038d00158d0012cd0010c034100034000134100034004234100234135638128e58144010100138000e28000e1400000800001000000c000e5400004400175400121000001400001000000c000138000100001244000044000060000e58001758000108001708000008000134000e3400163400023400122800112800162800121c000a1c000040000e5400175400165400001400010820014c00144c001210000010001110001030000e3c000e2400012c000d2c000c2c000a1800092000062000010c00000c00020c00070c00051830050c00040c0 22 17 1 (.L 11 0x1610058a10100a100111281011280016280016100296441291581111581011580 4 22) (.L 11 0xe14014138100138000e14004038114038100e00001138100e440396441011580 5 14)), by decide +kernel⟩

lemma c1_1m4_1_1_1 : Ce 9 16 1 6 281442025240097 Gc1_1m4_1 1 4 :=
  ⟨27, 0x862847210720372156100714061376108610621036284714562806288625721037147621871457218611071976115719461036100612, 1, 0x5020140402073885d0, 0x5300, (.X 169 0x510c101400000f5010c52010d15811c00415c00410475c10496415c04010014015c04414110012001810c25816490015c90010110c044c0c158c0c108c0c134c0c100c0c104c0c10070401cb04101404050f0410143c05113c10402c10072c00113c000b0004403c10403c12cf00100f0000013c124550164550100c0c004c2410c93012c91c10091c11840c13040c100f0002020013c20013820011420010010813010812d80011803010803010403013c14412510412d10413510413110410115000195000141400144800134800061400164c001608000e08000f04000e0400020400090000060000020000003000000400190000195c00170000075c00070000110000015820010820110400164c00180000060000090c00094400114000115800076430075c30091c00096400095000115000113c001038001638000914000814001914001414000610000808001608000f08000e0800050800092c00112c00072c00182c000f2c00113400095c00115c00075c00195c00084c00164c001468000900001100001000000700001900001800000600000e00000200000b00001700000930001130001630000630000430000230000d30000030000054000848001448001348000904001104001004000f04000e04000204000b04000d04000004000c04000b2800090c00080c00070c00060c00050c00040c0 6 8 5 (.X 17 0x9501241501001501009500014040240501040501505241009140014000240141505001005000006141006140148181008180 2 25 15 (.X 8 0x115c04415c14015c10170405d9041019040042641019080 1 16 7 (.L 17 0x10c004e0c100e04000e0c00473810c73810073800000040105c05d14010114004414013900410cd04100d0400010c0010040 3 1) (.L 18 0xe0c03800c10000c00070c10d61c10161c000700000e00000e0c058e1c100e1c10073810c73810073800000040105c05c1401010040 3 14)) (.L 5 0x19500500641019000002641019080 20 25)) (.L 8 0xc0c00c83010083000080c03062010c62010c8181008180 3 12)), by decide +kernel⟩

lemma c1_1m4_1_1_2 : Ce 9 8 1 6 281442025240097 Gc1_1m4_1 1 5 :=
  ⟨25, 0x628372137140625572107147210072007217621571436106210061376108610571972118714862586117611561046100612, 0, 0x502014040, 0x0, (.X 111 0x150001400004250100250101408050f08100f08008e3c11870c12c210110d08100610010e18110038104f50100f3803803c150f0013c004150004110c3411cb1810cb18100e1001023810003802c20013820013c008100138138204100108114010108010100d10000c1000021000012c00072c00062c00142c000b08000b0c000b24000100000f00001400000014000010000638000b40000a24000044000138000108000e08000d08000c10000718000740001244000a0800000800004400001000050c00040c000d04200d08200d3000183000013c00171c00071800145c300f5000164800152c00062c000628000100000f00001400001300000138000638000f14000014001244000044000740000b40000108000d08000f08000a08000008000e08000d10000c10000010000510000210000624000b24000a2400080c00070c00060c00050c00040c0 11 1 10 (.L 13 0x50c00c61410061400060c01441810c418100610018b10100b1001002c100b0000012c10012c0 3 5) (.L 7 0xb0000142c10142c000b0005012c10012c10012c0 0 11)), by decide +kernel⟩

lemma c1_1m4_1_1_0 : Ce 10 40 1 7 281446588647201 Gc1_1m4_1 1 5 :=
  ⟨33, 0x381407259710871068148210072867284819981408216710071382116819081968210820081437287210371048219711871197253821872158213819571047100712, 1, 0x5c201704021064818d, 0x6300, (.X 199 0x2cc4815d848101028101724025c5c13441810441813041810041814945c15d36010123003054812c54810054813451010451013051012c51010051015020015c200144200100108101c2402557011460c11060c14482415d14c121344114b34100b3411cb3410121c02484811c848124254100540100224008724100b14000b00000b1c01412c10012c11c12c114c2c100c2c11cc2c13471410471411851c14851c12851c13401c10401c10801c12401c101448001404001444001408001428001410001e50001524001124000224000100001e74001770000600001000000c00000a0000090000050000001000001c000f0000141400157400157000150800010800020000192c00012c000b00000900001b3c001e5000145c00140400140800145800174c000d30000130000b54200b04200b08200c2c00134400136000135800132000060c00061000092000081c00206c001f50001e5c00145c001e7400157400177400064c00174c001570001770001748001048001b3c000d04001704000630001a30000d30000130001444001744001344000d2c00192c00012c000c2c001760001360001260001508001708000108001108000628001028001358001158001524001224000224000614000d14001414001018301028301010301014001214000114000c14000b14000a14001320001220001120000920000600000d00001000000f00000100000c00000e00000b00000200000a00000900000500000610000c1000051000001000061c000d1c00011c000c1c000b1c00021c000a1c00091c00051c00081c00001c00060c00050c00040c0 18 23 21 (.L 11 0x91c01d72410172405d22410122402404810171c00120001d25c1017481017480 7 9) (.X 21 0x55011415010015010140400141400405011405015170410170400405c10140000170005110015d10010110000094410112404572410172402525c1017480 0 10 3 (.X 11 0x34018104018130018134718104718130718118a1c100a1c01c028118a00100a000 4 0 36 (.X 25 0xb0c02c50c10050c014c0c10c61413411811411810c42c100c0c01843010c430100604000c10000b1001840413011012c11010011000421010021000401013001012c0101080101000100 11 25 4 (.L 8 0xd30030634100634000000541264101948048b6410192c0 12 13) (.L 3 0x190c00cb6410192c0 3 25)) (.L 3 0x14100500101000100 4 20)) (.L 3 0x1428050028100a000 10 20))), by decide +kernel⟩

lemma c1_1m4_1_f0 : Ce 8 8 1 5 281437461832993 Gc1_1m4_1 2 0 :=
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
def Gc0_1m4_0 : List ℕ := [129806024889105]

lemma c0_1m4_0_0_3 : Ce 6 0 0 4 281471537337360 Gc0_1m4_0 0 3 :=
  ⟨19, 0x5411250951002504541041003504351054003418040351010402350954013400351124002511, 0, 0x483092040, 0x0, (.X 135 0x1922013522010122004862011c834148d20118d2012413c13d208100d2000cd18120634108634100634100134148d04118d04114d0414824410c244144548108324100d1400011404861413461410461410062000061402041811441812cc0412463c10123c00063c00023c048d3c118d3c108d3c100d3c03d03410062002101813d01813464012470014400811420010433010061400921810121811521810001c001220000d2000080400080800080000084000080c00081000081c00082800110000001c001108000200000c0c000328000904000c0400010c001220000200301208001200001214000d2000010c200d04000d3c000d0c00084000083800081000091800121800093400123400063400092c000c2c000904001204000604000d04000c04001244001208000608000d08001108001200000600000d00000100001100000200000640000d4000121400111400021400001400093c000d3c00013c00103c00093800083800090c00060c000d0c000c0c000b0c00010c00020c00082800032800091c00081c00001c0006100005100 13 9 1 (.L 61 0x1214048b14100b1402c21410122c000b0804912c10912c14432c100b44000b0c04412c10812c11412c10c12c100b0402c904100904004f2410093c03c22412c90812cd14100b4400110c02cd44104d4410cd44100d14000908000b08000214044234114234124d0812cd08114d0813cd08135244100d08001244009134148d44100108044004108004100114004014100d44000100000014044034104d00114d00100d00000734100d1c03cd2412c93411c9341009340 5 18) (.L 42 0x60c01880c10080c01822010c22010c80810060800881810080801812010812010080400c11812060410060402001810401810c018105220100600048020108020118800100800020d00101204000108000d0000000c04800410800413410010c10010010000090410000c00090c100900004d24100d2410cd241009340 3 6)), by decide +kernel⟩

lemma c0_1m4_0_0_1 : Ce 7 8 0 5 281471805777168 Gc0_1m4_0 0 3 :=
  ⟨23, 0x36046500250125154518050365104611260935150502651165014609450051006100265126043500361125002611, 0, 0x543095040, 0x0, (.X 137 0x14b10130744130b4411cb4410111c00112c01cc4412cc4411412012023410c23412c10c110b08114158100c44044630100210000b1000871012c71010051000071000c730108c1c100c1c110c1c12011010c11010cf2c10111804471813070412c70410011c150e0812c23813800810c23c100c44044a30108320158320108b30100b3013061015133410024c00023800020000003800001400023c00003c00111c00024400004400022c00002c000f08300f00300f2c00112c000d2c000c0c000a44001544000c1c00081c00031c000710001140000c2c001118000130000c08000120001520000158001558000858000c28000100000c0000020000140000024c00144c00004c00010c000c0c00020c00080c00160c00023c00003c00023800143800003800154400153400023400143400133400012020010c20011c000c1c00021c00081c00001c00031c00124000114000012c000c2c00022c00002c00032c000f2c000e2c000d2c00072c000c18000718000114000214000814000014000714000b14000a240001100008100003100007100006100005100 8 2 10 (.X 31 0x50e2c100e2c00021c02c738108e1c100e1c03801c14c01410001c00001401c10011410010010000020410162c05832c10032c03420c12c20c11020c10010800150800020c00021000480815480810c8081108081342201102201002200 13 2 18 (.L 18 0x134005634100134004434100134001634000d10004334158334110334100334058b3410cb34100d2c000d1002c2341102341002340 13 1) (.L 42 0xb1002d41010141001055011405010140000142c00025012c25011025010025005130810001400024c00141400071400051004c50815021411c214110214100214001314008d14150d1414cd14100d14015634101634058334100334000d1405883410c83411483415953410153400083405423412023410c2341002340 4 11)) (.L 42 0xc0c00c230100c08031108100244030144108144100144044c0410c13010014400013000403010c030144030100c0003110010804410004404470010001c01c100100100000204100f0414470810021c10013c00433c10010800021c00000c00033c00430811c30810020c13c20c10020c00480810c80811c8081002200 3 12)), by decide +kernel⟩

lemma c0_1m4_0_0_2 : Ce 7 4 0 5 281471805777168 Gc0_1m4_0 0 4 :=
  ⟨21, 0x250065106101050326046100650146104604451835180502360926115100651146094500461135003611, 0, 0x543095040, 0x0, (.X 131 0x2464411464412454411854410064400054401894411494410094402444411540c10c62410091810832c100944044f2410011812460411460411060410111004451010061000040401891010491010111000091000051001052410052411091411465011c12810012812001c11001c10401c10c214124508118508118130134c04110200124e10134b2813030410034400054400113c001104001244000748000700000808000708000200000c0c000c04000304000b0400035000054400051000021c30020030050800050000031800140c20140420065000064400062800060400091400134400090800090400090000113c000c3400090c000c0c000d2c00032c00081c000b4c000748000918000c1800031800035000065000093800091400031400061400141400134400124400093c00103c000710000e10000510000d28000b28000628000908000808000308000708000608000508000408000904000c04000304000b04000604000504000a040009000008000007000006000005000004000002000001000 1 5 18 (.X 26 0x34c18100c1801853010071001011c12811c10081802001810070400060001c004118100110100128100118900100900000124100c140009040001000301141245041105041085041005041005040 1 10 4 (.L 19 0x408010a08100a08008828100828000428000a08020028110028108028110a00100a00020628100628100628000428018128110128100a040 2 4) (.L 35 0xd10034610100d18000d10018134110134100d04034b04134a10100610018110100b0402c204110204100428000b0800020401022812ca08104a08100a08008828100828020028100428000a08000a0002072811072810872810072810072801c128100128100a040 4 13)) (.L 42 0x90002410010010000020410090402510410910410110402424410424410110800022414490810090804432410832410032410864410090c02510c11834410434410060800020401830810430810110800034400030800030004450c10850c10050c10031400cc14100c1403011410c1141445041085041005041005040 0 9)), by decide +kernel⟩

lemma c0_1m4_0_0_0 : Ce 8 20 0 6 281472074216976 Gc0_1m4_0 0 4 :=
  ⟨23, 0x27047600570956007601710006036101260047043618761161000602571146152615361537094600471136003711, 0, 0x603098040, 0x0, (.X 149 0x1803011800412ca40124a40128b40124b40100b40000a4002c94012894014c21c10c21c128b0812880010401414c82c10c82c128b2014c22010c22010102404112410013810012811051810013010834c10102404142410105000142404c92c10c92c10492c108b24150b24100b24101140040a4414492814ca2410ca24104a24125250100240000a4000105000100000154000135400130c000d04000304000e0c000e04000218000214000210000200000600000220000800001328000e4c200e0c200e04200e28000a40000a0c000a30000a04000b1c000b08000b50000808300800300b20000b00001324000224000a24000324000904000900000b40001140000b2400122400112400103c00132c000b1c000b08000708000218001354000714000214000614001328000b28000228000e2800112800115800154000130c000b0c00020c000e0c000d0c000a0c000d30000a30000b50001250001324000b24000224001224001124000a2400032400063c00103c000b20000220000a20000b04000e04000d04000a04000304000c04000904000b00000700000200000600000500000a000009000008000001000007100002100006100005100000100 0 1 9 (.X 25 0x40a08140b04140b0c100b0c02c20c10020c00c10812c80c10ce20100228008028140a00100e20020038100b04000204000e00000a0000030002c00410800413810012810010c1001001000 0 16 31 (.L 22 0x22400832410032402500c10022400100c02500810c24010024000814012414010100400c12414090410090404002410c0241040241009000080401250001010000 9 2) (.L 3 0x10040040401010000 1 16)) (.X 19 0x1c24c14c32c101308000b0c04c30812c20c11c20c10020c00c108110204100a10010028100204000a000080041100041281001301001001000 3 7 19 (.X 25 0x3011810060401850411850810021401410813010811851011411010070000020400050400011000011c108704114704110704100704030d1c104d1c10073400070403431c10431c10070c0 1 12 3 (.L 13 0xc10010730100730000c1001c030110030100c00000a30110a30100a3001c130128130100c040 4 12) (.L 14 0x210008c10100c10010030100230000c00008630100630110630100630018130100130100230000c040 4 2)) (.L 7 0xb1c02d31c10131c000b1c04c31c12c31c10070c0 7 11))), by decide +kernel⟩

lemma c0_1m4_0_f0 : Ce 6 4 0 4 281471537337360 Gc0_1m4_0 1 0 :=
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

lemma c0_1_1m4_0_3 : Ce 7 0 0 3 280813333594896 Gc0_1_1m4 0 6 :=
  ⟨22, 0x2404410064306318630053004301030253016301240943113100430023000303241141016404631554045315, 0, 0x103084040, 0x0, (.L 101 0xf4003c040100f4000004003d34010134010134004014c101304000d4c104d4c101334000d0404c334104334100334034c0c10033000c63010403414cf00100630030318130b1810c23010c23410004004020010134000024004c340108340130f2c14010c14c304108e30100b1800031800063000034000111800104420084000031800111800081c000b18000610000630000234000d3000091c000238000e30000b14000510000f00000d30200f34000f30000938000e5000081c000a14000b3c00133c00130c00020c001300000f00000200000938000238001550000e50001334000f34000234000034001304000304000804000004000318001218001118000340000840000140000b30000f30000230000e30000d30000028000b14000a1400091c00081c0006100005100 16 15), by decide +kernel⟩

lemma c0_1_1m4_0_1 : Ce 8 64 0 3 280882053071632 Gc0_1_1m4 0 6 :=
  ⟨19, 0x2315240923003100530043004301530103027301310173000303410024046404631554045315, 0, 0x103084040, 0x0, (.X 89 0x18c28128918100918024a18100c2800c63012863010463012cc18124c18100c18000b1803081812c818100a1801832810032802c20c12820c10402c120c2c100328000a04000a1800c528104528118528100518018f1413092812c92811410c13810c114a3c100c18000f18000918000718000338000e1c200e3400103400103c000f18000918000b08000b24000c24000504000b28000228000f28000a24000818000330000830000848000c00000314000338001034000e3400082c000b24200c2c00002c000c4400103c00053c000308000b08000c28000528000f28000228000304000c04000004000504000e04000d04000c24000b24000a240003180008180007180001180005100 1 12 15 (.L 17 0xb2802832c10032c000b2800c62c12862c100b1802c11812811810011800c128118a04100b04000a0402cc04128c04100c040 10 11) (.L 11 0x2c00032c10030000032c000c0c12cc0c10033000ce30100c38038130100c040 11 0)), by decide +kernel⟩

lemma c0_1_1m4_0_2 : Ce 8 32 0 3 280882053071632 Gc0_1_1m4 0 7 :=
  ⟨31, 0x7318310053155300730163014301530141010303741073006300743024096411241143115411430023150302230054047411410024047404731564046315, 0, 0x103084040, 0x0, (.L 299 0x1204004f48100f48000f0404913c10513c100f4403c244100f4400110803c64410864414431810031800d418101418050e18100e18039018101018040d18101118000d1803981814581813581814181810181800c71815071814471816071814071810181c06131c138c18140c18118c34100e30000d30018c6013983013583014183010141800071800101805091814491811c918140918100f08000318000f18000e18000d18000918000e30000d30000c18000c3c200c18201830001818030a60118a6010131c01d14c10112400134400182804584c12936010136006114c10134404d24410142402415011c15010124400112400140404814412414411c14415110410110402594410994410594416101c10094002414011c140101004025940105940101164001940001904044364140364104364100364065a0c10036800d56811841c10403c155768141c30104064101830031c60129c6012435010c218101c40071840165840160d38130d38118d38145a0811851014434816031c10156806835416150c15585c10d54011d54010554010c96810136006154c16165415d65410c26414590810032400c224168908125a64124d4015011c14c11c14411c124704151638128d70140d7015030414c304144304118b1c10091c01c524134e40101344000e5800185800150c00155000154c00156000151c00156800150400154000034000074000100400155800145800154c000348001348000e40000e58001b4c201b48201b2c000b1c000710000908000918001438000e34000d24000d30000d28000d40000d1800190800156800116800176800082c00081000096800196800071400157800150c00155000035000154c00034c000348001348001438000f00000344001444001344001c34000e34000360001c60000e60001160000d6000176420176820185c001124000d24001c30000e30000d3000087400097400082c001b2c001c28001328000d28001828000c2800006400116400186400096400151c00031c00141c00131c00111c00181c001b1c000b1c000308000f08001108000908001908001168001768000968001968000268000340000e40000d40001840001940000740001558001458000e58001858001758001504000304001404001304001204000004001104000704001004000f18000e18000d18000918000c18000b18000a180002180009140007140006140008100007100006100005100 1 18), by decide +kernel⟩

lemma c0_1_1m4_0_0 : Ce 9 160 0 3 280950772548368 Gc0_1_1m4 0 7 :=
  ⟨30, 0x831851000303830024118409030243115315410173015301640924098404630183014301530041002404430031002300540461007404731564046315, 0, 0x103084040, 0x0, (.X 164 0x45814101814015760100e1003831015cd6c15cc6c101b3403426c10035c00173000c25c16c25c13025c16d24c160a14144a14130f0816ce34138114110114130f0410ce44104e4416cc3813530810ce4c16ce4c14ce00104038130e0810c23816c238101b5c00171406ca5c114a5c10026c008f6c131b3c16081414481413905010d44010544010023c00833c10973414cd5c130d5c16cc48138c4013d03010503010db50105b5014946c13946c14d46c13146c10144000143000036c00146c001b3c001b04001b34001b30001b68000b6820082c00081400034000103c001004000818001b28001b3c001b04001b34000010000310001b68001064000718000a14000d5c00135c000e30000d3000173000081800020c00035000086000144800084400184400034000144000036c00146c001d6c001828001128001c10201c2800033c00103c001b3c000038000238001438001138001038000004000304001404001004001b04000f04001b68001464001664001064000234000e3400004c00024c00144c00124c000e4c000d4c00082c00025c00185c00075c000a5c000d5c00165400023000143000123820123420124c201230001130001030000f30000e30000130000d30000314000814000a14000114000b14000a240008180007180000100003100001100005100 19 3 36 (.X 35 0x44e14100e14000130014138144e04130e04131004100c10030e10138110114110104010131404101404004e50101004004e4010000400001000430011030010000c001438001038000e04000e0c15033814033810433811033810000c00033800130c13930c10034c0 14 17 13 (.L 13 0x111001034410034400111000c144110144101104004c44110c4410113000ce44130e441011380 4 17) (.L 14 0x11000511010111001034410034400110400c544104544110544101114004e44114e441003440011380 4 1)) (.L 7 0x135c05db4c101b4c00135c06c34c15c34c10034c0 23 19)), by decide +kernel⟩

lemma c0_1_1m4_f0 : Ce 7 32 0 3 280813333594896 Gc0_1_1m4 1 0 :=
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

def Gc1m4_1m34_1m4 : List ℕ := [92405466518032, 129767388074512, 167155077272081, 92568676221697, 129771683041808, 129754502078720, 167155077218306, 167356924007168, 167355582829073, 129755257164288, 167170881475089, 167136823661073, 167185897148673, 167335465853184, 200345226695424, 167359627252224, 167352629056256]

lemma c1m4_1m34_1m4_0_3 : Ce 10 272 2 6 281029710476850 Gc1m4_1m34_1m4 0 1 :=
  ⟨21, 0x872473211731473157318635763117304724732007240730062296218621572976211729163807290638, 0, 0x543095040, 0x0, (.L 69 0x122c02cd48148334100d0c00c13410122c02c248100248008d48100d48034948100d0403490410090400094800542414942410095002405010005005010010024804800810004803414810014812414815014814830410402410403410c23410082410144800014800095000134800022c000020000920000d00000d24000024000d0800000800114c00000400140400144800134800014800020c00130c00010c00120c001044301038000f38000d24300d2c000c2c00022c000a2000002000092000072000061c2006100005100 11 18), by decide +kernel⟩

lemma c1m4_1m34_1m4_0_1 : Ce 11 546 3 7 281103011186499 Gc1m4_1m34_1m4 0 1 :=
  ⟨20, 0xa83907322839174598341834084028400431184058348430a7319731683987311839174808390748, 0, 0x603098040, 0x0, (.X 84 0x38a44144328138d0c128d0c120d0c138a44100d0c03400c100300001128038a0c100a0c144328120b0c10032c038a2c10ca2c101020020a4014434012834010ca4010030000c100101028000328000b2804012810c12812c128100a04100a04028d04100d04004f34100d3c03413c144a3810ca38104a3814422810c22810402812c10c104034140344108344135200100048001140000d3800110c00100c000d0000032c000d3c000d28000e28000028000b28000308000a08000d48000748000048001348001104001004000304000004000b04000f04000d20000e20000320000c34300c28300c20000b20000a2000092000061c2006100005100 10 14 13 (.L 14 0xe0c00d038101038040138100e0c000e0404113810d138105138101138044a3810ca38100e04000e280 3 14) (.L 17 0x1004040e04101038000e04040338104338104b38100e0c000e2c04083810c83812c838100e2002ca38104a38120a38100e280 1 16)), by decide +kernel⟩

lemma c1m4_1m34_1m4_0_2 : Ce 11 545 3 7 281103011186499 Gc1m4_1m34_1m4 0 2 :=
  ⟨21, 0x9731873168392840583484309834a83908402841843158416841974587410732a7312839274818391748, 0, 0x603098040, 0x0, (.X 58 0x14c38100c3803003812c04413804413801410c24410003800011403810014400411400410022c02c00810002c00012c13812c12c304100530144c1410001400012c000b38000c38001114000c14000b2800051000030800020000030400000400032c00012c00024400004400003000113000141020144c00134800023c00113030113c00103c000338000138000b38000014000d14000c14000328000928000b280008243008180007180005100 17 11 10 (.L 13 0xe1403911410111401414410014400113800434413834410034400cb44104b44138b44100b440 5 14) (.L 19 0x1114014144101114004e44114e4410014400113800434413834410034400cb44144f2c100b3c03c22c10022c000b3c00912c13d12c100b440 5 17)), by decide +kernel⟩

lemma c1m4_1m34_1m4_0_0 : Ce 12 1093 4 8 281176311896148 Gc1m4_1m34_1m4 0 2 :=
  ⟨25, 0xb841694439513949a9442951a841794998419541294429500950084209449540395069517951a85598512949285819491858, 0, 0x6c309b040, 0x0, (.X 83 0x2540c12cc50101430034050130050100b5005012c10005005010013915410012c00402c13414c15014c139044104d3810cd38100b3015423410c23410403410835414c35412cc34144f54138f54101430000b00000d2c000d00000d30000b3000182c00126020104800103800093800083430083030092000113c00014c00144c00093400182c000154000100000d00000b00001544001140000d0800095c00095000015000153c00113c00164c300f5800014c00154c00144c000f1c00090c00010c00150c00020c00140c00130c001048000938000d38001138001038000f38000d30000b30000030000b2800092000061c3006100005100 20 13 36 (.L 7 0xd2c02c134100134000d2c00543412d434100d500 11 13) (.X 16 0x38d5410094c024d4c100d5400090c05433414c334124d0c138d0c100134000d4c000d0c00543414d43410d434100d500 14 13 15 (.L 13 0x133804c13810013800133800433814c33810033804c93810c938100938024d38104d38100d380 14 19) (.L 14 0x33800d33810133804c13810013800033800553814d53810d538101538054d3810cd38100138000d380 14 3))), by decide +kernel⟩

lemma c1m4_1m34_1m4_1_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 1 5 :=
  ⟨10, 0x5730572447295729863576315731563847314638, 0, 0x2c308b040, 0x0, (.L 37 0x61001091810091801832410090c02480c10032002000c10030000c70010070000011c10091002431010031c10c92010c22410030800c00812020010030001c10c10010c10070c00060c0009080009200002200002000008000007040003040000040006100003043003100005100 4 6), by decide +kernel⟩

lemma c1m4_1m34_1m4_1_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 1 5 :=
  ⟨12, 0x482968315735572067205824873197355831573848314738, 0, 0x2c308b040, 0x0, (.X 48 0x32412481c11881c11c80010081c00081c20002000032012432010081400051802031411831410000c000b0c10032c10c81810031c00c81c10032000c22010030800c00810002c00012c10000c00010c12c10c10032400002000000400030400001c00081c00000800080800032c00012c000a0c300a04300a140003140009140008140000180008180007180005100 9 3 24 (.L 13 0x9180180241000240009180008241188241009200205241185241009140003241143241003240 6 9) (.L 14 0x1800091810091801882410002400092000072412072411872410091c02032411c3241000240003240 6 0)), by decide +kernel⟩

lemma c1m4_1m34_1m4_1_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 1 6 :=
  ⟨10, 0x6829582968246830873197356831673858315738, 0, 0x2c308b040, 0x0, (.L 35 0x51801491810091800051802431811431810031800c71810070c01c00c10030000c80010080000012011832410c21810020c00c00811c20010030000010c10070800012000091400010c00090c00080c00030430050c0007000002000001000007180002180005100 6 5), by decide +kernel⟩

lemma c1m4_1m34_1m4_1_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 1 6 :=
  ⟨11, 0x59296924783868357931a83598316931683859315838, 0, 0x2c308b040, 0x0, (.X 41 0x2032410832410090c02400c10091002431010021002420c11030810031c12031c10831c10032002422010c22010000c000a0c100a0000012810030800c00810000c00010c100a04000100000024000a0c00010c00070c00002000092000000800090800080800071000031000021000060430060c3006100005100 3 7 28 (.L 14 0x90800872410072402401c10001c00070800081c12481c10881c10072002031c10831c10001c00070c0 2 9) (.L 13 0x72402401c10001c00072400021c12421c10070802441c10841c10071000031c11031c10070c0 9 7)), by decide +kernel⟩

lemma c1m4_1m34_1m4_2_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 2 9 :=
  ⟨21, 0x173007307320472457295620462016381729762186219621632006220724762086209724963587248635, 0, 0x30308c040, 0x0, (.L 81 0xb1002ca10110128100b1001032c100b0c02c00c100a0400000c010328104328100a0c100a0c00000c02890c10090c10090c00cc24100930024230100c0802820c12420c13030810402810030800880c10080c00c72010c228110228100a2410831011010c10072410c72410c21c12470810093000031000001c00091c00072000070800051000131c000a08000720000a00000a2400002400144c30144800053c00131c00001c00091c001244000a24200a2c00002c00102c000e3c200e20000d20000720000c0c000b0c00080c000510000310000a080009080007080008080003080007180000040005040003040004040 4 11), by decide +kernel⟩

lemma c1m4_1m34_1m4_2_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 2 9 :=
  ⟨21, 0x1729073017300724a6218621572976217320472456208620762006221638462063209724963587248635, 0, 0x30308c040, 0x0, (.X 68 0x1d05010002400022413c22410144001c25013c25014025010140800090803c20c15030812430810031c00030801c40c10840c10031000c71010403c10c21c13d01c10874012410c10c23c12423c108324100324000920001440000a2000073c00070800074000071000052820051000131c00003c000304000004000350000150000740000f40000324000124000308000708000008000f0800100800124c301230000744000034000f40200f34000e34000c2c000a200001200009200003100007100002100006100005100 1 15 24 (.L 10 0x73c01c33c10073c00d43c11d43c10033c000f5000c13c15013c100f040 15 7) (.L 9 0x934034024100024000934000f24134f24100f2402413c100f040 13 9)), by decide +kernel⟩

lemma c1m4_1m34_1m4_2_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 2 10 :=
  ⟨22, 0x1729a729862157291638632006229729963807301730732047248724a62196217621a760a724a63597249635, 0, 0x30308c040, 0x0, (.X 104 0x1462013862012011811870413870410070401c204138620100108000818038604108604120118104634114420100108000d1000840412011013411010011000461013861010011800063400061000431813431811031810031801870c10070c01d50c10075401c25410150801c20c11820c13820c15430811030810030800900c10100c00cf4010c21811060812063810463810c23c12001810401810012011012010c21c110708108f1c11030410103c000f0800071000060800061400053800080400075400010c00150c00100c00071800010000060000073c00143c000c3c00103c00081400131c201318201314001214000614000738000638000538001044000708001008000308000608000f08000e08000134000334000b30300a2c000a240008100007100001100003100006100005100002100 4 14 33 (.L 7 0x538014838100838000538020438114438100e100 14 5) (.L 11 0xe34034338100338000e3400c13813413810013800443810c438134438100e100 13 14)), by decide +kernel⟩

lemma c1m4_1m34_1m4_2_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 2 10 :=
  ⟨36, 0x17305731562046208620b62116385729b72907308621b638b6200622b63563200731962087240623763186357320762047249729172917314731762196217321a724a63597249635, 0, 0x30308c040, 0x0, (.X 160 0x402811424811422410090802430811420c12820c10024800964810164804835810160c00020c05940c10940c10441810140c00d650128b44124614128d3014821410c214149024118424114424104910148144114144104014128d2c10164804955810d55810513012cc44128c4411884c12434810834814034815434811842010481010c254104920115e5810504c10d04c10165400021400165000160800161400094000131800130400011000084c000818000804001678001e1400094800120c000c48000d28000c44000c0400197820191420066400062800165400166800124000014000100c00134000130c00174000091000084c300810000710000610000920001650001678002368300d8c001f48201f5c201f30000d30001608001408000c8400084c000948000c4800221c300f88000918000818001318002084201480000d2c000c2c001f44000c44001244000b44000014001e1400021400061400147400067000166c000904000804000004000c0400130400120400060400110400166800066400094000184000134000174000014000165400025400090c00140c00020c00130c00120c00110c00010c00100c000f38000d28000028000c28000228000628000b280005280009100008100007100006100005100001100 3 5 9 (.X 26 0x28544101218018548100c1400111400060403011414811414411411850412850411930410130400454c10121400050400050c04891410491410c91410091400131402431414c31414831410050c0 10 5 21 (.L 17 0x12800522810122804832810012800032804912810512810d128148c28100c280011280305281445281045281003280005280 10 1) (.L 13 0x122804832810122800032804812810c12810012804862810462810062801852810c5281005280 10 18)) (.L 3 0x161405831410050c0 5 22)), by decide +kernel⟩

lemma c1m4_1m34_1m4_3_3 : Ce 10 272 2 6 281029710476850 Gc1m4_1m34_1m4 3 1 :=
  ⟨33, 0x963807310724862056204620163847240623062296350638762073206320573176314731572996218621863573217621173193201729872496209724173007300729, 1, 0x4200104030358c14b, 0x9802, (.L 210 0x11401430410010c00cd0410070c000d0400cd1c10473413431c100d0c01d60c13560c10160c00000043411c10c40410070400011001d80411180410180400075800566011d858101858058d6010073400183401df34161f34101f3407c03411c65816065810c658100658000034000d0c058d1811c63416063417c63410063410c63410063403571811895c10065c00172401805c12405c10003400005c00011003410015c100110004100004005500100a2412d914134a18124a1811c01812860010192c02d36410132c04c92c159734124d5c12d26410132402404c10150000004c05420014c20012880012480010005c00015c135704134e2810180400406011d80014d80010077c01d87c10000801420410010811807c10024c11530813493816541414d41410941410062010015411c46010181010575410071000011400076000181800180000184c00181000187c00002000155c00170400175800181000001000150800087c300a20000634000d5c001704000108001d10201d50000204301308001414001948000628000028000f28000d24001724000c34200c24000b24000a2400092000187c001880000718001818001f18000700001800001f00000600000e3400155c000d5c000704001504000004001704001c50001d5000195000004c00194c00144c001778001d14001914001414001314001b70201b48001a48001948000710001810000010000758000d5800175800015800150800000800010800140800130800132c00122c00113c301140000b40000e28000628000028000d28000f28000e24000624000024000d24000c24000b24000a24000620000020000a2000092000070c00060c00050c00040c0 5 1), by decide +kernel⟩

lemma c1m4_1m34_1m4_3_1 : Ce 11 546 3 7 281103011186499 Gc1m4_1m34_1m4 3 1 :=
  ⟨35, 0x2841843168415841a7450834a748a731683997315730a730a834073308415839973067302748a430284087418731974507320748283998347430843087305834184008400839, 1, 0x420010403d678f1cb, 0xa902, (.L 251 0x70401d604101604059b04101b04000f58004f6c159b3c16d63c101b5806de5813de58101e5800000042d31c101e3c03d57816c13c158f04100f0403d504101504004a54101578001528079b54129b5410156c001b3c05546c13d46c154028101b5005006c129b0015487813c878158878101b58001b0000087805486c15086c13c86c15886c10086c179b20101b2006c120101b00000a0000080406c10012810012000410000400490012c51c10143c07973c15173c10074c04c31c12c31c10052c000b0c014c2c10cc2c10130c000c0c04d00c13100c13c020101340000c4004c540130540120050101e5c05ca7811ce04100a5c03d75412955c10100c04c50c13050c14050c11c538100c1401533014133010d33010131406d32011c84c11484c14084c10c84c12c60c14da2c100c1404c01413001410081400084000080c03c22011422014022010c22010022000050000002402000813c20011420012420010020000010814cc6c15d55013841c11441c10c41c10c640101a2c02cc6810150402805410405413d500115500108e40100124100a00000128124a04178a6c104a6c168d2c10070400084c00074c001300000a24001b20001520000f5c001e28000a0400153c001550001f4c001b2800151400150000196c201930000c2c000224000204000e0400155c00071000125c20121000111000051000040c00060c000a04001520001b7800081c000748001550000850002250302284001f8400088400023c00083c001e3c001a3400207c302034000238001f4c001b4c001a4c00084c00074c001b28001e28001d28001570001b30001a30001930001330000214000814000714000e08300e04300e1400184420066000155c000f5c000858000758000f58001500000200000800001400000f00001300000c00000500000710001210000e10001110000510000240000e40000c40000640000540000204000f04000e04000a04000004000d2c000c2c00062c00052c000224000a2400012400020c00080c00070c00060c00050c00040c0 1 7), by decide +kernel⟩

lemma c1m4_1m34_1m4_3_2 : Ce 11 545 3 7 281103011186499 Gc1m4_1m34_1m4 3 2 :=
  ⟨36, 0xa74827489730084128416839a730a8340748573017480840a430a745073208345841684197458741073328391839a731843187319731843074309834583487306730284018400839, 2, 0x420010403dc58f19160d65801b, 0xa9021000, (.L 233 0x1818019c60101870070c60101830001c5c061730170c5c131c5c100c7003167015d67015dc58101c5800000447176013185c10185c05cf60100f6000175806163c15cf58100f58058c3c100f30000c5c03e03015e030100c8008003013ce58170e5815ce58100030000c70000e58000e3013ce30180e30170e3015ce30158c38100c38031538138a54101538001528038054128054100054000030055800131800100060061b0010006c000000518544101114018844114844101120044a20100828028d2010193400083406423412023410023400813415dd58101d5805997410197406407410016c14621410005400195410006400016413416412003410803410006000016013c160118160128e0015c038118804100220138930120418104418114418100134020f34104f34128c54138080102214014788100f04020f0015cf0010403c10205c05cf80131558128e3413156016d560128b38124b3818881415dd3c100f7412ca2410003c000f80000f38000f34000074000f74001d5c002174202110000418001818001564000c3800040c00156c001558001560001530000c24000f20000f5c001a0c200768000714001804000204000f7400041400040c001528000c28000b28001128000930200a2400233c00003c001564001560001530000080000f8000224400002000222000112000221c000038000f38002038000b38000008001908000260300204300808000074000f74000004001904001804000804000204000e70002110000810000110002118000818001c18000418001f80300b7c000e7c000028001e28000c28000b28001128000e2800005c00185c000e5c001d5c001c5c00156c00186c00016c000768000b4c001558001958001858000c5800175800155000124c301240001140000034000f34000834000e34000a34000c24000b24000a2400081400071400041400061400040c0 6 24), by decide +kernel⟩

lemma c1m4_1m34_1m4_3_0 : Ce 12 1093 4 8 281176311896148 Gc1m4_1m34_1m4 3 2 :=
  ⟨38, 0x6951185808583858b841b858084209447840a84069449840395069497949a855a84198410950b8550951b840194908439541b94495403951a944b54039499851795185406840295019500949, 2, 0x4200104048c4922566cf91b023, 0xba021000, (.L 279 0x1324024c4c10133003214c101384000c2004c884132120184c20100c84085230121230101230000004401220020e4813084c185320101320020e4c10133804df38101238000e7c04a13817e138100e84002120039184121184101184044084138f7c138f48130f48120f4810123c04a13c17e13c100f84000c8400008404478413c78413878413078410078412078410211c08531c100f7c000f8407d33c18533c10133c00131c00008403c04c11c04c18530010130004e30010230000018c102304159824102300000000501824061b24159b24160b24158b2410186c06046c10112004502011d02011c04412424c11cb2010166c00162c06d45812d45811d584100b5006d85012d85013c19013e40413937c10130003814c10014c159760160b6c150b6c101810060b1014df8410182c000b50060f2c150f2c11cf2c15a26c13cd60124d60120e3c13c734124734154d1c13ca34124a34100f9003c29013c728124728100f2c024b0813c22c185f4811ce4012103810175805c658101b24000b2406dc2412dc24101b8806cb88100f0803c108100e0400403815945c140e44100f0400403c10803c13545414df8c16da7012da7016c488101020001038000f38000e00000e20000e1c001138000f28000a2400103800101c00183c001824000f34000a44300d28000d24000d1c001c40201c6800211c001324001304001308002408000108001894002534001d6800127c00237c001f8400158400137c00022c00222c00194c301904301908300b6400059430061400037420040c001f8400165000158420155000185c00189400183c001138001038000f38001834002534000f3400138c001c6c001304002404002304000d54000f3000130800240800010800168800137c00127c00237c001c2c000f2c00162c001b2c00022c00222c001718001618001100000f00000e00000100000200001b10002210000b10001284001584001f84000e80001f78001c68001d68001b68000b68000f28000d28001c24001824000d24001b24000c24000b24001a24000a24000b64001850001750000f50001650000d50001550001320001020001220000f20000c20000b2000111c00101c000f1c000e1c000d1c000c1c000b1c00001c000a1c00091c00081c00061400040c0 9 19), by decide +kernel⟩

lemma c1m4_1m34_1m4_4_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 4 5 :=
  ⟨8, 0x73211729763186355731563847314638, 1, 0x30308c0402c308b040, 0x5401, (.L 12 0x20c00000040000400070410070000070400000400020c0003043003140007180005100 3 2), by decide +kernel⟩

lemma c1m4_1m34_1m4_4_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 4 5 :=
  ⟨9, 0x832118296831973587315831573848314738, 1, 0x30308c0402c308b040, 0x5401, (.L 13 0x30800000040000400080410002000000400080400081c00030800060c3006043006100005100 2 3), by decide +kernel⟩

lemma c1m4_1m34_1m4_4_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 4 6 :=
  ⟨10, 0x8321182948318731973547386831673858315738, 1, 0x30308c0402c308b1c4, 0x6401, (.L 18 0x20c00000040071001011c11091c10011000401010072400070400091000092000031c30030430060c00020c0006140001000004000 3 2), by decide +kernel⟩

lemma c1m4_1m34_1m4_4_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 4 6 :=
  ⟨11, 0x1929493179319831a835932148386931683859315838, 1, 0x30308c0402c308b244, 0x6401, (.L 19 0x20c00000040091001012410011000401011052410052400012400010000052800080430082430080c30081c00020c0007180005100000100 3 2), by decide +kernel⟩

lemma c1m4_1m34_1m4_5_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 5 5 :=
  ⟨15, 0x472446215731163886354635763176208724462056205724572947296320, 0, 0x242009040, 0x0, (.X 85 0xc430100538030838114838100e20020b3812000c100b3803852c10052c000e2002c81413852010c52010052000000c01432010080c10080c00c42012001013802c134710100420010120134120100110000120010004120004100c08000c10004c0011403010803011003013803010c030100830100030000130134130120c0412c01412001410050c10c41410071000040c00051000050c000010000038000920000030000004000c0400051020001400002c00052c000008000c08000010000710000510000134000734000234000038000538000d24000020000c20000120000520000b20000220000420000a2000092000071800000c00050c00040c0 8 9 26 (.L 3 0x90c00c8241009200 3 9) (.L 24 0x40c010d0c100d0c00c534100534014e34100434014c34110c34138c3410cc34100c34030234100534000234000d38000d0c01483410883413883410c834100d200349201009200 3 4)), by decide +kernel⟩

lemma c1m4_1m34_1m4_5_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 5 5 :=
  ⟨12, 0x673818291738483168318731973583214738582948297320, 1, 0x2420090402c72cb203, 0x6401, (.X 23 0x62012c42010c42010080000012010000c00042c000120000420000100000b0000080000042800002400070800000800081800072030071800001800061400040c00000c0 0 11 9 (.L 8 0xc00080c10080c00000051c22c100b0800802c100b000 3 0) (.L 3 0xb2002002c100b000 8 11)), by decide +kernel⟩

lemma c1m4_1m34_1m4_5_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 5 6 :=
  ⟨12, 0x973568316738483187314738173883211829682958297320, 1, 0x2420090402ca24b206, 0x6401, (.X 26 0x18420100228000200008028108a00120a00100a00000128100728100228000a04000a20000420000a20300a1c000b1c000418000200000a0000010000090000080000070000060000050000040c0 6 8 12 (.L 9 0x900000224100224000900008a24100a24100a240000004008180 0 9) (.L 3 0x6000008181008180 0 6)), by decide +kernel⟩

lemma c1m4_1m34_1m4_5_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 5 6 :=
  ⟨12, 0x783818384838a83549319831932119297931692959298320, 1, 0x2420090402c32cb1c9, 0x7401, (.X 24 0x1c10010060410070000060401c10011800412451c10000400090000070000002c00002800091400071400031c3003180008180000180007040000040006040005100003080000080 11 0 26 (.L 8 0x90000072410091c00000050c22c100b0800802c10002c0 0 9) (.L 3 0xb0400402c10002c0 1 11)), by decide +kernel⟩

lemma c1m4_1m34_1m4_6_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 6 9 :=
  ⟨17, 0x86359635072496218621073017307621572917297320472463201638972487240622, 1, 0x30200c0403023cc050, 0x9802, (.L 40 0x100400000050023c03cd08100234008734100d1c03401c10001c03400811c20010020003c408100408100408008010104f4010403c10803413c034100d1c00040800043c000f34000f40000400000200000f00000d00000e00000b00000c34200c24000004000a2c30062800092000021c00061400040c0 1 16), by decide +kernel⟩

lemma c1m4_1m34_1m4_6_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 6 9 :=
  ⟨18, 0x16386320a7241729a6218621a63586357621572907240730173047247320972487240622, 1, 0x30200c04030f2cc04a, 0xa802, (.L 41 0xa04000000500f2c02cd3c100f3403ce34100d38034f38104b2812c03c13403c13c20010000800100810100800804010402c10023c13423c12c034108034100d3800114000004000002c000f08000008001008000034000b34000f38000c34200c24000b2800001800000400092000001c00051830050c00040c0 1 10), by decide +kernel⟩

lemma c1m4_1m34_1m4_6_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 6 10 :=
  ⟨18, 0x163807301730a6358635072463208724a621862173204724172976215729a72497240622, 1, 0x30200c04030238c28d, 0xa802, (.L 41 0xd28000000500e08038908100908008524100914024214124008100008038b08100b08100b0800802c128e34138128104038138024108024100914000024000e2c000e00000b00000b44000040000004000e24000024000f40300f1c000e34000030000b0800000800012800082420042000071800021400040c0 10 13), by decide +kernel⟩

lemma c1m4_1m34_1m4_6_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 6 10 :=
  ⟨19, 0x863516388724b635073017300724b6218621572976217320472417296320b724a72497240622, 1, 0x30200c0403033cc412, 0xb802, (.L 42 0x1240000000500f0c03cb0c100b0c02c50c10052c02c21412c008100008000408140f4810040800801013c14010c02c10802c10403c12c03c10020c10123c000f0000040000000400044400014000052c000f2c00002c000038000d38300d1c000030000a2c200a2000092000071800050c0005080004080000080003080 16 18), by decide +kernel⟩

lemma c1m4_1m34_1m4_7_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 7 9 :=
  ⟨5, 0x76215729962186219724, 0, 0x74201a040, 0x0, (.L 8 0x400020410020000020400000400010820011000040c0 1 0), by decide +kernel⟩

lemma c1m4_1m34_1m4_7_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 7 9 :=
  ⟨8, 0x9635a63576215729972496218621a724, 1, 0x74201a04030018c0c7, 0xa902, (.L 24 0x70c00000050c21c10070c01c10c10001801820010020000010c00010810c20410020c00800c10400c10020400021c00011c00010820011400020000010000021800051000000c0 3 7), by decide +kernel⟩

lemma c1m4_1m34_1m4_7_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 7 10 :=
  ⟨6, 0x862157297621a6219621a724, 0, 0x80201d040, 0x0, (.L 9 0x400020410020000020400000400050820050420050c00040c0 1 0), by decide +kernel⟩

lemma c1m4_1m34_1m4_7_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 7 10 :=
  ⟨9, 0xa635b635862157297621a724a6219621b724, 1, 0x80201d0403001cc0c8, 0xba02, (.L 25 0x80c00000050080c00c12010c22010001c01c20010010c00000800c20410010810020c00400c10800c10000400080400000800080800070800010800060420060820061000051000000c0 3 8), by decide +kernel⟩

lemma c1m4_1m34_1m4_8_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 8 9 :=
  ⟨3, 0x963586388635, 0, 0x74109a040, 0x0, (.L 5 0x40042001002000002040000040 1 0), by decide +kernel⟩

lemma c1m4_1m34_1m4_8_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 8 9 :=
  ⟨3, 0x963586388635, 0, 0x74109a040, 0x0, (.L 5 0x40042001002000002040000040 1 0), by decide +kernel⟩

lemma c1m4_1m34_1m4_8_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 8 10 :=
  ⟨30, 0x57618724476186218730062386354638973186201638a731632057317631762196214731572996205638732117290635a72497309638a63586389635, 2, 0x80109d0402d024b31630508c717, 0x5401a802, (.L 494 0x1644058c44100c44030844100844020d44100d44044a34100a34029534159530130354101630000004524140144230100230030808144220100834009020135020145020101020004240120240134240144240101008040b08120b08130b08100a54000a68059a54129568154f68168f28109540145540101024040f2414152413d524101654000a54000954058454128454124454101668058168101510040404168404158110124110154110100168000110068e04110e0410013800433810022c00832c140f34128f34154f34140f0412413c131d54154374101024024340154340169b28100a6c028f6c168f6c100d4400166800093c000f38000f34000f68000f2c000f6c001b6800100c001b0c001d6c301d0c000c0c000b0c040f0c16cf0c174f0c130f0c12cf0c100a3c000f0c02953c10553c13553c16953c10d53c140f54174f54130f54100f5403c65410065400156800150c018e54168e5410ce54100638000e54000e0c01803815403810c03810003800101001840013840010c400140010154010105910101604000124000108000164001910000a10000610000464300010000e10001a1003040812821011821010021013821015421016821013080c10080c02070c168728100220000a1c00070c02070812821c10c21c100e0c03850c12c50c10076806971c10063803851810171c01c55c10060000001000000c01850011050010c50011c50811853c10c53c15cf14108f14100f14138f1413c52811c52816852810021c000210000a14001714000f14000614000014000e1400056800052c00050c01c50811050812821415c21413c21411821410021413821416821412c21410c21410021400000044081010c51c11581811083811473815d27017144814915010144400910414014415014410014403820416820414420417144811482c14023410174804815c14825c140f0815cf08154f7410177007195c10084402034413034410813c13413c15883010883011083010c83010014800144800424815024810cd54100600000654008d18100d18154d1810093c02593c10993c13593c100f6400193400001005c06413c064134064111900100a44044228100a54000e54001568028254138254168254144254101654000954000d5400150c05815412415410815413415410c154100634028334120334118334100d0c100a0800022000021c00021800021400021000090c000d0c00110c02830812030811c30811830811430811030812420c13420c14420c10100400013c00013800013400015400016800190004000415c00413c00413800413400415400416800416410010020c00010000c008104200164200108d68104958100264008164108f30154f30144f30108d38120e3410170400405c108f40100f40134f40154f40144f4016503c134b3c108f2c13ce6816ce6811ce68120c40164c40110c4012d030164e5c10025000815010000c00810c10010c11472013881c16881c134e2c100814000810001930001d30000c10001030000f54000f30000f2c00081c00083800083000082c001444000d6800160400162400012400100800170800010800090800103030103c00173c00093c00023c001020001620001064000164000964000f64001c64000f6c000a1c00081c000f74001000001700000100000200000f00001738000238000f38000838001938001b38000738000038001034000234000f34000834000034000e34001054001654000954000254000f54001d54000054000d54001030000230000f30000830001930001d30001530000a14000f14000814000714000614000e14000150001c50001668001768000268000f68000868001b68000068001a34200e68000d68001010001610000a10000110000910000810001910000610000e10000c10000510000660000560001748000248001044001644000a44000244000f44000d44001544000c4400144400134400124400102c000f2c00082c000e2c000d2c000c2c00052c000a0c00010c00090c00080c00070c00060c00050c00040c0 17 22), by decide +kernel⟩

lemma c1m4_1m34_1m4_8_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 8 10 :=
  ⟨32, 0x5761a724a72957319731476186355638a731163896209621972947247630632087245621862146389638873076311729462197304731a6217321a63586389635, 2, 0x80109d0402dc60b14c31e08c3d9, 0x5401a802, (.L 509 0xc4003054010054001434010100c00c44010d01010101000040c04151010d510101010001510011454100c14000004570960101454055b5011135410156c00154c055b4c161b2415096c14c96c10096c02476c10186c00156c00076c06066c15466c11c66c10066c06111816d118100644018d4411823411414010c140141604105858160270101c08071808170d60124d60118d60100d18019334109334101834000d08000d4c000d4400010c06013410813414c13414413410cd04100d04034704170934100d2405495013542417090815494c10150c00c65414ca18144a18100d1c03491c100d1c000704000718000e1c300e2400091c038b2411cb24101c6000185800180807116015916013516012516010916016d16010ca04101424001824000e24000d2400091c00094c000968001f6830157c00156800150c07c95416895410c954101424000e24000b2400152400091c00094c05062413862412c62415462411c62410862414c62410091802401816c01810180400160400010800014c000140001844001644000244000a04000a4c000a44000a18001418000e18000d1800151800062830001800071800064c05021813821813421815421812421810021811c21814c21816c218125e54125e2c100b7800157800097800060802c278154278124278119e08101e0800000046403c13d20011833815415012415011815013540416160810076c00531c10931c16d31c109338100e4c00074c038b4c154b4c11cb4c100b4c04dd2c101d2c07572c10172c054b5015d42c10142c00141800146c02d15015515012515011915016d15013544410144405134415900411d00410900410160400014005820411c20414020410004805005c14970010170000115c15d04415904410904410514010164400114005824414024411831c101404051304104a58128f5816503c15903c10103c10163c00123c00103c05823c14823c14023c10162800023c05822813ca0811852413091414091414026410174404425c14cb18100a0800812814022417090810812414c12410074000100c01cb40114b4010cb4010154c00156c00154000425414c25416c25414425414025410142c05042c154b1010cb10101d2c00172c000b4c000b40000b10000e08001508001e0800070800060807422c15c22c14c22c14022c11022c138b08154b08178b0811cb08118b0814ca24100a24000a4c00001802402814c028118a00100a0002810010004c00003c04d10013d100161058140224170908101824000c2400094c06112413112410912414d124108970129c24119c2414583010104810904810014c005b4c13031412c31411831412450c171934100b0802db0810186c000b6c00134406116c12d16c10916c14db4410016c001b4400406c14406c10090400011400816412590411590410193c001c4400094403d16417194412594410812c128570118570105434145434101404001444004050144050101944000044000244064144100144108144101904004064170964114964100004004200100a0c000a14000614001c1400094c00091400096c000b44001544000a4400014400064400113c000c4000124000101000070c00060c00050c001c64001d5c001858001c34001434001934001834001830000e2c000b54001c28001c14301c24001424001924001824000d24000c24000a24001f24000b78001578000978001400001900001700000900000d1c000b1c001804000b04001504000a04000004000704001c18001818000e18000b18001518000a18000918001e18000718000118001c08001d08001408001908001808001708001608000d08000908000008000108001748001d4c00144c000e4c000d4c00094c00004c00074c00024c001c14001914000a1400091400061400146c00186c00096c00006c00026c00136c001844001744000c44000b44001544000a44000144000644001344001b44000968001940001840001740001640000c40001540000940000040000240001240000540001410000210001310001010000a3c00123c00113c00103c000e0c000d0c000c0c000b0c000a0c00090c00080c00070c00010c00060c00050c00040c0 16 12), by decide +kernel⟩

lemma c1m4_1m34_1m4_9_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 9 5 :=
  ⟨23, 0x16388621173196389620062357246320962176215729172997249635863557317631862087247620562006224620, 1, 0x108004030a24c108, 0x9802, (.X 116 0x110404430410001c00070400021c10421c134b1011c10010021c01c60811cb4413ce3410110c04420c100244000218045008119008108818100044045000108920101140044f40100f4000101803c140118140128138134e0413812410812411c904100f38000e2c000f04000904000e0400070400011800100402c20414020412820410c20414020010400813c04010404012461c100f44001444000d44000b4400111c001244000240000204000008000040000f38000f3400054820050c000f44000e0400071800020c00000820003c000f58000510000f10000f38000938000f34000434000e3400153820153400000800090800142c00042c000d2c00022c001344001244000b44000f20000920000d2000022000091c000b1c000040000f40000240000004000f04000904000e04000d04000204000704000d30000228000b2800091800021800081800071800011800050c00040c00020c0 1 17 36 (.L 28 0xf3403c434100f1000043403c810134810100420000000500928024e28128b24100e2800092c028b38124e2c100e2c03812c12d43810143803815013c134101404000d04000b0405110413510412d1041011040 13 15) (.L 7 0x111c01c04410004400111c00014411c1441011040 7 17)), by decide +kernel⟩

lemma c1m4_1m34_1m4_9_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 9 5 :=
  ⟨35, 0x97210824a720a73867384824183118295824832108319735a82447380723a7211738732087216831a73587318320083048316829183058319824672097208720572007224720, 2, 0x108004031638c1972cf78b295, 0xa9026401, (.X 227 0x112411c15411c100154d28100d2816504c16d04c154e3410002800001c028c0011cc00100130100d00035a00100130000d68031a04134168100168100168004068130f28144f2811cf24141b5014130415814c15014c101124001724145724138d1c104d1c130d1c13c83013483012883011c83013805413405410405410172406505c12505c130b0410016805820415020416820413800810400813cb20134b20128b2011cb2015d100135100131100119b64159b64151b6414196c15413810013810813814c138130d3c12cd3c144d3c120d3c179928155928124d5c10141c001b4c001344001050000d5000165000140000146c00140800142800146000144400141c001c60301c6400066400195800195000196c000e04000d0400010800014c00014400205000192800011c000a1c000f28000f1c000f2c00012c000b28000b20000b1c00048020040c000f28300f1c300f34000d30000d50000d2c000d28000d24000d20000d1c00010800014400082c300c2000012c000c2c00192800014c00050c001c64001e6400066400224c202240001740001940001734000f34000e34001004000e04000d04001958000610001e54001954000e54000d54000154000f30000d30000130000184001650002050001f50001700001e00000e00000d00000100001500000c00000c74000f2c000d2c00012c000c2c001c6c00066c00196c00106c00166c00146c000e08000108001608000008000c6800006800026800194c00104c000e4c00014c000f28001928000d28000c28000b28001460001744000f44000644000d44000144001644001544000c44001444000014200008200044001344001244000a44000f24001024000d24000f20000d20000c20000b20000a20000f1c000e1c000d1c00011c000c1c000b1c000a1c00091c00081c00060c00050c00040c0 7 30 18 (.X 8 0x152800000053ca78155e28101e2803c778128778101e1c0 19 20 3 (.X 20 0x38d50104d50100d50144d50138050134050104050100e50000d50001400001444038150134150100150144150100e5000015003935010535010144c0 17 10 12 (.L 3 0x1544054a44100a440 17 21) (.L 22 0x21c00811c11ce08100e08008738100e1c00011c03941c10541c10141c00021c05001c10801c10001c01ca0011ca50101428101428000028051128101128100a440 7 2)) (.L 35 0x1944044664100664000644065718145718165644144164101718000004500e58039358101644044158159b38100e6c03936c16500410190400100400015806540414140415940410536414536410015000194c00164c001b4c00535016544c15944c16d44c10144c0 17 25)) (.L 16 0x1e24024f78100f78000000401528028754101e24024078101e0000151c03c778100778124778155e1c101e1c101e1c0 9 30)), by decide +kernel⟩

lemma c1m4_1m34_1m4_9_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 9 6 :=
  ⟨32, 0x972087201830472048246829a738183118299824a824872197219735a7356831a72108248731083108300723a720732017388320682483214831672007225720, 1, 0x108004031544c592, 0xa902, (.X 150 0x840001004001000020240104240100240100240040d08100234008534158450140100151728150a5812813c15413c10100004060013410813c144100118100640000604000a04000d14018504128504134114100114004014104008105654101604005e5812135010535015971015045c120d40118d40104d40120f4c104f4c104278100114004214100214101628001028000a54000a00000a14000a30000804000204001104000d0400183030046000045800083c000f4c000f04001104001004000828001028001e5800020400021400020000001400060400133c20144c001404001428000a5c00045c00040c00063400100c301034000f04001304000d04000a3000012c000a24000808000848000460001f24201f78000278001f58000858000458001e58001d2c300674000840000640001c08201c0020087000066c000850001250001a5000045000165000082800162800192800045c00185c00165c00145c000a5c00083c00113c001654000a5400084c00144c000f4c000834000234001234000634001034000804000204001104001004000f04000e04000d04000a3000012c000200000600000100000a2400081c00021400061400001400040c0 10 8 13 (.L 24 0x1650050858100858001650021258151258101258000000501154044f54120150154a44101128000f54044f28154a3c100a3c00140403c128150a04100a04050a201048281008280 20 22) (.L 10 0x1000040a00101028000a00040128100128100a040408281048281008280 0 16)), by decide +kernel⟩

lemma c1m4_1m34_1m4_9_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 9 6 :=
  ⟨37, 0x183809311930093093200924a8209820b82049247820692448200823b83858381929b8217838b924a924a82119319821b8359321792979318320a8359831693149315931682008225820, 2, 0x108004031130c4072c948b0d5, 0xba027501, (.X 240 0x2060c14d86813544411815411805411405411005410c05415400410c10015640414d80812051010051015c14c14414c12061413061410061416011c11470410c704100600019b0010016c10066c00016c06d90410016400406411c86014c86013062810533415489012891410066c01886c10486c12cd1c13574414c13014813013026814c26814cb50134b5014542c14142c12cf4c10016006d80010406012cd3c10016405c20415020416420414820414420413010814c10810400811461c10c61c154b10148b1010085c00065c00155c00170000174400170800173400171400177000235c001e70201e7400142c00112c00102c000e8c300e2c001a74001900001a08001208000008001a60000060001808000b1000051000050c00040c000524001a4c00144c00136000130800240400070400013000016000010800011400010c00085400080400085c00084c00086c00080000186820180020180820086000080800060400065c00062800061400091430091030090c30062400060c00014c00133c000184000f4c200f34000d2c000b1000242000081c00081800071800245400085400065400240400080400070400060400150400155c00235c000630000130000c68002284302280001e74001a7400084c00014c000c4c001a4c000184001548000148000c4800086c00196c00206c000800000600001500000100001900001b00001744001a4400144400017c001e40001440001d4000062800133c001770000860000760000160001a60001360001b60000060001160001060000808001508000108000c08001a08001408001908001308001208000008001108001808001438000734000134001434001334001134000a34000f3400175800152c00142c00132c00122c00112c00102c000f2c000e2c000d2c000814000714000614000114000c14000a14000810000b10000510000624000a2400052400080c00070c00060c00010c00050c00040c0 5 18 14 (.X 10 0x1445410c45410151400151001435411035410150c0000005245481012140 17 12 0 (.L 42 0x182c02d06010106000102c06074012c74012d160100740000004500c4403134416012c10532c16132c10134400132c04544c12d44c10144c04c150150d0412cd0410015000013400012c00116005110413510412d10414c14416014414c24416024414da44161a44100144001a44001108004c44168c44108c44100c440 11 24) (.X 21 0x2065c15465c10465c10065c11805c10405c10085c00065c00155c00170002015c11815c15415c10015c10015c00535c10174c05d14c10134404cc44100c440 5 23 34 (.L 16 0x8140215141008540202541008140545081202141542141002140081141001140217141557141057141097141017140 5 8) (.L 20 0x80c02150c15442010081002151010085402005411005410c05410001000000c05450011050010c50015401410155c00001405455c1017141017140 3 8))) (.L 17 0xa2402922410122400000040150c00c454101228028c48155210100c480012100305481285481105481245481312141012140 9 10)), by decide +kernel⟩

lemma c1m4_1m34_1m4_10_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 10 9 :=
  ⟨6, 0x862176215729963583218635, 0, 0x541095040, 0x0, (.L 11 0x50801410810010800400810000400050400000800050800010800051000040c0 2 5), by decide +kernel⟩

lemma c1m4_1m34_1m4_10_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 10 9 :=
  ⟨6, 0x862157297621963583218635, 0, 0x541095040, 0x0, (.L 11 0x50401420410020400400810021400020000020400050400000400050c00040c0 1 5), by decide +kernel⟩

lemma c1m4_1m34_1m4_10_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 10 10 :=
  ⟨35, 0x472476315731473106381731073017305620732086207620962186218635732157291638a62146207621632087240622a7291729a72407310729a638a6200623a63583219635, 2, 0x54109504030808c31454945519e, 0xa8021000, (.X 167 0x9620101620010840109020159020101c18071e18101e1800000051894011094011827814091c13493810102004092013503813423813883011c14010102400093402090811890814422414022413422413832014020412550810550813950810025400022400023805410812410813810813890c131b7013081011c62412431011c31010100400424013196c101930065830140b08109654140b70178b70110318124e5416576010020400400815532410532413932410090c00080c000e0c00060c00040c00102400103400070c00091000061000040c00022c00102c001e2c00094c001d1c30137400181020185c001c2c001c30001c6c001f4c001a5c001b7030196c00207c302180001338001e2c001034000f68200f34000e34001108000240000254000258001058001558001988001484000278001c78002180001f4c00154c00094c00022c001c2c00102c001e2c00097400137400020400100400150400130400092000196c001c6c000200000100001960001a5c00195c00185c00193000083000183000173000091c00011c000238001038001540201558201538000938001438001338001238000138000838000c38000918000c18000718001134000234001034000934000c34000f34000e34000910000810000c10000610000b2800090c00080c00070c00060c00050c00040c0 14 12 12 (.L 31 0x1c1807101810101801874010101c04041c10071001c610100610019c10101c10010870101c20001c18020c70118c70110c70101c30071030101030001c20030840110840171020101020040220100220000004401430050e30100c380 6 28) (.L 3 0xc34034e30100c380 13 12)), by decide +kernel⟩

lemma c1m4_1m34_1m4_10_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 10 10 :=
  ⟨37, 0x5731472407240622b635b6384731762107307320173017310623b621a6215729862107319621732176208620b6201729b724763106388635562046208724072916386320a63583219635, 2, 0x54109504030c80c18954d11514a, 0xb8021000, (.X 208 0x38c5c18173014450c101c1400050c070a1410ca14100a14000000538d5c101730080d3015cd3015cd4c14d25c118c38128d1415cd1410110c00d54410173402823418023415c23411023410c25410c22412540815540813540810025400025000023405410815010813410814c14810920410120400424815510413454c10965c13565c13525815e17017101810110c00c944100944045d2410925013544810544810094400020404412410890410090400402410a05c118d44114d44151134149134159134105134141a7011994411594410150c008b5410cb5415e18014d838115838135838118d64114d64141b68155d50145d50172128101814001838001360001918001914001c1800173400194c30194400064400054400113400217000212800218000215c000248001748001758001258001448001e44002170001c68000b54001a70301b6800145c201448201458201474001814001834001360001838000538000e34000f3820103c00247830242c002170002128001c28000b2400236c000b08000a08000908000b54002188000950000250001550001c40001b4000218000028000097400157400147400101800191800215c00025c00205c001f60001360001914001314000614001814000248001448001748000638001838000538000900001020001544001444001e44001d44001944000644000544001244001c68001b68001068000210001934001334000634001834000534000e3400113400025800175800125800115800090400020400150400140400130400120400000400110400103c00063c000630000e30000d30000b0c000a0c00090c00072020070c00020c00060c00050c00040c0 12 32 11 (.L 9 0x110c00c64410064400060c04491810c9181009180000045020300 3 17) (.L 27 0x1c1407171410171401535c10135c05ce4c10133804c538100538015c38101c38038c70101c14001c30014670138670130670101c1807171810065c001c30018c5c138c5c17173010173005e0301020300 5 28)), by decide +kernel⟩

lemma c1m4_1m34_1m4_11_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 11 9 :=
  ⟨6, 0x163887246320963597248635, 1, 0x24108904030108c100, 0x9802, (.L 11 0x40c00c01010001000000050011010020400000400011000000c00050c00040c0 3 4), by decide +kernel⟩

lemma c1m4_1m34_1m4_11_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 11 9 :=
  ⟨7, 0xa6351638872463209635a7248635, 1, 0x24108904030118c100, 0xa802, (.L 13 0x31000c0101004000000005001101042181006080002040003140003100001100003000001000 4 3), by decide +kernel⟩

lemma c1m4_1m34_1m4_11_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 11 10 :=
  ⟨15, 0x17299621a621862157297621062207240730173047247320a635a7249635, 0, 0x241089040, 0x0, (.L 28 0xc38038130100c04030d04100d04004234104034104230130808100d08000d30000230000204000c38000138000d00000100000220000c20000620000b34200b30200b24000a2400081c00051830050c00040c0 14 12), by decide +kernel⟩

lemma c1m4_1m34_1m4_11_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 11 10 :=
  ⟨7, 0xb635972416386320a635b7249635, 1, 0x24108904030118c140, 0xb902, (.L 13 0x50c00c01410050000000050011410421810050400060800010800050c00040c0001000003000 3 5), by decide +kernel⟩

lemma c1m4_1m34_1m4_12_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 12 9 :=
  ⟨33, 0x173086205731762076319638562046207320472417319620972407309635063863201638872447314729862173215729863576210623172907290731932106228321, 2, 0x60109804031448c3885453d5111, 0x98021000, (.L 185 0x131004c21010021001030810020c00950c10150c00c45410151001135410135405544c101310001350054e4c110e4c150e4c10133804c23810023800135003940815540814c250100250009250101250000004400e20020938100938038b24100b3803942c148b50100b5005540812c25014825010131004d110100444000000511244110548150548100250001214054508110508150508148214138a2410850c12463810021400811413c114114b0810022c00812c114b04100b0400011402c00411400410c41410092002072413984c138528100a1412ca1411465412872c12472c10000400020412c204154610125c20118c24138c2415460c161d3810814c14c144100248008148155438100004000b0400120400014400013c000e3000091800063800065400061400061000063000060c000a3800160c300a5800130400133800021400014400013c000d30000654001514001510000a14000a34000a1c00081c001360001d6000204c30206000000800002c00022c000028000b28001f54201d7c000b24000a24000248000b48001304000004000204001204001d38001838000a38001f38000938000638000970001e34301e70001d68000654000e54001c2000066c00196820194000185c000a14000614000e14001514000a34000a58000558000610000e10001510000510000e5000155000055000134400124400014400013c00103c000930000e30000d30000b1c000a1c00091c00081c00020c00060c00050c00040c0 4 19), by decide +kernel⟩

lemma c1m4_1m34_1m4_12_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 12 9 :=
  ⟨34, 0xa321462097245620a6350638073107294731a62086200623a6380730762047241730732017291731632016385731763186358621872457297321a7247621932106228321, 2, 0x60109804030474c1c954f31569c, 0xa8021000, (.L 192 0x1468052168102168069b84101b8408586c10186c06da6010186806946010146006045010146800141006075016875011075010141c05211c10211c00141006048411c484152110102110085d10101d1000000440091c02431c10070c02481c10c81c10081c01df2016048417611010087c02017c101468051c68101c68000000502110060f84110f8411c50c10c41c184f6c101f0407cf04110f74184f68170f6817423c10423c13c17013da6c17015013c130101d3c03e17411d05010213c05018413c18410023c03c10811c46013c80810210400428414131c100f0402053c10453c11cf1410210400028400028420022000812011480410080402000411400410000400420016d66013d66016966011432010213c001d8408427410d610101d08008174101858000f58001a5800161000160c001b5800183c001868001858000714000f14000e6c30053800176020135c001d04000004000804001c0400013000141c00191400131c001378001340001404001c04000130001150301140000b64300b2800050c001d84000284001b84000200000220000920000020001470002078200d8000181c00131c00183c00023c001b3c00073c00077c000f7c001868001b68000768000f68001378001d04001404000204000004001c04001858001b58000f58001a58001914000014000814000714000f14001810000710000f1000161000135c00075c001654001440001340000740001240001140000f38000538000d30000130000928000b2800090c00080c00070c00060c00050c00040c0 26 20), by decide +kernel⟩

lemma c1m4_1m34_1m4_12_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 12 10 :=
  ⟨35, 0x47245620972473204620632076208620862117308724a72476211731863557295731763116380638a63507300729a638a62017290623a6210731962173214731a32106229321, 2, 0x60109804031738c61454941530f, 0xa8021000, (.X 182 0x3805c12971c13875c10170000015c100c34034f30100f3000000053093c10170405c90415c938100e2403091c12891c13872410472410075c01c95c11c91810072401c12413c124100e00000538125a1c12414011801c12401c10050800811411050412450410050410050400090400070001000411400412400411c100161728160910100424118c2412566811020411135010144c04d15011161412561416193412535815164c165c6012444c100100004200171f64100e00000238100e0801c13810813811c13413c13410813411882812482810051c104714128830100724000c20000620000920000704001004000f04000e04000504000100000c28000a24000a20000620001834000d04001934001b28201c6c000704000714000e14000768001810001518300454001934301f64001870002170001f70001e84201e74001a1c201a1420166800042400040c00134400120c30124400073800185c00183000227c001870002170001f70001458001810001610001880001780001f64001c64001074001e74000c18000714000e1400161400041400186c001c6c001828001728000c2800045400164c00044c000768001668000f34001934000708000e08000408000508001824001724000c24001624000424000624000a24001524001324001444001344001244000704001004000f04000e04000d04000204000c20000b20000620000a2000092000070000040000060000050000020000010000040c0 4 24 18 (.L 35 0xc3403473010073003061c10071801ca18100628018c28100c28030d28100a34029734101734000c3405d83413183412983410183403426010180806200810200800878010078000173408171c12971c13475c10075c01ce5c100e5c0000044018500504601018100 13 12) (.L 3 0x18040044601018100 1 24)), by decide +kernel⟩

lemma c1m4_1m34_1m4_12_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 12 10 :=
  ⟨35, 0x462047247320b638173163201638862157315729473147291730073076217631063886355620b6359621b32106230731b620762017297321b724862007298724a32106229321, 2, 0x6010980403063cc0d1548715112, 0xb8021000, (.X 196 0x3cd1812863410151005521010121000000051084812883411083411883c13482c13c22010063403c818134818171720149720121408120e34100808020f0812017015c170121b3814991c12014811c14816414815c14814916410194406534415490c100f20020d3c10083402013410595c10080405072016c72010472013872010c81c11d444105464145464100f3403c234154234150e0810023400023420023800813813413810140400190400013800015c05000411c00416400413800415c00410083400010000013405020411c20416420413820410020415c20413420410875c10075c10815414815410c628120c28110c2811d46c125654100f0800813c128c2c12c420126058100830000c2c000c10000a20000a30000a1000052820091400090c00085c000f0400150c000940001b38000764001404001438001444000170000138000100000148001654000a3000075c00070c000c2c00185c000154000a20001420002240201d88001b3820146c00141c00081c001b1c000a18000818000958001408000808000708001464001364000764000264000f04000204000980001654301680002180000a30001f30000830001e2c300778000760001d70000170001438001b38000738000238001400000700000200001900000100000e0000082c000c2c001a6030136800091400085c00075c00025c00195c00185c00005c000954001654000154000148001548001444001344001244000940000f34000234000e34000b34000a10000810000c10000b10000a0c00090c00080c00070c00060c00050c00040c0 3 7 14 (.L 3 0x120c04870c10070c0 3 18) (.L 31 0x1510054d10100d10010b34100b34034a2c100a2c02c428100a10011528100a5402865410065400151002835411835411035410150c054d0c100654000d0c054d1812863410c634100634034f18100f1800000440110c04470c10070c0 4 21)), by decide +kernel⟩

lemma c1m4_1m34_1m4_13_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 13 9 :=
  ⟨32, 0x96384620863557299620072476315731473117308620963586211638062207309621063856200731762106230729732117311729732076204724972487246320, 2, 0x4200104054649524e30250c05d, 0x10009802, (.X 162 0x23c03d40810025000000047400413c00410404414050410401411402814402812820010010811804811034810120c04800c12803812403814501410454011054010426c15000811820014850c149640100a2411933c114404128110118110130918118b4c10022812cf4415113c14113c148e4012862012462012c81814c818141138101b28000a14000a08000a04000a24000a10000c2800092000073030081c00081800014000004400113800003c000c28000a00000a24000a20000a18001720000f18000f4c00124400144400114000113c000418001b2800000400003c00000c00185c301960000b44000b3c00133c200b4c00156c20151000114000164000011000043400040c001b28001f28000c28001214001b08000a08001d00001e34201e00000a00001200000500000200000050001d64000b70001244000544000044001444001b04001504000a04000504000204000004001168001258001640300558000c24000a24000024000124001960000b2000092000172000124000054000114000164000081c001510000510000110001010000b3c00003c00143c00113c000b4c00084c000f4c001238000038001138001038000f38000434000c18000b18000a1800021800001800011800091800081800071800041800050c00000c00040c0 8 17 12 (.L 44 0x1218000004400938039024100940040f2410093c024c3c100c3c030a3c100a3c03ce28100a38039028100a40029b40101b4006c24010024000094006c140128140108140124140100140040f0410024000013c040f0810423c10023c03063c12863c10863c12463c100f1804911813d118118b44100b4400111802c8441188441011200 6 18) (.L 40 0x1118001018044418140418101118000418045218141218111218101218000004400938039024100940041124101124024144100940045004124140145010101010041110100140041104104544110544100544001104001110014a44104a44110a44100a440011240011180288441248441188441011200 6 17)), by decide +kernel⟩

lemma c1m4_1m34_1m4_13_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 13 9 :=
  ⟨33, 0x46204731573186357631862117317321572976210724a6210638a635062216380730472417307320a638073156200729a6207620862017290623a724972487246320, 2, 0x420010405454552543034cc05d, 0x1000a802, (.X 144 0x150c05530c10130c00000047400415400415032415021010514811114811cd44115b54104d4011cd4015020c14c20c11576c10055c05da1410432011411c11011c11404410404411004415d96814d25410403411003411420011020015000814c00812c914155240135048141250100108100510000010000b1000091000040800081000051c00011c000710000620200718000554000054000728001448001348001148001548001004000110000810000004000054002028200080000010001a5c00195c000728001048001448001548000e40300e34000734001234000710000d10000408000b10000568000500000074000044000504000004000564001a2c301a64001b5400005400197c00005000105000155000008000004c00154c00052c000524000124000b24001e7c301e70001d70000120001b54201b5c00055c001a5c00195c00185c00051c00101c00011c001148001048001648001548001448001348000034001134001034000134000f34000e34000734000510000110000c10000b1000091000081000072800050c00010c00090c00080c0001180007180005080000080001080004080003080 9 21 10 (.L 31 0xb2402552c10152c02c45410151005541010141005101010101001084010102002034010100c02014011014010c14010100404150410015400100c00435414150c10152400150c02c55412455411055410c5541005540149541015240 9 11) (.L 33 0x74804851c10051c00054801d11414911411c54410054400000440142405102410102402414014901c10101c04121c101004041204104d4811cd4810014800074800123400444811c4481344481012100109481010240009480415241495241015240 18 7)), by decide +kernel⟩

lemma c1m4_1m34_1m4_13_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 13 10 :=
  ⟨33, 0x4620063557298621a6200724063856205731862086354731872417307620472407317621732117310623072973201729073076311638a6210622a635a72497246320, 2, 0x420010405491952da3020cc516, 0x1000a802, (.X 165 0x2821c10070800021401c30811430810020c00000042005015805015027013002812402815062812c068125d14114004128004150610104610130610140b24128b24150018104018130018124018124f7413ce24174e24150a2011c82813020012c20012420012800810c008100108128108100230129250121100128810128c2c101400000150129404101a2012046812041410c414120a44101430001030000030000230000c2c000c28000c24000c7000103000144800177020125c00142000081c000524000d40300e34000e24001948001d14000014000044000810000710000610001a1000040c000510001228000e5400072800140000080000206420200000081c000f38001408000008000708000e34001404000004000204001d14200f74000e74001430001030000030001f30000230000018000718000f78000014001d14000614001470000270000c70000868000068000810000710001b10000610000510001a1000194800144800185430076000142c00102c00002c00022c000c2c00084400004400145c00125c000058000758000e54001428000828000028001320301328000728000228000128000628000428001228000b28001128001024000024000f24000724000e24000224000d24000c24000b24000a2400080c00000c00070c00060c00050c00040c0 9 5 9 (.L 55 0x624000004401a2c06882c10082c02052c10052c02d014101014040c14100c14014330100c0c00c830100c0c03060c12451810c518100614018a14100830031c2010087007022010080800082c00942013142017142012d420101420020450100528050a1011442810141000042805011012811010011001050410080800011400052802050810421412821410021400062404091410891413091412c9141185241005240 9 6) (.L 26 0xa24028724100724000a2401c624128624100624000004401a2c06882c10082c02052c10082c02cc2011c428100830000428020430128c10100830000c1002053011053013091412c9141005240 9 10)), by decide +kernel⟩

lemma c1m4_1m34_1m4_13_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 13 10 :=
  ⟨31, 0x47318621572973211731762186357631573107310623b638b6201730872407291729b72447247620732006381638b621b6350730b7290622a72497246320, 2, 0x4200104054e2153c930d18c418, 0x1000b802, (.X 163 0x70801c608100734008d1811c634100634000000439d1c14066014091814080c128f38128d3c110c2c14082413c82414002013c020138020138f5411823412c23412823410c234141114140a44140d4812431410031412850c12d00812900814002813c028138028134028114a0011800812800810c00813c200138200134200175b38165b3810100000014016d974100108110a3011831c11431c16470c101448001454001a54301b68001b3800073800000c001b7800101400051000111400090c00080c00070c00060c00050c00076400190c001678301758000c2c001114301128000528000b28000a10000a0c00010000000c00070c001b74000920001b78001454001d1c001b68001b64001d1c201d64001c6400076400103c00153c000918000718001818001004001b38001538001a38001938000f38001034000f34000e3400185c00091400111400175800102c000d2c000c2c00144c00154c000b4c001008000f08000108000e08000d08000b08001048001448000f48000e48000d48000b48001348001028000828000f28000e28000d28000c28001128000528000b28000228001000000800000f00000600000100000e00000d00000500000200000a00000710000c10000510000b10000a1000090c00080c00070c00060c00050c00000c00040c0 3 14 11 (.L 28 0xa0c00ce28100e28000e0c02883810c83810083800000440093c02453c100f1401433c100f0c03c00c10c500100f1403d01410101410101401434010100c000a0c040d0c128d0c100d0c03ce0c134e0c100e0c0 3 10) (.L 81 0x151001145410151001125410141001125015544810145405135415154c10154c00144804d25415154810154804875411075410151c054f1c101548054f4810073c000f4801c53c14853c100f1401493c10093c00000455131010131004d210101210010548100548048d1414cb10148b10100b1001072c10072c02ca1c100f14000d1403d01413501414901410101401434010072801c328140a0c10100c000a0c04020c12820c10020c00c70810072c000708000728000d1402cd1c108d1c148d1c128d1c114734100734000748054e1c13ce1c134e1c148e1c12033813990c10073800190c02033811c338164e0c100e0c0 4 21)), by decide +kernel⟩

lemma c1m4_1m34_1m4_f0 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 14 0 :=
  ⟨36, 0x862157299729573193218635963807317631962006230729862006220638963517301638473176219621472917318321972473215620572463207620462017290730872473204724, 7, 0x6167d858c54c51531e24b5092de30b58c0960162405855444956152621c9387, 0x980c980a980b9806540910005405, (.X 277 0x96c06e02412456c100980024580101b1400201406d11418111416d12418112410112400111402474411474410111c044e1c10073800000051810c108a40159b44141b4411db44151b4410c80810078801db8810c12011103c14192c13ce2814186410c100140a30178a3013e238145b7815871416c71414190815930411060013507812907815872416c72415472415834c13d08816196811196815920010120002520411520412014810014812474811474810074812dc3414046017181011062010d34812450017d650140a1016442812c428108428114920168b0811021810460814950c10d65416997012d970140f5817cf5815163c10d63c140a34110800108800101a6400116400096400196c00196000192c001908001934000d2c001c64001c34001c2c000308000d70300d28000b28000428000228001c6400106400191c00196000193400191000192800162400161c00166c00167800165400165000161400160c00164c001648001164001138001128001180000810000808001a64001a60001a1000163c000f10001b88002044301b8000165000176820065c000610000608000604000600000700001644001640001140001624000920001a64001c6400161c00111c00091c00191c00233c20108c00166c00116c00106c00096c00196c00076c001a60001c6000106000196000163c00103c000f7c001678001178001078001b78001654000954000754001b54000f54001138000f38001088001b88000f88000e88001684000918000818001c34001034001180001b80001030001f30001e30001a2c00112c001c2c00102c00192c000d2c00065c001650001150000750001b50000f50001f50001e50001614000914000814000524200714001b14001974001a10001c10001010000810001910001b10001810000610000d10000b1000160c00080c00150c00060c001a08001008000808001908001808000608000b0800170800040800160400090400080400060400050400030400020400034c00130c30014c001648000948000748000f48001548001448000548000348000148001348001128001028000f28000e28000d28000c28000b280004280002280009000008000007000006000005000004000003000002000001000 4 15 30 (.X 18 0x6445816585016440c10185000180c050f6010cf60101608058f0810161000141000040c06043c10843c158f10150f1010cf10100f100 0 18 21 (.L 59 0x1614000008501614025158115158101644001624045958125958159524100954025954159444101150045950101164058764144764154764150764100964059b64125b6411db64155b64151b6410191c00196c00195400195001d66416d66415566415166416445016446c151b10101b1000141006d61015161010161005831010166400195405836415436411190c10190c00040c06580c11180c10180c00d5601018540000045004480100481012000 5 22) (.L 62 0x141000040c05081010c81010081000141002121015121010d21012044810044800000440185405436016025410180c00150806020c15430810030800d60810860c10160800060c00865810d61811880c10880c10080c00885815162010d62010161801895810162000162402055810000840161402405812005811805811405810805812415812015811815811415810815810015812000c11800c10800c15830010160405920410160000030000404815920010d2001012000 4 20)) (.X 41 0x68b3c150f2c10180c00d56010185400000456045415561014961011105812905810164000163400162c00162804045816445813445812c45812845812c450158f34158f28100f34000f2c000f2800161000151000141000044806843c17043c16043c13443c12c43c12843c158f10154f10150f10148f10100f100 11 13 29 (.L 65 0x1e08079008101008001e08040c08178c08100c08009930101930000c08000c28041630165630179630109630129630101630031f5810001850167c05947c101f5007cc50100c50059e30151e30100014401e30030a78101140058b40144b40108b40158a64130a64101928058a2c158b28164b28101178001e2800102c000b28044b78140b78108b78128b78141e2c129e2c101e2c00001050160800000c500b50050f2c101664058d6410193400162c000f2c058b34164b34158d2c13cd2c100d2c0 2 30) (.L 31 0xf0c00d83c10183c061c3c101c3c03da70101a70071868101a60060368101a0c068b0c10180c000b0c06820c16020c12c20c10030800cf08100f08000b0c068b3c108b3c10cf2c100f2c03d42c100b50000010401e2c078d2c100d2c0 3 15))), by decide +kernel⟩

lemma c1m4_1m34_1m4_14_3 : Ce 11 513 2 7 105181132916530 Gc1m4_1m34_1m4 14 5 :=
  ⟨3, 0x582497354824, 0, 0x48108f040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

lemma c1m4_1m34_1m4_14_1 : Ce 12 1057 2 8 122846601844786 Gc1m4_1m34_1m4 14 5 :=
  ⟨3, 0x5924a8354924, 0, 0x48108f040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

lemma c1m4_1m34_1m4_14_2 : Ce 12 1041 2 8 122846601844786 Gc1m4_1m34_1m4 14 6 :=
  ⟨3, 0x6924a8355924, 0, 0x541092040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

lemma c1m4_1m34_1m4_14_0 : Ce 13 2129 2 9 140512070773042 Gc1m4_1m34_1m4 14 6 :=
  ⟨3, 0x6a24b9355a24, 0, 0x541092040, 0x0, (.L 8 0x2000081001001080001000040081042001001080002000 0 2), by decide +kernel⟩

lemma c1m4_1m34_1m4_15_3 : Ce 11 17 2 7 105181132916530 Gc1m4_1m34_1m4 15 10 :=
  ⟨8, 0x87206720472017387320a72068719720, 0, 0x84109e040, 0x0, (.L 11 0x400420010020000020400000400000820001c00071800051820050c00040c0 1 0), by decide +kernel⟩

lemma c1m4_1m34_1m4_15_1 : Ce 12 1041 2 7 105249852393266 Gc1m4_1m34_1m4 15 10 :=
  ⟨8, 0x87206720472073201738a72068719720, 0, 0x84109e040, 0x0, (.L 11 0x10800400810010000010800000800000820001c00061c00051820051000040c0 2 1), by decide +kernel⟩

lemma c1m4_1m34_1m4_15_2 : Ce 12 529 2 7 105249852393266 Gc1m4_1m34_1m4 15 11 :=
  ⟨9, 0x972087206720472017387320b7206871a720, 0, 0x9010a1040, 0x0, (.L 12 0x10800400810010000010800000800080020080820081c00061c00051820050c00040c0 2 1), by decide +kernel⟩

lemma c1m4_1m34_1m4_15_0 : Ce 13 2577 2 7 105318571870002 Gc1m4_1m34_1m4 15 11 :=
  ⟨9, 0x972087206720472017387320b7206871a720, 0, 0x9010a1040, 0x0, (.L 16 0x800810010010000010800420010400810010000010800000800080020080820081c00061c00051820050c00040c0 2 0), by decide +kernel⟩

lemma c1m4_1m34_1m4_16_3 : Ce 11 17 2 7 105181132916530 Gc1m4_1m34_1m4 16 10 :=
  ⟨6, 0x87216829a721a82497219824, 0, 0x7c309c040, 0x0, (.L 11 0x20400400810020400830410030800000800030400000400010c2005040005100 1 2), by decide +kernel⟩

lemma c1m4_1m34_1m4_16_1 : Ce 12 1041 2 7 105249852393266 Gc1m4_1m34_1m4 16 10 :=
  ⟨6, 0x68298721a721a82497219824, 0, 0x7c309c040, 0x0, (.L 11 0x10800400810010800830410030400010000030800000800010c2001100005100 2 1), by decide +kernel⟩

lemma c1m4_1m34_1m4_16_2 : Ce 12 529 2 7 105249852393266 Gc1m4_1m34_1m4 16 11 :=
  ⟨7, 0x972187216829b721b824a721a824, 0, 0x88309f040, 0x0, (.L 12 0x10800400810010800830410000400010c00000800030800060420060c2006140005100 2 1), by decide +kernel⟩

lemma c1m4_1m34_1m4_16_0 : Ce 13 2577 2 7 105318571870002 Gc1m4_1m34_1m4 16 11 :=
  ⟨7, 0x972168298721b721b824a721a824, 0, 0x88309f040, 0x0, (.L 18 0x10c00400c10000c00c10010000400420010020400000c00830410010c10020000000400020c00010c00060420060c2006100005100 3 1), by decide +kernel⟩

lemma c1m4_1m34_1m4_f1 : Ce 11 529 2 7 105181132916530 Gc1m4_1m34_1m4 17 0 :=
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
def Gc1m4_1_1m4 : List ℕ := [92383991681824, 167167962173697]

lemma c1m4_1_1m4_0_3 : Ce 9 128 2 5 280959380383026 Gc1m4_1_1m4 0 1 :=
  ⟨18, 0x753563201538163046314624653153206520053845201651632116311629165006290650, 0, 0x2c308b040, 0x0, (.X 98 0x810020f10100f1001053c10053c03ca14100528014d28100a34028734100d1c034b1c100b1c01cc2c12c32410c94010011810c23810032400c22410cc40100110108418104418100210008310104310108e20125038128b34120b3412ca1c120a1c100c2c02ca30128730100110000c0c000124000324000510000e20000c1c00091c00053400103c001038000b38000b34000a1c00060400020000010000020c000c0c00010c00050c00012c00032c000c4000034000023c00103c000b44000c28000128000b28000f28000224000124000024000324001024000238000b38001038000938000620000020000b20000f20000a20000e20000134000534000b34000a34000834000c1c00011c000b1c000a1c00091c00081c0006100001100005100003100 4 2 15 (.L 17 0x6040042181002180080181086001006000188001006200000200184201004201002040008100184081044081202101002100 1 6) (.X 1 0x2100 4 15 18 (.L 3 0x23c00843c100f100 15 2) (.X 12 0x20e2410013800093800433812433810033803900c10034000c440101010040f10100f100 8 0 30 (.L 19 0x124004b2412402c10012400002c024b0410012c10012c004e2c124e2c100b3803892c100b2402c82410002c00092002c8001240201000200 9 1) (.L 23 0xd1c03481c10083400081c03412011c120100134020a04134a0410011c028b04120b0411cb0410012c00012802c8041288041001200049201009200040201240201000200 7 13)))), by decide +kernel⟩

lemma c1m4_1_1m4_0_1 : Ce 10 258 3 6 281032412657219 Gc1m4_1_1m4 0 1 :=
  ⟨22, 0x633273916452740174017340631864506485645643026485630763076415734743087341739176007390760, 0, 0x38308e040, 0x0, (.X 137 0xb3002c83012041c12051c11051c10083000071400071003072011481c11081c10093000081c03072412091c10091c02461c11461c130e2c10021c01d40811c32011480c130e3415024010c24010c41410080c00c22015024410c24410913410c42010442010881010081010071801cb1813c92c11cb24134b2410025000835014c35014452010c61411061412c91813073813c10c13c82410082413082412c92010080c00080400083c00081000031800061000092000093c000918000900000714000730001014000b24000b20000220000920000b1c00091c00141c00024400084400074400020c00140c00080c00070c001404000804000704000304000b3c00093c00083c00033c00153c00013c000b38000738000b18000918000318000200000900000800001100000100000f0000144c00084c00034c00014c000f4c000b34000934000734001134000e34000034000240001140000814000714001244301214001114000314000614001014000b30000830000730000f30000e30000d30000b280009100008100007100003100001100006100005100 4 0 29 (.L 24 0x74404421c10074404411c11c10811c20410021c01c40811c21010070401c8041002040008040011040080041200041440041002440001000002100044001080101011000000100 17 7) (.X 7 0xf0003c1001009000001000244001044001000100 13 9 34 (.X 2 0x3c9341009340 15 17 18 (.L 20 0x24400874410074401c14410070400110401cd04144d0410021c01cd08100234000134008034104034100034000f34100f34004f4413513c10113c0 17 2) (.X 29 0x4115010131405114c10d14c11514c10114c04c14414110410144400110400031405034410434414c34414110c11510c10033c004f4410d13c10110c00113c00c84413c84414c844100844020f44104f4414113c10113c0 16 17 13 (.L 19 0x134004014c104f4c100f4c04d03c100140000f4000134000434013c34014c34010034000c54014c54010101400514013d1401151401011400 16 19) (.L 14 0x34000d34010134004c14010034000014000d44010544014d44010144005114010d1401001400011400 16 3))) (.L 14 0xf30030b3c100b3c000f3002cd3c130d3c100f3403c034100034000d3003c9341009341309341009340 12 15))), by decide +kernel⟩

lemma c1m4_1_1m4_0_2 : Ce 10 257 3 6 281032412657219 Gc1m4_1_1m4 0 2 :=
  ⟨17, 0x74318645274176305734743026485741643056307641274016482739276017391760, 0, 0x38308e040, 0x0, (.X 94 0x92002072410091c02461c10071801cc1810091c01cc2410021801830810cd2c10c21410cd3010033400c23410cc2c138304108510100c28030b2812062413062411062411881c11081c100930000c18024830118830128830120730134b14130b14100e04000510001038000334000d04000330000c04000b28000b14000940000d1c000c1c000918000614000920000334000330000830000d3000032c000d2c000c2c000340000940000308000d0800033800103800081c000d1c000c1c000f18000318000918000818000718000304000904000804000d04000c04000e04000704000604000828000b28000200000100000d14000c14000b14000214000614000a140000140009100008100007100006100000100005100 5 1 5 (.X 6 0x10534100d1403431410031400c1141001140 4 2 25 (.L 22 0x6040042181080181086001006000002040001000001181086041006041006040085181045181006140142181006000184001002180000100184081002101002100 1 6) (.L 25 0x91002471010091000071002411011c11010070401c604110604100904024804118804110804100804000604020404118404100110004d10104010100d100000100342101002101002100 4 9)) (.L 32 0x110004010100010010500100110000014010504100114100114014a04100128028c04100c04004e30100c38030b38100b3803832c100c3803833010033000032c03050c12c50c10012800010000031402850410050411050410c1141001140 4 1)), by decide +kernel⟩

lemma c1m4_1_1m4_0_0 : Ce 11 517 4 7 281105444931412 Gc1m4_1_1m4 0 2 :=
  ⟨31, 0x8741975568493758a7580851a740974068511758674028447540185068443849854138512741074398442755854087518740285038502849287018491870, 0, 0x443091040, 0x0, (.X 232 0x20a1c118a1c15081c11881c14881c12881c10081c00072802061c12861c10071801941c11d62810162801d618128658100658019458101458051258158f5010035405420c15063c10c21011c31815831815060c13c22010c22010063c00060c03c21810c218124b2810404413c54c10c54c13054c13c21410c21413021410023000833010862010462013c62010c620108554120b0412412c101648049c58104a1813ca1810ca1814c62810141c01d05012881414d01814501811841410023c00833c13033c10074001d24014c75815475814875814475811475810502013d02010d02012d02012902014c84014484014ce3c14dc38101c4804877014dc1c11881012125011d25015525014144814de7010082c00012c000b28000b4000192c00182c000d64300e34000140000f40000340000a40001514001114000510001e4c00011800063c00060c00176020065c000744000714000710000f38001638001440001240000628000640000444300414300810001e70001e4c001c4c00142000022000132000141c001c1c00131c00081c00140400080400070400141800021800131800081800011800143c00083c00013c00063c001c58001358000758000158000f5800140c00020c00080c00070c00010c00060c000f0c00160c000774000100000600001454001354000754001654000054001c38001338000f38001638001448000848001b48000748000148001648001548000230000130000f30000330000844000744000644001644000044001544001a2c00192c00012c00182c00065c000828000728000128000628000f28001628000328000c28000b28001728000214001314000814000714000614001614001514001114001440001340000840000140000640000f40000340001240001140000a40000f34000e34000124000c24000b24000a240002100008100007100006100005100 5 15 6 (.L 68 0x165405945410165405815410015805920415520410014800145404950415015410015400405410005405470010070001d10015510010074401c64410064410064401814410140400011800011c15070411870415470414870414470410070400014401c50414450414480415031c10431c11831c10070c01c50c11c40c10071001c61010c61010061000071404451811051811c61410461410c61410080400432011c80c10080c00031000011400061402050c11050c104314118314100314004f14118f1410cf14100f140 21 22) (.X 47 0x28b4c10132c04d52c12ca54100c28054528130528100130000a1403050412811410011400152c00152804d50411550412c15412815410015800015405910415510410014405450414450414c53010135804c55812855810435410080c00035404c50c12050c15450c10083c000114001614000314000c1404c53c12053c104f14158f1410cf14130f14100f140 10 19 8 (.L 10 0xc2403132410132402414c101304001330004a4c130a4c124a4c1013280 9 12) (.L 17 0x80c02130c101320020f4c10cf4c10133c00135800130c03c14c15814c10c14c101304004a4c13ca4c158a4c10ca4c1013280 3 8))), by decide +kernel⟩

lemma c1m4_1_1m4_1_3 : Ce 9 1 2 5 280959380383026 Gc1m4_1_1m4 1 8 :=
  ⟨19, 0x7535732015387521462475381629452065214629653153208535632146318624832176247321, 0, 0x443091040, 0x0, (.X 121 0x28c1c114c1c130a1c120a1c114a1c110a1c100b1001052c100a1c000c1c00052c02851c13051c12c71410071401c11412c11410403c10071401c41413410c11c92810452810082c000b10020e2c110e2c10071001c910128530104c1410cc1410091c01c82412442011442012881013881011c810118810100114004014100e20000e10020738110738114a3c138b1c12072c11872c100c1400011400050c000e44000f18000910000510000e2c000a48000a3c00081000072c000814000510000a24000a48000a30000e44000d44001244000a3c00003c00123c00023c000a04000d04000004000c04001104000a20000920001220000a1c000e1c000c1c00111c000f1c00101c00011c00081c000218000f18000818000718000a14000014000c14000214000f14000114000814000e2c00012c00082c00072c00062c000d0c000c0c00020c00010c00080c00070c00050c000b0c000a100009100008100007100006100005100003100 3 7 24 (.L 26 0xb0c02c60c10062c02c41810c418100b0c01880c12c80c10061000080c01031812060c10060c00c21810021801830810020c00850c12050c10050c00031002070c11870c11470c11070c10070c0 3 11) (.X 4 0xd1c03431c11870c10070c0 17 10 16 (.L 20 0x70c01cf0c100f1c01c53c10c53c100f14000f0c01413c10c13c11411c10c11c10011c01ca04100f0403d104100a0400512813ca44104a44100a440 3 7) (.L 27 0x60c00c218100218018f0810023c00020c00060c00833c108f0c118f0c100f0c00cd3c100d3c000f0c03473c10c73c100d3c000f1c03513c11d13c10113c03d24410124400113c048a4413ca44100a440 3 6))), by decide +kernel⟩

lemma c1m4_1_1m4_1_1 : Ce 10 257 2 5 281028099859762 Gc1m4_1_1m4 1 8 :=
  ⟨17, 0x75351538853553206531463175214629652163217520452065208624832176247321, 0, 0x443091040, 0x0, (.X 96 0xc14030b14100b14014d2c13411c10003403410010472010011c00401c11401c10402810001400041411810c100b3403492c100934034c2412891c100110100a38120a38130d14138d14124b3011cb30138c2c134c2c12882410c92010492010060c00061000011000032400090400031c00011c000510000b24000b1c000840000534000510000c2c000c0c000b0c00060c000c24000b24000a24000324000a08000308000604000304000904000a00000100000c38000b38000a38000238000a20000320000920000220000120000e20000c14000314000e14000c40000a40000840000c34000b34000a34000f34000334000134000e34000534000c1c000b1c000a1c00031c00091c00021c00011c00001c00081c0006100001100005100 8 3 26 (.L 18 0x33800c238100238038a08100a08000338008328138a0c100a0c02900c10030800034002880c10880c13880c14080c1083201003200 14 3) (.X 14 0x38a1c100a0c000a1c00c12811c128100a0402880410012000462010062002880c1183201043201003200 7 14 6 (.L 23 0x31c00cd1c11c23410031c00023401cd0c10833410033400ca3411ca34100a34028034100034034e00100234034e08100238000038000d1c008738100738134e1c100e1c0 7 3) (.L 31 0xe14014b38100b38000e1402c338114338100b0c02cd0c138d0c100314038c0c114c0c134c0c100c0c000334030e0c134e0c11473810051c00c730138c1c114c1c10033800c238100338000238000c1c00c738108738130e1c100e1c0 5 14))), by decide +kernel⟩

lemma c1m4_1_1m4_1_2 : Ce 10 129 2 5 281028099859762 Gc1m4_1_1m4 1 9 :=
  ⟨24, 0x632015387535463185204629762446247520652065311629452053208629953563216521752185219624932186248321, 0, 0x443091040, 0x0, (.X 159 0x1cc28118c2815062811c628134628130628100a18000a30018728130728100a1c01d428128b30100c2c028b1c13072c100a5000072c028b5011d42c12811c15070414402410402414401010401010471812504410070400401c12c01c12921810521810002c000f2c100a48028d4810142c028d50120d50118d5012cd5014943410113c100d2c03502c10474810110004c14410014410834c13541c101034034a4011c510140b28120a2c134a2c125740124e4410cc1c104c1c11873011c61410130c001044000f4c200f3800102c00081000051000070c001204000f2c000e44000e2c000a18000a2c000a10000510200614000610001234000730000704000a50000a2000092000142000141c000a4000094000095c00105c001448000748000938000f38001344001044000f44000e44000a58000a0c00140c00130c00070c00110c000a18000918001418000718001218000a34001434001534000834000734001234000334000634000714000614000908000808000708000308000a30000730000330000630000a04001404001304000704001204001104000304000604000c04000900000700000100000a2c00082c00102c000f2c000e2c00032c000d2c000c2c000a100009100008100007100006100005100002100000100 4 3 26 (.X 16 0x2444410131804c11810060400111002440411840414411010130804c30810030800011002040c10840c1043101003100 4 9 19 (.L 22 0x30800c80810080802090810090800080c00832412090c10090c00d32410932410094c00090c04c12410c12410090404c6241046241009180204241184241009100 2 3) (.L 22 0x30800c80810080802090810090800080c00832412090c10090c00d32410932410094c04c12410090c00090404d12410d1241051241009440444241044241009100 2 3)) (.L 44 0x32c02c80c10032c020d0c12cd0c10082c00d42012d42010142000033405032013480c10080c00c22010080802030810030803470c10870c10140c00070c050a0c120a0c11ca0c134a0c100a0c02840c15012811c12810c128100a04028404100a1002871010c71010471012860410060400071001840411c1101001100043101003100 11 3)), by decide +kernel⟩

lemma c1m4_1_1m4_1_0 : Ce 11 641 2 5 281096819336498 Gc1m4_1_1m4 1 9 :=
  ⟨26, 0x75351538752073216520162976248520452063204624653146314629532075216521862985219535632195219624932186248321, 0, 0x443091040, 0x0, (.X 191 0x3892c11492c13492c11542c12542c100b50000b2405052c12452c100b14014d2c12d15011544410144402d114150544100544000b34014d4412d134101134034e44100e44044f3810131801804c14413413450412c11414411412104c10402014c02010c21010401c14c01c10452410011400131400561414d614114a10121054114a1c118b44138b4412cc24104c2410071810004c00014c15814c12154c10134004174c10015800405810453012ce34118e34124e3414c148100e3c038b3c12d13c138d14100b30014c3812ce30138d3014155c12455010541414d41410d41411492810011400141400131400050c00013000120c000534000d30001748201754001548000e34000e30000e1400052400053400053000113c00061c00041c000a10000a1c000b10000b3c000b1c00105c00135400115400105400091c000b04000004000b5000015000014c00144c000b18000b38001938000638000a14000114001414001314000e14000b44000144001444000644000e44000b24000a10200a1c200a24000124001424000e24000524000b6000134000135c00105c001354001154001054001754000058000558000020000620000920001020001520000148001348001548000b34000134000634000e34000534000934000b0c00010c00140c00130c000e0c00050c00110c00120c000d0c000b10000a10000610000510000b3c00113c00103c000130000e30000530000930000d30000b1c00001c000a1c00061c00051c00091c00081c00041c0006080005080003080004080 7 19 18 (.X 23 0x31c02060c11c60c10060c01840c10031001870c11070c10094804812410012402470412070410d31810131800011c00031c01874c12074c10531c15531c10d31c10131c0 7 8 19 (.L 13 0x120c04880c10084800080c04812010c12010012000492014892010092002472010c72010081c0 3 18) (.L 17 0x14800484810084804832010012000080c00532014932010d32014952010132000152000472014c72015472010080c00081c0 18 1)) (.L 65 0x110c04460c10110c018e0c144e0c14453810c538100e14044518138614144614100644014d18144d1810cd18100634000e0c03431813860c10061400060c01421810c218100608018b08100b0802c408118408100b1002c51010851010051001431010050c000d0c00832c118b0c138b0c114b0c134b0c110b0c100b0c00031002c70c11070c11412c13412c10c12c100b0402c704100b1c01871411071412c51c10451c10c51c10051c00031c01411c10c11c10011c00531c11531c10d31c10131c0 3 17)), by decide +kernel⟩

lemma c1m4_1_1m4_f0 : Ce 9 129 2 5 280959380383026 Gc1m4_1_1m4 2 0 :=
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

lemma c1m4_0_1m4_0_3 : Ce 8 64 2 4 280886550484018 Gc1m4_0_1m4 0 1 :=
  ⟨15, 0x643504385431542115414320532065241438153054201529154005290540, 0, 0x30308c040, 0x0, (.X 66 0x18530108530104334100334000d0000c234100234100c14000d08030214134508100c08008a30104720100c08028218130608100a0800832810863410060800841810061001081812830411091810012800062800012000081c000b28000910000920000c2c000c28000304000c04000918000c18000d18000c14000d14000614000c38000c2c000910000100000d00000328000c28000128000628000b2800092000012000062000052000042000011c00041c00081c0003080006080005080004080000080 2 1 8 (.L 13 0x628000620028118120118100118018204100118000108018c04108c04100c040302041001080 10 6) (.L 7 0xd000341001001340001000342041002041001080 0 13)), by decide +kernel⟩

lemma c1m4_0_1m4_0_1 : Ce 9 130 3 5 280959565980995 Gc1m4_0_1m4 0 1 :=
  ⟨24, 0x853175310634653164317634154526395430264026506430653065412548064005321640163405481639165006390650, 0, 0x3c308f040, 0x0, (.X 153 0x4031411880c11480c10080c02040c134e28100a38038d2812d228148c2812cc28101228000a30048b28130b2810031001020c101010010240100a34028334100a2c02832c13cb0c10cd3010102c000b0c04022c10c22c10033400c23410c63014061410c61414021810c218108610100810110720128934118c3c10522c14122c10d22c10d230100934000a2c034b2412892c11092c10092c02cf24128638134e18128818124b34101008008340134b30124c2c118c2c114c2c100710000610000e18000a2000081c000818001230000a30000930000e20300e18300c38000c18000c0c000c14000b0c000c3c000f1800081c00071000122c00012c000c2c00102c000f2c001228001204000a04000a24000a20000144001230000a3000093000124000014000093c000c3c00171c00081c000a38000c3800165c20145800075400122c00012c000c2c00102c000f2c00022c000a18000818000c18000f18000e18000218000b18000100000800000b0000144c00104c00120c000a0c00010c00110c000c0c00100c000f0c00020c000b0c000934000c34000e34000234000b34000634000034000814000c14000b14000614000014000a100009100008100007100006100000100005100 5 3 7 (.X 12 0x4b1410cb1410501412d01410d014100114001014000b1400431414031412c3141003140 5 6 12 (.L 10 0xb0c02c60c10060c018c0c100c0c00c530100c14030614100b180006140 3 11) (.L 32 0x34034100100100000134000a04134a04100a04028604100a00028400100010000b10128634100b10000a1801062c128b18104b18134b18100118000f18000b1800063400431813c31812c31813431810011800060c00451810c5181006140 13 0)) (.L 22 0x1100040101000100105001001000001100000140005041105041001141001140051141050101010100105401001140011140010140043141443141403141003140 4 1)), by decide +kernel⟩

lemma c1m4_0_1m4_0_2 : Ce 9 129 3 5 280959565980995 Gc1m4_0_1m4 0 2 :=
  ⟨16, 0x1548653154307634643126516430264025486530654175452639265016391650, 0, 0x3c308f040, 0x0, (.X 70 0x1c81410881410081402021410050801430810433c100f00000f0c00023c10c23c100f0800050802821c13c70811470810070801c608100a0800832810891c100f0c00c83c10c22013c80812830410071800862411c91811cd18104c18100c18000118000128000a1c000f20000d18000f00000c04000004000e28000b28000128000920000f20000d1c00091c000f1c000a1c00081c000e14000b14000114000814000714000d18000918000c18000118000b0c00010c000a0c00050c0009080000080008080007080006080003080005100 2 1 16 (.L 14 0xa1c00071802811c11811c10011c01c80410012000011c02050411c5041001140202041142041001080 7 10) (.L 7 0xf0403c004100f0400000403c2041002041001080 1 15)), by decide +kernel⟩

lemma c1m4_0_1m4_0_0 : Ce 10 261 4 6 281032581477972 Gc1m4_0_1m4 0 2 :=
  ⟨17, 0x26557651375036582750165837606540754027443749764087442749276017491760, 0, 0x483092040, 0x0, (.X 85 0xf0803c30810ca2010032c00cc2c12cc3812cd28118c1c10cc1c12831813031811431810cc2012cc20100a3400031403452810ca14100a0c00c22810c23012cc08130e2811ce28100d1403491412852010c52013481411c81411841410c41410080c000614000314000510000920000914000c2c000e1c000a38000a34000934000f30000a30000e30000f04000100000a08000c08000008000a20000920000e30300e20000d20000c20000a1c000e1c000c1c00001c00081c000140000f0c00010c00020c00060c00080c00100c000f2c000e2c000d2c000c2c00002c00082c00072c000a140009140006140008140007140003140006100003100005100 3 7 14 (.L 20 0x12c00402c10002c02c70010010000012c00001c00070412c70410011c10011c00501c10432c10011c00074000032c00431c14031c12c70c10070c0 11 1) (.X 12 0x2851c10c51c12861c10c61c11461c100a1c00061c00071402831c11831c11431c10070c0 11 2 34 (.X 11 0x8c3c100f3003023c10432c100f0800002c00032c03cb0810022c10c22c10022c0 2 1 20 (.L 16 0x80c02070c10081c020c1c10080c01c330120c0c11cc0c100c0c00c130100c04030f04100f0403c2041302041001080 3 8) (.L 7 0x2c02c10010010000012c00020412c2041001080 11 0)) (.L 21 0x81c02031c11cb0c11c32c10080c00cb2010032c00ca2c12cc28128e2c100a30000e2c00082c00072c030b28138a2c120a2c11ca2c100a2c02822c10022c0 7 8))), by decide +kernel⟩

lemma c1m4_0_1m4_1_3 : Ce 8 1 2 4 280886550484018 Gc1m4_0_1m4 1 7 :=
  ⟨15, 0x543154211529743564205420642164355321432014387524732165246321, 0, 0x2c308b040, 0x0, (.X 67 0xc12c10081410081401402010012c00022c02802c10402c10802c100500000b0002801c11470012c70010012810082c100a0000092810050000091410070001c60012810c10072801c52812c52810012410063010071801ce1811cd1810063000082c000d30000638000d38000124000a0c000814000714000a14000314000a04000304000834000734000634000308000738000638000d38000330000630000d3000082c00072c00052c00022c000a240005240001240008000007000006000001000002000005100 11 3 15 (.L 8 0x31401400c10030000020c100308008b0c100b0c10032c0 5 3) (.L 18 0xd3003073410073400072800073002801c13001c100c0001cb00130b00100a00000b28100b00000a2c000c2c02832c13032c10032c0 12 13)), by decide +kernel⟩

lemma c1m4_0_1m4_1_1 : Ce 9 129 2 4 280955269960754 Gc1m4_0_1m4 1 7 :=
  ⟨16, 0x6435642174351438632043205320542015295421543153217524732165246321, 0, 0x2c308b040, 0x0, (.X 64 0xe28100a3803802810002802810013c12c12c10c13410c10c710100234000d04008034104034100034000e34100028000f04028f00134f0010403c10003c03c400100f1003c61013c510100e34000f1800063800061400071000031000061000051000000800070c000b0c00020c000b3c00003c000328000f28000f18000038000a38000638000b24000a24000f14000614000234000f34000e34000a30000b04000004000304000a040009200001200007100000100003100006100005100 3 0 22 (.L 3 0x32802800c10000c0 10 3) (.L 16 0xb3c000f1002c33c11033c10033c03c00c10000c000d0c10033403420c10020c00033c00800c13c00c13400c10000c0 15 11)), by decide +kernel⟩

lemma c1m4_0_1m4_1_2 : Ce 9 65 2 4 280955269960754 Gc1m4_0_1m4 1 8 :=
  ⟨23, 0x5246321752984211438642104228435642043201529652454207420542153216435742154318524832175247321, 0, 0x2c308b040, 0x0, (.X 160 0x28d54128d44155134101134045534128d2012815410002802810011070410083402d52010552013552012c55010455010013c00453c12c52010452013c52010153403c65413465410151800072c00070401875412d51c10551c101534054e3410554414130810c24c101538054b3813c50012c01410401410071801c41815472010072012c72010472010c72011881c10150402c05410405415511411d114140d2813cd2811481010002c00012c12cc1c104c1c10cc1c150a2c104b2810cb2811c84410103400053c00104c00054c00111400085000111420114c20084400081800084000081400032400081c000b28000128000a0c000e24200a38000834001134000a34000e3400071000051000152000151c000c1c00081c000850001544000844000744001500000800000700001100001518000818000c2c00082c00072c00150800070800000800164000151400081400071400141400111400001400021400024c00104c00054c000c04000804000704000004000b04001428000b2800012800083c00143c00063c00023c00103c00053c00133c000b38000a38001234000834001134000634001034000a34000f34000e34000c0c00080c00070c000b0c00020c00010c000a0c0001240003240008100007100006100005100001100 1 5 24 (.L 80 0x150c00d05410100c05454010c540101014014040154240100240114240101540054f40100040000a40101540040a5410100c040a0c100240040f08140f0010153c00003c00023c00103c001528000028001028000a3c000a0c05482810082814082813c82810c82810082805412812012810c128100128028504121100100144129104100744104744100528028b1410074404451c15471410071412c71410871410471410c71410003c00023c02153c10153c10953c12953c10153c03c554101014001514000714000b1400050c00051000080400110405411411c11412c11410c1141101141205041445041005040 3 21) (.X 21 0x50f0c100f0c03d30c10130c04c50c13c50c15052c10082402c12012412010c13c100b1400050c00080400013c02c11410c11412050415050413c5041005040 20 8 36 (.L 10 0x32402540c10140c00142400c1501241501014040048501248501008500 9 3) (.L 8 0xb0c02d40c10142c00140c02c85010c85010140c0008500 3 11))), by decide +kernel⟩

lemma c1m4_0_1m4_1_0 : Ce 10 321 2 4 281023989437490 Gc1m4_0_1m4 1 8 :=
  ⟨22, 0x6420742065245320542014387529842163211529542153216421843564354320742154318524832175247321, 0, 0x2c308b040, 0x0, (.X 156 0x4461c14462411c918134918100918024d18128c18128b18130b18100b1800063002ca18130a1814411c100634018134100a18010a04144128118128104c2c104d2c12944410c23813c14c11414c104d2411493410011c000634004d1c118734101428000128000734050d28104d2811ca3410cc28104c28108a30100a30134a3010143404c15013415010453c100134004034134a2c114b28100120004520124520100a1c028b1c10534413d14c12064411c644120500104014100a18020428118428114b10128b24110b2412841c13d244100814000e1400091400123c000350000938200914200b24000b1c000b14001118000918000614000a1000051000124400020c001550201154001150000350001104000304000b0400140400123c00113c000b3c000228000328000b2800012800114c00034c00154c00144c00014c000b24000a24000220000f20000920000b1c00091c001218001118000318000b18000118001018000918000818000718000238000838000200000100000a00000234000b34000a34000934000734000034000b14000f14000a14000914000814000614000e14000014000d14000330000b30000130000a30000630000b10000110000a100009100008100007100006100005100 9 1 23 (.X 27 0x31403c80c11480c100320020e0c10033802050c13850c13c54c10111400031400131403c50410050414411410c11414c114100b5005012c10c120100b0400012000011402c9041209041149041001240 5 15 15 (.L 17 0x143c05033c10033c00143c00c13c15013c10013c050b3c104b3c100b3c00c53c12c53c10453c104014100100000014000f140 15 20) (.L 17 0x13c00543c10143c05033c10033c00013c00d33c15133c10533c15113c10113c000f4c04453c10453c14c53c10033c000f140 15 1)) (.L 72 0x318018d0c10033403420c10cc0810020c00023000c80813080811853410cc34118c34100d30008030134030100030030800100220000320000800000830008a2010ca20100a20130a20100634000220000a2000080000073400112000111c020a4411ca4410c118134118130118100118018504101128000a20044528120528104a14118a14134a14100614018d14101114045314100614000a14001314000d1400051002811414c114134114110114144928118928114928118a24100918000114000a240009100189041149041281241101241001240 6 3)), by decide +kernel⟩

lemma c1m4_0_1m4_f0 : Ce 8 65 2 4 280886550484018 Gc1m4_0_1m4 2 0 :=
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
def Gc1_1_1m4 : List ℕ := [167167962173697]

lemma c1_1_1m4_0_3 : Ce 8 0 1 4 280886363837473 Gc1_1_1m4 0 7 :=
  ⟨17, 0x4286425341064105410541154216411421074255211351935217514721165146211, 0, 0x38308e040, 0x0, (.X 101 0xa38028438100e10038810100810010520100f0403c60412011810462c10011800401810402410081401853c120f14124a10120a1011ca10100f1400c52c10452c13cb1412883811c83810833413410c11c92c128b24118b24110b24114a3c100334000d30000318000118000314000114000e3000061000051000091c000838000a14000a10000b28000b24000a24000a20000920000b1c000a1c00091c00081c000b0c000a0c00080c000a40000840000740000a38000838000738000338000b3c000a3c00093c00083c000b04000804000304000b08000908000708000308000b18000918000318000118000218000334000134000e30000130000d30000b14000a14000314000114000614000900000100000600000b10000a100009100008100007100003100006100005100 1 11 17 (.X 7 0x90c00091800c124118124100904024b04100b040 6 8 3 (.L 42 0x33803870c10033801ca0c138a0c10073800c41c13841c100710000a0c01031c12870c10070c00c21c12900c11d00c10034000c24010070800100801c30814030810030800860c11c90810832410031800031002880c12480c11c80c14080c11880c11080c10080c02892010c9201189201109201009200246201008180 14 3) (.L 3 0x6100108181008180 4 6)) (.L 30 0x30800c70810070801c90810090800070c00832411c90c10090c024f0c10033c01cb0c13cb0c10030800cb08100b0c000b0800cd2c108d2c10033c00c13c10090c00c12413c904100b3400090403412c124b0413cb04100b040 2 3)), by decide +kernel⟩

lemma c1_1_1m4_0_1 : Ce 9 128 1 4 280955083314209 Gc1_1_1m4 0 7 :=
  ⟨18, 0x642535195410641054210519341035210428421054116411521174257514721165146211, 0, 0x38308e040, 0x0, (.X 127 0xd2c03452c12c81411cc20114c2013472011472013072012872010052c000720000c2002c81411c520130520100b2800052002c828114a20100a2002902012c12812850410401812101c13482c11082c114b2010451c10c51c10851c10052c014e2c101020020d40100114000538004014138014118d28110d28120d28128d1c134a40104c1410cc1411c530134a14100e0000c13810013811061c13471811471812871810061000011400102800033800071800074400053000050c000528000d28000b38000f38000d1c000704000d40000740000d18000718000d14000714000114000614000730000130000530000d2c00012c00013c000b3c000d10000710000610000b10000d44000744000644000d0c00070c00010c00050c000c0c000b0c000d28000728000128001028000628000528000428000328000138000b38000f38000338000100000600000500000d20000720000120000620000c20000b20000420000320000a200009200007080006080005080004080003080 3 7 15 (.L 57 0xd0c034b0c100d0c000b0c03440c12c40c100b1002ca1010ca1010042802c51012851010051000040c01421010c21010040801030810030803450c10850c11060810050c00032803480c11480c11080c12880c10032002060c12062810062000c51812051810851811061410061400060c00062801411810c11812811811412010c120128120100118000120018704120704100704004e1c10073800431c13831c11870c12070c10070c0 3 13) (.L 17 0x30800c40810040801060810060800040c00831811060c10060c01910c10110c00030801870c11070c14470c10870c10070c0 2 3)), by decide +kernel⟩

lemma c1_1_1m4_0_2 : Ce 9 64 1 4 280955083314209 Gc1_1_1m4 0 8 :=
  ⟨32, 0x35418410842804136410641165210428341075210541852074116425541185403425651454107410542152116211842535198521421035218514821175147211, 0, 0x38308e040, 0x0, (.X 222 0xb5c02c45c10171005c51010012000011800015802000411800415800415ce2810172400091405c124114124101700000014000e2005ce00114e0012003816554013894410404c119300100a04000a38004028138028100124000930004024138024130024141264125a4c10003800013810132015030414030412914c118d38158d38134e0c15033814033815033014033016515410194406524410003000013013813014c81810124002874814074810051001471010121c00071404c72c148b1c114b1c12842c10042c12442c11c42c120b10118b10114b1012c55c14c55c12055c11855c14d11c14911c138744101470001e70000330000a0c000a04000a38000e1c000334000e34001b78201b30201b34000d30000a10000010000910000210000710001734000b1c000b18000b10001314001714000540000b7c000b28000b0c000a0c000f0c00140c000b4c000a4c000b5c00035c00135c000b48001948000b04001f04000a04001404000304001704000b00000a00000f00001400001300000100000a38001438000338001738000138000b24000a24001324001224000024000b20001f20001320001720001220001e70001470001d70000e6c001368000968001408000308001308000008000908000808000334001734000e34001b34000b1c000a1c00131c000e1c001544000a44001344001244000e44000944001a4c201a44000744000b18000f18001718000818000218000d18001958001358000058000858000d58000658000b14001814000314001314001714000114000e14000814000614001614001540001440000340001340001240000140000e40000740001140000540000f30000330000130000e30000d30000b10000a100003100001100000100009100008100002100007100006100005100 6 3 16 (.L 46 0x30030f00100f0000003800003000001003c300138300130300110300100238100300000e0800021000020c13830811030810030800c608138608100f0c00021803c60c108318100f3003c63010063003011810031800011800ce18104e18130e18108310130d18100f0c000310000e18000d1803c60c11060c1043181383181083181343181003180 12 0) (.X 1 0x3180 8 14 14 (.X 28 0x5861411571817cb30110b30100b3003012c100c10030110101f3003017c100b04001f0400011002c80417c80415880411080413012010171801885c10172000012005883810ce2015ce20104e20130e20100e200 5 20 34 (.X 1 0x14140 8 3 16 (.L 77 0x131404c31410131400c04c11404c14d70010135c04c35c10035c10135c001314000b4c04c02c10035c000314000b0000003805c00c11400c12c30013830014c92c10092c101700000038000014000010000210100b4c000b7c001f3007cb30100b3002c430100c10000910130910100b2400093000091005c90c11490c12c32413032411032410034c00030000032400021004c20c10020c12420c11030810170000001400001002c80010c80015c80011480011080010002000030800021000022010c808110808100b0c00031000080800081802c80c14c80c11080c1083201183201003200 5 19) (.X 11 0x5031414031410003004c83010083010030000031400080c11480c1303201003200 0 3 3 (.L 5 0x131404c0141000140143001003000 5 19) (.X 16 0x54004141414143814140410140400143800141400143004c0501040501380501140501300501014000503001003000 19 20 32 (.X 13 0x3014c14503810103003814013014010014000534010130400134000544c14144c13144c10144c0 16 22 31 (.L 21 0xe58039158100e5800115800161400195820194003905814505811505816564010164004535814135810135800194004d0581390581150581656401016400 22 14) (.L 12 0x164004135810135800164004cc58140c581016300301581001580050581310581016400 16 22)) (.L 3 0x131401544c10144c0 5 19)))) (.L 17 0x30800c80810080802050810081802031810032000031800021402050c11850c10831410031400021400d4141094141014140 2 3)) (.L 55 0x171005c81010172000081005c32011032010031002050c11050c10035c05cb0c120b0c114b0c100b0c00031402c80c11480c10032000ca2015ca20100a5c00ca2c15cb28120b28100b2802d228100a48028948101224048824100920021324100a20021328100a4c00132402814c12414c11012010011002050411050410c11410011404c80411480412812010c120124120100120028e2010ce20104e20124e20100e200 4 23))), by decide +kernel⟩

lemma c1_1_1m4_0_0 : Ce 10 320 1 4 281023802790945 Gc1_1_1m4 0 8 :=
  ⟨30, 0x951904120520741005196425641104289411841152106410651475195411521162113521741135195421842542103514541034108514821175147211, 0, 0x38308e040, 0x0, (.X 206 0x3991c124f1c138f1c164f1c130f1c100f1c00076403ce1c164e1c100738038c1c10073001c430100c10030910100130030004130e4411d138104d28104040144040104e3c10593c10402c14402c141344100138001138004d38144d3811d52c10013400403414403410c250100b50164b50164f2c100910000c1002461013061012ca38104e28134e2810ce2812093011c93011893012c930101a00000168140544104a3c11ca3c12cf2812cf2413093c124c38100e30100044068144100144100918000630024718130718100728038a2411c928100b2010593814593810d93813ce64150e6412ce6411841c12471012071014464c124c28101a0c00064400126820121400111400151c000138001138000128000328000610000510000e64000e0c000e28001570001340001c6c00136c000030000e30000c2800092800152c00082c00142c00072c00071000051000093c000f04001a0400092000010000091c000f1c00011c00151c00081c000718000808001244001a44000144000744000644000938000f38000138000038000238001138000034000e34000f64000164000764001164000e64001570001d7000064c00114c001c6c00136c00090c001a0c00010c00070c00020c00110c000e0c00190c000850000050000250000e50000930000f30000130000830000030000730001130000e3000033000096000175420175020172c200f5c00075800092c000f2c00152c00082c00002c00072c000e2c00142c000c2c000f40000840000040001340000b40001214001114001014000928000f28000128000e28000d28000328000c28000b280009100008100007100006100003100005100 20 3 35 (.X 34 0x40b44100f6803cb68100f0400112c03cb04140b0416812c14412c13ca04100128004b2810012c000b2806832c10432c12832c12c86812c068168300101a2000000c00032c06832010080c12c80c14080c10080c00000c00032c02140c10140c12d40c1003500 16 11 16 (.L 14 0x140005a40101a4006834010014000034006914010514010d140101140004b40144b40100340000b400 16 1) (.L 13 0x1a40068340101a4000034006814010c140100140068f40104f40100f4003cb4010cb40100b400 16 26)) (.L 62 0xc1003081010081001032010031002090c11090c10083000090c03032012480c10080c00c22010080802030810020c024e0c108e0c100e0c00033002470c12070c13870c13070c10070c038b1c10cb1c11cb3013811c10c11c13011c13911c10d11c13111c10074401cb4410011c01cb0410072c004e2c11ce2c144e2c100e2c000c2c03812c13012c10012c00112c00432c14432c10592c11d92c14592c12d40c10192c02d46410d95010032c00195002d40c1643501003500 4 12)), by decide +kernel⟩

lemma c1_1_1m4_f0 : Ce 8 64 1 4 280886363837473 Gc1_1_1m4 1 0 :=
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
def Gc0_1m4_1 : List ℕ := [129767388074512, 129754502124032, 129806024835074]

lemma c0_1m4_1_0_3 : Ce 7 0 0 4 281432882631696 Gc0_1m4_1 0 3 :=
  ⟨10, 0x2509350435103509641554113511341825112418, 0, 0x143085040, 0x0, (.L 38 0x71001061c10061c00071001831c11031c10031c01c80c10080c02000c10000c00090c12020c11c20c10030800c00810090000012410000c02410c10010c10072010021c10090400010000080000090c00010c00031800080800000800081c00001c00021c0003043003100006100005100 4 7), by decide +kernel⟩

lemma c0_1m4_1_0_1 : Ce 8 8 0 5 281437446038800 Gc0_1m4_1 0 3 :=
  ⟨24, 0x751546116501460976097501365145013501651146512651261036103604610025000502510026093611351826112518, 0, 0x143085040, 0x0, (.X 103 0x3003410113413d134100d00000d4400113420004400034413c344100e28038328100328000e2402890c138324100c24024230100344000e0800023c00023002820c14420c12420c13830813c30813030812430810032800030800033000032402800c10800c13000c12400c100e4003944010000c00010c10040c13000810001000011010c110100818000718000614000344000310000304000110001218000e50000e0c00160c301604300e58001254000b20001738000e34000b1c00081c000d00000e50000e0c000e58001454001254000028001440000e08000008000a08000818001318000718001218000d4400004400034400024400033c00103c000e30000d30000730000030000330000230000b24000724000024000a240002240008140007140006140000040003040003100001100 15 14 8 (.L 14 0xd30034f30100f3003033c100d3c00103c300e40000d3c00033c040f38134e3c10ce3c130e3c100e3c0 12 13) (.L 38 0x714014b1c100b1401c82c11482c100b2002c72010081c01c520100b1c02c91c10071801462011c818100b24000b2000081c00081800061400071400072401cc24100c24030f24100f3003033c10033c00ca3c100a3c000f2402823c12423c10023c028e3c108e3c130e3c124e3c100e3c0 5 7)), by decide +kernel⟩

lemma c0_1m4_1_0_2 : Ce 8 4 0 5 281437446038800 Gc0_1m4_1 0 4 :=
  ⟨10, 0x7515460965114604461036094611451836113518, 0, 0x143085040, 0x0, (.L 39 0x71401c81410081400071402031411c31410031401460c10060c01800c10000c00c40010001000011010c51811432010c21410020c01820010c00810000c00010c10010c00031000030430070c00081c00091c00001800000400000800060800080c00070c00010c0006140002140001100003100 5 7), by decide +kernel⟩

lemma c0_1m4_1_0_0 : Ce 9 20 0 6 281442009445904 Gc0_1m4_1 0 4 :=
  ⟨12, 0x470456005711460086153709761146154711461837113618, 0, 0x143085040, 0x0, (.X 50 0x2c82811082812880010082800032800082820080002880c100320100b1401482c11060010081402031410032000081000c22011022010030000031810060c10831010020c00c00810060000011810030000010c10051000060c000220000b20000604000304000200000b00000800000100000b2800082800002800090c3009043009140003140008140007140006100003100005100 4 3 22 (.L 13 0xb1002c010100b1000001002c81010081010081002c5101205101005100003101143101003100 4 11) (.L 14 0x810020b10100b1002c01010081000001002ca10120a10100a10100a100203101283101000100003100 4 8)), by decide +kernel⟩

lemma c0_1m4_1_1_3 : Ce 7 0 0 4 281432882631696 Gc0_1m4_1 1 3 :=
  ⟨24, 0x510064015401040264153511541125112541651051010403540064182504650464004100354135043509340025092400, 0, 0xc3083040, 0x0, (.X 269 0x2800092810122804832810092800032802462810c62810062802871810071801931c10022000852012871410081400071402041411c414120510100214001014000114000814000714000510000f1420063c00051001843c114f10100f1001093c12872410131c01c44c11c41813c41814c61010091c00093c01d12413d12411004c10080000094400090000130002404412510014d10010110000131000061000044414d11011911012513c128e18100800000c20128c2011c22410022400111c00111002510811c24411024410131001c24c11024c14c60814460811500411833813900c100c00000d3010024400814411c144128e0c100204008604100e0c03860c10100c04120c10140c00d25010024c00924c11d24c10024800144800134800121c00120c00031800864815064814c64811c64810c64810521810d218100144000e1800121804460413811814811810011804c600144600104018100944044624138d0c10031805110c11910c100f1001801013c010104c1c15114814d14811914810093c000918025418118210124b1c118b1c145204138d40128d40100d00038d0410013412400811020013810c15172410d240105048128b0811822c101034000134000d0c000130000c00000e30000d30000830000c1c000c00000b1c000810000710000510000e04000130000e34000d3000022c00021c000210000200000010000e4000100400103400101400104800014800021800091800000820001800144800144400124030124400110c000710001418000b18000718000224001458000e40000e04001004000e34001034000134000220000e30000d3000083000145c00095c00024c00144800104800014800134800024400144400014400134400124400165400022c00092c00082c00021c00091c00081c000c1c000b1c000e0c00100c00010c000d0c00120c00110c00150c000200000900000100000800001300001100000218001418000918001318001218001118000b1800071800001800093c00113c00003c00063c000214001014000114000814000f14000e28000d28000828000c28000b280007280002100009100008100007100000100006100005100 10 8 10 (.L 16 0x10280401281001280052281010280405281045281001280012280042281482281002280005280088281148281008280 10 16) (.L 10 0x510014a10100a100100281000280005280008281148281108281008280 4 5)), by decide +kernel⟩

lemma c0_1m4_1_1_1 : Ce 8 8 0 5 281437446038800 Gc0_1m4_1 1 3 :=
  ⟨23, 0x46114500610175187515460965000503750061002604651126112518451851000502650175013609350026092500, 1, 0xc3083040156205289, 0x4200, (.X 52 0x1cb2810111c01cb44100a1c01c12810011c00401c12542812142810142800143c000f38001038000f3800105400143c00091c00081c00005420070000142800012800061c00061000051000115800112c00162830162c001428000128000b2800142400142000105400143c00133c000b48000634001114001038000f38000d30000b1c000a1c00061c00091c00081c0001000007000006100005100 7 8 2 (.L 8 0x91c01ca24100a2400000055912010112004472010081c0 7 9) (.L 3 0xa2002872010081c0 8 10)), by decide +kernel⟩

lemma c0_1m4_1_1_2 : Ce 8 4 0 5 281437446038800 Gc0_1m4_1 1 4 :=
  ⟨22, 0x2500650026046100451875007518251805036101261151000502651146117515750165014609450036093500, 1, 0xc30830401474452ce, 0x4200, (.X 88 0x2480410472410090c02470c10091c00031c024a1c10ca1c100b28000a1c00090400012002c12811c128124a04120a04100a04004028100a0c02860c138c2c10060c01840c12872c10c624144a2410c81810472012881c12481c100b30000d30001034001440001034001408000d30001508201528000a38000a44000a0000062400092000091c000b30000b1c00011c000a2400122400080c00072c30081c000628000b28001528001408000a3800144000124c000624000a24001224000a44000944001034000f34000a00000914000b30000e30000d30000b04000004000620000a2000092000012000080c000b1c000a1c00091c00011c00081c00031c0006100005100003100 17 9 2 (.L 3 0x11040049441009440 1 17) (.L 8 0xa38028b38100b3800000050111c01c34410110c00c9441 14 10)), by decide +kernel⟩

lemma c0_1m4_1_1_0 : Ce 9 20 0 6 281442009445904 Gc0_1m4_1 1 4 :=
  ⟨27, 0x371186155709860176010603861871018704860056007600270471000602571147112711761156182618260061004709460037093600, 1, 0xc308304014b1c5246, 0x5200, (.X 66 0x910024110110a24100110004010101810010860110b28105a2411082c11932410094c00154c00154400113c00103c001544000c10000710000610000010000540200500200510000c5c00182000175800154c00094c00103c000c10000b28000a24001a24000b60001a04000904000c5c000b28300b68300b24300b2000192000182000185800175800154c00094c00155000131800124400010000123c00113c00103c000c34000e34000c10000b10000a100009100008100007100006100000100005100 7 11 5 (.L 11 0x71001d810101810060b10100b1000181c00071001072c160b1c110b1c100b1c0 4 7) (.L 4 0x6100109181009180000005 4 6)), by decide +kernel⟩

lemma c0_1m4_1_2_3 : Ce 7 0 0 4 281432882631696 Gc0_1m4_1 2 3 :=
  ⟨20, 0x35092511640135116415410051016418541135045400540164000403650425045100340024000402, 0, 0x482012040, 0x0, (.L 95 0x1018040118101018000118040018104018100018001118101118018544101114044814100814014720101000001004000240104240101008040b08118844120614100b0802ca0810081c02061c100b2802c028114044100b40104b40120d1810002802820011820011420012c00812810010810012c004140004100834000818000d1800111800101800011800060800071800091c000908000a08000a04000108000b00000008000718000608000614000108200e04001100001118000d1800011800083400084400084c000d48001048300b40000e00000b00001100001000000b3c00091c000e04000b04000004000a04000d18000c18000908000b08000008000a0800010800091400081400071400061400021400000c00040c0 6 16), by decide +kernel⟩

lemma c0_1m4_1_2_1 : Ce 8 8 0 5 281437446038800 Gc0_1m4_1 2 3 :=
  ⟨23, 0x61002604750175155100361126116501461165114609251861017604750075180503451865004500350025000502, 1, 0x54201504014e14540b, 0x4200, (.X 133 0xd18100118134118100118000d18004018134018100018001418101418018950100950050f2410093c02483c124250100f2003c62014012c12c100140004138d00140d00130d00100d44104d4410533413c62411820010031410404c10020c13ca18150a1814d204135204108050128f50100108150108100a3c000a18000f18001118000218000118001418000818000810000918000818000d1800021800040c00020c000204000a1800010820010c20120400002c000250000150001418000a4000114000102c00004400004c00000800003800004800040c00012c00003400004000000c000050000150000e44300e40300e34000d40000d30000118000d18000014000a3c00093c00005800165400092000004400004c000048001348000910000810000008000908000038000004001304001204000204000050000a50000f50000250000150000034001134001334001234000e34000134000040000a40001140000d40000f30000e30000d3000002c00012c000a1800091800081800071800000c00050c00040c00020c0 17 0 26 (.L 25 0x530014030100030030e00100014000530000038000e14130e1410053810053800000040102c02c14010014004110410110400424410404012c0401011080411001080441040441000440 12 5) (.L 3 0x11180180441000440 6 17)), by decide +kernel⟩

lemma c0_1m4_1_2_2 : Ce 8 4 0 5 281437446038800 Gc0_1m4_1 2 4 :=
  ⟨21, 0x751575012500510026114611751861012604610065007500050376044604651165014609450035000502, 0, 0x542015040, 0x0, (.L 95 0xf2002003c10003c00023c10022010023c00022003c50812050810021400861410052011412010012010052000080401402010402010002000132010132002074c10131c04c41c10041c01c91011c04c12044c10061401411810042401082411400812020011c20010810011400410053c11081c104218110d20100220000420001320000520000920000f2000081c000804000434000d20000920001034000200000a24000500000f4030053c00130000020400060400132000052000080400021800022800044c000214001414000200001300000500001208201204201244000044000a2400043400103400053c00003c000e20000d2000002c000c2c00021c00041c000a1c00091c00081c00020400060400050400000400040c0 8 15), by decide +kernel⟩

lemma c0_1m4_1_2_0 : Ce 9 20 0 6 281442009445904 Gc0_1m4_1 2 4 :=
  ⟨25, 0x7101570986188601060336182704260071006100561856007601271157117611471137118615870476008600460036000602, 1, 0x60201804014a3851d3, 0x5300, (.X 155 0x950124150100150101424001404024050104050101400001550101550050554101514054c14114054100530030314100c0c03140c118d3811823411800810810012c00412000411c00410090402520412c04c11c04c10014c101718018c5c15585013185012c60012060011c60010801813801815c91812c91812091811c918160c54101224024f4810123c00504813d04811892810140000050000404013c04015100011500014055013141410183000185000155000143000142000140400140c00040c000234000d1000020400123c00110820113420110420113c00020000090000003c000018001550001414001424000c18001440000540000b00000b20000020000b1c00001c00081c00140c001500001000001854001850000234000e34001414001830001530000530000c5c00182c000b4c001728001240000540001424001724000b24000a2c300a20300a1c300a24001458001500000200000e00000b00001300001000000900000b20000920000020000b1c00091c00001c00081c000d1000051000120400140400020400130400100400090400000400123c00113c00103c00093c00003c000218000e18000d18000c18000b18000a1800091800001800081800071800050c00040c0 8 2 15 (.L 5 0x14200500201000200002201002200 8 20) (.L 21 0x1718018e5c100e5c000e1805ca38118a38118e28100e2800000040131c01cb4c100b4c04c12c14c11c100b0400070402c80411c8041008040042201002200 6 23)), by decide +kernel⟩

lemma c0_1m4_1_f0 : Ce 7 4 0 4 281432882631696 Gc0_1m4_1 3 0 :=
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

def Gc1m4_12m4_1 : List ℕ := [129767388074512, 92405466518032, 129803055321857, 92405466518032, 134375886848529, 134374529028864, 92418351383312, 134185566130961, 134152548589824, 134186891476994]

lemma c1m4_12m4_1_0_3 : Ce 9 1 2 6 281442027337266 Gc1m4_12m4_1 0 5 :=
  ⟨10, 0x4729573057245729763186355731563847314638, 0, 0x2c308b040, 0x0, (.L 37 0x61401481810081800081401832011432010032002070c10031c01c00c10030000c90010090000012412020c11c20c10030800c00811c20010032410030002410c10010c10090c00090400030400081c0008080007080003180001000007000002000003043003140006140005100 5 6), by decide +kernel⟩

lemma c1m4_12m4_1_0_1 : Ce 10 33 2 7 281446590744370 Gc1m4_12m4_1 0 5 :=
  ⟨11, 0x48295824673868315735973587315831573848314738, 0, 0x2c308b040, 0x0, (.X 39 0x1832010091002022411022410032000021002020c12430811830811030810090c00030802400c10800c11830010030000010c100a0c100a0000c128100128100a0c000318000a0400030400092000090000010000080000090800080800000800070c3007043007100003100006100005100002100 6 3 25 (.L 13 0x6000009181009180006000242181002181006080244181084181006100003181103181003180 0 6) (.L 14 0x6080089181009180240181006000006080248181008181088181006200203181083181006000003180 2 6)), by decide +kernel⟩

lemma c1m4_12m4_1_0_2 : Ce 10 17 2 7 281446590744370 Gc1m4_12m4_1 0 6 :=
  ⟨10, 0x5829682997358731682468306831673858315738, 0, 0x2c308b040, 0x0, (.L 35 0x61001881010081000061002031011831010031001050c10031401400c10c41410030000c90010090002410010c21010030800c00811420010030000010c1003240003200003040009040002140003043003180008180007180002000001000005000002100005100 4 6), by decide +kernel⟩

lemma c1m4_12m4_1_0_0 : Ce 11 81 2 8 281451154151474 Gc1m4_12m4_1 0 6 :=
  ⟨11, 0x592968357931a8359831783869246931683859315838, 0, 0x2c308b040, 0x0, (.X 41 0x41801821011431010831010021800831810040c01000c124300100300000a0c100328114324108324100a0000012810050c01021410c21410030800c00810030000010c10051000090c00010c00012800032800050800040800091800031800080430080c3008180007180002180005000004000001000002000 3 9 28 (.L 14 0x40001090010042401022410090800090001052410852410052410052401432410832410090000090c0 0 4) (.L 13 0x90000042410042400090001022410022410090801062410862410091801832410032410090c0 0 9)), by decide +kernel⟩

lemma c1m4_12m4_1_1_3 : Ce 9 16 2 6 281442027337266 Gc1m4_12m4_1 1 1 :=
  ⟨20, 0x17304724762157295731863576314731732087240730862173211731062207241729163807290638, 0, 0x543095040, 0x0, (.L 67 0xb1802d31811834c100b1801812c100b0402c20410130c00020401814c10c14c10930410130400020404c904108904100904004a2410092802402810002802810014c11811830410404c10802410402412450010c24c125308100604000718000014000928001300000c1c00091400081400094c00084400132430132c000908001308000b08000900001300000200000b48001140000f30300f34000e34000c1c000718000b04000004000a0400060400091400081400001400020c00070c00060c00010c0005100 6 11), by decide +kernel⟩

lemma c1m4_12m4_1_1_1 : Ce 10 34 3 7 281446608570179 Gc1m4_12m4_1 1 1 :=
  ⟨19, 0x834084007321834184058342840174527318430173198349731683987311839174808390748, 0, 0x603098040, 0x0, (.X 73 0x2c82813c828128804100a20000828200120000920004e2013ce20124e20100e28000e20028338120338100b24024e2c13832c10ce2c100b38000e0c000e2002c13810c13812013813ce04100e0403910410110400474410111c04411c10403810c238104044101044101000001138000e0000114000111c001000000c44300c38300930001138000b0c001140001048000b04000304001018000b28000328000128000e3c001100000e00001000000100000e24000f24000e08000308000934000930000b20000320000120000a2000092000011c0006100005100 15 14 12 (.L 13 0xb3c02c13c100b3c00013c02c83c10483c100f2002c93c12093c100f24004e3c124e3c100e3c0 15 11) (.L 14 0xf20020b3c100b3c02c13c10013c000f2002ca3c104a3c120a3c100a3c028e3c120e3c10013c000e3c0 8 15)), by decide +kernel⟩

lemma c1m4_12m4_1_1_2 : Ce 10 33 3 7 281446608570179 Gc1m4_12m4_1 1 2 :=
  ⟨20, 0x97456839873197310834073208402840583484305841874168412841843198342839274818391748, 0, 0x603098040, 0x0, (.X 55 0x28404130010100638018138100010000e0401010013800410c230118030104030100600000118110118118304130d38100604000610000614000524000c38000d3800003800072430081c001038000c08000c3400084c001044001244000c00000200001038000d38000f38000038000c34300c28000228000b28000614000604000004000a04000610000a1000011000052400081c00020c00060c00050c00010c00040c0 0 12 25 (.L 18 0x628028c18118330100628018128100a04028204100c0c00020400c130108c04100c18000c04018e30104e30100c38038030100c000 10 6) (.L 22 0x628028c18118330100628018128100a04028204100204008c04100c18000c04000c0c01843010443010c430100c10008030118030104030110030100c0c000c000 10 6)), by decide +kernel⟩

lemma c1m4_12m4_1_1_0 : Ce 11 69 4 8 281451189803092 Gc1m4_12m4_1 1 2 :=
  ⟨25, 0xa85539512951394998517951a841a949084269511950095039506944a9449541984179492950954029442949285819491858, 0, 0x6c309b040, 0x0, (.X 83 0x40d28114a0c100a3401802813402814002810002802810010014000404010c61010461015801810401815835411835410c218110954101034118d40100e3410160000015811072411081c101604001758301724000954000a3400093c000040000640000d4000133c30144c00081000093c00124000061400051000172400160c00003800030800122000146000032800091c00081c001754001654000954000354000018000218000034000e34000634001604000004000304000a0400150400144c000040001240001140000d4000093c000314000c38300c18300c34300c14000b14000a140006140009100008100007100006100005100 6 3 12 (.L 10 0x140040604100640004a18140a18100a180006040283181043181003180 16 1) (.X 13 0x1065410161401465810031400161800151800060401460c11060c1583181543181043181003180 4 6 15 (.L 13 0x161005811010161000011005831010431010031005851010c5101005100046101146101006100 4 22) (.L 14 0x31000d61010161005811010031000011005951010d51010551010151000c6101546101001100006100 4 3))), by decide +kernel⟩

lemma c1m4_12m4_1_2_3 : Ce 9 1 2 6 281442027337266 Gc1m4_12m4_1 2 5 :=
  ⟨18, 0x863557244724163856207620463546205320872476314731573176214760572963204729, 0, 0x601098040, 0x0, (.X 141 0xa20000a3c03c72810072802901c134508100740040d1c100d1c00074003491c14091c10472413c724100d2400092000072401c02410072400092000090002c624120624100624100624024218100218008118100d1400811413411410060400050400070001800411400411c10010032400c02410490010090000022410022403410812810812410810020400010000840410040412400810090000401412450010401811c60010073c01c13c12413c100110004210124a4012c508108a3411ca34128d40124d4013470810851810451812451810061410812811c12810051c10471412cc34100600000b14000614000500000718000518300714000d24000d3000022c000c2c00021c000d1c000b1c00111c000d40000218000b18000718000d28000728001028000214000b14000714000614000204000d04000704000604000a34200a04000504000210000110000b0c00100c000224000d24000b24000724001024000624000a24000524000124000a3c00013c00033c00093c000138000d20000c20000b20000620000a200009200002000007000006000005000001000004000003000 9 11 9 (.L 18 0x100c040a0c100a0c028f0c10033c03c10c10100c00010c04090c12890c10490c13c90c140d24100d24000324034b2410cb24100b240 3 16) (.L 18 0xb2802822c100b2800872c12872c108b1c100b1c008d2c11cd2c128d2c100d2c03482c12882c10022c000b2000892c12092c100b240 10 11)), by decide +kernel⟩

lemma c1m4_12m4_1_2_1 : Ce 10 33 2 7 281446590744370 Gc1m4_12m4_1 2 5 :=
  ⟨14, 0x18298321682947386738173887214831683197358731582973204829, 1, 0x6c109b0402c524b18a, 0x6400, (.X 39 0x604018004104518100004000b0400070412c70410070400421c10422c128c18124c18104018104314100c18000704000d30000a30000930000018000518000c1800022c00052c00021c00001c000b1c000204000a0400000400090400050400080400060400070400051830050c00010c00040c0 11 9 26 (.L 5 0x918018124100904004b2410092c0 6 9) (.L 6 0xa04004628100a18000000514b2410092c0 1 10)), by decide +kernel⟩

lemma c1m4_12m4_1_2_2 : Ce 10 17 2 7 281446590744370 Gc1m4_12m4_1 2 6 :=
  ⟨13, 0x8721683147386738182948311831173887319735682973205829, 1, 0x6c109b0402cb24b1ca, 0x6400, (.X 36 0x2861c12461c10022c01cb0410812c10012c00402c100004000204000c04108c04100c0400423010442c100718000030000c08000004000a04000c0400090400020400011c00011000002c00022c00012c00072c000b1c30042c000a1800091800081800071800011400040c0 2 9 26 (.L 5 0x91c01c1241009040042241009080 7 9) (.L 7 0xa04004728100a1c00000050092c02c2241009080 1 10)), by decide +kernel⟩

lemma c1m4_12m4_1_2_0 : Ce 11 81 2 8 281451154151474 Gc1m4_12m4_1 2 6 :=
  ⟨14, 0x48381929793149317929982118389831a83593217838692983205929, 1, 0x78109e0402cb0cb28d, 0x7400, (.X 36 0x12802800410462810000400012400080412480410012000422013442810c42810422410042800010c000434000004000d04000108000b24000224000430000b28300b1800011800002800042800012800062800002000012000022000092000011c00061400040c00010c0 3 9 28 (.L 6 0xd04004a34100d2800000052c90c10090c0 1 13) (.L 5 0xa0c02810c10010c00490c10090c0 3 10)), by decide +kernel⟩

lemma c1m4_12m4_1_f0 : Ce 9 1 2 6 281442027337266 Gc1m4_12m4_1 3 0 :=
  ⟨30, 0x173107248635632006380622472417307620462057241638562007307320573147318621732176317621472957298620172907318638072987240623, 2, 0x61a1d8688545495099, 0x54021001, (.X 256 0x1a1c068a1c11533c11db60101b1c01ca6c15c01413c01416ce34168e34124e34160e3411ce3411414c14130416da50161a5010481c10081c13d06016da44161a4411535c10135c14174c10170400013c05c60413c604141648114210104b20100b2012000411c00414c100161a5c12c96c15123c14523c10174805da48151a48145a4814994014186414d15015d444148f5c140f5c16c91c11401811001810801815c60013c60011493012c93012893011c93015d51813d518138d2016d830129830141830124c60124b1411cb1410452c10052c16ca38168a38124a38160a38100e00000500000d00001400001a00000400000b0000020000080000110000070000061400060800060000014000054c001304000520000804000530000654001b60001840001640001700001300000100001100000f00001344001444001400001a44001a00000d2c00042c000b24000b20000b04000b1c000d20000e60000e20000a1c000a00000d60001460001960001a60001260000a60001844000c6000150400154400184000164030163c00063c00153c00123c00183c00103c000600000400000e6c001718001714000614001754000654000e34001b34001750001b50001b3000174c00054c00154c00144c000e68001768001b68000d68001444201468001648001448001948001a48000510001d10301d2c00052c000d2c000c2c00042c000e34300e28001b28000528000c28001a28000e24001b24000524000d24000c24000b24000a24000e60001b60001c60000d60001460000c60001960001a60001260000a60000960000608000508000408000e20000520000d20000b20000920001704000604000504001504000d04001404001304001a04000b04000a04000204000804001744001b44001544001444001344001a4400124400184400174000164000134000194000124000184000173c00163c00063c00053c00153c00143c00133c00123c00013c00113c00103c000e1c00051c000d1c000c1c000b1c000a1c00091c00081c00011c0006000005000004000003000002000001000 7 27 9 (.L 89 0x240040c08100c08008430100c10030610100610010218100608009018100640000240018140108140100140018130140c04100c04031b04100240041908101908000000501b0406cb04108564100b0400582c101804004a60100a04060c28104c2812c56c10456c101b14000c28000c0406cc14118530110530128530108530104530100530031814165814149814101b2c014b30110b3016cc2c160c2c100c2c00056003182c114b60100b6002cd60100d6001486013486012c860101820020e60100e6003876011476013476012c76012076013896011496013496012c96012896012096011c960100960061b2411473012c730160c1c100c1c00181c02476c131b1c161b1c101b1c0 16 2) (.X 27 0x8540101804060c04101800001000060c00140c00100560000540060c14140c14104530100530100530031b14100c00031b00100c04031b04101b14001b04001b0001476c10476c10076c101a1c001b1c0 15 18 21 (.X 27 0x4060101a0400406816da00161a0016ca00168a00160a00101804001b00001a00000a0000406016d800169800129800101800061000101000000240100240041908101908000000500548014f4810123c0 8 26 9 (.L 56 0x1800061100101100045b00101b44044e6c100e6c101844044e60100e60100e6c000e6006c038160038100e44000e0004543810143814546c145460144d6c100e50001b50038d5016cd5016d80013405016140010140006d800151800134150100150101404051804101460050d60104d60144d60100d60101b34000d6006c034160034138d00100d50000d04000d44000d00051a34105a34145a34101a34100d68034868101a200 0 24) (.L 7 0x1a1c01ce68100e68001a1c038868100004401a200 7 26)) (.L 48 0x56000054006171414171410171400056005d21416121414121415c54810054800000040190806500810024000814010014004180410180400556010156005516010184405536010536014536016105c10574010136004d46010174000146004185c15576015176014d76010576014576010176005cf60154f60150f6014cf60104f60144f6010183c06123c10123c0 24 5))), by decide +kernel⟩

lemma c1m4_12m4_1_3_3 : Ce 10 32 2 7 270451474466610 Gc1m4_12m4_1 3 1 :=
  ⟨16, 0x8320183008301735982448241831072208249721682987211829173808290738, 0, 0x603098040, 0x0, (.L 94 0xf2803cc28100c28030928100a24028224100224008e24100c3c03ce30138330100c0c000e2400ce30124c38124a08100c2803032812432810c128100228000a0402810812410812820410032800022800ce28108e28100c38000338000e28000e2400020403013810c138128138124138108e04100e04000204038d04108d04100d04028b04134b04100b3403402c100b0002c10013800413400410083410883410c238138f28108f28130304124304108e34100800000808000b34000834000e34000818000c0c000800000038000e34300f38000808000308000f08000e08000b28000328000f28000e28000834000034000e34000234000c24000324000c04000b04000304000004000a0400090400081c0006100005100 10 15), by decide +kernel⟩

lemma c1m4_12m4_1_3_1 : Ce 11 66 3 8 271555567327299 Gc1m4_12m4_1 3 1 :=
  ⟨24, 0xa9391941294059347941a83198310832194009409430a9342939793919345941294194319841a8451939184809390848, 0, 0x6c309b040, 0x0, (.X 98 0x24e0c134e0c124f2c10033803800c100b3c00033400030002c33c124f0c134f0c100f0c124a2c10030000c100100f0c000f0410c13c10013c03ce04100138004c38134c0c100e3003813012c23c10c23c104f2415832c10832c10403812862c12462c104f3810403c101038125128100e30001604001038000758300718001000001048000f00000f34000934000944001244001038000f38000d38000b18000a1800081800105c00160400162c00012c000b2800160c00010c000b0c000a24000f24001048000f0800030800153c301538301534001434000f3400033400093400132030054c000a44000944001244001000000100000f00001038000f38000938000d38000038000b1c000130000330000d30000b18000a180009180008180007180005100 9 3 13 (.L 3 0x9340343241003240 13 9) (.L 12 0x32400d624101624058124100124000324058b24104b2410cb24100b2402c3241003240 9 3)), by decide +kernel⟩

lemma c1m4_12m4_1_3_2 : Ce 11 65 3 8 271555567327299 Gc1m4_12m4_1 3 2 :=
  ⟨22, 0x794109340832294009400939a83179399831a845943059345941984129819431a93429412939284819391848, 0, 0x6c309b040, 0x0, (.X 77 0x841c14d11414801c10021000881010081001012010001c00130400080401c10014c00412000410054404c01414801414401410001401500010100000014010404811004812091010c24810001001c40410011010431014914c10134410011000004c00054400061000134800091000134400124400091800004c00133c001014000920000020001524301520000048001244300b4800001c001350000808000b08001208000708000044001344001244001004000004000804000704000f34000e34000830000b2800091000061000081000071000011000060c00050c00020c00010c00040c0 4 18 12 (.L 10 0xb0802c708100b1c00070802d21c10921c10021001c4481092101012100 2 11) (.L 11 0x54801534810134804c14810054800120401434810434810120c00c4481012100 18 5)), by decide +kernel⟩

lemma c1m4_12m4_1_3_0 : Ce 12 133 4 9 272659660187988 Gc1m4_12m4_1 3 2 :=
  ⟨19, 0x29553a49b9418a49a9410942ba492a44ba440a503a502a500a496a44a5402a4929581a491958, 0, 0x78309e040, 0x0, (.X 59 0x34928100a2402412811060c12400414472c10472c10c72c100d0402803410403414834411c34410002800062811c628110a1810c21c10001800011811c11810401c11c934100d24100a24000d24000b1c00001c00021c000034000734001034001244001204000004000a0400110400120c00020c00110c00010c000a18000118000318001038000f38000024000724000d24000d30000b10000a1000081c3008243008100007100003100006100005100 1 7 7 (.X 16 0x2c74410074400031004431c12c70c11070c10121001074811c34814434810c74810121c00070c04811c10c11c1007040 7 11 15 (.L 14 0xb0c00d22c10122c04812c100b04000b0c04912c10512c10d12c100b4404472c10c72c100b04000b1c0 3 11) (.L 13 0x1204048b0410122c000b0404832c10432c100b0c04842c10c42c100b1000472c11072c100b1c0 1 18)) (.L 7 0x734034a1c100a1c00073402811c13411c1007040 13 7)), by decide +kernel⟩

lemma c1m4_12m4_1_4_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 4 6 :=
  ⟨7, 0x5720472073201738682458249735, 0, 0x542012040, 0x0, (.L 12 0x60001820010020000010810021800020400020000060000010000051820041400040c0 0 6), by decide +kernel⟩

lemma c1m4_12m4_1_4_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 4 6 :=
  ⟨7, 0x582048208320183869245924a835, 0, 0x542012040, 0x0, (.L 12 0x60000021810000800010810060000010000060800010800000800051820041400040c0 0 6), by decide +kernel⟩

lemma c1m4_12m4_1_4_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 4 7 :=
  ⟨7, 0x682048208320183879246924a835, 0, 0x602015040, 0x0, (.L 12 0x1801820010000800010810000400000800010800001800021800051820041400040c0 6 0), by decide +kernel⟩

lemma c1m4_12m4_1_4_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 4 7 :=
  ⟨7, 0x49209320193869207a246a24b935, 0, 0x602015040, 0x0, (.L 12 0x30000c20010020000010810030800060c2006140005100002040003000002000001000 0 3), by decide +kernel⟩

lemma c1m4_12m4_1_5_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 5 6 :=
  ⟨3, 0x682497355824, 0, 0x541092040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

lemma c1m4_12m4_1_5_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 5 6 :=
  ⟨3, 0x6924a8355924, 0, 0x541092040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

lemma c1m4_12m4_1_5_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 5 7 :=
  ⟨3, 0x7924a8356924, 0, 0x601095040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

lemma c1m4_12m4_1_5_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 5 7 :=
  ⟨3, 0x7a24b9356a24, 0, 0x601095040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

lemma c1m4_12m4_1_6_3 : Ce 10 32 2 7 270451474466610 Gc1m4_12m4_1 6 1 :=
  ⟨8, 0x17380738183048248320182908290830, 1, 0x68201a0406021d8046, 0x1003, (.L 19 0x50801470810070800000040060400401810050801410810050400801410401410051c00020400050000060000010000050030050c00040c0 2 5), by decide +kernel⟩

lemma c1m4_12m4_1_6_1 : Ce 11 66 3 8 271555567327299 Gc1m4_12m4_1 6 1 :=
  ⟨10, 0x848184819402940083294305934193909390940, 1, 0x74201d0406c221b049, 0x1003, (.L 21 0x22000000040022000872010021c01c10810011c00801c10401c10090400402410090000020400000400001c00081c00060030061c30061000001400040c0 8 2), by decide +kernel⟩

lemma c1m4_12m4_1_6_2 : Ce 11 65 3 8 271555567327299 Gc1m4_12m4_1 6 2 :=
  ⟨9, 0x294028489430593408480939293919390940, 1, 0x74201d0406c21db0c4, 0x2003, (.L 21 0x70800000040070800881c10c11010040401000410080802010810080400802010402010080000080030081800081c0006140000100003040000040002040 2 7), by decide +kernel⟩

lemma c1m4_12m4_1_6_0 : Ce 12 133 4 9 272659660187988 Gc1m4_12m4_1 6 2 :=
  ⟨16, 0x3a506a4409583958b9418a49a9413a49a540ba440a4909420a442a491a490a50, 1, 0x80202004078831e14d, 0x3003, (.L 39 0x71001c81010072000042001cc20110c20100c2000000041c52011c61411c01010053401403410011410043000001c000730000010000710000430000f00300f1c000e1c00051c00001c000010000b10000034000730000430000b24000a2400052000072000051800071800050400000400040c0 4 7), by decide +kernel⟩

lemma c1m4_12m4_1_7_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 7 6 :=
  ⟨28, 0x5829673808241829872168291830173868306824832008308720473557355824672048244720873197217320572007229735683198245831, 0, 0x601098040, 0x0, (.X 199 0x14b38114138100e2c038d2c114b3410013803800410400c10c60410011800000c01830410010c10010c00580c10180c00c76010181c06011c134b1812062c100b34001a3401803412c034114034168034100f30160f3012061410c61410124c16031c10011c00571c16171c168e34118800150a4810080c16080c100f48100b14101428051128100e68000b68138b68134b6815c80411c80411880410c80416165c100b24100048000b48118b48114b4816022015080816025810065801885815085814d21411854816123010002c000f2c138f2c134f2c12c65012865012041c10c41c10180802020415c20411c20410c20416010810013c16013c104008101848000b48000b14000548000c24000b2400052400181c000f04000f60000f30000f2c000f4800003800026c00066800062800092c20091420062400081000040c000710000440000f04000100000f60000160000060000120000020001820000108000008001808000200300808000f30001830000c4c00015c00185c00085c00025c00081c00021c00171c00006c00026c000f38000138000038000118000018000818000f2c00082c00062c000114001814000814000c14000614000b14000850000250000650000b50000f48001848000c48001348000648000b48000548001368000668000b68001910000810000710001858000858000258001758001540301544001344000644001444001244001328000628001228001128000440000f34000034000834000e34000634000124000c24000624000b24000524000a2400000c00080c00020c00070c00060c00050c00040c0 5 24 14 (.X 71 0x964c15944c124a4c10135005114c10135800134400132805064c15864c14464c12864c14d24414d25010131804da18150848100668068d18100c3800133803053814c538100e14000634038d1411853410053404852013481414d218120648150648144648100814000648001448015220118848150848118834100848000834048b20134b20148b5010082c000b5002022c15022c10002403050014c50012450010022c00001402c5081002141000300002301001241002300098301245041001141001140002140305601058141098141018140 19 0 16 (.L 7 0x26c00936c10024c00136c00804c16c04c10004c0 27 2) (.L 14 0x1324024c4c100c4c03054c130e4c114e4c10133800131400132403004c13804c11404c12404c10004c0 9 19)) (.L 13 0x21400811410011400431410021400050c00801410c01410001400181410981410d8141018140 5 2)), by decide +kernel⟩

lemma c1m4_12m4_1_7_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 7 6 :=
  ⟨24, 0x9240930193093204924a82119297929982193217838a8355820482008221838983179314838493183206931a9245931, 1, 0x6c109b0402c634b105, 0x7400, (.X 123 0x4030100c0000013013030410010c11010c10013000010c03090410c90410012400512410112402524412c10010124404814412811010c70014824412424410c21013032c10073010011000401010120400110804820413020412420410c20414410814870813070812470810c70810100c00c74010c718114e10144f48108f4811cf4811c94810400813ce44101138000108000200000210000010000e10000c2400090800090c00091c00021c00001c000608300600300610300718000740000e3c000e1000050c001244001104000b04000b30000128001224001624000c24001724001558301550001208001108000108000c08000908000100000c0000020000144c00121c000c1c00091c00021c00001c00113800071800074000064000123c00113c00023c00073c000e3c00103c000d14000a14000e14000110000210000010000e10000d0c000b0c00010c000c0c000a2c200a0c00090c00020c00080c00000c00070c00060c00050c00040c0 3 4 11 (.X 4 0x14a10100a1002831010040c0 5 10 10 (.L 12 0x100c00cd40100d40000d0c04063410c63410cd18100d18000000400510010a14100a140 3 16) (.L 12 0x640040d18100d18000000400d4004033410051001031413450c10050c00ca14100a140 16 6)) (.L 13 0x108008b04100b04004c2c100b30000b0803002c10802c100b0002c30010000c00040c10040c0 2 1)), by decide +kernel⟩

lemma c1m4_12m4_1_7_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 7 7 :=
  ⟨23, 0x49249320193019296820482098217929a8210924a8350930983118384838082278388320932149317931a9246931, 1, 0x6c109b0402c218b0c8, 0x7400, (.X 112 0xc114114c00104030100030000504000130114c04100c04030e0410533814810c14410c148100100e4c03814c10010c01400c10400c114a00131148114a04100a30104a3012040c100e0404d038105038104a4011891c100f14014a3c11ca3c11ca0810422810400811852413054414044c130738100e4c000a1c001244000e1c00091c00021c000c1c000b1c00142c30155000114820111400081400051800131000000c00040c000e1c001654001550000e4000104c00124400103c001220001120000014001214000914001114000814000008000f08000e30000030001230001130000530001010001310000810000004001004001304001204001104000804000504000204000028001028000f2800052800020030020c300228000c28000128000e1c000d1c00091c00021c000c1c000b1c000a1c00091800081800051800071800000c00050c00040c00010c0 1 18 20 (.L 3 0x12300301481012040 12 18) (.X 18 0x4520c12120c10c01410001400120c01520010c04810004800024810c12010c14410120800014810814810c1481452041212041012040 8 17 10 (.L 11 0x71801cf18100f1800071803c21811c21810021800000040080c00d1201011200 6 7) (.L 12 0xf1803c218100218000000400f1803c51810080c00c5201188141008140151201011200 6 15))), by decide +kernel⟩

lemma c1m4_12m4_1_7_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 7 7 :=
  ⟨24, 0x8a290a301a300a24a3204a2419384a3149204938b92193206920a9318a3109228938b935a921a3211a297a31ba246a31, 1, 0x78109e0402c91cb40e, 0x8400, (.X 123 0x40130104018100c04000018030604100118100118018d0410433413c14012c14012c100130a04101004030040104040130900100d0c03410c130a24100d0403420412820411820410863413844012c81811c81812d12011d12010853410c53411883410173003065c101718000a1815ca18124a18108a1812cc4411cc4410400811440c11855c100b20001120000818000d20000d0c00040c000534000518000f2c000c1c000c38001010000008000204000818001714000534000f2c200f30000030000f2c000c2c000c44000b44000028001728000c28000040000c40000024001724000c24000900300940300908300a24000d20000b2000112000085800155830154c000510001010000850001348000c1c00111c00081c000008000508000d08000a08000f04000004000c04000b04000a04001004000204000f38000c38000b38000438000738000018000518000d18000c18000b18000a1800091800081800071800021800050c00040c00010c0 11 0 19 (.X 7 0xc4003cb40130b40138b40100b4004002c10002c0 14 15 10 (.L 11 0x71801971c10171c00071805c91c11891c10091c000000401038040f38100f380 6 7) (.L 12 0x171c05c91c10091c00000040171c05cc1c10103801ce30140c38100c38030f38100f380 7 23)) (.L 9 0x204008b04100b0400462c100b08000b1800802c11802c10002c0 1 2)), by decide +kernel⟩

lemma c1m4_12m4_1_8_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 8 6 :=
  ⟨12, 0x673818294831683197358731832147381738682958297320, 1, 0x2420090402c82cb244, 0x6400, (.X 26 0x10524100008000220024800108800108020100020000120100620100b0000002400000800002000092000022000091400000400080400052800001800082430081800071800001000051000000c0 8 11 17 (.L 5 0x10000910100910000000500b200 4 0) (.L 12 0x10000910100910000000500b2002022c100b0800802c100b0000082c10882c100b200 4 0)), by decide +kernel⟩

lemma c1m4_12m4_1_8_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 8 6 :=
  ⟨12, 0x19291931a835483898314931793118387838692959298320, 1, 0x2420090402c50cb188, 0x7400, (.X 25 0x1810010070410060000070401810011c004120a18100a1800000c000a20000a2c00051830051c000a1800072400080000070000060000070400060400000400050800000800001000000c0 3 0 34 (.L 8 0x80000062010081800000051420c10020c00800c10000c0 0 8) (.L 3 0x10c00400c10000c0 3 1)), by decide +kernel⟩

lemma c1m4_12m4_1_8_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 8 7 :=
  ⟨12, 0xa83578387931183898314931483893211929792969298320, 1, 0x2420090402c928b185, 0x7400, (.X 29 0x90800020000802411890010890010090000012410072411441810041800091800050000012400091830091c000b1c000918000418000908000414000100000a0000090000080000070000060000020000050000040c0 5 6 13 (.L 9 0x200000a08100a08000a00008928100928100a240000004006140 0 2) (.L 3 0x5000006141006140 0 5)), by decide +kernel⟩

lemma c1m4_12m4_1_8_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 8 7 :=
  ⟨12, 0x893849384a318a31b935a9311938a3211a297a296a299320, 1, 0x2420090402c82cb24a, 0x8400, (.X 23 0x24100100604100118000900018004124100128424100424000904000808000428000b00000900000100000200000a0000082430081800011800071800001800001400040c0 0 11 6 (.L 8 0xa0000092810092800000052022c100b0800802c100b000 0 10) (.L 3 0xb0400402c100b000 1 11)), by decide +kernel⟩

lemma c1m4_12m4_1_9_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 9 6 :=
  ⟨24, 0x472097388731683108244831972197356829732017381831083118298321682487209720072387219824672057200722, 0, 0x602018040, 0x0, (.X 91 0x15000140000425010025010025005150810025400885410c91015000410155014004411404410c04415400810085400050000000c05402011480010c80012031411050c10010810ca2410110000150000100000140000080000012010080000422010022010050c00081400011400055000051000052c000c2c30093000090c000614000a2400094800091000080c000718000204000804001448301550000200000a2400022000021c00170820170420173800025400114000154000020400080400071800155000055800110000020000150000100000010000140000004c000948000910001110001010000f10000e34000a3000093000052c000a0c00090c00080c00070c00060c00050c00040c0 5 17 2 (.L 9 0x40c01100c10100c00040c04110c11110c10110c00c5441011140 3 4) (.L 9 0x5500501141001140005500040141500141005000011141011140 20 5)), by decide +kernel⟩

lemma c1m4_12m4_1_9_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 9 6 :=
  ⟨32, 0x835492418380931093079310823092993211929193198217929a8218320a835493198316931483848207838932019307820a924a82098200924682058200822, 1, 0x6c201b0402da28b3cc, 0x7400, (.X 176 0x4d818104d3c144d3c130d3c12cd3c100b30134b3014d66414d660100648048518131d0010194804856414871412ce6814801c104e34144e3412ce3413153c168e00134e0011c200164200128200134e4010503812d03814d12c13912c100108140108155340101344001340000e4c144e4c140e4c12ce4c14144c14d44814d75810404010804012c04014804013117414d91810002c00012c10016400136400190800195800195400193400191400001c00000800002c00074800051000004400007400006800004000003800003400004800071400071000010800000800070800022800012c000b2800006c000164001440001448001918001908001914001938001130000b04200b1c200b0820112c00086c300920001970000f54000f34000e3400175800157030175400144c00174c00010000001c000144000044001f6400136000007400117400097800136800006800144000014000004000131800191800181800173c00113c000130000030001130001d3000197000006c000108000008000708001008000714000614000138001338000038001138001938001a3c301a34301a3800103800012c00002c00112c00102c000c2c000e2c001758001358001958001858001754001354000f54000c54001654001448001348000048000748001048000034001134001034000f34000e34000028000c28000228000b2800092000071000061000051000000c0 18 25 34 (.L 19 0x101804131811994c10136400105404d06414d94015594010101804121810131801924c10194000134800064804126414d9481199481019480 6 16) (.X 17 0x4e64100e64140e641001641401641381641001640019400019380040641400641380641000640019400012641412641019480 13 1 18 (.L 14 0x234008034135008101008008d401000340010340019341419341019340002340641341081341001340 13 2) (.X 11 0x3013c100f2c03cd2c13cd4410013c001134000b3403cd0414413412c1341001340 11 12 10 (.L 19 0x2802930010130004da00100068001328000028000a6814da28101a28101a28000000428c00100f3000113013d130101130044b30100c2c0 10 0) (.L 17 0xb2802d32810132c00130004da00100068001328000b28000a6814da28101a2812da28101a28000000400f3003cb30100c2c0 10 11)))), by decide +kernel⟩

lemma c1m4_12m4_1_9_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 9 7 :=
  ⟨21, 0x792948204931a838082393217924a924a82098209821a821a83598311929793183201838782068200822, 0, 0x6c201b040, 0x0, (.X 109 0x11400001400421410021410021401470810021c008e1c100140001000004e40100e40128634114004128640114640118a24100d24024c34124b3010071411c00811820010010810103804043810043800073801003811c03812890012c024120024100400000200000700000024000020000014000038010138100138128f18124f1810003800423811023810023810022c100a40000440001018001014001030000f18000024000c2c000f48000a00000a24000a2000013800010800020000023800022c000548300714001428000d28000f2800011000130420130820044c000440000108000408000f4800021c000d18000f18000a18001018000218000100000400000200000700001044000d30001030000f24000a24000024000138000438000238000d2c00022c000c2c000a2000072000002000092000071400061400001400040c0 0 16 9 (.L 7 0x10140141401001400010140040401140401010000 5 16) (.L 16 0xa20028d20100d28000d20028934120934100d24034624100624024018118a00100a000006000290001190001010000 8 10)), by decide +kernel⟩

lemma c1m4_12m4_1_9_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 9 7 :=
  ⟨32, 0xba291a300a31b9384a31b9358938b92149381938492093207a311a3109237a24b9208920ba24a9200a30a3204a24a921a931a3218a311a298a29792069200922, 1, 0x78201e0402c564b6d7, 0x8400, (.X 209 0x5540c11405412043415d36c15536c16c00416c050101834061034101514014a54154028100a1400002806004012900010100000014010474c15c74c15474c15054c10106006024015c66c10140c05070c15870c15470c10155c11d55c128b0010100006420014020014420011020010010816010812113410401c15c01c15401c16da0014da0010da0010005401d504161504100154101a0c06880c108060168060140c3412061016061010c61011886016c76814c76810c76810071415071412871410145411d454129454161454159454100844000744000144000244000d4400114c001110000f44001d44000f30000d30001274300648000610001460000160000260001854001810001004001908000108000e3000195400015400066c001b4c00131400001c00002c00005000000800006c00006800004c00005400001400006000150420150820153820145400074400074c00056c30054c30071400070c00060c00002c00190000001c00007c000818000050000750000648001028000028000728001428001e2c300a7800100400000400070400140400190800100800000800010800086000006000066000146000016000026000195c00005c00075c00065c00145c00015c00006c00076c00066c00146c000758001458000868000068000768001868001b68001034000834000f34000f44001d44001c44000d4400004c00074c00144c001b4c001a4c001954000054000754001454000a54000154001854001754001654000014000714001414000a14001314000810000710000610001210000210000d10001110001030000f30000e30000d3000002c000a2c000a2400080c00070c00060c00050c00040c0 4 24 2 (.L 16 0x1a34034868101a0c02046810c468121a1010da10100834001a34021834169834101834001a100344601698101018100 13 26) (.X 16 0x74410474410014411c14410074400014401c04410404414441c10004400071004440011c0101000100018101018100 19 1 9 (.L 9 0x24c00804c10004c00114c10024c00114c00814c14414c10014c0 19 2) (.X 11 0x5c16c16d350101b5406d35410016c00144c00135406d30415014c15414c10014c0 21 23 10 (.L 24 0x150c05590c10000c00c50010195400190c00001405456410c56410191415591410191400000046570010d65410176c00145c16d45c10145c05155c16575410165400150c0017540 3 21) (.L 12 0x150c05590c10195400190c05456410c56415591410191400000040176c06d55c1017540 3 21)))), by decide +kernel⟩

lemma c1m4_12m4_1_f1 : Ce 10 33 2 7 270451474466610 Gc1m4_12m4_1 10 0 :=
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

lemma c1m4_1_1_0_3 : Ce 8 0 2 5 281440416720178 Gc1m4_1_1 0 1 :=
  ⟨19, 0x7624652146297521062405220630163046316531753563211631632046241629153806290538, 0, 0x483092040, 0x0, (.L 69 0x518014b1811832c100518018114100114014204100b0c00010801812c10c12c108b04100b0400010802cc04108c04100c04005230100c4803004810004804810010c22c10402c12c018104d30130008100018000118118304100134030d00104034108b30100118000c48000718000034000c34000a1c000f34000f4400003000002c000c2c000a24000004001204000008000c08000b08001140000f34000e34000034000c34000b30300b14000114000214000a1c00011800071800092000010c00020c00070c00060c0005100 6 5), by decide +kernel⟩

lemma c1m4_1_1_0_1 : Ce 9 2 3 6 281444729517635 Gc1m4_1_1 0 1 :=
  ⟨26, 0x76418645263017402740573486308734843074300740863107340632174127417431574116307631273957391739164807390648, 0, 0x543095040, 0x0, (.X 129 0x40f0c11c014100014000f0c01430013c00c100b4004162c10000c02c35811d60c10160c14110c10c24014120414120810110c00d64410020c01c20410c10810000c00d20010024800964810164810164800164400160c00010802c15814815814415810c158109604101604000108058f04108f04100f0400523c100f4805804813c04810004804810011c61410534410d34415812c10c21c10405810c25811c41411841410403c108c3c100c3c10524c10d24c10963c12c314100b04000a2c300a24000510000f48000230000030000824000810001344000f30000e3000192000196000163c00161c000b0400071800014c001608000f08000708001600000f0000070000010000075c000638000148001348001644000144001344001640000f4000014000024000155830153c301540001240001140000824000a24001050000b0c00010c00130c00020c00120c00110c00100c000f30000230000030000e30000d30000b14000114000614000a140009140003140008100007100006100005100 3 7 13 (.L 29 0x174005cb40100b4004012c100b0400014002d70414170410015c00174000075c20071400015c01411c15c704114704100b5c00070405c72c104b1c100b1c02c31c100b1c00070c02c51c10c51c10071401431c10070c0 16 23) (.L 3 0x74004031c10070c0 16 7)), by decide +kernel⟩

lemma c1m4_1_1_0_2 : Ce 9 1 3 6 281444729517635 Gc1m4_1_1 0 2 :=
  ⟨19, 0x5734573976315741873474312741743027408739863107400632764186452739264817391648, 0, 0x543095040, 0x0, (.X 56 0x2ce0c12ce04138028130028100c18030118100118000e0002800411800413810010c228100c00000130128718104330100018000718000a1c000a00000a18000818000c04000b08000a1c300b28001020000d30000e2c00122c001044000f34000b08000d30001020000f14000e04000b04000c04000e0c000b0c000d0c00020c000c0c00010c000b28000228000a1c000200000100000a000009180008180007180000180005100 0 10 21 (.L 19 0xb2802cc28100c28030328100b3003012c100b0402c204100204000328008a0410c128100c28000128030628104628100a18018028100a000 10 11) (.L 26 0xc0c030b0c100b0c02ca0c100b3003012c10c12c100b0402c204100204004a08100b0802ce08104e08100e08000128000328008a38104e2810ce28100e28038028108028104028100328000a000 3 12)), by decide +kernel⟩

lemma c1m4_1_1_0_0 : Ce 10 5 4 7 281449042315092 Gc1m4_1_1 0 2 :=
  ⟨24, 0x84407420850185038506844984497552850854097418741875128446851285168493851854138492849275818491758, 0, 0x603098040, 0x0, (.X 82 0x3910c15954410154405404413c04410004404410012800410164404415813c120128710128c1c10160400405813c31012031010145410403c12851010cf2810165413d55810c23c100804000710000620300614000510000724000914001544001558000f58001600000e28000b24000a3000153c001758001558000d5800155000080c001500000f0000160000140000034400135430133c301350301338000f38001238000338001138000f08000308000804000304000004001104000b40000f28000728000028000e28000d30000730000a30000724000b24000a140006140009140008100007100003100001100006100005100 3 15 15 (.X 13 0x28f10100838038f20100f20000f04000f1000033802033c10433c11033c138f0c128f0c100f0c0 10 15 15 (.L 13 0x828020128100828000128020328104328100328020e2810ce28100e28038f28104f28100f280 10 8) (.L 14 0x32800c82810082802012810032800012802042810c428104428100a1000cf28110f28100128000f280 10 3)) (.L 10 0x1604058f04100f5805913c10513c100f44000f0404433c10433c100f0c0 1 22)), by decide +kernel⟩

lemma c1m4_1_1_f0 : Ce 8 1 2 5 281440416720178 Gc1m4_1_1 1 0 :=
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
def Gc1_1m4_0 : List ℕ := [129767388074512, 129744302625536, 129767388045824, 129797434900482]

lemma c1_1m4_0_0_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 0 4 :=
  ⟨14, 0x36193614651146196521462046140512621006204621452836213528, 0, 0x203088040, 0x0, (.L 52 0xa2402482810082800082402832012432010c22010080c00c72010020c00080c00070c00800c12000c11c00c10030000010c100a24028b24100d0c100d0000c13410013412462c100134000304000334000304300324000a2400062400061000051000062c00022000081c000b28000328000304000334000134000530000624000b24000324000a240002000008000007000001000006100005100 9 10), by decide +kernel⟩

lemma c1_1m4_0_0_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 0 4 :=
  ⟨19, 0x3714721007207211071946255761371906125719761147144761762157214721462837213628, 0, 0x203088040, 0x0, (.X 78 0x3011410421410811410033410071801c01813463010013000063000063020060003431810031810021400060c01430811820c100204004b08108f0410030000022c000b0c10832c10032c10020c00c00810030000010c100b0000c12c10012c108814114a20100a1400102800013c00013000012c00010c00060c00032c00114000031400040430040c30051000023c00013c001244000218000718001140001028000130000630000f3800010c000d0c00060c000214000114000d14000614000a14000c1400031400012c00032c000220000a200005200009200002000001000007000006000005100 6 13 17 (.L 7 0xd00000734100734000d0001c634100634100d180 0 13) (.L 7 0xc14030d14100d30000d14030634114634100d180 5 12)), by decide +kernel⟩

lemma c1_1m4_0_0_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 0 5 :=
  ⟨14, 0x7200612721037144719571476217611521157195721562847214628, 0, 0x203088040, 0x0, (.L 53 0x71401c31410c21410071401c41410051000831411031410031401480c10032000030800031402000c10800c11400c10030000c90010090000012410030000010c12020011420010071001c61011cc18100730000304000d30000710000b3400090c00030430070c000718000d30000730000630000020000b280009040003040000040000080008080000140008140002140007100003100006100005100 5 7), by decide +kernel⟩

lemma c1_1m4_0_0_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 0 5 :=
  ⟨16, 0x4819572538148210682108208721071287116819672858145821572848214728, 0, 0x203088040, 0x0, (.X 50 0x91001431012431011030811020c10031001000c114338108338138f0010000c00033c100f0c10090800832410050c00c21411021410020c00c00810003c00013c10000c00010c100920000a2000050000000400013c00050800000800090800010c00090c000f0c000938000f38000338000a30000d30000b04300b0c30092c000a200009200007200007180005100000100002100 14 3 24 (.L 13 0xe10010038100038000e100002381102381002380089381109381009380003381243381003380 4 14) (.L 14 0x210008e10100e100100381000380002380005381085381105381005380143381083381000380003380 4 2)), by decide +kernel⟩

lemma c1_1m4_0_1_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 1 4 :=
  ⟨23, 0x6203510051246194651621052100528651005250513051165113621365165213619621106210619461446213614, 0, 0x101084040, 0x0, (.L 225 0x248048d08100d08008834100834000d08000d48020934108934148934100934024634100d18018134100834000134000d1802003410403411803410003400103410071810013400014c000d4004d00413414014c14010014000071800464010101811d018134440101010001018010940118940134b04141400134b0012ce00100d48001238134e48100e2c000808000e4802520812120813824810002c02c100100940001018024840110840118840100948000e4800004800024800092000081000084800084820083c00090800024804022013c22012480814880813c80811870010002c00080800005000001c00802010480015080011c80014880011880010080000012011812013d00810080400012c00024000023c02020412c20414010813c10810010000010800110410910410074812544010072012ce0012091812150810110400404412ce0813d10814470410070414070413c70410954010104c04074c10001c05100011d00013452412011811c11811890410131c04ca1c118a1c10144c02475014c75012941c100e00000e08000e30000c2c000c1000051000092000091400091000094800091800090400011800111c00091c00012430011c00141c00131c00113c00095000085000144000165000141c001158000920001520000904001104000804001100000800000e00000100000a50000950001650000850000e34000e30000d30000914000d14001508001108000e08000108000008000940001540000840000140000040001440000240000a4c00014c000910000810000d10000510000a1c00091c00111c00081c00011c00141c00101c00131c00094800084800004800024800074800113c00083c00013c00103c00073c000e2c00002c000d2c000c2c00022c000a1800091800081800011800071800050c00040c0 18 2), by decide +kernel⟩

lemma c1_1m4_0_1_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 1 4 :=
  ⟨17, 0x7207210562807197211361036287621062837216210061257197611471457213714, 1, 0x1010840402013881ca, 0x5300, (.L 55 0xa18018728100a1c00000050071801821c10021c01c108108b04100218000b0401810812c204138204100204004f0811811c128c1c10422c13c904118904108b18100f0400403c100f2400073000011c00052400011c30090400023c00022c000540000f40000524000f24000f00000204000f0400090400000400011c000238000a30000730000d30000218000b18000a1800091800081800011800071800050c00040c0 6 10), by decide +kernel⟩

lemma c1_1m4_0_1_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 1 5 :=
  ⟨19, 0x3721361006280719476137147621061246107210562872116210362876115719571457214714, 1, 0x101084040201208485, 0x5300, (.L 63 0x614019214101214000000501218048e18118238100e08008038100e00000138100138000608038204120204118108100100000108000904108904100124004024118148118a08138a08118c04114748101238000a08000628000614000748001204001218000118000148300130000630001238000138000638001128200644000640000628000e2800073c000100000e00000d24000124000024000c2c000b10000108000608000a0800000800090800080800071400061400040c0 5 6), by decide +kernel⟩

lemma c1_1m4_0_1_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 1 5 :=
  ⟨19, 0x3814371047100728821048713821872107126819871108198211721037286728581468214814, 1, 0x1010840402010c8304, 0x6300, (.L 61 0x510014c10100c10000000514130100530030d14114234100d08008034100d0000013410013400050803420410c204114108100108000100008e04100e04100138004038110630115008135008114b04100240000510000504000534000134001238000138001140200544000508000108000e08000540000d4000024000053c000100000d00000e00000200000630000530000130000d3000052c00013030012c000a2c000a2000092000061c00061000051000020c0 4 5), by decide +kernel⟩

lemma c1_1m4_0_2_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 2 4 :=
  ⟨16, 0x4528351136146210052806206511051235255210361946196521462136213510, 0, 0x202008040, 0x0, (.X 104 0x3850c100f0800000800040801060810060800050c00851810c61410061001831010042001080c11032010061401411811830810001401c100114100118004100d20020334100004000034000d0c03430013400c10000c00c20013c00810053810021410c214138508100008000108114108100d0c00cb34120b3410060400401810c600120910100b3402cc3413462c100504000708000508000108000b20000f0000000400070c00010c00040c000320000204300308000a20000b2000063c000600000634000a30000320000a20000920000738000b1800063c000600000f00000e1400070400060400000400050400063400003400070c000b0c00060c00000c00050c00010c00040c000b30000d30000a30000424000b20000320000a200009200007080006080000080005080001080004080003080 3 14 32 (.L 28 0xf0800863c10063c01813c10813c100f0400403c100f0003c700100f0403c704100f0803c70810031c10431c10831c10073c00070003c21c10021c10070801ce0810073c000e0800070c00833811ce0c100e0c0 2 15) (.L 7 0x34000e34100e00000e34000338134338100e0c0 13 0)), by decide +kernel⟩

lemma c1_1m4_0_2_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 2 4 :=
  ⟨15, 0x761107200612071472103714062876215721362846286210472137213610, 1, 0x202008040202108045, 0x4300, (.L 59 0xe34038734100e34000734038c3411cc34100d30034830100830020a30100c2803072810072801ce28100e28028c38138c1c128c1c100e3000073400073000072800071800011820011400431410050c00c11410011400000050801010401410010c00400c100100000400000300000e1c000734000d20000e30000730000d30000830000728000d28000828000c28000c2c000a2400010c00050c00080c0007180001000005000004000002000003000 13 14), by decide +kernel⟩

lemma c1_1m4_0_2_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 2 5 :=
  ⟨12, 0x562806123721362876210628621076115719572147213610, 1, 0x2020080402022c8248, 0x5300, (.L 31 0x81401492010092000000050882c11422410091402401412402010802011470810002400012410010000012400002000000800090800020430022430021c00082c00072800042800001400091400081400021400071400061400040c0 5 8), by decide +kernel⟩

lemma c1_1m4_0_2_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 2 5 :=
  ⟨13, 0x3821682187210712871168196728372872100728582148213710, 1, 0x20200804020b188305, 0x6300, (.L 34 0x414010c14100c1400000052c518130110110a0411422c110130114130108014104014100404004010100a10000430000a04000404000c0400020000040000010000022c000b08300b30300b04300a2c000a2400082400081c00041400061400001400040c0 5 4), by decide +kernel⟩

lemma c1_1m4_0_3_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 3 4 :=
  ⟨18, 0x452865203621651005134614462165216211062106196511461952100528451035100512, 0, 0x4c2013040, 0x0, (.L 74 0xd2c03402c100b0000022c100234100d08000b08034a0812ca08100228008c28100a34100d28028034100134128134100d04034004100d00034c00100c2802ca00108028104028130028100b00000028000c00000230100130100d00034600100108130204100d2c000d08000d04000d30000d28000d2000092000093c000b3c300b28000d28000200000028000d2c000d20000920000d18000d40001140000d3800093c000e08000204000d30000230000130000b00000600000200000100000b2800022800012800002800010820011000091c00081c00061400040c0 11 13), by decide +kernel⟩

lemma c1_1m4_0_3_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 3 4 :=
  ⟨22, 0x720721037147611062507195610061376100628562847215719372157213628762162104714461036100612, 1, 0x5820160402072c8206, 0x5300, (.X 122 0x53810453810013811413812001811c018110720110528100e04028004138004120004129038100538028500120500138014100504000e0401430413830410003803830010400c100e0c03840c10051c11051c10011810050c00040c014c0c110c0c100c0c00c030100e0c00000c00c20010010810010c10091001052410091401522410c110114404100038039200114048101238001038000e10000538000a38000a2000081c000e3400091400001400052800052000072830072030051c00003000002800002000001c000f34000008000204000304000054000014000048000b10000e1000013c200108200404000018001454000054000030000914000014000c1400144c000948000048000548000028000528000a4000000800062c001138001038000f34000e34000610000c10000510000a10000b10000020000520000a2000042000091c00001c00051c00041c00081c00020c00040c0000040006040005040002040004040003040 1 10 12 (.X 7 0x18120120a10100a10000804010128120a04100a040 1 6 6 (.L 12 0x91c024b1c100b1c00000040092c02442c10062002041812c6101006100101181006040 7 9) (.L 19 0xb1002c91010091001062411091810091802471810092c000b1000061c02472c11072c118b1c110b1c100b1c0000004006200201181006040 4 11)) (.L 9 0xa08008028100028000e28100a08000a38008128138128100a040 2 10)), by decide +kernel⟩

lemma c1_1m4_0_3_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 3 5 :=
  ⟨22, 0x3721062862103610072072103714761157197620562857140613761007217211071976215721561046100612, 0, 0x582016040, 0x0, (.L 70 0x90c02400c10000c00c20010012410090402400410020c00c408100024024a00100408000a00010a0810022810042800801012801010040c100128100108128204100024024e00100a24000e2400090400090c000724000a24000920000718000228000220000204000a0400065400020000120820120420134800040000035430040c00000c00110000071800040800065400144c001348001044000228000400000200000e0000110000103c000930000e34000c2c000204000a0400000400022000092000071400061400040c00000c0 3 9), by decide +kernel⟩

lemma c1_1m4_0_3_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 3 5 :=
  ⟨24, 0x872008216821081968198711672807135821872137103821472848210728821008207210381487106710571047100712, 1, 0x64201904021544828b, 0x6400, (.X 148 0x4e40100e4013814010014010103800100403804010404010100400100000474010074010101c04141c11c54010101404041410075001d35014563013012c12812c13011812811810075005091c11c04c10100000130004120014d200150024101318018e4c10144c000e4c04d23814944013d44013944010481c130004128004104e3c118e3c10462010101404061410130004803810403813ce00130e00128e0014ce0015020011c81410010810401c12401c100f30000c58000f28000c2800153c301530301528301538000f38000e30000e28000e4c00104800103c001038001050001018000200000f00000e00000c00000a0000090000174000101c00101000070000120000040c00061400115c00174000081c001010001538001238000f38000f30000e30000250001050001250000f50000e50001158000c58001458000f28000e28000c28000804000204000704000e04000b0400072400154c00124c000e4c00144c000200000700001200000f00000e00000c00000a00000100000900001118000818001018000f18000e18000d08200d04200d0c200d18000c18000b18000a1800011800091800081400071400041400061400040c0 1 15 15 (.X 12 0x2c130130f18100a1802c128118128100f18000c04000a0401813c130f04128f04100f040 6 17 3 (.L 12 0xc18030b18100c2c000b18030a2c118a2c100b2800000055534410114c04c6441011180 6 12) (.L 3 0x11300306441011180 12 17)) (.L 9 0x200008f00100f0000103c10023c00103c00813c14013c100f040 0 2)), by decide +kernel⟩

lemma c1_1m4_0_f0 : Ce 7 8 1 5 281471821571361 Gc1_1m4_0 4 0 :=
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

lemma c1_0_1m4_0_3 : Ce 7 0 1 3 280813550715681 Gc1_0_1m4 0 6 :=
  ⟨17, 0x4140328421032105310041942114321521003126311431153116414632554145325, 0, 0x34308d040, 0x0, (.X 64 0xc21c12c21c10832c10012012010c118a2c110a2c10c21810c210100a0002890011852811052810052810041810080c000800000838000210000734000718000610000e34000418200510000500000b2800101c00090c00080c000838000718000914000614000830000934000734000334000f34000e3400032c000908000708000308000608000d08000804000304000c04000928000628000528000b28000610000510000210000a100009000008000007000006000005000001000004000 0 10 7 (.L 23 0x90802430810090c000308024d0c108d0c10033403470c10070c01c60c10cb1810062c02c31810031801840c10031001842c10cb10100b1001002c100b0002ca00100a000 2 9) (.L 23 0x80002030010030000040c10031000030001060c10060c10031800cb1810062c01872c12ca1810072c00062802ca1c11872811870010072801c028100800000700000a000 0 8)), by decide +kernel⟩

lemma c1_0_1m4_0_1 : Ce 8 64 1 3 280882270192417 Gc1_0_1m4 0 6 :=
  ⟨16, 0x7311521143110419421153110328031204144310321053106414632554145325, 0, 0x34308d040, 0x0, (.X 56 0xc22012833010c22410c228110228100b38108a38100210010008100210008310100010000110104028100d2c11010c100310000520000610000a08000f20000510000604000e28000614000114000a14000a3c200a34000f2000052000010c00050c000e00000100000a00000500000d00000130000330000524000024000e2c000d2c000c2c000a0800050800080800030800000800090800081c0006100001100005100003100 5 10 13 (.L 25 0x1001030010001000030000020c10090c10032400030800050c12450c10850c10050c01480c10080c020a0c10cc28100a0c000a3000c128130128100128000a20004528120528100a140 4 0) (.L 24 0x50c014e0c100e0c00c23810cc38100e14000e30000e08014038130038108038100030000b30100e30000c2c000e0000002c000010000a10100a10010528138a14100a14100a140 3 5)), by decide +kernel⟩

lemma c1_0_1m4_0_2 : Ce 8 32 1 3 280882270192417 Gc1_0_1m4 0 7 :=
  ⟨24, 0x532503284321531143105310041432106419041954306430042104316310421143116311031273117414732564146325, 0, 0x34308d040, 0x0, (.X 96 0x3821410c21410003403410010833810003000013011083810c63c10463c13460013060010401810c21010c21810cb28104b2811072010ce2c104e2c100610101014000d18000c18000218000610000510000324000a0400032c000b0400141820141020141c000710001224201348000328000d28000a1c00082c00081c00151c001340000b2800083800085400155c000e0c00150c00003400033400003000033000154000034000164000134000082c000e2c00032c000328000d28000b2800150800030800100800081c00151c00141c000a1c000018000d18000c18000a1800021800134800111400101400021400063c000004000e04000304000d04000c04000b04000a040003240001240008100000100002100007100006100005100 2 3 24 (.X 45 0xc3430033000c63010033400c63413c634100d18000c1803411813011813c604100a24024128100a0403c62810462813400c13000c10000c000a1800060400060c12831810431810000c00031800040c11840c10031000ce10100e10010538100e1401050c13831411023810031401500c100340000e0804020c11820c11020c1383081003080 15 10 8 (.L 8 0xd3c03433c10033c000d3c00ca3c134a3c10033c000a3c0 15 13) (.L 10 0xf2402433c10033c000f2400c13c12413c100f04004a3c124a3c100a3c0 9 15)) (.L 7 0x154005434010150c00034005420c14020c1003080 16 21)), by decide +kernel⟩

lemma c1_0_1m4_0_0 : Ce 9 160 1 3 280950989669153 Gc1_0_1m4 0 7 :=
  ⟨24, 0x42084195311031283113210032842106311641954145210431053106210043104214311041942117414732564146325, 0, 0x34308d040, 0x0, (.X 91 0x2c10010c24c13c314100124114324104f3810cf3810c25010c23c100d0002413410013413c134138b34104d2c10cd2c13d35010944c10472010451c10403c10922c10122c13902c10090000090c00091400025000143c00144c000c24201030001750001038000d2c000b0c00023c00144c000f4c000c28000b2800174000104800024800012400175000165000025000013400093400020000010000120000090000103000102c00012c00122c000d2c00153c20154c20151800023c00003c000120000f2000020c00010c00120c00090c000d0c000b0c00011c00081c00024c00144c000f4c001244001038000b38000f38000d28000c28000b280001140009140008140003140007140006100005100 5 15 4 (.X 26 0x38f34100d3c038f0413413c10092002012410402413402410090002430010000c000f0c12450010c500100120004f20138f2010013c000f20000f0c00001400453c12053c10c53c100f14100f140 14 15 13 (.L 14 0x138004938100938024338100138000338004d38124d3810cd38100d38004f38134f38100338000f380 14 1) (.L 13 0x93802433810093800033802413810c138100138004838124838100838020f3810cf38100f380 14 9)) (.X 5 0x34c04cf0c100f0c00c53c100f140 3 2 27 (.L 12 0xc00120c10000c00002c00032c10120c00000c000b0c04820c10020c12c20c10020c0 3 0) (.L 11 0x140c050f0c10143c05023c10140c00034c03c30815020c13c20c14c20c10020c0 3 20))), by decide +kernel⟩

lemma c1_0_1m4_f0 : Ce 7 32 1 3 280813550715681 Gc1_0_1m4 1 0 :=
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
def Gc0_12m4_1m4 : List ℕ := [129767388074512, 167133602435585, 167129307468305, 134165434585616, 134165434556928, 134199793185553, 134156844597251]

lemma c0_12m4_1m4_0_3 : Ce 8 64 0 4 280883126817808 Gc0_12m4_1m4 0 3 :=
  ⟨10, 0x2509350935043510541164153511341825112418, 0, 0x143085040, 0x0, (.L 37 0x51801481810081800051802031811431810031801870c10031c01c00c10030000c90011c20c11820c10030800c00811c20010090002410010032410030002410c10010c10090c00020000032000090400030400000400030430031400081400021c00001c0002180007180005100 6 5), by decide +kernel⟩

lemma c0_12m4_1m4_0_1 : Ce 9 136 0 5 280956409701648 Gc0_12m4_1m4 0 3 :=
  ⟨11, 0x26094518360435154611751565113611351826112518, 0, 0x143085040, 0x0, (.X 41 0x81000832012432011032010032002000c10021001030812020c10090c01c22410c22412022410831c10031c10020c00c00810000c00010c100a0c100a0000012810c12810022400012800020000090000010000070c00010c000a0c00022000092000002000021000071000060430060c3006100003100005100 3 7 19 (.L 14 0x22000872010072002001c10021c00070000891c10091c12091c10091c00831c12431c10070000070c0 8 2) (.L 13 0x2002070010070000072000021c12021c10021c00841c12041c10071000031c11031c10070c0 8 0)), by decide +kernel⟩

lemma c0_12m4_1m4_0_2 : Ce 9 132 0 5 280956409701648 Gc0_12m4_1m4 0 4 :=
  ⟨10, 0x4609360946104604651175154611451836113518, 0, 0x143085040, 0x0, (.L 36 0x51c01491c10091c00051c02431c11431c10031c01c60c10031801800c10030000080c11c32410c21c10080002010010030800c00811820010030000010c10030400090c00080c00091400030430031400080400030400021800021c00061c0001000002000006000005100 7 5), by decide +kernel⟩

lemma c0_12m4_1m4_0_0 : Ce 10 276 0 6 281029692585488 Gc0_12m4_1m4 0 4 :=
  ⟨11, 0x37095618470457114615861576114711461837113618, 0, 0x143085040, 0x0, (.X 41 0x1832410081002422011022010090c02420c12030810032002000c12431810831810031810021000831010030800c00810030000010c100a0c100a0000012810c22412022410092000090800080800031800030400032800012800090000080000020000010000031000021000070c3007043007100006100005100 6 3 21 (.L 13 0x8000206001008180006000202181002181002180204181084181006100003181103181003180 0 8) (.L 14 0x2180088181008180200181002180006000209181089181009181009180243181083181006000003180 6 2)), by decide +kernel⟩

lemma c0_12m4_1m4_1_3 : Ce 8 4 0 4 280883126817808 Gc0_12m4_1m4 1 7 :=
  ⟨12, 0x741564150402610025045100540135097504740165046401, 0, 0x83082040, 0x0, (.L 43 0x500014800100800000120104020100520020a14100a2002002810010000080000430012030010030000020c10cb0012010c10032c00c22c10892c100320000a20000b0000020000081800010c00092c000528000120000320000a20000308000908000b08000008200500000b00000a000002000009180008180007180005100 0 5), by decide +kernel⟩

lemma c0_12m4_1m4_1_1 : Ce 9 132 0 4 280951846294544 Gc0_12m4_1m4 1 7 :=
  ⟨16, 0x402640064157415540135095400340041002400510025047504740165046401, 0, 0x83082040, 0x0, (.L 45 0x34034300100300000c0c100334034e0c100e34038b34100e2c03802c10033000c23010013810000403810c10030410c03010030000c200100338000e2400092000062020071800092000000800033800003000003400073c00053c000e24000304000e0400090400000820002c000d2c000308000008000c08000b280009200007180005100 13 0), by decide +kernel⟩

lemma c0_12m4_1m4_1_2 : Ce 9 68 0 4 280951846294544 Gc0_12m4_1m4 1 8 :=
  ⟨11, 0x65047418841564017509350954018504840175047401, 0, 0x83082040, 0x0, (.X 40 0x91001012412802410402410002402430010002800012811812812412810c01810401810000c00c80010080c00c22010011000401010000400030410000c00c200100800000018000a0c000a04000304000a240003240001240008080000080003080007002007082007100000100006100001100005100 6 0 15 (.L 14 0x12400462410062402431810060c00060400ca18104a18124a18100a1802801810401810060c0000180 9 1) (.L 13 0x32402460c10060c00062400c11812411810060400441812441810061000c0181100181000180 9 3)), by decide +kernel⟩

lemma c0_12m4_1m4_1_0 : Ce 10 324 0 4 281020565771280 Gc0_12m4_1m4 1 8 :=
  ⟨19, 0x8415410024003400350954016401740054006400750904022504650451008504840175047401, 0, 0x83082040, 0x0, (.X 66 0x14434100d1003451012061412120c13411412011412c11410402012041810120c00c248100d0400403410c048120a14118a1410000400030410000c00c200100b0c000a1400092c200a24000a3c00120000020000103c201140000c08200c00200d30000510000d20001220001208000d0000120000080000020000111c000828000818000a18000d04000b04001140000a3c000d38000d14000b14000a14000614000114000d3000020c000b0c00010c00050c000a240005240008100007100006100005100 5 8 17 (.L 7 0xd04034804100d200008040345201045201008140 1 13) (.L 10 0xb0400482c10082c02c32010080400080c02c52010452010c5201008140 1 11)), by decide +kernel⟩

lemma c0_12m4_1m4_2_3 : Ce 8 4 0 4 280883126817808 Gc0_12m4_1m4 2 7 :=
  ⟨23, 0x74187400541135116401240074014100540135093400040225045400640004035100510125117504741565046415, 1, 0x43081040083402052, 0x7601, (.L 54 0x14800000050100c00c74010404810101c04031c10cb40100b0c00c22c100b0c00c62c11810c10101c00070c00051c00151c00051000085420092000022c00131030144c000c2400102c00060c00005000000400101c00161c00151c00051c00144c000048001240200e48001130200f4400102c00022c000f2c000e34000c24000124000118000b1800062800012000092000010c00020c00070c00060c0005100 18 1), by decide +kernel⟩

lemma c0_12m4_1m4_2_1 : Ce 9 132 0 4 280951846294544 Gc0_12m4_1m4 2 7 :=
  ⟨24, 0x240064005400340041000402840164013509540151002504251135115411510184188504840004037504741565046415, 1, 0x43081040086442050, 0x8601, (.L 64 0x1004000000501118018444144f1010111004431014520c10034800c248104040144e3c13c81014431814410c14810c105244100148004d4810083c001110000810000610000310000f1000051000161420165400155000024800111000081000175020135c00060c001604000d0400030400030800082c00165400015400083c00113c001550001348001148000d48000248001000000100001138001044201038000f38000d30000a2c300a240000240008100007100006100003100005100 1 16), by decide +kernel⟩

lemma c0_12m4_1m4_2_2 : Ce 9 68 0 4 280951846294544 Gc0_12m4_1m4 2 8 :=
  ⟨25, 0x6400541135112511540034002400841884000403410064155101840164016504040251002504540135098504841575047415, 1, 0x430810400832c224a, 0x8601, (.L 63 0x928000000500b0c00cf2c12812412c90c13ca2c128c3c130528100b3c02482c13c82c100f2002033c104d2810032000c220104034100920000f2002472013c72010033c000f1c000c3c000c14000c54000b3c001654301758000c3c00103c000d5c000d0000184020146000020c00090c000c14001758000c5400144c00090400000400124c200e48000b3c00113c000c3c00033c00103c000220000b20000e20000d28000b28000c28000a2c20052800091c00081c0007180005100 10 9), by decide +kernel⟩

lemma c0_12m4_1m4_2_0 : Ce 10 324 0 4 281020565771280 Gc0_12m4_1m4 2 8 :=
  ⟨26, 0x35119504940024004100250451002511510154116415040294016401350954016504640034005400040394188504841575047415, 1, 0x4308104009834224c, 0x9601, (.L 72 0x93000000050183403436013012413490c104f30101834034560100534024e34114e3410053803831410033800c23810093800053802533811533810403c10181400031400053400171400085c20081800071800053400161c201654000e08000e3400181400031400054c001714001538000e4c00054400124400071800194830106400180c00090c00181400171400031400165400153800094c00144c000e4c00000400090400092000054400124400103c00003c000c3c000308000e08000e34000c34200c28000b280009180008180007180005100 12 9), by decide +kernel⟩

lemma c0_12m4_1m4_f0 : Ce 8 64 0 4 280883126817808 Gc0_12m4_1m4 3 0 :=
  ⟨30, 0x240164002415740164013415540174007504650451000403741835045400250425412400340031002509641535090402351174155101410054112511, 1, 0x55101508, 0x7602, (.X 237 0x2821c13813415d55016945411945410070802472010c72011881c10881c11810011010010810010081c02171c15075c15475c15066815da1812891c12046816861012196814996811c12010012015120c16434815c34810d764120c2c110c2c134c2c104c2c15031c15431c12011411811413811411011410811412cc38100a24028524104524174914160f2c10065000064805131814931811d25415d25410d254100e14000e04014238104238100e34000e08039308101034028c40134c40140c08120230110230104230161b7410063803821813021812c21814c608128b40108b40130b4012401412850011c50010070c00170c001a4800074800174800144800054800034800024800014800154800124c00123000122c00120000164800140c000354000348001c58201c3c000248000a2c00102c001030000c2c000900000300000914001b14000500000818000610001a48000f2c000608000e08000c2c20023000022c00070400060400050030050400014800010000063000062c00060000144c000a40001874001a64001d2400186c001d6c001a2000192000183c001c3c000a1c00091c000a18001a18000818001a5c00196820195c00085c00075c00065c001038001c50000f50000750001750000a14001814000914001b14000814000714000614001a10000810000610000510000834000e3400053400043400190c00070c00170c00140c000a08001008000808000608000e08000508000408000d08000a04001804000904000804000704000604000504000404000d0400020400075400175400145400035400164800144800034800154800084c00064c000e4c00144c00024c001244000a30001030000830000630000e30000430000d30000230000130000a2c00102c00082c000f2c00062c000e2c00042c000d2c00022c00012c000c2c000a000009000008000007000006000005000004000003000002000001000 20 8 28 (.X 29 0x20248118248110248104248120148118148110148108148100848000448000248000148020648110648108648104648100848000648000448021a48119a48111a48101a48049568101a540684541004540000004008500 12 5 11 (.X 104 0x4234100d08009034108434135010110834108834100834000434000d08000d30001034040b34101034000d2c040e3412ce34110140100e34034138100e04000e30040c04138c04138130101010001008000130010140108140131004101004000e2c040b0413812c101004040a04104928124028100a24000a00024728100728101010040b1010042c02c910104628100a1c02861c10071801851c10071401c21411c508100a1800061402891811491811881410081401492010012c02012411812411012412890417490412c90410092000091800091000090400050802022411822411022410422411490810090800070002400811c200100918024018124020100910024010100800000600000400000200020c00118c00110c00108c0010092c02cc24100e14000c00038c141245301005301005300 12 24 9 (.L 34 0x1d04005874101874001d04060574104574101d14075b14101b1406cd14101b3400053406d834115834134160101804014e60104e60115838101838038c60101834001830035060131060101060040b6010183800182c040c60138c60134c6012cc601018300 1 29) (.L 7 0x12c02d80410180400182c004c6012cc601018300 11 1)) (.L 54 0x548048614100614014b18148b1812c84810082c04852012c520100814020414118414100510015210100548020c48118c48114c48110c4810123002cc1812063011063014863010063004801813001812c01810060001404811920010120001424810024810062c008b48130b4812122c11922c10122c04812c10012c00452c100200000b00008c0012cc0010050800052c000c00008c1412cc141005301005300 18 5)) (.L 38 0x174c05c84c10084c04d420100000500454011a54101a5405526810174c04d45c14d42010085002035010140c05060c101a4806864816865411065410175000d71814971815065c14c65c10065c00060c05d41810d41815541814941811880c10080c00065000d42014d4201188501008500 19 23)), by decide +kernel⟩

lemma c0_12m4_1m4_3_3 : Ce 9 128 0 5 267762270168336 Gc0_12m4_1m4 3 4 :=
  ⟨10, 0x3609460965117515460446104611451836113518, 0, 0x143085040, 0x0, (.L 35 0x71001c81010081000071002031011c31010031001050c10031401400c10000c00090c11032010c21010030801420010c00810090000012410000c00010c10090c00080c00090400000400030400001400081c00030430031c0007180000080005080005100002100 4 7), by decide +kernel⟩

lemma c0_12m4_1m4_3_1 : Ce 10 272 0 6 267835553052176 Gc0_12m4_1m4 3 4 :=
  ⟨11, 0x37094615571186157611561847044711461837113618, 0, 0x143085040, 0x0, (.X 40 0x61001821011421010060801830811030810031001000c10031400c21412421411021410032410832410030800c008100300000a0c100a0000012810030000010c10012800060c00010c000a0c00062400032400010000080430080c30062000001400061c0000100005100006080000080005080004080 9 3 21 (.L 13 0x100109001009000009100002241102241009080106241086241006240183241003241003240 4 0) (.L 14 0x4080089101009100100241009000009080005241105241085241009140143241083241009000003240 2 4)), by decide +kernel⟩

lemma c0_12m4_1m4_3_2 : Ce 10 264 0 6 267835553052176 Gc0_12m4_1m4 3 5 :=
  ⟨10, 0x4709570986157611571057045711561847114618, 0, 0x143085040, 0x0, (.L 35 0x61401881410081400061402031411831410031401440c10031001000c10030000c90011432010c21410030800c00811020010090000012410030000010c10080c00090c0009040003040004080008180003043003180007180004140002140001000004000002000 5 6), by decide +kernel⟩

lemma c0_12m4_1m4_3_0 : Ce 11 552 0 7 267908835936016 Gc0_12m4_1m4 3 5 :=
  ⟨11, 0x58046718480957156811871197155811571848114718, 0, 0x143085040, 0x0, (.X 40 0xa14014228108328124328100a0c01c30012800c10000c00080c10831c12431c10090c02822410c22410021400831410020c00c00810080000012010000c00010c100228000224000a24000200000a0000090000070c00080c00080400000400030400021400071400060c3006043006140003140005100 3 7 25 (.L 14 0x21c008a1c100a1c02801c10021c00070000891c12891c10091c10072400831c12431c10070000070c0 7 2) (.L 13 0xa00028700100a1c00070002821c10021c10021c00851c12851c10071400031c11431c10070c0 0 10)), by decide +kernel⟩

lemma c0_12m4_1m4_4_3 : Ce 9 128 0 5 267762270168336 Gc0_12m4_1m4 4 4 :=
  ⟨21, 0x260461002611850125157515650175014609260925013609510036040502651145183518461136112500, 1, 0x142005040142105043, 0x4303, (.X 114 0x500830108010128b14100b1401482c10143001c03015003011061410c61410003003090010002400022410401c14812012c12011c80412050410083002053010080400084800082c01c02010402014802012c020114800101414014850100124100024000b24128b0410012c11412c11081810c81810023010085001d32015132012064c10004802d20410014810070000001000000c00080000085000081800081000080c000614000644000818001318000d44200e3400022400084c00081c00131c000800000700000850001350000050000804000004000008000848000148000818001318000e3000023000012c00122c000814000014000114000204300248300214000614000c14000b14000644000b40000540000c28000b2800102800053c000e34000810000010000610000510000124000224000c24000b24000a2400080c00070c00000c00060c00050c00040c0 3 0 35 (.X 16 0x40b10100b1001032c110314100b0c00050c02c10c11410c10431c10010c000b0c01c00c10400c12c00c11400c10000c0 16 5 31 (.L 23 0x72801c128100128004928100728000a2401c02812402810002800142810072800002800142801cc28100c28150c28101428000c280505281305281005280290141005400 10 7) (.L 3 0x10100105401005400 4 16)) (.L 10 0x80c02120c10080c00120c02010c14810c10010c00400c14800c10000c0 3 8)), by decide +kernel⟩

lemma c0_12m4_1m4_4_1 : Ce 10 272 0 6 267835553052176 Gc0_12m4_1m4 4 4 :=
  ⟨23, 0x86159601860157092709370957112711060276113100360076013704361856182760710061002704471137112600, 0, 0x142005040, 0x0, (.X 156 0x24b0412c130100c48049130100c44044030100c0003010013c10c10cd04100d48048e3411ce3413c00c104028100a00029100101100000244100f2403c024104024108b2013823c11023c131244100b0803820411020412c108139008111008100d0c03440c13c40c10440c10040c00c510100e3c000e48000e04000e0c03c43814843810443812043811c43810c438114e10100b0400402c10802c104d28100c48001210030148134148110148119204100f0001013c10013c148f04101100000144100110004010128400138d40110d40100c2c000b00000900000800000700000f48000f04001204001108000f08000108001008000a1000081000041c00002c20040000040c00103c301004301008301034000d04000e08000e10000c44000e40001634000e34001034000e54000c2c001128000d28001454201428001328000e3c00063c000624000b24001148000d48000648000f48000c04000e04001104000d04000a04000f04001204000e14000e20000b20000e08001108001008000f08000108000e10001010000d10000a10000f10000110000510000810000210000e1c000d1c00081c00041c000c00000b00000a0000090000010000080000020000040000070000060c00050c00040c00000c0 8 1 10 (.X 27 0xd1c00061c03521c11921c10121c01c848124b04100b04004c2c11c800100c2c00122000080002c830148c20100c20100c200311201011200442201012200008080301201441201481201081201001200 1 6 6 (.L 19 0x40c01060c10060c00c018100610010f18100f1810cf1810060003c91810091810063c00062403c11812411811011810011810c1181006040 3 4) (.L 17 0x61c01cd18100d18034a1810062800061c02801811c0181006000011181011180006280441181341181281181001181006040 7 6)) (.L 10 0x810010f2013ce20100e20000f2000081003812013c1201101201001200 4 8)), by decide +kernel⟩

lemma c0_12m4_1m4_4_2 : Ce 10 264 0 6 267835553052176 Gc0_12m4_1m4 4 5 :=
  ⟨23, 0x57099601760186018704261837042704710061003618060236153711271176118615561876005600571147112600, 1, 0x14200504014214524c, 0x5303, (.X 76 0x28930114c24100000528144109114130b1c114b1c128314124134120134134204134124140124104040104044108044130d2c114d2c13470812840c100d04004034100d2c000b1c00152c00004000135420144c00040c000b1c00000c200034000d30000044000c44001650000004000d04000d14000c14001114000d2c000c2c00152c00052c00144c001210000040000c40001140000128000428000d24000124000a24000d20000120000920000008000d08000108000b38000f38000d1c000c1c00051c000b1c000a1c00091c00020430022430022030021c00071800050c00040c0 12 13 16 (.X 14 0x51c02891411c914100c1c00052404093012893011c930114c24140c24100c24024d3011cd30100d300 10 12 9 (.L 7 0xa1c01c528100528000a1c014c2811cc28100c280 7 10) (.L 7 0x1128045028101128001028044c28140c28100c280 10 17)) (.L 9 0x920020c24100c24000c20024d30120d30100c24000c20000d300 8 9)), by decide +kernel⟩

lemma c0_12m4_1m4_4_0 : Ce 11 552 0 7 267908835936016 Gc0_12m4_1m4 4 5 :=
  ⟨21, 0x3715a7019701810028046811870168099715370038040702371838118711281167187100581148112700, 1, 0x14200504014f1051c8, 0x6303, (.X 80 0x5071015072011081c10000053cb1012091811091810c21410c11410c21c10075012c23c11cb2810072c01c02c10802c10c60810011c12811c10c11c10402810010c00400c120324110324100b1000080000002c00002800080c00002c20000c00040c00091800090c00092000080000000400070400002c00094c00075000000800070800094400091800081800071800141800021800124c201238000714000114000214000910000810000b1000061000114000023c000f1c300f04300f08300f1430063c000e34000630000828000028000b2800090c00080c00000c00070c00010c00020c00060c00050c00040c0 7 8 36 (.L 7 0x50c01480c10081400080c01472010c72010081c0 3 5) (.X 19 0x5071011081810081800071005072011872011081c10081c01c32010080000082800080c00072015072011872012872010c72011081c10081c0 20 8 16 (.L 7 0x6100194101014180014100188501108501008500 4 6) (.L 7 0x280014281000500014280008501288501008500 10 0))), by decide +kernel⟩

lemma c0_12m4_1m4_5_3 : Ce 9 128 0 5 267762270168336 Gc0_12m4_1m4 5 4 :=
  ⟨27, 0x750165014609610145182604851861008501751505038500251865112611250005026500750076043651450051003500460436044611, 1, 0x50201404014058530e, 0x4200, (.L 87 0xe10010c38100e30000000500c1003061011021810060800811810011800401810021000060001000811820015820010010000030413973011003011820410060800000c01830811030810020c10850c110d00100c5c00174000103c00083c20092000091400050800050c00020c000e10000b14200b0c200b1000040c00103c000a10001740000c00001328001228001a48201a64000118000914000108000508001960000920000630000e5c000c5c001740000258001354001050000600000030300d00000200000c00001328001228000d4400103c000610000e10000d10000210000c10000b10000010000a1000091c00081c00010c00060c00050c00020c00040c0 4 14), by decide +kernel⟩

lemma c0_12m4_1m4_5_1 : Ce 10 272 0 6 267835553052176 Gc0_12m4_1m4 5 4 :=
  ⟨27, 0x860186007600870426185600760157099600060396185618260036003761710127047100271186156100761106029601470437045711, 1, 0x5c20170401403c5216, 0x5200, (.L 80 0x1618018858101620000000518020100620020218100608018008100220020c08100c08008130100130030004100100000030004d0013cd00130d00108d00100034030d08100234108e18118500108d38108918118424158b20100b20000f34000234000e34000418000b4400124400040c000130000030001a0c201a5000194820196000156000162c00195c00185c001618000018000e54200e34200e1800041800144c000b44001244000108000008000e08000608001140000134000f34000c34000e34000234000020000c20000b20000620000424000a2400062400022400002030001400071400061400040c0 6 22), by decide +kernel⟩

lemma c0_12m4_1m4_5_2 : Ce 10 264 0 6 267835553052176 Gc0_12m4_1m4 5 5 :=
  ⟨26, 0x86159600860056187600710126187611260027114761460056006100960186015709760106039618060227047100570447045711, 1, 0x5c2017040140585413, 0x5200, (.L 83 0x133003104c101340000000531240101030040f3013023c100f0800813c10013c00403c13c23010003c000c0803c200130008100004000e04100d58100e00000f08000238100e08130e0813ce08131200100e00000d3814d440100034000234138d08130d0810103c001050000040301200001240000750000e08000d08000d30001264001200000e0400076000124000176020155c000e34001634001534001350000750001050001330001230000e30001138201134201130000030001030000530000d3000052c000e3c00003c00013c00103c000c3c000e08000008000108000d08000c08000a2c200a2000092000071800050c00040c0 12 19), by decide +kernel⟩

lemma c0_12m4_1m4_5_0 : Ce 11 552 0 7 267908835936016 Gc0_12m4_1m4 5 5 :=
  ⟨27, 0x2700a718a70048716700970168098701871197158700980497007100a701070281002804281107032718810147006718580448046811, 1, 0x68201a0401400c5206, 0x6200, (.L 83 0xd18034818100818000000534020100d20020234100d0803400810022002170810025c00815c10015c05c00410010000005c00440010840015c40010c40013520010001003440815c408100210108a34134b2811852010081400071400181c000e6020103800071400164000021000040c00085c000814000800000d2c000c2c001a58201a10200d68000d48000108000d08000d2000191c00181c000d18000d0000002030120000020000080000015c00085c00005c000d28000228000110000d1000021000171000164000153020154c00144c00103c001244001038000f38000d2c000c2c000a2c000a2400081400071400061400040c0 6 13), by decide +kernel⟩

lemma c0_12m4_1m4_6_3 : Ce 9 128 0 5 267762270168336 Gc0_12m4_1m4 6 4 :=
  ⟨32, 0x46093609851885002611610145006511461025152604460445187604860465002500750065103604351561005100350005026501751585017501461136110503, 1, 0x2000040091102483, 0x8701, (.X 282 0x3c97c12192c12d64c12195817c96412d92410164c02d94c15994c11804810195800164c065b5814db58121b58160f6412d93c16092017c92012416c12580410061010192c000b4c06412c13c12c14c12c12012c16406c13c06c12006c11031410050c111a0015827c12071410451c10051c111e6811471014471010111c044a1c101f2406457c13c57c12457c12057c13562c15d42014da6c101854060954114954111f78164f5410181812924416093c11493c150f2411820016020011420011c20010c20017c20415083c154f20101548001524054a24150a24131038101f1401467c11067c101b0006400413c00414c00412000410810016010016c10010151c02c72412872415491c12091c10981417d81410581412d06415906413506414192013992015192010860c101a6c001a78001900000600001a00001b00000f0000010000040000004c000020000044001c00000e7020103800194000193800195000192000142000193c000f20000f30001900001800001c00000f0000002000004800004400081c001924000f64200f20200f2400152400094c00092000091c001a0000040000040c00051c00041c00091c001a6c001b0400011c00026c00025800020400027800020000021c00061400061000031020060c000a48000a44001800001030000e30000a1c00021800026c30020430026000196000066000195c00194000027c00067c00187c00182c00102c00026c001a6c000258001058001f58000b58001b5800193c00183c001938001738001038000b38001954001754001054000f54001528000204001804001f04000b04001b04000278001f78001a78000178001950001750000f50000a50000214001914000614001814000f14000114000610001f10001a10001e10000510000200001d00001c00001a00000100001924001824000b24001b24000f24001524000a2400012400142400052400194c00174c001a4c00004c00094c001920001820001020000f20000e20001520001420000520000920000648001048000e48001548000a48000048001734001034000b34001634000e34001534001434001334000a44000044001244001030000f30000e30000830000d3000021c000b1c000a1c00011c00051c00041c00091c00081c00020c00060c00050c00040c0 9 27 3 (.L 112 0x177c07c25c10025c009e5c10995c17995c10177c00173800177800885c17c85c13885c17885c17d72010172005cd2010195c05cd64121934101934065434101434050834100834020c34100d30030f34100f3403d53413575410177c00175407c95c15495c135054178264100264009f6416567c154840100f34034b3c135630134b5410172405d32410094c04cb24134e30134b50101f5800163007c85813085815c838130838100b3c000b54000b50000b24001020001620000e2000083403c82c15482c15082c12482c140b20158b20138b20134b20100b2002582c12182c15d424101820001424021460125850100b5404195412d95410195400182c00185005586412d96015196010196006026417c26410197806487810026406480817822016487c15887c100220001f2000812017c12017812010012007cf04120f04100f04005b3c101b3c03c96c101b240 31 23) (.X 10 0x20000220100220008120100120009b20105b20101b2002096c101b240 3 21 2 (.L 25 0x1c00011c10011c00481c10081c10081c00402011c02012050010052001c50410011412011410011400401412001410050000001c01440011c40010040000111010044400000044950c1 7 0) (.L 28 0x81c02011c10011c00081c00401c12001c10001c01c40010040000111011030010000c00044400120c10000040120c00c64810120c04950c10064804951810c65410065401855410151401835411435410150c0 7 8))), by decide +kernel⟩

lemma c0_12m4_1m4_6_1 : Ce 10 272 0 6 267835553052176 Gc0_12m4_1m4 6 4 :=
  ⟨29, 0x96009618970486005600760026183618561826003600860171012704870471002711571186159601961561000602760157097611471137110603, 2, 0x200004014b50531609a242391, 0x52009801, (.X 143 0x2430011830012450c118a10124e6815071813804011cb04118b0414054411965413862414052811934811935811c32c11832c10c824124620100e18038d18100a1002851015803011820010c20010003000810013010010c10015800415400414800411874c110328101014000900001600001500001000000068000048000004000030001c0000197020195c00185c00134800090000075400075000136020134820074c000748000b18000a1800060c000038000068000048000918000818001318000218001218000604000718000e3400063400000c00020c00010c00040c000920000b1c000754001654001c00001600001b00001500001000000a4400104400075000103800003800193800074c00164c000068000e6800195c00185c000e5c000008000748001548001348000b18000a18000918000818000718001618001518001418001318000218001218000b04000704000004000204000604000a14000914001014001124201114000b10000510001030000230000130000f34000e34000634000b08300b04300b30300b0c000a0c00090c00080c00070c00020c00060c00010c00050c00040c0 12 22 6 (.X 12 0x1500000254101508008154155608101504055604101608001604008c58104c581016300 1 6 2 (.L 19 0x1038038a40100a40029140101044000a38001038040e441291381411381011380000005009680680241009000246001000180001181006040 14 16) (.X 9 0x150000065410465410151800001805411810011811c6041006040 18 0 8 (.L 11 0x75401c15410070401d2041552041012040042481002480080481040481000480 21 7) (.L 3 0x12180180481000480 6 18))) (.L 13 0x1410050610100610010b18100b1800141800141001942c118b50110b50100b500000044016300 4 20)), by decide +kernel⟩

lemma c0_12m4_1m4_6_2 : Ce 10 264 0 6 267835553052176 Gc0_12m4_1m4 6 5 :=
  ⟨35, 0x27042709710071019600960161018600370997048601870476012615261851005618861536000602476196154615271157097600560057047611460061002600571147110603, 2, 0x20000400997425d81424852d4, 0x98015200, (.X 255 0x2841411012c13101012c634120d1813084017576412995c101254049530148c54114c54128c5411831413081415da2815cf74100e28000a10039128115128111128101128028644128064114824101254030848154848100c20000c48020130148130114130140130128130110130120f34174f34101874131b20155b2011840c12043c11443c130f1012964410166012966015e168114724100f5c05e03c13c20413420412820411020413c20016020013420017420014420015820012820011020015002c16402c11402c14002c100b0002c10010810012000414800411400414000413c60816060813460817460814460815860811060811481c100058000028000010000004001400001900000800000b00001200001d00000500001700000040000078001b7820096c00215c001f0000092000086c00081c00081400051c00084000054000050c001d0000212c000e2c000b7c000e04000b0400020000025400020400141000081000121000051000001000101000032020031420034020040c00205c000f14000f08000f04000f7400022c30020430060800062800091c000f1000094c001a84000f34000f30000f18000e18001818000d18000c18000f20000920000d2000062000212c000e2c00192c000d2c00062c000f8000228000096c000c6c00086c000948000848000f74001874000d74000674000f14000914001414000e14001914000614000814000e44001844000644000544000f08001308001808000d08000608001d08001108000b7c00095c001a5c00215c00195c00205c001b5c001400001900001c00001200000200001f00001700001440001940000840000540000078001874201858000658001158000258000954000c54000b54001c54001b54000254001a28000e28001928001828000c28000628000228001728001628001528000f10001410001310000d10000c10000610000810000b10001210000510001110000210001010000f04000e04000d04000c04000b04000204000004000a0400040400091c00081c00051c00060c00050c00040c0 0 29 33 (.X 18 0x2c01010013c100f0400001000403c110f00110d2c13cd04100d2c000d0402c034104034110d00100f00000d0003dd00135d00101d000 0 5 34 (.L 74 0x1410010b5010142c00000050934810134804894c10094c04c224100908025508149508100254008a5410134804c448101210048c10101528028554100c10000554010530154c14100c14030614100614014718114e54128e54100e54054c38114e30100e30038630110630100c1800061c03081811c818100620018220130138154b38100e2c000b1005052c13852c11052c100b14000e0402c11413850410050400090800080800421412450812050815102c12c04015452812d94014056410191400050800052806401412c0141080141280141040141405001005000 4 20) (.L 3 0xf1403c0141005000 5 15)) (.L 17 0x172805d12812804412910010110004580010180000115c00172800176014585c12985c10185c000004501974064074101d000 10 23)), by decide +kernel⟩

lemma c0_12m4_1m4_6_0 : Ce 11 552 0 7 267908835936016 Gc0_12m4_1m4 6 5 :=
  ⟨27, 0xa718a701a7008100a8044700681127007100680967189700670028048700070297158711870197014718281198048101581148110703, 2, 0x2000040096642107154405046, 0xa9016400, (.X 155 0x1664058d64140b24124e4013445814122c104b48164b34100b3402d234125538100a2c104a2c100864101634001234035748148b5c13572c12d35412535412020012c20012820010492810892812d24c12524c10892010c828134c1010c81c15401411831410001401410010810015400411800412030011000c10080c00050c00150000080000005800000400006400001800001400000c000060000f60200f30000430001538000e3000154c00152c00132c001548001354201338201348000b4800064800123400124000150000040c00005800001000006400012c000b28000b24000b64000060000b48000008000108000b0800112400090800000c00050c00154c00006800076420081c00005800000400152c00132c00172c00012c000864000b64000060001518000018001538001548001348001748000148000b48000648000114000828000728000128000b28000844001444001734001634001234000f10000010001610000d10000b40000e40001240001524000824001404301414301408301424001324000124000b24000e24001224000a24001124001024000f30000e30000d30000430000808000008000108000b08000a0800090800080c00000c00070c00060c00050c00040c0 11 1 2 (.X 4 0x2c048b0410012c10012c0 0 21 3 (.L 3 0x152c02c0541015000 11 21) (.X 17 0x195141015140001480141541195041495041015040042541040181140181015080000180040541140541080541195001015000 6 21 3 (.L 14 0x10240251401011400010240454401254401014400000004001180045181006140055181155181015180 9 16) (.L 13 0x10240251401011400010240454401254401014400000004001180052181006480495181015180 9 16))) (.L 15 0x40c00ca10100a1000040c02871010c710100710000004501664058064100064064b0010002c00012c10012c0 3 4)), by decide +kernel⟩

lemma c0_12m4_1m4_f1 : Ce 9 136 0 5 267762270168336 Gc0_12m4_1m4 7 0 :=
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
    (s = false ↔ Vv (4 * g + 2 + (if s = true then 1 else 0)) = 1) := by decide
theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro n N hn d b K W bd rev tri anti isl fit gr full i j hij hj x y hxy hc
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
  · exact c1_0_1m4 e ha hb hd
  · omega
  · omega
  · exact c1_1_1m4 e ha hb hd
  · exact c1_1m4_0 e ha hb hd
  · exact c1_1m4_1 e ha hb hd
  · exact c1_12m4_1m4 e ha hb hd
  · exact c1m4_0_0 e ha hb hd
  · exact c1m4_0_1 e ha hb hd
  · exact c1m4_0_1m4 e ha hb hd
  · exact c1m4_1_0 e ha hb hd
  · exact c1m4_1_1 e ha hb hd
  · exact c1m4_1_1m4 e ha hb hd
  · exact c1m4_1m34_0 e ha hb hd
  · exact c1m4_12m4_1 e ha hb hd
  · exact c1m4_1m34_1m4 e ha hb hd

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.H4 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4.sol
