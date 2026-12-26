import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# A common pattern of the families (i, j+1) and (i+1, j) is not possible, although bad classes can be empty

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

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1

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

/-- The classes that can be empty. -/
def Bx (i j : ℕ) (s : Bool) (u v k : ℕ) : Prop :=
  s = true ∧ ((v = i + 1 ∧ k ≠ j ∧ k ≠ j + 1) ∨ (u = j ∧ k ≠ i ∧ k ≠ i + 1) ∨
    (u = i ∧ v = j ∧ k < i) ∨ (u = i + 1 ∧ v = j + 1 ∧ j + 1 < k))

/-- If two classes of a chain are not in this list, then no class between them is in it. -/
lemma bx_mid {i j u v k k' m : ℕ} {s : Bool} (h1 : ¬ Bx i j s u v k) (h2 : ¬ Bx i j s u v k') (a : k ≤ m) (c : m < k') :
    ¬ Bx i j s u v m := by
  rintro ⟨hs, ⟨e, g1, g2⟩ | ⟨e, g1, g2⟩ | ⟨e, e', g⟩ | ⟨e, e', g⟩⟩
  · by_cases g : k = j ∨ k = j + 1
    · exact h2 ⟨hs, Or.inl ⟨e, by omega, by omega⟩⟩
    · exact h1 ⟨hs, Or.inl ⟨e, by omega, by omega⟩⟩
  · by_cases g : k = i ∨ k = i + 1
    · exact h2 ⟨hs, Or.inr (Or.inl ⟨e, by omega, by omega⟩)⟩
    · exact h1 ⟨hs, Or.inr (Or.inl ⟨e, by omega, by omega⟩)⟩
  · exact h1 ⟨hs, Or.inr (Or.inr (Or.inl ⟨e, e', by omega⟩))⟩
  · exact h2 ⟨hs, Or.inr (Or.inr (Or.inr ⟨e, e', by omega⟩))⟩

/-- The test for a code. -/
def nx (A B q : ℕ) : Bool :=
  !(b1 q 0 && ((Nat.beq (ei q 8) (A + 1) && (!Nat.beq (ei q 12) B && !Nat.beq (ei q 12) (B + 1))) ||
    ((Nat.beq (ei q 4) B && (!Nat.beq (ei q 12) A && !Nat.beq (ei q 12) (A + 1))) ||
      ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) B && Nat.blt (ei q 12) A)) ||
        (Nat.beq (ei q 4) (A + 1) && (Nat.beq (ei q 8) (B + 1) && Nat.blt (B + 1) (ei q 12)))))))

/-- Cells of the window. -/
def wn (i j e : ℕ) : Bool := (Nat.beq e i || Nat.beq e (i + 1)) || (Nat.beq e j || Nat.beq e (j + 1))

def okc (Z i j : ℕ) (q : ℕ) : Bool :=
  bif b1 q 1 then Nat.beq (ei q 4) i && Nat.beq (ei q 8) j else
  bif Nat.beq (fg q) 0 then Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) && (wn i j (ei q 4) && (wn i j (ei q 8) && nx i j q)))))) else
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
  rintro ⟨hs, H⟩
  unfold nx at h
  rw [hs, Bool.true_and, Bool.not_eq_true'] at h
  refine Bool.eq_false_iff.mp h ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beqf, Nat.beq_eq, Nat.blt_eq]
  rcases H with ⟨e, g1, g2⟩ | ⟨e, g1, g2⟩ | ⟨e, e', g⟩ | ⟨e, e', g⟩
  · exact Or.inl ⟨iq h8 hA (e.trans kA.2.symm), fun z => g1 (by rw [z]; exact kB.1), fun z => g2 (by rw [z]; exact kB.2)⟩
  · exact Or.inr (Or.inl ⟨iq h4 (by omega) (e.trans kB.1.symm), fun z => g1 (by rw [z]; exact kA.1), fun z => g2 (by rw [z]; exact kA.2)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨iq h4 (by omega) (e.trans kA.1.symm), iq h8 (by omega) (e'.trans kB.1.symm),
      lq h12 (by omega) (by rw [kA.1]; exact g)⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨iq h4 hA (e.trans kA.2.symm), iq h8 hB (e'.trans kB.2.symm),
      lq hB h12 (by rw [kB.2]; exact g)⟩))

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
    {i j : ℕ} (hij : i + 1 < j) (hj : j < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ¬ Bx i j s u v k → ∃ x, Wc n (b x) s u v k) {x y : Fin N}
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
    simp only [isF, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hr
    rcases hr.2.1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [a1, a2]; exact ⟨Or.inl kA.1, Or.inr (Or.inr (Or.inr kB.2)), fun h => by have h := h.2; rw [kA.1, kB.2] at h; omega⟩
    · rw [a1, a2]; exact ⟨Or.inr (Or.inl kA.2), Or.inr (Or.inr (Or.inl kB.1)), fun h => by have h := h.2; rw [kA.2, kB.1] at h; omega⟩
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
        have W2 := (wok _ (hQ v hv) i2).2.2
        rw [← i3, ← i4, ← i5, hr] at W2
        refine chain bd rev anti isl fit (fun k g1 g2 h1 h2 h3 => full _ _ _ k (Y.inj i10 i11) (by omega) h1 h2 h3 W.1 W.2.1 (bx_mid W.2.2 W2 g1 g2)) (Y.inj i10 i11) (by omega) w1 h4 r _ le_rfl (by omega) ?_ ?_ w2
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


def Gc1m4_1m4_0 : List ℕ := [92405466518032, 129767388074512, 129788844965890]

lemma c1m4_1m4_0_0_3 : Ce 8 16 2 6 281472092108338 Gc1m4_1m4_0 0 1 :=
  ⟨24, 0x62276315731472447315620732117317621572956380731763006237620073073201730632046201729163807290638, 0, 0x543095040, 0x0, (.L 97 0x70801d00810101c00100801c64010864011834010834011814010814010031800030801810c10810c140304100118000108018804108804100804004a2010082800402012802010802010002800012814001810401810100000014010c21812862010862012170011892812471810091c000928000828000128001004000c28001030301044000c2800012800114c00092800082800154c301654000018000948001700001720000818001758000620300718000708000b28000448200510000f5c00172000175800170000080000165400104400091c00141c00114c00094800100c00110c001004000004000304000f38000b34000928000c28000b280001280009180008180000180007180008080005080000080007080003080006080005100 2 7), by decide +kernel⟩

lemma c1m4_1m4_0_0_1 : Ce 9 34 3 7 281472378373955 Gc1m4_1m4_0 0 1 :=
  ⟨30, 0x874067485841683987318741684184312841673057302748743007321841073308412840083428391834873018405834084084301839174808390748, 0, 0x603098040, 0x0, (.X 181 0x24b0c110b0c11032c10032c00c02c12ca00100028000728124728128b10100b1002c310128310100300000310000a1c00070c12470c11070c12831c124b2811062811060c12831810030000080c11080c10032000c72010072010031800c71810031c00081c00071800c11c12011c11811c10070401c504100114004e14125a28128810110e0c10c72410472410c21c12821c114838110838100e20114e2012ca0c10832812010c11810c11010c11c62011462010c818128818104818120128118128110128100b2802852c10401c100e1403801410401410101412901412596811c41811441812d628125628169628100a40029940100e00000138120e04118e04110e04100818000810000338000e20000e18000e04000e14000e1000013c000e3400162800153c30153430165400166c000e1400176c30185c000040001014001060001668000e04000804001940001060000e3400051000020c000338000e7400162c00002c001d7000166c001928000328001628001924001624000b24001968001668000a68000968000320000e20000a2000085000021c00001c00091c00081c001940000040000b40000318000a18000818000718001060000304000e04000004000a0400080400060400185c001654000a54001350201344001244000014000b1400081400071400101400061400033c00013c000e34000310000c1c300c14300c10000b10000a100009100008100007100006100001100005100 9 3 4 (.L 7 0x910010a24100a240009100283241103241003240 4 9) (.L 7 0x13c03c90410090400093c00432413c3241003240 15 1)), by decide +kernel⟩

lemma c1m4_1m4_0_0_2 : Ce 9 33 3 7 281472378373955 Gc1m4_1m4_0 0 2 :=
  ⟨24, 0x874067485841743057306839084128408430673058348730684187410840073207332841843187312839274818391748, 0, 0x603098040, 0x0, (.X 100 0x12002000413823c10c24014011811830412030411811c14011c13c704134704140c1c13cc1c134c1c104730139334130d08104040140920130f4010080c00c420100234039408135408108f34100f30000d3000073000060400071800073c00070400073800073400074400070c000644300614000730000130001514000e30001338000b54300a2c00002000133820144c001438001434001020000a2000092000042000040c00075c00175800004000094000140800100800102430103c00023c00144c001514000614000704000004000604000f04001438000238000f38001338001434000f34001334000134000e34001210000744000730001030000f30000130000e30000d30000a2c000a2000002000092000042000070c00060c00020c00050c00010c00040c0 1 16 24 (.L 3 0x10200201401010040 8 16) (.L 39 0x103c03c64010064001834010063c01813c13c20413cd04100134004234100204009004100e34034f38100f3803823c10023800023003c70810470813870813470813070810070800064000100400100c00901c11874010474010c74010023000903010074000103001c1401181401301401010040 15 16)), by decide +kernel⟩

lemma c1m4_1m4_0_0_0 : Ce 10 69 4 8 281472664639572 Gc1m4_1m4_0 0 2 :=
  ⟨33, 0x95198406840385885400949094439507840695139517949394995402944794469449851795129501950095008429541984129517858084398502949285819491858, 0, 0x6c309b040, 0x0, (.X 184 0xc248149a50115328128b1410052c02c014101a50050b68100b5006955014955012d55010c23410132800d14c12914c100a4404911412d11410c544128544114c2c100c2c100128000a1c01402810402811c02812940c10001c00011c11533412940414904412d04412891c104d4812ca5416885414885412c85410054804df14149f14114d30168950148950114034104034100500001b14101550001528054f28100528000a5002482811482815482815082811c82814934012d340101b0000016c120a2c100a2c134b2814cb28148b28101f4c001f1400050400054c00050c00052c00056c00054400058000011c00168030161c30162400095000091c00095c00052c000344000f54000e5c300f38000d28000b28000a0000050400052000050c00056c000544000550000580001844000f2800082800085000081c000d00000510001624001f14000968000504000580000d30000d4c001f4c000920001a20001f60000d08000d48001f48000948001a4800134800084800024800050c00010c00130c00020c000d2c001a2c000c2c00132c00122c000f54001a54000854001254001e60201e70001d7000056c00016c000f28001a28001328000828001228000b2800193430193030192c301364001344001844001244000344000b4400095c001650000950000550000150000850000350001550001340001240000b40001140000f38000d00000100000c00000b00000a0000091c00011c00081c00031c0006100005100 10 18 9 (.L 10 0x31c00d21c10120c00121c00c14811c148100148004a4811ca481012280 7 3) (.X 12 0x122800c54812854810054801434811544810d44810120c00125000ca48150a481012280 3 13 15 (.L 6 0x134804c34810130c04cd0c148d0c100d0c0 18 19) (.L 10 0x128028d04100d28004534128534100d14000d04014334104334100d0c0 10 1))), by decide +kernel⟩

lemma c1m4_1m4_0_1_3 : Ce 8 1 2 6 281472092108338 Gc1m4_1m4_0 1 5 :=
  ⟨11, 0x57305724062247297621763157295731563847314638, 0, 0x2c308b040, 0x0, (.L 64 0x620020a18100a18018528100a20000520000a14028414100a20000a10020328110328100a0c02890c10090c00032002400c12000c10000c00c70012851812871010ca2410001c01c100100a1402831411c22810c22810070800020c02420011c00810c00810031c10000c00010c11c10c10070400070c000304000304300314000510000520000024000a24000008000a0800090800070c0000040007040003040006140003140000200006200003200005200007100006100003100005100 8 6), by decide +kernel⟩

lemma c1m4_1m4_0_1_1 : Ce 9 33 2 7 281472360548146 Gc1m4_1m4_0 1 5 :=
  ⟨17, 0x48296831673858248731573508304824183083200722682987215831573848314738, 0, 0x2c308b040, 0x0, (.X 53 0xc34030234138234100c0803030813430813420c10033403400c10033800c23813423812c23810832c10032c10863010020c00c00810000c00010c10100c10004000014010c140100c18000c2c00062800082830081c000c08000100000200000140000c0c00010c00100c000f04300f0c300c3c000238000038000c18000218000234000034000e34000c2c00032c00062800091c00081c0006100005100 11 3 25 (.L 13 0x2c000d2c10002c000d2c00022c13422c10022c008c2c134c2c100c2c03032c10032c10032c0 11 0) (.L 14 0x2c000d2c100d2c03422c10022c00002c008e2c100e2c134e2c100e2c00832c13832c10002c00032c0 11 0)), by decide +kernel⟩

lemma c1m4_1m4_0_1_2 : Ce 9 17 2 7 281472360548146 Gc1m4_1m4_0 1 6 :=
  ⟨15, 0x83007225829482487318721682968308320183068246831673858315738, 0, 0x2c308b040, 0x0, (.L 53 0xa20028720100a1c00072002831c12031c10031c01c40c10031001000c10030000cc0011c32010c71010c21c10030800c00811020010030000010c100c00000130100a20020928128d24100a34000330000304000e34000304300a0c000a20000538300614000e34000a34000a0c000330000a24000d24000304000c0400021c000b18000a200003200009200002100007100006140001000002000004000 8 10), by decide +kernel⟩

lemma c1m4_1m4_0_1_0 : Ce 10 81 2 8 281472628987954 Gc1m4_1m4_0 1 6 :=
  ⟨17, 0x69247838793198315929683509301930492493200822792998216931683859315838, 0, 0x2c308b040, 0x0, (.X 54 0x2c30812c33c100d4003424010834013c34010100c04000c10030000cc0012cc0010033c04023c10c23c12c23c100d0800833410020c00c00810030000010c10003000013010832c10010c000330000d0c000e04300e0c300d38000d2c000634000628000d08001008000d0c00010c00100000020000010000103c00023c00003c000130000330000d38000d2c00032c000c2c00092830091c00081c0006100005100 11 3 27 (.L 13 0x102c04002c10102c00002c04022c10022c10022c040d2c108d2c100d2c03432c10032c10032c0 11 16) (.L 14 0x22c00902c10102c04002c10022c00002c040f2c108f2c100f2c100f2c00832c13c32c10002c00032c0 11 2)), by decide +kernel⟩

lemma c1m4_1m4_0_2_3 : Ce 8 1 2 6 281472092108338 Gc1m4_1m4_0 2 5 :=
  ⟨19, 0x5731473107310623763176207321172917317630563857246320163876215729562046200622, 0, 0x542015040, 0x0, (.L 71 0xf4803c04810120000024810013c100f0400403c10023c10423c100f0800120803ce08148e08100e08038708100f38000e1c048e0013c03811c03810803810120000003800001c00011c100f0000001c03c20011c200100f0003c40010010811c204100f48000f38000f08000f04000f40000a40300c28000c44000008000704000204000f48001200000f38001244301238000038000c2c000c44000f40000f10000010000f34000f24000008000e08000708000d08000c28000b2800092000010820060400000400070400020400061400040c0 18 15), by decide +kernel⟩

lemma c1m4_1m4_0_2_1 : Ce 9 33 2 7 281472360548146 Gc1m4_1m4_0 2 5 :=
  ⟨25, 0x1829183147384831832158318720672008310723673887300830183083204824732017386831873187216829572047200722, 1, 0x6020180402c638b556, 0x6401, (.X 106 0x53c100f1401403c10013c11413c100f0403c004104554120554158554115638100158114158159454100f0003c20010010815131410454c12054c10050c05450014c50010401415801415001413801410c01415154c100f0003c40015040010c400100f4c000f08000f04000f14000f10000f40000108000f4c00154c00151400054c00050c00004c000008000f4800124400174030175000155000055000045000144c00185c000144200108200120000100000800000854000054000158000858000058000f1400011400065430064c300614000814000014001514001614000010000f4800185000175000155000165000055000045000003800163800053800143800084c00004c00154c00054c00144c001244000f40000108000008000f34000e34000030000b30300b28000a2400081c00060c00050c00040c0 19 0 33 (.X 23 0x55001485015151415815411415410085005532015132010015400084c05530412014c10014c00424c10405412005415805410130805530010404c12004c10804c10004c0 14 5 8 (.L 3 0x14380505381005380 14 20) (.L 7 0x858021558101558000000518338100e0c00c5381 22 8)) (.L 3 0xf4c03c04c10004c0 19 15)), by decide +kernel⟩

lemma c1m4_1m4_0_2_2 : Ce 9 17 2 7 281472360548146 Gc1m4_1m4_0 2 6 :=
  ⟨23, 0x68298721083147201738732068318731872008301830482483201831072367388730682483214831672057200722, 0, 0x602018040, 0x0, (.L 76 0x1020020040100040000240100220100240000220040f08120f0810023c00853c100f2010083c03c02010012013c12010012002000410002002020010010813c108100f1403c11410803c10403c104214100020021500100f4010022000102000012000083c00142000095030042400142000152000040c00102000083800100c30103c00083c00023800021400011400003c00000800004000000400020400003400005400165400142000130820130420134400124400003c00023c00103c00013c000238000838000c34300c28000b2800042400081800071800021400011400040c0 8 16), by decide +kernel⟩

lemma c1m4_1m4_0_2_0 : Ce 10 81 2 8 281472628987954 Gc1m4_1m4_0 2 6 :=
  ⟨26, 0x9300931983098217929193119294820793148389831783818384924193093207820082398209321693183204931682058200822, 1, 0x6c201b0402d138b0d0, 0x7401, (.X 107 0xf20104f20100f2003c02010012013c12010012002000410d24015440414850c10450c11050c100020020200100108114148105114111114100154001510004f54110f5415563c100020000054021600155600104f44110f4414060c100054014f00154f0010403c15803c100220000120000f20000814001820000814000f2000000800001400085800146030065000081c00050c00111400003c000f14000f5400006400172000060c00091c000b64300b2800000800124000064000120400000400020400100400111430110c30113c00003c00013c000650001038000138001738000064001820001720000058000f58001114000014000f14001154000f5400165400064c00144c001224201208201204201210001110001010000110000f10000e10000d10000510000c28000b2800091c00081c00060c00050c00040c0 5 1 9 (.L 9 0x2140080141000140008141002140008140081141201141001140 5 2) (.X 6 0x40c04010c11010c10010c00c5041001140 4 16 15 (.L 15 0xe54038154100154055104101104000138000e54004e4410513815513810113800000040100c00c4401010100 21 14) (.L 10 0x1510010e54100e5405513810113800000040100c00c4401390101010100 4 21))), by decide +kernel⟩

lemma c1m4_1m4_0_f0 : Ce 8 17 2 6 281472092108338 Gc1m4_1m4_0 3 0 :=
  ⟨27, 0x63507314724173157247620173073217320062347297621573117290729572976311638463847315620462056386320062207300638, 3, 0x5460951422ce10b1c854d255300, 0x540254011000, (.X 152 0x130030b04135648108318148c34108d3012cd3010422c10022c000b0c024a2c108a2c10ca2c108a1c10ca1c135158105644108314105858100a2c028f2c104f2c10110800023402823c144f08134f0812cf0814913013502c13102c12131c11131c10526014810813c204100204100a4400164400124400110400111c00111800111400113000116400103400103000176430135c000a0800090800020c00020000164400163400110400101c00131c00021c00116400110c000204001618000614001204001404301250000a44000f4400111c001134001130000a1c000e1c300a38000a2c000f3400120800090800021800021400020000115400151800020400080c00110c00020c00060c00051820050c00040c000a3c001648000a24000f2400122400135c001660001260001320001a44000a08000f0800090800115400116400160400120400180400020400101c000a1c00131c00021c000a38001034001634000f34001234001334001734001134001618000218001518001250000214000614001310001030000a30001230001130000d3000102c000a2c000f2c000e2c000d2c000c2c000a0c00090c00080c00020c00070c00060c00050c00040c0002000001000 13 9 27 (.X 23 0x8a4410ca44128344108344100a4400110c02824410c244144c28100a30028230100230008130101108008144131104101104044c04100130004030100c000000005009340 3 19 9 (.X 3 0x70c01d30c10130c0 3 4 22 (.L 3 0x71001c31010040c0 4 7) (.L 8 0x80c00c72010081c000004538b1010042c02c31010040c0 3 8)) (.L 23 0x111804421810021801850810000840854410111401424410021404470811870811470810021c00911c10111c00071800071404431c11831c11431c10070c01d30c10130c0 6 17)) (.L 18 0xd2c03522c10123400122c03424812c248101208048d0810122c04892c10092c02cf24100f2400023403cd2412cd241089341009340 11 13)), by decide +kernel⟩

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
  exact gf e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1m4_1m4_0_f0 H3 rfl
def Gc1m4_1m4_1m4 : List ℕ := [92405466518032, 129767388074512, 167133602435585, 167128233726465, 167155077272081, 129784549998594]

lemma c1m4_1m4_1m4_0_3 : Ce 10 272 2 6 281029710476850 Gc1m4_1m4_1m4 0 1 :=
  ⟨21, 0x472487248621762157299621173073200730173173210622072447315731863576311729163807290638, 0, 0x543095040, 0x0, (.L 70 0xb34034e2c12c338100b3402c134100d04034204100e0c00010802c13810c138108e04100e04000108038c04108c0410013000533010133003004c10c23810130004c100108e3012c038104038104030100b0000012c10093010893012c304100024000908001330000e00000e30000d08000c2400093c000e30300e34000d50000b0c000b04000d04000304001304000e00000100000e30000030000024000c2400123c20124400114000093c000e08000d08000308000c08000908000b2800032800072800092000061c3006100005100 13 11), by decide +kernel⟩

lemma c1m4_1m4_1m4_0_1 : Ce 11 546 3 7 281103011186499 Gc1m4_1m4_1m4 0 1 :=
  ⟨19, 0x2840a8399731683987311834084018401745983428390732a731843058341839174808390748, 0, 0x603098040, 0x0, (.X 79 0x34b2012032c134c0c114c0c12cc0c134b20100c0c03000c10000c00050c00082c034b0c100b0c114b0c12032c100528014b2812032812c32810cb2810000c00c100100a2c00032c02812c10c12c100b04100b0402cc04100c04004930100c24030124120b3410cb34104b3410402c12022c10c22c108320128320104030130700100c2400002c00001c000c1c000c2c000718000d30000c00000d14000c1400123030122c300548000a2000111c000c1c00001c00020c00050c000a0c00080c001018201038000f3800022c000d2c000c2c00002c00052c000004000a040009040008040003040007180005100 11 13 13 (.L 14 0xa0c00cd28100d28028134100d0c000d0402883410c834104834100d20020b3410cb34100d04000d2c0 3 10) (.L 13 0xa04028d04100d28000d04028334104334100d0c02853410c534100d14014b34104b34100d2c0 1 10)), by decide +kernel⟩

lemma c1m4_1m4_1m4_0_2 : Ce 11 545 3 7 281103011186499 Gc1m4_1m4_1m4 0 2 :=
  ⟨21, 0x6839a7316841974587415841084028409834873197318431284184305834073208342839274818391748, 0, 0x603098040, 0x0, (.X 55 0x1cc04114e30100c3803403013803010c234100c14030114100030000504030100114004134120104320134e14100538104034100c38000d1400001400053800012000054c000920000a4c200b2800093c000d00000d08000b5000001400054c00123c301240001140000d38000038000538000004000c0400090c00020c00010c00093c000d38300d1c00021c000c1c00011c000b280009200001200003200007180005100 1 13 35 (.L 7 0xc14014d30100d30000d14030134114134100d040 5 12) (.L 13 0x72001cd2012033410072002011c10011c01c204100d0c00020400c134120134108d04100d040 8 7)), by decide +kernel⟩

lemma c1m4_1m4_1m4_0_0 : Ce 12 1093 4 8 281176311896148 Gc1m4_1m4_1m4 0 2 :=
  ⟨19, 0x94408422944095029503950694428553949a9449540b841a841794998412949285819491858, 0, 0x6c309b040, 0x0, (.X 46 0x2090c12c124138024100024024100100144004044104e40128e4010ce4013832812c32810403810c238138f44100e44001038000038000f38000238000004000b04000b28000128000044000f44000744001244000b24000124001020000e20000d3c300d38300d20000c2000092000020c000b0c00010c000a0c00090c00080c00061c2006100005100 1 14 27 (.L 3 0xe44044138100e040 17 14) (.X 21 0x40e28100e2800080c028338140e0c120e0c100b20020e2c13832c12832c10ce2c100e2c02c138100e04000e0c02c93810493810c938100e24024138100e040 14 16 15 (.L 14 0xb0c00d02c10102c02c14010100400100c02ca40104a4010ca40101028028e4010ce401010040010380 3 11) (.L 13 0xb0402d00410102c00100402c34010434010100c02c84010c840101020004e40120e401010380 1 11))), by decide +kernel⟩

lemma c1m4_1m4_1m4_1_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m4_1m4 1 5 :=
  ⟨10, 0x5730572447295729863576315731563847314638, 0, 0x2c308b040, 0x0, (.L 38 0x61001091810091801832410090c02480c10080c02000c10c92010091002431010000c00c70010070000011c12431810031c10c22410020c00c00812020010000c01c10c10010c10080800082400022400080000020000070400000400070c00010c0003180003043003100006100005100 4 6), by decide +kernel⟩

lemma c1m4_1m4_1m4_1_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m4_1m4 1 5 :=
  ⟨14, 0x48296831573517385824672073204720873197355831573848314738, 0, 0x2c308b040, 0x0, (.X 54 0x2c31810091401422412c32012460811460810032000050800021802020c12c30811430811830810031800c01810030800c00810832c10000c00010c100d0c10003400013410c134114718100918000218000818000620200718000004000d04000d0c000b0c00010c000c04300c0c300c14000b1400031400000800090800050800092000022000051c0007280000180009180005180002180008180007180005100 3 11 24 (.L 14 0xb0800892c10092c000b0802462c10862c100b1802482c11882c100b2000832c12032c100b18000b0c0 2 11) (.L 13 0xb1801892c10092c000b1802422c11822c100b0802452c10852c100b1401432c11832c100b0c0 6 11)), by decide +kernel⟩

lemma c1m4_1m4_1m4_1_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m4_1m4 1 6 :=
  ⟨10, 0x5829682968246830873197356831673858315738, 0, 0x2c308b040, 0x0, (.L 36 0x51801481810081800051802031811431810031801870c10031c01c00c10030000090c10c61c10090000012411832010c21810030801c20010c00810030000010c10012400010c00090c00080c00081400030430031400010000001c0007180000080007080006080005100 6 5), by decide +kernel⟩

lemma c1m4_1m4_1m4_1_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m4_1m4 1 6 :=
  ⟨14, 0x7931683569249831a835782048208320183859296931683859315838, 0, 0x2c308b040, 0x0, (.X 54 0xb2800832c12832c10032c00002002c00c12030010030000c40013040013032012860810032000021802c20c12020c130308118308100010000110100228018a0c10832810030800c00810031010030000010c10030400020000022c00002c000310000330000430000d0c300d04300d28000328000228000c28000220000020000b20000318000218000a18000a2400072020061c0006140003040000040004040 12 3 27 (.L 13 0x30000b30100030000b3000023012c230100230008a3012ca30100c280003301283301003300 12 0) (.L 14 0x230008b30100230000b3000803012c03010003000083012c830100c200083301203301000300003300 12 2)), by decide +kernel⟩

lemma c1m4_1m4_1m4_2_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m4_1m4 2 9 :=
  ⟨15, 0x163886209635572986357621062276205620632046209724962187248621, 0, 0x203088040, 0x0, (.L 44 0xd24024034134100100d24024a3413432810032800010002800c104300134300100300000c0c10033000c23010033410030000c20013410c100334000734000718000418200510000718000a2400020c000304000200000e1400002800011c000334000134000734000230000030000008200024000b24000a240002200007180005100 9 13), by decide +kernel⟩

lemma c1m4_1m4_1m4_2_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m4_1m4 2 9 :=
  ⟨14, 0x86207620963586355620462063201638762157299724962187248621, 0, 0x203088040, 0x0, (.L 40 0xd14034114100114004014100d14034314104314100314014a0c10032800010002800c10430010030000cb0010030000c20010032c00c22c10c134100d0c000d04000304000d30000130000c24000308000b08000b0000020000031400011400000820001400002800052800082420081c0007180005100 5 13), by decide +kernel⟩

lemma c1m4_1m4_1m4_2_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m4_1m4 2 10 :=
  ⟨11, 0x8621a63597295729762187249638a724a62197249621, 0, 0x203088040, 0x0, (.X 42 0x61001811011401010401010001001030010000c00090c12090c10090c00c22410060400401810050000011411011412011410402010c02410000400030410000c00c200100224000600000200000900000a08200a0020062800051000062000092000002000020c00050c00040c00061c0006040005040004040003040 8 0 22 (.L 14 0x80400442010042001032010080c00080401052010c52010452010052001402010402010080c0000200 1 8) (.L 13 0x40c01080c10042000080c01012010c12010080401062010462010062001802010c0201000200 3 4)), by decide +kernel⟩

lemma c1m4_1m4_1m4_2_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m4_1m4 2 10 :=
  ⟨11, 0x87249638a6359729862176215729a724a62197249621, 0, 0x203088040, 0x0, (.X 40 0x52401412410402412802410401c12801c10011400401410090001c00c124300100a0002412810012810030000c80010080c00c22010010000030410030000c20010011400080800051c000128000124000a2400010c00020c000a0c00090c0005000008000002000007000006082006002005180005100 0 7 21 (.L 13 0x90c02470c10072400070c02411c10c11c10011c00451c12451c10051c01401c10c01c1007000 3 9) (.L 14 0x12400472410072402431c10011c00070c004a1c124a1c10ca1c10072800401c12801c10070c0007000 9 1)), by decide +kernel⟩

lemma c1m4_1m4_1m4_3_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m4_1m4 3 9 :=
  ⟨12, 0x872406220724073017304724732076215729962197248621, 1, 0x1c10870402010882c0, 0x9802, (.L 15 0xb0000000050012c10010800012c000228000828000a2400010000000820040000072030071400061400040c0 0 11), by decide +kernel⟩

lemma c1m4_1m4_1m4_3_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m4_1m4 3 9 :=
  ⟨13, 0xa6210622072476215729872407301730732047249621a7248621, 1, 0x1c10870402013081c0, 0xa802, (.L 19 0x1c00000050011c100c04004230100c08000204000c2c000b18000030200008200900000100000b2800092000011c00051830051000040c0 7 0), by decide +kernel⟩

lemma c1m4_1m4_1m4_3_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m4_1m4 3 10 :=
  ⟨13, 0x7240622a6358621572976210730173073204724a621a7249621, 0, 0x1c1087040, 0x0, (.L 22 0x4004200100004004a00100a04004228100204000b08000a08000b30000b18000a0000020000090820090020091c00081c00051830051000040c0002040000040 1 0), by decide +kernel⟩

lemma c1m4_1m4_1m4_3_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m4_1m4 3 10 :=
  ⟨14, 0x724872406220730173047247320b621862176215729a621b7249621, 1, 0x1c1087040201188305, 0xb802, (.L 22 0x530000000514130100604004218104014100b18000b34000608000014000004000204000130000b2800092830091c00081c00051820050020050820051000040c0 12 5), by decide +kernel⟩

lemma c1m4_1m4_1m4_4_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m4_1m4 4 9 :=
  ⟨22, 0x1730172916380724732047246320462096218621572976219760062207308620562076209724963587248635, 0, 0x30308c040, 0x0, (.L 94 0x28028600100600000628000918128918100624018124100904000c24104c24100c24000c04024330104330100c0c030d0c10033400d43410143403425010140803020c15030810060000081810062003480c118320100308000320008f0c120f0c10033c00c83c104030124a0010062003480810c22011822010c23410c23010062400831812431811810c124304100318000610000510001434000e14200f38000220000f2000080000083400081c00031800151c301544000350000c08000308000c2400032400033c00133c00023c001220000220000f20001140000c00000900000800000c34000234000834000f38000c34200c28000928000028000b2800030400060400090400000400081c0006100005100001100 10 0), by decide +kernel⟩

lemma c1m4_1m4_1m4_4_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m4_1m4 4 9 :=
  ⟨21, 0x86214724a621073007245620762157291729732017301638062246206320762086209724963587248635, 0, 0x30308c040, 0x0, (.X 80 0x38c04134c04138c0c134c0c121230101230048230150230100c20030320100c0805020c13030810030800032000860c12060c10031800c81810c22010884815122010c250104050150e34100e3410c110100310000220000818000510001230001220001250001408001420001120000f14001448200e50000e00000a44300b2800073c200718000e34000e0c000d0c000e30000d30000330000e50001250000d50001208000308001408000e00001400000b4c001220000220001120001020000f14000e04000d04000304000c04000004000504000b280003180009180002180008180007180003100005100001100 20 3 5 (.L 7 0xc20031420100c500014200303501203501003500 8 12) (.L 26 0x110010e04100e04039404138d04104334100e10004338110338100e0c000d0c03800c13400c138300134300100d00000d04001434105434100300000d5000140400140c1343501043501003500 4 1)), by decide +kernel⟩

lemma c1m4_1m4_1m4_4_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m4_1m4 4 10 :=
  ⟨30, 0x56204620a729062207301730962086205729a7308621a620732117297620732087244724632016380623a638a621972976219621a724a63597249635, 0, 0x30308c040, 0x0, (.X 138 0x3411011870411470411070410011c01c20411843410171401445c100108000114000d1000840411840411440415c11013411010010800175000940411540415c15013415010015000445010845011845010011000141000431015c31015031010031001070c10070c00d01c10074001c24010024005030814030811c20c11020c10020c008b0c11c340108340100b0c00da2c118c34104010134010151114134350118f34130f3415035c11035c10c21c10c21015030410c26815c134100134118e30109a1c10142400170c000948000b6800026800021000165c201648200f58000768000740000710000f34000f3000061400131c201310201314000510000f74000b0800070800015c001150000150000f58000100001c74200b7000010c000b0c00020c00170c00140c000b68000768000268001b68001a64000f18000718001864301838000638000f34000134001734001434001634000334001424001114000114000714001514001414000614001314000948001140000340000f30000630000e30000d30000b280009200007100002100000100006100005100 4 6 22 (.L 13 0x171805d41810171800141805c11815011810011800451815c5181006140504181144181006100 6 23) (.L 14 0x11800571810171805d418100118001418004d1815cd18150d181006340044181344181014180006100 6 1)), by decide +kernel⟩

lemma c1m4_1m4_1m4_4_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m4_1m4 4 10 :=
  ⟨38, 0x731b620b638b7609620862173211731b7240623172987245620862057291638472473204731573186357631962147297621b62197291730762006220724073063204620a724a63597249635, 0, 0x30308c040, 0x0, (.X 180 0x402c189d68120c6c16cd20101b3003c26c13026c10026c06c30813c20c12c20c100d20001b2003432016c32010020c00032000850c12050c10031400c814169f3410c22016c220135c0c16872c189d0416cf30109d6c13dd6c135b7013c16810403c13cc20134c2010883013ce6c130e6c13cd38130d38168e34170e3410ce3410837413c374189d0c139d0c135d0c16861c139c74135c7412c96811c96811896810c23c169b7c13df6c135f6c124a18125428100e70001d70000d70001c0c001c6c00210c001a18002470001d70001c0c001890201884201824000220000818000e74000e0c000e6c002570000f20000f30001b30001f6c001a24001924000950000d20000d30000520000464200510000a18000830000818001e94301f78000188001f3c00023c00223c001f68000168002268001f4c000f38001a38001338000174002274001a74000e74001f34002234000f34001a34000e34001d3400022c000f2c000d2c002570002470001d70000184001c8c001a6000010c00020c00220c001a0c000e0c001d0c000d0c001c0c00210c00203c202030200d80001f6c001e6c001a6c000e6c001d6c000d6c001c6c00036c000a24001a24001924000b24001824000d5c000214001614000314000100000f00000b00000a18300a5000095000155000022000052000124c301240001140000230000f30000e30000d30000830000b1c00091c00081c000a180009180008180007180005100 3 15 4 (.X 16 0x2cf68100f6802cf0416813c136268102284068188184188100188004f8812cf8810013c00223c00433c18833c100f0c0 11 34 3 (.L 11 0xb0c00da2c101a2c068d2c10cd2c100d2c000b0c06a22c13622c10e22c10222c0 3 11) (.L 10 0x210c084b0c100b84000b0c08412c10c12c10012c00622c18622c10222c0 3 33)) (.L 7 0x1b20020f6c100f6c000f2006c33c12033c100f0c0 8 27)), by decide +kernel⟩

lemma c1m4_1m4_1m4_5_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m4_1m4 5 5 :=
  ⟨31, 0x1638572996380724862107319621172976211731872486209724062396208635762007301730472463205724732147294731763173205731562046200622, 1, 0x50201404021260851a, 0x9802, (.X 135 0xc00010c00020c10420c10020c00c50814426014826010c004160a0811400810010c00c40410401015175410021401490815171c110a0410040c001100000010000524044900110900114024100024044e24100e2410012410010812420410806011d63c15563c10023810050c11050c14543811d66810144400110800110400113800114800112400110c00114000116400145400143800134020133800171c00141c001564300854000238000224000204000124000014000718000818000a08000108200a04000a6000026000020000000400000c000060001654000238000e2400001400031830050c000010000510001720001750000f68001e28000f58001a60201a58001444001674000a08000d0000020000117000144c00006c00171c00141c001a1c00161c001164000a60000260000060000a04000204000004001754000854001454001654001438000238001338001148000248001140000f14000214000014000224000124000e24000c34300c10000b10000a1000011000051000091000081800071800000c00050c00040c0 24 17 3 (.L 9 0x10c00510c10110400110c00404410c0441011000018441011600 3 1) (.L 14 0xf1c000f5401d43c15543c10143c00141c03da5011da5011d4681014680000005018480491601011600 7 15)), by decide +kernel⟩

lemma c1m4_1m4_1m4_5_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m4_1m4 5 5 :=
  ⟨34, 0xa82918305824a7216720482408306738583117388320732087209720a7200831a824a7380723483118314738982418299735872183219721682987316831572047200722, 2, 0x5c20170402c368b38c2117882c6, 0x6401a902, (.X 205 0x68010138030164004128878104438158438120a3c138900104024178b4410016406570410405c100110011c04104070101c1000195c00007000005c071f0015df0010007c00017c14426013c26010007c00026004420017c20012820013c20012400816000810010812410811c818101c10011670100c68100b7807952c11c82412560411160410046415c46415846410017013842416442410585c179d54121e0017407810013012072812ca1c13073810027415db0010566010966010013c00193c00023c00113c00043c001d78000a7800123c000024000004000038000064000008000074000060000078000058000010000d48300d1c000b1c000a1c00123c000a3c00083c00163c00006c000078000e1c000e6400193c00133c000b5400206c30205c00185c00067820081800087800176c000e1000051000191000171000033830036430040c00144c20155000163c00043c00081c000024000084000004000904000038000938000030000130000068000c68000170000064000964000e64000008000908000108000074000274000060000960000160000260000144000244000b44001d54000b5400017c001c7c00027c00005c00015c001c5c00195c00205c00185c001f5c000d28000228000b28001128000020000920000520000a20000078001d78000878000058000958000108200174200158000e58000c58001c5800195800025800185800006c00176c000010000910000110000e10000510001a10001910001810001710001610000b5000155000133c00123c00113c00103c000a3c000e1c000d1c000c1c000b1c000a1c00081c00091800081800071800050c00040c0 15 22 2 (.L 21 0xb1c01c92c10092c000b1c02462c11c62c11cb18100b18000000501178044a78100a78078028128800100028000020028f00120f0010003c00163c10163c0 7 11) (.X 28 0x43c12443c10443c10013c12413c11013c10093c00013c00043c02403c10403c11003c13d104100144004044100044001844101844044f6012583c11183c10003c00183c00163c12563c16163c11163c10163c0 25 1 15 (.L 14 0x1908008064164908100908009924100064000964000f64124f6410190800193c00816413c1641001640 2 25) (.X 11 0x301381300381399581399001001380000640019580399041001641581641001640 12 14 14 (.L 9 0x1a10010568100568001a10014368110368101a0c000004400e300 4 26) (.L 3 0xc58058e30100e300 22 12)))), by decide +kernel⟩

lemma c1m4_1m4_1m4_5_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m4_1m4 5 6 :=
  ⟨31, 0x824a721183168291738482487219721832118294831683197356824873173204720a720a7380831a8240723083087209824972083201830672057200722, 1, 0x5c201704020a748197, 0xa902, (.X 120 0x130000130400024c10424c10130804d00810024000914010130800914c15984812807412407410104c14504c10504c15985c14000810010814010810062810100404040410401010044000040000001800002400134400114001110011910012510014c044140044119558100044000144100044000244104244101324000a24000124000d24001118001124000534200714001d0000130000004000000400024400021c000204001104000020000008001848000e08200e04200f3800161800032030040c000d24001124000a24000124000b24000020000400001d0000130000007800000800166000165400165c001d5c00177420185c001c2c30167000157000044400024400186c001a3c00165000046400184800174800021c001618001518001118000a18000718000440001350301340000040000240001240000404000004000204001104001004000f38000d24000c24000b24000a2400002000071400061400040c0 10 23 33 (.L 14 0x132404c12410132400012404c024104024100024001d24101d24024a74101d28000000418a5c1017280 9 19) (.L 17 0x121801964810164804975810165c00161800121805865c159718149718101718000000501718001d28018a5c1757281017280 6 18)), by decide +kernel⟩

lemma c1m4_1m4_1m4_5_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m4_1m4 5 6 :=
  ⟨34, 0xb820b8387838092448381838482009301930492493201931b9240823093149319831693183207931a82179299321b8211929a8359821a9247820a8209820682058200822, 2, 0x68201a04021528818d2ce7cb49d, 0xba027401, (.X 183 0x6cf3015452811c91814806c13806c14007414807413807414400414000411c95013d048128114144f04128f0412821412cd28124d2815020012420013ce4011d418140800148800101b74100c3c06d13013d130144f6c10113813d13812c73412473414122c174b48101b0000016c14112014912011ca0010802810010815092c134b2411cb24101050000b5000140400143c00142400140800141c00065000215000115000140400140800048420040c00144c00050c00050400050800010800016c001f6c000528000128000f28000a24000a0800164c30162c001048001038001000000100001b0000143c00013c001b14201b04201b08201b3c00003c000f08000020000048000008000038000028000f28000b24000b48001148000e40300e48301138000b1c00001c000a1c00081c00050c001514001140001130001d2c00162c000d2c00102c000610000650002150001150001104000504001480001d7c001d6c00116c00016c001f6c001d00001100001e00001000001a00000100001b00001d3c00113c001c3c00103c00013c001b3c00003c00196830195c00185c000528000d28000b28000128000028000f28000624001624001524000b24001424001120000d2000102000002000144c001148001048000b48000048000f48000848000508000108000008000f08000a08000908001138001038000c38000038000f3800061c000d28200d1c000c1c000b1c000a1c00091c00081c00060c00050c00040c0 0 20 11 (.X 12 0x515010115013d15014415010015010115000140400143c04405010405013c0501014000 15 11 8 (.X 6 0x75b48101b4806cf48100f48048b3c100b3c0 16 29 14 (.L 9 0x1d3c03d274101d4800000057dd38101d38049074139074101d400 15 29) (.L 16 0x1f6c07cc6c100c6c030e6c131b38100c7c001f6c001b38030e7c16ce7c16df38101f38000000401d48049074101d400 27 31)) (.L 15 0x8009000101000001440101050001008050140108140101004050f40104f40108f4010103c040b3c100b3c0 2 0)) (.L 24 0x81c01c62010062000061c020d1811cd18100634000004501528054928100a24028024124b28100b2802802c12c700124700100b0000002400001c02d40012540011d4001014000 7 8)), by decide +kernel⟩

lemma c1m4_1m4_1m4_f0 : Ce 10 273 2 6 281029710476850 Gc1m4_1m4_1m4 6 0 :=
  ⟨35, 0x47248635862157310731062396208620063576201638972956204620632007309635063806227320173076217631962117315638463887244731172997245729072947297321, 4, 0x2df24b18854561509130448c1e1516414550, 0x5401100098045405, (.X 282 0x14d2c10813413457413dd14131454171550135e08170f6013c474105d1014203412c304140b8017400c10800c18430012c30011cf4c164f4c13401410c01411c500110500134c1812cc18150c1814cc18148c18140c18134a78104274100274169d0811de6810210c02c330184c0c160c0c140c0c11dd78184d0c12cd0c17165415914015514015984415584413122c12d04815946015546012546013450810c508104508100508179d70115d70109d7017041c13c71013d91c11076413402812d04c14504c13d340120018130600100f70001c58001c54001c50000d74000c74000f74001c74001674001574001474001d1c001d18001d14001d10001d0c001d08001d04001d00000d78001e74001e1c001e28001c74001c14001c08000504000404000204000a78300a00000700000500000400000200001c64001b70201b64000764000464000b14000c4c000c40000640002040001240001140000a1800060400060000131c001318001c58001664001654000b40001840001640001540001440001340001140001f18300c7c000c74000c4c000c18000c0c000f4c000f40000e4c300f38001650001558201550001474001424001420000b80000d40000b40000300000100000d30000d84000c84000d78000d2c000c2c000c60000f60000b60000f70000c7c001858001c58000c54001854001c54001654000f88000c50002150001850001c50001650001550001e74001c74000c4c000f4c000d28001e28001e68001d68001824001424001420001e1c000f1c001c1c001b1c00141c001d1c001a1c000d18000c18000b18001418001318000a1800202c200d80000b80000d14000c14000f14001c14001414001d14000a14000714000f10001c10001610001410001d10000710000610000510000d0c000c0c000b0c001f0c00050c000c48000b48001448000648000d08000c08001e08001c08001d08001a08000708000508000408000308000d04000b04000604000504000404000304000204000f64001c64001b64001664001364001a64000764000464001844001644001544001344000c40000b40001840001740001640001540001440001340000640001240001140000f38000d00000c00000b00000a000009000008000007000006000005000004000003000002000001000 10 20 4 (.X 18 0x1800061400100a58100c54030654101600000664000658165618101618001518059418155418101418018a50100a501594281014280 6 28 23 (.X 1 0x1c180 16 2 2 (.L 40 0x1674075058101640059540100000441574101574055074101540058640154640174640100640019d40101d18019474141474154c74150c74140c74100c74001474031074151074101d40041374101d4c07424c17423014cc08174530100c14031014100c0800054003100814d0081742401142401002400 29 22) (.X 7 0x1c400450081782401702401742401682401002400 4 19 22 (.L 43 0x140005070010141c00070005211c10211c10211c000004500448048b10100450101410051010100440010540110548100b1000054801052c148b14140b14151000100b1402d014114d40100d40100d40000540001000034240114240100240100240041308100540041314100b1000044001444c10844c12d3101413101013100 0 20) (.X 71 0x80b7016824c14530813417010c170180b74101c04001c00004670100670118c70100b70001c1803507013107012d07011907018107010d070171d3014d068100c74000b74001d80001c40001a4003107412d074181074171d40169d40101d40075e40169e40101e40001368041378169e4c100c70001e4c001d4c031370119370179c4c175c4c170440100f4003c740170740174740101c4c00044007044c14131010131000130800074007874c17074c17474c16874c11074c10874c14131c17194c16994c10131c00136401c44c16444c1013100 3 29 36 (.L 51 0xb1401422c100b08001a0802d30816930810130804d108100244000008501814014060114b60100b60109e2c101e2c000b60079c2c161c2c12e07012e078101e80079d80171d80101d80080d74100d74000b70001c80075c3412cd70180d70100d7003437010181403457010c570161c14101c14001800034070114070161c00101c00071d00101d00001c0c034374100374171d0c101d0c0 5 11) (.L 22 0x540040f14100f1400054003d81414181410181400000840024404530810130800834c10054004d00c11434010130c00030800034004dd0c109d0c141d0c101d0c0 16 5)))) (.L 71 0x210008470010070001d900101900065600101600059000100d40100d40001000035d40101d40140b74100b7402d274141274101d4800211c074448100004574648100648049018174640100640035c40119c40101c40101c4004147010044807045014941013467412c67414867414067415840011c400164400101d0003417412c174100174101d04074404101610001410000464000400058610150610148610104610164610100610101c50001c00001d18000610000664034670150670140670100670159c18175c18111c18165c18101c180 0 33)) (.X 17 0x61400100650160c00150c00101418000c00001800018050131400161400101400000550101414018a50114a50100a501014280 9 24 6 (.L 3 0x9000018241018240 0 9) (.L 8 0x142005062010081800000c57c32410090c00d8241018240 8 20))), by decide +kernel⟩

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
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m4_1m4_3_3 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m4_1m4_3_1 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m4_1m4_3_2 H3 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m4_1m4_3_0 H3 o o'
  have H4 := snoc H3 R3
  have R4 : Tru n d b i j (Gc1m4_1m4_1m4.getD 4 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c1m4_1m4_1m4_4_3 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c1m4_1m4_1m4_4_1 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c1m4_1m4_1m4_4_2 H4 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c1m4_1m4_1m4_4_0 H4 o o'
  have H5 := snoc H4 R4
  have R5 : Tru n d b i j (Gc1m4_1m4_1m4.getD 5 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_5_3 H5 o o'
    · exact gs e [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_5_1 H5 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_5_2 H5 o o'
    · exact gs e [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_5_0 H5 o o'
  have H6 := snoc H5 R5
  exact gf e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1m4_1m4_1m4_f0 H6 rfl
def Gc1m4_1m4_1 : List ℕ := [92405466518032, 129767388074512, 129754502078720, 129785322001169]

lemma c1m4_1m4_1_0_3 : Ce 9 16 2 6 281442027337266 Gc1m4_1m4_1 0 1 :=
  ⟨20, 0x57314731763186350724572947248724732117310622762186210730173073201729163807290638, 0, 0x543095040, 0x0, (.L 73 0x42801052812831410042802811010011001020410010800031400850410c114128114100114000108014604108604100118004c1810063001803010003003010010c214104014128014108518100028000128104328104018108018118900100128000b2800063000050000122c00090000091800061400051830051000040800091c00081c00134830114c00010c00032c00122c00114000093c000838000918000614000100000900000600000500000d10000110000510000130000128000328000b2800091c00081c0003080006080005080000080004080 10 4), by decide +kernel⟩

lemma c1m4_1m4_1_0_1 : Ce 10 34 3 7 281446608570179 Gc1m4_1m4_1 0 1 :=
  ⟨33, 0x684197458741973187310841974858416730573027487430284168390733843118410840184028409730873018349430283984305834073208341839174808390748, 0, 0x603098040, 0x0, (.X 140 0x28f0c128e20100f0c03c00c100e2000000c020338128e0c100e0c11c92011cc20120330100c0c02032413090c11c90c10090c00ce2410000c00c100100938000e0c000e0412413810c138100138038f0410013c00523c129320104e2810ce2810c23812023812520c11d20c10403810832012412011c120120340129c4c100f4802520411d20413c14810d230121230124c4811cc4810403c12912014d12013c50011cb30100c24000c1c000c4800014800094800120c00121c001b4800014000146c30144030144400112000001400053c00014800120c001220001944001d14001b48000c48000c0c000c20002064302078001f78001c74000c2c001c28000100001d14000014000a3c00003c00053c000b60000c24000124000a38000038000f38000238000938001c4c000a4c001b48000c48000148001268000a44001444001944001344000140001760201754001654000c0c00010c00020c00090c00120c00100c000c20000120001420000920001320001220001120001020000320000d3c300d38300d1c000c1c00011c000b1c000a1c00091c00031c00081c0007180005100 8 10 10 (.L 10 0x100c00ca40100a40040128100128000a0c00482814082810c828100a200 3 16) (.L 7 0x31c01ca0c100a0c000a1c00c82811c828100a200 7 3)), by decide +kernel⟩

lemma c1m4_1m4_1_0_2 : Ce 10 33 3 7 281446608570179 Gc1m4_1m4_1 0 2 :=
  ⟨20, 0x8345841974568418741683984312841873197310732084028405834983484302839274818391748, 0, 0x603098040, 0x0, (.X 53 0x1050c11050410c21c10093002413011c13011c01410090400001402400411c00411410011c824104330100c04000d30000d4800092000091c00090000104830103c000928000b2800094c000d30000c04000708000d4800113c00103c000900000100000700000200000b38000114000d0c000c0c00010c00020c00050c000928000b280009200007200001100007203007100002100006100005100003100 0 7 25 (.L 20 0x710010c1c100c1c03031c100c1003011010011001020411010810010800070c00870410c11c100c1c00011c03091c10491c10091c02401c1007000 4 7) (.L 22 0xc1003031010031001070c100c1003011010c11010011001020411010810010800870410011c00070c00451c10c51c10071400401c10801c11401c10070c0007000 4 12)), by decide +kernel⟩

lemma c1m4_1m4_1_0_0 : Ce 11 69 4 8 281451189803092 Gc1m4_1m4_1 0 2 :=
  ⟨28, 0x7951a855985119506951794929513858694409493840a944954198413951394909440950a841284008422950954039502949285819491858, 0, 0x6c309b040, 0x0, (.X 120 0x1503011500c11ca4013871410051c01521c11500411504813092010102802804011804011c04011500010100004120010c22011815410401810004800014811c14810c218138c0c10111401544410011c00401c138f30124f30120f30100728118a1c114a1c10041410182810061011c93813ce24101028000154000a1c00001c00061c00081c000d54300f34000f3000092000093000091c001828000a1c000a1800001800061000173c000e24000460300428300418300510000e1c00051c00182800115000100c00020c001b5c301b64001a64001004000304001800000a0000010000173c001638000338000f38000a18000218000018000354000154000f34001014000a14001414000314000114000014000614001314000f24000e24001048000148000548001120000220000020000f20000620000920001030000330000130000f30000e30000d30000530000b1c000a1c00001c00091c00081c0000100006100005100 5 3 17 (.L 17 0x101c04061c10061c01c11810101800011804031810431814011c11850411c50411c11410031800011401850c1043141003140 7 16) (.X 22 0x30e1412003010003003030012020410020400860410030000011800065400060c12060c104318154318100300000318000e1400050c11850c1383141303141003140 8 3 11 (.L 7 0x5300148301005200008300143201303201003200 12 5) (.L 27 0x112004452010052001412010011401510412110410111400112000110400084420083000081c04480413012011c12011462011c6201001200006200055201195201015200008300543201303201003200 8 17))), by decide +kernel⟩

lemma c1m4_1m4_1_1_3 : Ce 9 1 2 6 281442027337266 Gc1m4_1m4_1 1 5 :=
  ⟨10, 0x5730572447295729763186355731563847314638, 0, 0x2c308b040, 0x0, (.L 40 0x51801491810091801832410090c02480c10080c02000c10000c00c70010052402431412431810070001c10012420c12020c10020c00c00812020010031c10000c01c10c10010c10010c00070c00011c00022400020000010000022000092000002000051800030430050c00010c00070c00060c0005100 6 5), by decide +kernel⟩

lemma c1m4_1m4_1_1_1 : Ce 10 33 2 7 281446590744370 Gc1m4_1m4_1 1 5 :=
  ⟨11, 0x48296831973557358731582467385831573848314738, 0, 0x2c308b040, 0x0, (.X 43 0x831411031410031401400c10031c10051801421811c30811420c11440c11c31010031000c21011421010021800831810020c00c00810030000010c100a0c100a0000c128100128100718000a04000a0c00010c00021400031c00021000051000021800031800090430090c3009180008180007180002000001000005000004000 7 3 24 (.L 13 0x50001470010051c00070001421c10021c10021c00861c11461c10071801831c10031c10031c0 0 5) (.L 14 0x21c00851c10051c01401c10021c00070000841c11441c10041c10071000831c11031c10070000031c0 7 2)), by decide +kernel⟩

lemma c1m4_1m4_1_1_2 : Ce 10 17 2 7 281446590744370 Gc1m4_1m4_1 1 6 :=
  ⟨10, 0x6829973587315829683068246831673858315738, 0, 0x2c308b040, 0x0, (.L 38 0x51c01c91410091402431410031401440c10031001000c10000c00c60010060000011810051c01431c10c51011432410c21410031810030801020010c00810000c00010c10030400060c00090c00091c00030430031c00081c0006040000040003040000080005080000100005100002100 7 5), by decide +kernel⟩

lemma c1m4_1m4_1_1_0 : Ce 11 81 2 8 281451154151474 Gc1m4_1m4_1 1 6 :=
  ⟨14, 0xa8355929683548209831793183201838692478206931683859315838, 0, 0x2c308b040, 0x0, (.X 55 0x1000031012c31010031001020c10831410031401400c10030000cc0012cc0012470810052400021c01422411c908100c0000013010090800832410033010832c10030800c00810030000010c10033000030400032400092c00080c300804300920000330000304000c04000500000100000d2400032400050800000800090800032c000c2c00092c000a10200a1c00091c00021c0009200007180005100000100002100 11 3 28 (.L 13 0x52c01402c10052c00002c01422c10022c10022c01492c10892c10092c00032c12432c10032c0 11 5) (.L 14 0x22c00852c10052c00022c01402c10802c10002c01442c10042c100b1000832c11032c10002c00032c0 11 2)), by decide +kernel⟩

lemma c1m4_1m4_1_2_3 : Ce 9 1 2 6 281442027337266 Gc1m4_1m4_1 2 5 :=
  ⟨20, 0x86351638732187240623863857247620472446201729562043204731573176315320572947296320, 0, 0x242009040, 0x0, (.X 156 0x938024738125038124f38100b2802c428100428010d2811c82c100b2002c42012ca20110a20100d1001083412883412070811002810073803911c10111c00072404411c12c11c12411c10011c12470412070410831c10070400072400072000070c00032000031c30040c00042002c40410040410c11012011010011001120410111c01c64410070400012001c30414830412c30411030412030410120c00040c00010c00460c10060c00c21811c60810070800060800030801c00811800810c00812000810000800450010850010c518100518108518104614100b1001c02c10402c11002c10c02c10050000010c00011411050410c504101204004048138c20100720000d20000320000d28000a20000c20000124000408000b00000100000a20200a0000002000111800071800103000061400072c001104000704000604000504001210000518300510000110000d28000b2800042800044c001124000724001024000124000f2400070c00060c00120c00050c000b0c00040c000700000600001200000500000b00000100000400000a00000300001138001038000c38000f38000938000720000d20000c20000b20000420000a200009200003200000200007080006080005080004080003080000080 8 14 16 (.L 19 0x38000b38100b3802ca38100a38028d3810003802c73810073810073801c938100d3800093803483812c838128838124838100838100e200 14 0) (.L 20 0x408010e08100e0800833810033800c13810013800093800473812473810073800013800043800033801c83810483811083810c838108838100e200 2 4)), by decide +kernel⟩

lemma c1m4_1m4_1_2_1 : Ce 10 33 2 7 281446590744370 Gc1m4_1m4_1 2 5 :=
  ⟨12, 0x683117386738182997358731483183214738582948297320, 1, 0x2420090402cb24b143, 0x6401, (.X 26 0x61410001400011412441410c41410011400000c00041400061400020000090000010000001800022c000b1430062c00002800091000081000061c00011400001400061400041400000c00040c0 0 9 32 (.L 3 0x9140140241009000 5 9) (.L 8 0xc00050c10050c00000052c2241002240080241009000 3 0)), by decide +kernel⟩

lemma c1m4_1m4_1_2_2 : Ce 10 17 2 7 281446590744370 Gc1m4_1m4_1 2 6 :=
  ⟨12, 0x182997358321683117386738483187314738682958297320, 1, 0x2420090402c818b143, 0x6401, (.X 32 0x80800020000802011480010880010080000012010042011891410c914100914000600000100000300000b24000624000804000814000914000814300810000a1000080800090c0008000007000006000001000005000004000002000003000 0 6 4 (.L 11 0x30000050c10050c0000005008180202181008180006080200181080181006000 0 3) (.L 3 0x6140140181006000 5 6)), by decide +kernel⟩

lemma c1m4_1m4_1_2_0 : Ce 11 81 2 8 281451154151474 Gc1m4_1m4_1 2 6 :=
  ⟨13, 0x1838783849317931693119299831a83593214838692959298320, 1, 0x2420090402c92cb283, 0x7401, (.X 35 0x90802400810000800880012880010802010002000012010062010062412c42810c42810000c000100000b00000024000030000b1000000800090800012000002000022000002800042800082800001800092030092830091800081800041c00061400000c00040c0 2 11 29 (.L 5 0xb2802802c100b0000022c100b080 10 11) (.L 6 0xc000a0c100a0c00000052422c100b080 3 0)), by decide +kernel⟩

lemma c1m4_1m4_1_3_3 : Ce 9 1 2 6 281442027337266 Gc1m4_1m4_1 3 5 :=
  ⟨27, 0x173007307320073117317321062257244724862076204621562086351638463557296320862187244620472976317621573106234731, 0, 0x541095040, 0x0, (.X 172 0x1892810081c02031c10070c01d10c10110c04450c11c50c12402c10402c100a2402442811842812c43414411411c11410011400010c04410811c10815020412020411420411020410c20410020400400812420010011002440812040814840810421010011400421411021410801411001412c228101210008c48110c4810123003184810840c13463812063814863811063810853c13491812091811091810c91812464c14893010832012832011432011032013d03812d038124e4c118e4c10110400114000101c000e44000e4c000e40000e1800131800142000183000146400063820091800170400165c301654000714000010000110000b1000140c00090c00080c000228000250000e50000e44000e34000224000e24000d24000220000e20000a20001420000920000e4c00094c000e4000114000113c00103c001a64301a60000e4800094800184800146400020000140000090000023000093000183000021c00111c00101c000204001704001104000004000704000054001654000e18001418000d18000918000818001318001218000718000214000a14000814000f1400001400071400022c000a2c00112c000d2c00092c00102c000f2c00002c00012c00052c000200300210000e10000a10000d10000910000810000010000c10000610000510000b1000020c000a0c00090c00080c00070c00060c00050c00040c0 11 2 4 (.X 29 0x92c00062c024a2c118a2c124e2c118e2c10405010140000015010140401c12015080410080401411c10c11c120704100e2c00062c03812c11812c100e04000004000704000118000a2c00012c02822c10422c10022c0 4 14 18 (.L 48 0x61401881410081402071411871410071401461c10071800061401c31811431810060c00d418114a20100a2000081c00081400142000140c00071800141800081805011812011811411810c118100118000614004218114218104220100220000218020e08118e08121404104e50100e50000e20008138150138120138118e04100238000e04008438104438100e100 5 6) (.L 21 0x62c018d2c100d18000d2c01933412d33410132c03494c12c94c100d4c00094c03444c12444c100d4c04ce3412ce34100e3400131003443814ce10100e100 11 6)) (.L 67 0x131804cf18100f1801923c100f4804843c100f1003c510100510010914100914014b2410092c03cb1812462c10062c00121800062c00121003c41814841812c41814861010061001931011922c10133c04ce3c118e3c13c24812c24810131004ce10100f4803ce48100248000e3c000e48000e10048e0813c23814823811023810023803900810024004070810021c03910814110811d10813913c10113c04423c11023c10024400023c00122c038b08144b08140b0813cb0812422c14822c11422c11022c10022c0 6 19)), by decide +kernel⟩

lemma c1m4_1m4_1_3_1 : Ce 10 33 2 7 281446590744370 Gc1m4_1m4_1 3 5 :=
  ⟨26, 0x8311830832048240824472017384738683168291831182997218721873197357320832167380722083098249738583107234831, 1, 0x6010980402d11cb012, 0x6401, (.X 134 0x30e10150100130238110b3010013000023803420413020412820413810810811012c11010011010c11015040410094000532414132410464c14064c100108004008124200130200128200104634100634128634108c34100c34118d30104b18140b18100b1810012c024b08134b08130b08118b08128b0810422c14880011c80011895013083810040400015000012c000100001904000f64300f2000020000091800091c000218001418000b18001318000600000628000d18000c2800083800080000061400090400040400190400094800090800040800010800095000045000125000023400181430185c001758000430000230000d3000092c00042c00012c00022c000d2c00110830110030112c000c2c00094c000918001518000218001418000d18000c18000b18001318000f20001220000c20001140000c40000b40000438000138000f38000238000c38000838000900000400000100000200000d00000c00000b00000600000800000928000228000d28000c28000b2800062800002800091c00081c00061400040c00010c0 1 9 4 (.L 47 0xd28028434100428028c10100434000430034610130610100c00030a00110028100028028d00100418010218100408000228010d08118d08128d08100434000d00010134108134100134100418010318134600108c18100c18100134000c1800060000060c03460413011810011810c1181346081002181002180189081009080001180081241189041009040 10 13) (.X 15 0x10018104018100418000600010118100118118a001000280001281001180001280001241189041289041009040 0 9 14 (.L 16 0x2500081501504081004080094101004500001500106501046501002500014180080501180501014000509001009000 20 2) (.X 4 0x494001014000509001009000 7 9 33 (.L 8 0x94802404810120000000054501c10101c04091c10091c0 18 9) (.L 3 0x1c00091c10091c0 7 0)))), by decide +kernel⟩

lemma c1m4_1m4_1_3_2 : Ce 10 17 2 7 281446590744370 Gc1m4_1m4_1 3 6 :=
  ⟨30, 0x472007350831482418308320473808241738673897211831182908306829872198249720572087206720732007228321973587314831683107235831, 1, 0x6010980402c250b0d7, 0x6401, (.X 156 0x2070c12050c10c01410001400401c11470010070000070c00011c10c11c10070401d30410014c004d4c10133404ce34100e34034c3810092c10c92c10002400090c000c2410cc2410083c02043c15c60c15060c100c3803043813443811c82c10010c02000c13000c11c00c10400c11c20414c20412020011c20010400810454c108e4c11474c10441410041410c41412040811c40813840814c408130210104210134210138134108134100130108130100c04000b0400013800010000010800011000013400010c00016c00081c00070000070800074c00071400071000070c000c0400126c301218000740000c28000b2400194030196000085000000c00043c00040c00060c000740000c24000a24001d2c201d2420087400082c00085c000b5c00081c000b1c00080000070000010000017000016c000808000708000108000e08000008000c2800074c000e4c00024c001a60001960001718001218000758000854000850000650000814000714000014001314000810000710000110000e1000001000020030020c300210001310000510001244000644000740000e3c00023c00043c000c34000134000e34000234000a34000434000c24000b24000a2400080c00070c00000c00060c00050c00040c0 0 11 9 (.L 9 0x108008b04100b0400472c100b1c000b0801c02c10802c100b000 2 1) (.X 6 0x80c020b0c15cb0c100b0c00c02c100b000 20 8 36 (.L 8 0x85c02035c10170c000000508f5010143c03c8501008500 23 8) (.L 3 0x140c00c8501008500 3 20))), by decide +kernel⟩

lemma c1m4_1m4_1_3_0 : Ce 11 81 2 8 281451154151474 Gc1m4_1m4_1 3 6 :=
  ⟨31, 0x48207929193098210931a820a924a835a82109247931932049244931583808220930192993211931a8389831582098208320183878207838693108235931, 1, 0x6c109b0402d40cb010, 0x7501, (.X 181 0x18f44118f0010403c10113c00003c04413c10013c10013c03d604100158005858101660059b6010186c06196c120144120100144f18141a0010196c06496c17481011940014053c11895011495014061410c61417462013c62010067401897412097411497411097416c160164224105758158f5c14573c10573c10173c100d0805c20415820416c20413c20413410810400810976c14495c10895c10095c101a00000168101104004044169100108164140c44109b58101a00000d0400110400100400190400012000016000016c000108000100001168001a04001904000f14000b68300c2c00173c00063c00113c00110800010800110000020000140000097400090800090000083c00081000191c00071000163c00023c00003c00060c001130000f38000d44000d40000d6800116800106800112400144430140830140030142400115c00095c000d04001004001a04001118001418001018000918001758001e20201e1020067800147400097400102000092000062000196000016000096c00176c00166c001d6c00186c001c38301c4c000d08001108000908001708000108001608001b08000d00001100001400001a0000090000170000010000060000020000191c00181c00113c00103c00173c00063c00163c00083c00153c00023c00003c001414001014000914000614000f14001348000d30001130001030000f38000d2c000c2c00012800091000081000071000060c00050c00040c0 16 13 11 (.L 22 0x50c00040c015d0c111d0c101d14075414101414001d0c00050c01435017540c11540c10140c000000401000000240101a40101068001008068d40108d40100d400 3 5) (.X 19 0x1004004240101004044f40104f40100f4010100800103c00804013c04010914010114013d140101140001000044d40108d40100d40100d400 8 17 12 (.L 14 0x6000190001008401006000010181010180191401011180008000408441188441411201011201011200 0 6) (.L 13 0x808008120100120004f2010080800083c00802013c02010080000912010112013d1201011200 2 8))), by decide +kernel⟩

lemma c1m4_1m4_1_f0 : Ce 9 17 2 6 281442027337266 Gc1m4_1m4_1 4 0 :=
  ⟨29, 0x6380724063557294620163817315731472973214731472407305620173073208621062263207621763186358724172906238620073176200729, 3, 0x5455d501c54455511225928950a, 0x100054035402, (.X 211 0x3d85410185405526015523c101848000f48060a4813ca48100a54000a48055428149428100a5000000051932412884814882c119424100a6402876412c85412885410d15c10515c13131411854c12ca3c140a3c10174405cd4413502c144a5c124418134610129c40118e40128e4013ce40104e4011935011964c14c930138118134118114604110604100604140b7015125410191c06481c11c96411440c10040c140b3011cb3011855810c408128d3813cd38104d3810040800043c00044800040000050c000300000610000510000a1000151000091000040c00042000043c000434000604000504000404000304000100000408000658000c14000b28000b20000b48000b1c00033c000f0400183c00065000064c001608301358000640000c2c00172c001c2c000b54000b4000103800183c201828001128000b28000a10000a3c000b3c00110c00033c00144800154800091c00054c00094c00144c001348000b34001034000e40300e34001104000f04000d04000c5c000c70000614000c2c00172c001c2c001c40000b40001728001c28001828001128000b28001028000b54000a54000c24000624000610000510000b6c00060c00050c00110c00040c000468000b20000a2000154830152000042000096400086400040800065000155000095000183c00063c000b3c00103c000a3c00033c000c4c00064c00054c00094c00144c001038000a38000f38001734000634001134001034000a34000f34000e34000658000558001358000b48000a48001548000848001448001348000604000504001104001004000304000f04000e04000d04000c1c000b1c000a1c00091c00081c0006000005000004000003000002000001000 4 11 28 (.L 27 0x43c010b3c100b3c02d53c10153c03c45411152c13d52c100b5405442c10151002d210155210100004400b4804842c12c81010044802ca10154a10120a10148a10100a10000420028b10120b10100b100 15 4) (.X 3 0xb0c00c42c100b100 0 12 27 (.L 39 0xb0400452c10052c00050402d714105714101714000008401c00071000104d2c10047012d004101004001000001c10004440100440171010100b34000b0400101003442c10442c140b10100b1000101002cc10140c10101000040c0010052c00053012cc14100c14000c10014030110030100c000 1 11) (.L 70 0x1714000008401c00071000101000040c00100c0000023015c314100c0800050c008330114c0c100c0c030b0c114c5c100c5c05c130100c04030b04104d2c100b0c000b34000b0400c62c13462c10462c12d00c10cf2c12d004100b3c02d03c10100c00103c00100400100002d01810c64013c64010464010064010062c00064000c63010463012cc18140c18100c1803071810061c01c91810062c00062400c63012cc18124c1811cc18100b0402cc0411801c100c18000c0400070001803010c030108030104030170c0011cc00100c000 5 23))), by decide +kernel⟩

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
  exact gf e [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1m4_1m4_1_f0 H4 rfl
def Gc1m4_1_0 : List ℕ := [92405466518032]

lemma c1m4_1_0_0_3 : Ce 7 0 2 5 281474776458546 Gc1m4_1_0 0 1 :=
  ⟨24, 0x63165314629652146311631632105220624453865300523163006304624652045204320632053201629153806290538, 0, 0x483092040, 0x0, (.L 113 0x121404831410031400cb1410121404811410c114100114004214100510000610000218000214018c08114c08100c08008b30100108000c2c00032c008b0413012c10c12c10012c004a2c100128004c2812c930128930128c24114c0c12c004104348100c2803002810402812900012c52412852410c914100c00000130114c0412c830114830100814000c04000c28000c24000c18000c20000c14000c5c00120400125c301244000324001344000c28000c0c000c04000c2400091c000c5c001358001000001028000c20000720000710000c5c000c0c00120c000c04001204000304001058001358001050001550001344001244000344001028000b28000b08001000000100000b00000a00000324000b24000a2400103c00091c000218000c34000e34000c20000b20000720000314000114000b28300b14000a140002140009140008140002100007100006100005100 5 18), by decide +kernel⟩

lemma c1m4_1_0_0_1 : Ce 8 2 3 6 281474794288707 Gc1m4_1_0 0 1 :=
  ⟨28, 0x1741643026485734743027417431074176410632274007405630763017340734763157412739573956480633764017401739164807390648, 0, 0x543095040, 0x0, (.X 169 0x24334134c0c15cc0c15c33010033003000c130300124c5c100c5c03035c12435c10030000035c03440c10040c15c40c10c930134c24100c2400d23012523015d82410030002436010180c15d80c10180c00c46010046010181000031006011010c11010040401100410014000464013482413082411914010120c00122400cb48124b4811176010d85c12585c10c43410443410401010066014581812c90c16032415c324134b20130b20101a6016010c15c10c10c21013552413152410001800064006060415c604100118140118168f6010524010120400404816174410181800171800011800064000016c00141800165030166c301654001524000920001418000118000a54000a2000180c001804001824000638000a4c00120000064000181800183c000f3800032c000b24000d5c000c5c00045c00124c001240001140000440000614001a6000116000180c001200001a00001a3c00183c001230000d3000003000122c00032c000d2c000c2c001810000d1000001000111030114030115c00185c00035c000d5c000c5c00045c00180400030400000400170400036c00016c001a64000d54000c54000a54001654001824000324000b2400172400162400152400141800011800124c000a4c001240001140000440000f38000638000d20000c20000b20000a200009200007140006140003080004080 13 3 6 (.L 7 0x172405cd24100d5c000d2405c3341243341003340 9 23) (.L 7 0x16c06cd04100d04000d6c00433416c3341003340 27 1)), by decide +kernel⟩

lemma c1m4_1_0_0_2 : Ce 8 1 3 6 281474794288707 Gc1m4_1_0 0 2 :=
  ⟨18, 0x574127417431573976315648063376405734764106320740743027402739264817391648, 0, 0x543095040, 0x0, (.X 81 0xb14000b10014a2c110a2c12c01c100b2002c12010c21012041412851012061011052410012000011c000b0002000411c00412c10010401014030411c30412450810031c00cd1c11061c10014000103c00113c001120000814000810000818000b2000001c00071000071800113c00081c000734000b2800050800071800041800012c00010000010c000b0c00014000034000012000002000032000112000033c00113c00103c00001c00081c000334000e34000734000114000314000814000c28000b28000528000010000810000418300510000a100001240005240004240008180007180004180003080005080004080 9 1 8 (.X 19 0x1442012c81010081000071002011011c11010011000431010031001050c10031400d01410101400c1141401141201141149041109041001240 3 11 11 (.L 7 0x71001cb10100b1c000b1001c32c11032c100b0c0 4 7) (.L 11 0x81401432010032000081400cb20114b2012042c100b20000b14000b10000b0c0 5 8)) (.L 9 0x4080081101001100049101001080004240089041101241001240 2 4)), by decide +kernel⟩

lemma c1m4_1_0_0_0 : Ce 9 5 4 7 281474812118868 Gc1m4_1_0 0 2 :=
  ⟨29, 0x87516851874168490742084485413851684467403850185067587540375828513849284408508540285087400851875007432849275818491758, 0, 0x603098040, 0x0, (.X 148 0x60a1010c22c110960100a1002801010182406042412440c10180400406011006013172c13022010c22012d93010482c10001000011012811012011011112810833012910011092010d424120134111244100c5c030a5c104828124a60120a6010182813182811094813033410402014871012471014471012071012da6412d63015d630101830001810031a60111a6010091c000a10000310000910000710000110000d04000610001630001534301518301654000c64001b58001b64001a10000310000610000110001b70000a1000071000002000124400140c001a30001800001c60001828000a44000a2000182000131c000b24001824000a24001228301244301220301224000920000510001b5800135000162c001a2c001b70001a60001c60000b08001800001630001a30000d30001b64001a64000b64000c6400182800002800165c000b5c00185c000a5c00140c000d0c00020c000c0c00133c001654000c54001424000b24000a2400122400032400131c00121c00091c000044000a44001244000744001014000f38000d04000004000c04000304000b20000220000020000a200009200007200003100007100006100005100001100 8 3 17 (.L 10 0x18200601201018200604201044201001200008100043201103201003200 8 24) (.X 13 0x2c830100d24024834100324000d20000c2000012002c80c12480c1343201303201043201003200 8 11 15 (.L 14 0xd0c00cb34100b3403412c100b0c000b04034c2c10cc2c104c2c100b3003082c10c82c100b04000b200 3 13) (.L 13 0xd04034b04100b34000b0403432c10432c100b0c03492c10c92c100b2402482c10482c100b200 1 13))), by decide +kernel⟩

lemma c1m4_1_0_f0 : Ce 7 1 2 5 281474776458546 Gc1m4_1_0 1 0 :=
  ⟨22, 0x631653045386321163146291630652063200523162946240629652153201538463165314520063005220538, 1, 0x48b192240, 0x1000, (.X 127 0x71401c314100e04004438100e1000050c03831011440c10050c00ca1410040c00ca1011442812410813420411070c10470c12892c104b24108e30100528000428014628110628104628100628028718128c24100c04000b0403080412c804108a3811c41411841410441411c328130a34118d28108d28108100100e34000e0c000e28000c38000c14000c10000c34000c0c000c28000c08000c24000c54001154301244000830000730000c54000c24000c14001214000c38000c28000b28000a24000c10000510000c08000e0c00032800040400060400050400030400020400010000070c000728000704000d08000d04000804000204001430000730000718001244000c38000c5400144c00071400121400061400071000061000051000082c00122c00112c000840000f08300f34000634000e3400070c000e0c00040c000728000e28000b28000d28000328000e08000d08000a08000c24000b24000a240008040007040006040005040004040003040002040002000001000 10 6 19 (.L 30 0x504014c04100504030304114304100c1401473010473010030401c330104c0c100c0c01c43010c430104430100730000c1001c130110130100c04004230100c0803090810022400802410090000000050062c02ca181006280 1 5) (.L 26 0xa04028b04100b28000b0402862c10462c10062c000000400900000224100224024c08100c08008130100c04030e04100e04030d04138d04128d04100d04004634100a04034a181046281006280 1 10)), by decide +kernel⟩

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
def Gc1m4_1_1m4 : List ℕ := [92383991681824, 167172257141265]

lemma c1m4_1_1m4_0_3 : Ce 9 128 2 5 280959380383026 Gc1m4_1_1m4 0 1 :=
  ⟨18, 0x163175351630652015384520462463200538632153206531762446311629165006290650, 0, 0x2c308b040, 0x0, (.X 133 0x38a18130a1811ca18138518128518100614000628014e18128e18118414100510014e10100e10000710038c1011cc10100c10000e18010630138c18100c18030b18110330130e0c11833810c23c10ce2810c52810452810033800c23811023810cb28104b28118b28100b2810c538104538128e14100b1801872c12473011873013072811cc2c10021000881012461011c610100e2c10832011cc38138a3c124f28144304100338000e04000e1400032c00012c000e30000c2c001104000320001120000810000c1c000b1c000610000e28000628000344000338000f38000304001104000e04000308000f08000e08000f34000330000e30000130000f24000c2400032c000e2c00012c000c2c000320001120000e1c00011c000d1c000c1c00091c000b1c000318000f18000118000c18000918000718000640000f00000e00000100000900000b00000314000e14000114000614000328000f28000e28000128000d28000c28000928000b280007280006280000280005280003100001100009100008100007100006100005100 10 1 10 (.L 50 0xc1003091010091001012410011002470411070410011c000c2401c90413012410012400402410090002410010010001ce04100e04124f00100e0400013003860413060412460411c604100118018f04100f18004e3c118e3c100e3c138318104318130318100f38000f0403833c10433c10033c00031803ca0c118a0c10032800d12810112803ca04118a0410c1281441281001280 4 12) (.L 18 0x100004900100900024f00100f0000012400013c124f04100f0403cd0410013400010003ca04134a04124a04100a041001281001280 0 1)), by decide +kernel⟩

lemma c1m4_1_1m4_0_1 : Ce 10 258 3 6 281032412657219 Gc1m4_1_1m4 0 1 :=
  ⟨26, 0x26481734763157340632274076300740064887347430864564305630174057417641573927417431174127391739176007390760, 0, 0x38308e040, 0x0, (.X 187 0x3d02414d024140f24134f2414cf24130f24101024000f2404132413d32410132402434c13130c10c25810c23c10c26011026010130c00c24c10c22c11022c10505810d05816081016171810404810933c10533c10d33c12533c14934010504c10d04c161720100d28034828100c28044928134928130928101324024c4c10935812d64c14964c100834034920100c2402d630125630101624024d5812cf58148f5814163c10563c10d63c100210008310114310158c3414cc34144d3013cd3012cd30124d3010c41816061010011400164000160400160c00104c00130400130c00081000071430071800060c00061400061000112c000b4800163000133000082800062800183c000f2c00142c301448300f50001634000d30000f4c000d4c00133000185c000f48000b24000a2400025800164000026000086000116000023c00163c00103c00183c001934001634001134000f3400024c00164c00104c000f4c000d4c001630001130000f30000d3000133000181800071800022c00162c00112c00182c000f2c000d2c00132c000c2c001604001004000f04000d04001304000c0400085c00185c00065c00020c00160c00100c000f0c00130c000c0c00060c00010c000614000114000314001648001148001548000f48001348000b48000f50000828001128000d28000628000128001100001300000100001200000824001124001024000f24000e24000d24000c24000b24000124000324000a240008100007100006100001100003100005100 18 16 36 (.X 26 0x60b10100b10000f0c01032c160b0c13cb0c13d60c10160c00cb5810162c000b0c05812c10c12c100b0406110412d104101104000b0404520412d2041050441011400001480452401050481010480 3 24 13 (.L 15 0x31400d81410181401416010180400180c00446010c46011446011466010181800181001836011036010180c0 5 3) (.L 3 0x183c03c36010180c0 15 24)) (.L 50 0xd28034128100128029104101128004c44128c44101130000d04030144135104101104004044101100044100100100035304101304101304000c0404490413490414c90413090410012404cb24104b24124b3014c324130324104324100324024b0c100b2400d32c12532c10132c000c2c04c32c13032c124f04100b0c00c12c100f04000b0403d20412d2041001480050481010480 10 13)), by decide +kernel⟩

lemma c1m4_1_1m4_0_2 : Ce 10 257 3 6 281032412657219 Gc1m4_1_1m4 0 2 :=
  ⟨18, 0x274174318645274087345734164856307430574176302648764164302739276017391760, 0, 0x38308e040, 0x0, (.X 130 0x81001072012051c124d1411cd1413491412891411c91411091410081c000d1400091402051c134714124714100a2000071402052811ca14100a14028c1412032812870c11431c10c22410c23810031c00c21c12021c10472410872410c72410072411442811c93812862c128424124e2c128418100220009020104c2410cc24114c24110a1c124734104d1c10cd1c108340100c1401443011cc10110a3010434412c52011052010110400104400100c001020000918000a1c00091c000710000e14000914000814001044001104000c04000e0800013400100c00110c000c0c00010c00020c000d0c000e2c000c28000128000328000b28000e24000c24000124000224000d24000324000b24000a24001020000120000320000b20000e00000100000b00000900000e1c000c1c00011c00021c000d1c00031c000a1c00091c00001c000e18000b18000a18000918000f14000e14000114000d14000314000b14000a14000914000814000c10000110000b10000a100009100008100007100006100005100 9 1 7 (.L 50 0x810010120100120020b04100b20004a2c120a2c100110000b28010b0412812c10012c00402c100b0002c10010010000070411070412ce0010012800011c02c50412850411c504110504100114014e04100e14004738100738114738100e04000e1c00433811c33810431412831411c314100e0c00031403890c11490c10032400d12410112403890411490414412410c1241001240 4 8) (.L 18 0x100004b00100b0002ce00100e0000012c00013812ce04100e0403860410010000011803890412c9041009041189041001241001240 0 1)), by decide +kernel⟩

lemma c1m4_1_1m4_0_0 : Ce 11 517 4 7 281105444931412 Gc1m4_1_1m4 0 2 :=
  ⟨36, 0xa7400851a7419741874137586849084438700742a7589755074328518541384938519740685198446844874075408540875128443850085017581850674028502849287018491870, 0, 0x443091040, 0x0, (.X 248 0x3902c13102c138c2c134c2c114c2c140c2c100c2c000b40030e2c140e2c100e2c03852c12d14010114002d138140e44100e44000d44000b1403854413454412d114101114014f4410031c01c20c144314114e0c10db3012c630100e0c00c23812c23814423810c42815042810db2412c81010110800934412c62410401810c21015021010ce30104e30100b08009d2c12cd1411cd14110d1410947410036c00c26c13cb44134b4411cb4410841c114c24114d3010944c130e6c124f38118f3811c430138c10114c10100f2c000f4402cd3c144d3c110f34131704124c3c118c3c110c3c10cf3015cf30104f30129550129d5412c81810d038105038130e40101408058350108350129f7413453c12d17410170400235c000d68001a2c001a1c000f0c000f0400128c201238000e0c000e04000e40000710000610000918000910000f5c001a20000b20000818000810000f14000e14001604001474000d68000c5c000c28000920300918300910300c24000c18000c1000157400235c001788001a20000d1400138830135830154c001d44001a1c000b18000b1000114c000f38001238000f34000f0c000e0c002168000d68000f30000e30000d30000330001550000350000d2c00032c001a2c000c2c00235c001528000c28001574001474000b74000a74000e6c000c6c00178800208420207c000a7c001d7c000358001458000f24000e24000c24000b24001b24001a20000b20000d78001544000d44000344000b44001d44001a70000e00000e08000308001b08000d1c001a1c000c1c000b1c000a1c00111c00001c001764000b60000f18000e18000c18000b18000918000818000018000718000f04000e04000d04000304000c04001404000b0400170400160400110400000400154c00144c00114c000f14000e14000d14000314000c14000b14000914000714000114001240000e40000340000c40000b40001140000140000f10000e10000d10000c10000b10000a100009100008100002100007100006100005100 12 3 13 (.L 88 0x71401511c10111c04411c101104044d0411cd04100714000d0401411c13470410070400401c135a0411da04101a04004068101a0000001c068b0011cb00100b0002c60011c600100b1802ce18100e18100e18038118100e0400011400012c138b04134b04168b0411cb04118b04114b04100b0400060402c40411840412c41413832c10432c11432c10032c02c40c100b1001843810ce1012ce10104e10100e1000011000051003831010431011431012c90411890411090412c90c100b2401893811093810ce2412ce24104e24110914100e2400090400091403832410432411432412cc04124c04118c04110c04100324000310000c0402cc0c124c0c110c0c1043301003300 5 7) (.X 22 0x11002870411070410070401c60410060401c40411840412845010141000011002840c15031010431010431c10031c000310000c5801cc0c110c0c1583301003300 4 10 15 (.L 14 0x35800ca58100a58058128100328000a0400d42815942810542810142800c428150428100a04000a100 22 3) (.L 13 0x1604058a04100a58000a0405832810432810032800cc28158c28100c28030428104428100a100 1 22))), by decide +kernel⟩

lemma c1m4_1_1m4_1_3 : Ce 9 1 2 5 280959380383026 Gc1m4_1_1m4 1 8 :=
  ⟨28, 0x8520063085380624462485216320163006314629752115380522452046316531532005236521163163211629652075208624853576247535, 0, 0x483092040, 0x0, (.X 149 0xc724144210104044100158058404100110100210010008100d2c03cb38134e2c124a04124628100e3403cc34138c3412cc34100e30030538110f5812824410c24411024413c328158328108328124a0c100f1000161000021003c31015831010831012922410522410d22411894410c25810c23c158f0811010c10053001403010c61c124718144718100010000510100114100a04000a24000a48000a38000a0c000a34000a30000a2c000a18000a4c000f08000f38000f30000f2c000a6c00031000014800120c00084c30081c00031c000718001158001108000f58000f08000f34000f3000046c200510001234000d1c001158200944000900000958001a3c000114000538001468301550000d30000e2c000a04000a6c000124000148000948000944000100000900001100001a3c000a64000958001158000f58000f60000114001754001108000008000f08001608001550000f38000538000a4c000a0c00010c00090c00120c00020c001234000f3400091c00111c00081c00031c000d1c000a30000030000f30000e30000d30000a2c00102c000f2c000e2c000d2c000c2c000a180001180009180008180003180007180001100005100003100 17 1 23 (.L 9 0x9100240101009100000100251101011101011100101441001440 4 9) (.L 43 0xe34038f34100f38000f34038a3c134a3c100a3403cb28134b28100a3803cc28138c2812cc28100a30000a2c030f2812cf28100a3c03d628100a5802835810160c05910c10c15815890c10090c00c12410ca24100a2402512815912810c644100124000158000a4400110c00111802510415910412814410c1441181441001440 13 14)), by decide +kernel⟩

lemma c1m4_1_1m4_1_1 : Ce 10 257 2 5 281028099859762 Gc1m4_1_1m4 1 8 :=
  ⟨24, 0x153865207520962906305320463165310522732045204624162963219521752165214629632016308624853576247535, 0, 0x483092040, 0x0, (.X 119 0x20238100e3c03953c100e0800153c03950813c254120254100254008054139500101244048d4410113404403410013810153c05423c10c23c101540001500040154100154120a2c12093c10402010014000404013404015422010c220100d0000163414904410904410104410025400835415410c13933c10015810923414123410123412872010150c000158001558000e30000d58000d3000023c000f24000f00000f20001234000e54000d5800133c00044c300510000a2c000920000138001208000e08001244000a44000244000a1c00125c000154000e54000e4c001234000234000158001558000d5800120c00010c00020c00110c00150c000d0c001240000140000240001140000d40000340000e3c00023c00143c00133c000f24001200000100000e00000200001100000700000d00001000000f00000e30000d30000530000a2c00012c00032c000a200002200008242007200009200000200007180005100 8 1 25 (.L 9 0x70001d50010075400150001c8541008541015200541201001200 0 7) (.X 6 0xcb20100320000b2000c12012c1201001200 8 2 10 (.L 25 0x110c04420c100244044d0810cd08100234008334100d0c00800c13400c10030000020c10020c008f0c10cf00100e0000083810033c000e2000c83c10083c138f20100f2003c2201002200 3 17) (.L 35 0x113403424414403410110004430013430010024400023404430813430810110c00920c14520c10120c101500001054100d0c00154004900c10900c13500c10100c15434010120c00034000030004820c14020c10020c10030000c80010020c00c8081002201002200 13 17))), by decide +kernel⟩

lemma c1m4_1_1m4_1_2 : Ce 10 129 2 5 281028099859762 Gc1m4_1_1m4 1 9 :=
  ⟨34, 0x1538163075217535752065204631062406309521653195380631163195208629532045206320462463217624965046296521052316298521052285209624953586248535, 0, 0x483092040, 0x0, (.X 169 0xc24810051001421012021810c218148e3011813012c30410832016032011432012c330100210000510008310114310130d24104d2410cd24104648101b44044a6c149814100210010008130a24104a2410ca2413073410473410c73410c26016050810c214104018100010000110101b4004576c14176c11576c101128045728149c3010105c05ce4010173805d13813904415d140115140148f3810080c000310001b2000112000102000172000084c00080c001d4c201d10201d70000c70000c38001520001070001038001814001454300d50000d30000d04001140001138000c28000128000a0c001b14001070001114000214001014001714000500001914001814001120001720000d1c000d0c001b34001b44002144000d50001218001208000608000d30001d3000062c000c2c000d04000c04000b0400126000066000026000114000123c00206430203c001b28000c28000128000d24001224000c24000b24000124001f18201f60201f24000a24001b5c00115c00105c000a5c001e5c001270001d70000c70001070001b14001a14001214001114001914000214001814001014001714001620001520000d1c00141c000c1c00011c00084c001238001138000c38001038000f38000d0c00020c000c0c000b0c00010c000a0c00090c00080c00070c0006000002000001000005000001100003100 0 3 30 (.X 36 0x49804148630100160060204100630000204030118148604108604124b3013012c124b04100b0400462c10020400430810062c00060402c31810431810860c10060c01980c10180c00c86010182006022010022002030811820c16050c10020c00050c00800c11400c1003000 4 18 20 (.L 9 0xc240312241012300012240301481241481012040044481012100 9 12) (.L 13 0x90c02520c101224024c4810cc4810123000121403034811434810120c01444810c4481012100 3 9)) (.L 29 0x1b1406d014101b1400101406c814140814101b2006d12011512010102004572014172011572010112000172004452015c52010052001582010182002036016062010062000180c02031816060c10060c01800c1003000 5 27)), by decide +kernel⟩

lemma c1m4_1_1m4_1_0 : Ce 11 641 2 5 281096819336498 Gc1m4_1_1m4 1 9 :=
  ⟨30, 0x1630a6240624632086299521752196507535162965218521a52146298520752065207624063045201538052246316531462453209624953586248535, 0, 0x483092040, 0x0, (.X 149 0x710010a1c10070401d50410c26410d44c10544c109c50121c5010060400401810015400405416453010c248165a14100a1c00861c12861c11061c100a1801852810837012037014813013013c10c22014905014505010526415830410061401841415833c11c65410404810984414d120149120108844108428118428114a1015104c10d04c10504c149340145340164d30101444001440000340000140000f0c000220000810001220000818000844000740000e3c200e34000530000d3000082c000810000510001d2c301a74000228001c50001a64000264001c0c00020c000a0c00140c00160c000f0c00144c00164c00194c00034c000248001648001948000048001348000220001320001b2000021c00031c000244001344001244000844000218000a18000018000318000818000718000a34001934000e34001a14000a1400191400026000116000174820174420176020135c001404001604000f04000004000304001304000704000604000054000754000654001440000340001340001240000740001140000140000f30000330000e30000d3000053000013000082c000210000a100003100009100008100007100006100005100001100 8 3 8 (.L 29 0xa0c02820c100a0c00860c12860c10022802870810c70810021c00031801c30811820c10031c00840c11c40c11840c11c11011811010011001880411080410020c00031000080400880c11880c11080c1043201003200 3 10) (.X 15 0x5132012115010144404825014425010025005030814820c10020c00142000132000880c15032014c3201003200 18 20 28 (.X 18 0x6523010123003014816520414d63c10163c03c15814d60410160406525810525810164805834810034800120400d4481054481014480 18 25 18 (.L 13 0x1904004f64100f6403d66410166400190405936413d36410536410194c05926414d2641019480 1 25) (.L 14 0x1904004f64100f6403c36410190c00190403cc6410cc64104c6410193000526413126410190c0019480 1 25)) (.L 7 0x122002034810034800122000d4481214481014480 8 18))), by decide +kernel⟩

lemma c1m4_1_1m4_f0 : Ce 9 129 2 5 280959380383026 Gc1m4_1_1m4 2 0 :=
  ⟨34, 0x624753516304320163175216531153885350538052285211650063106300535065045206521463146297624652073207520532005236320462406291629632185208624, 2, 0x2c354b111480652320, 0x10008701, (.X 427 0x28980102024024b80101a08040808168808178808100808008e20101008000e20008e40121038101038039b4013023c10023c12163c13033410033413c31011c92811092810c92813c31c13431c12870c12810010202c02db80101e08078e0813c730134730141f4c169f4c12df4c121f4c13d65c16d75816575814575814c530110c1410cc1413144810c45011801c13c70013470015456812c568104568101a1401c51810051816861414c614128904118904101b2c06d02c130308100308100d80000d20069b3415db34181b34121b34144b3010cc2c100c1801893010cc24118b2410c70416dc5810dc58101b4006c54017901416cf7010cf70108f7010403012cc00128c00124c00118c00114c00128710124710114710104710148710158d38101b1406c81416481415c814178814180814130d3c150d3c11cd3c110d3c10cd3c100d3c180f34158f3414067c12c67c12067c16c84016484016084015c84018084014c84017c84011884015884012d020115020134e6c13db38169b38165b38161b3815db38181b38129b3814db38121b38159b38154b1412935c11935c14535c16974c16174c12174c15974c140868114868130750104750101004000a04000604000504000d50000a1c000718000714000710000704000700000f50000c50001b1c00101c000f1c000e1c000c1c00091c00081c00141c00071000070c000d30000d50000d1c000d10000d0c000d00001d50301d08000c08000308000200000c4c00070400040400030400091000090c000904000900000c14000a1400051000050c000504000500001b5c00105c001a5c00195c00185c000858000358001c58000e34000e4c000e08001780001728000f80000f58001b28001b4c001b1c000c2c000b18000b14000b0c000b04000b0000174c000904200b24000a24000918001014001058001004001720000b2000081c000814001758000858001c6c001b40001c58201c3c001b3c001c68001b68001068001b64001064000f64001a64001b60001060001a60001960001b38000f38001a38001938001838001b5c00105c000f5c001a5c00195c00185c000e5c001784001078000e78001b34000f34000e34001b30001030000f30000e30000d30001a54001c80001b80001080000f80001a80001980000e8000178000102c000c2c00152c001b28000e28000c28002028001b4c00104c001a4c00184c000e4c00174c00204c000b4c000a4c00107c001a7c00157c000b7c000a7c00137c000c24001524000b24000a24001b20001020000f20001a20001920001820000e20001720001e20000c20002020000b20000a20001320001f20000f50000d50000c50000c1c00141c001018001a18001718000c18002018000b18000a18001318001f4c301f18000918000818001014001e14000c14001514000b14000a14001314000814000614001b10001010000f10000d10000c10000a10000910001410000710000510001b0c00100c000f0c000e0c001d0c000d0c000c0c000b0c000a0c00090c00080c00140c00070c00050c00040c001c08000f08000e08001d08000d08000c08000308001c58001b58001058000f58001a58001958001858000e58001758000d58000858001004000c04001504000b04000a04000904000704000604000504000404000304000c48001448000748000448000b44001344000144001244001000000f00000e00000d00000c00000b00000a000009000008000007000006000005000004000003000002000001000 1 15 15 (.X 10 0x58f1013073c10073c158f1c100f1c000f1001c13c11013c158f04100f040 0 24 26 (.L 110 0x171c01d05c10105c040e5c11ce5c100e5c04073815c73813981c10183803906011d060101060040760138760100e1c06081c13881c15c81c10101c041b1c161b1c15db1c121b1c101b1c00181c00081c06d71c16171c12171c14045c10101001c46c141b1015db10101b1006d71014035c10100c01c36c11036c141b0c15db0c10171c001b0c01c35c16d70c10171005d61010170c05d60c11035810045800035801005810c058110c5810cc5813805c11c05c11005c10c05c101600059300101700038c5c11cc5c110c5c10cc5c100c5c101730000c5805d330159330100c4c100c4c05d83014d830159830138060100e30038830158830161a3015da3014da30159a30101a30030068100c20000e0003002011c02016880016080013880015c80014c800158800101830001a0000080003006011c06016980015d80014d8001218001598001018000 7 23) (.X 7 0x5d81c15d80411c06010406016580015d8001018000 0 23 15 (.L 85 0x1b3006d030101b3000103006e030142030101080040e80130e80100e80080c3816ce3016d93013993016da30139a30101930000e30000c8006c830168830164830138830180830101a30000c20068d30120d30100d3006a030166030136030169734100d20034f2013c72013472013476816976c12176c100c8000000056973812173810190006560014166c15d66c12166c15d634101a3800193804163816963816563815d638121638101b58000e58000d5800160006c758138758134758100758101a1c00081c00075806971c12171c15971c12173c16cf5c138f5c134f5c11cf5c100f5c000e5c00173403c05c13805c13405c11c05c1597001017000 12 27) (.L 242 0xe0c039a0c100e0c06880c13880c10cb20100b20021a2c101e20001e0807850810050801590810190806500811500810836410831416450c101008001a38065a40109a4013906812d06810d068101068001a2c001a0800080c00050c04036812c368108368121a0c115a0c101a0c06950c10150c00c454101a5400151006975411175410175405495c15572415571010175405435c12435c11035c14170c16970c12d70c12170c11570c10100c041b0c169b0c165b0c15db0c121b0c115b0c10151005601010190c000b0c05438011038014200c16a00c16600c12e00c12200c11600c10200c00ca80101b0c00ca6c181b2812846c11446c16d71018171010090c00d72410170c024a5c110a5c10ca5c100a10000a0c01162810d628101b28001728002028000a58028658100a5800065802885811885810085802055810055801505810105804015810150c000004401b1000201000044406d31018131014531011035810045800035800160401135810d35810535810201000200c010f8010cf8010131000130c001358010f4c10cf4c158f4c10190c00cf64108f6410171000170c06573c18173c14d73c110f5c10cf5c100f5c000f4c05c13c14c13c158f04100f0403d10413c14410014400404416d34013934015d340101710010c5c16d32013932015d32010130400404c100f4400044400110003cc44110c44104c44100c4410104c000f4c00132000131000130005d330140c4c13cc4c120c4c110c4c104c4c100c4c100c4c000c4404d730145730100a5806d72818172815972816d72018172016d714165714181714159714181328100a4c02894c10132404d724124b5c114b5c104b5c16d74016574018174015d32c140b4c130b4c124b4c104b4c100b4c08172c14d72c14065c13065c12c65c12065c11465c15971810105c00173000172c00172800172400171800171400110004005c13005c12c05c12805c12405c11805c11405c10405c14d7001457001017000 3 14))) (.L 167 0x35800c45810035801135810d35810130c00135800d44c15944c10140c04c45010c45015121011174815c44810171000131000045805d11014d11015911014911015844414844410044400000450150c055f0c101f0c00c27c101f0807ca08101f0c00832817ca0c100a0c00c228100a08008e28100e28038d2810cd28108d2817da0810124404574814d65011145810145805075810174800075804875c15971c10171c05d31c10135000131c05014c11c14c100444010c44148c4410171001c05c11005c10130400404c15d300101310001300050c4c11cc4c110c4c104c4c100c4c100c4c000c4404d630145630100c5800170000130003005815d60014d600101600059900101900000000481c30130670130680119a80181c68109c68101700001600064f0015cf00158f00101c68001c18068170118170101c30001c18030770118770101c1c07201c15cf48128138100c80002018001c04030180118180172004170f04100f4800473c14873c170f1c15cf1c158f1c128738138d04180d0410201c004734138d1c15cd1c180d1c100d28000d1c02813411c134101a0806810812810810150c05410c12810c13c30413430410830414943c158f50100f50000f1c000f00000e04000d0400200400030400020405013c11c13c10013c170f04138f04134f04180f0410cf04108f04100f040 22 3)), by decide +kernel⟩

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
  ⟨28, 0x7535063175381630053806240630052215387521652146294624532045200523653163206520752076241631463163211629165006290650, 0, 0x30308c040, 0x0, (.X 179 0x6150c10035405570c100b2002472c12072c124a2c11ca2c100b28000b1c02892c11c92c12c51c10051c01c914100914024d14100b24000534024d2c114b34100b34034f2c11433410170c05c20c14c90c13490c10c22810032404c90812c22410c22411422410034c00d84c10892810c92810c26013005410405410022c00902c10985c154f24124a4c10021400901410834010cf28154a3c12d82815d828124a6012ce3412d56010155c15545c100b3c02ce3c138d3c14052c100130128c0412873011830410c72410472412891c100c2c000c28000c04000c20000c1c000c68000604000c2000034000066830061000175000032400012400092000091c00033c000540000510001760001854001550000934000f34000b28000b60000b54000b14000b40000a4c001854300a60000a54001550000e34000510000c2c000b6c000228000b28000b5c000a5c00020c000a0c000318000c68000c64001700000c04000b04000a04000304000604000004000224000a24000324000024000124000a3c00033c00093c00024c000a4c000260000b60000a60001760000060000960001360000b54000a54001754000054000954000f54001854001750001650001250001550000020000920000b14000314000b38000f38001338001244000b40000340000540001140000b34000334000934000f34000e34000c1c000b1c000a1c00031c00011c00091c00081c00051c0003100006100005100 24 3 8 (.L 47 0xc54030b54100c2c03082c15482c100b2000152002d82015582010182002006016170010170000002005cb00120b00100b0002d50015d500100b5402c954100954120954100c5400095403015412415410012403012c10012c124b04154b04100b0400015402d804155804100b6005582412c9601009601049601209601001600009600043601243601003600 21 12) (.L 22 0x24c04c10810020400970410170405d50410014c000154008a0415ca0414ca04154a04100a0400462810014c00434c100a18018328100a0c02980c14d80c1003600 19 2)), by decide +kernel⟩

lemma c1m4_1_1_0_1 : Ce 9 2 3 6 281444729517635 Gc1m4_1_1 0 1 :=
  ⟨33, 0x274126481741074186486430563027405734276087340633743086457631273974315741764117345739174076308630073407408631064806321739176007390760, 0, 0x3c308f040, 0x0, (.X 233 0x2c70c13470c12c74410111c01c54410031c01c50c100e24029638125638159438129438101638001438058a38150a38100e28029a3810031401420c10111401424410d75010d76014423410c23414422c10c22c10401c17801c15401c10112800032804422810c22813822810035c00c25c108b1411d85810566010d660100238008c38134c4410913010ca5011d42815010c16010c101a3803986810017814562810562810d62815992c12992c159464129464134c4010110800834417834414110c15985010585010d85013985015d85011d46012d46014492810c92810071415ca60135230101838039b60139b68161a6c11441c13872c14552410d524138f30151504161504129504100154101154000154000354001124000324001524001660000160000360001128001628000128000328000a2400165400185400153800152800152400113000161c00017800107800103000073800072c000b1400192c001a60001a28001b60001454001434001d54000f30001428001828000e3000051000071000061000115800165000110400160400140400110c00160c00140c00010c00020c00207430207830204000114000034000103c00141c00191c30192c301464001a6c001f6c00117800017800037800107800142c00022c00072c00192c001a60001660001460000160000360000760001b60000b60001218001154001d54001654000154001c54000354001a38001638001438000138000338000f38000738001b38000b38001538000714000b14000e1400145c00025c00185c001128001a28001628001428000128000228000328000728001928000b28001828001728001124001624000324001524000a24001234001434000234001034000734000b34000534000e4c001230001130001030000f30000e30000d30000100000700000b00000500000a000009000008100007100006100005100 7 1 23 (.X 30 0x34b44101478050b7810140c00112c00102c050b0c134b0c14432c14032c17832c15180c10036000cb6010032c000b6000c12c17812c16012c10012c02c50413450412c77810012c00011400077802c70411470417811c10011c0 13 11 12 (.L 13 0x1e34078134100134001e3400433417833410033400d434179434101434050b34104b34100b340 13 30) (.L 17 0x33400de34101e3407813410013400033400513410d134179134179034101134001034044b3410cb34140b34100134000b340 13 3)) (.L 77 0x153805473810153801c938154938100724000e2401cb24138b24100b2402402c12c500100500000900014e00124e00100e00038700100738038a1c124a1c100a1c10072801c128138128100128028e04154138100138100138004b38128b38114b00138b54104338154338128338100338038b0c100b3800ca2c138a2c124a2c100a2c11cb28100b2802832c12912c10112c00032c000b5404412c10c12c15412c15562c13962c12c74412c70412c70c12831c10162c02c75814561c10561c10d61c13961c10012c00111c00161c00031c00075402c70414411c15811c10c11c15411c10011c0 14 21)), by decide +kernel⟩

lemma c1m4_1_1_0_2 : Ce 9 1 3 6 281444729517635 Gc1m4_1_1 0 2 :=
  ⟨18, 0x743127418734274057417430864557345630764176302648164864302739276017391760, 0, 0x3c308f040, 0x0, (.X 136 0x24c2011cc20110c20130f2011cf20100c2000083c03072013c720120d3c100d3c03c734100d1c000d1001c934110934100d2400081c03482411c920100920024a2013432412031c12470c10c23810c730120a30104a3010ca30100a3010070c03421c10c21c100a20020428100d08009034114e3011cc3813042412042411442412891011c91011483411083410472810c728100728100140101008004340108340104f1c10cf1c13073c13482c101004000538001140000c18000c38000a04000a0c00083800011c00073c00070c000710000d2c000d44000d40001140000c28000c24000a24000d20000c20000b20000920000d04000c04001004000a04000904000804000c1c000a1c00091c00011c000c18000d3c000c3c00083c00013c00073c000d0c000c0c00110c00100c000a0c00090c00080c00010c00070c000f0c000708000308000d14000c14000b14000914000814000c38000838000738000638000238000538000c00000a00000100000700000500000e00000d10000c10000b10000a100009100008100001100007100006100005100 3 12 10 (.L 26 0x100004500100500014e00100114000e00014e04100138100138038604100118018c04114c04100100004c00100c04000c00005030101030100138004338100c40000338040330138c0c100c0c0 0 1) (.L 46 0xd14034114100d14034914104914114b34100d2c03412c100d0403440412c404114404100b0400011000091402c504110504124114100114004014100500014100100100000704110704114e0010090400011c02c80412480411c804114804110804100804020e0410083802073810473810073810013800073800433811c338100338038c0c100c0c0 5 13)), by decide +kernel⟩

lemma c1m4_1_1_0_0 : Ce 10 5 4 7 281449042315092 Gc1m4_1_1 0 2 :=
  ⟨29, 0x97589740385068448740185097556740074308513758285175409844875138493851685185402850175868498741854128442849287018491870, 0, 0x483092040, 0x0, (.X 194 0x5c80c140a38160a38154a38128f38160f38100a38000f3802983813d838101838061538138b3c160f2c100f2c038b6013d82c10153800182c038b5416152c10152c05502c10032002020c10083402023413435412c35415580c13836012c36010c22810c21013421010c22413422410036000183400c26013426010405c11073410023400833413434410102c04072c13992810193803906410d82810982815ca6010101c040e1c11061c108920161a2412905412105413905411053411cb38140e2c120e2c10cf60104f60134f6012983c141560141564160a6810035000015000143400144c000144001b50000734000d14000c4c300c44300c14001724000920000968001b6000036000016000072c000b14000a24001a5c301a24300a68000a1000183c001834000610001854000738000e2c000b14001728000a64000a0c000304000a08000308001724000a24000224000350000150000a40001940000140001700000100001058001760001b60000a60000360000160000260000960001060000060001470001720000920001020000020001620001b3c000a3c00033c00013c00183c000334000134001434001834000734000f34000718000d30000a68000968001868000a54001954000354000154001054001854000854000d54001738000a38000338000138000938001038001638000838000738000f38000d3800153800144c001048000344000144000d4400032c00012c00102c00082c00072c000f2c000e2c000d14000c14000b14000a100002100009100008100007100006100005100 13 9 14 (.X 22 0x12402480411080410012002170410170405c904120904100a44044328100a0c02890c11090c104d2010032400012400083400cd24104d241209341109341009340 4 9 15 (.L 13 0x111004411010011000111000431014431010031000ca10144a10100a100289101049101009100 4 17) (.L 14 0x31000d11010111004411010031000011000cd10104d10144d10100d1000c9101349101001100009100 4 3)) (.L 86 0x102c04012c10014000012c04080412c80410584012d84010082c00552012d52010106000085404086015582012d820100120001820004020160020141604121604100158004058100058000020058e00120e0010003802170013970010173800185c13985c10176006015c10016000015405ce04140e04158e04160e04120e04154e0410013810170400013805c90413890410435c15ce0c10433816033815433810033803890c10cd38104d38160d38154d38100d3803893410093800d82413582413982415c960120960105424138a0c10170c000a0c00012400095000096005c90c12890c10432415032416032410032400cd24104d24150d24160d241009340 11 16)), by decide +kernel⟩

lemma c1m4_1_1_f0 : Ce 8 1 2 5 281440416720178 Gc1m4_1_1 1 0 :=
  ⟨27, 0x762975387535065005224520163153206320462406300523063165216531762446316321752116290629462915386520752016301650, 1, 0x30700c197, 0x1000, (.X 246 0x1608059808101808008360100360060c0c10033000d530100a5405532812c93411030012d24014d24012c724100c54000a54031154129154141154128d20124d2011cd2012c53413c534120d1411c34413485815d620161620101814024d60114d60100d1c03541c100a4c04c528101314058c1414cc1410d21014905815d05812164014d64013100415900410044403d14811124414124410524411463c114c6013861c114718114a30134c28110c28160c28158c28144c28120c2814cc28140c28100c44000a4403134412934413135414935415935414135414554c11cf08118f0815531014531011cb0c14832c134950134f2c124f2c114f2c144b3c100d3c000c3c000b3c000a3c00123c00093c00153c000f44000f4c000f1c000f18000f38000f14000f0800021c000218000f3800081c000c58000a58001858000c40000a40000b4400111c00030800031c000b2400143830095000091c000938000b14000714000614000b4000100400045800162000164c00164000154400032c000348000354000344000a24000a14000c3c000c40000c04000c1400155800160400124000014030120400162000154c000f4c00114c000914000d30000430000d2c00032c000d28000428000c28000b28000448000348000b48000d24000b24000a24000d60000c60000a60000454000354000c54001254000d58000458000c58001a58000a58001258001858001558000b3c000d50000950000f64000308000b08000f08000344000b44001244001544000d20000c20000a2000092000182000162000044c000c4c000a4c00124c00154c00164c00114c000c40000a40001240001740001540001640001140001340000d1c00031c000c1c000b1c000a1c00091c00151c000f1c00141c00021c00111c00131c000404000c04001204001104001004000c18000b18000f18000218000718000938000f38000738000638000d14000c14000b14000a140009140008140007140006140004000003000002000001000 5 24 10 (.L 90 0x80002070010070000000045d018101018018b40100b4004162c12d25810125802cf58148f5810171800101805c818140818100818018e2010163c00083805883c138f20100f2002183c10070000021c10183c060d3c100d3c00021c03c23411cd08100d08008b34100d2c03562c13c76013581c13c758100b5802ca58100b2802c828158828100b20000a2000181c02c72012872013c72011872013872016081c15881c10081c03c75812161c11c92013892010092000161c02162411c95811c558100958028d58124d5811cd58114d58100d58059834159824100d28000960035828159828124a6012852012452011c520158814100a600016140008140345601285601598141218141018140 0 8) (.X 22 0x2cf5810163c000f4005883c14083c10161800101805881814081810161c03c72011872015881c10081c02181c10081802181810181c00181801c5601185601018140 16 15 1 (.L 20 0xa58029558100a58001558028f58154f5810153c054c3c158c3c100a3c03133c12933c15933c100c3c000f4c03163c14d63c10163c05903c100f400 22 10) (.X 48 0x401810403c10401c13c70011870013160810070000000043165413164c15525814d258101258001608048b58108b58100b5805902c15900810155803105412905415905413104c12904c15904c108630100c1800171800161803101815d018159018100c3c00163c000b4000154000024000134000101803103c15903c12cf40154f40108f4014cf40118f40100f400 1 15 2 (.L 50 0x41c010a1c100a1c01131c12931c10042802951011d51010045400131c05471014c41c10041c01c01010040001070010070000021c14d51c11161c15561c10961c14d61c10151c00021c010c1c154c1c158c1c108c1c14cc1c100c1c01013011c13010463011d60410465813161810161c01015811c158118158131604101604000704000118030f04158f0411cf04118f04100f040 7 4) (.L 17 0x111c04441c10041c00111c01011c14411c100444044f1011cf1014443c10043c00110400070401013c144f0411cf04100f040 7 17)))), by decide +kernel⟩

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
def Gc1m4_0_0 : List ℕ := [92388286649120]

lemma c1m4_0_0_0_3 : Ce 6 0 2 4 281474961003570 Gc1m4_0_0 0 1 :=
  ⟨19, 0x531042304351531543153215421432004220438532054201530143805301529154005290540, 0, 0x30308c040, 0x0, (.L 129 0x71400053c01c11413c11411c504100504014604100604018904100604000504000124018404114404124404105124101124000110024444105110101110010a44144828144210100828001128000408020228144228110a0813c214144810100f0800833c100a08008d28100a34034e28108528101128044c28134c28114a10124a1012042810050800871410071400872011481c10833410401011461010861013c30410511c108744114b1c100528000e28000a2400111000042800061000062400061030081800081400081000081c00072c000844000744001104001148000f04000334000f48300f34000e34000828000528000a24001104001148000e28000428001130000e34000a30000d3000081c00081800081400061400084400074400033c001148000704000004000304001104000f04000810000610000510000010000528000e28000428001140000334000f34000e34000a30000d3000082c00072c00052c000624000424000a240008080007080006080005080003080004080 5 7), by decide +kernel⟩

lemma c1m4_0_0_0_1 : Ce 7 2 3 5 281474962056515 Gc1m4_0_0 0 1 :=
  ⟨23, 0x26400545064125485430264165316541643164301641653005332639163406401640053205481639165006390650, 0, 0x3c308f040, 0x0, (.X 162 0xd24034624120624100624000d0c02431813460c12060c13470c12070c11870c10070c01c40c10031000c11010060c01060410c118100118020404118404100118000110018704110704110504100114004a1410011c004a1c11472810072801c528128d14100d14000528034b14128b14134b2410031000c61010052c01432c134b0c100b24000b0c02422c10c22c124a34120e2412463410c63412462010c62012421810c21812103810451c10c51c13471411c51011430413410c10022400832411490c124a2c10ca2c11cb28134a0411cd2c11522c10052800052402901412501410051000071400072800071800061000161c301618300d58000d20000d1c000d18000d2c000b48000d28000128000b28000a0c000c04001428001130301150301138000938000f38001024000510000128001028000a24000a0c001428000b28000b24000b0c00053c000d0c000548000b48000d58000d20000d04000c04000d1c00081c000840000d18000218000818000718000d14000714001014000d2c00022c00072c000d28001528000128001428000b2800053c001124000d24001024000b24000a24000d48001348000548000b48001138000838001038000f38000938000d0c000c0c00020c00010c000b0c000a0c00090c0008100007100006100005100 3 8 4 (.L 7 0xc04030804100c2000080403032010432010080c0 1 12) (.L 7 0x824024d20100d2000082403432012432010080c0 9 8)), by decide +kernel⟩

lemma c1m4_0_0_0_2 : Ce 7 1 3 5 281474962056515 Gc1m4_0_0 0 2 :=
  ⟨17, 0x26416541643026405430154825486530053305456431053265312639265016391650, 0, 0x3c308f040, 0x0, (.X 58 0x1028028f4010c234100940040224100240008340140304100f0800863c108318100140000318000640000f18000f40000f14000510000610000830000804000904000e08000308000f34000e34000234000e24000224000f18000318000920000e30000930000830000f14000f04000304000904000804000f40000340000640000140000d2c000200000100000b00000f28000e28000228000d28000c28000b2800091c00081c0006100005100 9 14 15 (.X 33 0x8d3c128d3c100f3403423c10432c10032c000b0000c22c10022c10032c00022c00cd2c108d2c100f0803ca0812ca08100228008928140928104824100920000928020c24128c24108e28100930008938130e24128e24100d2c000e34000e28000e240 1 2 12 (.L 7 0xb0002c10010012c00010002c2041002041002040 0 11) (.L 19 0x128028d04100d04000128034f04128f04100128004928100f34000d28000928001028028240100240000f0404010813c2041342041002040 10 1)) (.L 13 0x830020930100930024730130e1c100e1c01c93810091c02481c100c1c00081c000920000e240 12 8)), by decide +kernel⟩

lemma c1m4_0_0_0_0 : Ce 8 5 4 6 281474963109460 Gc1m4_0_0 0 2 :=
  ⟨26, 0x6552751764036587541375137497641074437607540075037500642274427501750765165401658064307512749276017491760, 0, 0x483092040, 0x0, (.X 214 0x2d14c10d34410134400cc4414cc44120c1c130e1c120e1c100e1c01c538130e14100e14000520038c14120c14114d3011cd30115038100c14000c34001038015030135030138c4010d03c14d03c10ca3c14ca3c10ca2c14ca2c108360100c4000100c03024010c24014c24010026000956010c22814c22810935412d24c14524c134e30100c04000c0800543010943013164010105804175810175804173c158f5c138f1c10535010935010453c10c53c14c53c138f14124f14138d4010024c03130c10834c130e24120e24108a18104024108a24100c50050830141714125714114f3411cf3415875c100c14000c4c01523015123014d230100e20000920000c58000c20000c18000c38000e14000e20000a18000e24000a24000e34000b3c000f38000f28000f24000f58000f44000d38300d28300d24300f34000f5c00171c000f1400011400171400050c00052000016000051000015000146030141030155000156000154c00011400050c00051c00054c001520000520001420000c1c00054800144800124c000f4c000734000c34000c1800124400051000103c000b3c000f04000c38001038000f38000100001008000b28000f28000228000c24000f24000e24000024000224000a2400105c000f5c00095c001914000f14000114001714000c58001058000f58000f0c00010c00020c00050c000150001550000c20000120001520000e20000920001420000c48000b48001548001448000160001560000360000c1c000f1c00011c000e1c00171c00051c00161c00081c000f4c00014c00154c00054c00034c00144c00124c000c44000b44000f44001244001034000f34000e34000734000c18000b18000018000a180009180008180007180005100 5 9 33 (.L 30 0x71801c118100118004018100018018c0011890010012410011c02480411c804118804100c00000120000130124c04120c0411cc04118c04100c04004930100930118930120c24100c240001240305241045241205241009140 6 7) (.X 32 0x2ca4c14d13c100f4404c33c14433c100f6003ca60100a4c000f0c06032814c32812ca0c13ca0c100a0c00c12816012812826016010810010800012802c6041086041286041001080001280001180089041289041189041001240045241009140 15 11 0 (.L 10 0x160060b04100b04000b6000432c16032c100b0c00cf2c160f2c100b3c0 24 1) (.L 8 0x14c004b4c100b04000b4c004f2c14cf2c100b04000b3c0 19 1))), by decide +kernel⟩

lemma c1m4_0_0_f0 : Ce 6 1 2 4 281474961003570 Gc1m4_0_0 1 0 :=
  ⟨18, 0x54015301531542153210530543104225320432014381540052915295420053104350423, 1, 0x30418c151, 0x1000, (.X 98 0x30414100528000a00014f28100f28124014100f2801443c12843c100a10000c10028e10130e1010071801c31813cb2810070c01c80c12880c124c28138a3011400c11000c13030011c90c13090c100b28000a30000c0000072400093000103030094000090c000320000500000b0000090000030000053c000f00000200000f08300f34000500000f00000400000800000200000f2c000b34000b0000052400090000050c00040c000300000e10000a24000b28000a30000a2000092000032000080000053c000f2c000e28000b28000524000724001130000a30000930000510000f10000e10000940000f34000e34000b3400043400050c00090c000c0c00040c000720000b20000a200009200003200007180003180005000004000003000002000001000 12 5 17 (.X 15 0x41800000040c928128c0c100a24000a0c02452810c528101114000528000c0c044c14128c1410c5301005300 3 4 6 (.L 3 0xa1002831010040c0 4 10) (.L 7 0x71801c41810071000041801c31011831010040c0 6 7)) (.L 11 0x800020b00100b0000080002ca00120a00100a00028c00100c000005301005300 0 8)), by decide +kernel⟩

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
def Gc1m4_0_1m4 : List ℕ := [92388286649120, 167133602435585]

lemma c1m4_0_1m4_0_3 : Ce 8 64 2 4 280886550484018 Gc1m4_0_1m4 0 1 :=
  ⟨15, 0x652414351531432015301438542053205431643504381529154005290540, 0, 0x30308c040, 0x0, (.X 66 0x30624130608124a18108a18104310100a1801822810040c00040000c210100210100408008a10100608008c18100608030224110908118908108c34100908024808100920024720120b24104e20108330134304100428000120000e20000a1c00091c000b20000b1c00081c000138000428000118000a18000134000630000d30000b24000424000a24000624000b20000120000e20000a08000d0800090800080800010c000d0c000c0c00020c000b1c000a1c00091c00081c0006140001000004000002000 2 1 11 (.L 19 0x120004920100920000c24024230100c08008d30100d30000124000d080242041341081001240001080246041086041001180182041001080 8 1) (.L 7 0x4000101001001100001000102041002041001080 0 4)), by decide +kernel⟩

lemma c1m4_0_1m4_0_1 : Ce 9 130 3 5 280959565980995 Gc1m4_0_1m4 0 1 :=
  ⟨16, 0x2548653026391545643076345430654116341640264005481639165006390650, 0, 0x3c308f040, 0x0, (.X 105 0x38a20138b20128b2010082c00082802ce20128e2010083802033810c22c10c214100e34000e0c03423810c23813421c10c21c10023400833413033411033410031000c61011cb38108e2c10c21810ca2c110614124b14138b14124b18138b18104a38134a3810ca3810083802093811093810082c000b28000b0c000610000614000e04000e3400091800091400092c00072c00062c00051830052c000e28000e0c000920000938000238000038000904000004000804000e04000e3400013400093c000130000d3000021c00001c000e1c000918000218000818000e18000718000914000214000e1400061400092c00022c00082c000e2c00072c00062c00052c000828000e28000128000d28000b2800020c00080c000e0c00010c000d0c000c0c000b0c000a0c0009100000100008100007100006100005100 7 13 3 (.X 11 0x4e1c10ce1c100e1c00011c03831c10431c10070c038d1c104d1c10cd1c100d1c0 6 14 26 (.L 8 0x72c02c31c100b0c01c60c12c60c10060c00ce18100e180 11 7) (.L 46 0xe04038004100004004400100010000e10104e10110504100510004e14110e14100e0403880411080410080402060411460413832010432010011400431410080c00050c02060c11460c10011400491410050c000914014624100e14000e10000818000118014638110638124e18120e18104e1810ce1810011800060c00471810c718100718000e180 1 14)) (.L 23 0x11000401010001001070010000400011000001c00070411070410011c10011c004c1c100c1c03031c104d10100d1000011c00070c010734104d1c130d1c10cd1c100d1c0 4 1)), by decide +kernel⟩

lemma c1m4_0_1m4_0_2 : Ce 9 129 3 5 280959565980995 Gc1m4_0_1m4 0 2 :=
  ⟨15, 0x754554306430264025481548653076346541264164312639265016391650, 0, 0x3c308f040, 0x0, (.X 70 0x8b1810432410032400002400c22410022411422410062c01822c100224008b24124b30100608008518124614100608018a08124a08114228100228028808100214008314114304100828028c20104830104720120d28100114000b24000510000c2c000c2800062c00061400061000081c00083000063800080800020c000c2c00062c00022c000200000804000c04000604000304000004000c28000628000228000834000c34000a34000c24000624000b24000024000a2400081c00011c0006140003140001140006100003100005100 1 2 5 (.L 21 0xc14030a14100c28000a14028214100c14000214030914108914100224000c240009140301241141241001240240041000040141081002041242041002040 5 12) (.L 3 0x6040182041002040 1 6)), by decide +kernel⟩

lemma c1m4_0_1m4_0_0 : Ce 10 261 4 6 281032581477972 Gc1m4_0_1m4 0 2 :=
  ⟨22, 0x8655275176413750765127443658165817507541375187442750376037496540754076402749276017491760, 0, 0x483092040, 0x0, (.X 166 0x3113c12124413d244101244048844110a44128544110544131114100a4400111402844411444413033c10084404432010111004431013031010403410c94011c94010073801c93810c22411c224100844044f20138f2010033c00083c00c43c12043c13921410021c00831c11831c11431c11031c14131c10031800c518124518100f1000c41411c41412451013c51010031000c81010032000c22012042810ca1011ca10104a10138948121224140c1c10c73010111004461013861011063c13d130139130101404000938000934001224000330000b50300c2c00074c00104c000a14001224301234301214000314000914000714001014000f1400114c001114000730001130000c4c000614000a10000310000710000110000610000510000a0c00020c000224001224000350000220001220000920000a1c00031c000a44001244000344000944001544000940000330000730001130001030000a0400030400140400070400110400031800091800071800111800074c00114c00104c000c4c00123c00083c00113c00063c001238000938001138001038000638000f38000a14001214000314000914000714001114001014000614000f14000e14000800000100000e00000934000e3400003400072c000c2c000a100003100009100008100007100001100006100005100000100 7 9 12 (.X 20 0x40e04100138038d0410013403890413490410031404090c11490c10473810032400090400073800071400c72410472414091c13891c11491c10091c0 16 3 14 (.L 7 0x71401d01410074000101401c3401143401003400 5 7) (.L 7 0x14040510041014400010040503401043401003400 1 20)) (.L 75 0x100004800100800021100105100101100000100044e00104e00100804000138000144121104139104101104044904144920144a20104a20100a20000804028e20104e20100a38000838000138000e00028438120438104438100438100e00000e10000c3803843010084400083c000c3c000c3803c530138530100c1403c33011433010033003090c100944000c10000e1000c42412042414442410442413091013891010094400093000031400092000090400091800091001490c12032410432411832411032410032400093000c72413072410472411872411072410091c0 0 1)), by decide +kernel⟩

lemma c1m4_0_1m4_1_3 : Ce 8 1 2 4 280886550484018 Gc1m4_0_1m4 1 7 :=
  ⟨13, 0x4320143874356435532115295420542164207524742165246421, 0, 0x203088040, 0x0, (.L 43 0x42801002810001001090011002410042401052410042800031012831010032800c22810051000011011411010050400401410000401010c10030410000c00c200100028000310000524000008000308000008200014000610000310000630000520000c2c00002800022800002400052400081c0006040003040005040004040 10 4), by decide +kernel⟩

lemma c1m4_0_1m4_1_1 : Ce 9 129 2 4 280955269960754 Gc1m4_0_1m4 1 7 :=
  ⟨12, 0x543153211529542164357435642064387524742165246421, 0, 0x203088040, 0x0, (.L 43 0x81c02051c10081c00051c01c01410050000041410051000040001030010051010052001402010030000060c10031800c21810011410000401010c10030410030000c20010060000020000000820080000031000051000081c00082800082c00072c000a240003080006080008000007000006000002000003040005040004040 7 8), by decide +kernel⟩

lemma c1m4_0_1m4_1_2 : Ce 9 65 2 4 280955269960754 Gc1m4_0_1m4 1 8 :=
  ⟨17, 0x64207529542064214320143865245421742053211529843504228524842175247421, 0, 0x203088040, 0x0, (.X 48 0x3c00c10000c00c50012803c10403c10092002412010002800012812012810050c00c21410090400402410000400030410000c00c20013ce28100320000a3800000800050000032800002400003c00093c001020201038000c38000a38000f38000d00200d08200934000320000a2000091c000c2c000304000a040009040008040007180005080000080003080004080 15 0 15 (.L 14 0x804004f20100f2002033c10033c000f0400ca3c120a3c104a3c100a3c02803c10403c10033c00003c0 1 8) (.L 13 0xf2002033c10033c000f2000c13c12013c100f0402093c10493c10093c00c03c12403c10003c0 8 15)), by decide +kernel⟩

lemma c1m4_0_1m4_1_0 : Ce 10 321 2 4 281023989437490 Gc1m4_0_1m4 1 8 :=
  ⟨16, 0x1529532164215421752964205420843574206524432014388524842175247421, 0, 0x203088040, 0x0, (.X 49 0x2c01810001801810012c80c100c0400403010402c11802c10000400030410011811c11810080c00c22010c02010000c00c200100020000008000b30000030000d00200d08200c34000e3000070c000f38000b00000b30000e30000030000c34000704000c04000b20000020000718000118000a1c200a2400052400062400000800080800070c00010c00060c00020c0005100 1 11 16 (.L 3 0xb3003012c100b040 12 11) (.L 12 0x704004b1c100b1c01c32c100b04000b0c01c62c10462c10c62c100b1801812c100b040 1 7)), by decide +kernel⟩

lemma c1m4_0_1m4_f0 : Ce 8 65 2 4 280886550484018 Gc1m4_0_1m4 2 0 :=
  ⟨27, 0x743873207420153105310529652405401540642015307524053005247421542153216421543164350423143815295320542004224320, 2, 0x30448c55320f308509, 0x10007601, (.X 181 0xd418164f50130e4c14850415042c14c25014025013825015540811940813d408111408151240164e0414ce04140e0410ce0411c008104008150f6010121405024811424812c45415951011c930105758104a5c11c13013813012cc04154428118428130a10124a10130b28124b2816581810050800801414030813830811430810482810196000191800141800081800181800063c00060c000608000c10001758001618001904000c04000804000704000504000100001438000e0400103800100400152c00142c00162c000b10001528001758301728000a10001618000628000610000600000c04000c2400140c00103830100c000e0c00050c00030400150800082c000818000828001818000b04000930200b24001408001160201108000f08000408000308000300000200001550001950001348000c1c00081c00144400124000074000196000146000136000155800175800193800133800073800103800152c00142c000c2c00082c00072c00162c001418001818001618001a18001214001528001728000c28000828000b2800153c00193c00143c00183c00063c001510001710001410000810001610000b10000610000a10000f1000140c00070c00100c000e0c00050c001508001408001308001208001108001008000e08000f08000408000308000c04000804000704000e04000504000d04000c24000724000b24000a240008000007000006000005000004000003000002000001000 2 7 11 (.L 89 0x800020600100818000600020118100118100404100400018420104810100810100810000604020110100110118404100404004c10100c10010f30130910100424000c3c011424100000400c3c030e3c100e3c03d538101538038b5410142400152c024b5015542c15533813d33815544c13d44c100e2c00133800154c00144c00133c05414c15014c13c14c100e2c02c73810142c02d05014d25014125010102c00124000144805054810141405031411410c101504001404000604000f0400040400030405420415020411820413c20411020410c20410130401414814d20410120404900410d00410102c00100402c74010474010074000073800020404021c13821c1047081007080 0 8) (.X 10 0xc3c00000042475015031c10831c10141c00070c05021c10c21c1007080 15 14 15 (.L 23 0x70801c60810071800060801c11810811811c31810060c00060400ce18104e18100718000e1800060401cc18138c18104c18100c18018f30100c3c018f38130e3c100e3c0 2 7) (.X 43 0x4ce54159504119904100c18001904001604030118164604158604100604004e18100e1803931810131801984c10830410150400030400020405540416540411940410d404109404101360060f4c10154c00133c05544c16144c11944c13d44c10140400153804ce50104e5015543811943810143800133c050f3814ce3c100e3c0 2 4 8 (.L 3 0x4040042101004080 1 4) (.L 41 0xc10011530101530055630100c58058630100c18018a30110a30100c28000628030128118128128b04130b5810162c02c15812c458101610011558101558000b04000a0403015415815415950412d50412950410153000150403135410535410154c0000045012100485101012100005100482101142101004080 4 12)))), by decide +kernel⟩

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
def Gc1m4_0_1 : List ℕ := [92405466518032]

lemma c1m4_0_1_0_3 : Ce 7 0 2 4 281436306297906 Gc1m4_0_1 0 1 :=
  ⟨18, 0x643564210530432015305420652453200422052454311531542153211529143805290438, 0, 0x3c308f040, 0x0, (.L 80 0x60c00c21810021800020c00022801810810c108128108128204100204008d04100204000d04008f04134f04100f04004b3c100f2c03c02c100b0002c100104b2810021800841812cd3c13cd0810803c10403c10403413c90012ca34108710118304100900000604000f24000f2c000d3c000d00000610000228000d3c300d28000128000b28000e28000710000900000c2800021c00023800023400023c000d3c000f2400074400020c00060c000940000540000604000304000c2c00012c000200000d00000f00000900000100000228000e28000d28000c28000128000b280009200007100006100005100003100 3 6), by decide +kernel⟩

lemma c1m4_0_1_0_1 : Ce 8 2 3 5 281440602318147 Gc1m4_0_1 0 1 :=
  ⟨26, 0x6347545654126416431264016341640053206407430763465301641263964300641754875300533543025481639154806390548, 0, 0x483092040, 0x0, (.X 117 0x4d22c10122c02c34814d20c12c33c128f0c100f0c04d23c10d23c10123c00120c03c14810c148101204049004100140004640118f40101018041118100f4004113c118f44100f4403c14411814414110410110404570410015c04400415c00410524c10d24c12c24810c24810404814d52c13c10c10cd2813c12c10404011804010001803c60410011810832c10ce3410115c001200001240001140000118001448301440301428001328000718000c04000d28000d0c000d1c00152c000f0c000f18000a0c00091800123c001208000f4400194400124c000e34001624301630301654001354000d14000f1c000e1c000d1c001200001100000f04000c0400000400115c00155c00185c00005c00015c000f2c00162c00152c00012c001428000f28001328000d28000528001240000f40001140000040000f0c000e0c00020c000d0c000c0c00010c000b0c000a0c0009180008180007180001180005100 3 19 11 (.L 7 0xc0403130410133000130403034c10434c10130c0 1 12) (.L 9 0x132c02cf4c100f4c00132c00132803c34c12c34c12834c10130c0 11 19)), by decide +kernel⟩

lemma c1m4_0_1_0_2 : Ce 8 1 3 5 281440602318147 Gc1m4_0_1 0 2 :=
  ⟨17, 0x6347531754505320640653076342640643065316541264164312639254816391548, 0, 0x483092040, 0x0, (.X 51 0x20a04124028100028000d04028100134004100508008614134c24104024114304100504000d30000510000034000934000614000d3c000930000808000d3000061000002400103400003400031400061400073c000d3c000638000930300920000b20000930000d30000004000304000504000804000b280008280001280000080009080003080006080008080007100003100006100005100 9 0 18 (.L 17 0x30800c50810030800050800080800c108114108120108100108008904100904004a241009280040241280241080241000240 2 3) (.L 15 0x30800c50810030800050800080800c108114108120108100108008904100904004d241009340340241000240 2 3)), by decide +kernel⟩

lemma c1m4_0_1_0_0 : Ce 9 5 4 6 281444898338388 Gc1m4_0_1 0 2 :=
  ⟨17, 0x7503750764075408744265575413749864176412750274406422749265817491658, 0, 0x543095040, 0x0, (.X 57 0x34c0c118030114030100c0001000413010010461410c61412461410c21812421810464011c30410401811c90c10832410042000060000064000041c00081c001010000534000f18300f40300d3c000a1c00064000010c000608000308000614001010000634000e34000334000534000d3c000a24000324000e30000130000330000d3000093000012c00032c000420000a1c00011c00031c00091c00081c0006000001000005000004000 5 3 8 (.X 8 0xc91410cc14124c141005240005300243141303141003140 12 6 1 (.L 8 0x53403431410033401460c13460c10060c00cc181006300 13 5) (.X 9 0x4010101004040604100400000604000600004c18100c181006300 8 4 33 (.L 7 0x11c01c40410011000501010101000041c0004200 7 1) (.L 12 0x1100046101006100180101010040044401190101006100010100001100004000004200 4 1))) (.L 7 0x52c02c11410011400052c00431412c3141003140 11 5)), by decide +kernel⟩

lemma c1m4_0_1_f0 : Ce 7 1 2 4 281436306297906 Gc1m4_0_1 1 0 :=
  ⟨23, 0x15310530542053214320043865246420643815290529053104230524642104225421632054311438643553201530, 1, 0x3cd0cf311, 0x1000, (.X 116 0x40d18128d18118a4012cc3411d32c100f0803c708134620134f1411c44c13d11c10872011881c13c34411551c12075414475413d20c134a3c10083400081c00074400071000070c000708001228000628000d28000c28000b28000754000f28000d1400051000050c00052800050800102800074800074400071400070c00123c000f34000f14000114000054300100000754000f50000150001414001310000608001228000f28000528000428000b2800081c00074800081800071800131800101800103c00123c001204000754001334001034000634000f3400162c301358000d58000d3000074400154400132c000d2c000c2c001050001250000f50000150001014000f14000114001514000d1400141400071000131000121000061000051000070c00120c00110c00050c001028000f28000e28000d28000c28000b280004280007240008080007080006080005080004080003080001000 2 5 8 (.X 39 0x4553012cc1c130a44100730030a1c101530001128030a5411d52814552815472812851c10072c00071400152802ca1c114a1c15472810072800152801c828154828100828020228108414114a1011c428100428028f10128510100f10000a0801023c128f08100f0801021413c5081285081005080 2 6 10 (.L 22 0x508008d14100d14000d08014334108334114d0c100d0c000000400c44045530101530054730100730030d1c10073401c834100834020234100d080346081006080 2 5) (.L 31 0xd0c000000400c44045530101530054830100830030b2010082c02ca20100d08030d20108834120d2c100834000d2c02073412c73410c73410073403531c10082802062810074c00062804c61c13461c12871810071801c2181006080 3 13)) (.L 30 0x122804842810122800042804872811072810072801c82810082802902010084002064012062810101800062804051812851810084000082804052012852010072802851c12071410071400061402021411c2141182141005080 10 18)), by decide +kernel⟩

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
def Gc1_1m4_0 : List ℕ := [129767388074512, 129771683041808, 129755257164288]

lemma c1_1m4_0_0_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 0 4 :=
  ⟨14, 0x46200620621036140512651165213619461946144621452836213528, 0, 0x203088040, 0x0, (.L 50 0x71401cd14100734000d1401c334114334100d0c03440c10040c01000c11020c13420c10020c00c00811020010091401491c11472410030000060c10060000011812481410030001810c10010c10060400060c00010c00071400030430070c000408000434000234000724000930000c2c000714000b2800092000052000060400070c00060c00050c00010c0004000002000001000 5 7), by decide +kernel⟩

lemma c1_1m4_0_0_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 0 4 :=
  ⟨16, 0x5721462576210720061272103714761157193719471456284721462837213628, 0, 0x203088040, 0x0, (.X 55 0x38310100d14034214110214100310000d0801020c13430811430813830810050c00030801400c10800c10033810833811033811421010c21010030000010c10060c10001800c118100118108b34100318000304000604000d2c000c2c000f0c300f04300d3c000d0c000a30000d38000338000500000d08000508000008000d2c000c2c00082c00022c000318000a2400081c0003040000040006040005100000100002100 14 3 21 (.L 13 0xe00000538100538000e00014238100238100e08014d38108d38100d380343381003381003380 0 14) (.L 14 0xe00000538100538014238100e00000e08014438100438108438100e10008338110338100e000003380 0 14)), by decide +kernel⟩

lemma c1_1m4_0_0_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 0 5 :=
  ⟨11, 0x47195719762176115720061257145721562847214628, 0, 0x203088040, 0x0, (.L 57 0x51c01461c10061c01c81810051800052000062002091810051800091801431812431810031800031000c41810c61010050c00031001400c11000c11881c10030000ca00100a0000012811832410062001832010c21810030800c00811020010030000010c10030400032800092000030430032000050c00090c00030400032800012800052000092000032000061000051c00091c00081c0006080004080005000001000004000002000 7 5), by decide +kernel⟩

lemma c1_1m4_0_0_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 0 5 :=
  ⟨18, 0x71257254819871168196710581487216821082038148210471057105821572848214728, 0, 0x203088040, 0x0, (.X 54 0x40430128430100c10000430200010000a1004031010031012831010031001020c10030800800c10000c040f0010cf0010031000c51010003c00013c10033c10c01410000c00010c10033c00030400090c300904300a24001028000c2800100c000a0c000a4400112000002c00000400030400113800103c00033c00013c000e34000c10000010000a10000b10000a240008180007180000140004140000080004080 4 16 20 (.L 7 0x2c02d00010100000102c00044012c4401010100 11 0) (.L 7 0xc280290301010300010280304401284401010100 10 12)), by decide +kernel⟩

lemma c1_1m4_0_1_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 1 4 :=
  ⟨10, 0x619652105126511461962114621452836213528, 1, 0x243089040203088040, 0x4300, (.L 14 0x30800000040010000040410040400030800030430032000042400081c00061c0006140004000001000 2 3), by decide +kernel⟩

lemma c1_1m4_0_1_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 1 4 :=
  ⟨11, 0x57217621721107190612571976114721462837213628, 1, 0x243089040203088040, 0x4300, (.L 15 0x20c000000400100000804100804000a04300a0c300a2400080000010000091800081c00061000051000020c0 3 2), by decide +kernel⟩

lemma c1_1m4_0_1_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 1 5 :=
  ⟨12, 0x372136287211071976210612571976115721562847214628, 1, 0x2430890402030882ca, 0x5300, (.L 20 0x308000000400b2802812c12892c10012800402810092c000b0400000400032c30030430070c0009280000280009200003080007180006100005100 2 3), by decide +kernel⟩

lemma c1_1m4_0_1_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 1 5 :=
  ⟨13, 0x6821872137280819382182110712871168195821572848214728, 1, 0x24308904020308820a, 0x5300, (.L 22 0x20c000000400a2002812012872010012800402810081c000100000a00000120000c04300c20300c0c300c2c000b18000a1c00091c00081c00061400051000020c0 3 2), by decide +kernel⟩

lemma c1_1m4_0_2_3 : Ce 7 0 1 5 281471821571361 Gc1_1m4_0 2 4 :=
  ⟨18, 0x51305283621521062110619062165104614462165216511461965204528451005123510, 0, 0x1080040, 0x0, (.L 74 0x112004412010080400422010424410110800080804470812070810070801c90810474411c04410404410110004410010111c00091c04411c10011c12411c10811c12070410080400070400110400090404420412420411c00810400810402411ce0010110404460410110800090800020400002400000800112000110000111c00112c001118001128000a08000008200e00000d2c001110000d3c001128000e40000e00000024000d3000083c30081c000e1c00001c000d2c000c2c000a0800000800090800070800080400000400070400020400011800061400040c0 8 17), by decide +kernel⟩

lemma c1_1m4_0_2_1 : Ce 8 16 1 6 281472090011169 Gc1_1m4_0 2 4 :=
  ⟨20, 0x37140721721007200613762056280628721136284721571962103721761157217621461006123610, 1, 0x108004020434818a, 0x5300, (.X 99 0x433c100f0c00c13c12831810403c10c03c100f0003c10011810011c418100324100f0403c204100f0403c504100f1403c31410081c01c12010080400080c02430412030411830412810c12010c10010c11410c10402810400811c310104520100f00000f0c000f0800123c00122c000b1800091800061000090400011c000118000108000f0c00090c00080c00010c00060c00042430041830040c00100400000800011c00010c00010800114000100400000820070000011400134400123c00122c001140000d28001004000a04000904000f38000d38000d1c000a1c00011c000c1c000a00000100000700000b18000918000118000718000814000114000810000710000610000a0c00090c00080c00010c00070c00000c00060c00050c00040c0001080000080 2 9 14 (.X 8 0x71802801811c0181000180189001009000002241009080 0 10 6 (.L 12 0x810020d10100d10000000400d20020734100a18018728134a1c100a1c01c028100a000 4 8) (.L 16 0xd1c03481c10081c02041c120710100d20000d1c00071002043411c43411cd10100d10000000400a18018028100a000 7 13)) (.L 6 0xf2403c124100f240009040042241009080 9 15)), by decide +kernel⟩

lemma c1_1m4_0_2_2 : Ce 8 8 1 6 281472090011169 Gc1_1m4_0 2 5 :=
  ⟨22, 0x5628762057213721061376100628621036100721721107190720371472105714762157197611561006124610, 0, 0x1080040, 0x0, (.L 69 0x130004d10010110004410010134404414c10014c10130400110404c20414420410130804c50810021401460810061401401814c504108114100114104008118200101104044304101344001108001100000c44000c2c001344000c4400110c000218000200000600001150000b48000114001140000240000d08200d00200e34001550001150001304000204000218000c2c000124001348301314000214000114000b48001140000240000e3c000e34000c28000b2800091c00081c00020000010000060000050000010c00040c0 0 19), by decide +kernel⟩

lemma c1_1m4_0_2_0 : Ce 9 40 1 7 281472358450977 Gc1_1m4_0 2 5 :=
  ⟨25, 0x814381482100820671008198711821187108720082107136819072867283728582137103821682187217210571007124710, 1, 0x1080040205288189, 0x6300, (.X 119 0x443410403411003410003402010011810013410011812412470411811c10011c00401c100d1000011013411010481810c81810442010c42010013403420410472411030010c414100c0c000c0400013403120413520410431c100c04000c0c00443010c430104008125118100234000034000834000d10000e34001138001118000818000e34000834001234000c10000810000d1000052030051830051000103400011000010c00020000105000001c00010800012000011c000118000154001654001118000148000f34000a0c00000c00090c00070820070020075020070c000160001138000108000f28000100000200001758000154001654001124000124000a2400002400105000012000114c000e4c00011c00001c00091c000c48000148001118000118000818001034000f34000e34000c14000c10000110000010000810000510000b0c00010c000a0c00000c00090c00080c00070c00060c00050c00040c0 8 1 33 (.X 17 0x60c02401811c01810c01810001801880010002000022010011812411811c11810c1181002200188041081201001201001200 7 9 6 (.L 12 0xa0c00cc28100c28030528100a1400000040091801832412890c10090c00c72410091c0 3 10) (.L 12 0xa0c00cc28100c28000a0c03052810c52810ca14100a1400000040091801872410091c0 3 10)) (.L 3 0x8340341201001200 13 8)), by decide +kernel⟩

lemma c1_1m4_0_f0 : Ce 7 8 1 5 281471821571361 Gc1_1m4_0 3 0 :=
  ⟨21, 0x621036140620051236213510451045286511652146214619052806190525651006210513521062113528, 2, 0x1138044f24a349400, 0x43024301, (.X 122 0x1c308108b0c144b0c11c30811030812c20c14420c10020c000b0c00910c12d10c10110c04520c10120c00c74810121c04941c10141c01c450141108140b44101410050310108b2815031c11d148100224008b2410d448100b24024c2c15050c144f3814423c13414010014010074400110c02d13011cc4410cc4410141400120c00140c00100c00050c000b0c000e0c00040c00011c00011000020c00070c000c0c00040c000b0c00014000101000100c00102800050c00024400104400102c000b44000a40300b28000b24000538000f38000f3400124400120c000e44000b4400020c000200000f3820023c00125000024000014000021c00011c00141c00073000141400144c00022c00102c000c2c000238000f38000538000110001010000710001244000244000f44001044000c44000b44000e44000228001028000b28000234000f34000134000e34000434000c24000b24000a2400022000070c00060c00050c00040c0002000001000 13 2 27 (.X 15 0x2893410024004010810020400470810021c00440814040811c408100210000d24004d08110d081242341002340 9 10 6 (.L 6 0x200009000101000000000500a34000a240 0 2) (.L 10 0x200009000101000000000540a08134228100228008928134928100a240 0 2)) (.L 28 0xe0c00d138100e44038f44100004400f4403d04413904410d044101044044340100f4000103800100c03c24013824010c240100240008d40101038040d38100f40040d3c10103403c2341402341382341002340 3 14)), by decide +kernel⟩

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
  exact gf e [0, i, i + 1, i + 2, j - 1, j, j + 1] (j + 1) c1_1m4_0_f0 H3 rfl
def Gc1_1m4_1m4 : List ℕ := [129767388074512, 167155077272081, 129754502124032, 129797434900482]

lemma c1_1m4_1m4_0_3 : Ce 9 128 1 5 280956425495841 Gc1_1m4_1m4 0 4 :=
  ⟨10, 0x3619461975256521462046144621452836213528, 0, 0x203088040, 0x0, (.L 38 0x81801852010052000051802031411831410050c01440c10031001000c11420c11020c10030800c00810030000c90010051010030000010c10021410090000c1241001241003200003040003240001240005000001000003043003180008180007180005100000100005080000080004080 6 8), by decide +kernel⟩

lemma c1_1m4_1m4_0_1 : Ce 10 272 1 6 281029708379681 Gc1_1m4_1m4 0 4 :=
  ⟨12, 0x462557217621862537195610461047144721462837213628, 0, 0x203088040, 0x0, (.X 49 0x91002451012c51811051811850010061400051820001400091400031412c31412431410031800031401820c11420c10030800c00810030000010c10032c10070c10001c00c11c10011c10031c00030400011c00000800032c000018000218000324000b24000a0c300a04300a2400001400021400061400091400092000030400000400031c00011c0000100006100005100 11 3 21 (.L 13 0xb1001002c10002c000b1000052c11052c100b1401492c11092c100b2400032c12432c10032c0 4 11) (.L 14 0x10000b10100b1001052c10002c000b1400062c11462c11062c100b1801832c11432c10002c00032c0 4 0)), by decide +kernel⟩

lemma c1_1m4_1m4_0_2 : Ce 10 264 1 6 281029708379681 Gc1_1m4_1m4 0 5 :=
  ⟨10, 0x4719862576215719571457205721562847214628, 0, 0x203088040, 0x0, (.L 36 0x71001c61010071000061001c31011831010031000c51010050c01400c10030000090c11031810c21010030801420010c00810090000012410030000010c10071800090c00090400030400050000010000030430031c0007200003180007180005080000080005100002100 4 7), by decide +kernel⟩

lemma c1_1m4_1m4_0_0 : Ce 11 552 1 7 281102991263521 Gc1_1m4_1m4 0 5 :=
  ⟨11, 0x48196821672858145725872197255821572848214728, 0, 0x203088040, 0x0, (.X 42 0x1832010032002020c12021c10831c10051c01c21410031c01830011c00c10000c000a0c108318120318100214008314100a0000012810020c00c00810c22011c22010000c00010c10012800010000020000010c000a0c00021400031400090430090c30052400022000002000021c00001c00081c0003180005180005100 6 3 25 (.L 13 0x71801c01810001800071800021811c21810021800851811c5181005180003181143181003180 6 7) (.L 14 0x21800871810071801c01810021800001800881810081811c8181008180083181203181000180003180 6 2)), by decide +kernel⟩

lemma c1_1m4_1m4_1_3 : Ce 9 8 1 5 280956425495841 Gc1_1m4_1m4 1 8 :=
  ⟨20, 0x45106510052806140512851175113510062036146210651146197510061952108614852576147525, 0, 0x243089040, 0x0, (.L 85 0xd2002063410063401813410062001802012050012001410001401830011430010013400000c018334104334100d0c10000c000d0c000e0c134e0c100e0c00c538100018000218134218100e1403821410060800050801830811430813820c13420c10020c00840c10040c00cf1010831810403410c23811810c138200100d38138f0810c23c10060c000648001348000e14000c4c200430000e3c00023c00043c000038000008000e08000648001348000004000604001204001110000210000034000e34000234000b3c000e3c00103c00023c00043c000020000520000d38200d20000430000b24000a2400081c00060c00050c00020c00010c00040c0 8 13), by decide +kernel⟩

lemma c1_1m4_1m4_1_1 : Ce 10 264 1 5 281025144972577 Gc1_1m4_1m4 1 8 :=
  ⟨21, 0x62006144619651175100619621036140528051285117511951165104510521035108614852576147525, 0, 0x243089040, 0x0, (.X 81 0x2c83c124240101000000b40100f2002423c12023c100b40000b3c04032c13c32c10024000023c02420c12020c14030813c308100b0c00030802c50c10850c10031400cb1410402410c224140224100b4000c22c14022c10834012482c108b20108a2010c14010034000101c000b08000f20000b00000044000718000b14000418200510000b20000a20000920000b24000b08000a08000908000308000340000b50000e5000033c000b4c000b0000090000092820092020094400124400004400101c000304001004000f04000004000704000e34000c14000b14000314000214000b20000a200009200002200007180005100 1 9 23 (.L 12 0xb0c00032002c90c12090c100b2402cf2410cf2410090c00093c00c12413c1241009040 3 11) (.L 9 0x440450001010000010440009401449401009400401241009040 17 0)), by decide +kernel⟩

lemma c1_1m4_1m4_1_2 : Ce 10 136 1 5 281025144972577 Gc1_1m4_1m4 1 9 :=
  ⟨24, 0x52875113510061945106210861985116511461985103614521006209511061405126510761475109614952586148525, 0, 0x243089040, 0x0, (.X 116 0x3c904144904145014100904024204101014000f0400010801414013d00414500410900413d40410010800540810905010100400105000434015034010100c04090c10032402540c144c1410095004025012425010140804020c15030812470c10030800031c008b0c11cb0c10404011404010d04410c24010032c00c72c144c1810c21c10c224108724134114100114104518144614130614145230100d0c000d1800060400061400043420061000095000064c00091c00021c00154c200b54000b1c001008001024000a1c00091c00103c000d0c00172c00032c001640201624200f58001000000d18000a48001024000f24000d04000f04000304000004000604000b54000f5000035000015000064c001044000f44000644001244000944000630001230001130001008000308000b08000908000f38000d14000314000614000114000c14000b1c000a1c00091c00021c00081c0006100005100 17 1 19 (.L 15 0x144004d44100d4403434410034400014403454410c5441045441346441006440011140181441141441001440 17 1) (.L 3 0xf4403c1441001440 17 15)), by decide +kernel⟩

lemma c1_1m4_1m4_1_0 : Ce 11 648 1 5 281093864449313 Gc1_1m4_1m4 1 9 :=
  ⟨38, 0xa510a5284621051306210620a5258510451035109511751136193621962052100528a511621146190619a614361462106511851186196510761475100512a619652175259614952586148525, 0, 0x243089040, 0x0, (.X 182 0x30278144d1c100d1c03431c12cf2411d44413020c101e0800144407910815024413024410024400111c00834411c34415104410904411d04413104415124410030800031c00960c11d60c104c2c104030124030151b0815034010834011c340130340150d4810035800c75810d93410593417a24410df1c145a3010cc5010c23017823017812410012415c12418837810837814437815c37815c304144d6810c27c12ce3c10875013541c13141c10d36410536410d14c10514c13534413134416934414934413ca2412ca2410227800038800228400224400036400016400034c001384001304001444000378001e44002294001960001344001334001364001360001348000e2c00141c001f1c00021c00073000075800201c000a24000878200894200a20000c68000d2c00034c00038800138400146c000378002294000304001304001e04002290002360302314001408001f08000308001b08000f28000344001344002244002144001e44000144002038000f3800143400033400133400013400113400141c00201c001f1c00021c000d1c000a74000f24001e24000124000a24001430001330000230000d30000100000c00000364001364000164000d64001c74201c58000358000258000758001368001a50201a6c201a30200d68000c6800136000196000035c00015c00095c001654001448001348001148000d48000340001140000f2c000a2c000e2c000d2c000c2c000a200009200007180005100 13 1 17 (.X 20 0x2cc24101e5c00095c078c5c124c5c12cc5c100c5c05c330100330001e30000930000c5c02cc0410c13017813012413015c130100130030d041001340 11 1 18 (.L 12 0x12c005e2c101e2c07972c10012c00172c07892c10492c15c92c10092c02412c10012c0 11 1) (.L 3 0xd2c03412c10012c0 11 13)) (.L 16 0x113004473010073001c33010033000113000c13014413011cd0c130d0c11c334100130000334030d0410c1341001340 12 17)), by decide +kernel⟩

lemma c1_1m4_1m4_2_3 : Ce 9 128 1 5 280956425495841 Gc1_1m4_1m4 2 4 :=
  ⟨22, 0x3621752546210528652142105210361432106211061976200621851046147528761465104619451036193510, 0, 0x183086040, 0x0, (.X 234 0x92811884411883810083802113810123803804810120000003800113804910013910013804410004400074412023810023800084400074403910812024411c24410060c01920c118a48100744000244020d4411cd44108d44100614018a14114b28100b28018a34148d2812cd28100140000b34000d28000d14040d0414813414413412c13413813412813411413410013400503414503410d034100f04138f0410503c100834000734000234000034000334000b34000d1400103400103430103c04013c10100c040f0c10014000033c00434013d00c13500c10100c04524010d24010120c00534810d34814910413d10413910414014413414410014400134800124000123400122804520414c148140148134148128148128b00101138004f38144f3810cf3413503810002c00012c144f0810033c04910c13d10c100148004f48138f48138f4010013c048f00144f0010403c11840814010c13410c104038134038138008120738100c24100c00000130128c04114c04114b3010080800021c13421c12070814914c10014004130414530414d50414550412041c10081c000810000808000708000234000210000700000200000034000a2400012c00013400012800011400110c00023c00000820003c000f38000c2c000c28000c14000c24000c04001304000c5400135400015400081c00134800134000124000080800070800081800010000070000120000020000135430134400014400154400144400124400104400024400004400130c00010c00100c00110c00123c00103c00023c00003c00113c000c2c00012c00002c000834000134000734001234001034000234000034001134000334000f34000b34000838000738001038000238000038000f38000d38000c28000128000628000b28000c14000114000614000b14000d14000a14000c24000b24000a240008100007100002100006100005100 13 6 8 (.L 28 0x638039218101218000118018e04138004100100004a0010063800002803801812860010060000071810071801c21810071800121800021800060000061401cd18148d18108d18100d18138d18114d181006340 14 6) (.L 15 0x110c04460c10060c00d018101018040118100118000644000614004d18140d18144d1810cd18114d181006340 3 17)), by decide +kernel⟩

lemma c1_1m4_1m4_2_1 : Ce 10 272 1 6 281029708379681 Gc1_1m4_1m4 2 4 :=
  ⟨15, 0x562806283628721107196210372157215719762186254719461037193610, 1, 0x18308604020738820c, 0x5300, (.X 29 0x24520100918024518100824024120138b20130b20100124004024100900000930000120000b20000b38000824000e24000d24000100000900000b30000930000b280008140009140007203007140007180005180005100 9 14 21 (.L 3 0x838020938100e240 14 8) (.L 8 0x93002483010083000000051c638100e18018938100e240 12 9)), by decide +kernel⟩

lemma c1_1m4_1m4_2_2 : Ce 10 264 1 6 281029708379681 Gc1_1m4_1m4 2 5 :=
  ⟨18, 0x862557200628071936287211562857144628762162103721472157215719561047194610, 1, 0x18308604020524818d, 0x4300, (.X 66 0x2cf2011c80410070c00031000c41c10441c12871010c71010071800071000080401811c11011c120704128b2410070400401c11c418134c1810070c01c80c11850410442011c81012c73c10063000061400061000011000051000080c00041830041430081000063000084400082c000b2800081c000d1c00001c000b1c000a1c000b40000a4000071800080c00083c000b3c00073c000e30000d30000630000804000004000604000614000114000b24000a240008100007100006100003100001100005100 7 11 33 (.L 3 0xb0400472c100b1c0 1 11) (.L 42 0xd1c01c634100d18000000500524014124100124000524004424114424100910024a10100a1002901010101001034010100c00c840100840040b20140b0c124b0410082c000b0400091002042c10c42c10442c128b10140b10124b10100b1001032c140b0c100b0c000b04000b1002072c10c72c10472c11072c100b1c0 7 13)), by decide +kernel⟩

lemma c1_1m4_1m4_2_0 : Ce 11 552 1 7 281102991263521 Gc1_1m4_1m4 2 5 :=
  ⟨21, 0x728a7106821681908218211972597108710071367283728072572108721482138215819571048194710, 1, 0x183086040212288109, 0x6300, (.X 53 0x1011c11c60410071000060401011c118704130a24120a2410074401c64410070400401c10451010132c00102c00103c000728000724000700000510000f1000101000141c00121430121030121800071800132c00102c001244000644000c28000728001024000c24000724000a2400103c001010000710000510000f10000638000c34000c20000b20000a200009200007000006040005040004040000040 10 7 29 (.L 29 0xc20020430100c10000c3400042000133430132c000b2000102c000c28001010000c10000a1000042004091013091012891012091010091001072410072401c4241289101009100000005491281011280447281007280 8 12) (.L 3 0xa040047281007280 1 10)), by decide +kernel⟩

lemma c1_1m4_1m4_3_3 : Ce 9 128 1 5 280956425495841 Gc1_1m4_1m4 3 4 :=
  ⟨29, 0x6143621852885100621052805138525651075103614062046216521461462106211521075117525061976148614461985116511451035100512, 1, 0x4c20130402465491c9, 0x8701, (.X 147 0x40001004000240104240101008040f08100f08008e3c158210140004110718100710010e1c110b08104024124b04110b0410cb0410d61c10d61812c40c10440c101004040d04104034101034000034000f38034e0013c03811003810003800013815820011820013c008100108100038000e10000238104238110238100f40134f4010c85810cc2010c40015401010801010105800025800160400161c001618000b10000210000110001858000010000c60000c2000005400004000002400003c000008000044000c6c000e1c00105800185800162000160c001958000c0c000204000e04000b10000b0c00136420144c000034001134000f3400040c000070000044000054000040000c60000b2400002400003c00106c30103c00093c000c6c000b08000008000f08001408000238001a58001958000c20001820001620000108200b04000004000904000204000e04000b5c00141c000e1c00161c00011c000218001618000118000718000b1000001000151000021000011000144c00074c001234001134001034000f34000e34000134000c0c000b0c00000c000a10200a0c00090c00080c00010c00070c00060c00050c00040c0 4 22 7 (.L 9 0x10040416041010580016040400581040581000580004581016100 1 16) (.L 21 0x10c00470c10011c00070c00491c10c91c10c60410091c00000050400c10000c00c6001000180015180001180004181544181044181006100196101016100 3 1)), by decide +kernel⟩

lemma c1_1m4_1m4_3_1 : Ce 10 272 1 6 281029708379681 Gc1_1m4_1m4 3 4 :=
  ⟨30, 0x71486105610761006289625961096280613861137148625971456280720362872100719871496117611372147216210762157195721461036100612, 2, 0x58201604020340820e2516092d2, 0x53009801, (.X 166 0x4610110c2c124c4413d130124a0014402812c02810031c10431c10032011832013832010432012003810c038128060104d3c13810014800412000411c00411400410c00410061000121011921010521010121001054813cb4410050c11850c14891012891010113c000c3c000b3c04403c13003c12c03c12803c11803c10403c13cd1814860412860413c60413460411460414420013020012c20011cc54114c54100108100c54000754001754001c5c201c68000c28000a18001200000014000b3c001b68001004000a0400020400081c00080c00070c00002000001c00001800006000000800000c00002800003c000a1800063800016c200108200604000f3400151400051000032030031c30050c001130001200001d0000112c000c2c001c2c000020001c68001b68000b68000c1c00001c00081c00002800003c001218001118001018000018000b18000818001918000a18000f18000060000a60001154000c54001754000b54001654001038000038000638001224001124000c24000024000a24001428201424001108000c08000008000b08001334000f34000634001214000c14000014000614001204001104001004000004000b04000a04000f04000604000e04000204000d04000504000c10000b10000a1000091000051000000c00080c00070c00060c00050c00040c0 21 0 5 (.L 30 0x110004b10100b04000b1000522c11122c10122c000000501160060a44160044101100044c00101128000a30144c28104a10100a10028010104010110900100c28000024000010028030124c00110c00100c000315001000540 4 1) (.X 55 0x554100154114154101514001504014054104054100054001504000f54104f54154c14100c14014030154c00100f54054c3c100c00000c3c000a3013ca30100c28031128130b28128930100c2403112413113c13c14412864413c64410111800112400110402804413c044118044124044104044131100144b0412862c144b18100b18000b04030b0012802c11802c10402c10110000002c04550012d50013c0541000540 2 7 15 (.X 14 0x81801812013812010080402070411802013802010402012070010001c00070400021c10421c1007080 1 14 6 (.L 12 0x40c01100c10100c000004401010010640100838040e18120638100638018138100e040 3 4) (.L 12 0x11000501010100400101000434011034010500c10100c000004400838020138100e040 4 1)) (.L 5 0x75405401c10001c00021c1007080 21 7))), by decide +kernel⟩

lemma c1_1m4_1m4_3_2 : Ce 10 264 1 6 281029708379681 Gc1_1m4_1m4 3 5 :=
  ⟨30, 0x962886109610061306283721072107149625761057143714572107206210762136107210961186115719071987149714721186257611561046100612, 1, 0x5820160402465491c4, 0x9801, (.X 144 0x1100001104000244104244101108044e08100e0800933816822c11822c12cf08144004101104044c0410403010133800003003804c13130010130000014c10401010c61c10130006820014c20011c20013800810da18110d04130d0414c20410010810c868100e44130e4410c520145030139030101030110f34130f3415402c10802c10cb00101a44001a20001a18001a04001a08001a0c001a6c001a5c000814001c6c201c50000b3c001500000010001140001038001714001814001100001304001308001408000108000d04000f08000b08000b00000e00001000000008001030000e3000003000050c00000c00040c001a20001720001140001a74000b3c001c50001c1c00141c001a6c001160301138001038001a18000718000d04200d08200f34000f64000b54001814001714000814001100000b00001000000e00001600001500001304000704000d04000004001308000b08000f08001408000708000e08000608000008000108000f10000e10000d10000010000110001330001230001130001030000f30000e30000d30000130000b0c000a2c200a0c00090c00080c00070c00060c00050c00040c0 4 7 10 (.L 15 0x1104045a04101a44001a04044068104068101a00000b68101a2c06862c100b1802d5181006540000004007100 1 17) (.L 10 0xc00070c10070000011c10070400070c00041c10441c10c41c1007100 3 0)), by decide +kernel⟩

lemma c1_1m4_1m4_3_0 : Ce 11 552 1 7 281102991263521 Gc1_1m4_1m4 3 5 :=
  ⟨34, 0x814082082103814671097108710a710a72897116819821138190821071308198711072898143710a814382137289725721087216821a71167285821a725571047100712, 2, 0x64201904024d0c93ca20714830b, 0xa9016300, (.X 202 0x4d64414d55c12c43015c43012443015ce0815ce04110e2c134018110038100e0000002c03810012c100110004104a2010093815c93810402814911810064413d25813525814564815924c15524c11800c10400c11400c15c00810c00813420014c20011420014820010010815912810172400885c13885c10085c10485c12485c10c85c10071015c71012471010c71015933414544c15d44c10081c12481c10c81c12d63011563014565015d65010084c00024c00164c000d4c00154c00144c00114c00130400135c001314001310001348001a4c00144c001c68201c6c00163c00163400165000164800154800080000002800002400000c000648001d6c000200000214000204000114000238000e00000e04001630001530000c1000071000001800001000002800000c001818201160001128000e74200e08200e04200e24000b2400012400052400080800073030071030081c00163c000838000238000234001634000f70000800000200000700000e00002100000018000080001f80001650001630001530001f7800164400004400064400144400162c000e2c00002c001d6c000f6c001c6c00084c001a4c000d4c00194c000804000204000e04000004000b0400085c00165c00075c00155c00145c000c5c00115c000214001614000014001314000114001160000710000010000c10001710000248001648000f48000d48001548001448001148001348000828000028001128000128000824000224001024000724000f24000e24000d24000024000c24000b24000124000524000424000a2400080c00020c00070c00000c00060c00010c00050c00040c0 5 23 6 (.L 55 0x21000801011030810020c00840c10021000001000040c00931010131010d31010131000014c11014c10c14c10130400130c00404c10c04c10891010021000011000042400851010451012451010004c04c500110c1410130c04d70c10135c04c15c100c1400051003091411091410015c00170c00021400001400131400011400052400455c10c55c10971410171413171414d71410571411171412571410d7141017140 4 2) (.X 6 0xb10010c2c100c2c00000051d7141017140 1 19 0 (.X 7 0x84c10084c02004c10004c02014c10014c1013040 4 0 10 (.L 3 0x131004c0101000100 4 19) (.L 13 0xb2402442c10042402c11012411010011000421010021000801012c0101040101240101000100 9 11)) (.L 36 0xf2402563c10163c000f24058a3c124a3c100f28000004500d0c00c634158d24100d24024034100d0003520013520c100d1800120c03521810064810c64810162402405810064801804815910014910010160000004400004805930014530014930010004c00014c1013040 9 15))), by decide +kernel⟩

lemma c1_1m4_1m4_f0 : Ce 9 136 1 5 280956425495841 Gc1_1m4_1m4 4 0 :=
  ⟨30, 0x361965110614752536214619652146217511851185254510052806200512521062113510352805250621851006190513651076148614361462107510, 3, 0x2434c911a4d23d330f19848674c, 0x870143034302, (.X 221 0x192c02cc64101264065d48101930048c74165d30101d30000000510d7010cd70118d7011c504140e48160e4810441817031011032014910413976413d76411c414140510148e44148e3c144e30140e3013ce30104e3011073410c734108c4810040800040400801010401010c400138f40144f40150f40100e6004976013976011461c10461c13471813ce0814814011414013814013014013d00417060c13460c13957013d57013945413d454110624170918150f4c12462010850010450014010812cd64170d24100718000e18000318001c18001918000d1800030000091800121800081800041800031800171800011800081400071400051000051800002020050000091800121400123000044000197400123c001a3c00113c000910000970000934000508000504001550000e3c000e08000e50000c48200e30000e2c00103c000734000434000334001c34001934000f30000f4c00195c000f5c00185c001664301758000f50000e1800171800020000010000091c001214000814000714001238000910001210000810000710000510000e10000e5400080c00070c000e0c00040c000e68000970000e70000470001550201570000370001a70000e64001244000e44001240000540000e4000114000123c000e3c00153c001a3c001c3c00193c00113c00103c001974000934000734000434000334001c34001934001c60000f6c001208000508000e0800040800100800125c000e5c001a5c00195c000f5c00185c001758000e50001550000f50001230000e30000430001130001030000f30000230000f4c00144c001204000704000504000e04000404001104001004000f04000204000c04000e2c000d2c000c2c000a180009180008180007180004180003180005000004000003000002000001000 1 17 19 (.X 22 0x35000c050150f00100f0000043c10043c00045003d010151010100440041110100f1800141803d0181510181010180411181004440011180101441181441011040 6 20 28 (.X 18 0x3971813d71813ce1815ce18100e18001718038f1815cf18118438100e10038f1010043c03d410100450000f1801065013d4181014180 25 14 9 (.L 18 0x1218048f1810123c048c3c100004400f3004993c13193c11993c10193c03c664101264001930001918048e64130e64118e64100e640 6 18) (.L 3 0xe2c02d938100e640 11 14)) (.L 21 0xe70038470100e10000470039a10171a10100468000008570338138f70101c3c07063c100e0c00034c03940c14d40c100350000f1800c65013d4181014180 28 14)) (.L 82 0x141801835010035005100c15034010141805101810034000c840100840001018020940118940100940041124100944044124100904024704100704004f1c10035005130c10034c00000840c44c12444410120400514810124404504810073c01c43c148c4410113004503010044400124000103004501013d01012444014844012044010c440130440118440100440068f10140f1014cf1012054011054010054000043c040f1411053c10053c040f4811523c14824011424011024010123c040f30100004400f3000100804823c11423c11023c13023c140f08100f0804813c11413c11013c10813c13013c100f0403d1041011040 6 20)), by decide +kernel⟩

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
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_2_3 H2 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_2_1 H2 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_2_2 H2 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_2_0 H2 o o'
  have H3 := snoc H2 R2
  have R3 : Tru n d b i j (Gc1_1m4_1m4.getD 3 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [0, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_3_3 H3 o o'
    · exact gs e [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_3_1 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_3_2 H3 o o'
    · exact gs e [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_3_0 H3 o o'
  have H4 := snoc H3 R3
  exact gf e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c1_1m4_1m4_f0 H4 rfl
def Gc1_1m4_1 : List ℕ := [129952071668224]

lemma c1_1m4_1_0_3 : Ce 8 0 1 5 281437461832993 Gc1_1m4_1 0 4 :=
  ⟨26, 0x75280621621105130614361935114619061962100620751165117614461405280512361465216510752552104621451036213510, 0, 0x43081040, 0x0, (.X 212 0x448120704131234160d14150d1412070c10831c10074813cb3014830413d02c144b4014462c131160101210004a1010ca10148a1013144c10944c100d5805873412400811c00812c828100a2000081c02842012442010442010c42011c42011442013576013144813175010402c10022c11022c144c1810492810c92814892812902013084014484013115c14d74410452410c52414852413891410835011c35014d40c14c60810021811021810471410c71414871410c15011c15012893c13893c14d630100c58108c58118c58110c58130b20144b2012840012440011c40011440012c010104010100c5800005800025800161c001618000a24000e2400090400090c00090800091c000b4400185800174400174c000018000b18000218001118000914000d14000910000210001610000810000610000c3c000c00000c2c000f2c00002c000f28000028000a38000c60000c5c00185c000f24000024000a24000e24000c34000e34001834001734000c50001750000d50000004000a04001704000904001404000c0c000a0c00090c00140c00010c000c08000008000b08000908000308000c58001958000c20000020000b20000c44000b4400184400174400014400034400024400084400001c000a1c00091c000d1c00141c00011c00030430031c00021c00161c000c18000018000b18000218001118000c4c00174c00144c00014c00164c00114c00064c000954000c48000d48001448000148000348000748001348000c40000f40000b40000a40000840001140000f14000014000a14000e14000914000d14000114000314000714000c10000008200010000b10000a100009100001100003100002100008100007100006100005100 8 24 11 (.X 61 0x2475811475811075812445811c45811445810161c00161400161001c958114958110958100958001614024e58114e58100e58058c38100c38038d30138d58100c34000d58030634158634100d18035218100648018b48100b4804942c100b5002c850101420051720138958100918058c24118c2410172002105c100e58000958038f58124f58100c38000c24038f30124f30158c3c100c3c03113c100f4400174003d04415d1401011400458401018400408601018200 4 1 9 (.X 112 0x1094c144c4c14841810402010000400002002070012001c148918118b2410081c00092002c024120024118024100024000814024500120014100014000b14124a00114a00100028000b2812842c12442c11442c118b10100b28000b24000b14000b1000001c02872c12472c11472c11072c100b1c100b1c02c21c100b1402c314100c4c04c330100c0c00034400021c03020c12c20c14420c11c30814c308118348100c0c00030800034400031800034800121000040c12c40c12040c11840c14840c14831014d41011c94811894814c94810121000094800030804832410890c12090c10090c00090800094c00d42410942414d42410031400d41414d41412475011475011075014d41c10095000141c00141400031002445011c45011445010d41014d410100048000148100004000b0400014800011400141000040412c4041204041484041144041501101001100 19 1 11 (.L 27 0x4c00024c10024c00074c10874c10064c01844c11931010004c00074c00064c00131000124c11d24c11924c11124c10114c00134800834c14434c14834c10034c00014c10c14c14414c14814c10014c0 19 0) (.L 19 0x84c02004c10004c000b4c10084c02054c100b4c00034c12c34c12034c11434c10034c00131400014c12c14c10c14c12014c11414c10014c0 19 8)) (.L 43 0x35800161800c25811825810025800895810090800832415832410090c00d62412450c10031400d61410035802405810c05811405810005805890010802410002400012410812415812410055810001400011415811410090400011402560411560410c15810000c00c1001000040001080001580004041084041584041001100 22 3)) (.L 28 0xe14014f38100f3803ca38100a38028838100e20021838100f14000e6001583c138f60100e20038520100f6003ca6013d060120c60140c60100c60000a600018400008140308601288601408601158201018200 5 14)), by decide +kernel⟩

lemma c1_1m4_1_0_1 : Ce 9 16 1 6 281442025240097 Gc1_1m4_1 0 4 :=
  ⟨31, 0x714571986285721862547148611721107217611762106120613371962103760062836258714462556103714721007190720861076104721461037213610, 0, 0x43081040, 0x0, (.X 231 0x6d42411c42012540414013410013410832c14032c12832c13832c16d02411483811083816171c155230124c48120c4810095002535015474812121c10151c05561c15575810402414c30414030412504c12443012043011843011cc1010093802ce40134e4012503814422810c22816422812422814d40c14140c13940c10835012c63813463813125812c42810834415034414c00812400815000810404014d00015100014146c11081810c144150144139318161318144d2c13cd2c12041411c51015d56015921411d214138824118824100714000348000248000148000c4800104800094800164800154800125000120000122000121c001214000c10000710000510000c18000b18000634000c58001648000228000a10000200001900000a0000181c00131800115800111c00175800034c00024c00014c001340001338001350001300000008200028201000001048001250000e2000136000156000171c001318000818000814000a1000091000081000110c00030800115c001104000304001704000330000130001e4c00034c00024c00014c00112c00032c000340000240000140000c40001340000b4000113c00013c000b3c000b6c00106c000264000228001928000224000c24001024000f24000a24001158001758000c58001154001d54001754000c54001654000338001338000b38001038001c48000c48001150000350000250000150001350000b50001050001b0c301b04301b50001a50000e50000200000100000c00001300001000001900000a00000900001400000c20000920000e20001760001360001560000e6000111c00171c000c1c00161c00151c00121c00141c00081c001318000b18000918000e18000818000c14001214000814000714001134000134000b34001034000f34000e34000634000c10000b10000a100009100008100007100006100005100 24 12 31 (.L 62 0x1818018e60100e60060538100e14000e10014c38110c38100e10038610100c38001818000610038630160c18110c18160730100c1801d830119830100c6000181c00181403166011d660115660101660060458101610010c58100c5803055816055811055810161001115810115805854411054414551416151410161404471415871415471411525410154800111400071404855414551411d514101514014c54100c54001660001810055830158c60114c60110c60100c600 6 24) (.X 16 0x131c00071804d81c11981c100c4c04d83010134800121804d84811984813126010126000181c048c6011cc60100c600 18 9 1 (.L 21 0xe18039218118848101218019348101220021848100860048e60120e60100e60038960148960100960001348000e4806122414c9481389481209481009480 6 14) (.X 46 0x112404572410172402485c14d04814d030100c40040e30100c3803123814d448141448139448100c4c001048000e4800125003124c14134813934815134814875010141c03074c15131c10131c04c61c101348000e4804c64813864811d21810121804871810172000071805c72011881c10081c01d62010162005922011d2201209481189481009480 0 1 6 (.X 31 0x2c328100a2402512810112802824412504410104410032800110800025002820c14430812c30815030810030800900c14434014144412544410115000034002504415104410d1401011400441401001400400041240041441001001000 11 2 22 (.L 3 0xb5005022c10022c0 20 11) (.L 54 0x900024f0012413c10013c10013c03c004100f2403d02410103c03cd40101034041134100f0003404413d100134b40100100000034000900001b24100b40000b50001b2400093804092c15092c140b2416cb24138b24150b24100b24001100000f00001b0000003402402c144b0013cb0016cb00134b00100b0000192c100b6406422c10022c000b24000b00008a2c164a2c124a2c100a2c100b2802822c10022c0 0 9)) (.L 41 0x34c00c24c10024c00924c10030800034c00024800920c14d20c10834810034800c04814c04810cc4c10033000c03014c030100c0000120000804c13130014930010130000814c13014c14814c10014c10014c04d20410c14810013000014803100414900410020400014000030000800414000410c1001001000 19 3)))), by decide +kernel⟩

lemma c1_1m4_1_0_2 : Ce 9 8 1 6 281442025240097 Gc1_1m4_1 0 5 :=
  ⟨30, 0x72106138628761137195719471972113721861176218625871906123610072057148714062862103714071972104628572056285721561047214610, 0, 0x43081040, 0x0, (.X 259 0x70d1c120d1c120c34138d3011cd30130d24150f0814cf08138f08140f08131768108b1c11924c10835c148a24140a24119448149050154360131868165a48100b24024a2c108a2c165a50121a5013195c16030412c30412830414030414c01810401812c01814801815401814001814ca00160a0012ca00148a00140a00108f24134c70128c70100c70108c70161c30101c6000182807136012936010136014136015c34c10834c12d30c12930c14130c13166412c72416550415c154100154150a3c14ca3c138a3c140a3c104f2813085816962010403c104034128034114d0013c73813473812873810873811841415103812903811ce4011823412823411965413902c134200101370001c34001c30001c00001c08001c1c001c74000e30000c64000d30000d20000c58001d58000e40000b40000a4000004000124000024000015400195400010c00035c000354001428001420001a48000d00001408000d08000008000f00000f08000f40000a24000a00000a0800162000165400134000144000014000034000124000101c00143c00133c000f3800130400137000141800131800030430035430130c00010c001468000e34000634001c30001a30000d30001464000164001a64000c64001360000160000360001a60000c6000142c00132c000e2c00012c00062c00032c001428001328000f00200f08200f28000e28000128001c28000628000328000d28000c28000b28000614000d1400135c00015c00035c001a5c000c5c00195c000658001a58000c58001958001d58000f24000d24000c24000a24001a20000d20000c20001d20001620001300000f00000100000600000d00000c00000b00000a00001c6c001448001348000e48000648001a48000a48000048001408001308000f08000e08000608000308000d08000c08000b08000a08000508000908000008000154000354001954001854001754001654001440001340000f40000e40000140000640000340000b40000a40000040001240000240001140000f1c000e1c000d1c000c1c000b1c000a1c00091c00081c00021c0006100005100 12 20 28 (.X 11 0xe20039420100e70001c40039470141470101470001420070c50120c501014300 16 28 19 (.L 37 0x81c01ce20100e20020c3810081c02141c10141c05101c10141c05021c10021c01cb08100b0802ce08100e30000e08031c38109c38100e7000101c03907011dc40101c40070240101408000e08000240051c08139c08141c08101c08008370109c0c101c0c03907010d070101c400 7 8) (.X 7 0x4ca70140a70101370001c2804d070129070101c400 10 1 8 (.X 49 0x3425c114d28100b0002d300101300000d28000d4c12933410133403424c10130800170803420c14c30815c30810030803400c10800c14d05c100b5c05c12c10c13415c13410185401805416005410030000190000180000005401800410c10016410016010015410010174005c14010013400012c000100000140000a5c034a04160a0412ca04100a04140a0415c1281001280 0 6 7 (.L 46 0x660001840018360140360160a0c16032810032800d728128b0c10032c00d72c10034000d74012d35c12935c14135c10060c00135c000d5c000b5c00174000d71814c65c13465c12c65c12865c14065c10060c00066000065c00c11816011815c11810011804ca18104a1812ca1815ca18140a1810066000062803401816001812c0181280181006000 24 6) (.L 45 0x500000614100614014a18100a14000500028214100214100508014308100314014d0c100628029818100308000360001828060a0c16032810066000033400032800031406031813460c12860c11460c10060c00d71810065c05c11810011800060c00066000551810d51816151815d51815d9181006640006540040181640181540181006000 0 5)) (.L 48 0x40000140100140041c04100170000040004070141c00101c00000370140370101c0c00d07010034000424017024010c240100240000270141c08101c0807130810130804c30810030800800c10804c17130014c10810c108170a0c108a0c10010800130000030000800414c10010c100108f04100f0400010000032803ca04170a04100a04108a0410c1281001280 16 0))) (.L 64 0xe48039948101948064c48149430100e64000e48030e50165438149438101438038b5010142c05072c14893014902412424010094000141c02474010874015101c10101c040c1c100b1c024b3011cb30124c2c11cc2c10090800021c024b0811cb08100b0800024002ce08140e08100e64000e08000c2c064c38108c3812ce30140e30100e30000c4001cc50139430141430101430051230124c48100c48049a3010141c001a30000c64000c4001cc501694301654301494301414301014300 18 14)), by decide +kernel⟩

lemma c1_1m4_1_0_0 : Ce 10 40 1 7 281446588647201 Gc1_1m4_1 0 5 :=
  ⟨50, 0x48140814481968193819372582100820972858140713381487210712671037100728321098149725971138210710682137288711081947287210572542105819521067115728571182118710672847113711971068207211082187205821571048214710, 0, 0x43081040, 0x0, (.X 599 0x3cbb0158bb0152c2c102c2c0b0c2c1b958c10406417006416f13017efb816ebc419593c17d26018e5b816d234110e40195c14190370184370154370102e5408deb8155eb819408c17808c16008c19250c18650c15650c16d89418e560102c2c03dcb012dcb0159cb01443bc191a04185a04155a0411416817ef48104058170058110c8c1b088c11888c102320156320100d80095c3410dc34181c34169c3413cd7012cd70164d70158d7013c710132684122684102684086b9819e6ac15e6ac10408817008813587418dd60101d601ac89c11672019550017950017550016150010405417005412028819620815023c10c23c16823c110a3819562c102e7803de9412de9416de94165e94159e941065781ba57817257819e89815e898101094096e4016179c19a75c1ae75c12275c19595817995816ee48135878115878102b6c0ae16c15df2018da94109a9419256818656817a56816256815656819626417a26412c35010835017edbc19cca015cca017eba811092818c36812c368108368196d3410ed3416ad3417cdb4135c04115c041bc17010017018e19012e19010219016619010a1901aa48415df301acc7c10e32c19558819158817958810c28c132308122308198c201acc201798b81758b816d8b817cd1813dd7812dd7816dd78165d78159d781b8d14160d14105cb4195cb410dcb4169cb414430417a4741aa47413cb1c17d734160d5c1be77c1ba77c13677c1b677c14a77c11a77c16277c11677c1a677c131f9c17d71418d58419958412d584101584165584109584159584101f1400149c00239c00269c00019c000f9c002c9c00289c002f9c00259c002e9c002b9c00229c00039c000c9c001f9c001c9c00274800270000276800272000276400276000271400275c002758002754000d7c000d9c000d14000d5c002d80002d7c002d9c002d14002d5c002ca8001fa800272000085c00010c002c0c002f0c000170000d70002d70000370001c14000168000368001c68000b74001d00001d64001d58002374000f74001d5400239000019000259000248800248400240c0024a8002b84002478002470002400002468002408002454000c7c000c20000c08000c5c00257000259c001a04301a0c301a7030256800247400246c001d6c000020000808000c18001f18002718000818000614001e60001d60001b600024a8002ba8000b54001d54001b5400275400005400085400195400185400025400165400091000081000061000051000144c00140400130400233c0014b00010380026a0000fa00014bc0013bc0001bc001494002394000194000f94002c940010b8002fb80025b80023900001900025900026ac0031ac002388000f88002588002488002384000184002584002484002b84000134000f34002c34002534002e340001b4002fb40025b4000db400140c00010c002c0c002f0c00250c00240c00210c000d0c002d0c002330002630003130002c30002830002b30002380002180002d800024c000232c000f2c00252c00242c00212c000d2c000c2c00237c00017c002f7c00257c002e7c002b7c000d7c002d7c000c7c00207c002378000178000f78002578002478002278002178000b78002374000f74002e74002474000d74000b74001e74000e28000170002c70002f70002570002470002170000d70002d70000370002070001f70001e7000256c002e6c00246c00216c000d6c001e6c001d6c00149c000f9c002c9c001f9c001448002f48002e48000d48001f48001b48002c24000a24002300000100000f00002800002500002400002200002100001f00001e00001d00000168002568002468002168000d68002d68000368001f68001e68001c68002320002620002c20002b20002220000c20001f20002720000020000f1c000b1c002364000f64002564002464002264002164000d64001e64001d64002764000064002c18002e18000d18000c18000b18001f18002718000918000818002360002560002e60000d60001f60001e60001d60001b60001260000060001a60002308000f08002508002408002208002108000308000c08000008000808000114000f14002514002e14000d14002d14000b14001f14001c14001a1400061400181400235c00265c00015c00285c00255c002b5c00225c000d5c002d5c000c5c00205c001f5c00275c00005c001a5c00085c00185c00055c002ca80024a8002ba80021a8000da4001fa40027a40008a40005a4002358000f58002858002558002258002158000d58000b58001e58001d58002758000058001958000258001758002354002654000154000f5400255400245400228c202200202208202254002154000354002054000b54001f54001e54001d54001c54001b54000054001a54000854001954001854000254001754001654001444001344000144000344001244001010000f10000e10000d10000c10000b10000a100009100008100007100006100005100 15 20 19 (.L 46 0x145805125810125805914810124400164404af4415af44102f440bd3441013bc0bd44c14544c10144c05164c101358002f5800164404c1581bc158144158100158059404101404004050105400101258058b4810140000145800285015a850100b4804942c158fbc1014a000142c001400001458000fbc0a0f5012cf50100f50158f501bd43c10143c0 22 20) (.X 14 0x52c58102c580b145813cb50158b50152c3c158fb010142c001458000fb002cf50158f501b143c10143c0 22 28 10 (.L 53 0x2508095408102508096c0810a3b0101494094350102c940943b010149c00cf5019cf50108f50102c9c052c3c18cfb010cfb019cfb018c3b013c3b01083b0101408002c080516081b16081023b00b168c100f0c002c0c00030800235800025803d60c1b160c10960c18c35810835810035800ef5810149c002c9c05169c1b169c102f580bc158100158000358002758005c581bdc5810dc5819dc58101c580 2 37) (.X 43 0x2cf9419432c12d69412cf68100f94000f6809433c16833c100f0c00032c03d60c12d60c195c2c10dc2c169c2c102564001a6409416417016416816410013c00012c000164002558000358001a5803d60412d60416560419415810c158168158100f70000b7000015803d67012d670165670105c58195c5810dc58169c58101c580 5 31 20 (.L 140 0x211408411410018400011408400411400410210000001400570018570011570018550010005c05ed00156d00101604106d58102d00002d580001b41581b41541b4114d0415cd041001340001b40001000355041b550410150411550415d504159504100154005654102d54001654035c541b5c54115c54159c54101c54001754070d5415cd5410215c000d5405cd84156134102134085b34100d6c03456c102114001b1400055408641416e414156414115c9018653416e534156534102470002534070d9019643418643416e434156434102434002414035f90171f90115f9010247c092a7c101fa807cda8100da8091d3416dd341a9d3410247c091d7c1a9d7c17c574191d1416dd14100d74001d14035f74115f7417581416d814101f7407587c101f6000181407e960116960101f74075e7c1560b41b5780102d8000205c0b4d8015cd80100d80081f341aac341018a4060da4102c34000da4000d540b08341a48341548341345a417c5a4100d2003572010085c0005a403452015c5201a4814101f7800081403457c17857c17057c16057c101f14121f141a5f14155f14101f140 5 33) (.X 37 0x8643016e430102430031f9018642010242002279010245c00215c092a5c186a5c10249c001d9c092a9c176a9c10247c00217c001f74092a7c186a7c176a7c15dfa8101fa80027a807d7a819d7a81aab9c1017a80aab5c102b9c002b5c09c5ac15c5ac102b140adf14131f14101f140 39 1 12 (.L 17 0x1954054164100154064004154004164100100100006700105c64101c6407276410276410270000276400019c16419c10019c0 21 25) (.X 10 0x15f94115f6819417c16817c17e70411670419419c10c19c16819c10019c0 5 35 11 (.L 435 0x211408411410011401400410001400570011570010005c05c10010018408560410160410625c15cd8815d688102258002158004d58188d58184d5815cd58100d5808813415813418555815ad54102d58016d0415ed041581b41541b41001880001340001b40001000895041355041b550410150411550415d504159504100154085558105654101654035c54115c54159c54101a5c159a5c16a25c105934100d64036d6410223400225c002d64036d8815ed881662b4189ab4165ab4159ab4155ab41b4b541022b4001c540895b412ed54172d54102d2c08a5b412e5b41665b415a5b41565b41025b4002d68002d540961b416a1b41561b41021b40b6084104b54189a34165a34159a341063841021b408dc84135c841b5c84115c84159c84156170102180002170000d54080d84170d84156134102134085b34185e34155e3415e754185a14101a14155a1416d834186470156470155a9c135a60135a78101e68001a6007a368162368102268000d68002768000068001a14001a5c071a9018e46818a46818646813646819e46810246816646811646815e468156468102468068b9019642c10237808df78101f7807a57c12c59417c59418cd7817a43410242c00251402c59019641418641418dc90135c9012dc90115c90186470102268000b6808866812c66810230400236800468c16868c18ee1812ee18100118002e18002218001a1808e5181065181ba51818a51816a51810006806840010091800239400102430109400258800252c002524002518002e10000010001a1008c49414049418849412c4941244941184941ba51018a51010251016a51010251002cd94118d94114d94110d9417a534102470002534000d7802cd90170d9019643418643417a434102434035790100d6c03456c101b14000b5400175409551416d51413455412c55417055415c554102114015f8418647c17a47c10217c09157c18557c17957c101f5400055409159c17e75411675415e75410238408648c17a48c13639017e39017239019e39011639015e39018e79417e79419259c10239000241400245c00259c00275408e79011679015e79019649c15649c10247c001f78091d7c179d7c10249c07e774191d9c101d9c09df7415637017587c18a35c10235c15a35c15635c1560b4102d800b4d8018821818a318100d8008a33418233416633415a334156334101f74076e7c1b852c13452c1b452c17589c102e2c002e7c02e3b817e3b811a3b81123b8102e140b981416d81416d8341023b8001f600b988c13636017e36019e36011636010236006058c102510001a10094f10168f10100f1001840813c210188210100210100210018c08110c08102760060c9c100c0800833010181406041418a31010231010a31010231000221000001000181000021008cd101b8d10188d10100d10160d10108d1015639c100118018c04100130000330004b3010cb30105c3010dc30100d10000c70010c34170d30102434002234002134000d00000d08000d54090834188834184834100834108834154834110834100d20035720100d30000c6003573016173010085c03452015c52011842c13cb10100f10000b10000c2c000c9c000c5c002414002114001b1400081400051003453012c53017053019c53015c530190c14184c1416cc14120c14110c14100c14000510002314035f8c119f8c115f8c15637c10230400237c00237000239c00231800235c000c14000b1400458c19458c1b858c13458c17c58c17058c19c58c16858c11858c16058c15c58c13231412e3141023141563141023140 5 33) (.X 43 0x9159c17959c19259c17a59c15659c10259c001e9c00275409649c17a49c15649c19d77819d79418655c17a55c15a55c15655c10255c001e5c09645c18645c17a45c15645c15df8418557c19df5415df5410217c001f5408647c15647c10247c00249c00245c07c59019c59015c5901024140923141863141023141563141023140 21 15 0 (.L 85 0xd14016134102114034184114184100184004084114084184034184d0010210008570013570011570010001401410010170410625c15cd8818813410225c05cd8810623413568815d688102258088d58100188000114000d0000005c08800411400413410015c10010010000175800160415c158102234014d0415cd04158d04188134100134158134100134002234005534189534185534100154005654135654101654035c54159c54100d58084334158334154334102134000d0c001c5408553410d534170d5413578410215c000d5408555c13575410175408551413455417055415c554100354000554004f54134f5410cf54170f54114f54100f540 5 13) (.X 54 0x9e50010030800800c10a20c10227819229c17a29c10229c00229010a29019e488102488089c9019dc90109c90102278089c7819dc78191c00179c00102470001e7009277017a770101c9c09d57010220c001c0800dc8810a27010010800250000030000800419410010c10010220c00227000cf88170f88100100000300001c0000560010d600171600101558101c5400165408953c17153c170f54158f54100f540 39 1 25 (.L 3 0x270000019c10019c0 0 39) (.L 24 0x240800839010240c09270c10039c09009c10c09c10270000809019e40010240009c190100190108190101e9c101e0009c17810017810019000017809270417a70410c19c10019c0 2 36)))))))), by decide +kernel⟩

lemma c1_1m4_1_f0 : Ce 8 8 1 5 281437461832993 Gc1_1m4_1 1 0 :=
  ⟨31, 0x614062005103614751165100621621046147510761435104510752505137528052805125210362135254525361906194210351165116211462165214619, 1, 0x424812d3, 0x4300, (.X 268 0x1d65c14165c150810168c48134c48144c48104c4815d540129948115948128e30100c1815506015d954101c5c055738170e5c138b28134b28130b28134c4c104c4c100c4c16533015533010110004440015d01c15901c15501c11074010074012814413822c13422c13022c134c6c100c0004c10013410013010014410014032015032011c46811892810092815177416524c15524c128d38174d3813810813410813010814410811d46415d95014d25813125811031c10031c14070c15070c174d68144d6815944012105016105011105010d05011036010084000184000074000104800101000100c00100800103000102c001000000768001a48001a30000754001540001c34000e34001a34000d08000d30000d44000d04000d2c00191c001954001950000758001654001650001640001540001050001004001850001d34001d50001948001648001548000648001048001348000850001d5c000e5c00174000184000181000180c000e34001334000634001d3400123400191400151400070c00040c000350000300001348201330001030001a30001230000d3000082c00032c00022c00012c000100000a24000a6400191c00181c000a38001c38001d3800195c001b5c00075c001d5c000e5c00194c001b4c001958000758001758001358000a54001954000754001754001354001654000a18000918001918001318001840000740001c68000e68001948000748001348001648001548000648001a48000a34001c34001e34001d34000e34001334000634001a34001234000a14001914001514001c10000810001810000710001a1000080c00180c00070c00040c000e08000608000d08000a30001930001b30000e30001330001630001530000630001a30001230000d30000230000a44001a44001244000d44000444000244000c44000850001950001850000750001750001650001550001050000450000350000c50000a04000704000e04001304000604001004001204000d0400022c300204000c0400110400103c000a2c00082c000e2c000d2c00052c00032c00022c000c2c00012c000a000009000008000007000006000005000004000003000002000001000 20 4 23 (.X 72 0x1900000464155044134140130140144140155004134c40144c40104c40101030001044001004030d40144d40104d40140704100704004d1c141430101934000734001534001034000c5006543411d434155434141434130d50100d50035d50101d5005077410077407571c10075c01d85c100774000734075a1c135a1c10185c06105c11d05c10174005dc40100d50035a50101c40001034001044071a40135a40145a4015106810076800106801d468141468141470170440168440101910001010001c50001a500654101414101704501684501004500 1 22 19 (.L 35 0x133404cb34100d2c03502c10102c040c2c100c2c03132c12c23410132c000000530d40134240149008101008008d40100d0804123410923412d23410123403124013504810104800120800122c04014810814812c14812c14c10130400120404d6041496041016040 13 19) (.X 48 0x18248118264100264134c54104c54101534001530035154131154101908008164101208008148165204155204155244101544001244055644149644100c64101900004d64100d64144d48165234155234101234065634155634149634134c58144c58104c581656301556301016340016300016440015040012040341581301581441581656041556041496041016040 5 13 30 (.X 21 0x4db2814db14134114108014100a6c000a44000a0006cd28144d28100d28100a34000d2c001b1400050400050002853412c53416cd14104d14100d14100d140 6 25 2 (.L 13 0xd14015334101334001314034b4c114b4c10132c0000005012080086481006480499181019180 5 13) (.L 43 0xa1402931410131404c21414c50814cc08100508000230015908131908130d08131108100d08000244034008144008101914000200014064109900100a4c04c028144a00100a0000130002860016460014c600101300000d00000634134118101908000a180006340006040006000086641299181359181059181019181019180 5 10)) (.L 67 0x120800000040120804850810132c008b1414c52c10121400050800052c048d14108d1412cd1412cd4c14933410131400132c01554c12d54c10135404cd54101334000d1404ca34154a34148a34114a3412ca3412964c15564c10135804c15810130404ca04158a04100a34000a0404d52813552810552812ca54100a4c000a58000a54000a4804cc28158c28154c28148c28100a58028558100a3004cc14158c14154c14148c1412853014951410131400151400053004cd14158d14154d14148d14130d14100d140 2 18))) (.L 57 0xe68039d68101d68069474101d50075a5015196816876416521c11da48101968000e68001a48065568139568149568100768001a5006586811d86815186810186800185006556016956015156010185406551c14951c16075410156806915416846014405415500010100004150010084010084004152010085410085400075400154400150000181002045411c454168454144454100454161510101510001a500554101684501004500 26 14)), by decide +kernel⟩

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
  exact gf e [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] (j + 2) c1_1m4_1_f0 H1 rfl
def Gc1_1_1m4 : List ℕ := [167172257141265]

lemma c1_1_1m4_0_3 : Ce 8 0 1 4 280886363837473 Gc1_1_1m4 0 7 :=
  ⟨22, 0x514041204280520521074114210352105193519341054105411641164103514542162107514742565146425, 0, 0x3c308f040, 0x0, (.X 108 0x4020134840100b1401472c13492010081002071011471010071011c22010c220100e2c008f2c138f2c114f2c124c34120c3410021c01c008100e3c03cc38120914100f3003c53010021c00831c10c24014140810071400011401c01410401410070000c11c10011c10853813c538130e1410070c00061000072800062c000b28000d3000140800103400072c000710000f2c000e30000900000b2800051000144000140800100800145400023800144800070400020c000e0c000d0c00070c00010c00133c00023c000e3c00033c001244000644000d2400102000022000084020092000022c00072c00062c00032c000f2c000214000e14000d14000114000314000f14000914000814000b14000e30000d30000930000830000530000728000128000b280002000001000009000008000005000007100006100001100005100000100 5 8 3 (.L 17 0x91002481012011010091000401012401010001001070010070000081c10072000012000081001c5201045201105201008140 4 9) (.L 31 0xe2c03822c10023800022c03830812c30810032c00850c12c50c100e0c008f0c138f0c114f0c10033c00031403c20c11420c10020c00900c10cd4010103403434010100c04080c14083410cd20100d2000032003452010c5201008140 11 14)), by decide +kernel⟩

lemma c1_1_1m4_0_1 : Ce 9 128 1 4 280955083314209 Gc1_1_1m4 0 7 :=
  ⟨22, 0x428051405203514521054210412841154106411341042106410351935210519541152117514742565146425, 0, 0x3c308f040, 0x0, (.X 122 0xf2403c224130224100224008024100a1c028b1c100b1c01c02c108318100b0000092c100f2402423c10c23c10002400012412423010c23012410c10002000052010481410c814130e3c10022400832412901c10101c10901c104030100a2c108a2c10442010c42010102010902014072013041810461010c61012053011053010012000080c00011000061000040c00090c00081c000710000230000934000f00000f08000f30000b2400084000101c000f38000c38000c38200c14000b34000510000f4c000b28000a54000f00000100000b00000a00000f50000f08000b08000a08000008000124000b24000120000030000230000830000a40000040000240000840001344001244000a1c00001c00021c00081c00101c000f38000c38000118000b18000718000114000014000814000c14000134000b34000934000110000810000c1000071000061000051000010c000b0c000a0c00020c00090c00080c00070c00060c00050c00040c0 3 8 18 (.X 16 0xc630100c18000c0c01813010c13010013003050410011403052410491410091400431412431413080c11480c10080c0 12 2 7 (.L 28 0x71801c21810021c01cb08118b08100b0800832c11832c100b0c02c00c10800c10021800000c01830810020c10020c008f0c10cf00100024000c24100f0c000930000c3c10cc3c124f30100f3003c2301002300 6 7) (.L 32 0x70c00c21c10021c01cb0810cb08100b0800832c12c01c10801c100b0c02c00c10800c10000c00002400001c02430011c30012c00c10070c000a0c108a0c11ca0c100a0c00000c02820c10020c10000c00cc0010020c00cc081002301002300 3 7)) (.L 12 0xc000c0c100c0c00c83010083003022010022000000c00832010080c10880c10080c0 3 0)), by decide +kernel⟩

lemma c1_1_1m4_0_2 : Ce 9 64 1 4 280955083314209 Gc1_1_1m4 0 8 :=
  ⟨29, 0x5145210052004285211352135144210041264103410541054216425741174107519654085408411051935197540641154118514842575147425, 0, 0x3c308f040, 0x0, (.X 128 0x155c05525c12c60010c26410832010060000011810c81010c23812833412582010174805505c10905c14905c10104804164812ce00118e0010403810164004155812830412476012441c12071010c710100e2410c224109424101424159254141548109548100d0c00133420134400092000164800124400081c00070c000b3800023800063800140800140000142400093800181c001468001b6800154800075c00052420053820051000147000166c001654001540000b28001824001424001820001468001b6800156400106400140800150800100800090800190800181c00091c00081c000b18000a18000d18000b0c00150c00100c000a0c00080c00020c00070c000d0c00060c00185c00155c00105c00025c00075c00035c001648001548001048000248000348001400000b0000090000060000134400124400103c000c38000b38000a38000938000238000638000038000a04000d04000604000304000004000c10000b10000a100009100008100007100006100003100005100 3 21 1 (.X 43 0x1032c12c62812831811031813062c10c62c100b1800062c30060c030e1810ce1810063801813812c00c11800c100d18018a34100a34034128100a04030e28104e28100300000a38000e04000e0c12833810433810030000033800090c13890c10090c00c82410092002422010080802030812420c13820c10020c00950c10150c0 13 12 8 (.L 9 0xb1002cc10100c2c000c1002c630110630100c18018d30100c340 4 11) (.L 9 0xb10010c2c100c2c000c1002ca30110a30100c28028d30100c340 4 11)) (.L 20 0x174805c24810024804830810034800900c14900c10025c00100c05c30814020c14190c10190c00020c00035c04150c16550c10950c15d50c10150c0 18 23)), by decide +kernel⟩

lemma c1_1_1m4_0_0 : Ce 10 320 1 4 281023802790945 Gc1_1_1m4 0 8 :=
  ⟨33, 0x51494116425052064105410651452103514942894100413051975193519841105215211042854116411341054217411352104124210951474108514842575147425, 0, 0x3c308f040, 0x0, (.X 188 0x5154c100b2002c120100b2802c128100120000b0002000412c10010012800402810135404c35410c21c14c31411031410494c10c94c100b2000081802d22011922014d86811df44104f3412862c14862c10862c10062c14d25012525014525010402410c24410c22414d960100b4800121802ca48118a48124f20148828124a20118a20108a20100a2014d23c12523c14cd48124d48144d4810523414cf50124f50144f5010543c101454000354000a1c00071800070800070000165400031000051000154000144800014800090800094400117c00077c001c58201c10201c6c001a60000a1c00103c000848000d44000c24200c44200c7c200d3000111c00070800070000077c000b6c000b6000077400143c00013c00083c00123c000d3c001404000b04000b28000128000a24001324001420000120000a20000920001448000148000a4800134800094800084800146800016800013400133400093400123400140c000b0c00010c000a0c00080c001a0c001364001a70000944001244000d44000a1c00201c00117c00077c000b18000a18000818000318000718001414000114001a14000314000a78001974000774000b6c001a6c001c6c000b60001360001a60001960001454001754000354001654000b08000a0800090800080800030800110800070800060800144000154000143c00013c00133c00093c00083c00123c000d3c00113c00103c000638000d30000b00000100000a000009000008000007000006000002000001100003100005100 5 19 36 (.X 15 0x5a4c10014c00136800434c16834c10544c16944c10d44c10144c00130c05054c10454c16854c10c54c1013140 8 9 2 (.L 17 0x13403530410133400494c13494c12414c104f4c10133c034f0414c13c10013c00493c10012400093c00482413c8241009200 13 1) (.X 12 0xd44410144405034410034404490c14495010d42410142400090c05082410c8241009200 7 3 36 (.L 3 0x111c04431c10031c0 7 17) (.L 38 0x308008b0c100b0c02ca0c12c22810ca0810812812800412c00c12800c10430010c800100800000b0800022012c80810480810c808100a0c00030000010800080802820c10020c10430812030810080c02860c12060c10860c10060c10031800030802870c11870c10870c10070c10031c0 2 3))) (.L 10 0x11000531010131001034c10014c00130c00454c10c54c11054c1013140 4 1)), by decide +kernel⟩

lemma c1_1_1m4_f0 : Ce 8 64 1 4 280886363837473 Gc1_1_1m4 1 0 :=
  ⟨26, 0x5217519541164117425042504287411041264250413751435195211542135217410641005195410421005205210341065143514, 1, 0x3ce54f050, 0x7600, (.X 222 0xc14030a14100a1401422811c10c10c13c131748100a08048b28114b28108b28138730104730110004100b0802c00812ca30100b0004450012c50012904415c73c13073c10cf1c15d244148d1c13c73413873410473410021414c50814850814450812c50814050810c50814164812905412d548141548149154134e04130e04124e0412905c100d14044b34114b34148d2c130d2c12ca34148d28134f38130f3814d110149110100d4003cd5c11cd5c14973414173413c00c11c00c10400c11831010031014440c134b40128b4010193c00173c000f1c000f38000f34000f30000f28000f14000f08000f24000404000824200620000604000f00000700000100001214001208001344001114001110000624000608001108000200000f38000f2c000748001648001748001740000d30000c2c00112c001128001154001140001244000d04000c28000c04000f24000f14001214000508000500000f0c000f08000f04000f0000060000193c00191c00171c000f1c000f38000738001648201758001734000734000e34001748001648000d48001930001730000730000e30000d3000123000174400134400184400124400172c000f2c00072c000d2c00122c000c2c00112c001728000728000d28001228000c28001128000b28000f24000624000e24001354001254001154000b54000a54000620001740001640001240001140000b40000a40001540001314000e14001214001114000b14000a14001514001014000f5000131000061000111000130c00070c00060c00110c00050c00040c001308000708000608001208001108000b08001008000508000308000f04000704000604000e04000d04000c04000b04000a040009040008040005040003040002040007000006000005000004000003000002000001000 3 19 15 (.X 15 0x1c144138144100f4404443c13814810120400110403c11014840414440410040401130410130400434c10130c0 21 15 22 (.L 88 0x204008b04100b0400020402d004109004101008008a40104a40105528100a4005412814012812cc0413110412d104129104100c04000a0400150400100403050414450412c504128504154504140504101104000504044d04114d04100d04035004155004101004000000500e54055238134e14130e14100e14015138100e4403874411522c10922c12ca44115128100a54045228155228115228109228115130134c44145230100e4800123000122c00122804521c13874813074812c74812874810074804911c11512c11513411d74413574413174412d744129744101744000744000d44000c4400112805cf4411cf44134f44130f44128f44100f4404553c138f54100f540 1 2) (.L 44 0xa14014f28100f2802913c11513c10112803c244128244100f1400110801513c108f44100f4403c74410874410074404521c100708008b1c10074804951c14551c14901c14501c11cf5410074001cf40100f0800072c044b3c154b3c140b3c114b3c108b3c11cf2c100f2c000f4000075404553c12d53c14153c11553c11cf54100f540 5 10)) (.L 66 0x74801ce48100e48048438148e10100e10038910100910024f10100f1001133c10133c04c33c100f0c03d90c10190c06470c10070c00d11c100e48049538100e5400000045533810074401c14410030800810c10130803c14c13814c10814c10d30410130403c11013811012411014c40414440410040404110411110412461010461010061000110401111810464410064401824411801010401010110800040001804410804410404411110010110001834410834410434410034410110c04530c10130c0 18 7)), by decide +kernel⟩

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
  ⟨14, 0x42110419431053104311532503126325321003286414631154145311, 0, 0x143085040, 0x0, (.L 43 0x30000c60010030000c80010080c00c92010060c00c21810090c024a0c10092802802410012810010000030412810c10030000c200100600000008000a0c000920000008200900000b2800012c00052c000934000920000d30000128000b2800010c00090c000a0c0009000008000006000007080006080003080000080005100 0 3), by decide +kernel⟩

lemma c1_0_1m4_0_1 : Ce 8 64 1 3 280882270192417 Gc1_0_1m4 0 6 :=
  ⟨14, 0x63254210321003285210532543114321421104196414631154145311, 0, 0x143085040, 0x0, (.L 44 0x91c01c82410081c00082400091c02002411c024100124100900000d24104d24100d24024234100908000324108324100d0400403410000402410c10030410030000c200100718000324000d24000824000d00000800000308000d08000008000930000b3000081c00000820001c00051c000b280003040009040008180007180005100 7 9), by decide +kernel⟩

lemma c1_0_1m4_0_2 : Ce 8 32 1 3 280882270192417 Gc1_0_1m4 0 7 :=
  ⟨16, 0x7325531064194310531104194211321003285414431163107414731164146311, 0, 0x143085040, 0x0, (.X 47 0x51001411010050400401411803410c03410403410000c00cf00134c18100630100f0c00c23c10060001011810011810000400030410000c00c200100430000d14000f08000610000f00000d0000050000020000060c00020c00040c000e10200e30000630000830000d30000430000b08200b0020052c000524000a2400081c0006040005040004040003040 0 13 13 (.L 13 0x40c010d0c100d10000d0c01013410c134100d04010534104534100d1401403410c034100d000 3 4) (.L 17 0x404004d10100d10010334100d0c000d0401063410c634104634110c34100634000d30018034130034104034100d0c000d000 1 4)), by decide +kernel⟩

lemma c1_0_1m4_0_0 : Ce 9 160 1 3 280950989669153 Gc1_0_1m4 0 7 :=
  ⟨12, 0x732564195311431142110419632854147414731164146311, 0, 0x143085040, 0x0, (.X 43 0x52002011410401411001410001401430010000c028b0c100b0c104028110028100010000110114110100120004020100b0c00c22c10010000030410000c00c20010002000022c000a2c000200000a00000b00000114000a2000012000090820090020092000072000002000011000051000071800020c00010c00050c00040c0 0 10 12 (.L 13 0x50c014a0c100a14000a0c01412810c128100a04004828114828100a2002002810c028100a000 3 5) (.L 14 0x114004a14100a14014328100a04000a0c00442811442810c428100a10004028110028100a0c000a000 5 1)), by decide +kernel⟩

lemma c1_0_1m4_f0 : Ce 7 32 1 3 280813550715681 Gc1_0_1m4 1 0 :=
  ⟨24, 0x41463280421421143216210521043105310041903136310541464145325631153110420321042100312431104300328, 1, 0x14a2052c7, 0x6500, (.X 147 0x2023411c23412cd08128d08100d08034c08100230009430101430031250138b10110b28101250048e50128b3c110b34100e48049538120304110d38134e0812ce08128e0811902c10030400c00410012c000100005000101548038c48154c48104300101000000540138d30154d3010432012031810031810460c11844010044010501010062c00060c00050c00034c00030000080c00081c00123000060c000d4c000e0800090800022c00022800072020021c000d30000e3000061000042c000428000400000808000e34000534000434000d08000d2c000d28001534000e50001550000250000d4c00024c00144c000d30000f2800102c000f44000e54000f30200f40000e48001124001018001014000f10001148201110000e1000101000061000051000080c00060c00050c00170c001634000e34001534000534000e08000908000808000e5000155000025000094c00054c00034c00024c00144c000e30001230000d30001004000604000404000c04000f2c00112c000e2c00102c00042c000d2c00022c000f28000e28000428000d28000228000c28000b2800091c00081c00021c0006000005000004000003000002000001000 13 4 22 (.L 57 0x54c014d4c100534000d4c01433414c33410033400c834100834034a20120734100d1c000828034b1c100000434b20128b2010082c000b1c02022c11c22c12022810022c00022802cf08128f08100f0800943c100f5003c45010033400c63410082802062810082c028b1812062c10063400062c000628034e1812ce18128e18100e18000450018438150e10100e10039510118428101510000428038d10154d10128d101184341004340 19 5) (.L 46 0x12c02ca04100128004828100828000000400b1c01c92c12d12410112402424410110800092c000b1c044b0812422c11c22c10022c02c108128c04100c04030d04100828028d20100834000d0402063410463410063403421810060800020401800810400810060800020400020001840810440812c408100408100408008d101184341044341004340 11 1)), by decide +kernel⟩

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
def Gc0_1m34_1m4 : List ℕ := [129767388074512, 167133602435585, 200317274870272]

lemma c0_1m34_1m4_0_3 : Ce 8 64 0 4 280883126817808 Gc0_1m34_1m4 0 3 :=
  ⟨10, 0x3509250935103504541164153511341825112418, 0, 0x143085040, 0x0, (.L 39 0x91401472410072400071402431c11431c10070c01c60c10031801800c10030000c80011c20c11820c10020c00c00811820010080000012010032010030002010c10010c10012000032000021c00091400010c00090c00030430050c0001200003200002180007180002000001000006000005100 5 9), by decide +kernel⟩

lemma c0_1m34_1m4_0_1 : Ce 9 136 0 5 280956409701648 Gc0_1m34_1m4 0 3 :=
  ⟨12, 0x461135004500360435152609651175153611351826112518, 0, 0x143085040, 0x0, (.X 49 0x20a2410031c12431c124a00100a24000324000a24200a00024a0c10032811c328100520014a2010052802831410032800c22810030000060c10031810001800011810030800c00810030000010c11810c100318000118000304000314000b0c300b04300b14000528000100000a00000a24000024000a08000008000a2000002000092000031c00051c0003180001180005100 7 3 19 (.L 13 0x1c00081c10001c00081c000a1c120a1c100a1c02851c12051c10051c01431c10031c10031c0 7 0) (.L 14 0x81c02001c10081c020a1c100a1c00001c02891c10091c12091c10091c02831c12431c10001c00031c0 7 8)), by decide +kernel⟩

lemma c0_1m34_1m4_0_2 : Ce 9 132 0 5 280956409701648 Gc0_1m34_1m4 0 4 :=
  ⟨10, 0x3609460975156511461046044611451836113518, 0, 0x143085040, 0x0, (.L 36 0x51801881410081402031410050c01440c10040c01000c10000c00c90010002402410010c51011432010051801431810c21410030801020010c00810000c00010c10051000040000010000080c00010c0001240003240008180003043003180007180005080004080000080 6 5), by decide +kernel⟩

lemma c0_1m34_1m4_0_0 : Ce 10 276 0 6 281029692585488 Gc0_1m34_1m4 0 4 :=
  ⟨12, 0x571146153709560047044600761186154711461837113618, 0, 0x143085040, 0x0, (.X 48 0x1c62012862012060010081800032000062020001802060c10031812831810030000c90012890010071401461c10051801831410002400012410032410031800c21810030800c00810030000010c10030400081c000800000700000008000324000328000928000314000b0c300b04300b14000a140003040000040009040008180007180000180002180005180005100 10 3 21 (.L 13 0x72801c02810072800002801c628100628100a1801c528118528100a140003281143281003280 10 7) (.L 14 0xa1801872810072801c028100028000a1801c8281008281188281008280203281183281000280003280 6 10)), by decide +kernel⟩

lemma c0_1m34_1m4_1_3 : Ce 8 4 0 4 280883126817808 Gc0_1m34_1m4 1 7 :=
  ⟨16, 0x3509340054006400741524004100540164150402250451007504740165046401, 0, 0x83082040, 0x0, (.L 50 0x83002003013010010083002073013031c10000400031c03030010430011c00c10000c000b0c10000c00c200100b0c00c22c12c60813010c100330000d3000062c000e3400002c00000800081c000608000a38200a2400000820080000083c00002c00062c000e34000330000d30000304000d04000c04000008000608000b08000308000624000a2400081c00001c0006100005100 12 8), by decide +kernel⟩

lemma c0_1m34_1m4_1_1 : Ce 9 132 0 4 280951846294544 Gc0_1m34_1m4 1 7 :=
  ⟨16, 0x3509240041000402510025043400540164155400640074157504740165046401, 0, 0x83082040, 0x0, (.L 44 0x81c02051c10081400051c02001411c01411430010011410000c00040c10031000c21010031410000401410c10030410000c00c20010031400061400000800001000081c00062400000820080000083c000008000e24200d3800020c000d30000b30000b2800062400061400031400081c00001c0006040003040005040000100002100 7 8), by decide +kernel⟩

lemma c0_1m34_1m4_1_2 : Ce 9 68 0 4 280951846294544 Gc0_1m34_1m4 1 8 :=
  ⟨11, 0x84157509640174186504540135098504840175047401, 0, 0x83082040, 0x0, (.X 40 0x71401411c10401c11801c10011400401410402411802410001c02400c11c30010030000ca00100a0c00c22810001800011811c11810000400030410030000c200100a00000a0800030800000800002400031c0003040007040000140009140008002008082008140001140003180007180001180005100 9 0 16 (.L 14 0x70400491c10091c01c32410032400090400c62411c6241046241009180040241180241003240000240 1 7) (.L 13 0x91c01c32410032400091c00c12411c12410090401c52410452410091400c0241140241000240 7 9)), by decide +kernel⟩

lemma c0_1m34_1m4_1_0 : Ce 10 324 0 4 281020565771280 Gc0_1m34_1m4 1 8 :=
  ⟨11, 0x74186504841575096401350954018504840175047401, 0, 0x83082040, 0x0, (.X 41 0xa1001012812402810402810011000401012401c10401c100a0002830011c00c10000c00c80010c02010032000c22010090002812410012410010000030410000c00c200100a24000a04000904000a0c00090c00010c00000800030800001c0000200002200001100000100007100006002006082006100005100 7 0 16 (.L 14 0x11c004a1c100a1c02831c10011c00031c02891c10491c10c91c10091c02401c10401c10031c00001c0 7 1) (.L 13 0xa1c02831c100a1c00031c02811c10c11c10011c02841c10441c10071000c01c11001c10001c0 7 10)), by decide +kernel⟩

lemma c0_1m34_1m4_f0 : Ce 8 64 0 4 280883126817808 Gc0_1m34_1m4 2 0 :=
  ⟨26, 0x54006400640121007400510174187504040331007401650435042504510041003400350925093511251164155401240004025411, 1, 0x923c2397, 0x7601, (.X 222 0x40a20100a24100a2002802012040412801410c01413001410401414072013ce4811d13810081002001011401015893412144413d44410d44412031011c310110a08100a0812033c15033c12801811001813001810401813813c10cf0414d824100630000530000c00018130114130100130100c04024a04108a04130a0411c35c140614120614100a30030b28100e04001104038b04134b04144b0412812c10101c04061c10061c104b3012823410145804d41415855013022413490811851c10051c154d3010085000075000055000140c000a44000944000844000744000644000f44000544001444000344001644000244001244001524001534001530001544001854201960001534001924000960000934000958000908000d08000904001004000404000204000100001524000944000e4400164400024400124400112c001100000a24000224200a08000a30000a44000a04000f44000f04000604000504000404000100000738000758000744000f0c00173c20170c00040c000304001544001444000a04000f0400012c001100001924000a24001524001960000960000a4000102000081c000a1800101800081800071800083c000a14001014000814000714000614000850000750000f5000055000075c00193800183800073800154c00184c00144c000a34001534000934000a1000101000061000051000171000080c00070c000f0c00050c00140c00170c00040c000958001058000758000558000d58000a08000908000d08000408000a30001530000930000d30000230000e48001544001444000e44001344001244000a04000904001004000604000f04000504000404000204000a2c000e2c000d2c000c2c00012c000a000009000008000007000006143006000005000004000003000002000001000 1 8 12 (.X 19 0x28044104044155100104a44100a44100a4400110002814410014411c31011010c10030400110400012011c80410c804144804100a200008040 2 6 8 (.X 95 0x54401564410135804d45810145800164405075814475810075801d05810095800055800164400105800105830101004071010101c01c54010101c00101401c84011484010102002014011014010100404070411c61010061004071011871011001c10401c100710000704000700010a1c104a1c100a1c100a1c00081401c528120a14100a14028d1415853414d50012811412841414d530114230100510014210101530054030100534014034100408000230000c00010008130008134200130200100504010108114204100204008d04104a34100a34100a34000d04000200028034104034108d00154930100930001500000d000300241549001349001009000006241146301009180006300005080242181302181146081006080 19 5 12 (.L 15 0x130000084c10084c02104c10104c04074c10074c00134400130004054c12054c11c54c14454c10054c10054c0 0 19) (.L 23 0xa3002933010133003024c101308008d4c10133403494c10094c02564c13564c10135805914c100a4c00133400130800134402854c13454c10854c13054c14454c10054c0 12 10)) (.L 39 0x1104004544100544014a44100504014204144204100204009104100244028644108644104644100644018144100604018904114904144904100904005124128944108944100944044024100900000624100524100a14000914028214124214100a180009180005080282181242181146081006080 1 17)) (.L 46 0xe1003871010071001171c10075c000738000e1001ce5c11d738111738101738000000500f4804913c100f4403c14414543c100f5000110403c15014540410140405050410050401470415070414470411c30411430415030414430410070401c60415083c14483c10083c00060400030403c12011c80411880411480415080410c8041448041008040 4 14)), by decide +kernel⟩

lemma c0_1m34_1m4_2_3 : Ce 9 128 0 5 69850177168656 Gc0_1m34_1m4 2 3 :=
  ⟨26, 0x25182604750065004500760486044609851885000503751565017501610161002611651151004611451885013611350005022500, 2, 0x4108104014614525909310250c, 0x42008701, (.X 129 0x1144c13cd10134f5010484814c20412406410032412c90c15011010060c11c60c10460c100f0400140403ca04150a0410081811c818104818134b3c12410012010011810010c10010800411400410092c000d2c000b0c000f00000f4c000f34000f1c000f2c000f10000f0c000f40001740201758000f4c000f28000f50000f20000f40001654000200000014000f2c000f1c00021c00000820005420001c000804000f1000043000092c00090c00060c000204000904000704000604000404000304001924000a50001654000e34000d10000c10200d3000062430060c300818000804000a04000f00000200000064001758000f4c00024c00004c001828000f50001750001650001350000a50001654001234001434000e34000f20000020001220000e2000021c00001c00131c00081c001218000818000718000f44000f40000f2c00092c000d2c000014000d10000e30000d3000043000090c00070c00060c000b0c000204000004000a040009040008040007040006040005040004040003040 12 20 26 (.L 13 0xe30039430101430000000501438038d5014d410101434001410038c50134c50110c501014300 12 14) (.X 33 0x2cf0410403c12cf0010083c11c83c10483c12073c10473c12cf1c100f00000f20000f1c000b0400013c12013c11c13c12cf0413d31c13d30010004c00131c00014c11c14c10130400444c100f0400443c14cf10100f1003d3101013100000004014300 11 0 30 (.L 13 0x504005214101214000504048614104614100614000004401924064024100024024b0010002c0 1 5) (.L 25 0x204008304100304004f0c100f0c00020c03c00c10800c13c70c10870c10070c00cb1c10072c01c12c10020c00cb0810000c00022c000b0c000b0400cb0010802c10c02c10402c10002c0 1 2))), by decide +kernel⟩

lemma c0_1m34_1m4_2_1 : Ce 10 264 0 6 87515646096912 Gc0_1m34_1m4 2 3 :=
  ⟨27, 0x970487048600561886018615761157095711760026182711371196156100760171015600960127047100961806039600360006022600, 2, 0x410810401525c53d009a202656, 0x52009801, (.X 156 0x6822013c100138100110b58128b5813082c110b20128b2012022413c14015ca3c13c13012ca10158a1016442810040401060410130000154c10135404cb54128b5413cd04138d0413d53413953414d45413d45413945412c804108120104040140008104008120008100b28000f2800043000046800044000042c00042800043800040000042400042000040c00180c20116000025c00022400112400020000170000191000046800042400041800040c00192800103c000f38000230000430000c2c000c5c000008200024200c00000c24000c20000204000f04000e04000d04001124000220000420000920000b54000b04000b20000428000f2800100400123c301238301448000c04000c20000020000120000118001910000230001944000268000468000240000440000c2c001620200b5800025c000c5c000b4c00144c000c3c00143c001928000428000b28001628001728000f28001438000f38001960001160000200000400000c00001000001700000f34000e34000b54001454001654000f54000e54000054000d54001448001348000224000c24001124000204000c04001004000f04000e04000004000d04000220000c20000b20000a2000002000092000012000071800011800041400040c0 0 23 35 (.X 15 0xe04004238100238008038100238000e00009738101738138f5c10173c00173800805c13c05c13805c1017000 16 4 34 (.L 22 0x1954064a54100a54028454100454055610101928001954000458029664155664111958129958101958000000501a200684201004200201101004040050101004400 21 25) (.L 9 0xe000004381004380004000381101001101004040050101004400 0 14)) (.L 59 0xa54029954101928001954029664155664129958101958000000501a20068420100420020110110b04110a20100a20000b0402012812ca04100a04004228120228120910108c28128b30100424000404024c10104c1012c430128430100430000c2c000228000a04010a3012ca30108c28104c28100c28028f30100228028f0810023c000c3c00803c13003c10023c000f0000903c10103c10103c00000454935c12973010174c03005c14c05c1017000 21 10)), by decide +kernel⟩

lemma c0_1m34_1m4_2_2 : Ce 10 260 0 6 87515646096912 Gc0_1m34_1m4 2 4 :=
  ⟨28, 0x3711860176012600961896008600870427047600560006039704271147113618960171015618861557115709610071007611460006023600, 2, 0x410810401472456cc08f2c251a, 0x53009801, (.X 164 0x30d38114d38100d3816c13013413011905013810013410013076c10476c124a38141a2c11c030104030134030168a40164a40118a40100614014818164b0413c12c13c20412c10810473411473410073410081801832013000810400812c00810070001c40010014004040410011012996810431c11431c11031c121918169918100a64000a38000a1800054000103c001008001034001000000a40001940000b4000144000064000164000101000103c001008000540001558201548000a4000011400010c001244000108000224000200000024000a38001b38000c38000e34001b1c000734001a2c00012c000b08001844201808201800201814000508000524000b40001244000108000134000b0000050000100000076c30073830073430070c00010c00060c00040c000a68000868000a64000864001a2c201a64000a38001b38001b1c001904001b04000c04000e04000704001a2c00192c00012c001550000a18001a18001918000718001418000814000e14000714000114001814001740000a4000144000164000154800144800071000011000131000124400103c000c08000108000b08000508000f08000e34000734000134000534000c00000100000b00000500000400000200000a2400052400022400002400080c00070c00010c00060c00050c00040c0 9 5 2 (.X 18 0x134004234100234008034134e08100e08000d00008038134e00100e00038900100e08038908100e240385241085241005241005240 16 1 5 (.L 13 0x1418018850100850001418021a50119a50101a50000000500b3c03d02c100b4002c1401001400 6 20) (.L 7 0xd000350001010340010000341401001401001400 0 13)) (.L 51 0x1418018850100850001418021a50119a50101a50000000500b3c03d02c100b4002c140141904101904064a04100a0400422812c240100140001008004540108540100a08000540008528140a14100a14014128108128100a04004028108028100a08028e08100e08000a00008038128e00100e08000e00008c38100c38100c38039b30101b3000000451c6241006240289141185241005240 6 20)), by decide +kernel⟩

lemma c0_1m34_1m4_2_0 : Ce 11 532 0 7 105181115025168 Gc0_1m34_1m4 2 4 :=
  ⟨29, 0xa7006811a718a8044811281171002700371807038100871138115811670097002804870068099804a70197158101870197016718470007023700, 2, 0x4108104009920224415b0c5414, 0xa9016300, (.X 174 0x5185c10185c150f40100f4014c420151b60101b6015113c10113c16070415c70414070411532416412012412011480415116c10116c12864c11464c11064c100a0000512810112812052812013011851016c15016015014415014015013c15010013000523016111c15d11c14111c14c20416420412420410003003120010013005000410800413000416c10016010014410015c10014810014010013c10010062800065c00061400084c00184c001318001364001328001308001300001314001c4c000d70200d2c00092c00136400132400185c00145c00184000174000103c001b60000704000e2c00130800010800020000000c00084c001c4c00131800065c001b60301b5c301b40301b3c301b4400184400110400112800115c00114000113c00080400081000153820150820150020165400010800014000013c000c2c000420200510000760001b60001c4c001318000744001b44001844001444000804001604000704001b04001804001404001104001364000828001b2800062800112800075c00185c00065c00115c00015c000d2400132400192400014800136800010800190800090800074000184000114000014000174000165400140000130000110000010000120000020000123000003000113c00013c00103c000e2c000d2c00092c000c2c000814000714000614000114000a1400091400081000071000061000051000000c0 1 24 12 (.L 29 0xc000a0c100a0c00000c029b0c101b0c101b0c00000040144004175015004010145c05005c10170000100005d80014180010180000026015015c10015c15014010014010180800816010016015d8041418041018040 3 0) (.X 8 0x60400401810060001970010170005d8001001601018040 12 10 5 (.L 28 0x130000184c10184c00130006014c10014c10130400484c10084c04d92012044c10131000086404c91010000444c920164920100824000910020524110524100914024b14100b14014a2c100a2c02cc28100a300 0 19) (.L 27 0x91401472410072400091401c42411442410091000000450086406532010084c02014c10130404c60414ca2014c50411850410060400011404ca04118a04114a04100828000128020c28104c28100a300 5 9))), by decide +kernel⟩

lemma c0_1m34_1m4_f1 : Ce 9 132 0 5 69850177168656 Gc0_1m34_1m4 3 0 :=
  ⟨26, 0x75002518261135188501750165017515461146096511451805022500350045008518610185000503860476046500510061002604, 3, 0x855421141513855d804d2c134c, 0x870142003202, (.X 141 0x1514014054101008008f4011945413515c10915c12134810041415885c13885c16085c154d00100500000d18000d0001813410013412135011935011062015081814c818134f44108f44120614100d0003023412c234128234100234100310101518000518000418001118000218001718000118000b18001318000f18000a1800052000081000085c00084c000818000718000218000e2c000b28001630000e30000c2c000c2800085c00115c00191c20190c000d3000040c000328000300000d08000c2c200c28200c0800026000022c000228000200000d2c000d2800115c30113c000d3c00103c001518000f18001638001620000520000e2000125000155000085000191000051000081000153400113400190c00040c001140001630000e30000d30001608000e08001108000d08000c0800086000026000085c00115c000d5c00025c000d0400162c000e2c000d2c000c2c00022c00124c00084c00145420144c00104c00123c00113c000d3c00103c00023c000e28000d28000328000c28000228000b280009180005180008180004180007180005000004000003000002000001000 6 21 34 (.X 12 0x34f18108f1812060813421813c218100218000f18008d1813cd18100d180355181015180 2 14 34 (.L 70 0xa18018d28100d28029134119134101134001128034644128644101118044b18134b1810112c000b18028b34144d2c118d2c100d2c02cc34128c34100000400d3003173412d734129734119734100d5c03465c145718100c5c00172c00172800171803025c12c25c12825c11825c12c24412824411824410110800112c001128008e4412ce44128e4414573810025c05d60810172c05d62c10165c05cc5812cc58101630000c5c058e3015ce3010172805ce28100e44000e5c00160804423813023815c23812c238128238158e08100e080 6 10) (.L 12 0x26000976010185c00000454503810025c05c808100e40000808040238120e08100e080 24 2)) (.L 31 0x81001122011052010052002121410121404941410124c01464812064814c64814d2181012200494201012180494181005500008500014180012100008100144501204501184501494101214101014100000085015140146541015180 4 8)), by decide +kernel⟩

set_option maxHeartbeats 4000000 in
lemma c0_1m34_1m4 {n N i j : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} {x y : Fin N} (e : Env n N d b i j x y)
    (ha : i = 0) (hb : i + 4 ≤ j) (hc : j + 5 ≤ n) : False := by
  have hij := e.hij
  have hj := e.hj
  have H0 : ∀ r < 0, Tru n d b i j (Gc0_1m34_1m4.getD r 0) := fun r h => absurd h (Nat.not_lt_zero r)
  have R0 : Tru n d b i j (Gc0_1m34_1m4.getD 0 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 1 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m34_1m4_0_3 H0 o o'
    · exact gs e [i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m34_1m4_0_1 H0 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m34_1m4_0_2 H0 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m34_1m4_0_0 H0 o o'
  have H1 := snoc H0 R0
  have R1 : Tru n d b i j (Gc0_1m34_1m4.getD 1 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : j + 2 ≤ k := h1
    replace h2 : k + 1 ≤ n - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] (k + 1) c0_1m34_1m4_1_3 H1 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] (n - 2) c0_1m34_1m4_1_1 H1 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] (k + 1) c0_1m34_1m4_1_2 H1 o o'
    · exact gs e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] (n - 2) c0_1m34_1m4_1_0 H1 o o'
  have H2 := snoc H1 R1
  rcases Nat.eq_or_lt_of_le hb with hb | hb
  · exact gf e [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m34_1m4_f0 H2 rfl
  have R2 : Tru n d b i j (Gc0_1m34_1m4.getD 2 0) := by
    refine Tru.of_step fun k h1 h2 o => by_contra fun o' => ?_
    replace h1 : i + 2 ≤ k := h1
    replace h2 : k + 1 ≤ j - 2 := h2
    rcases Nat.eq_or_lt_of_le h1 with h1 | h1 <;> rcases Nat.eq_or_lt_of_le h2 with h2 | h2
    · exact gs e [i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m34_1m4_2_3 H2 o o'
    · exact gs e [i, i + 1, k, k + 1, j - 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m34_1m4_2_1 H2 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m34_1m4_2_2 H2 o o'
    · exact gs e [i, i + 1, i + 2, k, k + 1, j - 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m34_1m4_2_0 H2 o o'
  have H3 := snoc H2 R2
  exact gf e [i, i + 1, i + 2, j - 2, j - 1, j, j + 1, j + 2, n - 2] (n - 2) c0_1m34_1m4_f1 H3 rfl
def Gc0_1m4_0 : List ℕ := [129758798139904]

lemma c0_1m4_0_0_3 : Ce 6 0 0 4 281471537337360 Gc0_1m4_0 0 3 :=
  ⟨21, 0x510154103418040251004100350425045411540125092401350934152415040354003511340025112400, 0, 0x3080040, 0x0, (.X 135 0xf20144f14130f14144c1413cc1411053010053c00053003d114131114119120101120044b20130f08100544044a14144b28108f44134c0c108330100f2000002003cc20100c20100c20020b30100118144f00130f00124a0c12810c11840813c03813400813820012071810112000cc44118c44104c44120c4412d130100334000c34038d3c10cf34130f34100f3403d03410054403d14011504410031400050800050400053c000500000528000510000238000210000200000e0000023c000008200f00000f3400021000054000050800053c00053000050000052800014400113c000128000328001130000c2000051000031800055000054c00054000030800030400060400140400134800034400064400104400024400014400033c00103c00023c00113c000304300330000630000230000130001130000f30000238000f38000200000100001100000f00000c00000e0000032800012800112c000c2c000a2c001034000234000f34000e34000034000320000620000c20000b20000624000a2400061c00081c0006100005100002100 12 6 16 (.L 40 0x10000510010014404450410050400010000110000401410450014450010050004431410031410031401510c10434410034400c244114244104244100244000214144508100508014c0810030000020400023000020c10430813030810030800860c10020400860410060800cc18108c18104c181006300 0 1) (.L 58 0xf2403cd24100d24034024100f2400002403ce24100e24100e2403832410032413432410032402460c124638124034100e2400cc38124c3810031800c818100638000620038018120018124600100600000034000024038030118c00134c00120c00124c00130f38100c00000f38000e3013cc3810030003820c10020c138d0c10033400c234100308000234000c3800cc08134c08138230100230008430100c10020c181246301106301006300 9 15)), by decide +kernel⟩

lemma c0_1m4_0_0_1 : Ce 7 8 0 5 281471805777168 Gc0_1m4_0 0 3 :=
  ⟨23, 0x5036101610065104518650146094500260436042501251565000502510046112609351565113611350026112500, 0, 0x3080040, 0x0, (.X 146 0x2445812045812485811085810085802095810012c13c31410831412070413840c10161000442410c42415891010891012041c108710100958059124100958058e2410831c10402010c23c13823c13423c13800813060c108318110318130b14118b14100338000e1000c83811083811810c114a3c10093802543810163800083803942010093800082413882410882415092010005800085800115800160400160c001638001610000f28000a58001558000f28000f08000f00000034000008001504000118000b0c00010c00031800070400070c00003c20000820002000085800083800080800070430070c30071000161000011000031000051000092000090400090c000908001158000910000950000900000f0000092000142000002000081c000944000c2c000f28001558000a5800164c000904001504000004000804000704000b0400090c00080c00070c000b0c00010c000c18000b18000118000318000f38001438000038000838001348000f34000034001140000908000f08000008000808000308000e08000d08000c14000b14000a140003140006140009100008100007100001100003100006100002100005100 4 2 19 (.L 36 0x90800832410090c02560c10160c02405810c05810005800802415890010090000012415812410812410090400c15812560410160405880410080402000410000400430010020412020410000c00010800020c10430810470810070800030801c40810440810c4081002100 2 9) (.X 30 0x30610100610010818100818018120100804018100120004100004004300118300100f3803833c11433c100f0c00000c00033803c20c10020c13820c114308100218100308000608000d1000c4081184081384081342101002100 5 3 18 (.L 18 0xe14038014100014000d14100014000e14000d14000214138214134214100214034414108414100e140005100383141103141003140 5 14) (.L 39 0x510010c14100c14000c10014330110330100c0c030b0c100b0c02c00c10002c00003800033810051000c538110e1410002c00000c000018000e1402c50010c500118500138014100014000d14100d14034214100014000e14000214000f14138f14134f14108f14100f1403c3141083141003140 4 5))), by decide +kernel⟩

lemma c0_1m4_0_0_2 : Ce 7 4 0 5 281471805777168 Gc0_1m4_0 0 4 :=
  ⟨22, 0x3609651046102604610061016500351846044518261125005100050305026511650146094611450036113500, 0, 0x3080040, 0x0, (.X 139 0x1c92011892010082402472012462011c62012460411090010081800461c12071814cd00118a0810091000001002461010061010061001051810081c02051c11871414cc3812460c11c60c10831810c23010403812c038118928134a24104a2411030410081c02111c13891c10891c10091c10012c134028104028138234128234124234100234100320000804000824000814000808000d08000800000d00000c00000200000a08000a00000818000f20000f08000e24000a08200a00200a2400093000090800090000031c00011c000718000f2000082400080800080000084400091c00111c000610001420000f20000354000840000e4c000e34001334000304001504000d28000324000e24000d24000124000a24001430000e30001330000d3000093000124400031c000e1c00011c00091c00111c00032c00102c00012c000308000f08000e08000d08000a08000908000c08000708000e00000d00000100000a00000900000c0000070000020000030430032c300318000118000a180009180007180002180000180008140007140006140003100001100006100005100 1 14 10 (.X 7 0xcb38104b38100338000e2c00c13812c138100e040 0 14 3 (.L 16 0x900000124100124024e04104738100100000e1c02470410070413811c10011c00401c100e24024038100700000e000 0 9) (.L 52 0x70000011c10011c01c80410080400070000402011c80010080001c32010032010032002070c10431c10031c00c21c12021c10421c10c92010070802422010022011c80810080802060810021801830810030800800c118308108a0c10032800c12810032402090410c12410012800012400010800030002800412400410800410c10010cb00100300000100000b0000ce00104e0012ce00100e000 0 7)) (.L 54 0x918018d24100d2403532410132402444c10131004c010100d1801833410cc3410130003403014cc00100c0003030014cc2414c31010033000031000093001090c130324130e24100e24000e0000091000001002443810043814ce10124e10100e1010034c000334000324000330000300000e1004ce0c134e0c124e0c130e0c100e0c11033810033800d538100338000e54000e1000c138154138110138100e040 6 9)), by decide +kernel⟩

lemma c0_1m4_0_0_0 : Ce 8 20 0 6 281472074216976 Gc0_1m4_0 0 4 :=
  ⟨23, 0x76005711361856004704270406035709761056182600610071007601060276112711370946154711460037113600, 0, 0x3080040, 0x0, (.X 142 0x1cb40120b4012c74012074010074000102c01c84012c84011cc4c10402c11802c14d51c10951c10405011805014c31010831014c354108354101020041120101044040b4410104400112000482c10c82c11882c14482c144b2011c00812000810102004092010c24c14824c11cc00120c0010403010011811411810472010c72011872011cb30120b30144a2010100c00102c00102400105800010c00011800035400004800004c00135800000800130800003000133000070400074000070c00150430150c30151830075400071800071000002c00102c00142c000c00200c4c200c08200c2c000b44000020000120000320000c20000620000220000720000b20000a2000092000001c00000400070400005000070c00010c00004c00074c00105800135800003000073000133000075400035400071800011800002c00072c00012c00142c00032c000c2c00062c000008000708000308001308000048001448001348000248000b44001038001128001024000f24000e34000020000720000120000320000c20000620000b20000220000a200009200001140006140007100003100006100005100 12 1 8 (.X 22 0x1034c14c21c10034c00070804c20c11c30811030810030800800c10062c05001812c01810000c00001800c10011810015000410000400012c000c0412cc041001300 4 19 20 (.L 7 0x71001c21010071000021001d3101093101013100 4 7) (.X 13 0x6100180101000100012101512101012100482101000100002100013101093101493101013100 6 20 5 (.L 7 0x142c02c15010015000142c00465012c6501014180 11 20) (.L 10 0x5100114141014140141501001500014100046501146501106501014180 4 5))) (.X 15 0x40700140b0c10030800800c10001c00000c01c10010c10010032c00c12c10000400012c000c0412cc041001300 8 3 36 (.L 11 0x12000402010002002100010004000034012034010100c04080c1043201003200 8 1) (.L 3 0x2200083201003200 8 2))), by decide +kernel⟩

lemma c0_1m4_0_f0 : Ce 6 4 0 4 281471537337360 Gc0_1m4_0 1 0 :=
  ⟨17, 0x24183509540154100403341824005400340051013511541125112504410004025100, 1, 0x620010a, 0x3200, (.X 122 0x1cc0811423010423010023000813010853010453011441c14071012c71010053003011411c418108610104610114a2010013003030410851810451810023c00853c10053c01ce1413ce14100130030e0411413810030400400c10033000030800c00810030400010810c204120204114228104228100718000714000738000710000730000230000e30000c10000c20000b28000a30000a20000930000920000530001008000308000b08000a20200a08000220000330000a30000930000c2000060400061000050400053c000510000204000230000120000110000e30000d30000730000710000100000d2c00102c001028000b2800101c000b1c000718000a14000714000610300614001008000308000b08000a08000608000508000a0400060400050400020400063c00053c000738000538000138000f38000d30000730000930000b20000a200005200002200001200009200007100006100005100002100001100003000002000001000 2 11 36 (.L 51 0x604018804100120004c20100c20030520100520014620114a30104a30100620000000400a30014128130128110128120a04100a0402840413040412040410062002071810071800072001821c12021c100110014430104c10100708000608000a10000c1000081001c408118408128210130210120210100210008b10100810010b20100a10010b28100b1002822c12022c11022c100b080 1 6) (.X 14 0x18f2c10851c100a1001c40812821010071400021001421c110708100b3c00070803c22c11cb08100b080 2 16 1 (.L 20 0xc2003072010072001c62010071800062001c218120218100608008b18100b1802c818108818100620000000400a100290101010100102401010080 8 12) (.L 25 0xc2003072010072001c62010071800062001c218120218100608008b18100b1802c81810881810062000000040901c100a1001102810101c00101002824011c24011024012d0081010080 8 12))), by decide +kernel⟩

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
def Gc0_1m4_1 : List ℕ := [129767388074512, 129754502078720, 129785322001169]

lemma c0_1m4_1_0_3 : Ce 7 0 0 4 281432882631696 Gc0_1m4_1 0 3 :=
  ⟨10, 0x2509350964155411350435103511341825112418, 0, 0x143085040, 0x0, (.L 39 0x41801881010081002031010031001050c10031401400c10030000c90010041801031811420c11020c10030800c00810041410090000012410021010032410030002410c10010c10010c0001240003240005080003200005100002100003043003180008180007180001000005000002000004000 6 4), by decide +kernel⟩

lemma c0_1m4_1_0_1 : Ce 8 8 0 5 281437446038800 Gc0_1m4_1 0 3 :=
  ⟨12, 0x461135152609751536044500651135003611351826112518, 0, 0x143085040, 0x0, (.X 48 0x61000051000041820001002831011431010031010061402831811431810031800031001820c11020c10030800031000800c11000c10032810030000090c10030000010c10090000c12410012410090400030400090c000328000218000314000b0c300b04300b14000a140006140002000007000009040003040000040005200002100007100006100005100000100 4 10 9 (.L 7 0x700000a1c100a1c000a0001c428100428100a100 0 7) (.L 7 0x614014a18100a18000a14018428114428100a100 5 6)), by decide +kernel⟩

lemma c0_1m4_1_0_2 : Ce 8 4 0 5 281437446038800 Gc0_1m4_1 0 4 :=
  ⟨10, 0x3609460446104609751565114611451836113518, 0, 0x143085040, 0x0, (.L 36 0x71001061c10061c01831c10031c01c80c10080c02000c10030000c90010071001c31010c72010c21c10002402410010020c00c00812020010032410030000010c10022000030400031800020000080000010000032400012400021c00081c0003043003100006100005100 4 7), by decide +kernel⟩

lemma c0_1m4_1_0_0 : Ce 9 20 0 6 281442009445904 Gc0_1m4_1 0 4 :=
  ⟨12, 0x571186157611560047044600461537094711461837113618, 0, 0x143085040, 0x0, (.X 48 0x80c00062011c62010c62011462010081800062020001801830010000c00c40011440010091c02461c11831410091801832410001000011010031800c21810030800c00810031010000c00010c10031000002000000400001c00081c00090c00010c000b04300b0c30092c0009140003140009280000080009180000180008180007180002180001100003100005100 5 3 21 (.L 13 0x71401c01410001400071400061411c61410051801c9141189141009140243141003141003140 5 7) (.L 14 0x51801871410071401c01410001400051800081411c8141188141008140203141183141000140003140 6 5)), by decide +kernel⟩

lemma c0_1m4_1_1_3 : Ce 7 0 0 4 281432882631696 Gc0_1m4_1 1 3 :=
  ⟨18, 0x640125116415351124013401251025045100541154010402351035043418350925094100, 0, 0xc2003040, 0x0, (.X 133 0x13003883010483010c620120a2c12ca3813812810083002023010c720120f1c11c63c130200130238100008000e08004e00108e0012c03810803810070c00071801c218130218120608134608100008000608018f0813411813412012880410080411880410063400080403411812860412060410060802c638110638104e18108e18100a38000038000e1802813810013811813813413812100413900410002c02ca00100a20000a3802062813862810462812ca18110a18100a1800060402860012801810401810c018100f0800883c104e2010083811883811892813c70811d118100a0000000400000c00081800063c000140000e18000e04000e40000018000644000808000624000a0000002000081c000a2c000038000e40300838000018000818000718000e18000744000644000004000804000e04000d04000840000e40000140000e30000d3000013000083c00073c00063c000b14000008000808000708000e08000d08000c08000a10000b10000510000a2400062400000c00080c00070c00060c00050c00040c0 3 6 26 (.X 30 0x2c534100b1002ce10100e10000d14010538134e14100e14038214100c1400050803081410881410081401432010080c000d0c014338110338120e0c134e0c100e0c01430813820c100e0c00020c02060c13860c10860c10060c0 13 8 16 (.X 17 0x130004030100030000630000e30118e30114e30100e3002cd38130d38100e34038234100b34000d0802c8341088341008340 5 11 9 (.L 4 0xb3003002c10002c000b140 12 11) (.L 12 0x30000b3010002c000b30000b10030e2c110e2c100b38000b3003852c13052c100b140 12 0)) (.L 6 0x830000d30200d0c030d2010c8341008340 12 8)) (.L 3 0x10c00460c10060c0 3 1)), by decide +kernel⟩

lemma c0_1m4_1_1_1 : Ce 8 8 0 5 281437446038800 Gc0_1m4_1 1 3 :=
  ⟨24, 0x251826046100451825004500760465000502361126117515750061017518050346097501650165114611360926095100, 1, 0xc2003040143505357, 0x4200, (.X 78 0x23400020c03400810c008100f0800803c134f00100008000e0813443c10040c10003400013410003800013815ca34150a34104d38108e34100a34000a20000b20000b40000a20000004001240000f10000e04000a34000e34000134000f0000170000005000134820004c000f34000f1800033830033430040c000614000f00001700000b44001728000f10000010000038000f54001654000050000a50000004000e0400004c000008000e08000f18001240000b40001140000f34000034000a34000434000e34000134000234000430000b20000a2000092000071400061400000c00040c00020c0 2 20 0 (.L 6 0x1700000d5c10173400000050c2501014080 0 23) (.L 6 0x14340340501000500002501342501014080 13 20)), by decide +kernel⟩

lemma c0_1m4_1_1_2 : Ce 8 4 0 5 281437446038800 Gc0_1m4_1 1 4 :=
  ⟨21, 0x650175014500250046112611650025184518751861017500050365117515050226046100460936095100, 1, 0xc20030401503053cd, 0x4200, (.X 68 0x34a3c130a3c10023c03d00810021c00851c10021400901410024000020000804010900013d000100540001000014140100140100504004014114740100740100a3c000100000a2000092000051c000500000a20000e2400054c00144c000a3c00103c00003400003000021c00051c000e4800025000054c00144c00024000054000014000103c30074000114820110000020000050000010000070000100000023c000a3c00103c00003c000e24000a34000034000a30000030000b20000a2000092000071800050c00040c0 12 2 27 (.L 7 0x34000f34100f340000005010300402301002300 13 0) (.L 6 0xf3003c03010003000023013c2301002300 12 15)), by decide +kernel⟩

lemma c0_1m4_1_1_0 : Ce 9 20 0 6 281442009445904 Gc0_1m4_1 1 4 :=
  ⟨24, 0x860127048618760157095600870406037600860086154711060271005711260027115618761171012618470937096100, 1, 0xc20030401491851c3, 0x5200, (.X 72 0xb08000a0800022402c008128008124008100c08000200008030108c0011cc00100930100c00000130100b2810052411841c10c41c10041c000440001038000f3800123c001038000c04000c1c000c2400010000084820080000060000000c00044000041c00123c00093030091c300914000b00000c0400172c000440001750000b2800162800105400144c00113c00123c000c08000c2400022400041c000c1c001138001038000f38000418000d14000914000c00000100000b00000a0000020000090000080000070000060000050000040c00000c0 0 6 35 (.L 3 0x71801c0181006000 6 7) (.L 11 0xc00070c10070c000000524c18100c180302181242181002180080181006000 3 0)), by decide +kernel⟩

lemma c0_1m4_1_2_3 : Ce 7 0 0 4 281432882631696 Gc0_1m4_1 2 3 :=
  ⟨23, 0x64005100510164012100641564182504310025096504540135095400541135042400040241003400351104032511, 0, 0x3c108f040, 0x0, (.X 167 0x28d3810883c11050010401410001400011410011401530410014c004c4c100c4c04cb30128438100c4c04c73012c130100c2c02d630100f0800853c10083c03c52010c52011420011020011420412c20414c20412041810042801482811082810162c02c15811831c14cf1c130a2c100114005514104b4c108b4c100f14000f1001841413c41410c41413c51013c54c100e3403823412003410803412000410800411810011553c12d40410422013422011480812c80814c808110808130d28100b5000013400011800012c00015000010800014c00014800010c00160400162400073000090c00070c00071800060c00014c00060c200610000f1000040c00081400061400001400050800054c00051000050c00090c000d48001514000148000108000d0800000800082800010c001624000838001604000804001504000834000134001630000930000130000d30000730000818000118000718000800000100000d0000153c00073c00063c00081400151400061400001400082c000c2c000150000050000b50000200300808000e08000108000d08000008000508000b0800084c00054c000b4c00024c000e48000d48000048000844000140000810000e10000610000010000f10000510000210000828000e28000d28000c28000b2800022800090c00080c00070c00060c00050c00040c0 15 6 15 (.L 30 0x61401411810011800421810060800421411850810050800431410831410050c01830411410c10810c10010c00020c00480c10880c10080c00c72010081c01c62010c620104818108818100818000608020f18108f1810063c0 5 6) (.L 34 0x48000148100148004d48100148000d48000048000e48300838000d48020d38148e34100e34034a38100e28000528038428114428100428028210100834000210020434108d10100d10034010100010010600100600000518100614014f1810060000063c0 18 0)), by decide +kernel⟩

lemma c0_1m4_1_2_1 : Ce 8 8 0 5 281437446038800 Gc0_1m4_1 2 3 :=
  ⟨22, 0x7518260461004500050225186500750046116101250051004518750146096511760475156501361105032611, 1, 0x48109204014d245010, 0x4200, (.X 131 0x3012812910010404410012800004402910410014410014404480410080400452010081402031410050c014e0c10512810072802841c10071001c61010432010c11410464414420012820011512010054401534410460c11460c144608128608114218100e0c00c13811410811820414420410c20410800411800412c10011c310144a2c140c00124c0010003000020400080400013000012c00012800010c000138000f38000f48000b24000b48200b28001028000a2400080400112800020400024400020000010000012c000118000114000128000138001314000130000030000f48000844000044000b44000644001344000d08300d0030063400040c00020400015400020000010000135000013000003000021800011800001800071800021400011400131400061400053c000244000844001344000044000b44000644000f48000610000c40000b40000228000028000b28000628001128000428001028000538000f38000734000634000c24000b24000a2400020c00080c00070c00060c00050c00040c0 9 10 34 (.L 15 0x1028028040100040000000534724140b0010002c02ca00100028000c28100c2800072403092811ca24100a240 10 16) (.L 19 0x22c00812c10012c00512c10022c000b4400802c14402c10022c00892c10002c02c900108024100224000024008a24100a2412ca24100a240 11 2)), by decide +kernel⟩

lemma c0_1m4_1_2_2 : Ce 8 4 0 5 281437446038800 Gc0_1m4_1 2 4 :=
  ⟨24, 0x250061014500451851012515251835002604261151006500750061006511460976040502751565017501461105033611, 1, 0x481092040142505391, 0x4200, (.X 155 0x4018134600100638000600038118100118118538118500134500100e1400001403811410011410060400011401830411430410010c00470c10070c00c41c10071001cb10100b1002c91010460c11c60c100d2003452010081403891410491412091411011c13891810491812091811442011820013420011420011890813490811490812c22410440c10c614144138124204114204110204100e04008004138004124004144100140100150d18144d18140d1810060400061c004a1811ca1810812c100204000e0400014400014000011000010c00012c000c2c00090400012c00012800014000010000011c00062400010c000e00000204000200000c54000634000d44000d40001604000640000600000614000a1c00051000060c00040c001418000608001638000638000238000624000238300200300224000e2400175420174020173400143400063400023400093400160400020400090400022000092000014c000c2c000c54000628001444000644000d44000144001348000640000d40001140000a3c000600000200000e00000900000d00000100000614000214000e14000914000d14000014000c1c00011c000b1c000a1c00021000091000081000051000071000060c00050c00040c0 17 2 11 (.L 22 0x1420050d20100d20020234100d20000620020218101434001420000608000234034250120250119408135408101408000000401408000e440511081382441002440 8 20) (.X 11 0x644100644001100018e44100e44100e440000005511081382441002441002440 16 1 2 (.L 11 0xd44034044100d000350001450001010000002401002400081401001401001400 17 13) (.L 3 0x6400181401001400 16 6))), by decide +kernel⟩

lemma c0_1m4_1_2_0 : Ce 9 20 0 6 281442009445904 Gc0_1m4_1 2 4 :=
  ⟨24, 0x861827042711710086005600760071018601870476015709260036180602571186155618761136006100471106033711, 1, 0x54109504014818500a, 0x5300, (.X 134 0x402410c900100900000124100904024f0410013c004e3c100f3803cd38100e3403933410c80010133404c53413893c13c80410452410052413413813d004135004100c0c00c73010073003051c100904000938005424139424128054110054110324140d3c120d3c13c52013452010c52010481414c81410422014c22010150405400412000411400412810011010010400810814c11cd30101034000a0400150400100400010800012000013c00013400011000014c00134400124400014c000100000150000114000138000110000b48200b10200b0c000a0c00060c00040c00100400013c00091400091000143800053000090c001540000a0400100400170400150000090000010000010800000800002000022000093c00103c00083c000a18000950001650000914000114000014000854300800300808300814000f14000714000138001338001438001344001244000e44001034000834000f34000734000534000e34000830000530000d30000a10000910000b0c000a0c00090c00000c00080c00070c00060c00050c00040c0 4 1 30 (.L 3 0x9100241101001100 4 9) (.X 17 0x2845410000c00151002840010c400154010100010000210154128100128100a040002100284041541101001101081101001100 4 10 3 (.L 12 0x630030818100818000000400630030318100a00000328118a0c100a0c00c428100a100 12 6) (.L 18 0x60c018c0c100c0c03080c10080c00063000060c00c62013081810c818100818000000400a00001528100a54054428100428100a100 3 6))), by decide +kernel⟩

lemma c0_1m4_1_f0 : Ce 7 4 0 4 281432882631696 Gc0_1m4_1 3 0 :=
  ⟨20, 0x24006400641854003400250964013509410064153511541154012511040351016504040225045100, 2, 0x3c524f1460cc2c338b, 0x32023201, (.L 121 0x53c03c21410023c01490813c90810022400093c00852413c524100524024614100004400614014b18114b2413cb2410062c000b24018e2c124e2c100b3800000050881412c814108b14120b14100b1400052002c214120214100214008d1410053401433410033403470c10031c00d21c10c41c10c234100c2c02c83010121c01c54812c91810882412c82413cb0811473411c41410030800021400c00811400812463811c50c11050c100314100314001214000714000614000b1400052400053c00053400052000050000022c00023c00022000031000071000051000121400023400053400063800061000062400104800073400103c000b3c00091830092000100c001048000348000c1c00031c00133c20132c00022c00062c000314001214000544000224000624000b2400103c00023c000b3c000638000938000734000234000c20000220000b20000520000a200009200003100007100006100005100003000002000001000 15 5), by decide +kernel⟩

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
def Gc0_1_1m4 : List ℕ := [167133602435585]

lemma c0_1_1m4_0_3 : Ce 7 0 0 3 280813333594896 Gc0_1_1m4 0 6 :=
  ⟨15, 0x531543012409631553000302240441003100430023006404630154045301, 0, 0x83082040, 0x0, (.L 47 0xd00034a00100a00000128100a34034e28100a38028038100a00028b00100a2c02822c100a0800832810032810010002810c10030410030000c200100328000a1400051000020000002c000610000510000328000304000a04000308000008200d00000200000d38000038000d3000022c00002c000224000624000a1400011400091c00081c0006100005100 0 13), by decide +kernel⟩

lemma c0_1_1m4_0_1 : Ce 8 64 0 3 280882053071632 Gc0_1_1m4 0 6 :=
  ⟨10, 0x6315240943015318531551006404630154045301, 0, 0x83082040, 0x0, (.L 41 0x71001c01010011010071001c51010051000401011401010001001060010060000010000001001830010430011030010000c00090c10090c00c22410c02410000c00c20011810c11010c10060400090000060c00010c00090800000800030800001400000820001c00051c00081c0006100001100003100005100 4 7), by decide +kernel⟩

lemma c0_1_1m4_0_2 : Ce 8 32 0 3 280882053071632 Gc0_1_1m4 0 7 :=
  ⟨15, 0x530153154311631854106409731543012411641024097404730164046301, 0, 0x83082040, 0x0, (.X 54 0x2452812c52812850c10052800071400052830050c01c01412401410c01410001401410010000400001400430011430010000c02480c10080c10032000c22010000c00c20011441c100510000610000200000020000630000e08200e0020073800072400070000020000090000071400011400020c00010c00050c00052c00032c000d30000630000528000328000b280002200009200000200007100006100005100 5 9 13 (.L 3 0x72401c5241009140 9 7) (.L 12 0x52c01492c10092c02c32410091400090c014a2410ca2412ca241009280285241009140 11 5)), by decide +kernel⟩

lemma c0_1_1m4_0_0 : Ce 9 160 0 3 280950772548368 Gc0_1_1m4 0 7 :=
  ⟨18, 0x530053014300731563003100030243012409230054044100640924047404730164046301, 0, 0x83082040, 0x0, (.X 63 0x1401c10070001400411c100100a3402813411441c114e0c10012800402810010000030410000c00c03810ce00104014100e0c00c23810000c00c20010011c13411c114610114f1c10033400073c001134200f4400071000083c00081000083000070400083c00073c000744000f44000238000200000e0000070c00020c00010c001008201000201028000128000028000f14000614000e14000014000a14000734000134000334000c2c00062c000a240008100007100006100005100 5 0 12 (.L 14 0x13400453410053403431410011400031400471410c71413471410071401c0141040141003140000140 13 1) (.L 13 0x53403431410031400053400c114134114100114004a14134a14100a1400c0141280141000140 13 5)), by decide +kernel⟩

lemma c0_1_1m4_f0 : Ce 7 32 0 3 280813333594896 Gc0_1_1m4 1 0 :=
  ⟨20, 0x24112300310024042409631843115315430053004101640441005404030363000302530143016301, 1, 0x88002182, 0x6500, (.X 106 0x32400d12410112402534410114c04524c11420011890410062010891410491411852410124c048d4c10cd4c144d4c10400c118300101234035048124108135148100d4003514014910c14034410031400031801470c14070c11870c10094c00090400054400050000120c00034400033400033000121400053400052400054c00052000051c000504000518000510000300000500000200000a10200b2800124000054400114000052400091800094c00033000071800030400020020020400013000030000010000120c00122c000b2800124400034400123400033400053400113400052400034c00114c000d4c00094c00124000114000052000090800031c00101c000f04000904000204000538000330000d30000230000130000b18000518000a180009180008180007180001180005100003000002000001000 12 1 4 (.L 37 0x34c04d20c10120c04850c101214048d1410cd1410034c03531410c54c10054c00d11413511414d11410054400053404431413431410031400c014100500014800100800000000400214118508100508000218014c08118c08100530000230000c180141301081301181301001300 19 3) (.L 20 0x118004c18100118000c1800421813021810021800000050080002050010050000031410031401490c10032401410c12410c10030400cc041001300 6 1)), by decide +kernel⟩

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
def Gc0_0_1m4 : List ℕ := [167150782304769]

lemma c0_0_1m4_0_3 : Ce 6 0 0 2 280740537250320 Gc0_0_1m4 0 5 :=
  ⟨18, 0x520031013100410002035218521532014200320002023211421521005304520143044201, 0, 0x143085040, 0x0, (.X 93 0x20410c108134108100108008b04100b0400402c100108008e04100914014424108334134008100d1c034f1c12c708138708134a0010023800893810832410c124100b1c00071000023400021c000b00000200000a14000008200a00001028000334001034000a34000d10001134000324000944200920000910000810000b1c00021c000718000710000738000938000910000134000d18000810000f1c000f38000d10000324000304000904001028000308000b08001134000334000f34001034000134000a34000920000f20000120000f1c000b1c00021c001018000a18000d18000718000938000f38000138000a14000614000d30000b00000100000a000002000005000009100008100007100006100005100 4 13 23 (.L 24 0x914024a14100a14000928000914028024114024124100100100024300104300100300000b0c10032c00030002c20c10020c10030800cd08100234008734100d1c01c434100d100 5 9) (.L 7 0x71801cd18100d1c000d1801c434118434100d100 6 7)), by decide +kernel⟩

lemma c0_0_1m4_0_1 : Ce 7 32 0 2 280809256727056 Gc0_0_1m4 0 5 :=
  ⟨19, 0x6218630931016200620152150202210031000203320042003211320142155304520143044201, 0, 0x143085040, 0x0, (.X 87 0x491411490c10832410033000093000ca30124a3012810c11c10c108e30124008134014104014124500100c2c000e30000e08000d0000000800003820000820050000050800051000054000052400032400094000092c00031c00093c00073c20081c000624000a2400032400093c00082c00050c00052400050400092c000904000c08000940000a04000c2c000614000d1400060c000a0c00050c000d00000500000624000324000948000630000e30000a30001130000640000540000940000a2000093c000e08000d0800050800030800000800062c00032c000c2c00082c00031c00081c000a040005040003040000040009040008040007040006100005100000100 3 5 11 (.X 21 0xc90810090802430810030800800c10c90010802410030000002400c10012410010000400050410050400471410051c01c31410431410050c10850c10050c0 2 12 10 (.L 3 0x33000c230100c080 12 3) (.L 21 0xc2c02c93010092c03062412c624100624024c1812cc1811833010060c018b0c130b0c12432c10032c018c0c12cc0c10033000093000c230124230100c080 11 12)) (.L 13 0x10010300100300000d0c100d0c03420c10030800031003450c10050c10850c11050c10050c0 4 0)), by decide +kernel⟩

lemma c0_0_1m4_0_2 : Ce 7 16 0 2 280809256727056 Gc0_0_1m4 0 6 :=
  ⟨22, 0x4201310142155200020362183211020262155309420043043100210032006200320163206304620153045201, 0, 0x143085040, 0x0, (.X 147 0x20413020411420410c108144108100108008d04100228130228114228104a0810ca08144a08100a08008d28118510110348104014128014100134000a34004034128034108a04100128130128130728104030128e08100614019414129414108e34144008114304110304100e28000e4402893814493814550011510c10834413091c144554155444101444119150129150100e20000e34000034000008000e08001108001500001500201508201514000014000c14000508000550000144000344000544001150001120000644000610000648000348000b18200b48200b1c000a1c00081c000e08000e3c000e20000e34000c24000e24000a2400112400113c00051000112000091c00081c00150000003000000400010c001514000014000c14000114000314000128000328000528000b28000644000144000344000544000a44000c24000e24000a24001124001550000050000550000a50001150000008000c08000e08000308000508000e3c00053c00113c00143c00133c000648000148000348001140000e20000f20000034000c34000e34000234000c1c000b1c000a1c00091c00081c0000100006100001100003100005100 8 17 34 (.X 34 0x3000c10c40010001000061001921010121004811013002812811410002800011400011002810013000411400411000410000400001000430011030010000c000d0c130d0c10000c00033400020c13420c10030800d108101108008e44100e440388441011200 1 12 18 (.L 7 0x528014c28100c14000c28014130128130100c040 10 5) (.L 7 0x348048c0c100c0c000c4800c130148130100c040 18 3)) (.L 7 0x113c03ce44100e4400113c03884413c8441011200 15 17)), by decide +kernel⟩

lemma c0_0_1m4_0_0 : Ce 8 80 0 2 280877976203792 Gc0_0_1m4 0 6 :=
  ⟨23, 0x42015100720132000202210032015309621531004200410032114215721831014304720002036304620153045201, 0, 0x143085040, 0x0, (.X 140 0x831015031010403c11803c10013800403810c44010444011844010404011804010011813d31810034800cc4810c63010c25010102810c41c10441c11841c10871015071013cd4c100c48001210030d48110d4810901c15101c10101c141448109448131148101244000250001250001410000200000e0000160820165020160020105800103c00100800105000100000101c000310001010000710000110001110000510000330000c14201330001318001344000c44001048000248001244001250001228000354000310000510000d30000d48000b54200d2c000c2c001010000d10000110001110000610000a1000071000034000105800103c000f4c00031c00101c000308001008000708000f34001334000304001004000704000330001330000d30000354000154000d48001344000c44001244000f38000238001538001050000750000250001250000318001018001318000718000118000c18000328001028000728000128001228001128000e28001000000f00000700000200000100000e00000a00000d2c000c2c000a240003100008100007100001100006100005100 4 18 2 (.X 7 0x494101110481010480014100404481512101012100 2 3 30 (.X 35 0x3c01811814010100400060004000413c004118100140718104e54140704100138004a3810012800402813802810070400071800401c11801c100700000100000a0001c30010430012830010030000153803ce0c100e0c15433810033800030003820c10020c1003080 1 15 15 (.L 7 0x1018040f1810103c000f1804013c11813c100f040 6 16) (.L 7 0xf5405433c10033c000f5400c13c15413c100f040 21 15)) (.L 11 0x34804820c10024800c40814840814900c10034000021004020c1103081003080 18 3)) (.L 7 0xa10029110101110000a100452101292101012100 4 10)), by decide +kernel⟩

lemma c0_0_1m4_f0 : Ce 6 16 0 2 280740537250320 Gc0_0_1m4 1 0 :=
  ⟨17, 0x52184201520053095201430442005304310032000202020331013201210042153211, 1, 0x1493052cf, 0x5400, (.X 84 0x93002473010040801801010801013061c10061c01821c10061401481811c81813041411092c11cb2410040403c310104310130310110524110004100308000608000630000530000f30200f0c00030400033000040c00040000051000050c000508000524000538000b1c000a38200a1c00091c00021c00063000052400050000060800050800053800060000062000052000021c00081c001014000b28000f10000510000b10000f0c00050c00040c000608000b08000308000524000b24000424000f04000304000538000634000620000630000430000330000b1c000a1c00021c00091c00081c0006000005000004000003000002000001000 2 4 6 (.L 11 0x2000085001005080005000086141006141006140144181006100182101004080 0 2) (.X 16 0xf2c00000050093002453010053003061411030810061401821411050810c50810050800030801440810c4081004080 4 11 10 (.L 9 0xb04004f2c100f2c02c43c100b04000f1000442c13cb10100b100 1 11) (.L 3 0xb0800842c100b100 2 11))), by decide +kernel⟩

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
/-! ## Reflection of the ticks: `t` goes to `1 - t` -/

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
  obtain ⟨hs, ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩⟩ := h
  · exact ⟨hs, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)⟩
  · exact ⟨hs, Or.inl ⟨by omega, by omega, by omega⟩⟩
  · exact ⟨hs, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩
  · exact ⟨hs, Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))⟩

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
      (Wc n (b p) s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔ s = !false))) :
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
    · intro h
      have h' := wc_refl hn (A' p) (R' p) (by omega) (by omega) h1 h
      rw [show n - 2 - (n - 3 - i) = i + 1 by omega, show n - 2 - (n - 3 - j + 1) = j by omega] at h'
      refine Iff.trans ?_ q.2
      rw [lt_refl hn (anti p) (R p) h1 (by omega) (by omega) h', c2 h']
      cases s <;> decide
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
  · exact c0_1m34_1m4 e ha hb hd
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

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro n N hn d b K W bd rev tri anti isl fit gr i j hij hj full x y hxy c hc
  cases c with
  | true =>
    refine core hn (d := d) (b := b) (i := i) (j := j) (x := x) (y := y) ⟨bd, rev, tri, anti, isl, fit, hij, hj, full, hxy, fun s k p h1 h2 h3 h4 h5 => ?_⟩
    obtain ⟨u, v⟩ := hc s k p h1 h2 h3 h4 h5
    have q := Vv_s (if k < i then 0 else if k < j then 1 else 2) (by split_ifs <;> omega) s
    exact ⟨fun h => (u h).trans q.1, fun h => (v h).trans q.2⟩
  | false => exact core hn (env_refl hn bd rev tri anti isl fit hij hj full hxy hc)

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H4 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4.sol
