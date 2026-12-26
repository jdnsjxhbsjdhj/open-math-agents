import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Families that jump over a gap have no break, second family

The proof is uniform in `n`.  It is a port of the sibling proof; only classes with two cells in `i, i+1, j, j+1` need a point (`wn`).
1. Only the points with two cells in `i, i+1, j, j+1` and a third cell among these, `k, k+1`, and the first and the
   last cell of each gap are used.  The ranges between these cells are contracted to one slot (`Lay`, `ps`).
2. A direction `d x y` is read as the order of `x` and `y` at each tick (`Zo`): the order is transitive, it flips once in a
   half turn, and it flips only in a slot where one word is constant true and the other is constant false.
3. This leaves 108 layouts and two signs.  For each of them a short propagation certificate (`Tr`, at most 180 steps, one
   split of an order bit) gives a contradiction.  The chain rule for late changes is one of the propagation rules.
   The kernel checks the certificates (`ck`, `ck_ok`).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1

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

def FT : ℕ := 137438953471

lemma FT_tb (t : ℕ) : FT.testBit t = decide (t < 37) := by
  have : FT = 2 ^ 37 - 1 := by norm_num [FT]
  rw [this, Nat.testBit_two_pow_sub_one]

lemma lor_tb (a b t : ℕ) : (Nat.lor a b).testBit t = (a.testBit t || b.testBit t) := Nat.testBit_or ..
lemma land_tb (a b t : ℕ) : (Nat.land a b).testBit t = (a.testBit t && b.testBit t) := Nat.testBit_and ..
lemma xor_tb (a b t : ℕ) : (Nat.xor a b).testBit t = (a.testBit t ^^ b.testBit t) := Nat.testBit_xor ..
lemma shr_tb (a k t : ℕ) : (Nat.shiftRight a k).testBit t = a.testBit (k + t) := Nat.testBit_shiftRight ..
lemma shl_tb (a k t : ℕ) : (Nat.shiftLeft a k).testBit t = (decide (t ≥ k) && a.testBit (t - k)) :=
  Nat.testBit_shiftLeft ..

def cm (x : ℕ) : ℕ := Nat.xor FT (Nat.land x FT)

lemma cm_tb (x t : ℕ) : (cm x).testBit t = true ↔ t < 37 ∧ x.testBit t = false := by
  rw [cm, xor_tb, land_tb, FT_tb]
  by_cases h : t < 37 <;> simp [h]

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
structure Cf (P U D : ℕ) (df im : ℕ → ℕ → Bool) (rm₀ : ℕ) (Z : ℕ → ℕ → ℕ → Bool) (m : ℕ → ℕ)
    (R : ℕ → ℕ → Prop) : Prop where
  mb : ∀ p, m p < 8
  dr : ∀ p q, p < P → q < P → df p q = true → R p q
  rs : ∀ p q, R p q → R q p
  rv : ∀ p q, R p q → ∀ t, t < 37 → Z q p t = !(Z p q t)
  tr : ∀ p q r, R p q → R q r → R p r → ∀ t, t < 37 → Z p q t = true → Z q r t = true → Z p r t = true
  fl : ∀ p q, p < P → q < P → R p q → ∃ e < 36,
    ((∀ t, t < 37 → Z p q t = decide (e < t)) ∧ U.testBit (40 * (8 * p + m p) + e) = true ∧
      D.testBit (40 * (8 * q + m q) + e) = true) ∨
    ((∀ t, t < 37 → Z p q t = decide (t ≤ e)) ∧ D.testBit (40 * (8 * p + m p) + e) = true ∧
      U.testBit (40 * (8 * q + m q) + e) = true)
  ip : ∀ p q, p < P → q < P → im p q = true → 4 ≤ m p → 4 ≤ m q
  i0 : ∀ p, p < P → rm₀.testBit (8 * p + m p) = false

def rd (st i j : ℕ) : ℕ := Nat.land (Nat.shiftRight st (2560 * i + 40 * j)) FT
def wr (st i j x : ℕ) : ℕ := Nat.lor st (Nat.shiftLeft x (2560 * i + 40 * j))

lemma rd_tb (st i j t : ℕ) : (rd st i j).testBit t = true ↔ t < 37 ∧ st.testBit (2560 * i + 40 * j + t) = true := by
  rw [rd, land_tb, shr_tb, FT_tb, Bool.and_eq_true, decide_eq_true_eq, and_comm]

lemma wr_tb {st i j x p q t : ℕ} (hj : j < 64) (hq : q < 64) (hx : ∀ s, x.testBit s = true → s < 37)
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

lemma en_tb {T k t : ℕ} (ht : t < 37) (h : T.testBit (40 * k + t) = true) : (en T k).testBit t = true := by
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

lemma un_tb {T r p c t : ℕ} (ht : t < 37) (hr : r.testBit c = false)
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
variable {P U D : ℕ} {df im : ℕ → ℕ → Bool} {rm₀ : ℕ} {Z : ℕ → ℕ → ℕ → Bool} {m : ℕ → ℕ} {R : ℕ → ℕ → Prop}

/-- The state is true. -/
def Snd (P : ℕ) (R : ℕ → ℕ → Prop) (Z : ℕ → ℕ → ℕ → Bool) (m : ℕ → ℕ) (st rm : ℕ) : Prop :=
  (∀ p q, p < P → q < P → R p q → ∀ t, (rd st p q).testBit t = true → Z p q t = true) ∧
  ∀ p, p < P → rm.testBit (8 * p + m p) = false

def ru (A B : ℕ) : ℕ := cm (Nat.lor (sl A) (sr (Nat.shiftRight B 1)))

lemma ru_tb {A B e : ℕ} (he : e < 36) (h1 : ∀ t, A.testBit t = true → e < t) (h2 : ∀ t, B.testBit t = true → t ≤ e) :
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

lemma nw_lt {X Y t : ℕ} (h : (nw X Y).testBit t = true) : t < 37 := ((cm_tb _ _).mp h).1

lemma nw_up {X Y e t : ℕ} (he : e < 36) (hX : X.testBit e = true) (h : (nw X Y).testBit t = true) : e < t := by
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

lemma oC_ok (C : Cf P U D df im rm₀ Z m R) (hP : P ≤ 64) {i j st rm : ℕ} {k : ℕ → ℕ → Bool} (hi : i < P) (hj : j < P)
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
  have Bt : ∀ t, (rd st j i).testBit t = true → t < 37 ∧ Z i j t = false := by
    intro t ht
    have a := S1 j i hj hi (C.rs _ _ hr) t ht
    have b := ((rd_tb _ _ _ _).mp ht).1
    rw [rv t b] at a
    exact ⟨b, by simpa using a⟩
  have At' : ∀ t, (rd st i j).testBit t = true → t < 37 := fun t ht => ((rd_tb _ _ _ _).mp ht).1
  generalize hX : ru (rd st i j) (rd st j i) = X
  generalize hY : ru (rd st j i) (rd st i j) = Y
  generalize w8 rm i = ri at *
  generalize w8 rm j = rj at *
  -- the conclusion from the two words and the two pairs of slot sets
  have fin : ∀ ri' rj' Fu Fd : ℕ, (∀ s, ri'.testBit s = true → s < 8) → (∀ s, rj'.testBit s = true → s < 8) →
      ri'.testBit (m i) = false → rj'.testBit (m j) = false →
      (((∀ t, t < 37 → Z i j t = decide (e < t)) ∧ Fu.testBit e = true) ∨
        ((∀ t, t < 37 → Z i j t = decide (t ≤ e)) ∧ Fd.testBit e = true)) →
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
  have l37 : e < 37 := by omega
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

lemma oT_ok (C : Cf P U D df im rm₀ Z m R) (hP : P ≤ 64) {i j l st rm : ℕ} (hi : i < P) (hj : j < P) (hl : l < P)
    (h1 : R i j) (h2 : R j l) (h3 : R i l) (S : Snd P R Z m st rm) : Snd P R Z m (oT i j l st) rm := by
  refine ⟨?_, S.2⟩
  have b : ∀ a c d f s, (Nat.land (rd st a c) (rd st d f)).testBit s = true → s < 37 := by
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

/-- One step of a certificate, 24 bits. -/
def stp (P U D : ℕ) (df im : ℕ → ℕ → Bool) (c st rm : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  (fun o i j l => Nat.blt i P && (Nat.blt j P && (
    bif Nat.beq o 0 then df i j && oC U D i j st rm k else
    bif Nat.beq o 1 then Nat.blt l P && (df i j && (df j l && (df i l && k (oT i j l st) rm))) else
    bif Nat.beq o 2 then im j i && (Nat.beq (Nat.land (w8 rm j) 15) 15 && k st (aw rm i 15)) else
    im i j && (Nat.beq (Nat.land (w8 rm j) 240) 240 && k st (aw rm i 240)))))
  (f6 c 0) (f6 c 6) (f6 c 12) (f6 c 18)

lemma mask_lt (x n s : ℕ) (hx : x < 2 ^ n) (h : x.testBit s = true) : s < n := by
  by_contra g
  rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp g)))] at h
  cases h

lemma t15 : ∀ c < 8, (15 : ℕ).testBit c = decide (c < 4) := by decide
lemma t240 : ∀ c < 8, (240 : ℕ).testBit c = decide (4 ≤ c) := by decide

lemma stp_ok (C : Cf P U D df im rm₀ Z m R) (hP : P ≤ 64) {c st rm : ℕ} {k : ℕ → ℕ → Bool}
    (S : Snd P R Z m st rm) (h : stp P U D df im c st rm k = true) :
    ∃ st' rm', Snd P R Z m st' rm' ∧ k st' rm' = true := by
  unfold stp at h
  generalize f6 c 0 = o at h
  generalize f6 c 6 = i at h
  generalize f6 c 12 = j at h
  generalize f6 c 18 = l at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at h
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

def run (P U D : ℕ) (df im : ℕ → ℕ → Bool) (n : ℕ) : ℕ → ℕ → ℕ → (ℕ → ℕ → Bool) → Bool :=
  Nat.rec (fun _ st rm k => k st rm) (fun _ f c st rm k =>
    stp P U D df im c st rm fun st rm => frc st fun st => frc rm fun rm => f (Nat.shiftRight c 24) st rm k) n

lemma run_ok (C : Cf P U D df im rm₀ Z m R) (hP : P ≤ 64) {k : ℕ → ℕ → Bool} : ∀ (n c st rm : ℕ),
    Snd P R Z m st rm → run P U D df im n c st rm k = true →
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

def ck (P U D : ℕ) (df im : ℕ → ℕ → Bool) : Tr → ℕ → ℕ → Bool
  | .L n c i j, st, rm => run P U D df im n c st rm fun st _ =>
      Nat.blt i P && (Nat.blt j P && (df i j && !Nat.beq (Nat.land (rd st i j) (rd st j i)) 0))
  | .X n c i j t a b, st, rm => run P U D df im n c st rm fun st rm =>
      Nat.blt i P && (Nat.blt j P && (df i j && (Nat.blt t 37 &&
        (ck P U D df im a (wr st i j (Nat.shiftLeft 1 t)) rm && ck P U D df im b (wr st j i (Nat.shiftLeft 1 t)) rm))))

lemma bit_tb {t s : ℕ} (h : (Nat.shiftLeft 1 t).testBit s = true) : s = t := by
  rw [shl_tb, one_tb, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h; omega

lemma ck_ok (C : Cf P U D df im rm₀ Z m R) (hP : P ≤ 64) : ∀ (T : Tr) (st rm : ℕ),
    Snd P R Z m st rm → ck P U D df im T st rm = true → False := by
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

lemma hs_tb {a t : ℕ} (ht : t < 37) : (hs a).testBit t = decide (a ≤ t) := by
  rw [hs, land_tb, shl_tb, FT_tb, FT_tb]
  by_cases h : a ≤ t <;> simp [h] <;> omega

def p1 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 4 + 3 + 2 * (c % 2) else 3 * ei q 4 + 2 + c % 2
def p2 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 8 + 3 + 2 * (c / 2 % 2) else 3 * ei q 8 + 2 + c / 2 % 2
def p3 (q c : ℕ) : ℕ := bif b1 q 1 then 1 else 3 * ei q 12 + 2 + c / 4 % 2

/-- Word number `c` of the code `q` on the ticks `0 .. 36`. -/
def wd (q c : ℕ) : ℕ :=
  Nat.xor (bif b1 q 0 then FT else 0) (Nat.xor (hs (p1 q c)) (Nat.xor (hs (p2 q c)) (hs (p3 q c))))

lemma wd_tb {q c t : ℕ} (ht : t < 37) : (wd q c).testBit t =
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
def SL (Z f : ℕ) : ℕ := bits (sf Z f) 36

def aj (S a b : ℕ) : Bool := Nat.beq (a + 2) b && (Nat.beq (a % 3) 0 && !b1 S a)

/-- Word number `c` of the code `q` is not possible. -/
def bad (S q c : ℕ) : Bool :=
  bif b1 q 1 then Nat.ble 4 c else
  (Nat.beq (fg q) 1 && Nat.ble 4 c) || ((Nat.beq (fg q) 2 && Nat.blt c 4) ||
    ((aj S (p1 q c) (p2 q c) || aj S (p2 q c) (p1 q c)) || ((aj S (p1 q c) (p3 q c) || aj S (p3 q c) (p1 q c)) ||
      (aj S (p2 q c) (p3 q c) || aj S (p3 q c) (p2 q c)))))

def M1 : ℕ := bits (fun t => !Nat.beq (t % 3) 2) 37
def M2 : ℕ := bits (fun t => Nat.beq (t % 3) 2 || Nat.blt t 2) 37
def mk (q : ℕ) : ℕ := bif b1 q 1 then M2 else M1

/-- The points `p`, `q` have different words. -/
def df (Q p q : ℕ) : Bool :=
  !Nat.beq (Nat.land (Nat.land (Nat.xor (wd (cd Q p) 0) (wd (cd Q q) 0)) (mk (cd Q p))) (mk (cd Q q))) 0

lemma mk_tb {q c t : ℕ} (hc : c < 8) (h : (mk q).testBit t = true) : t < 37 ∧ (wd q c).testBit t = (wd q 0).testBit t := by
  have ht : t < 37 := by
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

/-- Chain rule: a late change of `p` forces a late change of `q`. -/
def im (Z Q p q : ℕ) : Bool := (fun a b =>
  Nat.beq (Nat.land a 4083) (Nat.land b 4083) && (!b1 a 1 && (!b1 b 1 && (Nat.beq (ei a 4) (ei b 4) &&
    (Nat.beq (ei a 8) (ei b 8) && (Bool.xor (b1 a 0) (!b1 b 0) && (Nat.ble (ei a 12) (ei b 12) &&
      (Nat.blt (ei b 12) Z && ((Nat.blt (ei a 4) (ei a 12) || Nat.blt (ei b 12) (ei a 4)) &&
        ((Nat.blt (ei a 8) (ei a 12) || Nat.blt (ei b 12) (ei a 8)) &&
          (Nat.blt (ei a 4) (ei a 8) && Nat.blt (ei a 8) Z)))))))))))
  (cd Q p) (cd Q q)

/-- The code `q` belongs to a point that exists. -/
def wn (i j e : ℕ) : Bool := (Nat.beq e i || Nat.beq e (i + 1)) || (Nat.beq e j || Nat.beq e (j + 1))

def okc (Z i j k : ℕ) (s : Bool) (q : ℕ) : Bool :=
  bif b1 q 1 then Nat.beq (ei q 4) i && Nat.beq (ei q 8) j else
  bif Nat.beq (fg q) 0 then Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) && (wn i j (ei q 4) && wn i j (ei q 8)))))) else
  Bool.xor (b1 q 0) (!s) && (Nat.beq (ei q 4) (i + 1) && (Nat.beq (ei q 8) j &&
    ((Nat.beq (fg q) 1 && Nat.beq (ei q 12) k) || (Nat.beq (fg q) 2 && Nat.beq (ei q 12) (k + 1)))))

def ckA (Z f i j k : ℕ) (s : Bool) (P Q : ℕ) (T : Tr) : Bool :=
  Nat.ble P 64 && (allb P (fun p => okc Z i j k s (cd Q p)) &&
  frc (SL Z f) fun S => frc (tab (fun k => us S (wd (cd Q (k / 8)) (k % 8))) (8 * P)) fun U =>
  frc (tab (fun k => us S (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)) fun D =>
  frc (bits (fun k => bad S (cd Q (k / 8)) (k % 8)) (8 * P)) fun rm => ck P U D (df Q) (im Z Q) T 0 rm)

/-! ## Contraction -/

/-- `Z` active cells `κ 0 < κ 1 < ..`; bit `e` of `f` allows other cells between `κ e` and `κ (e+1)`. -/
structure Lay (n Z f : ℕ) (κ : ℕ → ℕ) : Prop where
  z0 : 0 < Z
  z1 : Z ≤ 12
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

lemma SL_tb (t : ℕ) (ht : t < 36) : (SL Z f).testBit t = sf Z f t := by
  rw [SL, bits_tb, decide_eq_true ht]; rfl

lemma ps_zero (Y : Lay n Z f κ) {t : ℕ} (ht : t < 36) (h : (SL Z f).testBit t = false) : ps n Z κ (t + 1) = ps n Z κ t := by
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

lemma Mm.rd (Y : Lay n Z f κ) {S q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S κ q g m) {t : ℕ} (ht : t < 37) :
    g (ps n Z κ t) = (wd q m).testBit t := by
  have b : ps n Z κ t ≤ 2 * n - 1 := by
    have := ps_mono Y (show t ≤ 36 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 36 by have := Y.z1; omega)] at this
  rw [wd_tb ht, M.ds _ b, decide_eq_decide.mpr (ps_ct Y M.c1 t), decide_eq_decide.mpr (ps_ct Y M.c2 t),
    decide_eq_decide.mpr (ps_ct Y M.c3 t)]

lemma Mm.sl (Y : Lay n Z f κ) {S q m : ℕ} {g : ℕ → Bool} (M : Mm n Z S κ q g m) {e d : ℕ} (he : e < 36)
    (h1 : ps n Z κ e ≤ d) (h2 : d < ps n Z κ (e + 1)) :
    g d = (wd q m).testBit e ∧ g (d + 1) = (wd q m).testBit (e + 1) := by
  have b : ps n Z κ (e + 1) ≤ 2 * n - 1 := by
    have := ps_mono Y (show e + 1 ≤ 36 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 36 by have := Y.z1; omega)] at this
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
    {s : Bool} {u v k : ℕ} (full : ∀ k, k < n - 1 → k ≠ u → k ≠ v → ∃ x, Wc n (b x) s u v k) (huv : u < v) (hv : v < n - 1) {x : Fin N} (hx : Wc n (b x) s u v k)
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
    obtain ⟨z, hz⟩ := full (k + j) (by omega) (by omega) (by omega)
    have := ih z (by omega) (by omega) (by omega) hz
    have hy' : Wc n (b y) s u v (k + j + 1) := hy
    have g1 : k + j + 1 < n - 1 := by omega
    have g2 : u ≠ k + j := by omega
    have g3 : u ≠ k + j + 1 := by omega
    have g4 : v ≠ k + j := by omega
    have g5 : v ≠ k + j + 1 := by omega
    exact step bd rev anti isl fit hz hy' g1 g2 g3 g4 g5 this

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
    {i j k : ℕ} (hij : i + 1 < j) (hj : j < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ∃ x, Wc n (b x) s u v k) {x y p q : Fin N} {s : Bool}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))
    (hp : Wc n (b p) s (i + 1) j k) (hq : Wc n (b q) s (i + 1) j (k + 1))
    (ep : b p (2 * k + 2) ≠ b p (2 * k + 1)) (eq : b q (2 * (k + 1) + 2) = b q (2 * (k + 1) + 1))
    {A B C : ℕ} (hA : A + 1 < Z) (hB : B + 1 < Z) (hC : C + 1 < Z)
    (kA : κ A = i ∧ κ (A + 1) = i + 1) (kB : κ B = j ∧ κ (B + 1) = j + 1) (kC : κ C = k ∧ κ (C + 1) = k + 1)
    (nC : C + 1 < A ∨ (A + 1 < C ∧ C + 1 < B) ∨ B + 1 < C) (AB : A + 1 < B)
    {P Q : ℕ} {T : Tr} (h : ckA Z f A B C s P Q T = true) : False := by
  have wnk : ∀ e, wn A B e = true → κ e = i ∨ κ e = i + 1 ∨ κ e = j ∨ κ e = j + 1 := by
    intro e he
    simp only [wn, Bool.or_eq_true, Nat.beq_eq] at he
    rcases he with (rfl | rfl) | (rfl | rfl)
    · exact Or.inl kA.1
    · exact Or.inr (Or.inl kA.2)
    · exact Or.inr (Or.inr (Or.inl kB.1))
    · exact Or.inr (Or.inr (Or.inr kB.2))
  have ex : ∀ r, okc Z A B C s r = true → ∃ z m, Mm n Z (SL Z f) κ r (b z) m := by
    intro r hr
    unfold okc at hr
    cases t1 : b1 r 1 with
    | true =>
      rw [t1, cond_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hr
      obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
      cases t0 : b1 r 0 with
      | true =>
        exact ⟨x, mm_x Y (i := i) (j := j) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1) (by rw [hr.1]; exact kA.2)
          (by rw [hr.2]; exact kB.1) (by rw [hr.2]; exact kB.2) hj (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
          (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x) (anti x 0)⟩
      | false =>
        exact ⟨y, mm_x Y (i := i) (j := j) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1) (by rw [hr.1]; exact kA.2)
          (by rw [hr.2]; exact kB.1) (by rw [hr.2]; exact kB.2) hj (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
          (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y) (anti y 0)⟩
    | false =>
      rw [t1, cond_false] at hr
      cases t2 : Nat.beq (fg r) 0 with
      | true =>
        rw [t2, cond_true] at hr
        simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at hr
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
        have t2 := Nat.eq_of_beq_eq_true t2
        have T1 := Y.top h2
        have T2 := Y.top h3
        obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4) (Y.ne h3 h2 h5) (wnk _ h6) (wnk _ h7)
        exact ⟨z, mm_std Y t1 (by omega) h2 h3 (by omega) h4 h5 hz (isl z) (by omega) (by omega)⟩
      | false =>
        rw [t2, cond_false] at hr
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hr
        obtain ⟨h0, h1, h2, h3⟩ := hr
        have h0 : b1 r 0 = s := by revert h0; cases b1 r 0 <;> cases s <;> decide
        rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · refine ⟨p, mm_std Y t1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ (isl p) ?_ (by omega)⟩
          · rw [h0, h1, h2, h4, kA.2, kB.1, kC.1]; exact hp
          · intro _; rw [h4, kC.1]; exact ep
        · refine ⟨q, mm_std Y t1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ (isl q) (by omega) ?_⟩
          · rw [h0, h1, h2, h4, kA.2, kB.1, kC.2]; exact hq
          · intro _; rw [h4, kC.2]; exact eq
  rw [ckA, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨hP, hQ, h⟩ := h
  have hQ := allb_spec hQ
  have wok : ∀ r, okc Z A B C s r = true → b1 r 1 = false → (κ (ei r 4) = i ∨ κ (ei r 4) = i + 1 ∨ κ (ei r 4) = j ∨ κ (ei r 4) = j + 1) ∧
      (κ (ei r 8) = i ∨ κ (ei r 8) = i + 1 ∨ κ (ei r 8) = j ∨ κ (ei r 8) = j + 1) := by
    intro r hr t1
    unfold okc at hr
    rw [t1, cond_false] at hr
    cases t2 : Nat.beq (fg r) 0 with
    | true =>
      rw [t2, cond_true] at hr
      simp only [Bool.and_eq_true] at hr
      exact ⟨wnk _ hr.2.2.2.2.2.1, wnk _ hr.2.2.2.2.2.2⟩
    | false =>
      rw [t2, cond_false] at hr
      simp only [Bool.and_eq_true, Nat.beq_eq] at hr
      rw [hr.2.1, hr.2.2.1]
      exact ⟨Or.inr (Or.inl kA.2), Or.inr (Or.inr (Or.inl kB.1))⟩
  have pick : ∀ u, ∃ z m, m < 8 ∧ (u < P → Mm n Z (SL Z f) κ (cd Q u) (b z) m) := by
    intro u
    by_cases g : u < P
    · obtain ⟨z, m, M⟩ := ex _ (hQ u g)
      exact ⟨z, m, M.lt, fun _ => M⟩
    · exact ⟨x, 0, by omega, fun h => absurd h g⟩
  choose pt m m8 M using pick
  have Z36 : 3 * Z ≤ 36 := by have := Y.z1; omega
  have top : ps n Z κ 36 = 2 * n - 1 := ps_top Y Z36
  have le : ∀ t, t < 37 → ps n Z κ t ≤ 2 * n - 1 := by
    intro t ht; rw [← top]; exact ps_mono Y (by omega)
  -- a direction gives a slot
  have slot : ∀ e₀ < 2 * n - 1, ∃ e < 36, ps n Z κ e ≤ e₀ ∧ e₀ < ps n Z κ (e + 1) := by
    intro e₀ he
    by_contra g
    push_neg at g
    have : ∀ e, e ≤ 36 → ps n Z κ e ≤ e₀ := by
      intro e
      induction e with
      | zero => intro _; rw [ps_0]; omega
      | succ e ih => intro h; exact g e (by omega) (ih (by omega))
    have := this 36 le_rfl
    omega
  have dm : ∀ u, (8 * u + m u) / 8 = u ∧ (8 * u + m u) % 8 = m u := by
    intro u; have := m8 u; constructor <;> omega
  have main : ∀ u v, u < P → v < P → pt u ≠ pt v → d (pt u) (pt v) < 2 * n - 1 → ∃ e < 36,
      (∀ t, t < 37 → Zo (2 * n - 1) (d (pt u) (pt v)) (ps n Z κ t) = decide (e < t)) ∧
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
  refine ck_ok (P := P) (rm₀ := bits (fun k => bad (SL Z f) (cd Q (k / 8)) (k % 8)) (8 * P))
    (Z := fun u v t => Zo (2 * n - 1) (d (pt u) (pt v)) (ps n Z κ t)) (m := m) (R := fun u v => pt u ≠ pt v)
    ?_ hP T 0 _ ?_ h
  · refine ⟨m8, ?_, fun u v h => h.symm, ?_, ?_, ?_, ?_, ?_⟩
    · intro u v hu hv hd he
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
      simp only [im, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hi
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
      refine chain bd rev anti isl fit (fun k h1 h2 h3 => full _ _ _ k (Y.inj i10 i11) (by omega) h1 h2 h3 W.1 W.2) (Y.inj i10 i11) (by omega) w1 h4 r _ (by omega) ?_ ?_ w2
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
  · refine ⟨fun u v _ _ _ t ht => ?_, fun u hu => ?_⟩
    · have := ((rd_tb _ _ _ _).mp ht).2
      rw [Nat.zero_testBit] at this; cases this
    · rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]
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

lemma lay_of {n f : ℕ} {l : List ℕ} (h : 0 < l.length ∧ l.length ≤ 12) (g : Gd l f) (h0 : l.getD 0 0 = 0)
    (h1 : l.getD (l.length - 1) 0 + 2 = n) : Lay n l.length f (fun e => l.getD e 0) :=
  ⟨h.1, h.2, h0, h1, Gd_ok l f g⟩

lemma gapO {lo hi : ℕ} (h : lo ≤ hi) : hi = lo ∨ hi = lo + 1 ∨ lo + 2 ≤ hi := by omega


lemma g_0 :
    ckA 6 0 2 4 0 false 16 0x1438432004340422542005315430052104231531152154215321532005301530 (.X 22 0x81c000a1c00091c000e24000b1c00022c000238000b38000f38000130000224000c34000c10000b1c000a1c00091c00081c00060c00050c00040c0002000001000 0 1 4 (.L 6 0xb1c00091c00022c0002240002000001000 7 11) (.L 10 0xa1c00081c00062830060c00052030050c00040c000c100001300001000 7 10)) = true ∧
    ckA 6 0 2 4 0 true 17 0x5310435543115311439542153214321053004220520042315301520543054205320 (.X 24 0x72000071800073800072c000e24000b24000a2400054000053c00073800072c000d28000b28000c24000b24000a240007200007180005080005040004000003000002000001000 0 1 13 (.L 12 0x72c000720000b28000420300400000d280002000010342005400005080005040001000 11 7) (.L 7 0x7200007180004203004000003183003000001000 8 7)) = true ∧
    ckA 7 0 2 4 0 false 24 0x53105216521642115311521542153210530043404220520042365306430652064201530152054301438542053204320 (.X 40 0xb20000b5c000b58000b28000a10000b24000910000808000b1c000708000400000200000100000b5c000d54000b58000d50001544001444001340001240001140000b28000d3c000b24000d38000b20000d30000b1c000a100009100008080007080006040005040004040002040003000002000001000 1 2 12 (.L 17 0xd54000d50000d3c00154400144400063c300604001140000404001340000a1000174c200b5c000b28000b200008080002040 21 13) (.L 16 0xb5c000b5800135c301340001258301240001140001444000d50000d3c000d3000063c3006040005303005040002040 23 11)) = true ∧
    ckA 7 0 2 4 0 true 23 0x5310435643154316521642115311439542153214321053004220520042365306520642015301520543054205320 (.X 36 0xa48000a2c000a24000a5000144c001238000a44001138001330000e30000d30000858000a50000854000a48000a4400144c001238001138001034000e34000f30000e30000d3000081c000a2c000818000a240008140007080006040005040004000003000002000001000 0 1 13 (.L 17 0xa48000a2c00123800042c300400000e3400020000103400070800164020085800081c0008180008140006040005040001000 18 10) (.L 7 0xa2c000a2400042c3004000003243003000001000 11 10)) = true ∧
    ckA 8 64 2 4 0 false 28 0x1438432065201530153175200531743074200423753053206530542064206521543064305321052115215421642104347421752105300422 (.X 40 0x1648001548001220001244001348001448001938000d4c200e34000f2c000a50200b28001a38001a2c001a40000918001a6c001a3800103800193800106000095c00164800154800144800134800122000124400102c000f2c000e34000630000b2800091c00081c0006140004000003000002000001000 7 8 3 (.L 19 0x200000300000100000c0820063000050c20061400180430106000091800102c00095c000f2c00155c20154800113c30124400122000081c0 0 2) (.L 20 0x1648001244001958201938000f44200f2c00103800102c001060000160200100000200000300000c0820063000050c20061400091800091c00081c0 18 22)) = true ∧
    ckA 8 64 2 4 0 true 29 0x5317431043575217421643154316521642115311439542153214321753005307520042205200423742065306520642015301520543054205320 (.X 38 0xb64000b34000b28000b6c000b6000176c20175800154400146020144400163c00113c00103c000970000b6c000968000b64000b6000175800154400144400134000114000123c00113c00103c000938000b34000930000b280009200007080006040005040004000003000002000001000 0 1 13 (.L 21 0xb64000b34001564201544000434300400001140000200001340000708001c4c200970000e1c3009380009300009200006302006040005202005040001000 25 11) (.L 7 0xb34000b280004343004000003283003000001000 13 11)) = true ∧
    ckA 7 0 2 5 0 false 21 0x453015384630632053204620452016211631462163216520062165300631052316306521053406300522 (.X 31 0x814000614000914000938000f3800103800071400144800141c00121c00032c00144000104c00124400093c00113c001110000938001038000f38000d28000c28000b280009140008140007140006140004040003000002000001000 1 4 4 (.L 11 0x814000614000d20300d28000c18300c28000b2800032c0003000001000004040 5 8) (.L 8 0x71400091400121c00093c00124400113c0011100004040 5 7)) = true ∧
    ckA 7 0 2 5 0 true 22 0x631053565316521163146216321453115394521532106300522062065300523652046301630462016206320 (.X 29 0x928000920001030000948000c48000c2c00065400065000103000094c000e4c000948001048000c4800113c00103c000e2c000d2c000c2c00092800092000061c00041c0006140002140004000003000002000001000 0 2 13 (.L 15 0x94800092800104800032830030000103c00040000113c00041c00154420065400061c0006140002140002000 18 9) (.L 7 0x9280009200003283003000001203001000002000 10 9)) = true ∧
    ckA 8 0 2 5 0 false 29 0x6310621762175216521163146211621632106300534052206200523763075306530762075206520463016304620162063204530153845205320 (.X 44 0xf70000f6c000f38000f2c000f28000b24000a24000604000124000100000f70001168000f6c001164001a60001660001960001750001650001550000f3800114c000f3400080c001148000f2c001140000f28000604000e30000830000d30000330000b24000624000a240001240008100007100006100005100003000002000001000 4 6 13 (.L 20 0x116800116400114c001a6000196000074c300710001660000810001650000830001750000e30001c5c200f70000f38000f2c000b240006240006100 26 17) (.L 17 0xf70000f6c00177030175000156c30155000165000166000196000116400114c00114000074c3007100005403005100006100 28 15)) = true ∧
    ckA 8 0 2 5 0 true 28 0x631053575316531762175216521163146216321453115394521532106300522062005237630653076207520652046301630462016206320 (.X 40 0xc5c000c34000c2c000c5800175400165400133c000f54000f38000a6c000c64000a68000c5c000c5800133c001960001160001754001354001654000f54001448001348001138001038000f38000a24000c34000a1c000c2c000a180009200004200007140002140006140004000003000002000001000 0 2 13 (.L 20 0xc5c000c34001754000334300300001354000400001348000420001448000920001b50200a6c000a24000a1c000a180007140006140002140002000 23 12) (.L 7 0xc34000c2c00033430030000012c3001000002000 13 12)) = true ∧
    ckA 9 128 2 5 0 false 35 0x6318621062185217621752165211631462116216321863006300534862005220620052385207630853075306530762075206520463016304620162063204530153845205320 (.X 46 0x118800118000115c001150001140000b24000a40200a2400060400012400010000118800138400118000137c001e70001a70001d70001b60001a6000196000115c00135800113800080c001354001150001348001140000604000f30000830000d38200d30000330000b24000624000a240001240008100007100006100005100003000002000001000 4 6 13 (.L 24 0x138400137c001358001e84201e70001d7c201d70000758300710001a70000810001a60000830001b60000f3000226c20118800173c30115c001150000b50200b240006240006100 33 19) (.L 18 0x1188001180001b88301b60001980301960001a60001a70001d70001f7430137c0013580013480007583007100005483005100006100 34 17)) = true ∧
    ckA 9 128 2 5 0 true 34 0x631053586218521853175316531762175216521163146216321453115394521532186300630862005220620052385207630653076207520652046301630462016206320 (.X 42 0xd7c000d3c000d30000d78001a60001978201960001648001260001244000b84000d74000b80000d7c000d78001648001c74201c6c00146c001a60001660001960001260001754001654001444001344001244000b40000d3c000b38000d30000b280009200004200007140002140006140004000003000002000001000 0 2 13 (.L 24 0xd7c000d3c001a7c201a6000033c30030000166000040000165400042000175400092000215c200b84001024300b40000b38000b280007382007140006282006140002140002000 31 13) (.L 7 0xd3c000d3000033c3003000001303001000002000 15 13)) = true ∧
    ckA 8 16 2 6 0 false 26 0x47211721463007304720163863204620063447300721062307317320173073211731763056305730062257217621572076205620 (.X 34 0xe3c000e34000200000718000e2000081c000e04000100001200201348001928000a6000171c20174c000e20000558000c54000204000e0400135000134800054400081c000c40000e3c000e34000c2c000a2400081800071800050c00040c0002000001000 3 4 19 (.L 13 0xe04000e20000204000818001508200c54001018200c40000c2c00162c20055800050c00040c0 1 14) (.L 9 0xe3c000e3400183c300a60000934300a2400192800046430040c0 15 14)) = true ∧
    ckA 8 16 2 6 0 true 27 0x73106357631572156217621173147217321563146311639462163210730062207205730763006235720762047301730472017207320 (.X 31 0xb30000b28001758000b54001654000e58200e34000768000764001758000b60001160000b54001754001654001448001348001044201034000f34000e34000b30000b280007200009200007140006140004000003000002000001000 0 2 13 (.L 18 0xb54000b3000175400033030030000135c201348000400001448000910300920001a502007680007200007140006140002182002000 21 11) (.L 7 0xb30000b280003303003000001283001000002000 12 11)) = true ∧
    ckA 9 16 2 6 0 false 32 0x16381730472073204730463007318720072157205620472117211731732187308630762006238620632046200634073057218621563076305730062276218721 (.X 50 0x1034001934001834001734000f34000d30001010000f10001838000e3000051000050c001654000e54001a14200b68000a54200b28001f2c001e70001d70001c6c001638001838000b68001034000f34001934001834001734001654000e54001444001344001244001010000f10000510000e30000d30000b2800090800080800060800070400060400050c00040c0002000001000 1 7 19 (.L 18 0x183400103400183800101000163800040c001d58201d70001b0c201c6c001e700008782008080006080002000006040001000007040 13 24) (.L 9 0x173400193400135c3013440012643012440014440007503007040 13 23)) = true ∧
    ckA 9 16 2 6 0 true 33 0x73106358631763187215721862156217621173147217321563146311639462163210730062207200623873057307630872057208620762047301730472017207320 (.X 42 0xe70000e3c000e34000e68001c60001a60001b64001960001164201140000c80000e78000c7c000e70000e68001b64001e74001474001c60001b60001a60001960001754001654001350201340001240001140000c2c000e3c000c20000e34000c18000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 23 0xe70000e3c001c6000033c300300001b6000040000166c201654000a10300a24001754000b2400205c200c80000c2c000c20000c1800081400061400071400021c2002000 28 14) (.L 7 0xe3c000e3400033c3003000001343001000002000 15 14)) = true ∧
    ckA 10 272 2 6 0 false 40 0x731972107219621872157218621762117314721172173219730073006349720062207200623962087305730963086307630872057208620562076204730173047201720732056304630163846206320 (.X 48 0x159c00159400156c001560001550000e28000c50200c28000d2c000b2800012c20010000159c001798001594001790002380002280002180001f70001e70001d7000156c001768001544001210001764001560001758001550000d2c00133c00123c00104420103c00043c000e28000d28000c28000b280009140008140007140006140003102003000002000001000 5 7 13 (.L 27 0x1798001790001768002398202380002190202180000868300814002280000914001e88201e7000122430123c001f7000133c00277c20159c001b4c30156c001560000e60200e28000d280007342007140 38 23) (.L 19 0x159c001594001f9c301f70001d94301d70001e700022783022800021800024843017900017680017580008683008140006583006140007140 39 21)) = true ∧
    ckA 10 272 2 6 0 true 39 0x963197210730163987304730072047200622962176305730173147217321872057208620762057218721862156217621172046319720063597309620073106236321462156318631763173201730 (.X 48 0x1e94001e90001e80002678001e7400039820030800123c00117420113c00040800134000103c000d10200634000540200614002678001e94001e90002318002270002104001e8000017c001340001e74001c6c001a6000196000175000165000155000133c00123c00113c00103c000138000634000c1c000b1c000a1c00091c00081c0006140004080003080001000 0 1 6 (.L 24 0x81c000c1c00091c001a20301a6000173020175000152420155000196000165000136430133c001f5820017c00123c000138002548301e94002038201e80001e900000903001000 7 8) (.L 16 0xa1c000c1c00091c002228202270001730201750001524201550001c6c00165000216c202104001f5820017c0001000 7 10)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a000m : ckA 6 0 2 4 0 false 16 0x1438432004340422542005315430052104231531152154215321532005301530 (.X 22 0x81c000a1c00091c000e24000b1c00022c000238000b38000f38000130000224000c34000c10000b1c000a1c00091c00081c00060c00050c00040c0002000001000 0 1 4 (.L 6 0xb1c00091c00022c0002240002000001000 7 11) (.L 10 0xa1c00081c00062830060c00052030050c00040c000c100001300001000 7 10)) = true := g_0.1
lemma c_a000p : ckA 6 0 2 4 0 true 17 0x5310435543115311439542153214321053004220520042315301520543054205320 (.X 24 0x72000071800073800072c000e24000b24000a2400054000053c00073800072c000d28000b28000c24000b24000a240007200007180005080005040004000003000002000001000 0 1 13 (.L 12 0x72c000720000b28000420300400000d280002000010342005400005080005040001000 11 7) (.L 7 0x7200007180004203004000003183003000001000 8 7)) = true := g_0.2.1
lemma c_a001m : ckA 7 0 2 4 0 false 24 0x53105216521642115311521542153210530043404220520042365306430652064201530152054301438542053204320 (.X 40 0xb20000b5c000b58000b28000a10000b24000910000808000b1c000708000400000200000100000b5c000d54000b58000d50001544001444001340001240001140000b28000d3c000b24000d38000b20000d30000b1c000a100009100008080007080006040005040004040002040003000002000001000 1 2 12 (.L 17 0xd54000d50000d3c00154400144400063c300604001140000404001340000a1000174c200b5c000b28000b200008080002040 21 13) (.L 16 0xb5c000b5800135c301340001258301240001140001444000d50000d3c000d3000063c3006040005303005040002040 23 11)) = true := g_0.2.2.1
lemma c_a001p : ckA 7 0 2 4 0 true 23 0x5310435643154316521642115311439542153214321053004220520042365306520642015301520543054205320 (.X 36 0xa48000a2c000a24000a5000144c001238000a44001138001330000e30000d30000858000a50000854000a48000a4400144c001238001138001034000e34000f30000e30000d3000081c000a2c000818000a240008140007080006040005040004000003000002000001000 0 1 13 (.L 17 0xa48000a2c00123800042c300400000e3400020000103400070800164020085800081c0008180008140006040005040001000 18 10) (.L 7 0xa2c000a2400042c3004000003243003000001000 11 10)) = true := g_0.2.2.2.1
lemma c_a002m : ckA 8 64 2 4 0 false 28 0x1438432065201530153175200531743074200423753053206530542064206521543064305321052115215421642104347421752105300422 (.X 40 0x1648001548001220001244001348001448001938000d4c200e34000f2c000a50200b28001a38001a2c001a40000918001a6c001a3800103800193800106000095c00164800154800144800134800122000124400102c000f2c000e34000630000b2800091c00081c0006140004000003000002000001000 7 8 3 (.L 19 0x200000300000100000c0820063000050c20061400180430106000091800102c00095c000f2c00155c20154800113c30124400122000081c0 0 2) (.L 20 0x1648001244001958201938000f44200f2c00103800102c001060000160200100000200000300000c0820063000050c20061400091800091c00081c0 18 22)) = true := g_0.2.2.2.2.1
lemma c_a002p : ckA 8 64 2 4 0 true 29 0x5317431043575217421643154316521642115311439542153214321753005307520042205200423742065306520642015301520543054205320 (.X 38 0xb64000b34000b28000b6c000b6000176c20175800154400146020144400163c00113c00103c000970000b6c000968000b64000b6000175800154400144400134000114000123c00113c00103c000938000b34000930000b280009200007080006040005040004000003000002000001000 0 1 13 (.L 21 0xb64000b34001564201544000434300400001140000200001340000708001c4c200970000e1c3009380009300009200006302006040005202005040001000 25 11) (.L 7 0xb34000b280004343004000003283003000001000 13 11)) = true := g_0.2.2.2.2.2.1
lemma c_a010m : ckA 7 0 2 5 0 false 21 0x453015384630632053204620452016211631462163216520062165300631052316306521053406300522 (.X 31 0x814000614000914000938000f3800103800071400144800141c00121c00032c00144000104c00124400093c00113c001110000938001038000f38000d28000c28000b280009140008140007140006140004040003000002000001000 1 4 4 (.L 11 0x814000614000d20300d28000c18300c28000b2800032c0003000001000004040 5 8) (.L 8 0x71400091400121c00093c00124400113c0011100004040 5 7)) = true := g_0.2.2.2.2.2.2.1
lemma c_a010p : ckA 7 0 2 5 0 true 22 0x631053565316521163146216321453115394521532106300522062065300523652046301630462016206320 (.X 29 0x928000920001030000948000c48000c2c00065400065000103000094c000e4c000948001048000c4800113c00103c000e2c000d2c000c2c00092800092000061c00041c0006140002140004000003000002000001000 0 2 13 (.L 15 0x94800092800104800032830030000103c00040000113c00041c00154420065400061c0006140002140002000 18 9) (.L 7 0x9280009200003283003000001203001000002000 10 9)) = true := g_0.2.2.2.2.2.2.2.1
lemma c_a011m : ckA 8 0 2 5 0 false 29 0x6310621762175216521163146211621632106300534052206200523763075306530762075206520463016304620162063204530153845205320 (.X 44 0xf70000f6c000f38000f2c000f28000b24000a24000604000124000100000f70001168000f6c001164001a60001660001960001750001650001550000f3800114c000f3400080c001148000f2c001140000f28000604000e30000830000d30000330000b24000624000a240001240008100007100006100005100003000002000001000 4 6 13 (.L 20 0x116800116400114c001a6000196000074c300710001660000810001650000830001750000e30001c5c200f70000f38000f2c000b240006240006100 26 17) (.L 17 0xf70000f6c00177030175000156c30155000165000166000196000116400114c00114000074c3007100005403005100006100 28 15)) = true := g_0.2.2.2.2.2.2.2.2.1
lemma c_a011p : ckA 8 0 2 5 0 true 28 0x631053575316531762175216521163146216321453115394521532106300522062005237630653076207520652046301630462016206320 (.X 40 0xc5c000c34000c2c000c5800175400165400133c000f54000f38000a6c000c64000a68000c5c000c5800133c001960001160001754001354001654000f54001448001348001138001038000f38000a24000c34000a1c000c2c000a180009200004200007140002140006140004000003000002000001000 0 2 13 (.L 20 0xc5c000c34001754000334300300001354000400001348000420001448000920001b50200a6c000a24000a1c000a180007140006140002140002000 23 12) (.L 7 0xc34000c2c00033430030000012c3001000002000 13 12)) = true := g_0.2.2.2.2.2.2.2.2.2.1
lemma c_a012m : ckA 9 128 2 5 0 false 35 0x6318621062185217621752165211631462116216321863006300534862005220620052385207630853075306530762075206520463016304620162063204530153845205320 (.X 46 0x118800118000115c001150001140000b24000a40200a2400060400012400010000118800138400118000137c001e70001a70001d70001b60001a6000196000115c00135800113800080c001354001150001348001140000604000f30000830000d38200d30000330000b24000624000a240001240008100007100006100005100003000002000001000 4 6 13 (.L 24 0x138400137c001358001e84201e70001d7c201d70000758300710001a70000810001a60000830001b60000f3000226c20118800173c30115c001150000b50200b240006240006100 33 19) (.L 18 0x1188001180001b88301b60001980301960001a60001a70001d70001f7430137c0013580013480007583007100005483005100006100 34 17)) = true := g_0.2.2.2.2.2.2.2.2.2.2.1
lemma c_a012p : ckA 9 128 2 5 0 true 34 0x631053586218521853175316531762175216521163146216321453115394521532186300630862005220620052385207630653076207520652046301630462016206320 (.X 42 0xd7c000d3c000d30000d78001a60001978201960001648001260001244000b84000d74000b80000d7c000d78001648001c74201c6c00146c001a60001660001960001260001754001654001444001344001244000b40000d3c000b38000d30000b280009200004200007140002140006140004000003000002000001000 0 2 13 (.L 24 0xd7c000d3c001a7c201a6000033c30030000166000040000165400042000175400092000215c200b84001024300b40000b38000b280007382007140006282006140002140002000 31 13) (.L 7 0xd3c000d3000033c3003000001303001000002000 15 13)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a020m : ckA 8 16 2 6 0 false 26 0x47211721463007304720163863204620063447300721062307317320173073211731763056305730062257217621572076205620 (.X 34 0xe3c000e34000200000718000e2000081c000e04000100001200201348001928000a6000171c20174c000e20000558000c54000204000e0400135000134800054400081c000c40000e3c000e34000c2c000a2400081800071800050c00040c0002000001000 3 4 19 (.L 13 0xe04000e20000204000818001508200c54001018200c40000c2c00162c20055800050c00040c0 1 14) (.L 9 0xe3c000e3400183c300a60000934300a2400192800046430040c0 15 14)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a020p : ckA 8 16 2 6 0 true 27 0x73106357631572156217621173147217321563146311639462163210730062207205730763006235720762047301730472017207320 (.X 31 0xb30000b28001758000b54001654000e58200e34000768000764001758000b60001160000b54001754001654001448001348001044201034000f34000e34000b30000b280007200009200007140006140004000003000002000001000 0 2 13 (.L 18 0xb54000b3000175400033030030000135c201348000400001448000910300920001a502007680007200007140006140002182002000 21 11) (.L 7 0xb30000b280003303003000001283001000002000 12 11)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a021m : ckA 9 16 2 6 0 false 32 0x16381730472073204730463007318720072157205620472117211731732187308630762006238620632046200634073057218621563076305730062276218721 (.X 50 0x1034001934001834001734000f34000d30001010000f10001838000e3000051000050c001654000e54001a14200b68000a54200b28001f2c001e70001d70001c6c001638001838000b68001034000f34001934001834001734001654000e54001444001344001244001010000f10000510000e30000d30000b2800090800080800060800070400060400050c00040c0002000001000 1 7 19 (.L 18 0x183400103400183800101000163800040c001d58201d70001b0c201c6c001e700008782008080006080002000006040001000007040 13 24) (.L 9 0x173400193400135c3013440012643012440014440007503007040 13 23)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a021p : ckA 9 16 2 6 0 true 33 0x73106358631763187215721862156217621173147217321563146311639462163210730062207200623873057307630872057208620762047301730472017207320 (.X 42 0xe70000e3c000e34000e68001c60001a60001b64001960001164201140000c80000e78000c7c000e70000e68001b64001e74001474001c60001b60001a60001960001754001654001350201340001240001140000c2c000e3c000c20000e34000c18000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 23 0xe70000e3c001c6000033c300300001b6000040000166c201654000a10300a24001754000b2400205c200c80000c2c000c20000c1800081400061400071400021c2002000 28 14) (.L 7 0xe3c000e3400033c3003000001343001000002000 15 14)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a022m : ckA 10 272 2 6 0 false 40 0x731972107219621872157218621762117314721172173219730073006349720062207200623962087305730963086307630872057208620562076204730173047201720732056304630163846206320 (.X 48 0x159c00159400156c001560001550000e28000c50200c28000d2c000b2800012c20010000159c001798001594001790002380002280002180001f70001e70001d7000156c001768001544001210001764001560001758001550000d2c00133c00123c00104420103c00043c000e28000d28000c28000b280009140008140007140006140003102003000002000001000 5 7 13 (.L 27 0x1798001790001768002398202380002190202180000868300814002280000914001e88201e7000122430123c001f7000133c00277c20159c001b4c30156c001560000e60200e28000d280007342007140 38 23) (.L 19 0x159c001594001f9c301f70001d94301d70001e700022783022800021800024843017900017680017580008683008140006583006140007140 39 21)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a022p : ckA 10 272 2 6 0 true 39 0x963197210730163987304730072047200622962176305730173147217321872057208620762057218721862156217621172046319720063597309620073106236321462156318631763173201730 (.X 48 0x1e94001e90001e80002678001e7400039820030800123c00117420113c00040800134000103c000d10200634000540200614002678001e94001e90002318002270002104001e8000017c001340001e74001c6c001a6000196000175000165000155000133c00123c00113c00103c000138000634000c1c000b1c000a1c00091c00081c0006140004080003080001000 0 1 6 (.L 24 0x81c000c1c00091c001a20301a6000173020175000152420155000196000165000136430133c001f5820017c00123c000138002548301e94002038201e80001e900000903001000 7 8) (.L 16 0xa1c000c1c00091c002228202270001730201750001524201550001c6c00165000216c202104001f5820017c0001000 7 10)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_1 :
    ckA 7 1 3 5 1 false 17 0x25480640543005326530064165400631053326416531263164316430264015440540 (.X 23 0xb20000920000e0c000c20000a20000034000c38000a38001038000d3c000c0c000a0c000e0c000d18000c20000b20000a200009200007100006100005100003080001003 2 3 9 (.L 11 0xb2000092000072c300710000524300510000610000d18000d3c00023c3003080 8 11) (.L 5 0xc20000a20000c0c000a0c0003080 8 12)) = true ∧
    ckA 7 1 3 5 1 true 18 0x254954310641643126410533063065316541654026302640653064300532064015450541 (.X 23 0x308000b0c000a0c00090c000e28000e40000a40000940001140000f30000830000030000e34000c14000b0c000a0c00090c0008100007100006100005100003080001003 4 5 15 (.L 12 0xa0c000308000e28000608300610000e34000810000f34200f30000830000c140005100 3 10) (.L 7 0xb0c00030800072c3007100006083006100005100 3 11)) = true ∧
    ckA 8 1 3 5 1 false 25 0x641063176317531264126316531643106400532063005337640754076307530264026306540254865306430543015440540 (.X 41 0xd28000d60000d5c000d30000c18000d2c000b18000a10000d24000910000608000408000308000d60000f58000d5c000f54001648001548001444001344001244000d30000f40000d2c000f00000d28000f38000d24000c18000b18000a1000091000080c00070c00060c00040c0005080004080003080001003 3 4 16 (.L 17 0xf58000f54000f4000164800154800084030080c00124400060c001444000c18001850200d60000d30000d28000a1000040c0 22 15) (.L 16 0xd60000d5c00146030144400135c301344001244001548000f54000f40000f3800084030080c00073830070c00040c0 24 13)) = true ∧
    ckA 8 1 3 5 1 true 24 0x64175416541763175312641254965316431543106400532063005337640763075302640263065406530643015450541 (.X 37 0xc50000c34000c2c000c58001654001440000c4c001340001538001038000f38000a5c000c58000a00000c50000c4c00165400144000134000123c00103c001138001038000f38000a24000c34000a20000c2c000a1c00091000080c00070c0006080005080004080003080001003 2 3 16 (.L 17 0xc50000c3400144000063430060800103c00040800123c000910001748200a5c000a24000a20000a1c00080c00070c0003080 20 12) (.L 7 0xc34000c2c00063430060800052c3005080003080 13 12)) = true ∧
    ckA 9 129 3 5 1 false 29 0x86317640754006310641853025488531053206408540864065402640543064300533863076302631264176316431753165316530753015440540 (.X 39 0x1930001830000c44000c2c000c5c00032800025c200308000e0c000e34000c48001c5000106c001a48201068001930001830001400001038000c5c000e58001454000e0c00144c000c48000c44001034000f34000e34000334000c2c0003280009180008180007100006100005100003080001003 4 6 15 (.L 18 0xc44000c2c001b4420106c000a2c200328001034000334000f3400133c20144c001c500014540007702007100005542005100006100 17 12) (.L 7 0x19300018300009643009180008603008180006100 12 25)) = true ∧
    ckA 9 129 3 5 1 true 30 0x64185418631853175416541763175312641254965316431543186400640863005320630053385307640763075302640263065406530643015450541 (.X 39 0xd6c000d3c000d30000d70000d6800197020196000174c00166820164c001844001344001244000b74000d70000b00000d6c000d6800196000174c00164c001548001348001444001344001244000b40000d3c000b38000d30000b2800091000080c00070c0006080005080004080003080001003 2 3 16 (.L 21 0xd6c000d3c00176c20174c00063c300608001348000408001548000910001d54200b74001024300b40000b38000b2800083820080c00072820070c0003080 27 13) (.L 7 0xd3c000d3000063c3006080005303005080003080 15 13)) = true ∧
    ckA 8 1 3 6 1 false 24 0x74107317631274157312731743107400632073076400633763057402740573027307430564026485630643016440640 (.X 32 0x80c000c5c000c58000c2c00032c000308000c5c000c58000f54001354001444001344001244000f40000a14000f00000f3800080c000c34000a34000534000c2c00082c00032c000a180009180008180007180005080004080003080001003 6 8 16 (.L 15 0xf54000f40001354000940300918001344000a18001444000a34001750200c5c000c34000c2c00082c0008180 21 15) (.L 16 0xc5c000c5800145c301444001258301244001344001354000f54000f40000f380009403009180007383007180008180 23 12)) = true ∧
    ckA 8 1 3 6 1 true 23 0x7417641763127415731743156412649563164310740063207307640063376305740274057302730743016450641 (.X 30 0xb30000b28001238000b50000e50000e34000858000800001238000b54001054000b50001250000e50001344001244001034000f34000e34000b30000b2800082400062400081c00041c0006080005080004080003080001003 2 4 16 (.L 15 0xb50000b3000125000053030050800124400060800134400062400164c20085800082400081c00041c0004080 20 11) (.L 7 0xb30000b280005303005080003283003080004080 12 11)) = true ∧
    ckA 9 1 3 6 1 false 28 0x2740274187300741863006330731743056408740864057407640573076305630643026487431273157317631863187310740063216440640 (.X 47 0x195800185800125800165400115800175800123c00113c001934000d5c00134000133c000e30000d3000132c00146c001438001934000e34000968000d5c00195800185800125800115800175800165400134000144000133c00123c00113c00103c000b30000e30000d3000091c000b280009200005180004180007180000080005080004080003080001003 6 7 19 (.L 16 0x195800125800193400123c000e3400103c00143800144000146c00036c2003080005080004080005180004180007180 22 25) (.L 8 0x1858001654001a6030096800085430092000091c0007180 22 24)) = true ∧
    ckA 9 1 3 6 1 true 29 0x7418641764187318631763127415731743156412649563164310740063207300633874076408730863076305740274057302730743016450641 (.X 41 0xe64000e3c000e34000e6000195c00185c00154400115c001140000c70000e6c000c00000e64000e60001544001b6800136800195c00155c00185c00115c001650001550001340001240001140000c2c000e3c000c24000e34000c20000b2800062800091c00041c00081c0006080005080004080003080001003 2 4 16 (.L 20 0xe64000e3c00195c00053c30050800155c000608001550000628001650000b28001c58200c70000c2c000c24000c2000091c00081c00041c0004080 25 14) (.L 7 0xe3c000e3400053c3005080003343003080004080 15 14)) = true ∧
    ckA 10 257 3 6 1 false 36 0x74197310731963187318631763127415731273174319740074097300632073006339630874096408640764087308630763057402740573027307430564026485630643016440640 (.X 47 0x138c001384001360001358001348000d2c000c48200c2c00080c00032c00030800138c001588001384001580001f74001b74001e74001c64001b64001a6400136000155c001340000a1400150000135800155000134800080c001138000a38000f40200f38000538000d2c00082c000c2c00032c000a180009180008180007180005080004080003080001003 6 8 16 (.L 24 0x158800158000155c001f88201f74001e80201e7400095c300918001b74000a18001b64000a38001c6400113800237020138c001844301360001358000d58200d2c00082c0008180 34 21) (.L 18 0x138c001384001c8c301c64001a84301a64001b64001b74001e7400207830158000155c00155000095c3009180007503007180008180 35 19)) = true ∧
    ckA 10 257 3 6 1 true 35 0x7419731963196418641764187318631763127415731743156412649563164319740074097300632073006339630874076408730863076305740274057302730743016450641 (.X 43 0xf84000f44000f38000f80001c68001b80201b6800185000146800144c000d88000f7c000d00000f84000f80001850001e7c201e74001674001c68001868001b6800146800195c00185c00164c00154c00144c000d48000f44000d40000f38000d30000b2800062800091c00041c00081c0006080005080004080003080001003 2 5 10 (.L 14 0xd48000d40000d30000b48200b2800094020091c00083020081c00062800041c0006080004080005080 18 13) (.L 22 0xd88000d40000d3000198830195c00094020091c00083020081c00185c00041c001868000408001c68000308002170300f84000e0c200f38000f440005443005080 34 13)) = true ∧
    ckA 9 33 3 7 1 false 29 0x8410831683187312841583128318431084007320830684087400733683067308730584028405830283084306740574027485730743017440740 (.X 34 0xe34000f70000f6c000f30000d30000334200308000f70000f6c001364001a64001854001754001654001350001118001300001348000e34000f40001140000640000f30000e30000d30000b1c000a1c00091c00081c0005182005080004080003080001003 7 9 16 (.L 18 0x1364001350001a64000a50300a1c001768201754000b1c00185400112c301140001c60200f70000f40000f30000e3000093820091c0 25 19) (.L 17 0xf70000f6c00187030185400166c301654001754001a5c301a64001364001350001348000a50300a1c00084830081c00091c0 28 15)) = true ∧
    ckA 9 33 3 7 1 true 28 0x841874168316731873128415831843167415741274957317431084007320830684087400733683087305840284058302830843017450741 (.X 32 0xd38000d30001960000d5c00185c00106020103c00096c000900001960000d68001368000d5c00195c00185c00165000155000124c20123c00113c00103c000d38000d30000928000b2800091c00081c0006080005080004080003080001003 2 4 16 (.L 18 0xd5c000d3800195c000538300508001564201550000608001650000b18300b28001b5820096c00092800091c00081c0004202004080 23 13) (.L 7 0xd38000d300005383005080003303003080004080 14 13)) = true ∧
    ckA 10 33 3 7 1 false 33 0x583028405740084084305840973097400831084198316831283158312841843168306730573007328731973174302748674068408730983087400733984017440740 (.X 46 0x180c00170c00031400030800190c00046400040800042000081c001a0c000614000464002070001f70001e20200a78001a18001018001d34000420001c6c001a0c00190c00180c00170c000d58000c58000c5400144400134400124400103c00063c000d00000e3c200a38000d2c000c2c000a2400041c00081c0006140003140004080003080001003 17 19 16 (.L 7 0x180c00170c00146030144400125c3012440013440 3 24) (.L 20 0x31400030800061400040800101800041c002040202070001b1c201c6c001f70001d7c201d34000d58000d2c000c58000c2c000c540013542013440 5 3)) = true ∧
    ckA 10 33 3 7 1 true 37 0x841183108319741874198316831973167318731284158312831843167415741274957317431084007320830073398406840874098306830973087305840284058302830843017450741 (.X 46 0x107c00104400103c001074001f6c001d6c001e70001c6c001370201348000e90001084000e0000107c00188c000e88001074001e70002180001680001f6c001e6c001d6c001c6c001a5c00195c00185c001558201548001448001348000e34001044000e2800103c000e20000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 35 24 6 (.L 22 0xe34000e28000e20000d2c000a1c00081c000c2c00091c00063020060800042420040800050800111420104400107c001f6c001e6c00197820195c00185c00188c0 13 14) (.X 3 0xe8800238830188c0 2 4 16 (.L 21 0x107c001044001f6c000544300508001e6c00060800197820195c000c18300c2c001a5c000d2c002468200e90000e34000e2000081c00091c0004242004080 31 16) (.L 7 0x104400103c00054430050800033c3003080004080 17 16))) = true ∧
    ckA 11 545 3 7 1 false 40 0x841a83118310831a73198316831973187312841583128318431a84008400732a8300733a73098406840a740974087409830683097306730873058402840583084306740574027485730743017440740 (.X 48 0x169c00169000166800165c001654000f2c000d54200d2c000e30000c2c00033020030800169c001898001c9400169000188c00227c00217c00207c001e6c001d6c001c6c00166800186400164800131800180000165c001654000e30001440001340001148201140000640000f2c000e2c000d2c000c2c000a1c00091c00081c0005182005080004080003080001003 37 28 6 (.L 26 0x166800165c001468201440000f5c200f2c001340000e2c000a4c200a1c00083820081c00091c00192420186400189800188c00229820227c00208c20207c00217c001d84201d6c001c6c001c940 26 22) (.L 24 0x189800188c00186400229820227c00208c20207c00096430091c00217c000a1c001d84201d6c001328301340001e6c00144000277820169c001a50301668001690002590301c940 38 24)) = true ∧
    ckA 11 545 3 7 1 true 40 0x584098309831283028402841973084315831674157412749973184305830873167316831873068300830a7410840a73168400732a83187409840743157310841a830a840874197410733a73017450741 (.X 48 0xe34001338001138001038001894001b4020186c00123800185c00175800044820051000095c200a24002768001598001894001a90001a8c00248c00185c00228000158400057800207c001d78201d28001c2800186c001a64001858001758001550001338001238001138001038000f30000e34000c2c000a2400080c00070c00060c00000c0005100003080001003 14 19 3 (.L 32 0xe34001138002534201894002344301a8c001858002768001f5820207c000f9c300f30002280000c2c00088820080c00062c30060c00070c00030800261c201598002108201584001550002768001950201a64001a9000248c0013902013380 13 14) (.L 19 0x60c00070c000308000b18200c2c00261c201598002108201584000f3000155000273c202768001950201a64001a8c00118c2011380013380 3 6)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a100m : ckA 7 1 3 5 1 false 17 0x25480640543005326530064165400631053326416531263164316430264015440540 (.X 23 0xb20000920000e0c000c20000a20000034000c38000a38001038000d3c000c0c000a0c000e0c000d18000c20000b20000a200009200007100006100005100003080001003 2 3 9 (.L 11 0xb2000092000072c300710000524300510000610000d18000d3c00023c3003080 8 11) (.L 5 0xc20000a20000c0c000a0c0003080 8 12)) = true := g_1.1
lemma c_a100p : ckA 7 1 3 5 1 true 18 0x254954310641643126410533063065316541654026302640653064300532064015450541 (.X 23 0x308000b0c000a0c00090c000e28000e40000a40000940001140000f30000830000030000e34000c14000b0c000a0c00090c0008100007100006100005100003080001003 4 5 15 (.L 12 0xa0c000308000e28000608300610000e34000810000f34200f30000830000c140005100 3 10) (.L 7 0xb0c00030800072c3007100006083006100005100 3 11)) = true := g_1.2.1
lemma c_a101m : ckA 8 1 3 5 1 false 25 0x641063176317531264126316531643106400532063005337640754076307530264026306540254865306430543015440540 (.X 41 0xd28000d60000d5c000d30000c18000d2c000b18000a10000d24000910000608000408000308000d60000f58000d5c000f54001648001548001444001344001244000d30000f40000d2c000f00000d28000f38000d24000c18000b18000a1000091000080c00070c00060c00040c0005080004080003080001003 3 4 16 (.L 17 0xf58000f54000f4000164800154800084030080c00124400060c001444000c18001850200d60000d30000d28000a1000040c0 22 15) (.L 16 0xd60000d5c00146030144400135c301344001244001548000f54000f40000f3800084030080c00073830070c00040c0 24 13)) = true := g_1.2.2.1
lemma c_a101p : ckA 8 1 3 5 1 true 24 0x64175416541763175312641254965316431543106400532063005337640763075302640263065406530643015450541 (.X 37 0xc50000c34000c2c000c58001654001440000c4c001340001538001038000f38000a5c000c58000a00000c50000c4c00165400144000134000123c00103c001138001038000f38000a24000c34000a20000c2c000a1c00091000080c00070c0006080005080004080003080001003 2 3 16 (.L 17 0xc50000c3400144000063430060800103c00040800123c000910001748200a5c000a24000a20000a1c00080c00070c0003080 20 12) (.L 7 0xc34000c2c00063430060800052c3005080003080 13 12)) = true := g_1.2.2.2.1
lemma c_a102m : ckA 9 129 3 5 1 false 29 0x86317640754006310641853025488531053206408540864065402640543064300533863076302631264176316431753165316530753015440540 (.X 39 0x1930001830000c44000c2c000c5c00032800025c200308000e0c000e34000c48001c5000106c001a48201068001930001830001400001038000c5c000e58001454000e0c00144c000c48000c44001034000f34000e34000334000c2c0003280009180008180007100006100005100003080001003 4 6 15 (.L 18 0xc44000c2c001b4420106c000a2c200328001034000334000f3400133c20144c001c500014540007702007100005542005100006100 17 12) (.L 7 0x19300018300009643009180008603008180006100 12 25)) = true := g_1.2.2.2.2.1
lemma c_a102p : ckA 9 129 3 5 1 true 30 0x64185418631853175416541763175312641254965316431543186400640863005320630053385307640763075302640263065406530643015450541 (.X 39 0xd6c000d3c000d30000d70000d6800197020196000174c00166820164c001844001344001244000b74000d70000b00000d6c000d6800196000174c00164c001548001348001444001344001244000b40000d3c000b38000d30000b2800091000080c00070c0006080005080004080003080001003 2 3 16 (.L 21 0xd6c000d3c00176c20174c00063c300608001348000408001548000910001d54200b74001024300b40000b38000b2800083820080c00072820070c0003080 27 13) (.L 7 0xd3c000d3000063c3006080005303005080003080 15 13)) = true := g_1.2.2.2.2.2.1
lemma c_a110m : ckA 8 1 3 6 1 false 24 0x74107317631274157312731743107400632073076400633763057402740573027307430564026485630643016440640 (.X 32 0x80c000c5c000c58000c2c00032c000308000c5c000c58000f54001354001444001344001244000f40000a14000f00000f3800080c000c34000a34000534000c2c00082c00032c000a180009180008180007180005080004080003080001003 6 8 16 (.L 15 0xf54000f40001354000940300918001344000a18001444000a34001750200c5c000c34000c2c00082c0008180 21 15) (.L 16 0xc5c000c5800145c301444001258301244001344001354000f54000f40000f380009403009180007383007180008180 23 12)) = true := g_1.2.2.2.2.2.2.1
lemma c_a110p : ckA 8 1 3 6 1 true 23 0x7417641763127415731743156412649563164310740063207307640063376305740274057302730743016450641 (.X 30 0xb30000b28001238000b50000e50000e34000858000800001238000b54001054000b50001250000e50001344001244001034000f34000e34000b30000b2800082400062400081c00041c0006080005080004080003080001003 2 4 16 (.L 15 0xb50000b3000125000053030050800124400060800134400062400164c20085800082400081c00041c0004080 20 11) (.L 7 0xb30000b280005303005080003283003080004080 12 11)) = true := g_1.2.2.2.2.2.2.2.1
lemma c_a111m : ckA 9 1 3 6 1 false 28 0x2740274187300741863006330731743056408740864057407640573076305630643026487431273157317631863187310740063216440640 (.X 47 0x195800185800125800165400115800175800123c00113c001934000d5c00134000133c000e30000d3000132c00146c001438001934000e34000968000d5c00195800185800125800115800175800165400134000144000133c00123c00113c00103c000b30000e30000d3000091c000b280009200005180004180007180000080005080004080003080001003 6 7 19 (.L 16 0x195800125800193400123c000e3400103c00143800144000146c00036c2003080005080004080005180004180007180 22 25) (.L 8 0x1858001654001a6030096800085430092000091c0007180 22 24)) = true := g_1.2.2.2.2.2.2.2.2.1
lemma c_a111p : ckA 9 1 3 6 1 true 29 0x7418641764187318631763127415731743156412649563164310740063207300633874076408730863076305740274057302730743016450641 (.X 41 0xe64000e3c000e34000e6000195c00185c00154400115c001140000c70000e6c000c00000e64000e60001544001b6800136800195c00155c00185c00115c001650001550001340001240001140000c2c000e3c000c24000e34000c20000b2800062800091c00041c00081c0006080005080004080003080001003 2 4 16 (.L 20 0xe64000e3c00195c00053c30050800155c000608001550000628001650000b28001c58200c70000c2c000c24000c2000091c00081c00041c0004080 25 14) (.L 7 0xe3c000e3400053c3005080003343003080004080 15 14)) = true := g_1.2.2.2.2.2.2.2.2.2.1
lemma c_a112m : ckA 10 257 3 6 1 false 36 0x74197310731963187318631763127415731273174319740074097300632073006339630874096408640764087308630763057402740573027307430564026485630643016440640 (.X 47 0x138c001384001360001358001348000d2c000c48200c2c00080c00032c00030800138c001588001384001580001f74001b74001e74001c64001b64001a6400136000155c001340000a1400150000135800155000134800080c001138000a38000f40200f38000538000d2c00082c000c2c00032c000a180009180008180007180005080004080003080001003 6 8 16 (.L 24 0x158800158000155c001f88201f74001e80201e7400095c300918001b74000a18001b64000a38001c6400113800237020138c001844301360001358000d58200d2c00082c0008180 34 21) (.L 18 0x138c001384001c8c301c64001a84301a64001b64001b74001e7400207830158000155c00155000095c3009180007503007180008180 35 19)) = true := g_1.2.2.2.2.2.2.2.2.2.2.1
lemma c_a112p : ckA 10 257 3 6 1 true 35 0x7419731963196418641764187318631763127415731743156412649563164319740074097300632073006339630874076408730863076305740274057302730743016450641 (.X 43 0xf84000f44000f38000f80001c68001b80201b6800185000146800144c000d88000f7c000d00000f84000f80001850001e7c201e74001674001c68001868001b6800146800195c00185c00164c00154c00144c000d48000f44000d40000f38000d30000b2800062800091c00041c00081c0006080005080004080003080001003 2 5 10 (.L 14 0xd48000d40000d30000b48200b2800094020091c00083020081c00062800041c0006080004080005080 18 13) (.L 22 0xd88000d40000d3000198830195c00094020091c00083020081c00185c00041c001868000408001c68000308002170300f84000e0c200f38000f440005443005080 34 13)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a120m : ckA 9 33 3 7 1 false 29 0x8410831683187312841583128318431084007320830684087400733683067308730584028405830283084306740574027485730743017440740 (.X 34 0xe34000f70000f6c000f30000d30000334200308000f70000f6c001364001a64001854001754001654001350001118001300001348000e34000f40001140000640000f30000e30000d30000b1c000a1c00091c00081c0005182005080004080003080001003 7 9 16 (.L 18 0x1364001350001a64000a50300a1c001768201754000b1c00185400112c301140001c60200f70000f40000f30000e3000093820091c0 25 19) (.L 17 0xf70000f6c00187030185400166c301654001754001a5c301a64001364001350001348000a50300a1c00084830081c00091c0 28 15)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a120p : ckA 9 33 3 7 1 true 28 0x841874168316731873128415831843167415741274957317431084007320830684087400733683087305840284058302830843017450741 (.X 32 0xd38000d30001960000d5c00185c00106020103c00096c000900001960000d68001368000d5c00195c00185c00165000155000124c20123c00113c00103c000d38000d30000928000b2800091c00081c0006080005080004080003080001003 2 4 16 (.L 18 0xd5c000d3800195c000538300508001564201550000608001650000b18300b28001b5820096c00092800091c00081c0004202004080 23 13) (.L 7 0xd38000d300005383005080003303003080004080 14 13)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a121m : ckA 10 33 3 7 1 false 33 0x583028405740084084305840973097400831084198316831283158312841843168306730573007328731973174302748674068408730983087400733984017440740 (.X 46 0x180c00170c00031400030800190c00046400040800042000081c001a0c000614000464002070001f70001e20200a78001a18001018001d34000420001c6c001a0c00190c00180c00170c000d58000c58000c5400144400134400124400103c00063c000d00000e3c200a38000d2c000c2c000a2400041c00081c0006140003140004080003080001003 17 19 16 (.L 7 0x180c00170c00146030144400125c3012440013440 3 24) (.L 20 0x31400030800061400040800101800041c002040202070001b1c201c6c001f70001d7c201d34000d58000d2c000c58000c2c000c540013542013440 5 3)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a121p : ckA 10 33 3 7 1 true 37 0x841183108319741874198316831973167318731284158312831843167415741274957317431084007320830073398406840874098306830973087305840284058302830843017450741 (.X 46 0x107c00104400103c001074001f6c001d6c001e70001c6c001370201348000e90001084000e0000107c00188c000e88001074001e70002180001680001f6c001e6c001d6c001c6c001a5c00195c00185c001558201548001448001348000e34001044000e2800103c000e20000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 35 24 6 (.L 22 0xe34000e28000e20000d2c000a1c00081c000c2c00091c00063020060800042420040800050800111420104400107c001f6c001e6c00197820195c00185c00188c0 13 14) (.X 3 0xe8800238830188c0 2 4 16 (.L 21 0x107c001044001f6c000544300508001e6c00060800197820195c000c18300c2c001a5c000d2c002468200e90000e34000e2000081c00091c0004242004080 31 16) (.L 7 0x104400103c00054430050800033c3003080004080 17 16))) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a122m : ckA 11 545 3 7 1 false 40 0x841a83118310831a73198316831973187312841583128318431a84008400732a8300733a73098406840a740974087409830683097306730873058402840583084306740574027485730743017440740 (.X 48 0x169c00169000166800165c001654000f2c000d54200d2c000e30000c2c00033020030800169c001898001c9400169000188c00227c00217c00207c001e6c001d6c001c6c00166800186400164800131800180000165c001654000e30001440001340001148201140000640000f2c000e2c000d2c000c2c000a1c00091c00081c0005182005080004080003080001003 37 28 6 (.L 26 0x166800165c001468201440000f5c200f2c001340000e2c000a4c200a1c00083820081c00091c00192420186400189800188c00229820227c00208c20207c00217c001d84201d6c001c6c001c940 26 22) (.L 24 0x189800188c00186400229820227c00208c20207c00096430091c00217c000a1c001d84201d6c001328301340001e6c00144000277820169c001a50301668001690002590301c940 38 24)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a122p : ckA 11 545 3 7 1 true 40 0x584098309831283028402841973084315831674157412749973184305830873167316831873068300830a7410840a73168400732a83187409840743157310841a830a840874197410733a73017450741 (.X 48 0xe34001338001138001038001894001b4020186c00123800185c00175800044820051000095c200a24002768001598001894001a90001a8c00248c00185c00228000158400057800207c001d78201d28001c2800186c001a64001858001758001550001338001238001138001038000f30000e34000c2c000a2400080c00070c00060c00000c0005100003080001003 14 19 3 (.L 32 0xe34001138002534201894002344301a8c001858002768001f5820207c000f9c300f30002280000c2c00088820080c00062c30060c00070c00030800261c201598002108201584001550002768001950201a64001a9000248c0013902013380 13 14) (.L 19 0x60c00070c000308000b18200c2c00261c201598002108201584000f3000155000273c202768001950201a64001a8c00118c2011380013380 3 6)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_2 :
    ckA 7 2 3 5 0 false 17 0x5440640543005326530064165400631053326416531263164316430264015482540 (.X 23 0xb20000920000e0c000c20000a20001034000c38000a38000038000d3c000c0c000a0c000e0c000d18000c20000b20000a200009200007100006100005100003080001002 2 3 9 (.L 11 0xb2000092000072c300710000524300510000610000d18000d3c00023c3003080 8 11) (.L 5 0xc20000a20000c0c000a0c0003080 8 12)) = true ∧
    ckA 7 2 3 5 0 true 18 0x543106410545643126410533063065316541654026302640653064300532064015492541 (.X 23 0x308000b0c000a0c00090c000e28000e44000a44000944000044001030000830000f30000e34000c14000b0c000a0c00090c0008100007100006100005100003080001002 4 5 15 (.L 12 0xa0c000308000e28000608300610000e34000810001034201030000830000c140005100 3 10) (.L 7 0xb0c00030800072c3007100006083006100005100 3 11)) = true ∧
    ckA 8 2 3 5 0 false 25 0x641063176317531264126316531643106400544053206300533764075407630753026402630654065306430543015482540 (.X 41 0xc24000c60000c5c000c2c000b14000c28000a14000910000c20000810000508000408000308000c60000e58000c5c000e54001648001548001444001344001244000c2c000e40000c28000e3c000c24000e34000c20000b14000a1400091000081000070c00060c00050c00040c0000080004080003080001002 3 4 16 (.L 17 0xe58000e54000e4000164800154800074030070c00124400050c001444000b14001850200c60000c2c000c2400091000040c0 22 14) (.L 16 0xc60000c5c00146030144400135c301344001244001548000e54000e40000e3400074030070c00063430060c00040c0 24 12)) = true ∧
    ckA 8 2 3 5 0 true 24 0x64105457541654176317531264165316431543106400532063005337640763075302640263065406530643015492541 (.X 37 0xc4c000c34000c2c000c54001550001340000c48001240001438001038000f38000a5c000c54000a58000c4c000c4800155000134000124000113c00103c000038001038000f38000a24000c34000a20000c2c000a1c00091000080c00070c0006080005080004080003080001002 2 3 16 (.L 17 0xc4c000c3400134000063430060800103c00040800113c000910001744200a5c000a24000a20000a1c00080c00070c0003080 19 12) (.L 7 0xc34000c2c00063430060800052c3005080003080 13 12)) = true ∧
    ckA 9 130 3 5 0 false 31 0x641863106318531763175312641263165316431864006408540054486300532063005338530764075407630753026402630654065306430543015482540 (.X 43 0xd78000d70000d50000d40000d48000d30000b14000a48200a14000910000830200810000508000408000308000d78000f74000d70000f6c001a58001958001854001754001654000d50000f4c000d48000f44000d40000f38000d30000b14000a1400091000081000070c00060c00050c00040c0000080004080003080001002 3 4 16 (.L 21 0xf74000f6c000f4c001a74201a5800196c20195800074c30070c00165400050c001854000b14001e60200d7800142c300d50000d4000094020091000040c0 29 15) (.L 17 0xd78000d70001878301854001770301754001654001958001b64300f6c000f4c000f3800074c30070c00063830060c00040c0 30 13)) = true ∧
    ckA 9 130 3 5 0 true 30 0x64185410545863185317541654176317531264165316431543186400640863005320630053385307640763075302640263065406530643015492541 (.X 39 0xd68000d3c000d30000d70000d6400187020185c00164c00156420154c001744001344001244000b74000d70000b6c000d68000d6400185c00164c00154c001448001348000044001344001244000b40000d3c000b38000d30000b2800091000080c00070c0006080005080004080003080001002 2 3 16 (.L 21 0xd68000d3c00166820164c00063c300608001348000408001448000910001d50200b74001024300b40000b38000b2800083820080c00072820070c0003080 26 13) (.L 7 0xd3c000d3000063c3006080005303005080003080 15 13)) = true ∧
    ckA 8 2 3 6 0 false 24 0x74107317631274157312731743107400644063207307640063376305740274057302730743056405630643016482640 (.X 32 0x70c000b5c000b58000b28000328000308000b5c000b58000e54001354001444001344001244000e40000910000e3c000e3400070c000b30000930000430000b280007280003280009140008140007140006140004080000080003080001002 5 7 16 (.L 15 0xe54000e40001354000840300814001344000914001444000930001750200b5c000b30000b280007280007140 21 14) (.L 16 0xb5c000b5800145c301444001258301244001344001354000e54000e40000e340008403008140006343006140007140 23 11)) = true ∧
    ckA 8 2 3 6 0 true 23 0x7410645764176312741573174315641563164310740063207307640063376305740274057302730743016492641 (.X 30 0xb30000b28001138000b4c000e4c000e34000858000854001138000b50000f50000b4c00114c000e4c001240001140000f34000034000e34000b30000b2800082400062400081c00041c0006080005080004080003080001002 2 4 16 (.L 15 0xb4c000b3000114c00053030050800114000060800124000062400164820085800082400081c00041c0004080 19 11) (.L 7 0xb30000b280005303005080003283003080004080 12 11)) = true ∧
    ckA 9 2 3 6 0 false 28 0x2740274187300741863006330731743056408740864057407640573076305630643074312731573176310644863187310740063216482640 (.X 47 0x195800185800125800165400115800175800123c00113c001934000d5c00134000133c000e30000d3000132c00146c001438001934000e34000a68000d5c00195800185800125800115800175800165400134000144000133c00123c00113c00103c000b30000e30000d30000a20000b00000a2400051c00041c00081c0006080005080004080003080001002 7 8 19 (.L 16 0x195800125800193400123c000e3400103c00143800144000146c00036c20030800050800040800051c00041c00081c0 22 25) (.L 8 0x1858001654001a60300a68000954300a24000a2000081c0 22 24)) = true ∧
    ckA 9 2 3 6 0 true 29 0x7410645864176418731863176312741573174315641563164310740063207300633874076408730863076305740274057302730743016492641 (.X 41 0xe60000e3c000e34000e5c001858001758001444001158001140000c70000e68000c6c000e60000e5c001444001a6400126400185800145800175800115800154c00144c001240000040001140000c2c000e3c000c24000e34000c20000b2800062800091c00041c00081c0006080005080004080003080001002 2 4 16 (.L 20 0xe60000e3c00185800053c30050800145800060800144c00062800154c000b28001c54200c70000c2c000c24000c2000091c00081c00041c0004080 24 14) (.L 7 0xe3c000e3400053c3005080003343003080004080 15 14)) = true ∧
    ckA 10 258 3 6 0 false 36 0x74197310731963187318631763127415731273174319740074006449730063207300633963087409640864076408730863076305740274057302730743056405630643016482640 (.X 47 0x128c001284001260001254001244000c28000b44200b2800070c00032800030800128c001488001284001480001f74001b74001e74001c64001b64001a6400126000145c00123c00091000145800125400144c00124400070c001034000934000e3c200e34000434000c28000728000b280003280009140008140007140006140004080000080003080001002 5 7 16 (.L 24 0x148800148000145c001f88201f74001e80201e7400085c300814001b74000914001b64000934001c6400103400237020128c001840301260001254000c54200c280007280007140 34 20) (.L 18 0x128c001284001c8c301c64001a84301a64001b64001b74001e7400207830148000145c00144c00085c30081400064c3006140007140 35 18)) = true ∧
    ckA 10 258 3 6 0 true 37 0x9641863097319631863127402730873187308740574076400740973006450741073196307630743057307631563106339740643157312741273174318641564176410632073016492641 (.X 42 0x38800036000030800039000069020061000051000039000128c000384000388000a3c002084200f80001a44001f44001e44000f74001270001b64001a6400036000173400163400153400143400133400124000114000052c000a38000f38000b38000d30000b00000a1c00091c00081c0006100005100003080001002 7 10 16 (.L 18 0x360000308001f60301f44001e08301e4400114000124000128c00138c30133400153400143400095430091c00085030081c000a1c0 24 3) (.L 21 0xd30001334001734001b30201b6400234c20128c001c5c201270001a64001240001a44001140001f4400187c200360000388001d88200f74000a3c000a1c0 12 13)) = true ∧
    ckA 9 34 3 7 0 false 29 0x8410831683187312841583128318431084007440732083068408740073368306730873058402840583028308430674057405730743017482740 (.X 34 0xd30000e70000e6c000e2c000c2c000330200308000e70000e6c001264001a6400185400175400165400125000101400124c001244000d30000e3c00103c00053c000e2c000d2c000c2c000a180009180008180007180004142004080000080003080001002 6 8 16 (.L 18 0x1264001250001a64000950300918001768201754000a1800185400102830103c001c60200e70000e3c000e2c000d2c0008342008180 25 18) (.L 17 0xe70000e6c00187030185400166c301654001754001a5c301a640012640012500012440009503009180007443007180008180 28 14)) = true ∧
    ckA 9 34 3 7 0 true 28 0x841074587416831673187312841583184316741574157317431084007320830684087400733683087305840284058302830843017492741 (.X 32 0xd38000d3000185c000d5800175800105c20103c00096c00096800185c000d64001264000d5800185800175800154c00144c00114820113c00003c00103c000d38000d30000928000b2800091c00081c0006080005080004080003080001002 2 4 16 (.L 18 0xd58000d3800185800053830050800146020144c00060800154c000b18300b28001b5420096c00092800091c00081c0004202004080 22 13) (.L 7 0xd38000d300005383005080003303003080004080 14 13)) = true ∧
    ckA 10 34 3 7 0 false 35 0x8410831983168319731873128415831283184310840074407320830073398406840974087409830683097306730873058402840583028308430674057405730743017482740 (.X 47 0x148800148400144c00143c001434000f2c000d2c000e30000c2c000330200308001488001680001484001678002074001f74001e74001c64001b64001a6400144c00166000144400121400165c00143c001654001434000e30001340001240001140000540000f2c000e2c000d2c000c2c000a180009180008180007180004142004080000080003080001002 6 8 16 (.L 23 0x1680001678001660002074001e74000960300918001f74000a18001b7c201b64001228301240001c6400134000227020148800144c00143c000f2c000e2c0008382008180 32 22) (.L 18 0x1488001484001c88301c64001a84301a64001b64001f6c301f74001e740016780016600016540009603009180007543007180008180 34 20)) = true ∧
    ckA 10 34 3 7 0 true 34 0x841074597418741983168319731673187312841583184316741574157317431084007320830073398406840874098306830973087305840284058302830843017492741 (.X 43 0x107400104400103c00106c001d64001b64001c68001a64001368201348000e8400107c000e8000107400106c001c68001f78001578001d64001c64001b64001a64001858001758001454201448000048001348000e34001044000e2800103c000e20000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 2 5 10 (.L 13 0xe34000e28000e20000d2c000a1c00081c000c2c00091c0006302006080004242004080005080 13 14) (.L 21 0xe84000e28000e20001884301858000a1c00081c00175800091c001c5c301c64000424200408001d64000308001074000f0c20103c0010440005443005080 33 14)) = true ∧
    ckA 11 546 3 7 0 false 43 0xa84118410841a8310831a73198416841874198316831973187315841284158312831843108400744a830073208300733a730a74097408740983068309730673087302840583028308430674057405730743017482740 (.X 48 0x13a0001398001358001348000e28000c48200c28000d2c000b2800032c2003080015a80013a00029a000159c001398001594002488002388002178002078001f78001d64001c64001b64001a6400156000134400155c001358001550001348000d2c00104420103c00053c000e28000d28000c28000b280009180008180007180004142004080000080003080001002 40 41 3 (.L 18 0x15a800159c0015940024a820248800219c202178001f94201f78002388002078001d8c201d64001b80201b64001c640029702029a00 42 21) (.L 23 0x1594001560001550001f94201f78000960300918000750300718002078000818001b80201b64000d20300d28001a64000e280026682013980016383013580013a00029a00 37 21)) = true ∧
    ckA 11 546 3 7 0 true 41 0x8410745a831a731a74197418741983168319731673187312841583184316741574157317431a84018400840a830073208300733a73098406840874098306830973087305840284058302830843017492741 (.X 46 0x119800114c001140001194002174001f94201f74002078001e74001778201758000fa0001190000f9c001198001194002078002390202388001988002174002074001f74001e74001c68001b68001864201858000058001758000f5400114c00144c000f48001140000f38000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 19 20 3 (.L 23 0xfa0000f48000f38001ca0301c68000a48200a1c00083820081c001b6800091c00206c30207400042420040800217400030800268430119800100c20114000114c00144c0 40 15) (.L 18 0xf54000f48000f38000d54200d2c000a48200a1c00083820081c000c2c00091c00063020060800042420040800050800141420144c0 21 15)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a200m : ckA 7 2 3 5 0 false 17 0x5440640543005326530064165400631053326416531263164316430264015482540 (.X 23 0xb20000920000e0c000c20000a20001034000c38000a38000038000d3c000c0c000a0c000e0c000d18000c20000b20000a200009200007100006100005100003080001002 2 3 9 (.L 11 0xb2000092000072c300710000524300510000610000d18000d3c00023c3003080 8 11) (.L 5 0xc20000a20000c0c000a0c0003080 8 12)) = true := g_2.1
lemma c_a200p : ckA 7 2 3 5 0 true 18 0x543106410545643126410533063065316541654026302640653064300532064015492541 (.X 23 0x308000b0c000a0c00090c000e28000e44000a44000944000044001030000830000f30000e34000c14000b0c000a0c00090c0008100007100006100005100003080001002 4 5 15 (.L 12 0xa0c000308000e28000608300610000e34000810001034201030000830000c140005100 3 10) (.L 7 0xb0c00030800072c3007100006083006100005100 3 11)) = true := g_2.2.1
lemma c_a201m : ckA 8 2 3 5 0 false 25 0x641063176317531264126316531643106400544053206300533764075407630753026402630654065306430543015482540 (.X 41 0xc24000c60000c5c000c2c000b14000c28000a14000910000c20000810000508000408000308000c60000e58000c5c000e54001648001548001444001344001244000c2c000e40000c28000e3c000c24000e34000c20000b14000a1400091000081000070c00060c00050c00040c0000080004080003080001002 3 4 16 (.L 17 0xe58000e54000e4000164800154800074030070c00124400050c001444000b14001850200c60000c2c000c2400091000040c0 22 14) (.L 16 0xc60000c5c00146030144400135c301344001244001548000e54000e40000e3400074030070c00063430060c00040c0 24 12)) = true := g_2.2.2.1
lemma c_a201p : ckA 8 2 3 5 0 true 24 0x64105457541654176317531264165316431543106400532063005337640763075302640263065406530643015492541 (.X 37 0xc4c000c34000c2c000c54001550001340000c48001240001438001038000f38000a5c000c54000a58000c4c000c4800155000134000124000113c00103c000038001038000f38000a24000c34000a20000c2c000a1c00091000080c00070c0006080005080004080003080001002 2 3 16 (.L 17 0xc4c000c3400134000063430060800103c00040800113c000910001744200a5c000a24000a20000a1c00080c00070c0003080 19 12) (.L 7 0xc34000c2c00063430060800052c3005080003080 13 12)) = true := g_2.2.2.2.1
lemma c_a202m : ckA 9 130 3 5 0 false 31 0x641863106318531763175312641263165316431864006408540054486300532063005338530764075407630753026402630654065306430543015482540 (.X 43 0xd78000d70000d50000d40000d48000d30000b14000a48200a14000910000830200810000508000408000308000d78000f74000d70000f6c001a58001958001854001754001654000d50000f4c000d48000f44000d40000f38000d30000b14000a1400091000081000070c00060c00050c00040c0000080004080003080001002 3 4 16 (.L 21 0xf74000f6c000f4c001a74201a5800196c20195800074c30070c00165400050c001854000b14001e60200d7800142c300d50000d4000094020091000040c0 29 15) (.L 17 0xd78000d70001878301854001770301754001654001958001b64300f6c000f4c000f3800074c30070c00063830060c00040c0 30 13)) = true := g_2.2.2.2.2.1
lemma c_a202p : ckA 9 130 3 5 0 true 30 0x64185410545863185317541654176317531264165316431543186400640863005320630053385307640763075302640263065406530643015492541 (.X 39 0xd68000d3c000d30000d70000d6400187020185c00164c00156420154c001744001344001244000b74000d70000b6c000d68000d6400185c00164c00154c001448001348000044001344001244000b40000d3c000b38000d30000b2800091000080c00070c0006080005080004080003080001002 2 3 16 (.L 21 0xd68000d3c00166820164c00063c300608001348000408001448000910001d50200b74001024300b40000b38000b2800083820080c00072820070c0003080 26 13) (.L 7 0xd3c000d3000063c3006080005303005080003080 15 13)) = true := g_2.2.2.2.2.2.1
lemma c_a210m : ckA 8 2 3 6 0 false 24 0x74107317631274157312731743107400644063207307640063376305740274057302730743056405630643016482640 (.X 32 0x70c000b5c000b58000b28000328000308000b5c000b58000e54001354001444001344001244000e40000910000e3c000e3400070c000b30000930000430000b280007280003280009140008140007140006140004080000080003080001002 5 7 16 (.L 15 0xe54000e40001354000840300814001344000914001444000930001750200b5c000b30000b280007280007140 21 14) (.L 16 0xb5c000b5800145c301444001258301244001344001354000e54000e40000e340008403008140006343006140007140 23 11)) = true := g_2.2.2.2.2.2.2.1
lemma c_a210p : ckA 8 2 3 6 0 true 23 0x7410645764176312741573174315641563164310740063207307640063376305740274057302730743016492641 (.X 30 0xb30000b28001138000b4c000e4c000e34000858000854001138000b50000f50000b4c00114c000e4c001240001140000f34000034000e34000b30000b2800082400062400081c00041c0006080005080004080003080001002 2 4 16 (.L 15 0xb4c000b3000114c00053030050800114000060800124000062400164820085800082400081c00041c0004080 19 11) (.L 7 0xb30000b280005303005080003283003080004080 12 11)) = true := g_2.2.2.2.2.2.2.2.1
lemma c_a211m : ckA 9 2 3 6 0 false 28 0x2740274187300741863006330731743056408740864057407640573076305630643074312731573176310644863187310740063216482640 (.X 47 0x195800185800125800165400115800175800123c00113c001934000d5c00134000133c000e30000d3000132c00146c001438001934000e34000a68000d5c00195800185800125800115800175800165400134000144000133c00123c00113c00103c000b30000e30000d30000a20000b00000a2400051c00041c00081c0006080005080004080003080001002 7 8 19 (.L 16 0x195800125800193400123c000e3400103c00143800144000146c00036c20030800050800040800051c00041c00081c0 22 25) (.L 8 0x1858001654001a60300a68000954300a24000a2000081c0 22 24)) = true := g_2.2.2.2.2.2.2.2.2.1
lemma c_a211p : ckA 9 2 3 6 0 true 29 0x7410645864176418731863176312741573174315641563164310740063207300633874076408730863076305740274057302730743016492641 (.X 41 0xe60000e3c000e34000e5c001858001758001444001158001140000c70000e68000c6c000e60000e5c001444001a6400126400185800145800175800115800154c00144c001240000040001140000c2c000e3c000c24000e34000c20000b2800062800091c00041c00081c0006080005080004080003080001002 2 4 16 (.L 20 0xe60000e3c00185800053c30050800145800060800144c00062800154c000b28001c54200c70000c2c000c24000c2000091c00081c00041c0004080 24 14) (.L 7 0xe3c000e3400053c3005080003343003080004080 15 14)) = true := g_2.2.2.2.2.2.2.2.2.2.1
lemma c_a212m : ckA 10 258 3 6 0 false 36 0x74197310731963187318631763127415731273174319740074006449730063207300633963087409640864076408730863076305740274057302730743056405630643016482640 (.X 47 0x128c001284001260001254001244000c28000b44200b2800070c00032800030800128c001488001284001480001f74001b74001e74001c64001b64001a6400126000145c00123c00091000145800125400144c00124400070c001034000934000e3c200e34000434000c28000728000b280003280009140008140007140006140004080000080003080001002 5 7 16 (.L 24 0x148800148000145c001f88201f74001e80201e7400085c300814001b74000914001b64000934001c6400103400237020128c001840301260001254000c54200c280007280007140 34 20) (.L 18 0x128c001284001c8c301c64001a84301a64001b64001b74001e7400207830148000145c00144c00085c30081400064c3006140007140 35 18)) = true := g_2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a212p : ckA 10 258 3 6 0 true 37 0x9641863097319631863127402730873187308740574076400740973006450741073196307630743057307631563106339740643157312741273174318641564176410632073016492641 (.X 42 0x38800036000030800039000069020061000051000039000128c000384000388000a3c002084200f80001a44001f44001e44000f74001270001b64001a6400036000173400163400153400143400133400124000114000052c000a38000f38000b38000d30000b00000a1c00091c00081c0006100005100003080001002 7 10 16 (.L 18 0x360000308001f60301f44001e08301e4400114000124000128c00138c30133400153400143400095430091c00085030081c000a1c0 24 3) (.L 21 0xd30001334001734001b30201b6400234c20128c001c5c201270001a64001240001a44001140001f4400187c200360000388001d88200f74000a3c000a1c0 12 13)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a220m : ckA 9 34 3 7 0 false 29 0x8410831683187312841583128318431084007440732083068408740073368306730873058402840583028308430674057405730743017482740 (.X 34 0xd30000e70000e6c000e2c000c2c000330200308000e70000e6c001264001a6400185400175400165400125000101400124c001244000d30000e3c00103c00053c000e2c000d2c000c2c000a180009180008180007180004142004080000080003080001002 6 8 16 (.L 18 0x1264001250001a64000950300918001768201754000a1800185400102830103c001c60200e70000e3c000e2c000d2c0008342008180 25 18) (.L 17 0xe70000e6c00187030185400166c301654001754001a5c301a640012640012500012440009503009180007443007180008180 28 14)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a220p : ckA 9 34 3 7 0 true 28 0x841074587416831673187312841583184316741574157317431084007320830684087400733683087305840284058302830843017492741 (.X 32 0xd38000d3000185c000d5800175800105c20103c00096c00096800185c000d64001264000d5800185800175800154c00144c00114820113c00003c00103c000d38000d30000928000b2800091c00081c0006080005080004080003080001002 2 4 16 (.L 18 0xd58000d3800185800053830050800146020144c00060800154c000b18300b28001b5420096c00092800091c00081c0004202004080 22 13) (.L 7 0xd38000d300005383005080003303003080004080 14 13)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a221m : ckA 10 34 3 7 0 false 35 0x8410831983168319731873128415831283184310840074407320830073398406840974087409830683097306730873058402840583028308430674057405730743017482740 (.X 47 0x148800148400144c00143c001434000f2c000d2c000e30000c2c000330200308001488001680001484001678002074001f74001e74001c64001b64001a6400144c00166000144400121400165c00143c001654001434000e30001340001240001140000540000f2c000e2c000d2c000c2c000a180009180008180007180004142004080000080003080001002 6 8 16 (.L 23 0x1680001678001660002074001e74000960300918001f74000a18001b7c201b64001228301240001c6400134000227020148800144c00143c000f2c000e2c0008382008180 32 22) (.L 18 0x1488001484001c88301c64001a84301a64001b64001f6c301f74001e740016780016600016540009603009180007543007180008180 34 20)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a221p : ckA 10 34 3 7 0 true 34 0x841074597418741983168319731673187312841583184316741574157317431084007320830073398406840874098306830973087305840284058302830843017492741 (.X 43 0x107400104400103c00106c001d64001b64001c68001a64001368201348000e8400107c000e8000107400106c001c68001f78001578001d64001c64001b64001a64001858001758001454201448000048001348000e34001044000e2800103c000e20000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 2 5 10 (.L 13 0xe34000e28000e20000d2c000a1c00081c000c2c00091c0006302006080004242004080005080 13 14) (.L 21 0xe84000e28000e20001884301858000a1c00081c00175800091c001c5c301c64000424200408001d64000308001074000f0c20103c0010440005443005080 33 14)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a222m : ckA 11 546 3 7 0 false 43 0xa84118410841a8310831a73198416841874198316831973187315841284158312831843108400744a830073208300733a730a74097408740983068309730673087302840583028308430674057405730743017482740 (.X 48 0x13a0001398001358001348000e28000c48200c28000d2c000b2800032c2003080015a80013a00029a000159c001398001594002488002388002178002078001f78001d64001c64001b64001a6400156000134400155c001358001550001348000d2c00104420103c00053c000e28000d28000c28000b280009180008180007180004142004080000080003080001002 40 41 3 (.L 18 0x15a800159c0015940024a820248800219c202178001f94201f78002388002078001d8c201d64001b80201b64001c640029702029a00 42 21) (.L 23 0x1594001560001550001f94201f78000960300918000750300718002078000818001b80201b64000d20300d28001a64000e280026682013980016383013580013a00029a00 37 21)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a222p : ckA 11 546 3 7 0 true 41 0x8410745a831a731a74197418741983168319731673187312841583184316741574157317431a84018400840a830073208300733a73098406840874098306830973087305840284058302830843017492741 (.X 46 0x119800114c001140001194002174001f94201f74002078001e74001778201758000fa0001190000f9c001198001194002078002390202388001988002174002074001f74001e74001c68001b68001864201858000058001758000f5400114c00144c000f48001140000f38000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 19 20 3 (.L 23 0xfa0000f48000f38001ca0301c68000a48200a1c00083820081c001b6800091c00206c30207400042420040800217400030800268430119800100c20114000114c00144c0 40 15) (.L 18 0xf54000f48000f38000d54200d2c000a48200a1c00083820081c000c2c00091c00063020060800042420040800050800141420144c0 21 15)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_3 :
    ckA 8 5 4 6 1 false 20 0x7410751064337416540765076403750754137510740075076410642754037402658365016540650 (.X 26 0x1344001244000f14000e44000d44000f38000f34000f08000e44001344000d4400124400072c000b40000f14000e14000d14000c14000b280000180009180008180007180005100003082001003 10 11 12 (.L 10 0xe44000d44000e14000d14000c1400083020081800071800072c000b280 17 14) (.L 16 0x71800081800091800072c000c20300c14000424300510000b40000d14001340201344000d44001244000a48300b280 6 7)) = true ∧
    ckA 8 5 4 6 1 true 18 0x375107403750075076417540374065410751764006437541064276511655065126593651 (.X 22 0x1014000538000510000a10001118001014000f30000634000534000c20000538000628000d28000c2c000a0000091c00081c0007080006100005100003083001002 8 12 18 (.L 7 0x538001014000f38300f30000b40300c2c000c200 14 5) (.L 9 0x53400051000063400061000111800094420091c00081c000c200 13 5)) = true ∧
    ckA 9 5 4 6 1 false 26 0x7510741874186413751374176417541075006420740064387508650874086403750374076507640754065402658365016540650 (.X 42 0xe2c000e64000e60000e34000d1c000e30000c1c000b18000e28000a18000710000610000510000e6400105c000e6000105800174c00164c001548001448001348000e34001044000e30001000000e2c00103c000e28000d1c000c1c000b18000a180009140008140007140006140002100006100005100003082001003 5 6 19 (.L 17 0x105c00105800104400174c00164c000944300914001348000714001548000d1c001954200e64000e34000e2c000b180006140 23 16) (.L 16 0xe64000e6000156430154800146030144800134800164c00105800104400103c00094430091400083c3008140006140 25 14)) = true ∧
    ckA 9 5 4 6 1 true 25 0x751865176518741864137517641754165410750064207400643875087408640375037407650764075402659365116550651 (.X 38 0xe54000e3c000e34000e5c001758001548000e50001448001640001240001140000c60000e5c000c00000e54000e50001758001548001448001344001244000240001240001140000c2c000e3c000c28000e34000c24000b18000a140009140008100007100006100005100003082001003 4 5 19 (.L 17 0xe54000e3c00154800083c300810001244000610001344000b1800184c200c60000c2c000c28000c24000a140009140005100 21 14) (.L 7 0xe3c000e3400083c3008100007343007100005100 15 14)) = true ∧
    ckA 10 261 4 6 1 false 30 0x874107509740975065408740965097419640075186413750875075408650765076408640064307410642964176413741754137511654065026583650 (.X 42 0x1b2c001a2c000b50000b28000b54000b5c001834000c54200d30001138000f5c200f38001940001934001938000774000064001940000970000908001b2c001a2c001934001034001834000b5c000958000b54000b5000074c001048001138001038000f38000d30000b280009200007140006140005100003083001002 4 5 13 (.L 19 0x1b2c001a2c00186c201834001168201138001034001038001048001c48200970000958000920001d5820077400132020074c0007140005100 11 27) (.L 20 0x970000958000920001270301048001d5820077400132020074c001034000714001834000614001b60301b2c000a18200b28000b500004503005100 28 9)) = true ∧
    ckA 10 261 4 6 1 true 31 0x751965197419641865176518741864137517641754165419750075097400642074006439640875087408640375037407650764075402659365116550651 (.X 40 0xf70000f44000f38000f74000f6c001a74201a6400185400176c20175400194c00154c00144c000d78000f74000d00000f70000f6c001a6400185400175400165000155000024c00154c00144c000d48000f44000d40000f38000d30000b18000a140009140008100007100006100005100003082001003 4 5 18 (.L 21 0xf70000f44001870201854000844300810001550000610001650000b18001e58200d7800122c300d48000d40000d30000a40200a140009302009140005100 28 15) (.L 7 0xf44000f380008443008100007383007100005100 17 15)) = true ∧
    ckA 9 5 4 7 1 false 25 0x851084187413851684138418541085007420840875007438740685038506840384085406750674075402758375017540750 (.X 33 0x914000d60000d5c000d30000530000510000d60000d5c001058001458001548001448001348001044000b1800100000103c000914000d38000b38000638000d30000930000530000b1c000a1c00091c00081c0006100002100005100003082001003 7 9 19 (.L 15 0x1058001044001458000a44300a1c001448000b1c001548000b38001854200d60000d38000d3000093000091c0 22 16) (.L 16 0xd60000d5c00156030154800135c30134800144800145800105800104400103c000a44300a1c00083c30081c00091c0 24 13)) = true ∧
    ckA 9 5 4 7 1 true 24 0x85187518741385168418541675167417541085007420840875007438740685038506840384085402759375117550751 (.X 31 0xd38000d30001340000d5400105400103c000a5c000a00001340000d58001158000d5400135400105400144800134800113c00023c00103c000d38000d30000a2c00082c000a240006240008100007100006100005100003082001003 4 6 19 (.L 15 0xd54000d3800135400073830071000134800081000144800082c001750200a5c000a2c000a240006240006100 21 13) (.L 7 0xd38000d300007383007100005303005100006100 14 13)) = true ∧
    ckA 10 5 4 7 1 false 29 0x38503851854038410850085198409850975008410743974087406840674085417540685087506750984168410742874197412758375017540750 (.X 50 0x174800164800154800124c001244001448001640001044001528001428001038000f38000b24000a24000c38000c24000b68001a70000c08001640001b34000b28001528001428001a3c00103c000d6400001800081800181800174800164800154800144800124c001044001244000c38001038000f38000d1c000c24000b24000a240008140007140006100005100003082001003 5 7 22 (.L 16 0x1548001648001528001640000b2800103c000b68001a3c001a700018702018180008180006100008140005100007140 18 21) (.L 8 0x174800124c001b5c301b3400194c300d64000d1c0007140 18 23)) = true ∧
    ckA 10 5 4 7 1 true 30 0x385068508750684185413851384008519850984087419740854087406840875167416751754107439841085097519741084007421755075127593751 (.X 40 0x91000081000051000061000094c001318000710001d44001968001a34001170001c6c00156c000738001a4c000d4c00094c00196000115c001050001628001528001428001318001048000a4800113c00103c000e30000d2c000c2c000b00000a080009100008100007100006100005100003083001002 15 16 22 (.L 19 0x91000081000094c001d20301d44001a4c001170001968001c6c00196000156c001660201628001528001428000a4800105000104800103c0 4 9) (.L 8 0x810000510001d20301d4400171430115c00113c00103c0 4 8)) = true ∧
    ckA 11 517 4 7 1 false 37 0x851a8410841a7419841974187413851684138418541a8500850a840074208400743a7409850a75097508750984097408740685038506840384085406750674075402758375017540750 (.X 48 0x149000148800146400145c00144c000e30000d4c200d3000091400053000051000149000168c001488001684002078001c78001f78001d68001c68001b68001464001660001444000b1800160000145c00165400144c00091400123c000b3c00104420103c00063c000e30000930000d30000530000b1c000a1c00091c00081c0006100002100005100003082001003 7 9 19 (.L 24 0x168c00168400166000208c202078001f84201f78000a60300a1c001c78000b1c001c68000b3c001d6800123c00247420149000194830146400145c000e5c200e3000093000091c0 35 22) (.L 18 0x1490001488001d90301d68001b88301b68001c68001c78001f7800217c301684001660001654000a60300a1c00085430081c00091c0 36 20)) = true ∧
    ckA 11 517 4 7 1 true 36 0x851a841a741a75197518751984197418741385168418541675167417541a8500850a840074208400743a74098508750984097408740685038506840384085402759375117550751 (.X 44 0x118800114c001140001184001d6c001c84201c6c00195800166c001654000f8c001180000f00001188001184001958001f80201f78001778001d6c00196c001c6c00166c001a60001960001754000254001654000f5000114c000f48001140000f38000d30000830000b24000624000a240008100007100006100005100003082001003 19 17 23 (.L 20 0xf8c000f48000f38001a8c301a60000b48200b24000a38200a2400196000062400196c000610001d6c00051000227430118800101420114000114c0 35 15) (.L 16 0xf50000f48000f38000d50200d30000b48200b24000a38200a2400083000062400081000061000071000131c20114c0 20 15)) = true ∧
    ckA 10 69 4 8 1 false 28 0x6950694079416850794078400951984009419540395079507850084398508540684039516941394195410950984108421854085028583850 (.X 37 0x1538000e4c000e3400143800103c000f3400175800145800183c200c60000b58200c2c00003000126c00126800056400175000103c000c60001758001458001538001438000e4c001244001034000f34000e34000c2c000a1c00091c00081c0006100002100005100003083001002 7 9 19 (.L 7 0x1538000e4c000a54300a1c00084c30081c00091c0 14 21) (.L 15 0xe34001438001034001750001b4020126c001a5c20126800124400064420061000051000056400096420091c0 13 14)) = true ∧
    ckA 10 69 4 8 1 true 31 0x951094198517941784198413951694139419541785168516841854109500842094079509850084379409840695039506940394095402859385118550851 (.X 35 0xf40000f38001b68000f64001a64001268201244000b78000b00000b74001b68000f70001470000f64001b64001a64001854001754001654001350201344000244001244000f40000f38000b30000d30000b24000a240008100007100006100005100003082001003 25 27 24 (.L 13 0xb30000b24000d30000a2400083420081000062820061000071000101c200f40000f64001b640 12 11) (.L 19 0xf40000f38000740300710000538300510000610000a18300a24000b24000b78000b74001878301854001674301654001754001b5c301b640 16 15)) = true ∧
    ckA 11 69 4 8 1 false 36 0x9510941a9417941a841984139516941394195410950084209400843a9507950a8509850a9407940a840784098406950395069403940954078506850684085402858385018540850 (.X 48 0x168c00168800165400164400163c001134000f34001038000e3400053820051000168c00188400168800187c002178002078001f78001d68001c68001b6800165400186400164c00141c00180000164400185c00163c001038001548001448001348000748001134001034000f34000e34000c20000b20000a2000092000061c2006100002100005100003082001003 8 10 19 (.L 23 0x188400187c001864002178001f78000b64300b20002078000c20001c80201c68001430301448001d6800154800237420168c001654001644001134001034000a40200a200 33 24) (.L 18 0x168c001688001d8c301d68001b88301b68001c68002070302078001f7800187c00186400185c000b64300b2000095c300920000a200 35 22)) = true ∧
    ckA 11 69 4 8 1 true 37 0x9510941a8519851a9417941a84178419841395169413941954178516851684185410950084209400843a95079509850a9407940a8409840695039506940394095402859385118550851 (.X 46 0x128000124c001244001278002070001e70001f74001d7000157420155000109000128800100000128000108c001278001f74002284001784002070001f70001e70001d70001b60001a6000196000165c20165000025000155000103c00124c001030001244001028000f34000e34000c24000b24000a240008100007100006100005100003082001003 32 18 17 (.L 22 0x124c00124400074c300710000544300510000610000b18300b24000a2400102800109000108c001b90301b6000198c301960001a60001f68301f700020700012800 19 18) (.L 16 0x103c001030001028000f34000c24000a24000e34000b2400083820081000062c20061000071000131c20124c0012800 15 16)) = true ∧
    ckA 12 1093 4 8 1 false 45 0xb951295119510951b9410941b841a95179519851a9417941a8419841695139516941394195410950b940084209400843b840b850a8509850a9407940a84078409840395069403940954078506850684085402858385018540850 (.X 49 0x15a400159c001560001550001030000e50200e30000f34000d300005342005100017b0002ba80015a40017a000159c00179800258c00248c00227c00217c00207c001e68001d68001c68001b6800176400154c001700001560001758001550000f3400124c201244000744001030000f30000e30000d30000b20000a2000092000061c2006100002100005100003082001003 42 43 6 (.L 18 0x17b00017a00017980025b020258c0022a020227c00209820207c00248c00217c001e90201e68001c84201c68001d68002b74202ba80 44 23) (.L 24 0x179800176400175800209820207c000b64300b2000095830092000217c000a20001c84201c68000f28300f30001b6800103000276c20159c0018403015600015a4002aa4302ba80 38 23)) = true ∧
    ckA 12 1093 4 8 1 true 46 0xb951295119510951b941294119410941b841a9517951b851a8519851a9417941a841784198416951395169413941954178516851684185410950b940084209400843b840a9407940a840984039506940394095402859385118550851 (.X 52 0xfb4000fa4000f44000f38000f94001f6c001d94201d6c001e70001c6c001370201348000fb4002cac000da8000f88002354000d00000fa400289c000d98000f94001e70002480002380002188202180001580001f6c001e6c001d6c001c6c001a58001958001858001758001454201448000248001348000f44000d40000f38000d30000b20000a200009200007100006100005100003082001003 43 44 6 (.L 15 0xfb4000fa40024b4202480001fa4201f6c002380001e6c001a8c201a58001878201858001958002c64202cac0 45 15) (.X 6 0xd98000d40000d30000da8002ba8302cac0 39 40 7 (.L 21 0xd40000d30000b40200b20000930200920000a2000062820061000071000111c200f44000fa4001fa4201f6c001e6c00187820185800175800285c20289c0 16 13) (.L 15 0xf44000f38000744300710000538300510000610000a18300a20000920000c24300d30000d9800279830289c0 17 15))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a300m : ckA 8 5 4 6 1 false 20 0x7410751064337416540765076403750754137510740075076410642754037402658365016540650 (.X 26 0x1344001244000f14000e44000d44000f38000f34000f08000e44001344000d4400124400072c000b40000f14000e14000d14000c14000b280000180009180008180007180005100003082001003 10 11 12 (.L 10 0xe44000d44000e14000d14000c1400083020081800071800072c000b280 17 14) (.L 16 0x71800081800091800072c000c20300c14000424300510000b40000d14001340201344000d44001244000a48300b280 6 7)) = true := g_3.1
lemma c_a300p : ckA 8 5 4 6 1 true 18 0x375107403750075076417540374065410751764006437541064276511655065126593651 (.X 22 0x1014000538000510000a10001118001014000f30000634000534000c20000538000628000d28000c2c000a0000091c00081c0007080006100005100003083001002 8 12 18 (.L 7 0x538001014000f38300f30000b40300c2c000c200 14 5) (.L 9 0x53400051000063400061000111800094420091c00081c000c200 13 5)) = true := g_3.2.1
lemma c_a301m : ckA 9 5 4 6 1 false 26 0x7510741874186413751374176417541075006420740064387508650874086403750374076507640754065402658365016540650 (.X 42 0xe2c000e64000e60000e34000d1c000e30000c1c000b18000e28000a18000710000610000510000e6400105c000e6000105800174c00164c001548001448001348000e34001044000e30001000000e2c00103c000e28000d1c000c1c000b18000a180009140008140007140006140002100006100005100003082001003 5 6 19 (.L 17 0x105c00105800104400174c00164c000944300914001348000714001548000d1c001954200e64000e34000e2c000b180006140 23 16) (.L 16 0xe64000e6000156430154800146030144800134800164c00105800104400103c00094430091400083c3008140006140 25 14)) = true := g_3.2.2.1
lemma c_a301p : ckA 9 5 4 6 1 true 25 0x751865176518741864137517641754165410750064207400643875087408640375037407650764075402659365116550651 (.X 38 0xe54000e3c000e34000e5c001758001548000e50001448001640001240001140000c60000e5c000c00000e54000e50001758001548001448001344001244000240001240001140000c2c000e3c000c28000e34000c24000b18000a140009140008100007100006100005100003082001003 4 5 19 (.L 17 0xe54000e3c00154800083c300810001244000610001344000b1800184c200c60000c2c000c28000c24000a140009140005100 21 14) (.L 7 0xe3c000e3400083c3008100007343007100005100 15 14)) = true := g_3.2.2.2.1
lemma c_a302m : ckA 10 261 4 6 1 false 30 0x874107509740975065408740965097419640075186413750875075408650765076408640064307410642964176413741754137511654065026583650 (.X 42 0x1b2c001a2c000b50000b28000b54000b5c001834000c54200d30001138000f5c200f38001940001934001938000774000064001940000970000908001b2c001a2c001934001034001834000b5c000958000b54000b5000074c001048001138001038000f38000d30000b280009200007140006140005100003083001002 4 5 13 (.L 19 0x1b2c001a2c00186c201834001168201138001034001038001048001c48200970000958000920001d5820077400132020074c0007140005100 11 27) (.L 20 0x970000958000920001270301048001d5820077400132020074c001034000714001834000614001b60301b2c000a18200b28000b500004503005100 28 9)) = true := g_3.2.2.2.2.1
lemma c_a302p : ckA 10 261 4 6 1 true 31 0x751965197419641865176518741864137517641754165419750075097400642074006439640875087408640375037407650764075402659365116550651 (.X 40 0xf70000f44000f38000f74000f6c001a74201a6400185400176c20175400194c00154c00144c000d78000f74000d00000f70000f6c001a6400185400175400165000155000024c00154c00144c000d48000f44000d40000f38000d30000b18000a140009140008100007100006100005100003082001003 4 5 18 (.L 21 0xf70000f44001870201854000844300810001550000610001650000b18001e58200d7800122c300d48000d40000d30000a40200a140009302009140005100 28 15) (.L 7 0xf44000f380008443008100007383007100005100 17 15)) = true := g_3.2.2.2.2.2.1
lemma c_a310m : ckA 9 5 4 7 1 false 25 0x851084187413851684138418541085007420840875007438740685038506840384085406750674075402758375017540750 (.X 33 0x914000d60000d5c000d30000530000510000d60000d5c001058001458001548001448001348001044000b1800100000103c000914000d38000b38000638000d30000930000530000b1c000a1c00091c00081c0006100002100005100003082001003 7 9 19 (.L 15 0x1058001044001458000a44300a1c001448000b1c001548000b38001854200d60000d38000d3000093000091c0 22 16) (.L 16 0xd60000d5c00156030154800135c30134800144800145800105800104400103c000a44300a1c00083c30081c00091c0 24 13)) = true := g_3.2.2.2.2.2.2.1
lemma c_a310p : ckA 9 5 4 7 1 true 24 0x85187518741385168418541675167417541085007420840875007438740685038506840384085402759375117550751 (.X 31 0xd38000d30001340000d5400105400103c000a5c000a00001340000d58001158000d5400135400105400144800134800113c00023c00103c000d38000d30000a2c00082c000a240006240008100007100006100005100003082001003 4 6 19 (.L 15 0xd54000d3800135400073830071000134800081000144800082c001750200a5c000a2c000a240006240006100 21 13) (.L 7 0xd38000d300007383007100005303005100006100 14 13)) = true := g_3.2.2.2.2.2.2.2.1
lemma c_a311m : ckA 10 5 4 7 1 false 29 0x38503851854038410850085198409850975008410743974087406840674085417540685087506750984168410742874197412758375017540750 (.X 50 0x174800164800154800124c001244001448001640001044001528001428001038000f38000b24000a24000c38000c24000b68001a70000c08001640001b34000b28001528001428001a3c00103c000d6400001800081800181800174800164800154800144800124c001044001244000c38001038000f38000d1c000c24000b24000a240008140007140006100005100003082001003 5 7 22 (.L 16 0x1548001648001528001640000b2800103c000b68001a3c001a700018702018180008180006100008140005100007140 18 21) (.L 8 0x174800124c001b5c301b3400194c300d64000d1c0007140 18 23)) = true := g_3.2.2.2.2.2.2.2.2.1
lemma c_a311p : ckA 10 5 4 7 1 true 30 0x385068508750684185413851384008519850984087419740854087406840875167416751754107439841085097519741084007421755075127593751 (.X 40 0x91000081000051000061000094c001318000710001d44001968001a34001170001c6c00156c000738001a4c000d4c00094c00196000115c001050001628001528001428001318001048000a4800113c00103c000e30000d2c000c2c000b00000a080009100008100007100006100005100003083001002 15 16 22 (.L 19 0x91000081000094c001d20301d44001a4c001170001968001c6c00196000156c001660201628001528001428000a4800105000104800103c0 4 9) (.L 8 0x810000510001d20301d4400171430115c00113c00103c0 4 8)) = true := g_3.2.2.2.2.2.2.2.2.2.1
lemma c_a312m : ckA 11 517 4 7 1 false 37 0x851a8410841a7419841974187413851684138418541a8500850a840074208400743a7409850a75097508750984097408740685038506840384085406750674075402758375017540750 (.X 48 0x149000148800146400145c00144c000e30000d4c200d3000091400053000051000149000168c001488001684002078001c78001f78001d68001c68001b68001464001660001444000b1800160000145c00165400144c00091400123c000b3c00104420103c00063c000e30000930000d30000530000b1c000a1c00091c00081c0006100002100005100003082001003 7 9 19 (.L 24 0x168c00168400166000208c202078001f84201f78000a60300a1c001c78000b1c001c68000b3c001d6800123c00247420149000194830146400145c000e5c200e3000093000091c0 35 22) (.L 18 0x1490001488001d90301d68001b88301b68001c68001c78001f7800217c301684001660001654000a60300a1c00085430081c00091c0 36 20)) = true := g_3.2.2.2.2.2.2.2.2.2.2.1
lemma c_a312p : ckA 11 517 4 7 1 true 36 0x851a841a741a75197518751984197418741385168418541675167417541a8500850a840074208400743a74098508750984097408740685038506840384085402759375117550751 (.X 44 0x118800114c001140001184001d6c001c84201c6c00195800166c001654000f8c001180000f00001188001184001958001f80201f78001778001d6c00196c001c6c00166c001a60001960001754000254001654000f5000114c000f48001140000f38000d30000830000b24000624000a240008100007100006100005100003082001003 19 17 23 (.L 20 0xf8c000f48000f38001a8c301a60000b48200b24000a38200a2400196000062400196c000610001d6c00051000227430118800101420114000114c0 35 15) (.L 16 0xf50000f48000f38000d50200d30000b48200b24000a38200a2400083000062400081000061000071000131c20114c0 20 15)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a320m : ckA 10 69 4 8 1 false 28 0x6950694079416850794078400951984009419540395079507850084398508540684039516941394195410950984108421854085028583850 (.X 37 0x1538000e4c000e3400143800103c000f3400175800145800183c200c60000b58200c2c00003000126c00126800056400175000103c000c60001758001458001538001438000e4c001244001034000f34000e34000c2c000a1c00091c00081c0006100002100005100003083001002 7 9 19 (.L 7 0x1538000e4c000a54300a1c00084c30081c00091c0 14 21) (.L 15 0xe34001438001034001750001b4020126c001a5c20126800124400064420061000051000056400096420091c0 13 14)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a320p : ckA 10 69 4 8 1 true 31 0x951094198517941784198413951694139419541785168516841854109500842094079509850084379409840695039506940394095402859385118550851 (.X 35 0xf40000f38001b68000f64001a64001268201244000b78000b00000b74001b68000f70001470000f64001b64001a64001854001754001654001350201344000244001244000f40000f38000b30000d30000b24000a240008100007100006100005100003082001003 25 27 24 (.L 13 0xb30000b24000d30000a2400083420081000062820061000071000101c200f40000f64001b640 12 11) (.L 19 0xf40000f38000740300710000538300510000610000a18300a24000b24000b78000b74001878301854001674301654001754001b5c301b640 16 15)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a321m : ckA 11 69 4 8 1 false 36 0x9510941a9417941a841984139516941394195410950084209400843a9507950a8509850a9407940a840784098406950395069403940954078506850684085402858385018540850 (.X 48 0x168c00168800165400164400163c001134000f34001038000e3400053820051000168c00188400168800187c002178002078001f78001d68001c68001b6800165400186400164c00141c00180000164400185c00163c001038001548001448001348000748001134001034000f34000e34000c20000b20000a2000092000061c2006100002100005100003082001003 8 10 19 (.L 23 0x188400187c001864002178001f78000b64300b20002078000c20001c80201c68001430301448001d6800154800237420168c001654001644001134001034000a40200a200 33 24) (.L 18 0x168c001688001d8c301d68001b88301b68001c68002070302078001f7800187c00186400185c000b64300b2000095c300920000a200 35 22)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a321p : ckA 11 69 4 8 1 true 37 0x9510941a8519851a9417941a84178419841395169413941954178516851684185410950084209400843a95079509850a9407940a8409840695039506940394095402859385118550851 (.X 46 0x128000124c001244001278002070001e70001f74001d7000157420155000109000128800100000128000108c001278001f74002284001784002070001f70001e70001d70001b60001a6000196000165c20165000025000155000103c00124c001030001244001028000f34000e34000c24000b24000a240008100007100006100005100003082001003 32 18 17 (.L 22 0x124c00124400074c300710000544300510000610000b18300b24000a2400102800109000108c001b90301b6000198c301960001a60001f68301f700020700012800 19 18) (.L 16 0x103c001030001028000f34000c24000a24000e34000b2400083820081000062c20061000071000131c20124c0012800 15 16)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a322m : ckA 12 1093 4 8 1 false 45 0xb951295119510951b9410941b841a95179519851a9417941a8419841695139516941394195410950b940084209400843b840b850a8509850a9407940a84078409840395069403940954078506850684085402858385018540850 (.X 49 0x15a400159c001560001550001030000e50200e30000f34000d300005342005100017b0002ba80015a40017a000159c00179800258c00248c00227c00217c00207c001e68001d68001c68001b6800176400154c001700001560001758001550000f3400124c201244000744001030000f30000e30000d30000b20000a2000092000061c2006100002100005100003082001003 42 43 6 (.L 18 0x17b00017a00017980025b020258c0022a020227c00209820207c00248c00217c001e90201e68001c84201c68001d68002b74202ba80 44 23) (.L 24 0x179800176400175800209820207c000b64300b2000095830092000217c000a20001c84201c68000f28300f30001b6800103000276c20159c0018403015600015a4002aa4302ba80 38 23)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a322p : ckA 12 1093 4 8 1 true 46 0xb951295119510951b941294119410941b841a9517951b851a8519851a9417941a841784198416951395169413941954178516851684185410950b940084209400843b840a9407940a840984039506940394095402859385118550851 (.X 52 0xfb4000fa4000f44000f38000f94001f6c001d94201d6c001e70001c6c001370201348000fb4002cac000da8000f88002354000d00000fa400289c000d98000f94001e70002480002380002188202180001580001f6c001e6c001d6c001c6c001a58001958001858001758001454201448000248001348000f44000d40000f38000d30000b20000a200009200007100006100005100003082001003 43 44 6 (.L 15 0xfb4000fa40024b4202480001fa4201f6c002380001e6c001a8c201a58001878201858001958002c64202cac0 45 15) (.X 6 0xd98000d40000d30000da8002ba8302cac0 39 40 7 (.L 21 0xd40000d30000b40200b20000930200920000a2000062820061000071000111c200f44000fa4001fa4201f6c001e6c00187820185800175800285c20289c0 16 13) (.L 15 0xf44000f38000744300710000538300510000610000a18300a20000920000c24300d30000d9800279830289c0 17 15))) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_4 :
    ckA 6 0 0 4 2 false 18 0x350154012501510135103418541004033500340054002510250051000402241424004100 (.X 19 0x340001140000a38000f38000d30000920000204000a2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.L 19 0xa2c000a1c000d2c00091c000634200610000524200510000310000340001140000f44200f38000a38000a1c00092000081c0001202001000 11 10) (.L 18 0x340000310001140000610000f44200f38000d18300d2c000a38000a2c000a1c00091c0006100005242005100003100003000001000 16 3)) = true ∧
    ckA 6 0 0 4 2 true 20 0x34195411350154012501510124154101351054100403350034005400251025005100040224004100 (.X 19 0x248001348000240001140000938000f38000930000d3000081c000928000b2800091800081800071800020c00050c00040c0002000001000 0 1 7 (.L 19 0x928000918000b2800081800052c20050c00042020040c00020c000240001140000f44200f3800093800091800081c00071800011c2001000 10 9) (.L 18 0x24000020c00114000050c000f44200f38000b14300b2800093800092800091800081800050c00042020040c00020c0002000001000 16 2)) = true ∧
    ckA 7 0 0 4 2 false 24 0x650135016401540125015101040365103510641034185410650035006400340054002510250051000402241424004100 (.X 28 0x35c000354001750001650001550001148001348001140001138000f3400112c001124000a20000204001030000f30000e30000d30000b1c000a1c00091c00081c0003100006100005100003000002000001000 0 1 6 (.L 28 0x114000112c001030000b1c000f30000a1c00063c20061000052820051000031000035c00035400175000155000165000135820134800114800114000112c001124000b1c00091c000a2000081c0001202001000 16 17) (.L 24 0x35c000310001750000610001650000f18300f3000135820134800103000114800114000112c001124000b1c00091c000a1c00061000052820051000035c0003100003000001000 23 3)) = true ∧
    ckA 7 0 0 4 2 true 26 0x64113419541165013501640154012501510124154101040365103510541065003500640034005400251025005100040224004100 (.X 27 0x26400025800025000195c00185c00164c00154c00144c000e44001244000e3c00103c000e34000e28000e2000091c000d2c000c2c000a1800091800081800071800020c00050c00040c0002000001000 0 1 6 (.L 28 0xe34000e28000d2c000a18000c2c00091800053020050c00042420040c00020c00025800025000164c00144c00154c001254201244000e44000e34000e28000e20000a1800081800091c00071800011c2001000 13 14) (.L 24 0x25800020c00164c00050c00154c000c14300c2c001254201244000d2c000e44000e34000e28000e20000a1800081800091800050c00042420040c00025800020c0002000001000 22 2)) = true ∧
    ckA 8 64 0 4 2 false 30 0x251065012500350135006500340075107500741074005401640134186510641035105410540064002400241404032501510141005100750174010402 (.X 32 0x141c000f30000e50200e30000400000374001c4800036c00126800192c00182c000b5c00161c00151c00141c00131c001244001034001030000f30000e30000d30000b280004240004200009200007140006140004000003000002000001000 5 6 7 (.L 13 0x30000040000036c00042400196c30192c001724300b5c000b2800132830131c0007140006140 0 3) (.L 25 0x161c00151c00131c000f58200f3000185420182c000a4c200b28000d3000192c001d34200374001b6420036c000300000200000100001c08201c480011042012440012680006682006140 7 22)) = true ∧
    ckA 8 64 0 4 2 true 32 0x74012415410125007500750135006500751034193400740054116411040325015101351065105410540064004100240065015100251035015401640104027411 (.X 30 0x100001d44001200201348001f04000904000604001e74001d4400067000116c00016800192c00182c00115c001358000b5400115000134800113c00103c000e30000d30000b2800092000031c0006140003100003080001000 2 3 19 (.L 16 0x60400090400067000092000197030192c001520300b54000b2800142830115000113c00103c0004403003100003080 1 6) (.L 29 0x60400016800061400076820031c000e14300e30000310000d3000101020103c00173430115c00113c00116c00115000186c20182c000a50200b2800192c001c64200670000614000604000168001f0400027c2003080 1 6)) = true ∧
    ckA 7 0 1 5 3 false 24 0x461165110621361106116211051246204528652005134610451065103620062036100610621035240520351005105210 (.X 30 0x110c000300000100000d54000d4c00115800175800154800144800134800112000103c00110c001118000408001104000d38001038000f38000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 16 0x115800112000175800081400145c201448000914001548001024301038000d54000d38000d28000c280007302007140 22 17) (.L 19 0xd54000d4c000d28001548001348000b2800144800022c2002000017503017580001000011580011040011200011180008140006140007140 21 13)) = true ∧
    ckA 7 0 1 5 3 true 26 0x45296521461165110621361106116211352505215211051246206520051346104510651036200620361006106210351005105210 (.X 28 0xb4000103c000b54000b40000b4c000e60001960000e5800175800154800144800134800113c00103c000e18000e10000e04000b30000d30000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 10 (.L 16 0xe58000e1800175800060c00145c20144800070c001548000d1c300d30000b54000b30000b20000a2000052820050c0 22 14) (.L 19 0xb54000b4c000b20001548001348000920001448000224200200001750301758000100000e58000e04000e18000e1000060c00040c00050c0 21 11)) = true ∧
    ckA 8 0 1 5 3 false 30 0x361046114610352435107610751065116210362046207620752045286520651045105210051306213611061162117611062006107511051005200512 (.X 39 0x100000c08000c04001a30001d54001514000658001510001670001b38001838001340001a64000c64000e5c00122c00182c00112c000a2c00172c00160c00155000133c00123c00113c00103c000e34000c08000c04000b20000a1c00091c00081c0006000005000004000003000002000001000 7 9 9 (.L 19 0x500000400000200001514001510000c08001d54000c64001b74301b38000d64300e34000e5c00172c000a2c000b20000a1c00081c00091c0 0 5) (.L 21 0x182c00172c00122c001838000e5c00123c001b3800133c001d6c201d5400144c20155000151400050000060000030000065800160c00167000097020091c0 11 24)) = true ∧
    ckA 8 0 1 5 3 true 32 0x36103620352506105211052146107610452935107510652175210611762046206520651045105210051076116210062036114611651105127511051362110621 (.X 39 0x268001b6800044c00144c001f24001e24001d6c001208000970000470000260001b6800026800193800183800024400145c000c58000254000e5400044c00144c00120400070400113c00103c000e34000c2c00042c00052800042800092000042000051800071800050c00040c0002000001000 6 7 13 (.L 20 0x260000254000244001838000e5400113c00193800103c001f64201f24001e40201e2400092000042000042800040c00052800050c0005180007180 24 2) (.L 20 0x47000042000042c000970000920000c2c001f24000c5800197c301938000d58300e34000e540002540012080002000012040001000007040007180 28 4)) = true ∧
    ckA 9 128 1 5 3 false 36 0x861185117611461175116511062136110611621186208610051385100512762046208520752045286520761046107510451065103620062036100610621035240520351005105210 (.X 40 0x150c00030000010000177400158c00176c001588002178002078001f78001d68001c68001b6800176400152000174800134000150c00176000151800175800040800150400143c00133c00114820113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 28 0x158c00158800152000218c202178001f88201f78000814002078000914001c80201c6800132430133c001d6800143c001774001950301764001760001758000e60200e28000c58200c28000d280007342007140 35 21) (.L 23 0x177400176c001758001d68001b68000c58200c28001c68000b2800207030207800022c200200001f7800010000227c3015880015040015200015180008140006140007140 29 23)) = true ∧
    ckA 9 128 1 5 3 true 38 0x86118511852175214529652176114611751165110621361106116211352505215211862086100513851005127620462065207610461075104510651036200620361006106210351005105210 (.X 37 0x125800165400126c00108c00125800109400126400109000228c202280002180001f70001e70001d70001b60001a6000196000175400165400125000101800124c001010001244001004000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 10 (.L 28 0x1094001090001018001f94201f70001d90201d7000060c001e7000070c001a78201a60000e1c300e34001b60000f3400126c00143c30125000124c001244000c4c200c20000a44200a20000b2000052c20050c0 37 16) (.L 23 0x126c001264001244001b60001960000a44200a20001a60000920001e68301e70000224200200001d7000010000247430109000100400101800101000060c00040c00050c0 27 18)) = true ∧
    ckA 8 1 2 6 4 false 30 0x163017204730472057215720162056200731762007217320173057305638062376306320463446201731472117217321073076210720062006300622 (.X 31 0xc5c000e34000100001d04301d30001c4800126c00126800046400185000103c000c2c000c5c001458001538001438000e4c001244001034000f34000e34000c28000b280009180008180007180005000004000003000002000001000 6 8 13 (.L 23 0x300000500000200001c0c301c48001114301244001708300c5c001268000c28001868301850001628301458001438001538000e4c00095430091800074c3007180008180 0 3) (.L 15 0xe34001438001034001850001b4020126c001a602012680012440005442005000004000004640008642008180 13 14)) = true ∧
    ckA 8 1 2 6 4 true 32 0x7310631072156397631572176211731472117217321463516316321073007200622062057307630062357205620762047301730472017207320462016206320 (.X 29 0xb78001378301348000b7c000b78000b74000f6c001c6c000f64001a64001854001754001654001448001348000f44000f40000f38000b30000d30000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 18 0xf64000f44001a6400064430060c00176820175400070c001854000d1c300d30001f60200b7c000b30000b20000a2000052820050c0 25 15) (.L 24 0xb7c000b74000b2000187c301854001674301654000920001754000224200200001a5c301a64000100000f64000e04200f38000f44000f4000064430060c00044030040c00050c0 31 11)) = true ∧
    ckA 9 1 2 6 4 false 36 0x73107218721572186217621173147211721732107300630072006230622062087305730863056387630872057208620562076204730173047201720732046341630462016206320 (.X 40 0x156000036030030000010000168c00158400168800157c002178002078001f78001d68001c68001b6800164c00156400164400124000156000163800155c00163000040800155000133c00123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 13 (.L 25 0x158400157c001564002178001f78000864300814002078000914001c80201c6800122430123c001d6800133c00237420168c00164c001638001630000e28000c28000d280007342007140 33 21) (.L 26 0x168c001688001630001d8c301d68001b88301b68000c28001c68000b2800207030207800022c200200001f7800010000157c00140420155000156400155c00086430081400065c3006140007140 35 22)) = true ∧
    ckA 9 1 2 6 4 true 38 0x7310631072186315639763187215721862176211731472117217321463516316321073007200623062206208730573076308720572086205620762047301730472017207320462016206320 (.X 37 0x129000169030165400129400118800129000117c00128c001174002280002180001f70001e70001d70001b60001a6000196000175400165400123c00115000123000114c001228001140000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 25 0x117c001174001150001f70001d7000065030060c001e7000070c001a78201a60000e1c300e34001b60000f3400256c20129400123c001230001228000c20000a20000b2000052c20050c0 31 17) (.L 26 0x129400128c001228001b94301b6000198c301960000a20001a60000920001e68301e70000224200200001d7000010000117400100420114000115000114c00065030060c00044c30040c00050c0 37 18)) = true ∧
    ckA 10 257 2 6 4 false 42 0x873057214720573056388621762187211720973007319630962086205720972087200623072116207620562047211630972196210630072007306320463446200622062047301721732017307630863073211731 (.X 43 0xf24001e60000c5800123c300c48000278200308000398000c2c0003a40023a0002714000394002694002390002388000584002060001f60001e60001d60001c54001b5400186800156400185c000c58001550001304000c48001124001024000f24000e24000d24000c28000b2800092000051c0001180005100003080001000 40 35 19 (.L 27 0xe24000d24000920002138300584000434300510001620300c58002714000c28001b9c301b54001428301550001c54001d70301d6000185c001f6000065c30011800007c30010000130400284c3023a00 9 14) (.L 25 0x1d60001868002060001c74201c540019682015640029802003a4001b5400039800276c20271400079820051c000510000d10200d240010240011240024402023900022442023880023a00 24 29)) = true ∧
    ckA 10 257 2 6 4 true 44 0x7310631972107219621963186315639763187215721862176211731472117217321463516316321973007309720072006239620062206208730573076308720572086205620762047301730472017207320462016206320 (.X 38 0x13a80019a83019600013ac0011980013a80011a40013a000119c00259820258c00248c00227c00217c00207c001e6c001d6c001c6c001a6000196000135c001158001354001150001348001140000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 30 0x11a400119c0011580022a420227c00209c20207c00065830060c00217c00070c001d84201d6c000e1c300e34001e6c000f34002b782013ac00173c30135c001354001348000c54200c20000a48200a20000b2000052c20050c0 41 17) (.L 28 0x13ac0013a0001348001eac301e6c001ca0301c6c000a48200a20001d6c00092000217430217c00022420020000207c00010000278030119c00100420114000115800115000065830060c00045030040c00050c0 43 19)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b000m : ckA 6 0 0 4 2 false 18 0x350154012501510135103418541004033500340054002510250051000402241424004100 (.X 19 0x340001140000a38000f38000d30000920000204000a2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.L 19 0xa2c000a1c000d2c00091c000634200610000524200510000310000340001140000f44200f38000a38000a1c00092000081c0001202001000 11 10) (.L 18 0x340000310001140000610000f44200f38000d18300d2c000a38000a2c000a1c00091c0006100005242005100003100003000001000 16 3)) = true := g_4.1
lemma c_b000p : ckA 6 0 0 4 2 true 20 0x34195411350154012501510124154101351054100403350034005400251025005100040224004100 (.X 19 0x248001348000240001140000938000f38000930000d3000081c000928000b2800091800081800071800020c00050c00040c0002000001000 0 1 7 (.L 19 0x928000918000b2800081800052c20050c00042020040c00020c000240001140000f44200f3800093800091800081c00071800011c2001000 10 9) (.L 18 0x24000020c00114000050c000f44200f38000b14300b2800093800092800091800081800050c00042020040c00020c0002000001000 16 2)) = true := g_4.2.1
lemma c_b001m : ckA 7 0 0 4 2 false 24 0x650135016401540125015101040365103510641034185410650035006400340054002510250051000402241424004100 (.X 28 0x35c000354001750001650001550001148001348001140001138000f3400112c001124000a20000204001030000f30000e30000d30000b1c000a1c00091c00081c0003100006100005100003000002000001000 0 1 6 (.L 28 0x114000112c001030000b1c000f30000a1c00063c20061000052820051000031000035c00035400175000155000165000135820134800114800114000112c001124000b1c00091c000a2000081c0001202001000 16 17) (.L 24 0x35c000310001750000610001650000f18300f3000135820134800103000114800114000112c001124000b1c00091c000a1c00061000052820051000035c0003100003000001000 23 3)) = true := g_4.2.2.1
lemma c_b001p : ckA 7 0 0 4 2 true 26 0x64113419541165013501640154012501510124154101040365103510541065003500640034005400251025005100040224004100 (.X 27 0x26400025800025000195c00185c00164c00154c00144c000e44001244000e3c00103c000e34000e28000e2000091c000d2c000c2c000a1800091800081800071800020c00050c00040c0002000001000 0 1 6 (.L 28 0xe34000e28000d2c000a18000c2c00091800053020050c00042420040c00020c00025800025000164c00144c00154c001254201244000e44000e34000e28000e20000a1800081800091c00071800011c2001000 13 14) (.L 24 0x25800020c00164c00050c00154c000c14300c2c001254201244000d2c000e44000e34000e28000e20000a1800081800091800050c00042420040c00025800020c0002000001000 22 2)) = true := g_4.2.2.2.1
lemma c_b002m : ckA 8 64 0 4 2 false 30 0x251065012500350135006500340075107500741074005401640134186510641035105410540064002400241404032501510141005100750174010402 (.X 32 0x141c000f30000e50200e30000400000374001c4800036c00126800192c00182c000b5c00161c00151c00141c00131c001244001034001030000f30000e30000d30000b280004240004200009200007140006140004000003000002000001000 5 6 7 (.L 13 0x30000040000036c00042400196c30192c001724300b5c000b2800132830131c0007140006140 0 3) (.L 25 0x161c00151c00131c000f58200f3000185420182c000a4c200b28000d3000192c001d34200374001b6420036c000300000200000100001c08201c480011042012440012680006682006140 7 22)) = true := g_4.2.2.2.2.1
lemma c_b002p : ckA 8 64 0 4 2 true 32 0x74012415410125007500750135006500751034193400740054116411040325015101351065105410540064004100240065015100251035015401640104027411 (.X 30 0x100001d44001200201348001f04000904000604001e74001d4400067000116c00016800192c00182c00115c001358000b5400115000134800113c00103c000e30000d30000b2800092000031c0006140003100003080001000 2 3 19 (.L 16 0x60400090400067000092000197030192c001520300b54000b2800142830115000113c00103c0004403003100003080 1 6) (.L 29 0x60400016800061400076820031c000e14300e30000310000d3000101020103c00173430115c00113c00116c00115000186c20182c000a50200b2800192c001c64200670000614000604000168001f0400027c2003080 1 6)) = true := g_4.2.2.2.2.2.1
lemma c_b010m : ckA 7 0 1 5 3 false 24 0x461165110621361106116211051246204528652005134610451065103620062036100610621035240520351005105210 (.X 30 0x110c000300000100000d54000d4c00115800175800154800144800134800112000103c00110c001118000408001104000d38001038000f38000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 16 0x115800112000175800081400145c201448000914001548001024301038000d54000d38000d28000c280007302007140 22 17) (.L 19 0xd54000d4c000d28001548001348000b2800144800022c2002000017503017580001000011580011040011200011180008140006140007140 21 13)) = true := g_4.2.2.2.2.2.2.1
lemma c_b010p : ckA 7 0 1 5 3 true 26 0x45296521461165110621361106116211352505215211051246206520051346104510651036200620361006106210351005105210 (.X 28 0xb4000103c000b54000b40000b4c000e60001960000e5800175800154800144800134800113c00103c000e18000e10000e04000b30000d30000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 10 (.L 16 0xe58000e1800175800060c00145c20144800070c001548000d1c300d30000b54000b30000b20000a2000052820050c0 22 14) (.L 19 0xb54000b4c000b20001548001348000920001448000224200200001750301758000100000e58000e04000e18000e1000060c00040c00050c0 21 11)) = true := g_4.2.2.2.2.2.2.2.1
lemma c_b011m : ckA 8 0 1 5 3 false 30 0x361046114610352435107610751065116210362046207620752045286520651045105210051306213611061162117611062006107511051005200512 (.X 39 0x100000c08000c04001a30001d54001514000658001510001670001b38001838001340001a64000c64000e5c00122c00182c00112c000a2c00172c00160c00155000133c00123c00113c00103c000e34000c08000c04000b20000a1c00091c00081c0006000005000004000003000002000001000 7 9 9 (.L 19 0x500000400000200001514001510000c08001d54000c64001b74301b38000d64300e34000e5c00172c000a2c000b20000a1c00081c00091c0 0 5) (.L 21 0x182c00172c00122c001838000e5c00123c001b3800133c001d6c201d5400144c20155000151400050000060000030000065800160c00167000097020091c0 11 24)) = true := g_4.2.2.2.2.2.2.2.2.1
lemma c_b011p : ckA 8 0 1 5 3 true 32 0x36103620352506105211052146107610452935107510652175210611762046206520651045105210051076116210062036114611651105127511051362110621 (.X 39 0x268001b6800044c00144c001f24001e24001d6c001208000970000470000260001b6800026800193800183800024400145c000c58000254000e5400044c00144c00120400070400113c00103c000e34000c2c00042c00052800042800092000042000051800071800050c00040c0002000001000 6 7 13 (.L 20 0x260000254000244001838000e5400113c00193800103c001f64201f24001e40201e2400092000042000042800040c00052800050c0005180007180 24 2) (.L 20 0x47000042000042c000970000920000c2c001f24000c5800197c301938000d58300e34000e540002540012080002000012040001000007040007180 28 4)) = true := g_4.2.2.2.2.2.2.2.2.2.1
lemma c_b012m : ckA 9 128 1 5 3 false 36 0x861185117611461175116511062136110611621186208610051385100512762046208520752045286520761046107510451065103620062036100610621035240520351005105210 (.X 40 0x150c00030000010000177400158c00176c001588002178002078001f78001d68001c68001b6800176400152000174800134000150c00176000151800175800040800150400143c00133c00114820113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 28 0x158c00158800152000218c202178001f88201f78000814002078000914001c80201c6800132430133c001d6800143c001774001950301764001760001758000e60200e28000c58200c28000d280007342007140 35 21) (.L 23 0x177400176c001758001d68001b68000c58200c28001c68000b2800207030207800022c200200001f7800010000227c3015880015040015200015180008140006140007140 29 23)) = true := g_4.2.2.2.2.2.2.2.2.2.2.1
lemma c_b012p : ckA 9 128 1 5 3 true 38 0x86118511852175214529652176114611751165110621361106116211352505215211862086100513851005127620462065207610461075104510651036200620361006106210351005105210 (.X 37 0x125800165400126c00108c00125800109400126400109000228c202280002180001f70001e70001d70001b60001a6000196000175400165400125000101800124c001010001244001004000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 10 (.L 28 0x1094001090001018001f94201f70001d90201d7000060c001e7000070c001a78201a60000e1c300e34001b60000f3400126c00143c30125000124c001244000c4c200c20000a44200a20000b2000052c20050c0 37 16) (.L 23 0x126c001264001244001b60001960000a44200a20001a60000920001e68301e70000224200200001d7000010000247430109000100400101800101000060c00040c00050c0 27 18)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b020m : ckA 8 1 2 6 4 false 30 0x163017204730472057215720162056200731762007217320173057305638062376306320463446201731472117217321073076210720062006300622 (.X 31 0xc5c000e34000100001d04301d30001c4800126c00126800046400185000103c000c2c000c5c001458001538001438000e4c001244001034000f34000e34000c28000b280009180008180007180005000004000003000002000001000 6 8 13 (.L 23 0x300000500000200001c0c301c48001114301244001708300c5c001268000c28001868301850001628301458001438001538000e4c00095430091800074c3007180008180 0 3) (.L 15 0xe34001438001034001850001b4020126c001a602012680012440005442005000004000004640008642008180 13 14)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b020p : ckA 8 1 2 6 4 true 32 0x7310631072156397631572176211731472117217321463516316321073007200622062057307630062357205620762047301730472017207320462016206320 (.X 29 0xb78001378301348000b7c000b78000b74000f6c001c6c000f64001a64001854001754001654001448001348000f44000f40000f38000b30000d30000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 18 0xf64000f44001a6400064430060c00176820175400070c001854000d1c300d30001f60200b7c000b30000b20000a2000052820050c0 25 15) (.L 24 0xb7c000b74000b2000187c301854001674301654000920001754000224200200001a5c301a64000100000f64000e04200f38000f44000f4000064430060c00044030040c00050c0 31 11)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b021m : ckA 9 1 2 6 4 false 36 0x73107218721572186217621173147211721732107300630072006230622062087305730863056387630872057208620562076204730173047201720732046341630462016206320 (.X 40 0x156000036030030000010000168c00158400168800157c002178002078001f78001d68001c68001b6800164c00156400164400124000156000163800155c00163000040800155000133c00123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 13 (.L 25 0x158400157c001564002178001f78000864300814002078000914001c80201c6800122430123c001d6800133c00237420168c00164c001638001630000e28000c28000d280007342007140 33 21) (.L 26 0x168c001688001630001d8c301d68001b88301b68000c28001c68000b2800207030207800022c200200001f7800010000157c00140420155000156400155c00086430081400065c3006140007140 35 22)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b021p : ckA 9 1 2 6 4 true 38 0x7310631072186315639763187215721862176211731472117217321463516316321073007200623062206208730573076308720572086205620762047301730472017207320462016206320 (.X 37 0x129000169030165400129400118800129000117c00128c001174002280002180001f70001e70001d70001b60001a6000196000175400165400123c00115000123000114c001228001140000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 25 0x117c001174001150001f70001d7000065030060c001e7000070c001a78201a60000e1c300e34001b60000f3400256c20129400123c001230001228000c20000a20000b2000052c20050c0 31 17) (.L 26 0x129400128c001228001b94301b6000198c301960000a20001a60000920001e68301e70000224200200001d7000010000117400100420114000115000114c00065030060c00044c30040c00050c0 37 18)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b022m : ckA 10 257 2 6 4 false 42 0x873057214720573056388621762187211720973007319630962086205720972087200623072116207620562047211630972196210630072007306320463446200622062047301721732017307630863073211731 (.X 43 0xf24001e60000c5800123c300c48000278200308000398000c2c0003a40023a0002714000394002694002390002388000584002060001f60001e60001d60001c54001b5400186800156400185c000c58001550001304000c48001124001024000f24000e24000d24000c28000b2800092000051c0001180005100003080001000 40 35 19 (.L 27 0xe24000d24000920002138300584000434300510001620300c58002714000c28001b9c301b54001428301550001c54001d70301d6000185c001f6000065c30011800007c30010000130400284c3023a00 9 14) (.L 25 0x1d60001868002060001c74201c540019682015640029802003a4001b5400039800276c20271400079820051c000510000d10200d240010240011240024402023900022442023880023a00 24 29)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b022p : ckA 10 257 2 6 4 true 44 0x7310631972107219621963186315639763187215721862176211731472117217321463516316321973007309720072006239620062206208730573076308720572086205620762047301730472017207320462016206320 (.X 38 0x13a80019a83019600013ac0011980013a80011a40013a000119c00259820258c00248c00227c00217c00207c001e6c001d6c001c6c001a6000196000135c001158001354001150001348001140000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 30 0x11a400119c0011580022a420227c00209c20207c00065830060c00217c00070c001d84201d6c000e1c300e34001e6c000f34002b782013ac00173c30135c001354001348000c54200c20000a48200a20000b2000052c20050c0 41 17) (.L 28 0x13ac0013a0001348001eac301e6c001ca0301c6c000a48200a20001d6c00092000217430217c00022420020000207c00010000278030119c00100420114000115800115000065830060c00045030040c00050c0 43 19)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_5 :
    ckA 7 4 0 5 3 false 19 0x2600450046005100250026014601050265016500610105036100261065104610451835142510 (.X 20 0xb3c00003c000b3c001218000b1800094400094000040c000038000f38000d20000c28000b2800091c00041c00081c0006140004080003080001003 10 12 15 (.L 11 0x91c00041c00094000040c00124020121800050c200614000b18000b28000c280 7 9) (.L 13 0xb3c000b18000f3800121800113830094400104830094000091c00081c000d20000c34300c280 15 11)) = true ∧
    ckA 7 4 0 5 3 true 21 0x261026004519461061006511651051014601050265015100250046000503610126016500450035152511 (.X 21 0xf2c00063400105000104c000f4800113800102c000f2c00092c000518000e18000034000634000c28000b2800092000070c00060c0005100003080001003 4 5 7 (.L 13 0xe1800060c00113800070c00144420105000131c20104c00102c000b28000c280004302005100 6 14) (.L 11 0x102c00092c00104c00092000074c30070c00022030030800060c0005180005100 11 16)) = true ∧
    ckA 8 4 0 5 3 false 25 0x7601460175016501260161010503761046107510451865107600460075004500650026102600610005022500510035142510 (.X 29 0x46000045800185400175400165400124c00144c00124400123c001038001230001228000b2400000c001134001034000f34000e34000c20000b20000a200009200004140007140006140004080000080003080001003 2 3 7 (.L 28 0x1244001230001134000c20001034000b2000074020071400062c20061400041400046000045800185400165400175400145c20144c00124c001244001230001228000c20000a20000b240009200003242003080 17 18) (.L 24 0x46000041400185400071400175400101c30103400145c20144c00113400124c001244001230001228000c20000a20000b2000071400062c2006140004600004140004080003080 24 4)) = true ∧
    ckA 8 4 0 5 3 true 27 0x751145196511760146017501650126016101510105037610461065107600460075004500650026102600610005022500510035152511 (.X 28 0x46800045c000454001a6000196000175000165000155000104800134800104400004400103c001030001028000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001003 2 3 7 (.L 28 0x103c001030000f34000c20000e34000b2000073820071400062c20061400041400045c00045400175000155000165000135820134800104800103c001030001028000c20000a20000b240009200003242003080 15 16) (.L 24 0x45c000414001750000714001650000e1c300e34001358201348000f3400104800103c001030001028000c20000a20000b2000071400062c20061400045c0004140004080003080 23 4)) = true ∧
    ckA 9 132 0 5 3 false 31 0x2610460076007500761075102600860161008501050285108610650045008500510025004610651045182601610105038600760146017501650135142510 (.X 30 0x131c001678001d44001c4400116c000c2c001a2c00194c20192c001660000e5000175000165000155000131c00121c00114000073c000e00000e34000034000c28000b280007200009200007180005080004080003080001003 2 3 21 (.L 29 0x165000175000167800055c200508000c78300c2c000408001a2c00091020092000126830121c00072000071800073c001c18201c44001b3c20116c001d440016780018742016600017500016500015500003542003080 20 22) (.L 16 0x1650000e50001660000e34001d60301d4400103430114000116c000f6c30073c0007200009200004243004080003080 20 22)) = true ∧
    ckA 9 132 0 5 3 true 33 0x451986104610460076007500510175012600760185116511751165014601650045008500610026105100250086016510761005028501050386006101260135152511 (.X 31 0x75800145820155000056800158000031400057c000978001d44001c4400116c000068000568001364000c1c000e1c000e6000135c00075800155000134800114000053c000e34000c2c0007280009200007180005100003080001003 2 3 7 (.L 25 0x51000053c00057c001c10201c44001b3c20116c00087c200920001d44000978001874200e60000d78200e34000e1c00071800072800191820136400172820135c0013480002482003080 4 5) (.L 13 0xe1c000c1c000e60000c2c001d60301d4400102c30114000116c000f6c30053c0003140003080 7 14)) = true ∧
    ckA 8 8 1 6 4 false 25 0x5711761107213711071172110612572056287620061357105610761037200720371007107210062036100610621046243620 (.X 31 0x1214000508000308000e58000e5000125c00185c00164c00154c00144c00122400114000121400121c00001000120c000e3c00113c00103c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 10 (.L 16 0x125c00122400185c00091800156020154c000a1800164c00112830113c000e58000e3c000e2c000d2c0008342008180 23 18) (.L 19 0xe58000e50000e2c00164c00144c000c2c00154c00043020040800185430185c00030800125c00120c00122400121c0009180007180008180 22 14)) = true ∧
    ckA 8 8 1 6 4 true 27 0x562976215711761107213711071172110621621106125720762006135710561076103720072037100710721036100610621046253621 (.X 29 0xd48001244000d58000d48000d50001064001a6400105c00185c00164c00154c00144c00004400124400102000101800100c000d38000f38000d28000c28000b280009140008140007140006140004080003080001003 5 7 10 (.L 16 0x105c00102000185c00081400156020154c00091400164c000f24300f38000d58000d38000d28000c280007302007140 23 16) (.L 19 0xd58000d50000d2800164c00144c000b2800154c00042c20040800185430185c00030800105c00100c0010200010180008140006140007140 22 13)) = true ∧
    ckA 9 8 1 6 4 false 31 0x3720371057105610572056287620721007200710862087203610861006206210061206100721071137117211761006138710871157118611761146243620 (.X 43 0xe4000141c000f40000f34001460001360001e5c001d5c001758001a64000f00001c2000086c001a60001960001460001360001754000538001638001538000c1c00141c00131c000b1c000e0c000f48000048000844000744000f40000e40000f34000e34000c24000b24000a240008180007180005080004080003080001003 2 4 19 (.L 19 0x131c000744000718001360000844000818001a60001c20001e68201e5c001d70201d5c001758001638000538000e0c0005080003080004080 7 19) (.L 21 0x1638001538000e34001758001754000f34001d5c000f48001c74301c20001b4830086c000844000744000c1c000b1c000c24000b24000a240004283004080 14 22)) = true ∧
    ckA 9 8 1 6 4 true 33 0x562937108720372057105610861107108711072176218621761157113610861072100720621006120610621106217620572007110613761087107211371146253621 (.X 39 0xd54001654000628000b28001680001f40000978000678001074001c1400056c00002c001468001a34001064000d64001460000d6000035c00065c001654000d5400144c000e4800064400054400103c000d3c000e30000d30000628000b2800092000031c00061c0006100005100003080001003 2 3 10 (.L 21 0x644000610000678000544000510000978001c14000920001f70201f40001d2020107400103c000d3c001a34000d6000146800146000144c00024c2003080 17 6) (.L 19 0xd64000d3c000d3000106400103c000e30001f40000e48001c7c301c14001b4830056c00054400064400065c00061c00035c00031c0003080 25 13)) = true ∧
    ckA 10 264 1 6 4 false 37 0x9711961187115711861176110721371107117211972097100613961006128720572096208620562876208710571086105610761037200720371007107210062036100610621046243620 (.X 41 0x161400050800030800187800169000187000168c00227c00217c00207c001e6c001d6c001c6c00186800162400184c00144400161400186400161c00185c00001000160c00154000144000124c201240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 10 (.L 28 0x169000168c00162400229020227c00208c20207c00091800217c000a18001d84201d6c001428301440001e6c001540001878001a5430186800186400185c000f64200f2c000d5c200d2c000e2c0008382008180 36 22) (.L 23 0x187800187000185c001e6c001c6c000d5c200d2c001d6c000c2c00217430217c00043020040800207c00030800238030168c00160c00162400161c0009180007180008180 30 24)) = true ∧
    ckA 10 264 1 6 4 true 39 0x971196119621862156297621871157118611761107213711071172110621621197209710061396100612872057207620871057108610561076103720072037100710721036100610621046253621 (.X 38 0x146000185c001470001290001460001298001468001294002390202384002284002074001f74001e74001c64001b64001a6400005c00185c00145800122000145400121800144c00120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 10 (.L 28 0x1298001294001220002098202074001e94201e74000814001f74000914001b7c201b6400102430103c001c6400113c00147000164430145800145400144c000e54200e28000c4c200c28000d280007342007140 38 18) (.L 23 0x147000146800144c001c64001a64000c4c200c28001b64000b28001f6c301f7400042c200408001e7400030800257830129400120c0012200012180008140006140007140 28 20)) = true ∧
    ckA 9 17 2 7 5 false 31 0x1830182048204830832017306738683008300820083187300723082117206720073007207320472018311821482183218720682068210722872157344730 (.X 31 0x1348000338001e68001d68001c68001b68001938300c64000c2c00185c00184c00174c00160c00150c001448000648001348001244000c4000063c000338000334000c00000b00000a1c00091c00081c0006140004080003080001003 2 4 21 (.L 13 0x64800134800061400174c001c14201c68001b5c201b68001e6800167820160c0003080004080 18 6) (.L 25 0x33400160c00150c001034300c40001e58301e68001d54301d68000c2c001c68000f2c30063c000570300614000648001448001244000a50300a1c00094430091c00081c0004203004080 13 3)) = true ∧
    ckA 9 17 2 7 5 true 33 0x673918204820873068301830472008218731082007311831072308318721682173201720672008300722072073211731832048301821872068208321482157354731 (.X 31 0x1458000958300a24001830001880001f20001e20001d50001d7000086c001414001068000028001464001230001830000c5c00145800035400144c00124400103c000538000c34000c2c000a2400081c0003180005100003080001003 2 3 13 (.L 15 0x1414001d50000510001d70001e10201e2000077020081c00086c000d6c200c340012300012440002442003080 5 20) (.L 23 0xc2c000c5c000c34000f2c30103c001f5c301f20001b3430086c001068001e20000e6830053800047830051000141400144c00146400154c3003540006643003180003080 11 12)) = true ∧
    ckA 10 17 2 7 5 false 37 0x831082198216821972187211831482118218321083007300820072307220720983068309730673887309820682097206720872048301830482018208320173047201720732057344730 (.X 41 0x166400056430050800030800179000168800178c00168000227c00217c00207c001e6c001d6c001c6c00175000166800174800134400166400173c001660001734000010001654001440001340001240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 13 (.L 25 0x168800168000166800227c00207c00096830091800217c000a18001d84201d6c001328301340001e6c00144000247820179000175000173c001734000f2c000d2c000e2c0008382008180 34 22) (.L 26 0x179000178c001734001e90301e6c001c8c301c6c000d2c001d6c000c2c00217430217c00043020040800207c00030800168000150c2016540016680016600009683009180007603007180008180 36 23)) = true ∧
    ckA 10 17 2 7 5 true 39 0x83107310821973167398731982168219721872118314821182183211731732108300820072307220720983068308730982068209720672087204830183048201820832047201720732057354731 (.X 38 0x149400189430185c00149800138c001494001380001490001378002384002284002074001f74001e74001c64001b64001a6400005c00185c00144400135800143800135400143000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 13 (.L 25 0x1380001378001358002074001e74000858300814001f74000914001b7c201b6400102430103c001c6400113c002670201498001444001438001430000e28000c28000d280007342007140 32 19) (.L 26 0x1498001490001430001c98301c64001a90301a64000c28001b64000b28001f6c301f7400042c200408001e7400030800137800120c2013480013580013540008583008140006543006140007140 38 20)) = true ∧
    ckA 11 529 2 7 5 false 43 0x831a8210821a72198216821972187211831482118218321a83008300730a82008200723a7200722072098306830a7309730673887309820682097206720872048301830482018208320173047201720732057344730 (.X 42 0x17700005703005080003080019a80017a40019a000179c00268c00258c00248c00227c00217c00207c00197800177400194c00144400177000196c00176800196000001000175800154000144000124c201240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 13 (.L 30 0x17a400179c0017740026a420268c00249c20248c00097430091800258c000a1800219420217c00142830144000227c001540002a882019a8001e5430197800196c001960000f6c200f2c000d60200d2c000e2c0008382008180 41 23) (.L 28 0x19a80019a00019600022a830227c0020a030207c000d60200d2c00217c000c2c00258430258c00043020040800248c00030800279030179c00160c2017580017740017680009743009180007683007180008180 42 25)) = true ∧
    ckA 11 529 2 7 5 true 45 0x8310731a8210821a721a7319731673987319821682197218721183148211821832117317321a8300830a82008200723a72007220720983068308730982068209720672087204830183048201820832047201720732057354731 (.X 39 0x15ac001bac301b680015b000139c0015ac0013a80015a40013a000269c202690002590002380002280002180001f70001e70001d70000068001b6800156400136000155c00135800155000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 13 (.L 30 0x13a80013a00013600023a82023800021a0202180000860300814002280000914001e88201e7000102430103c001f7000113c002c7c2015b000194430156400155c001550000e5c200e28000c50200c28000d280007342007140 42 19) (.L 28 0x15b00015a4001550001fb0301f70001da4301d70000c50200c28001e70000b2800227830228000042c2004080021800003080028843013a000120c2013480013600013580008603008140006583006140007140 44 21)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b100m : ckA 7 4 0 5 3 false 19 0x2600450046005100250026014601050265016500610105036100261065104610451835142510 (.X 20 0xb3c00003c000b3c001218000b1800094400094000040c000038000f38000d20000c28000b2800091c00041c00081c0006140004080003080001003 10 12 15 (.L 11 0x91c00041c00094000040c00124020121800050c200614000b18000b28000c280 7 9) (.L 13 0xb3c000b18000f3800121800113830094400104830094000091c00081c000d20000c34300c280 15 11)) = true := g_5.1
lemma c_b100p : ckA 7 4 0 5 3 true 21 0x261026004519461061006511651051014601050265015100250046000503610126016500450035152511 (.X 21 0xf2c00063400105000104c000f4800113800102c000f2c00092c000518000e18000034000634000c28000b2800092000070c00060c0005100003080001003 4 5 7 (.L 13 0xe1800060c00113800070c00144420105000131c20104c00102c000b28000c280004302005100 6 14) (.L 11 0x102c00092c00104c00092000074c30070c00022030030800060c0005180005100 11 16)) = true := g_5.2.1
lemma c_b101m : ckA 8 4 0 5 3 false 25 0x7601460175016501260161010503761046107510451865107600460075004500650026102600610005022500510035142510 (.X 29 0x46000045800185400175400165400124c00144c00124400123c001038001230001228000b2400000c001134001034000f34000e34000c20000b20000a200009200004140007140006140004080000080003080001003 2 3 7 (.L 28 0x1244001230001134000c20001034000b2000074020071400062c20061400041400046000045800185400165400175400145c20144c00124c001244001230001228000c20000a20000b240009200003242003080 17 18) (.L 24 0x46000041400185400071400175400101c30103400145c20144c00113400124c001244001230001228000c20000a20000b2000071400062c2006140004600004140004080003080 24 4)) = true := g_5.2.2.1
lemma c_b101p : ckA 8 4 0 5 3 true 27 0x751145196511760146017501650126016101510105037610461065107600460075004500650026102600610005022500510035152511 (.X 28 0x46800045c000454001a6000196000175000165000155000104800134800104400004400103c001030001028000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001003 2 3 7 (.L 28 0x103c001030000f34000c20000e34000b2000073820071400062c20061400041400045c00045400175000155000165000135820134800104800103c001030001028000c20000a20000b240009200003242003080 15 16) (.L 24 0x45c000414001750000714001650000e1c300e34001358201348000f3400104800103c001030001028000c20000a20000b2000071400062c20061400045c0004140004080003080 23 4)) = true := g_5.2.2.2.1
lemma c_b102m : ckA 9 132 0 5 3 false 31 0x2610460076007500761075102600860161008501050285108610650045008500510025004610651045182601610105038600760146017501650135142510 (.X 30 0x131c001678001d44001c4400116c000c2c001a2c00194c20192c001660000e5000175000165000155000131c00121c00114000073c000e00000e34000034000c28000b280007200009200007180005080004080003080001003 2 3 21 (.L 29 0x165000175000167800055c200508000c78300c2c000408001a2c00091020092000126830121c00072000071800073c001c18201c44001b3c20116c001d440016780018742016600017500016500015500003542003080 20 22) (.L 16 0x1650000e50001660000e34001d60301d4400103430114000116c000f6c30073c0007200009200004243004080003080 20 22)) = true := g_5.2.2.2.2.1
lemma c_b102p : ckA 9 132 0 5 3 true 33 0x451986104610460076007500510175012600760185116511751165014601650045008500610026105100250086016510761005028501050386006101260135152511 (.X 31 0x75800145820155000056800158000031400057c000978001d44001c4400116c000068000568001364000c1c000e1c000e6000135c00075800155000134800114000053c000e34000c2c0007280009200007180005100003080001003 2 3 7 (.L 25 0x51000053c00057c001c10201c44001b3c20116c00087c200920001d44000978001874200e60000d78200e34000e1c00071800072800191820136400172820135c0013480002482003080 4 5) (.L 13 0xe1c000c1c000e60000c2c001d60301d4400102c30114000116c000f6c30053c0003140003080 7 14)) = true := g_5.2.2.2.2.2.1
lemma c_b110m : ckA 8 8 1 6 4 false 25 0x5711761107213711071172110612572056287620061357105610761037200720371007107210062036100610621046243620 (.X 31 0x1214000508000308000e58000e5000125c00185c00164c00154c00144c00122400114000121400121c00001000120c000e3c00113c00103c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 10 (.L 16 0x125c00122400185c00091800156020154c000a1800164c00112830113c000e58000e3c000e2c000d2c0008342008180 23 18) (.L 19 0xe58000e50000e2c00164c00144c000c2c00154c00043020040800185430185c00030800125c00120c00122400121c0009180007180008180 22 14)) = true := g_5.2.2.2.2.2.2.1
lemma c_b110p : ckA 8 8 1 6 4 true 27 0x562976215711761107213711071172110621621106125720762006135710561076103720072037100710721036100610621046253621 (.X 29 0xd48001244000d58000d48000d50001064001a6400105c00185c00164c00154c00144c00004400124400102000101800100c000d38000f38000d28000c28000b280009140008140007140006140004080003080001003 5 7 10 (.L 16 0x105c00102000185c00081400156020154c00091400164c000f24300f38000d58000d38000d28000c280007302007140 23 16) (.L 19 0xd58000d50000d2800164c00144c000b2800154c00042c20040800185430185c00030800105c00100c0010200010180008140006140007140 22 13)) = true := g_5.2.2.2.2.2.2.2.1
lemma c_b111m : ckA 9 8 1 6 4 false 31 0x3720371057105610572056287620721007200710862087203610861006206210061206100721071137117211761006138710871157118611761146243620 (.X 43 0xe4000141c000f40000f34001460001360001e5c001d5c001758001a64000f00001c2000086c001a60001960001460001360001754000538001638001538000c1c00141c00131c000b1c000e0c000f48000048000844000744000f40000e40000f34000e34000c24000b24000a240008180007180005080004080003080001003 2 4 19 (.L 19 0x131c000744000718001360000844000818001a60001c20001e68201e5c001d70201d5c001758001638000538000e0c0005080003080004080 7 19) (.L 21 0x1638001538000e34001758001754000f34001d5c000f48001c74301c20001b4830086c000844000744000c1c000b1c000c24000b24000a240004283004080 14 22)) = true := g_5.2.2.2.2.2.2.2.2.1
lemma c_b111p : ckA 9 8 1 6 4 true 33 0x562937108720372057105610861107108711072176218621761157113610861072100720621006120610621106217620572007110613761087107211371146253621 (.X 39 0xd54001654000628000b28001680001f40000978000678001074001c1400056c00002c001468001a34001064000d64001460000d6000035c00065c001654000d5400144c000e4800064400054400103c000d3c000e30000d30000628000b2800092000031c00061c0006100005100003080001003 2 3 10 (.L 21 0x644000610000678000544000510000978001c14000920001f70201f40001d2020107400103c000d3c001a34000d6000146800146000144c00024c2003080 17 6) (.L 19 0xd64000d3c000d3000106400103c000e30001f40000e48001c7c301c14001b4830056c00054400064400065c00061c00035c00031c0003080 25 13)) = true := g_5.2.2.2.2.2.2.2.2.2.1
lemma c_b112m : ckA 10 264 1 6 4 false 37 0x9711961187115711861176110721371107117211972097100613961006128720572096208620562876208710571086105610761037200720371007107210062036100610621046243620 (.X 41 0x161400050800030800187800169000187000168c00227c00217c00207c001e6c001d6c001c6c00186800162400184c00144400161400186400161c00185c00001000160c00154000144000124c201240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 10 (.L 28 0x169000168c00162400229020227c00208c20207c00091800217c000a18001d84201d6c001428301440001e6c001540001878001a5430186800186400185c000f64200f2c000d5c200d2c000e2c0008382008180 36 22) (.L 23 0x187800187000185c001e6c001c6c000d5c200d2c001d6c000c2c00217430217c00043020040800207c00030800238030168c00160c00162400161c0009180007180008180 30 24)) = true := g_5.2.2.2.2.2.2.2.2.2.2.1
lemma c_b112p : ckA 10 264 1 6 4 true 39 0x971196119621862156297621871157118611761107213711071172110621621197209710061396100612872057207620871057108610561076103720072037100710721036100610621046253621 (.X 38 0x146000185c001470001290001460001298001468001294002390202384002284002074001f74001e74001c64001b64001a6400005c00185c00145800122000145400121800144c00120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 10 (.L 28 0x1298001294001220002098202074001e94201e74000814001f74000914001b7c201b6400102430103c001c6400113c00147000164430145800145400144c000e54200e28000c4c200c28000d280007342007140 38 18) (.L 23 0x147000146800144c001c64001a64000c4c200c28001b64000b28001f6c301f7400042c200408001e7400030800257830129400120c0012200012180008140006140007140 28 20)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b120m : ckA 9 17 2 7 5 false 31 0x1830182048204830832017306738683008300820083187300723082117206720073007207320472018311821482183218720682068210722872157344730 (.X 31 0x1348000338001e68001d68001c68001b68001938300c64000c2c00185c00184c00174c00160c00150c001448000648001348001244000c4000063c000338000334000c00000b00000a1c00091c00081c0006140004080003080001003 2 4 21 (.L 13 0x64800134800061400174c001c14201c68001b5c201b68001e6800167820160c0003080004080 18 6) (.L 25 0x33400160c00150c001034300c40001e58301e68001d54301d68000c2c001c68000f2c30063c000570300614000648001448001244000a50300a1c00094430091c00081c0004203004080 13 3)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b120p : ckA 9 17 2 7 5 true 33 0x673918204820873068301830472008218731082007311831072308318721682173201720672008300722072073211731832048301821872068208321482157354731 (.X 31 0x1458000958300a24001830001880001f20001e20001d50001d7000086c001414001068000028001464001230001830000c5c00145800035400144c00124400103c000538000c34000c2c000a2400081c0003180005100003080001003 2 3 13 (.L 15 0x1414001d50000510001d70001e10201e2000077020081c00086c000d6c200c340012300012440002442003080 5 20) (.L 23 0xc2c000c5c000c34000f2c30103c001f5c301f20001b3430086c001068001e20000e6830053800047830051000141400144c00146400154c3003540006643003180003080 11 12)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b121m : ckA 10 17 2 7 5 false 37 0x831082198216821972187211831482118218321083007300820072307220720983068309730673887309820682097206720872048301830482018208320173047201720732057344730 (.X 41 0x166400056430050800030800179000168800178c00168000227c00217c00207c001e6c001d6c001c6c00175000166800174800134400166400173c001660001734000010001654001440001340001240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 13 (.L 25 0x168800168000166800227c00207c00096830091800217c000a18001d84201d6c001328301340001e6c00144000247820179000175000173c001734000f2c000d2c000e2c0008382008180 34 22) (.L 26 0x179000178c001734001e90301e6c001c8c301c6c000d2c001d6c000c2c00217430217c00043020040800207c00030800168000150c2016540016680016600009683009180007603007180008180 36 23)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b121p : ckA 10 17 2 7 5 true 39 0x83107310821973167398731982168219721872118314821182183211731732108300820072307220720983068308730982068209720672087204830183048201820832047201720732057354731 (.X 38 0x149400189430185c00149800138c001494001380001490001378002384002284002074001f74001e74001c64001b64001a6400005c00185c00144400135800143800135400143000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 13 (.L 25 0x1380001378001358002074001e74000858300814001f74000914001b7c201b6400102430103c001c6400113c002670201498001444001438001430000e28000c28000d280007342007140 32 19) (.L 26 0x1498001490001430001c98301c64001a90301a64000c28001b64000b28001f6c301f7400042c200408001e7400030800137800120c2013480013580013540008583008140006543006140007140 38 20)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b122m : ckA 11 529 2 7 5 false 43 0x831a8210821a72198216821972187211831482118218321a83008300730a82008200723a7200722072098306830a7309730673887309820682097206720872048301830482018208320173047201720732057344730 (.X 42 0x17700005703005080003080019a80017a40019a000179c00268c00258c00248c00227c00217c00207c00197800177400194c00144400177000196c00176800196000001000175800154000144000124c201240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 13 (.L 30 0x17a400179c0017740026a420268c00249c20248c00097430091800258c000a1800219420217c00142830144000227c001540002a882019a8001e5430197800196c001960000f6c200f2c000d60200d2c000e2c0008382008180 41 23) (.L 28 0x19a80019a00019600022a830227c0020a030207c000d60200d2c00217c000c2c00258430258c00043020040800248c00030800279030179c00160c2017580017740017680009743009180007683007180008180 42 25)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b122p : ckA 11 529 2 7 5 true 45 0x8310731a8210821a721a7319731673987319821682197218721183148211821832117317321a8300830a82008200723a72007220720983068308730982068209720672087204830183048201820832047201720732057354731 (.X 39 0x15ac001bac301b680015b000139c0015ac0013a80015a40013a000269c202690002590002380002280002180001f70001e70001d70000068001b6800156400136000155c00135800155000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 13 (.L 30 0x13a80013a00013600023a82023800021a0202180000860300814002280000914001e88201e7000102430103c001f7000113c002c7c2015b000194430156400155c001550000e5c200e28000c50200c28000d280007342007140 42 19) (.L 28 0x15b00015a4001550001fb0301f70001da4301d70000c50200c28001e70000b2800227830228000042c2004080021800003080028843013a000120c2013480013600013580008603008140006583006140007140 44 21)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_6 :
    ckA 7 8 0 5 2 false 19 0x2600450046002514510025002601460105026501650061010503610026106510461035184510 (.X 20 0xa38000f38000a38001214000a14000844000840000308000f34000e34000c1c000b24000a240008180003180007180005100003000002000001002 9 11 16 (.L 11 0x818000318000840000308001240201214000408200510000a14000a24000b240 6 8) (.L 13 0xa38000a14000e34001214001134300844001048300840000818000718000c1c000b30300b240 14 10)) = true ∧
    ckA 7 8 0 5 2 true 21 0x261026004610610065116510251551014601050265015100250046000503610126016500450035194511 (.X 21 0x102c00063400115000114c00100000123c00112c00102c00092c000518000f18000e34000634000c28000b2800092000070c00060c0005100003080001002 4 5 7 (.L 13 0xf1800060c00123c00070c00144820115000131c20114c00112c000b28000c280004302005100 6 15) (.L 11 0x112c00092c00114c00092000074c30070c00022030030800060c0005180005100 11 17)) = true ∧
    ckA 8 8 0 5 2 false 25 0x7601460175016501260161010503761046107510651076004600750045006500261026006100050225142500510035184510 (.X 29 0x56000055800185400175400165400124c00144c00124400123c00100000123400122c000c2800040c001138001038000f38000038000d24000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 28 0x1244001234001138000d24001038000c2400084020081800073020071800051800056000055800185400165400175400145c20144c00124c00124400123400122c000d24000b24000c28000a240003282003080 17 18) (.L 24 0x56000051800185400081800175400102030103800145c20144c00113800124c00124400123400122c000d24000b24000c240008180007302007180005600005180005080003080 24 5)) = true ∧
    ckA 8 8 0 5 2 true 27 0x751165117601460175016501260161012515510105037610461065107600460075004500650026102600610005022500510035194511 (.X 28 0x468000460000458001a6400006400185400175400165400104c00144c00104400124400103c001030001028000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001002 2 3 7 (.L 28 0x103c001030000f34000c20000e34000b2000073820071400062c20061400041400046000045800185400165400175400145c20144c00104c00103c001030001028000c20000a20000b240009200003242003080 15 16) (.L 24 0x460000414001854000714001754000e1c300e3400145c20144c000f3400104c00103c001030001028000c20000a20000b2000071400062c2006140004600004140004080003080 24 4)) = true ∧
    ckA 9 136 0 5 2 false 31 0x2610460076007500761075102600860161008501050285108610650045008500510025142500461065102601610105038600760146017501650135184510 (.X 30 0x131c001678001d44001c4400116c000b28001a2800194c201928001660000e5000175000165000155000131c00121c00114000073c000e34000e30000d30000b00000a000007200009200007180005080004080003080001002 2 3 21 (.L 29 0x165000175000167800055c200508000b78300b28000408001a2800091020092000126830121c00072000071800073c001c18201c44001b3c20116c001d440016780018742016600017500016500015500003542003080 20 22) (.L 16 0x1650000e50001660000e30001d60301d4400103030114000116c000f6c30073c0007200009200004243004080003080 20 22)) = true ∧
    ckA 9 136 0 5 2 true 33 0x861046104600760075002515510175012600760185116511751165014601650045008500610026105100250086016510761005028501050386006101260135194511 (.X 31 0x75800145820155000056800150000031400058000097c001e44001d44001170001b68000568001364000c1c000e1c000e6000135c00075800155000134800114000053c000e34000c2c0007280009200007180005100003080001002 2 3 7 (.L 25 0x51000053c000580001d10201d44001c3c201170000880200920001e4400097c001878200e60000d7c200e34000e1c00071800072800191820136400172820135c0013480002482003080 4 5) (.L 13 0xe1c000c1c000e60000c2c001e60301e4400102c301140001170000f7030053c0003140003080 7 14)) = true ∧
    ckA 8 16 1 6 3 false 25 0x5711761107213711071172110612572076200613571056107610372007203710071072103624062036100610621046285620 (.X 31 0x1214000508000308000f58000f5000125c00185c00164c00154c00144c00122800110000121400122000061000120c000f40001140000040000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 16 0x125c00122800185c000a1c00156020154c000b1c00164c00112c301140000f58000f40000f30000e3000093820091c0 23 18) (.L 19 0xf58000f50000f3000164c00144c000d3000154c00043420040800185430185c00030800125c00120c001228001220000a1c00081c00091c0 22 15)) = true ∧
    ckA 8 16 1 6 3 true 27 0x762157117611072137110711721136250621621106125720762006135710561076103720072037100710721036100610621046295621 (.X 29 0xd48001244000d5c000d48000d5400106800006800106000196000175000165000155000134400124400102000101800100c000d38000f38000d28000c28000b280009140008140007140006140004080003080001002 5 7 10 (.L 16 0x1060001020001960000814001664201650000914001750000f24300f38000d5c000d38000d28000c280007302007140 24 16) (.L 19 0xd5c000d54000d28001750001550000b2800165000042c20040800195830196000030800106000100c0010200010180008140006140007140 23 13)) = true ∧
    ckA 9 16 1 6 3 false 31 0x3720371057105610572076207210072007108620872036243610861006206210061206100721071137117211761006138710871157118611761146285620 (.X 43 0xe4000151c000f40000f34001564001464001e60001d6000185c001a00000f4c001c2000086c001a64000064001564001464001858000538001738001638000c1c00151c00141c000b1c000e0c000f48001348000844000744000f40000e40000f34000e34000c24000b24000a240008180007180005080004080003080001002 2 4 19 (.L 19 0x141c000744000718001464000844000818001a64001c20001e68201e60001d70201d6000185c001738000538000e0c0005080003080004080 7 20) (.L 21 0x1738001638000e3400185c001858000f34001d60000f48001c74301c20001b4830086c000844000744000c1c000b1c000c24000b24000a240004283004080 14 23)) = true ∧
    ckA 9 16 1 6 3 true 33 0x371087203720571056103625861107108711072176218621761157113610861072100720621006120610621106217620572007110613761087107211371146295621 (.X 39 0xd54001654000628000b2800160000204000097c00067c001078001d14000570001b2c001468001a34001064000d64001460000d6000035c00065c001654000d5400144c000e4800064400054400103c000d3c000e30000d30000628000b2800092000031c00061c0006100005100003080001002 2 3 10 (.L 21 0x64400061000067c00054400051000097c001d14000920002074202040001e2020107800103c000d3c001a34000d6000146800146000144c00024c2003080 17 6) (.L 19 0xd64000d3c000d3000106400103c000e30002040000e48001d80301d14001c4830057000054400064400065c00061c00035c00031c0003080 25 13)) = true ∧
    ckA 10 272 1 6 3 false 37 0x9711961187115711861176110721371107117211972097100613961006128720572096208620762087105710861056107610372007203710071072103624062036100610621046285620 (.X 41 0x161400050800030800187800169000187000168c00227c00217c00207c001e6c001d6c001c6c00186800162800184c00140000161400186400162000185c00061000160c00154400144400124c201244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 28 0x169000168c00162800229020227c00208c20207c000a1c00217c000b1c001d84201d6c00142c301444001e6c001544001878001a5430186800186400185c001064201030000e5c200e30000f3000093c20091c0 36 22) (.L 23 0x187800187000185c001e6c001c6c000e5c200e30001d6c000d3000217430217c00043420040800207c00030800238030168c00160c001628001620000a1c00081c00091c0 30 24)) = true ∧
    ckA 10 272 1 6 3 true 39 0x971196119621862176218711571186117611072137110711721136250621621197209710061396100612872057207620871057108610561076103720072037100710721036100610621046295621 (.X 38 0x146000185c00147400129000146000129800146c001294002390202388000088002178002078001f78001d68001c68001b6800195c00185c00145800122000145400121800144c00120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 10 (.L 28 0x1298001294001220002198202178001f94201f78000814002078000914001c80201c6800102430103c001d6800113c00147400164430145800145400144c000e54200e28000c4c200c28000d280007342007140 38 18) (.L 23 0x147400146c00144c001d68001b68000c4c200c28001c68000b2800207030207800042c200408001f7800030800257c30129400120c0012200012180008140006140007140 29 20)) = true ∧
    ckA 9 33 2 7 4 false 31 0x1830182048204830832017306830083008200831873007230821172067200730072073204720473418311821482183218720682068210722872157386730 (.X 31 0x144c00033c001e68001d68001c68001b6800193c300d64000d3000006000005000185000170c00160c00154c00064c00144c001348000d4400064000033c000338000d2c000c2c000a1c00091c00081c0006140004080003080001002 2 4 21 (.L 13 0x64c00144c000614001850001c14201c68001b60201b68001e6800177820170c0003080004080 19 6) (.L 25 0x33800170c00160c001138300d44001e5c301e68001d58301d68000d30001c6800103030064000057030061400064c00154c001348000a54300a1c00094830091c00081c0004203004080 14 3)) = true ∧
    ckA 9 33 2 7 4 true 33 0x182048208730683018304720473508218731082007311831072308318721682173201720672008300722072073211731832048301821872068208321482157396731 (.X 31 0x1458000958300a24001830001800002020001f20001e50001e7400087000141400106c001a28001464001230001830000c5c00145800035400144c00124400103c000538000c34000c2c000a2400081c0003180005100003080001002 2 3 13 (.L 15 0x1414001e50000510001e74001f10201f2000077420081c000870000d70200c340012300012440002442003080 5 20) (.L 23 0xc2c000c5c000c34000f2c30103c00205c302020001c3430087000106c001f20000e6c30053800047c30051000141400144c00146400154c3003540006643003180003080 11 12)) = true ∧
    ckA 10 33 2 7 4 false 37 0x831082198216821972187211831482118218321083007300820072307220720983068309730873098206820972067208720483018304820182083204734173047201720732057386730 (.X 41 0x166400056430050800030800179000168800178c00168000227c00217c00207c001e6c001d6c001c6c001750001668001748001300001664001740001660001738000610001654001444001344001244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 25 0x168800168000166800227c00207c000a68300a1c00217c000b1c001d84201d6c00132c301344001e6c001444002478201790001750001740001738001030000e30000f3000093c20091c0 34 22) (.L 26 0x179000178c001738001e90301e6c001c8c301c6c000e30001d6c000d3000217430217c00043420040800207c00030800168000150c201654001668001660000a68300a1c00086030081c00091c0 36 23)) = true ∧
    ckA 10 33 2 7 4 true 39 0x83107310821973187319821682197218721183148211821832147351731732108300820072307220720983068308730982068209720672087204830183048201820832047201720732057396731 (.X 38 0x149400189430185c00149800138c00149400138400149000137c002388000088002178002078001f78001d68001c68001b6800195c00185c00144400135800143800135400143000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 13 (.L 25 0x138400137c001358002178001f78000858300814002078000914001c80201c6800102430103c001d6800113c002674201498001444001438001430000e28000c28000d280007342007140 33 19) (.L 26 0x1498001490001430001d98301d68001b90301b68000c28001c68000b2800207030207800042c200408001f7800030800137c00120c2013480013580013540008583008140006543006140007140 38 20)) = true ∧
    ckA 11 545 2 7 4 false 43 0x831a8210821a72198216821972187211831482118218321a83008300730a82008200723a7200722072098306830a7309730873098206820972067208720483018304820182083204734173047201720732057386730 (.X 42 0x17700005703005080003080019a80017a40019a000179c00268c00258c00248c00227c00217c00207c00197800177400194c00140000177000196c00176800196000061000175800154400144400124c201244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 30 0x17a400179c0017740026a420268c00249c20248c000a74300a1c00258c000b1c00219420217c00142c30144400227c001544002a882019a8001e5430197800196c00196000106c201030000e60200e30000f3000093c20091c0 41 23) (.L 28 0x19a80019a00019600022a830227c0020a030207c000e60200e3000217c000d3000258430258c00043420040800248c00030800279030179c00160c201758001774001768000a74300a1c00086830081c00091c0 42 25)) = true ∧
    ckA 11 545 2 7 4 true 45 0x8310731a8210821a721a7319731873198216821972187211831482118218321473517317321a8300830a82008200723a72007220720983068308730982068209720672087204830183048201820832047201720732057396731 (.X 39 0x15ac001bac301b680015b000139c0015ac0013a80015a40013a000269c202694000094002484002384002284002074001f74001e74001c68001b6800156400136000155c00135800155000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 13 (.L 30 0x13a80013a00013600024a82024840022a0202284000860300814002384000914001f8c201f7400102430103c00207400113c002c802015b000194430156400155c001550000e5c200e28000c50200c28000d280007342007140 42 19) (.L 28 0x15b00015a40015500020b0302074001ea4301e74000c50200c28001f74000b2800237c30238400042c2004080022840003080028883013a000120c2013480013600013580008603008140006583006140007140 44 21)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b200m : ckA 7 8 0 5 2 false 19 0x2600450046002514510025002601460105026501650061010503610026106510461035184510 (.X 20 0xa38000f38000a38001214000a14000844000840000308000f34000e34000c1c000b24000a240008180003180007180005100003000002000001002 9 11 16 (.L 11 0x818000318000840000308001240201214000408200510000a14000a24000b240 6 8) (.L 13 0xa38000a14000e34001214001134300844001048300840000818000718000c1c000b30300b240 14 10)) = true := g_6.1
lemma c_b200p : ckA 7 8 0 5 2 true 21 0x261026004610610065116510251551014601050265015100250046000503610126016500450035194511 (.X 21 0x102c00063400115000114c00100000123c00112c00102c00092c000518000f18000e34000634000c28000b2800092000070c00060c0005100003080001002 4 5 7 (.L 13 0xf1800060c00123c00070c00144820115000131c20114c00112c000b28000c280004302005100 6 15) (.L 11 0x112c00092c00114c00092000074c30070c00022030030800060c0005180005100 11 17)) = true := g_6.2.1
lemma c_b201m : ckA 8 8 0 5 2 false 25 0x7601460175016501260161010503761046107510651076004600750045006500261026006100050225142500510035184510 (.X 29 0x56000055800185400175400165400124c00144c00124400123c00100000123400122c000c2800040c001138001038000f38000038000d24000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 28 0x1244001234001138000d24001038000c2400084020081800073020071800051800056000055800185400165400175400145c20144c00124c00124400123400122c000d24000b24000c28000a240003282003080 17 18) (.L 24 0x56000051800185400081800175400102030103800145c20144c00113800124c00124400123400122c000d24000b24000c240008180007302007180005600005180005080003080 24 5)) = true := g_6.2.2.1
lemma c_b201p : ckA 8 8 0 5 2 true 27 0x751165117601460175016501260161012515510105037610461065107600460075004500650026102600610005022500510035194511 (.X 28 0x468000460000458001a6400006400185400175400165400104c00144c00104400124400103c001030001028000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001002 2 3 7 (.L 28 0x103c001030000f34000c20000e34000b2000073820071400062c20061400041400046000045800185400165400175400145c20144c00104c00103c001030001028000c20000a20000b240009200003242003080 15 16) (.L 24 0x460000414001854000714001754000e1c300e3400145c20144c000f3400104c00103c001030001028000c20000a20000b2000071400062c2006140004600004140004080003080 24 4)) = true := g_6.2.2.2.1
lemma c_b202m : ckA 9 136 0 5 2 false 31 0x2610460076007500761075102600860161008501050285108610650045008500510025142500461065102601610105038600760146017501650135184510 (.X 30 0x131c001678001d44001c4400116c000b28001a2800194c201928001660000e5000175000165000155000131c00121c00114000073c000e34000e30000d30000b00000a000007200009200007180005080004080003080001002 2 3 21 (.L 29 0x165000175000167800055c200508000b78300b28000408001a2800091020092000126830121c00072000071800073c001c18201c44001b3c20116c001d440016780018742016600017500016500015500003542003080 20 22) (.L 16 0x1650000e50001660000e30001d60301d4400103030114000116c000f6c30073c0007200009200004243004080003080 20 22)) = true := g_6.2.2.2.2.1
lemma c_b202p : ckA 9 136 0 5 2 true 33 0x861046104600760075002515510175012600760185116511751165014601650045008500610026105100250086016510761005028501050386006101260135194511 (.X 31 0x75800145820155000056800150000031400058000097c001e44001d44001170001b68000568001364000c1c000e1c000e6000135c00075800155000134800114000053c000e34000c2c0007280009200007180005100003080001002 2 3 7 (.L 25 0x51000053c000580001d10201d44001c3c201170000880200920001e4400097c001878200e60000d7c200e34000e1c00071800072800191820136400172820135c0013480002482003080 4 5) (.L 13 0xe1c000c1c000e60000c2c001e60301e4400102c301140001170000f7030053c0003140003080 7 14)) = true := g_6.2.2.2.2.2.1
lemma c_b210m : ckA 8 16 1 6 3 false 25 0x5711761107213711071172110612572076200613571056107610372007203710071072103624062036100610621046285620 (.X 31 0x1214000508000308000f58000f5000125c00185c00164c00154c00144c00122800110000121400122000061000120c000f40001140000040000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 16 0x125c00122800185c000a1c00156020154c000b1c00164c00112c301140000f58000f40000f30000e3000093820091c0 23 18) (.L 19 0xf58000f50000f3000164c00144c000d3000154c00043420040800185430185c00030800125c00120c001228001220000a1c00081c00091c0 22 15)) = true := g_6.2.2.2.2.2.2.1
lemma c_b210p : ckA 8 16 1 6 3 true 27 0x762157117611072137110711721136250621621106125720762006135710561076103720072037100710721036100610621046295621 (.X 29 0xd48001244000d5c000d48000d5400106800006800106000196000175000165000155000134400124400102000101800100c000d38000f38000d28000c28000b280009140008140007140006140004080003080001002 5 7 10 (.L 16 0x1060001020001960000814001664201650000914001750000f24300f38000d5c000d38000d28000c280007302007140 24 16) (.L 19 0xd5c000d54000d28001750001550000b2800165000042c20040800195830196000030800106000100c0010200010180008140006140007140 23 13)) = true := g_6.2.2.2.2.2.2.2.1
lemma c_b211m : ckA 9 16 1 6 3 false 31 0x3720371057105610572076207210072007108620872036243610861006206210061206100721071137117211761006138710871157118611761146285620 (.X 43 0xe4000151c000f40000f34001564001464001e60001d6000185c001a00000f4c001c2000086c001a64000064001564001464001858000538001738001638000c1c00151c00141c000b1c000e0c000f48001348000844000744000f40000e40000f34000e34000c24000b24000a240008180007180005080004080003080001002 2 4 19 (.L 19 0x141c000744000718001464000844000818001a64001c20001e68201e60001d70201d6000185c001738000538000e0c0005080003080004080 7 20) (.L 21 0x1738001638000e3400185c001858000f34001d60000f48001c74301c20001b4830086c000844000744000c1c000b1c000c24000b24000a240004283004080 14 23)) = true := g_6.2.2.2.2.2.2.2.2.1
lemma c_b211p : ckA 9 16 1 6 3 true 33 0x371087203720571056103625861107108711072176218621761157113610861072100720621006120610621106217620572007110613761087107211371146295621 (.X 39 0xd54001654000628000b2800160000204000097c00067c001078001d14000570001b2c001468001a34001064000d64001460000d6000035c00065c001654000d5400144c000e4800064400054400103c000d3c000e30000d30000628000b2800092000031c00061c0006100005100003080001002 2 3 10 (.L 21 0x64400061000067c00054400051000097c001d14000920002074202040001e2020107800103c000d3c001a34000d6000146800146000144c00024c2003080 17 6) (.L 19 0xd64000d3c000d3000106400103c000e30002040000e48001d80301d14001c4830057000054400064400065c00061c00035c00031c0003080 25 13)) = true := g_6.2.2.2.2.2.2.2.2.2.1
lemma c_b212m : ckA 10 272 1 6 3 false 37 0x9711961187115711861176110721371107117211972097100613961006128720572096208620762087105710861056107610372007203710071072103624062036100610621046285620 (.X 41 0x161400050800030800187800169000187000168c00227c00217c00207c001e6c001d6c001c6c00186800162800184c00140000161400186400162000185c00061000160c00154400144400124c201244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 28 0x169000168c00162800229020227c00208c20207c000a1c00217c000b1c001d84201d6c00142c301444001e6c001544001878001a5430186800186400185c001064201030000e5c200e30000f3000093c20091c0 36 22) (.L 23 0x187800187000185c001e6c001c6c000e5c200e30001d6c000d3000217430217c00043420040800207c00030800238030168c00160c001628001620000a1c00081c00091c0 30 24)) = true := g_6.2.2.2.2.2.2.2.2.2.2.1
lemma c_b212p : ckA 10 272 1 6 3 true 39 0x971196119621862176218711571186117611072137110711721136250621621197209710061396100612872057207620871057108610561076103720072037100710721036100610621046295621 (.X 38 0x146000185c00147400129000146000129800146c001294002390202388000088002178002078001f78001d68001c68001b6800195c00185c00145800122000145400121800144c00120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 10 (.L 28 0x1298001294001220002198202178001f94201f78000814002078000914001c80201c6800102430103c001d6800113c00147400164430145800145400144c000e54200e28000c4c200c28000d280007342007140 38 18) (.L 23 0x147400146c00144c001d68001b68000c4c200c28001c68000b2800207030207800042c200408001f7800030800257c30129400120c0012200012180008140006140007140 29 20)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b220m : ckA 9 33 2 7 4 false 31 0x1830182048204830832017306830083008200831873007230821172067200730072073204720473418311821482183218720682068210722872157386730 (.X 31 0x144c00033c001e68001d68001c68001b6800193c300d64000d3000006000005000185000170c00160c00154c00064c00144c001348000d4400064000033c000338000d2c000c2c000a1c00091c00081c0006140004080003080001002 2 4 21 (.L 13 0x64c00144c000614001850001c14201c68001b60201b68001e6800177820170c0003080004080 19 6) (.L 25 0x33800170c00160c001138300d44001e5c301e68001d58301d68000d30001c6800103030064000057030061400064c00154c001348000a54300a1c00094830091c00081c0004203004080 14 3)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b220p : ckA 9 33 2 7 4 true 33 0x182048208730683018304720473508218731082007311831072308318721682173201720672008300722072073211731832048301821872068208321482157396731 (.X 31 0x1458000958300a24001830001800002020001f20001e50001e7400087000141400106c001a28001464001230001830000c5c00145800035400144c00124400103c000538000c34000c2c000a2400081c0003180005100003080001002 2 3 13 (.L 15 0x1414001e50000510001e74001f10201f2000077420081c000870000d70200c340012300012440002442003080 5 20) (.L 23 0xc2c000c5c000c34000f2c30103c00205c302020001c3430087000106c001f20000e6c30053800047c30051000141400144c00146400154c3003540006643003180003080 11 12)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b221m : ckA 10 33 2 7 4 false 37 0x831082198216821972187211831482118218321083007300820072307220720983068309730873098206820972067208720483018304820182083204734173047201720732057386730 (.X 41 0x166400056430050800030800179000168800178c00168000227c00217c00207c001e6c001d6c001c6c001750001668001748001300001664001740001660001738000610001654001444001344001244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 25 0x168800168000166800227c00207c000a68300a1c00217c000b1c001d84201d6c00132c301344001e6c001444002478201790001750001740001738001030000e30000f3000093c20091c0 34 22) (.L 26 0x179000178c001738001e90301e6c001c8c301c6c000e30001d6c000d3000217430217c00043420040800207c00030800168000150c201654001668001660000a68300a1c00086030081c00091c0 36 23)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b221p : ckA 10 33 2 7 4 true 39 0x83107310821973187319821682197218721183148211821832147351731732108300820072307220720983068308730982068209720672087204830183048201820832047201720732057396731 (.X 38 0x149400189430185c00149800138c00149400138400149000137c002388000088002178002078001f78001d68001c68001b6800195c00185c00144400135800143800135400143000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 13 (.L 25 0x138400137c001358002178001f78000858300814002078000914001c80201c6800102430103c001d6800113c002674201498001444001438001430000e28000c28000d280007342007140 33 19) (.L 26 0x1498001490001430001d98301d68001b90301b68000c28001c68000b2800207030207800042c200408001f7800030800137c00120c2013480013580013540008583008140006543006140007140 38 20)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b222m : ckA 11 545 2 7 4 false 43 0x831a8210821a72198216821972187211831482118218321a83008300730a82008200723a7200722072098306830a7309730873098206820972067208720483018304820182083204734173047201720732057386730 (.X 42 0x17700005703005080003080019a80017a40019a000179c00268c00258c00248c00227c00217c00207c00197800177400194c00140000177000196c00176800196000061000175800154400144400124c201244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 30 0x17a400179c0017740026a420268c00249c20248c000a74300a1c00258c000b1c00219420217c00142c30144400227c001544002a882019a8001e5430197800196c00196000106c201030000e60200e30000f3000093c20091c0 41 23) (.L 28 0x19a80019a00019600022a830227c0020a030207c000e60200e3000217c000d3000258430258c00043420040800248c00030800279030179c00160c201758001774001768000a74300a1c00086830081c00091c0 42 25)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b222p : ckA 11 545 2 7 4 true 45 0x8310731a8210821a721a7319731873198216821972187211831482118218321473517317321a8300830a82008200723a72007220720983068308730982068209720672087204830183048201820832047201720732057396731 (.X 39 0x15ac001bac301b680015b000139c0015ac0013a80015a40013a000269c202694000094002484002384002284002074001f74001e74001c68001b6800156400136000155c00135800155000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 13 (.L 30 0x13a80013a00013600024a82024840022a0202284000860300814002384000914001f8c201f7400102430103c00207400113c002c802015b000194430156400155c001550000e5c200e28000c50200c28000d280007342007140 42 19) (.L 28 0x15b00015a40015500020b0302074001ea4301e74000c50200c28001f74000b2800237c30238400042c2004080022840003080028883013a000120c2013480013600013580008603008140006583006140007140 44 21)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_7 :
    ckA 8 20 0 6 3 false 20 0x26005710570027017610710106032700271057016100760171000602760056003614261046185610 (.X 22 0xf34000918000908000f0000094c00024c000f48000048000544000e40000f34000e34000534000c1c000b1c0008280009180008180007180005100003083001002 10 8 18 (.L 13 0x718000918000c1c00094c00113030054400044c300510000534000e34000e40000a403008280 6 7) (.L 11 0x534000f34000544000f48000c44200c1c000b48200b1c0007180008180008280 13 5)) = true ∧
    ckA 8 20 0 6 3 true 22 0x7611570176012701710161015710761006035700560076002710270071000602260061004619561136152611 (.X 21 0x65400025400064c00144c000d44001244000d40000040000c2c000d38000f38000d28000c28000b2800061c00091c00081c0006100005100003082001003 4 5 7 (.L 19 0xd38000d28000f38000c2800093c20091c00083020081c00061c00064c00144c001250201244000d44000d28000c2c000b2800052c2005100 14 13) (.L 18 0x64c00061c00144c00091c001250201244000f24300f38000d44000d38000d28000c2800091c00083020081c00061c0006100005100 19 6)) = true ∧
    ckA 9 20 0 6 3 false 26 0x87015701860176012701710106038710571086107610870057008600560076002710270071000602260061004618561036142610 (.X 30 0x66400065c001958001858001758001350001550001348001340001108001338001330000d2c00001400123c00113c00103c00023c000e28000d28000c28000b2800061c00091c00081c0006100000100005100003082001003 4 5 7 (.L 28 0x134800133800123c000e2800113c000d2800094420091c00083420081c00061c00066400065c001958001758001858001560201550001350001348001338001330000e28000c28000d2c000b2800052c2005100 18 19) (.L 24 0x66400061c00195800091c00185800112430113c00156020155000123c001350001348001338001330000e28000c28000d2800091c00083420081c00066400061c0006100005100 25 6)) = true ∧
    ckA 9 20 0 6 3 true 28 0x8710270171018600870057007610571061002600271006036101710027008701761186110602860176015701760056003615261146195611 (.X 31 0x103c000928000b2800093800094c001b40001840001740001b54001a64001064001814001714001614001550001348000e4400023c00103c000e34000930000b00000c1c000928000b280009200007200007180005100003083001002 6 7 19 (.L 14 0x93800094c000e34001348001634301614000448300510001814001840001064001a640006683007180 14 9) (.L 18 0x1b40001840001740001b54001814001714001550001614001150200e44000d58200e34000938000930000920000c1c0007200007180 16 27)) = true ∧
    ckA 10 276 0 6 3 false 32 0x27109710710027009700960157008700560096002701710106039610861057107600860061002600570187018601760176108710060297013614261046185610 (.X 31 0x718001f74000d14001d14001e4c001d7000136c00056800193c00183c001000000f5c00135800155000135000134800114820111c00101c00001c000f38000d30000d08000c08000b20000a200009200007180005100003083001002 8 9 25 (.L 29 0x1d14000510001f74000a10200a2000107c30101c000b2000071800152c201550001e18301e4c00135000136c00135800186c20183c000e58200f3800193c001f74001c64201d70001d140005100005680009682009200 5 29) (.L 16 0x1d14000d14001d70000d3000197030193c001730300f5c000f38001638301358001350001550000b54300b200009200 5 29)) = true ∧
    ckA 10 276 0 6 3 true 34 0x2710861127005700870061019700971056009600060327017101571087107610760086002600870196016100710096119701060257017601860176113615261146195611 (.X 31 0x1c5c000a2000212c000270002028200480000b7c001e44001d44001c5c001b5c001a5c001164001760001754001654001448001348001140000c3c000638000d20000c20000b20000a2000092000061c0006140004000003083001002 5 6 25 (.L 16 0xb20000c20000b7c000c3c001e7c301e4400193c30116400114000184030176000175400165400075830061c0006140 8 11) (.L 29 0xb2000092000212c000e2420063800148430144800061c00134800161c201654001a4c301a5c001754001b5c001760001d6c201d44001060201140001e4400212c001f78200b7c000b20000920000d200005342006140 8 11)) = true ∧
    ckA 9 40 1 7 4 false 26 0x68118711082138110811821107126820872007136810671087103820082038100810821007203710071072105728672047243720 (.X 32 0x131c00071000051000105c00105400136000196000175000165000155000132c00120800131c001324000018001314001044001244000244001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 10 (.L 16 0x136000132c001960000b20001664201650000c2000175000123030124400105c001044001034000f34000a3c200a200 24 19) (.L 19 0x105c001054001034001750001550000e3400165000063820061000195830196000051000136000131400132c001324000b20000920000a200 23 16)) = true ∧
    ckA 9 40 1 7 4 true 28 0x6820872038113810671068108710382007100820821008107211072187210712082107138211081187116811721037104725372157296721 (.X 30 0xa38000f38001b68000a68001924001160001754001654000a54001150000c4c00054c000c4800114800023c000c40001140000c34000a38000f38000d00000c1c000a2c00092c000a200009200007180005100003083001002 6 7 21 (.L 20 0xc4c000c48000c4000054c001148001140000510001160001710301754001660301654000a54000a2c000a2000092c0009200019240006643007180 19 12) (.L 12 0xa54000a68001654001b6800185820116000146c201150001148000c48000c1c0007180 21 10)) = true ∧
    ckA 10 40 1 7 4 false 32 0x38100820382082100810681098103710971038110811982097208710671007107210071207206811981197118711872068200713821108215728672047243720 (.X 43 0xe34000f40000f3400064c00132000003c001e70001f70001e38001c74001418001c6c000e6c000664000654001a48001948000060000f6000065c00125c000e2c00161400151400064c001420000220001320001244000f40000e40000e28000f34000e34000c24000b24000a2400021c00081c0006100005100003082001003 9 12 22 (.L 19 0x66400065c00141800194800125c001420001a4800081c001f68201f70001d1c201c74001e70001e38000e2c000e28000b24000a24000c240 25 6) (.L 21 0x1e38000e6c000e40001e70001c6c000f40001f70000f60001a7c301a4800116030124400125c00065c000654000610001514000510001614000c58300c240 14 30)) = true ∧
    ckA 10 40 1 7 4 true 34 0x3810382082107211681098100721371007139710081108213811821198206820872087106710721008209721081007109811681187110712971187214725372157296721 (.X 39 0x1b64001e6c000c18000d7c00217c00207c000278000430001f2c001e6c001d40001c40001764001664001c64001b64001364000e6800106000196000175000165000155000134400124400103c000e28000724000d18000c18000b18000a180009180007200007140006140004000003083001002 8 7 21 (.L 21 0xd18000b18000a18000d7c001f2c000e2800217c000e68001d84301d40000f6830103c0010600019600017640016640017500016500015500008543007200 6 13) (.L 19 0x1c64001960001364001c40001060001344001d4000124400217420217c00204820207c000d7c000d180009180006140007240007140007200 25 28)) = true ∧
    ckA 11 552 1 7 4 false 38 0xa711382068119811081008200720381187119711a81198106710682068100712071082103810a8200821a810a71087109710a720982082110713081187209720721037104724372057286720 (.X 42 0x93000072c000630200718001f58001694001490002374002274001684001484000700001680001480001f14001128001e28001d7000166c001a38001938000760000060000e5c00165400055400144c001224001124001024000f24000e3400093000072c000508000a200009200007180005100002100003083001002 29 35 21 (.L 24 0x1224001024000f24000b4820072c001a40201a38000d3c200e34000760000e5c00246020149000135c20144c00148000168000166c00169400226c202274001c94201d700023740 9 18) (.L 22 0x165400168400168000055400148400148000051000144c00191030193800174c300e5c000e34000f34300f24001124000920001128000a20001e280023783023740 21 22)) = true ∧
    ckA 11 552 1 7 4 true 40 0xa710a8206811a8103810721107210713981068103820821037109710981197218721682098208720871067107210871197110821381108118211a8110810a72108200710a71107124725372157296721 (.X 41 0x81000208400228400182020185c002780000e80002098002540002090000970000288001c8c002084002284002030001f4c001e4c001c74001c1c00116c00136800106400005c00185c00165000155000134800111800103c000e2c000d2c000c2c000a100009100008100007100006100005100003083001002 11 13 10 (.L 20 0x910000710000610000970001c1c001118001c8c00116c001e8c301e4c00126c301348001368002768302780000e80002030000e2c000c2c000d2c0 4 9) (.L 26 0x2090002780002098001f90201f4c001a9c201368001598201550001e4c001650002378201c8c001d58201c74001c1c000710000a10000510001928201064000f1420103c002540000d94200d2c0 36 32)) = true ∧
    ckA 10 81 2 8 5 false 32 0x9310921792198211931492119219321093008300920082208207930983008237920782098204930193049201920932018304820182083206838783058344830 (.X 33 0x145800075830071000051000107c001078001470001d70001b60001a6000196000145c00120800145800145400001800144c001044001244000244001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 18 0x147000145c001d70000b5c300b20001a74201a60000c20001b60001230301244001f6c20107c001044001034000f34000a3c200a200 28 20) (.L 24 0x107c001078001034001b7c301b60001978301960000e34001a60000638200610001d68301d7000051000147000131420144c00145c001454000b5c300b20000954300920000a200 31 16)) = true ∧
    ckA 10 81 2 8 5 true 34 0x1920193049208321183179209320493009311820982078201921193149219321793098308320482008310930092008200822982179210823092198315835483168397831 (.X 31 0x634001d34301e7400216c00206c000278001b7c001e74001c5c001b68001918001718000f60001758001548001448001348001140000640000f38000634000c24000824000424000b24000a2400081c0006140004000003083001002 7 8 25 (.L 25 0xb24000c24000a2400212c30216c00203030206c001828300f60001b7c000f38001c7c301c5c00163830175800171800061400191800151430154800146430144800134800074c30081c0 9 11) (.L 13 0x1718000640001c5c001140001f70201b7c001a44201b6800206c000c80200c2400082400081c0 6 23)) = true ∧
    ckA 11 81 2 8 5 false 38 0x9310921a9217921a82198211931492119219321093008300920082308220820a9307930a8309830a9207920a820782098204930193049201920932018304820182083206838783058344830 (.X 42 0x176800076830071000051000189400178c001890001784002380002280002180001f70001e70001d7000185400176c00184c00140800176800184400176400183c000018001758001548001448001348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 25 0x178c00178400176c002380002180000b6c300b20002280000c20001e88201e70001430301448001f7000154800257c20189400185400184400183c001134000f34001034000a40200a200 35 23) (.L 26 0x189400189000183c001f94301f70001d90301d70000f34001e70000e3400227830228000063820061000218000051000178400161420175800176c001764000b6c300b20000964300920000a200 37 24)) = true ∧
    ckA 11 81 2 8 5 true 40 0x83179214930192083211831093149207920a820a920932019301820982078209831a930793098308320482008230921982119314921192193210920a8310930a9210820a82108225835483168397831 (.X 41 0x91000274400229c30238800095c002744001e4400115800263c001174001c9400028c001c90002388001184001c80001f64001e64001d64001c6c001368001960000f1c00005c00095c001650001550001348001140000f14000e2c000d2c000c2c000a100009100008100007100006100005100003083001002 11 13 12 (.L 24 0xa10000810000610002428301c90001b20301c6c001a18301368001c80001348001f80301f64001848301960001e64001e44001184001140000e84300e2c000c40300c2c000d2c0 4 10) (.L 22 0x1158001e44001174001650001e64001d64001550001f64002554201c9400207c201c80001c6c00086c200810000710000510000f1c000f1400263c000d98200d2c0 22 17)) = true ∧
    ckA 12 1105 2 8 5 false 44 0x931b9210921b821a9217921a82198211931492119219321b93009300830b92009200823b82008220820a9307930b830a8309830a9207920a820782098204930193049201920932018304820182083206838783058344830 (.X 43 0x1874000774300710000510001aac0018a8001aa40018a0002790002690002590002380002280002180001a7c001878001a50001508001874001a7000186c001a6400001800185c001648001548001350201348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 30 0x18a80018a00018780027a82027900025a0202590000b78300b20002690000c20002298202280001530301548002380001648002b8c201aac001f58301a7c001a70001a64001170201134000f64200f34001034000a40200a200 42 24) (.L 28 0x1aac001aa4001a640023ac3023800021a4302180000f64200f34002280000e340026883026900006382006100025900005100028943018a000171420185c00187800186c000b78300b2000096c300920000a200 43 26)) = true ∧
    ckA 12 1105 2 8 5 true 52 0xb9316931593109310831b9210921b821a9317931b831a8319831a9217921a82198214931193149211921932118318321b9300930b92009200823b82008220820a93079309830a9207920a82078209820493019304920192093204820182083206839783158354831 (.X 48 0x17bc001dbc301d700015cc0032c40017c00015a4002a080017bc0015b80022800017b40015b0002b9c002a9c0028a420289c00029c00268c00258c00248c002278002178002078001f78000070001d7000176c001568001764001560001758000f34001550001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 4 6 12 (.X 11 0x17c00017b4001764001758001030000e58200e30000f34000d300006342006100 49 50 19 (.L 29 0x15b00015680015600024b020248c000a68300a1c00086030081c00258c00091c002094202078000f24300f30001f78001030002d7c2017b40019403017640017c00021c0302178001f780022800022780031883032c40 44 21) (.X 8 0x15b80015b00015cc002bcc202b9c002a9c0032a82032c40 46 21 29 (.L 12 0x17c00017b40021c0302178001fb4301f7800207800258030258c00268c002e983015b80 48 23) (.L 13 0x17c00017b40021c0302178001fb4301f7800207800258030258c00248c002c903015b00015b80 48 23))) (.X 7 0x15b80015680015600015500005503005100006100 7 9 12 (.L 27 0x15b80015680026b820268c000a68300a1c00258c000b1c00209420207800122c3012440021780013440030842017c0001b4c30176c001764001758001064201030000e58200e30000f3000093c20091c0 46 21) (.L 7 0x1568001560000a68300a1c00086030081c00091c0 26 21))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b300m : ckA 8 20 0 6 3 false 20 0x26005710570027017610710106032700271057016100760171000602760056003614261046185610 (.X 22 0xf34000918000908000f0000094c00024c000f48000048000544000e40000f34000e34000534000c1c000b1c0008280009180008180007180005100003083001002 10 8 18 (.L 13 0x718000918000c1c00094c00113030054400044c300510000534000e34000e40000a403008280 6 7) (.L 11 0x534000f34000544000f48000c44200c1c000b48200b1c0007180008180008280 13 5)) = true := g_7.1
lemma c_b300p : ckA 8 20 0 6 3 true 22 0x7611570176012701710161015710761006035700560076002710270071000602260061004619561136152611 (.X 21 0x65400025400064c00144c000d44001244000d40000040000c2c000d38000f38000d28000c28000b2800061c00091c00081c0006100005100003082001003 4 5 7 (.L 19 0xd38000d28000f38000c2800093c20091c00083020081c00061c00064c00144c001250201244000d44000d28000c2c000b2800052c2005100 14 13) (.L 18 0x64c00061c00144c00091c001250201244000f24300f38000d44000d38000d28000c2800091c00083020081c00061c0006100005100 19 6)) = true := g_7.2.1
lemma c_b301m : ckA 9 20 0 6 3 false 26 0x87015701860176012701710106038710571086107610870057008600560076002710270071000602260061004618561036142610 (.X 30 0x66400065c001958001858001758001350001550001348001340001108001338001330000d2c00001400123c00113c00103c00023c000e28000d28000c28000b2800061c00091c00081c0006100000100005100003082001003 4 5 7 (.L 28 0x134800133800123c000e2800113c000d2800094420091c00083420081c00061c00066400065c001958001758001858001560201550001350001348001338001330000e28000c28000d2c000b2800052c2005100 18 19) (.L 24 0x66400061c00195800091c00185800112430113c00156020155000123c001350001348001338001330000e28000c28000d2800091c00083420081c00066400061c0006100005100 25 6)) = true := g_7.2.2.1
lemma c_b301p : ckA 9 20 0 6 3 true 28 0x8710270171018600870057007610571061002600271006036101710027008701761186110602860176015701760056003615261146195611 (.X 31 0x103c000928000b2800093800094c001b40001840001740001b54001a64001064001814001714001614001550001348000e4400023c00103c000e34000930000b00000c1c000928000b280009200007200007180005100003083001002 6 7 19 (.L 14 0x93800094c000e34001348001634301614000448300510001814001840001064001a640006683007180 14 9) (.L 18 0x1b40001840001740001b54001814001714001550001614001150200e44000d58200e34000938000930000920000c1c0007200007180 16 27)) = true := g_7.2.2.2.1
lemma c_b302m : ckA 10 276 0 6 3 false 32 0x27109710710027009700960157008700560096002701710106039610861057107600860061002600570187018601760176108710060297013614261046185610 (.X 31 0x718001f74000d14001d14001e4c001d7000136c00056800193c00183c001000000f5c00135800155000135000134800114820111c00101c00001c000f38000d30000d08000c08000b20000a200009200007180005100003083001002 8 9 25 (.L 29 0x1d14000510001f74000a10200a2000107c30101c000b2000071800152c201550001e18301e4c00135000136c00135800186c20183c000e58200f3800193c001f74001c64201d70001d140005100005680009682009200 5 29) (.L 16 0x1d14000d14001d70000d3000197030193c001730300f5c000f38001638301358001350001550000b54300b200009200 5 29)) = true := g_7.2.2.2.2.1
lemma c_b302p : ckA 10 276 0 6 3 true 34 0x2710861127005700870061019700971056009600060327017101571087107610760086002600870196016100710096119701060257017601860176113615261146195611 (.X 31 0x1c5c000a2000212c000270002028200480000b7c001e44001d44001c5c001b5c001a5c001164001760001754001654001448001348001140000c3c000638000d20000c20000b20000a2000092000061c0006140004000003083001002 5 6 25 (.L 16 0xb20000c20000b7c000c3c001e7c301e4400193c30116400114000184030176000175400165400075830061c0006140 8 11) (.L 29 0xb2000092000212c000e2420063800148430144800061c00134800161c201654001a4c301a5c001754001b5c001760001d6c201d44001060201140001e4400212c001f78200b7c000b20000920000d200005342006140 8 11)) = true := g_7.2.2.2.2.2.1
lemma c_b310m : ckA 9 40 1 7 4 false 26 0x68118711082138110811821107126820872007136810671087103820082038100810821007203710071072105728672047243720 (.X 32 0x131c00071000051000105c00105400136000196000175000165000155000132c00120800131c001324000018001314001044001244000244001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 10 (.L 16 0x136000132c001960000b20001664201650000c2000175000123030124400105c001044001034000f34000a3c200a200 24 19) (.L 19 0x105c001054001034001750001550000e3400165000063820061000195830196000051000136000131400132c001324000b20000920000a200 23 16)) = true := g_7.2.2.2.2.2.2.1
lemma c_b310p : ckA 9 40 1 7 4 true 28 0x6820872038113810671068108710382007100820821008107211072187210712082107138211081187116811721037104725372157296721 (.X 30 0xa38000f38001b68000a68001924001160001754001654000a54001150000c4c00054c000c4800114800023c000c40001140000c34000a38000f38000d00000c1c000a2c00092c000a200009200007180005100003083001002 6 7 21 (.L 20 0xc4c000c48000c4000054c001148001140000510001160001710301754001660301654000a54000a2c000a2000092c0009200019240006643007180 19 12) (.L 12 0xa54000a68001654001b6800185820116000146c201150001148000c48000c1c0007180 21 10)) = true := g_7.2.2.2.2.2.2.2.1
lemma c_b311m : ckA 10 40 1 7 4 false 32 0x38100820382082100810681098103710971038110811982097208710671007107210071207206811981197118711872068200713821108215728672047243720 (.X 43 0xe34000f40000f3400064c00132000003c001e70001f70001e38001c74001418001c6c000e6c000664000654001a48001948000060000f6000065c00125c000e2c00161400151400064c001420000220001320001244000f40000e40000e28000f34000e34000c24000b24000a2400021c00081c0006100005100003082001003 9 12 22 (.L 19 0x66400065c00141800194800125c001420001a4800081c001f68201f70001d1c201c74001e70001e38000e2c000e28000b24000a24000c240 25 6) (.L 21 0x1e38000e6c000e40001e70001c6c000f40001f70000f60001a7c301a4800116030124400125c00065c000654000610001514000510001614000c58300c240 14 30)) = true := g_7.2.2.2.2.2.2.2.2.1
lemma c_b311p : ckA 10 40 1 7 4 true 34 0x3810382082107211681098100721371007139710081108213811821198206820872087106710721008209721081007109811681187110712971187214725372157296721 (.X 39 0x1b64001e6c000c18000d7c00217c00207c000278000430001f2c001e6c001d40001c40001764001664001c64001b64001364000e6800106000196000175000165000155000134400124400103c000e28000724000d18000c18000b18000a180009180007200007140006140004000003083001002 8 7 21 (.L 21 0xd18000b18000a18000d7c001f2c000e2800217c000e68001d84301d40000f6830103c0010600019600017640016640017500016500015500008543007200 6 13) (.L 19 0x1c64001960001364001c40001060001344001d4000124400217420217c00204820207c000d7c000d180009180006140007240007140007200 25 28)) = true := g_7.2.2.2.2.2.2.2.2.2.1
lemma c_b312m : ckA 11 552 1 7 4 false 38 0xa711382068119811081008200720381187119711a81198106710682068100712071082103810a8200821a810a71087109710a720982082110713081187209720721037104724372057286720 (.X 42 0x93000072c000630200718001f58001694001490002374002274001684001484000700001680001480001f14001128001e28001d7000166c001a38001938000760000060000e5c00165400055400144c001224001124001024000f24000e3400093000072c000508000a200009200007180005100002100003083001002 29 35 21 (.L 24 0x1224001024000f24000b4820072c001a40201a38000d3c200e34000760000e5c00246020149000135c20144c00148000168000166c00169400226c202274001c94201d700023740 9 18) (.L 22 0x165400168400168000055400148400148000051000144c00191030193800174c300e5c000e34000f34300f24001124000920001128000a20001e280023783023740 21 22)) = true := g_7.2.2.2.2.2.2.2.2.2.2.1
lemma c_b312p : ckA 11 552 1 7 4 true 40 0xa710a8206811a8103810721107210713981068103820821037109710981197218721682098208720871067107210871197110821381108118211a8110810a72108200710a71107124725372157296721 (.X 41 0x81000208400228400182020185c002780000e80002098002540002090000970000288001c8c002084002284002030001f4c001e4c001c74001c1c00116c00136800106400005c00185c00165000155000134800111800103c000e2c000d2c000c2c000a100009100008100007100006100005100003083001002 11 13 10 (.L 20 0x910000710000610000970001c1c001118001c8c00116c001e8c301e4c00126c301348001368002768302780000e80002030000e2c000c2c000d2c0 4 9) (.L 26 0x2090002780002098001f90201f4c001a9c201368001598201550001e4c001650002378201c8c001d58201c74001c1c000710000a10000510001928201064000f1420103c002540000d94200d2c0 36 32)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b320m : ckA 10 81 2 8 5 false 32 0x9310921792198211931492119219321093008300920082208207930983008237920782098204930193049201920932018304820182083206838783058344830 (.X 33 0x145800075830071000051000107c001078001470001d70001b60001a6000196000145c00120800145800145400001800144c001044001244000244001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 18 0x147000145c001d70000b5c300b20001a74201a60000c20001b60001230301244001f6c20107c001044001034000f34000a3c200a200 28 20) (.L 24 0x107c001078001034001b7c301b60001978301960000e34001a60000638200610001d68301d7000051000147000131420144c00145c001454000b5c300b20000954300920000a200 31 16)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b320p : ckA 10 81 2 8 5 true 34 0x1920193049208321183179209320493009311820982078201921193149219321793098308320482008310930092008200822982179210823092198315835483168397831 (.X 31 0x634001d34301e7400216c00206c000278001b7c001e74001c5c001b68001918001718000f60001758001548001448001348001140000640000f38000634000c24000824000424000b24000a2400081c0006140004000003083001002 7 8 25 (.L 25 0xb24000c24000a2400212c30216c00203030206c001828300f60001b7c000f38001c7c301c5c00163830175800171800061400191800151430154800146430144800134800074c30081c0 9 11) (.L 13 0x1718000640001c5c001140001f70201b7c001a44201b6800206c000c80200c2400082400081c0 6 23)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b321m : ckA 11 81 2 8 5 false 38 0x9310921a9217921a82198211931492119219321093008300920082308220820a9307930a8309830a9207920a820782098204930193049201920932018304820182083206838783058344830 (.X 42 0x176800076830071000051000189400178c001890001784002380002280002180001f70001e70001d7000185400176c00184c00140800176800184400176400183c000018001758001548001448001348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 25 0x178c00178400176c002380002180000b6c300b20002280000c20001e88201e70001430301448001f7000154800257c20189400185400184400183c001134000f34001034000a40200a200 35 23) (.L 26 0x189400189000183c001f94301f70001d90301d70000f34001e70000e3400227830228000063820061000218000051000178400161420175800176c001764000b6c300b20000964300920000a200 37 24)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b321p : ckA 11 81 2 8 5 true 40 0x83179214930192083211831093149207920a820a920932019301820982078209831a930793098308320482008230921982119314921192193210920a8310930a9210820a82108225835483168397831 (.X 41 0x91000274400229c30238800095c002744001e4400115800263c001174001c9400028c001c90002388001184001c80001f64001e64001d64001c6c001368001960000f1c00005c00095c001650001550001348001140000f14000e2c000d2c000c2c000a100009100008100007100006100005100003083001002 11 13 12 (.L 24 0xa10000810000610002428301c90001b20301c6c001a18301368001c80001348001f80301f64001848301960001e64001e44001184001140000e84300e2c000c40300c2c000d2c0 4 10) (.L 22 0x1158001e44001174001650001e64001d64001550001f64002554201c9400207c201c80001c6c00086c200810000710000510000f1c000f1400263c000d98200d2c0 22 17)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b322m : ckA 12 1105 2 8 5 false 44 0x931b9210921b821a9217921a82198211931492119219321b93009300830b92009200823b82008220820a9307930b830a8309830a9207920a820782098204930193049201920932018304820182083206838783058344830 (.X 43 0x1874000774300710000510001aac0018a8001aa40018a0002790002690002590002380002280002180001a7c001878001a50001508001874001a7000186c001a6400001800185c001648001548001350201348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 30 0x18a80018a00018780027a82027900025a0202590000b78300b20002690000c20002298202280001530301548002380001648002b8c201aac001f58301a7c001a70001a64001170201134000f64200f34001034000a40200a200 42 24) (.L 28 0x1aac001aa4001a640023ac3023800021a4302180000f64200f34002280000e340026883026900006382006100025900005100028943018a000171420185c00187800186c000b78300b2000096c300920000a200 43 26)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b322p : ckA 12 1105 2 8 5 true 52 0xb9316931593109310831b9210921b821a9317931b831a8319831a9217921a82198214931193149211921932118318321b9300930b92009200823b82008220820a93079309830a9207920a82078209820493019304920192093204820182083206839783158354831 (.X 48 0x17bc001dbc301d700015cc0032c40017c00015a4002a080017bc0015b80022800017b40015b0002b9c002a9c0028a420289c00029c00268c00258c00248c002278002178002078001f78000070001d7000176c001568001764001560001758000f34001550001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 4 6 12 (.X 11 0x17c00017b4001764001758001030000e58200e30000f34000d300006342006100 49 50 19 (.L 29 0x15b00015680015600024b020248c000a68300a1c00086030081c00258c00091c002094202078000f24300f30001f78001030002d7c2017b40019403017640017c00021c0302178001f780022800022780031883032c40 44 21) (.X 8 0x15b80015b00015cc002bcc202b9c002a9c0032a82032c40 46 21 29 (.L 12 0x17c00017b40021c0302178001fb4301f7800207800258030258c00268c002e983015b80 48 23) (.L 13 0x17c00017b40021c0302178001fb4301f7800207800258030258c00248c002c903015b00015b80 48 23))) (.X 7 0x15b80015680015600015500005503005100006100 7 9 12 (.L 27 0x15b80015680026b820268c000a68300a1c00258c000b1c00209420207800122c3012440021780013440030842017c0001b4c30176c001764001758001064201030000e58200e30000f3000093c20091c0 46 21) (.L 7 0x1568001560000a68300a1c00086030081c00091c0 26 21))) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_8 :
    ckA 6 0 0 2 4 false 16 0x5301520102023100210042143210320042004301420152003201310102035218 (.X 19 0xf34000e34000c2000082c000c34000f34000e34000b34000c24000824000b24000a2400081c00060c0003140004040003080001080001000 2 3 6 (.L 9 0xc34000b34000c2000082c00081c00041c3004040001080003080 13 12) (.L 7 0xf34000e3400063c20060c0005382003140003080 13 15)) = true ∧
    ckA 6 0 0 2 4 true 17 0x52195201421542013211320131012101530002035200430042003100020232002100 (.X 24 0x720000718000c2c000728000c28000724000c2400024000023c000e30000d2c000c2c000728000c28000b2800072400072000071800050400040400020c00010c0002000001000 3 1 7 (.L 7 0x72000071800052020050400041820040400010c0 8 7) (.L 12 0x728000718000b28000418200404000d2c000100000f3430023c00020000020c00010c0 10 7)) = true ∧
    ckA 7 0 0 3 5 false 21 0x530153002410240023104300230043015401240163006318410103034310531463016401310041000302 (.X 31 0x400000300000200000100001008001038001204001244000d50001018001218000d2c001008001204000f4c001244000f44000144001038000f38000238000d30000b20000a1c00091c00081c0006140004000003000002000001000 8 11 6 (.L 11 0x100000200000144000238000f44000f38000f4c000a4c300a1c00081c000b200 0 1) (.L 8 0x400000300001410200d50000c0c200d30000d2c000b200 0 4)) = true ∧
    ckA 7 0 0 3 5 true 22 0x6301430153015400240131002300410024004300530003026319241153154311410164006300231103033101 (.X 30 0x404000304000100000200000608000504000a38000544001444000a5400144c000c48000a40000520001120000c3c00103c000e34000c34000c2c00032c000a240008180007180006080005040004040003040002000001000 11 3 19 (.L 8 0xa40000a3800103c000e34000c3c000c34000c2c00032c0 16 10) (.L 14 0xa54000a3800135420144c000e34001444000c34000544000c4800050400044830040400030400032c0 21 10)) = true ∧
    ckA 8 4 0 4 6 false 26 0x25017401510164146400350024104100240034107400510025002510040374180402750154103510350164016501540154003400 (.X 35 0x920000960000948001348001344000d30000938000e3000104c30074000063030071800093800195c00096000134800094800172c000758000e34001504001404001344001244000740000b3c000e30000d30000b280009200007180005080004080003080001000 2 4 19 (.L 17 0xb3c00172c00153c20150400195c001404000564300508000d50200e3400030800093800080c3009200009600004602004080 15 11) (.L 16 0x938000948000e34001244001434301404000044300100001504000f54300b3c00172c00195c0005643005080004080 14 9)) = true ∧
    ckA 8 4 0 4 6 true 27 0x741974013511641534115411350164015401251125015101241141017500040374006500350064003400540025005100040224004100 (.X 33 0xb30000b28000b34000e34001638301654000b3c00113c000268001140000264001844301854001754001654001448001348000b3c00113c00103c000b34000e34000b30000b2800081800091400081400071400061400020c00040c0002000001000 0 1 7 (.L 22 0x26400020c00136420134800040c00144800081030081400105020103c000914000b3c000c24300b30000b280009140007282007140008180006140001182001000 25 2) (.L 12 0xb30000b2800093020091400072820071400081400042020040c00020c0002000001000 12 11)) = true ∧
    ckA 7 0 1 3 5 false 24 0x641163115411531104210411431142116328641003136310031253245410531004200410432042100320031043103210 (.X 40 0xb18000b08000b5c000b58000b1c000710000b0c000300000610000200000504000510000500000d4c000b5c000d48000b58001544001444001340001240001140000b1c000d3c000b0c000d38000b18000d30000b08000a140009040008040005040007100006100005100001100003000002000001000 4 1 10 (.L 16 0xb5c000b5800155c201544001458201444001140001340000d4c000d38000d300009382009040008302008040001100 23 11) (.L 17 0xd4c000d48000d30001340001240000830200804001140000100001444000200001650300b58000b08000b180006100001100 19 13)) = true ∧
    ckA 7 0 1 3 5 true 23 0x63296311532553110421041143214311421103213211641003136310031254105310042004104210031043103210 (.X 36 0xa44000a2c000a24000a48001238000a34000d3000113800103c001038001030000a48000858000a34000a4400085400144000133c00103c001238001138001038000f38000d30000814000a2c000810000a2400080800070400060400050c00040c00010c0002000001000 3 1 9 (.L 7 0xa2c000a2400072c20070400062420060400010c0 11 10) (.L 17 0xa44000a24001138000624200604000f3800010000133c00020000154c30085400080800081400081000050c00040c00010c0 17 10)) = true ∧
    ckA 8 0 1 4 6 false 29 0x64117428651105107410041052100520751035200521741104130511751104120420541152113511651035106410542064243420421054103410 (.X 44 0x1934001734000d44000d38000d54001654001708000300000d30000230001c2c001958001358001b4000131c00161c000b68001934001734001060000308001708001654000d54001050000314001314001048000a48000d4400103c000a3c000d38000d30000230000b24000a240008040007040006040005100003000002000001000 1 7 13 (.L 20 0x106000104800103c000660200604000a48000a3c000100000a24000200000b24001708001c2c001734001170300d4400193400195800161c0007040 24 16) (.L 17 0xd44000d38001c44201c2c001a38200b68000b24000a24000a480010480010500010600008502008040006602006040007040 17 13)) = true ∧
    ckA 8 0 1 4 6 true 28 0x7429741164255421641154113521052135110511521134210421421175100413741004126510641054100520351005105210341004104210 (.X 42 0xc48000c34000c2c000c3c000f38001038000c50001444001244001544001060000c50000a6c000c3c00154c000c48000a68001560001960001060001358001758001544001444001344001244001038000f38000a18000c34000a10000c2c000a0400091c00051c00081c00021c00060c00050c00040c0002000001000 3 5 10 (.L 8 0xc34000c2c00093420091c00082c20081c00051c00050c0 13 12) (.L 19 0xc48000c2c00124400082c20081c00134400021c001358000200001758000100001a5c300a68000a04000a18000a1000060c00040c00050c0 18 12)) = true ∧
    ckA 9 8 1 5 7 false 32 0x46108528851005133510751036110611062162114620352045207524652065104510521006100620851105200510051246117511621036103620861165117611 (.X 47 0xd20000220000b20000920000c20000a20000d14000530000e28000e2400050c00040c000d14000530000510001f40000e50000e28001e70001870001770001d70000e6c00146c00106800195800185800175800150c30154400135030134400124400103c000e24000d20000c20000220000b20000a2000092000070400060400050c00040c0002000001000 0 2 24 (.L 20 0x1870001770001d70001858001758001a7420106800195800103c000764300704001b3c200e6c000604000e24000b18300b200009200002200002000 28 24) (.L 22 0xd20000920000d14000e24000510000e6c001f10301f40000f6c30103c001068001d68301d700018700017700018580017580019580007643007040001000002000 8 13)) = true ∧
    ckA 9 8 1 5 7 true 33 0x852985114621752545216521461175116511362106213611061162113521052152118610051385100512761046107510451065100620361006106210351005105210 (.X 44 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001c48301c6c000e58000c80000e44001754000e50000c7c001e5c301e6c001d6c001c6c001a6000196000174c00164c00154c00144c001240001140000c18000e3c000c10000e34000c04000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 10 (.L 9 0xe3c000e34000b3c200b1c00093420091c000a1c00052820050c0 15 14) (.L 21 0xe50000e3400144c00093420091c00154c00081c001a54301a60000220200200001960000100001f64300c7c000c04000c18000c1000060c00040c00050c0 20 14)) = true ∧
    ckA 8 1 2 4 6 false 28 0x1430152015311420053174387420042305211530432053206434543054206420652153211521542164210530742105207521042004300422 (.X 35 0x500000400000300000200000600000100001b04301b44001a40000a20001134001034000a6400116000175000165000155000144c001218301048001138001038000d38000f38000d3000082c000a2400081c00051c0006000005000004000003000002000001000 7 5 21 (.L 19 0x155000175000144c000c54200d3000195c300a6400094c300a24001034000a20001a4000082c00046820040000032c30030000050000051c0 20 21) (.L 20 0x200000400001808301160001a10301a40001134001034000d3000153030155000175000144c00195c300a6400094c300a24000a2000081c00051c0 0 2)) = true ∧
    ckA 8 1 2 4 6 true 29 0x5317439043105217421643564211531152154315421532114314321053075200520042374200422042065206420153015205320142054204320 (.X 38 0xb64000b34000b28000b70000b6800157030154400144400106830103c00134800134400133c000b7000096c000b68000b6400096000174c00164800134800154400144400134400124400103c000938000b34000930000b2800092000070400060400050c00040c00010c0002000001000 3 1 13 (.L 7 0xb34000b2800073420070400062820060400010c0 13 11) (.L 21 0xb64000b2800146430144400062820060400124400010000164800020000185830096000080820092000093800093000053830050c00043030040c00010c0 25 11)) = true ∧
    ckA 9 1 2 5 7 false 33 0x753416201530062006304520453016308520853806210631052386217521762165215320152075200520852105220530653063206520463046201621462116316321 (.X 50 0x1d28000a4c000a30000a2c000a24001c28001e24300f78000f38001f1c001970300764001b68000f68000714000510000868000814000880001b3c001f1c000f78001b18001d28001c28001b68000868000f68000764001850001750001650001550000a4c000240001240001140000f38000634000a30000a2c000a240008140007140007100006100005100003000002000001000 0 2 12 (.L 20 0xa30001d28000e30300f38001f74301f1c001b3c000710001b180006100006340018343018500016500015500003583003000001543001000002000 12 10) (.L 8 0xa2c000a4c00122c20124000114c2011400002400002000 11 10)) = true ∧
    ckA 9 1 2 5 7 true 34 0x631853905310621852175356531752165214631163146211621632145311531532106308620062005238520052205207620752065201630462016206320452015205320 (.X 44 0xd78000d3c000d30000d7c000d8400127c30124400178430175000155000134400185000136c000d84000b80000d7c001858000d78000b7400186c001c6c00136c001664001a64001850001750001650001550001344001244000b40000d3c000b38000d30000b2800091c00051c00081c00021c00060c00050c00040c0002000001000 3 5 13 (.L 8 0xd3c000d3000093c20091c00083020081c00051c00050c0 15 13) (.L 23 0xd78000d3000157830155000083020081c00165000021c001664000200001a64000100001d68300b74000a04200b28000b40000b3800064030060c00043830040c00050c0 30 13)) = true ∧
    ckA 10 17 2 6 8 false 38 0x87219638962017311721072106230731172086205720732147211620762056208621163056305730632046304620472047307621572173201730763086349621972106300720073006200622 (.X 49 0x600000500000300000100000200000400000a74000908300a2400116000141030115000103c000e34000a34000c94001140001f90001f8c002268000e28001a84001f80001f78000a74001c5c001b5c001a64001160001758000c5400115000134030132000123430122000113c00103c000e34000a34000c2c000a2400081c0006000005000004000003000002000001000 11 12 18 (.L 24 0x300000100001d0c300a74001804301160000e2800113c001b38301b5c00163c301758001c5c002370301f8c001f78001f80002278302268002180301a84001a64000b64300c2c0 0 3) (.L 7 0x500000600002514200c94001518200c54000c2c0 0 5)) = true ∧
    ckA 10 17 2 6 8 true 39 0x562007309620062007200731173117205721872096391730573146315631763186351721632116310631072146208620762057206320162073214731472106239720762186217320472006229621 (.X 42 0x241c00074400071800074800134830144c000a5400092000263800250400211c00241c00018c000188002084300a80001f0c000578001464000a24000e7400017000036c001a24301a5c001864301760001758000a5400144c000748000744000c40000e3c000e34000c2c000a200009200007180005100003080001000 2 3 12 (.L 25 0x241c000744000f90200e3c001544300a54002638000a20001098200c40001e20300578000c2c00051000232c20018c000010300100000188002504001f88301f0c001b9430036c0003080 7 36) (.L 9 0x71800241c001d18200e74000f90200e3c000e340002342003080 6 7)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c000m : ckA 6 0 0 2 4 false 16 0x5301520102023100210042143210320042004301420152003201310102035218 (.X 19 0xf34000e34000c2000082c000c34000f34000e34000b34000c24000824000b24000a2400081c00060c0003140004040003080001080001000 2 3 6 (.L 9 0xc34000b34000c2000082c00081c00041c3004040001080003080 13 12) (.L 7 0xf34000e3400063c20060c0005382003140003080 13 15)) = true := g_8.1
lemma c_c000p : ckA 6 0 0 2 4 true 17 0x52195201421542013211320131012101530002035200430042003100020232002100 (.X 24 0x720000718000c2c000728000c28000724000c2400024000023c000e30000d2c000c2c000728000c28000b2800072400072000071800050400040400020c00010c0002000001000 3 1 7 (.L 7 0x72000071800052020050400041820040400010c0 8 7) (.L 12 0x728000718000b28000418200404000d2c000100000f3430023c00020000020c00010c0 10 7)) = true := g_8.2.1
lemma c_c001m : ckA 7 0 0 3 5 false 21 0x530153002410240023104300230043015401240163006318410103034310531463016401310041000302 (.X 31 0x400000300000200000100001008001038001204001244000d50001018001218000d2c001008001204000f4c001244000f44000144001038000f38000238000d30000b20000a1c00091c00081c0006140004000003000002000001000 8 11 6 (.L 11 0x100000200000144000238000f44000f38000f4c000a4c300a1c00081c000b200 0 1) (.L 8 0x400000300001410200d50000c0c200d30000d2c000b200 0 4)) = true := g_8.2.2.1
lemma c_c001p : ckA 7 0 0 3 5 true 22 0x6301430153015400240131002300410024004300530003026319241153154311410164006300231103033101 (.X 30 0x404000304000100000200000608000504000a38000544001444000a5400144c000c48000a40000520001120000c3c00103c000e34000c34000c2c00032c000a240008180007180006080005040004040003040002000001000 11 3 19 (.L 8 0xa40000a3800103c000e34000c3c000c34000c2c00032c0 16 10) (.L 14 0xa54000a3800135420144c000e34001444000c34000544000c4800050400044830040400030400032c0 21 10)) = true := g_8.2.2.2.1
lemma c_c002m : ckA 8 4 0 4 6 false 26 0x25017401510164146400350024104100240034107400510025002510040374180402750154103510350164016501540154003400 (.X 35 0x920000960000948001348001344000d30000938000e3000104c30074000063030071800093800195c00096000134800094800172c000758000e34001504001404001344001244000740000b3c000e30000d30000b280009200007180005080004080003080001000 2 4 19 (.L 17 0xb3c00172c00153c20150400195c001404000564300508000d50200e3400030800093800080c3009200009600004602004080 15 11) (.L 16 0x938000948000e34001244001434301404000044300100001504000f54300b3c00172c00195c0005643005080004080 14 9)) = true := g_8.2.2.2.2.1
lemma c_c002p : ckA 8 4 0 4 6 true 27 0x741974013511641534115411350164015401251125015101241141017500040374006500350064003400540025005100040224004100 (.X 33 0xb30000b28000b34000e34001638301654000b3c00113c000268001140000264001844301854001754001654001448001348000b3c00113c00103c000b34000e34000b30000b2800081800091400081400071400061400020c00040c0002000001000 0 1 7 (.L 22 0x26400020c00136420134800040c00144800081030081400105020103c000914000b3c000c24300b30000b280009140007282007140008180006140001182001000 25 2) (.L 12 0xb30000b2800093020091400072820071400081400042020040c00020c0002000001000 12 11)) = true := g_8.2.2.2.2.2.1
lemma c_c010m : ckA 7 0 1 3 5 false 24 0x641163115411531104210411431142116328641003136310031253245410531004200410432042100320031043103210 (.X 40 0xb18000b08000b5c000b58000b1c000710000b0c000300000610000200000504000510000500000d4c000b5c000d48000b58001544001444001340001240001140000b1c000d3c000b0c000d38000b18000d30000b08000a140009040008040005040007100006100005100001100003000002000001000 4 1 10 (.L 16 0xb5c000b5800155c201544001458201444001140001340000d4c000d38000d300009382009040008302008040001100 23 11) (.L 17 0xd4c000d48000d30001340001240000830200804001140000100001444000200001650300b58000b08000b180006100001100 19 13)) = true := g_8.2.2.2.2.2.2.1
lemma c_c010p : ckA 7 0 1 3 5 true 23 0x63296311532553110421041143214311421103213211641003136310031254105310042004104210031043103210 (.X 36 0xa44000a2c000a24000a48001238000a34000d3000113800103c001038001030000a48000858000a34000a4400085400144000133c00103c001238001138001038000f38000d30000814000a2c000810000a2400080800070400060400050c00040c00010c0002000001000 3 1 9 (.L 7 0xa2c000a2400072c20070400062420060400010c0 11 10) (.L 17 0xa44000a24001138000624200604000f3800010000133c00020000154c30085400080800081400081000050c00040c00010c0 17 10)) = true := g_8.2.2.2.2.2.2.2.1
lemma c_c011m : ckA 8 0 1 4 6 false 29 0x64117428651105107410041052100520751035200521741104130511751104120420541152113511651035106410542064243420421054103410 (.X 44 0x1934001734000d44000d38000d54001654001708000300000d30000230001c2c001958001358001b4000131c00161c000b68001934001734001060000308001708001654000d54001050000314001314001048000a48000d4400103c000a3c000d38000d30000230000b24000a240008040007040006040005100003000002000001000 1 7 13 (.L 20 0x106000104800103c000660200604000a48000a3c000100000a24000200000b24001708001c2c001734001170300d4400193400195800161c0007040 24 16) (.L 17 0xd44000d38001c44201c2c001a38200b68000b24000a24000a480010480010500010600008502008040006602006040007040 17 13)) = true := g_8.2.2.2.2.2.2.2.2.1
lemma c_c011p : ckA 8 0 1 4 6 true 28 0x7429741164255421641154113521052135110511521134210421421175100413741004126510641054100520351005105210341004104210 (.X 42 0xc48000c34000c2c000c3c000f38001038000c50001444001244001544001060000c50000a6c000c3c00154c000c48000a68001560001960001060001358001758001544001444001344001244001038000f38000a18000c34000a10000c2c000a0400091c00051c00081c00021c00060c00050c00040c0002000001000 3 5 10 (.L 8 0xc34000c2c00093420091c00082c20081c00051c00050c0 13 12) (.L 19 0xc48000c2c00124400082c20081c00134400021c001358000200001758000100001a5c300a68000a04000a18000a1000060c00040c00050c0 18 12)) = true := g_8.2.2.2.2.2.2.2.2.2.1
lemma c_c012m : ckA 9 8 1 5 7 false 32 0x46108528851005133510751036110611062162114620352045207524652065104510521006100620851105200510051246117511621036103620861165117611 (.X 47 0xd20000220000b20000920000c20000a20000d14000530000e28000e2400050c00040c000d14000530000510001f40000e50000e28001e70001870001770001d70000e6c00146c00106800195800185800175800150c30154400135030134400124400103c000e24000d20000c20000220000b20000a2000092000070400060400050c00040c0002000001000 0 2 24 (.L 20 0x1870001770001d70001858001758001a7420106800195800103c000764300704001b3c200e6c000604000e24000b18300b200009200002200002000 28 24) (.L 22 0xd20000920000d14000e24000510000e6c001f10301f40000f6c30103c001068001d68301d700018700017700018580017580019580007643007040001000002000 8 13)) = true := g_8.2.2.2.2.2.2.2.2.2.2.1
lemma c_c012p : ckA 9 8 1 5 7 true 33 0x852985114621752545216521461175116511362106213611061162113521052152118610051385100512761046107510451065100620361006106210351005105210 (.X 44 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001c48301c6c000e58000c80000e44001754000e50000c7c001e5c301e6c001d6c001c6c001a6000196000174c00164c00154c00144c001240001140000c18000e3c000c10000e34000c04000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 10 (.L 9 0xe3c000e34000b3c200b1c00093420091c000a1c00052820050c0 15 14) (.L 21 0xe50000e3400144c00093420091c00154c00081c001a54301a60000220200200001960000100001f64300c7c000c04000c18000c1000060c00040c00050c0 20 14)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c020m : ckA 8 1 2 4 6 false 28 0x1430152015311420053174387420042305211530432053206434543054206420652153211521542164210530742105207521042004300422 (.X 35 0x500000400000300000200000600000100001b04301b44001a40000a20001134001034000a6400116000175000165000155000144c001218301048001138001038000d38000f38000d3000082c000a2400081c00051c0006000005000004000003000002000001000 7 5 21 (.L 19 0x155000175000144c000c54200d3000195c300a6400094c300a24001034000a20001a4000082c00046820040000032c30030000050000051c0 20 21) (.L 20 0x200000400001808301160001a10301a40001134001034000d3000153030155000175000144c00195c300a6400094c300a24000a2000081c00051c0 0 2)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c020p : ckA 8 1 2 4 6 true 29 0x5317439043105217421643564211531152154315421532114314321053075200520042374200422042065206420153015205320142054204320 (.X 38 0xb64000b34000b28000b70000b6800157030154400144400106830103c00134800134400133c000b7000096c000b68000b6400096000174c00164800134800154400144400134400124400103c000938000b34000930000b2800092000070400060400050c00040c00010c0002000001000 3 1 13 (.L 7 0xb34000b2800073420070400062820060400010c0 13 11) (.L 21 0xb64000b2800146430144400062820060400124400010000164800020000185830096000080820092000093800093000053830050c00043030040c00010c0 25 11)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c021m : ckA 9 1 2 5 7 false 33 0x753416201530062006304520453016308520853806210631052386217521762165215320152075200520852105220530653063206520463046201621462116316321 (.X 50 0x1d28000a4c000a30000a2c000a24001c28001e24300f78000f38001f1c001970300764001b68000f68000714000510000868000814000880001b3c001f1c000f78001b18001d28001c28001b68000868000f68000764001850001750001650001550000a4c000240001240001140000f38000634000a30000a2c000a240008140007140007100006100005100003000002000001000 0 2 12 (.L 20 0xa30001d28000e30300f38001f74301f1c001b3c000710001b180006100006340018343018500016500015500003583003000001543001000002000 12 10) (.L 8 0xa2c000a4c00122c20124000114c2011400002400002000 11 10)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c021p : ckA 9 1 2 5 7 true 34 0x631853905310621852175356531752165214631163146211621632145311531532106308620062005238520052205207620752065201630462016206320452015205320 (.X 44 0xd78000d3c000d30000d7c000d8400127c30124400178430175000155000134400185000136c000d84000b80000d7c001858000d78000b7400186c001c6c00136c001664001a64001850001750001650001550001344001244000b40000d3c000b38000d30000b2800091c00051c00081c00021c00060c00050c00040c0002000001000 3 5 13 (.L 8 0xd3c000d3000093c20091c00083020081c00051c00050c0 15 13) (.L 23 0xd78000d3000157830155000083020081c00165000021c001664000200001a64000100001d68300b74000a04200b28000b40000b3800064030060c00043830040c00050c0 30 13)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c022m : ckA 10 17 2 6 8 false 38 0x87219638962017311721072106230731172086205720732147211620762056208621163056305730632046304620472047307621572173201730763086349621972106300720073006200622 (.X 49 0x600000500000300000100000200000400000a74000908300a2400116000141030115000103c000e34000a34000c94001140001f90001f8c002268000e28001a84001f80001f78000a74001c5c001b5c001a64001160001758000c5400115000134030132000123430122000113c00103c000e34000a34000c2c000a2400081c0006000005000004000003000002000001000 11 12 18 (.L 24 0x300000100001d0c300a74001804301160000e2800113c001b38301b5c00163c301758001c5c002370301f8c001f78001f80002278302268002180301a84001a64000b64300c2c0 0 3) (.L 7 0x500000600002514200c94001518200c54000c2c0 0 5)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c022p : ckA 10 17 2 6 8 true 39 0x562007309620062007200731173117205721872096391730573146315631763186351721632116310631072146208620762057206320162073214731472106239720762186217320472006229621 (.X 42 0x241c00074400071800074800134830144c000a5400092000263800250400211c00241c00018c000188002084300a80001f0c000578001464000a24000e7400017000036c001a24301a5c001864301760001758000a5400144c000748000744000c40000e3c000e34000c2c000a200009200007180005100003080001000 2 3 12 (.L 25 0x241c000744000f90200e3c001544300a54002638000a20001098200c40001e20300578000c2c00051000232c20018c000010300100000188002504001f88301f0c001b9430036c0003080 7 36) (.L 9 0x71800241c001d18200e74000f90200e3c000e340002342003080 6 7)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_9 :
    ckA 7 16 0 2 5 false 17 0x63012100321031004301320042004201020262016200320131010203621852144210 (.X 23 0x102000081c00083c000834000e3c000e34000b38000e00001020000b3c00083c000b34000e34000834000c14000b2800052400081c00060c0005100003100003080001003 4 5 6 (.L 9 0x83c000834000b3c000b34000b2800062830060c0003100005100 15 8) (.L 7 0x102000081c000c40200c1400091c2005240005100 8 16)) = true ∧
    ckA 7 16 0 2 5 true 17 0x43003100621932004200020262016300620002032101310142013211320152154211 (.X 24 0x91c00081c00061c00051c00060c00050c000308000f34000d40000f2c000e2c000d30000b2800061c00051c00091c00081c00000c00050c0006080005080004080003080001003 2 4 12 (.L 11 0x91c00081c001024200d40000c20200d30000f34000f2c000b280004282004080 7 9) (.L 5 0x61c00051c0006080005080004080 7 6)) = true ∧
    ckA 8 32 0 3 6 false 24 0x740173015401530143012401410173187400030373004310540053004300241024004100030223102300310063145310 (.X 34 0x55c00055800050800040c00040800043000051800081800055c00055800154c00124c00144c000e44001244000e40000e3c00081c000e3400040c000830000030000430000b24000724000a240003240005180008180007180005080004080003080001003 2 3 7 (.L 14 0x55c00055800155c20154c00145820144c00124c001244000e44000e34000a34200a240003240003080 23 5) (.L 17 0xe44000e3c000e34001244000b3c200b24000a34200a2400124c00072400154c00071800175430055c0005180005080003080 17 14)) = true ∧
    ckA 8 32 0 3 6 true 23 0x23002400540023112411431143005300410174003101730003032401530143013100410073197301030263155311 (.X 33 0xd28000b28000c28000e28001330000e48000948001344001244000e24001054000e4800094800105800161800133000151400105000004400134400124400103c000e28000d28000c28000b2800091c00081c0006080005080004080003080001003 7 8 15 (.L 12 0xd28000b28001434201050000f2c20103c00105400151400050800030800080c20081c0 10 13) (.L 13 0x50800060800151400161800105400105800103c000b3c300b28000e28000e2400091c00081c0 2 5)) = true ∧
    ckA 9 68 0 4 7 false 27 0x250035015100840004038418341025103510850164010402840154016501240041002410510125013500640054105400340074146410 (.X 32 0xf44000f3800183c000f28000b24000a24001a4c001a60001360000858000d6400183c00165c000b28000f2800165400142430141000124c301210000f44000d40000f38000d30000b24000a2400081c00060c00050c0004000003080001003 3 5 18 (.L 9 0x183c000f28001a60000b2800066830060c00022c30030800050c0 15 24) (.L 13 0xf38000f44001038200d40000c44200d30000d6400076420081c00085800165c00055c20050c0 14 15)) = true ∧
    ckA 9 68 0 4 7 true 28 0x8400410024006500350084193400040385003501510025000402840134115401640154113511510125112501410124115400640074156411 (.X 35 0x144c001b5000141400051000071800085000081c000d10300a3400091c300a24000f44000f68000850001b50001a6400002800180c00170c000f5800141400035400144c001230001140000f38000a3400081c000c2c000a240008180007180005100003080001003 2 3 18 (.L 17 0xf38000f44000b38200c2c00114000123000174030170c00064820081800180c00085000136030144c001b5000026c2003080 14 15) (.L 9 0xf44000f68001140001a6400174030170c0015643003540003080 17 15)) = true ∧
    ckA 8 32 1 3 6 false 25 0x7411731154115311042104114311421173287410031373100312541053100420041043204210032003104310321063245320 (.X 41 0xc20000c10000c60000c5c000c24000918000c1400050800081800040800070c000718000708000e50000c60000e4c000c5c001648001548001444001344001244000c24000e40000c14000e3c000c20000e34000c1000001c000b0c000a0c00070c0009180008180007180003180005080004080003080001003 6 3 9 (.L 16 0xc60000c5c00166020164800155c201548001244001444000e50000e3c000e34000b3c200b0c000a34200a0c0003180 24 12) (.L 17 0xe50000e4c000e34001444001344000a34200a0c001244000308001548000408001754300c5c000c10000c200008180003180 20 14)) = true ∧
    ckA 8 32 1 3 6 true 24 0x732973115311042104114321431142110321321174100313731003125410531004200410421003104310321063255321 (.X 37 0xc4c000c34000c2c000c50001440000c3c000f38001340001244001240001238000c50000a5c000c3c000c4c000a58000048001544001244001440001340001240001140000f38000a1c000c34000a18000c2c000a1000090c00080c0007140006140003140004080003080001003 5 3 10 (.L 7 0xc34000c2c00093420090c00082c20080c0003140 13 12) (.L 17 0xc4c000c2c00134000082c20080c001140000308001544000408001654300a58000a10000a1c000a180007140006140003140 19 12)) = true ∧
    ckA 9 64 1 4 7 false 28 0x3510341084280521841052103420352054205410641042105211041305116411651135115411851105108411052004100420041274246420 (.X 43 0x80800070800060800040800030800050800101000100c00161c001614001540001b58001b5000165000161c001b48000f6000156800106800126800193800183800173800161400154c00144c00004c001244001010000f2800100c000f34000e34000c24000b24000a240008080007080006080005080004080003080001003 9 10 12 (.L 7 0x608000808000c18200c24000b20200b24000a240 2 6) (.L 17 0x70800040800161c001010001b58001068001b48001268001244001744301738001838000e34000f60000f34000f28000a240 2 7)) = true ∧
    ckA 9 64 1 4 7 true 29 0x84298411542164115411352105213511051152113421042142118510041384100412651064105410052035100510521034100410421074256421 (.X 43 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001268000e58000c70000e44001754000e50000c6c00176800006800126800156000196000174c00164c00154c00144c001240001140000c20000e3c000c18000e34000c0c000b24000724000a240004240008140007140006140004080003080001003 5 7 10 (.L 8 0xe3c000e34000b3c200b24000a34200a240007240007140 15 14) (.L 19 0xe50000e3400144c000a34200a2400154c000424001560000408001960000308001b64300c6c000c0c000c20000c180008140006140007140 20 14)) = true ∧
    ckA 10 136 1 5 8 false 35 0x96119511761146117511651106213611061162119528961005139510051246204520652076104610751045106510362006203610061062103520052035100510521085247520 (.X 51 0x148800148400142000140c001414000508000308000610000608001428000a1c00081c000b1c001218301244001670001488001668001484002074001f74001e74001c64001b64001a6400142800166000141400165c000b2400142000165400061000140c00132c301344000044001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001003 7 9 10 (.L 20 0x1488001484002088202074001e84201e74001f74001b7c201b64001c6400167000165c00165400105c201030000e54200e30000f3000093c20091c0 34 20) (.L 21 0x1670001668001654001c64001a64000e54200e30001b64000d30001f6c301f74000434200408001e7400030800217830148400140c00142000081c00091c0 28 22)) = true ∧
    ckA 10 136 1 5 8 true 34 0x9529951146214521652146117511651136210621361106116211352105215211961005139510051276104610751045106510062036100610621035100510521085257521 (.X 45 0x105800104400103c00104c001348001448001060001854001654001954001e50301e74001060000e8400104c00195c001058000e80001f64301f74000074001e74001c68001b68001954001854001754001654001448001348000e20001044000e1800103c000e0c000d24000c24000b24000a240008140007140006140004080003080001003 5 7 10 (.L 9 0x104400103c000d44200d24000b3c200b24000c240007302007140 17 16) (.L 21 0x105800103c001654000b3c200b24001754000a24001c5c301c68000428200408001b6800030800206c300e80000e0c000e20000e180008140006140007140 22 16)) = true ∧
    ckA 9 65 2 4 7 false 31 0x1531153015201430652064205320542053211521852105300520053184380521432014208420043004206521543054216421042385200422842174346430 (.X 38 0x120c000328000308000e3400140c00130c00032c001678001d4c301d60001c60001b2c300e6c000e5c001a5c00185c00176400161c000e2000182000172000165400140c00130c00120c00111400101400053c000e3400053000032c0003280007240008000007180005100003080001003 6 7 18 (.L 19 0x32800120c000d28300e34001c48301c60000e5c00185c001764000c6430053000111400053c001e4430167800153c30165400161c0007180 10 3) (.L 20 0x1114000510000530001e44301678001a10201a5c00193020176400161c00185c000724001c6000142430140c00127020120c0003080006082007180 5 17)) = true ∧
    ckA 9 65 2 4 7 true 30 0x53184390431052184216421153115215431542153211431432105308520052004238420042204206520642015301520532014205420432074356431 (.X 39 0xd68000d3c000d30000d74000d6c00177430174c00164c00126c30124400155000154c001544000d74000b70000d6c000d68000b6400005400185000155000174c00164c00154c00144c001244000b40000d3c000b38000d30000b2800090c00080c0007140006140003140004080003080001003 5 3 13 (.L 7 0xd3c000d3000093c20090c00083020080c0003140 15 13) (.L 21 0xd68000d3000166830164c00083020080c00144c000308001850000408001960300b64000a10200b28000b40000b380007403007140006383006140003140 26 13)) = true ∧
    ckA 10 129 2 5 8 false 36 0x63196210621952176217521652116314621162163210630953805309620062005239520052205206530762075206520463016304620162063204530153045201520532085347530 (.X 51 0x1188001180001150001140001158001160000558300508000308000a60300a1c00081c000610000608000b1c00063c00138c001188001384001180001f74001b74001e74001c64001b64001a6400116000135c001158001354000b24001150001348000610001140000b3c00003c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001003 7 9 13 (.L 19 0x1188001180001f88201f74001e80201e74001b74001b64001c6400237020138c001354001348000e54200e30000d48200d3000093000091c0 34 17) (.L 23 0x138c001384001348001c8c301c64001a84301a64000d48200d30001b64000430001b74000408001e7400030800207830118000100c20114000115000085030081c00091c0 35 19)) = true ∧
    ckA 10 129 2 5 8 true 35 0x6319539053106219521653175216521463116314621162163214531153153210630962006200523952005220520762075206520163046201620632045201520532085357531 (.X 45 0xf7c000f44000f38000f80000f8800148030144c00198830195800175800154c001a58001574000f88000d84000f80001a60000f7c000d78001a7400007400157400186c001c6c001a5800195800185800175800154c00144c000d48000f44000d40000f38000d30000b24000724000a240004240008140007140006140004080003080001003 5 7 13 (.L 8 0xf44000f38000b44200b24000a38200a240007240007140 17 15) (.L 23 0xf7c000f3800177c301758000a38200a2400185800042400186c000408001c6c000308001e70300d78000c0c200d30000d48000d400008483008140006403006140007140 31 15)) = true ∧
    ckA 11 273 2 6 9 false 39 0x720a72186210721a62106220620073117200630163057201721173116205620a638572107301730762187210623a620762086206320462073214721463056305730763073204730472096348630 (.X 41 0x2188002180000c6000030800268400219400129000215000108c00218800217400218000107c000478001c74301c30000830001b38001a28001928000c60000e5c00105800125400135030044c00124400040c00103c000e3400082c000c2c000a2400072030071400060c3006140005000004080003080001003 2 4 13 (.L 25 0x108c00107c00103c001a8c301a2800197c301928000d3c200e34000a24000e5c001524301254000b5c200c2c001290000c60002290302188002060202180002684001e983004780004080 35 16) (.X 8 0x108c00107c00103c000d3c200e34001b3800026c2004080 35 16 4 (.L 12 0x2188002194002488201290001194201244001254000954200a24001a2800236820108c0 34 33) (.L 13 0x2188002194002488201290001194201244001254000954200a24001928001f6420107c00108c0 34 33))) = true ∧
    ckA 11 273 2 6 9 true 40 0x5620a720a620062007200731173106311730172047218720a6390730572106230721632116310622a6214620862076205720632016207321172146315631473157317631732047207621862196358631 (.X 42 0x185c002660002560001880000c2c00158030165400274000226000266000256000149000148c002188300c84001880001f14001e14000c74000c20001d2000107000146c00146800190c00185c00162800165400144c000e4800104400103c000e34000c2c0009283009180007203007180000180005100003080001003 4 5 12 (.L 25 0x256000185c001194201044000b5c300c2c002740000c7400129c200e4800197430190c000e3400030800243420149000130830144c00146800148c001f68301f14001e8c301e140005100 24 37) (.L 9 0x2660002560001c9820107000119420104400103c00043c2005100 24 38)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c100m : ckA 7 16 0 2 5 false 17 0x63012100321031004301320042004201020262016200320131010203621852144210 (.X 23 0x102000081c00083c000834000e3c000e34000b38000e00001020000b3c00083c000b34000e34000834000c14000b2800052400081c00060c0005100003100003080001003 4 5 6 (.L 9 0x83c000834000b3c000b34000b2800062830060c0003100005100 15 8) (.L 7 0x102000081c000c40200c1400091c2005240005100 8 16)) = true := g_9.1
lemma c_c100p : ckA 7 16 0 2 5 true 17 0x43003100621932004200020262016300620002032101310142013211320152154211 (.X 24 0x91c00081c00061c00051c00060c00050c000308000f34000d40000f2c000e2c000d30000b2800061c00051c00091c00081c00000c00050c0006080005080004080003080001003 2 4 12 (.L 11 0x91c00081c001024200d40000c20200d30000f34000f2c000b280004282004080 7 9) (.L 5 0x61c00051c0006080005080004080 7 6)) = true := g_9.2.1
lemma c_c101m : ckA 8 32 0 3 6 false 24 0x740173015401530143012401410173187400030373004310540053004300241024004100030223102300310063145310 (.X 34 0x55c00055800050800040c00040800043000051800081800055c00055800154c00124c00144c000e44001244000e40000e3c00081c000e3400040c000830000030000430000b24000724000a240003240005180008180007180005080004080003080001003 2 3 7 (.L 14 0x55c00055800155c20154c00145820144c00124c001244000e44000e34000a34200a240003240003080 23 5) (.L 17 0xe44000e3c000e34001244000b3c200b24000a34200a2400124c00072400154c00071800175430055c0005180005080003080 17 14)) = true := g_9.2.2.1
lemma c_c101p : ckA 8 32 0 3 6 true 23 0x23002400540023112411431143005300410174003101730003032401530143013100410073197301030263155311 (.X 33 0xd28000b28000c28000e28001330000e48000948001344001244000e24001054000e4800094800105800161800133000151400105000004400134400124400103c000e28000d28000c28000b2800091c00081c0006080005080004080003080001003 7 8 15 (.L 12 0xd28000b28001434201050000f2c20103c00105400151400050800030800080c20081c0 10 13) (.L 13 0x50800060800151400161800105400105800103c000b3c300b28000e28000e2400091c00081c0 2 5)) = true := g_9.2.2.2.1
lemma c_c102m : ckA 9 68 0 4 7 false 27 0x250035015100840004038418341025103510850164010402840154016501240041002410510125013500640054105400340074146410 (.X 32 0xf44000f3800183c000f28000b24000a24001a4c001a60001360000858000d6400183c00165c000b28000f2800165400142430141000124c301210000f44000d40000f38000d30000b24000a2400081c00060c00050c0004000003080001003 3 5 18 (.L 9 0x183c000f28001a60000b2800066830060c00022c30030800050c0 15 24) (.L 13 0xf38000f44001038200d40000c44200d30000d6400076420081c00085800165c00055c20050c0 14 15)) = true := g_9.2.2.2.2.1
lemma c_c102p : ckA 9 68 0 4 7 true 28 0x8400410024006500350084193400040385003501510025000402840134115401640154113511510125112501410124115400640074156411 (.X 35 0x144c001b5000141400051000071800085000081c000d10300a3400091c300a24000f44000f68000850001b50001a6400002800180c00170c000f5800141400035400144c001230001140000f38000a3400081c000c2c000a240008180007180005100003080001003 2 3 18 (.L 17 0xf38000f44000b38200c2c00114000123000174030170c00064820081800180c00085000136030144c001b5000026c2003080 14 15) (.L 9 0xf44000f68001140001a6400174030170c0015643003540003080 17 15)) = true := g_9.2.2.2.2.2.1
lemma c_c110m : ckA 8 32 1 3 6 false 25 0x7411731154115311042104114311421173287410031373100312541053100420041043204210032003104310321063245320 (.X 41 0xc20000c10000c60000c5c000c24000918000c1400050800081800040800070c000718000708000e50000c60000e4c000c5c001648001548001444001344001244000c24000e40000c14000e3c000c20000e34000c1000001c000b0c000a0c00070c0009180008180007180003180005080004080003080001003 6 3 9 (.L 16 0xc60000c5c00166020164800155c201548001244001444000e50000e3c000e34000b3c200b0c000a34200a0c0003180 24 12) (.L 17 0xe50000e4c000e34001444001344000a34200a0c001244000308001548000408001754300c5c000c10000c200008180003180 20 14)) = true := g_9.2.2.2.2.2.2.1
lemma c_c110p : ckA 8 32 1 3 6 true 24 0x732973115311042104114321431142110321321174100313731003125410531004200410421003104310321063255321 (.X 37 0xc4c000c34000c2c000c50001440000c3c000f38001340001244001240001238000c50000a5c000c3c000c4c000a58000048001544001244001440001340001240001140000f38000a1c000c34000a18000c2c000a1000090c00080c0007140006140003140004080003080001003 5 3 10 (.L 7 0xc34000c2c00093420090c00082c20080c0003140 13 12) (.L 17 0xc4c000c2c00134000082c20080c001140000308001544000408001654300a58000a10000a1c000a180007140006140003140 19 12)) = true := g_9.2.2.2.2.2.2.2.1
lemma c_c111m : ckA 9 64 1 4 7 false 28 0x3510341084280521841052103420352054205410641042105211041305116411651135115411851105108411052004100420041274246420 (.X 43 0x80800070800060800040800030800050800101000100c00161c001614001540001b58001b5000165000161c001b48000f6000156800106800126800193800183800173800161400154c00144c00004c001244001010000f2800100c000f34000e34000c24000b24000a240008080007080006080005080004080003080001003 9 10 12 (.L 7 0x608000808000c18200c24000b20200b24000a240 2 6) (.L 17 0x70800040800161c001010001b58001068001b48001268001244001744301738001838000e34000f60000f34000f28000a240 2 7)) = true := g_9.2.2.2.2.2.2.2.2.1
lemma c_c111p : ckA 9 64 1 4 7 true 29 0x84298411542164115411352105213511051152113421042142118510041384100412651064105410052035100510521034100410421074256421 (.X 43 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001268000e58000c70000e44001754000e50000c6c00176800006800126800156000196000174c00164c00154c00144c001240001140000c20000e3c000c18000e34000c0c000b24000724000a240004240008140007140006140004080003080001003 5 7 10 (.L 8 0xe3c000e34000b3c200b24000a34200a240007240007140 15 14) (.L 19 0xe50000e3400144c000a34200a2400154c000424001560000408001960000308001b64300c6c000c0c000c20000c180008140006140007140 20 14)) = true := g_9.2.2.2.2.2.2.2.2.2.1
lemma c_c112m : ckA 10 136 1 5 8 false 35 0x96119511761146117511651106213611061162119528961005139510051246204520652076104610751045106510362006203610061062103520052035100510521085247520 (.X 51 0x148800148400142000140c001414000508000308000610000608001428000a1c00081c000b1c001218301244001670001488001668001484002074001f74001e74001c64001b64001a6400142800166000141400165c000b2400142000165400061000140c00132c301344000044001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001003 7 9 10 (.L 20 0x1488001484002088202074001e84201e74001f74001b7c201b64001c6400167000165c00165400105c201030000e54200e30000f3000093c20091c0 34 20) (.L 21 0x1670001668001654001c64001a64000e54200e30001b64000d30001f6c301f74000434200408001e7400030800217830148400140c00142000081c00091c0 28 22)) = true := g_9.2.2.2.2.2.2.2.2.2.2.1
lemma c_c112p : ckA 10 136 1 5 8 true 34 0x9529951146214521652146117511651136210621361106116211352105215211961005139510051276104610751045106510062036100610621035100510521085257521 (.X 45 0x105800104400103c00104c001348001448001060001854001654001954001e50301e74001060000e8400104c00195c001058000e80001f64301f74000074001e74001c68001b68001954001854001754001654001448001348000e20001044000e1800103c000e0c000d24000c24000b24000a240008140007140006140004080003080001003 5 7 10 (.L 9 0x104400103c000d44200d24000b3c200b24000c240007302007140 17 16) (.L 21 0x105800103c001654000b3c200b24001754000a24001c5c301c68000428200408001b6800030800206c300e80000e0c000e20000e180008140006140007140 22 16)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c120m : ckA 9 65 2 4 7 false 31 0x1531153015201430652064205320542053211521852105300520053184380521432014208420043004206521543054216421042385200422842174346430 (.X 38 0x120c000328000308000e3400140c00130c00032c001678001d4c301d60001c60001b2c300e6c000e5c001a5c00185c00176400161c000e2000182000172000165400140c00130c00120c00111400101400053c000e3400053000032c0003280007240008000007180005100003080001003 6 7 18 (.L 19 0x32800120c000d28300e34001c48301c60000e5c00185c001764000c6430053000111400053c001e4430167800153c30165400161c0007180 10 3) (.L 20 0x1114000510000530001e44301678001a10201a5c00193020176400161c00185c000724001c6000142430140c00127020120c0003080006082007180 5 17)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c120p : ckA 9 65 2 4 7 true 30 0x53184390431052184216421153115215431542153211431432105308520052004238420042204206520642015301520532014205420432074356431 (.X 39 0xd68000d3c000d30000d74000d6c00177430174c00164c00126c30124400155000154c001544000d74000b70000d6c000d68000b6400005400185000155000174c00164c00154c00144c001244000b40000d3c000b38000d30000b2800090c00080c0007140006140003140004080003080001003 5 3 13 (.L 7 0xd3c000d3000093c20090c00083020080c0003140 15 13) (.L 21 0xd68000d3000166830164c00083020080c00144c000308001850000408001960300b64000a10200b28000b40000b380007403007140006383006140003140 26 13)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c121m : ckA 10 129 2 5 8 false 36 0x63196210621952176217521652116314621162163210630953805309620062005239520052205206530762075206520463016304620162063204530153045201520532085347530 (.X 51 0x1188001180001150001140001158001160000558300508000308000a60300a1c00081c000610000608000b1c00063c00138c001188001384001180001f74001b74001e74001c64001b64001a6400116000135c001158001354000b24001150001348000610001140000b3c00003c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001003 7 9 13 (.L 19 0x1188001180001f88201f74001e80201e74001b74001b64001c6400237020138c001354001348000e54200e30000d48200d3000093000091c0 34 17) (.L 23 0x138c001384001348001c8c301c64001a84301a64000d48200d30001b64000430001b74000408001e7400030800207830118000100c20114000115000085030081c00091c0 35 19)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c121p : ckA 10 129 2 5 8 true 35 0x6319539053106219521653175216521463116314621162163214531153153210630962006200523952005220520762075206520163046201620632045201520532085357531 (.X 45 0xf7c000f44000f38000f80000f8800148030144c00198830195800175800154c001a58001574000f88000d84000f80001a60000f7c000d78001a7400007400157400186c001c6c001a5800195800185800175800154c00144c000d48000f44000d40000f38000d30000b24000724000a240004240008140007140006140004080003080001003 5 7 13 (.L 8 0xf44000f38000b44200b24000a38200a240007240007140 17 15) (.L 23 0xf7c000f3800177c301758000a38200a2400185800042400186c000408001c6c000308001e70300d78000c0c200d30000d48000d400008483008140006403006140007140 31 15)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c122m : ckA 11 273 2 6 9 false 39 0x720a72186210721a62106220620073117200630163057201721173116205620a638572107301730762187210623a620762086206320462073214721463056305730763073204730472096348630 (.X 41 0x2188002180000c6000030800268400219400129000215000108c00218800217400218000107c000478001c74301c30000830001b38001a28001928000c60000e5c00105800125400135030044c00124400040c00103c000e3400082c000c2c000a2400072030071400060c3006140005000004080003080001003 2 4 13 (.L 25 0x108c00107c00103c001a8c301a2800197c301928000d3c200e34000a24000e5c001524301254000b5c200c2c001290000c60002290302188002060202180002684001e983004780004080 35 16) (.X 8 0x108c00107c00103c000d3c200e34001b3800026c2004080 35 16 4 (.L 12 0x2188002194002488201290001194201244001254000954200a24001a2800236820108c0 34 33) (.L 13 0x2188002194002488201290001194201244001254000954200a24001928001f6420107c00108c0 34 33))) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c122p : ckA 11 273 2 6 9 true 40 0x5620a720a620062007200731173106311730172047218720a6390730572106230721632116310622a6214620862076205720632016207321172146315631473157317631732047207621862196358631 (.X 42 0x185c002660002560001880000c2c00158030165400274000226000266000256000149000148c002188300c84001880001f14001e14000c74000c20001d2000107000146c00146800190c00185c00162800165400144c000e4800104400103c000e34000c2c0009283009180007203007180000180005100003080001003 4 5 12 (.L 25 0x256000185c001194201044000b5c300c2c002740000c7400129c200e4800197430190c000e3400030800243420149000130830144c00146800148c001f68301f14001e8c301e140005100 24 37) (.L 9 0x2660002560001c9820107000119420104400103c00043c2005100 24 38)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_10 :
    ckA 7 32 0 2 4 false 17 0x42146301210032103100430132004200420102026201620032013101020352186210 (.X 23 0xf1c000718000738000730000d38000d30000a34000d40000f1c000a38000738000a30000d30000730000b10000a2400042000071800050800040c00020c0002000001002 3 4 6 (.L 9 0x738000730000a38000a30000a2400052430050800020c00040c0 14 7) (.L 7 0xf1c000718000b3c200b1000081820042000040c0 7 15)) = true ∧
    ckA 7 32 0 2 4 true 17 0x43003100320042000202620163006200020342152101310142013211320152196211 (.X 24 0xa2000092000062000052000060c00050c000308000f38000e40000f30000030000e34000c2c000620000520000a2000092000070c00050c0006080005080004080003080001002 2 4 12 (.L 11 0xa20000920001028200e40000d24200e34000f38000f30000c2c00042c2004080 8 10) (.L 5 0x6200005200006080005080004080 8 6)) = true ∧
    ckA 8 64 0 3 5 false 24 0x740173015401530143012401410174000303730053144310540053004300241024004100030223102300310063187310 (.X 34 0x55c00055800050800040c00040800043000051800081800055c00055800154c00124c00144c000f44001244000f00000f4000081c000f3800040c000830000d30000430000b24000724000a240003240005180008180007180005080004080003080001002 2 3 7 (.L 14 0x55c00055800155c20154c00145820144c00124c001244000f44000f38000a38200a240003240003080 23 5) (.L 17 0xf44000f40000f38001244000b40200b24000a38200a2400124c00072400154c00071800175430055c0005180005080003080 17 15)) = true ∧
    ckA 8 64 0 3 5 true 23 0x23002400540053152311241143114300530041017400310173000303240153014301310041007301030263197311 (.X 33 0xc24000a24000b24000d2400122c000d44000844001240001140000d20000f54000d44000844000f5800161400122c001510000f50001340001240001140000f38000d24000c24000b24000a240008180007180005080004080000080003080001002 6 7 15 (.L 12 0xc24000a24001430200f50000e28200f38000f5400151000040800030800070c2007180 9 12) (.L 13 0x408000508001510001614000f54000f58000f38000a38300a24000d24000d200008180007180 2 4)) = true ∧
    ckA 9 132 0 4 6 false 27 0x250035015100840004033410251035108501640104028401540165012400410024105101250135006400541064145400340074188410 (.X 32 0x104800103c00184000102c000c28000b28001a50001a60001460000958000e6400184000165c000c2c00102c001600001528301514001350301314001048000e4400103c000e34000c28000b2800092000070c00060c0005100003080001002 3 6 19 (.L 9 0x184000102c001a60000c2c00076830070c00023030030800060c0 16 24) (.L 13 0x103c00104800113c200e44000d48200e34000e6400086420092000095800165c00065c20060c0 15 16)) = true ∧
    ckA 9 132 0 4 6 true 28 0x8400410024006415650035003400040385003501510025000402840134115401640154113511510125112501410124115400640074198411 (.X 35 0x144c001b5000141400051000071800085000081c000d10300a3400091c300a24000f44000f68000850001b50001a6400182800170c00160c000f0000141400035400144c001230001140000f38000a3400081c000c2c000a240008180007180005100003080001002 2 3 18 (.L 17 0xf38000f44000b38200c2c00114000123000164030160c00064820081800170c00085000135c30144c001b5000026c2003080 14 15) (.L 9 0xf44000f68001140001a6400164030160c0015643003540003080 17 15)) = true ∧
    ckA 8 64 1 3 5 false 25 0x7411731154115311042104114311421174100313731003125324541053100420041043204210032003104310321063287320 (.X 41 0xd20000d10000d60000d5c000d24000918000d1400050800081800040800070c000718000708000f50000d60000f4c000d5c001648001548001444001344001244000d24000f00000d14000f40000d20000f38000d10000c1c000b0c000a0c00070c0009180008180007180003180005080004080003080001002 6 3 9 (.L 16 0xd60000d5c00166020164800155c201548001244001444000f50000f40000f38000b40200b0c000a38200a0c0003180 24 13) (.L 17 0xf50000f4c000f38001444001344000a38200a0c001244000308001548000408001754300d5c000d10000d200008180003180 20 15)) = true ∧
    ckA 8 64 1 3 5 true 24 0x731153255311042104114321431142110321321174100313731003125410531004200410421003104310321063297321 (.X 37 0xc4c000c34000c2c000c50001440000c3c000f38001340001244001240001238000c50000a00000c3c000c4c000a5c001648001544001244001440001340001240001140000f38000a1c000c34000a18000c2c000a1000090c00080c0007140006140003140004080003080001002 5 3 10 (.L 7 0xc34000c2c00093420090c00082c20080c0003140 13 12) (.L 17 0xc4c000c2c00134000082c20080c001140000308001544000408001754300a5c000a10000a1c000a180007140006140003140 19 12)) = true ∧
    ckA 9 128 1 4 6 false 28 0x3510341005218410521034203520642454205410641042105211041305116411651135115411851105108411052004100420041274288420 (.X 43 0x80800070800060800040800030800050800101000100c00171c001714001640001b5c001b5400175400171c001b48000f6400166800106800126800003800193800183800171400164c00154c00144c001244001010000f2800100c000f34000e34000c24000b24000a240008080007080006080005080004080003080001002 9 10 12 (.L 7 0x608000808000c18200c24000b20200b24000a240 2 6) (.L 17 0x70800040800171c001010001b5c001068001b48001268001244001844301838001938000e34000f64000f34000f28000a240 2 7)) = true ∧
    ckA 9 128 1 4 6 true 29 0x84116425542164115411352105213511051152113421042142118510041384100412651064105410052035100510521034100410421074298421 (.X 43 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001268000e58000c00000e44001754000e50000c70001768001b6800126800156000196000174c00164c00154c00144c001240001140000c20000e3c000c18000e34000c0c000b24000724000a240004240008140007140006140004080003080001002 5 7 10 (.L 8 0xe3c000e34000b3c200b24000a34200a240007240007140 15 14) (.L 19 0xe50000e3400144c000a34200a2400154c000424001560000408001960000308001c64300c70000c0c000c20000c180008140006140007140 20 14)) = true ∧
    ckA 10 264 1 5 7 false 35 0x96119511761146117511651106213611061162119610051395100512462075244520652076104610751045106510362006203610061062103520052035100510521085289520 (.X 51 0x158800158400152000150c001514000508000308000610000608001528000a1c00081c000b1c001218301244001770001588001768001584002074001f74001e74001c64001b64001a64001528001700001514001760000b2400152000175800061000150c00142c301444001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 20 0x1588001584002088202074001e84201e74001f74001b7c201b64001c64001770001760001758001060201030000e58200e30000f3000093c20091c0 34 21) (.L 21 0x1770001768001758001c64001a64000e58200e30001b64000d30001f6c301f74000434200408001e7400030800217830158400150c00152000081c00091c0 28 23)) = true ∧
    ckA 10 264 1 5 7 true 34 0x9511462175254521652146117511651136210621361106116211352105215211961005139510051276104610751045106510062036100610621035100510521085299521 (.X 45 0x105800104400103c00104c001348001448001060001854001654001954001e50301e74001060000e0000104c00195c001058000e84002064302074001f74001e74001c68001b68001954001854001754001654001448001348000e20001044000e1800103c000e0c000d24000c24000b24000a240008140007140006140004080003080001002 5 7 10 (.L 9 0x104400103c000d44200d24000b3c200b24000c240007302007140 17 16) (.L 21 0x105800103c001654000b3c200b24001754000a24001c5c301c68000428200408001b6800030800216c300e84000e0c000e20000e180008140006140007140 22 16)) = true ∧
    ckA 9 129 2 4 6 false 31 0x1531153015201430652064205320542053211521852105300520053105214320142084200430042065215430643454216421042385200422842174388430 (.X 38 0x120c00032c000308000f3800140c00130c000330001678001d4c301d60001c60001b30300f6c000f5c001a5c00185c00176400161c000f2400182400172400165400140c00130c00120c001114000014000540000f3800053400033000032c0007280009200007180005100003080001002 6 7 18 (.L 19 0x32c00120c000e2c300f38001c48301c60000f5c00185c001764000d64300534001114000540001e4430167800154030165400161c0007180 11 3) (.L 20 0x1114000510000534001e44301678001a10201a5c00193420176400161c00185c000728001c6000142830140c00127020120c0003080006082007180 5 17)) = true ∧
    ckA 9 129 2 4 6 true 30 0x53104310521842164356421153115215431542153211431432105308520052004238420042204206520642015301520532014205420432074398431 (.X 39 0xd6c000d3c000d30000d74000d7000177430174c00164c00127030124400155000154c001544000d74000b00000d70000d6c000b6800195400185000155000174c00164c00154c00144c001244000b40000d3c000b38000d30000b2800090c00080c0007140006140003140004080003080001002 5 3 13 (.L 7 0xd3c000d3000093c20090c00083020080c0003140 15 13) (.L 21 0xd6c000d3000166c30164c00083020080c00144c000308001850000408001a60300b68000a10200b28000b40000b380007403007140006383006140003140 27 13)) = true ∧
    ckA 10 257 2 5 7 false 36 0x63196210621952176217521652116314621162163210630053096200620052395200522052075346530762075206520463016304620162063204530153045201520532085389530 (.X 51 0x128800128000125400124400125c00126000055c300508000308000a60300a1c00081c000610000608000b1c00063c00148c001288001484001280001f74001b74001e74001c64001b64001a6400126000140000125c001458000b2400125400144c000610001244000b3c00103c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 19 0x1288001280001f88201f74001e80201e74001b74001b64001c6400237020148c00145800144c000e58200e30000d4c200d3000093000091c0 34 18) (.L 23 0x148c00148400144c001c8c301c64001a84301a64000d4c200d30001b64000430001b74000408001e7400030800207830128000110c20124400125400085430081c00091c0 35 20)) = true ∧
    ckA 10 257 2 5 7 true 35 0x6310531062195217535653175216521463116314621162163214531153153210630962006200523952005220520762075206520163046201620632045201520532085399531 (.X 45 0xf80000f44000f38000f84000f8800148430144c00198830195800175800154c001a58001574000f88000d00000f84001a60000f80000d7c001a74001e7400157400186c001c6c001a5800195800185800175800154c00144c000d48000f44000d40000f38000d30000b24000724000a240004240008140007140006140004080003080001002 5 7 13 (.L 8 0xf44000f38000b44200b24000a38200a240007240007140 17 15) (.L 23 0xf80000f38001780301758000a38200a2400185800042400186c000408001c6c000308001f70300d7c000c0c200d30000d48000d400008483008140006403006140007140 32 15)) = true ∧
    ckA 11 529 2 6 8 false 39 0x720a72186210721a62106220620073117200630163057201721173116205620572107301730762187210623a620762086206320462073214721463056305730763086347320473047209638a630 (.X 41 0x2188002180000d6000030800268400219400139000215400118c00218800217400218000117c000478001c74301c34000934001b3c001a2c00192c000d60000f5c00110000135800145430045000134800040c001140000f38000930000d30000b2800082430081800070c3007180006140004080003080001002 34 33 36 (.L 22 0x114000118c00117c000e40200f38001a8c301a2c00197c30192c001b3c000b2800026c2004080016283013580004780013480026782026840025483021940021880 16 17) (.L 27 0x2684002180001e98300478001880300d60000408000d30001b08301b3c001730300f5c000f3800103830114000118c00117c001a8c301a2c00197c30192c000b280016283013580013900022903021880 33 38)) = true ∧
    ckA 11 529 2 6 8 true 40 0x562007300620072017205721163187201731a620073117308635573163214631763156311721063107214620862076205720632016204731732147210623a72076218621732047200622a6219639a631 (.X 49 0x1e2400094c000920001d24000950001f74300b7c000b54002150301984000c2c000c28001960001a30301a5c001660301758002740000c2c00260c00250c00240c000300002314000788001984001080000b7c001e24001d24000570001b5c001a5c001960001758000b5400095000094c000e4800104400103c000e34000c28000b280009200007180005100003080001002 4 5 13 (.L 25 0x1e2400094c00117820104400154c300b54002740000b2800129c200e48002228300788000e3400071800253420250c00021830030800240c00260c002390302314001c983005700005100 9 30) (.L 9 0x920001e2400202020108000117820104400103c00043c2005100 8 9)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c200m : ckA 7 32 0 2 4 false 17 0x42146301210032103100430132004200420102026201620032013101020352186210 (.X 23 0xf1c000718000738000730000d38000d30000a34000d40000f1c000a38000738000a30000d30000730000b10000a2400042000071800050800040c00020c0002000001002 3 4 6 (.L 9 0x738000730000a38000a30000a2400052430050800020c00040c0 14 7) (.L 7 0xf1c000718000b3c200b1000081820042000040c0 7 15)) = true := g_10.1
lemma c_c200p : ckA 7 32 0 2 4 true 17 0x43003100320042000202620163006200020342152101310142013211320152196211 (.X 24 0xa2000092000062000052000060c00050c000308000f38000e40000f30000030000e34000c2c000620000520000a2000092000070c00050c0006080005080004080003080001002 2 4 12 (.L 11 0xa20000920001028200e40000d24200e34000f38000f30000c2c00042c2004080 8 10) (.L 5 0x6200005200006080005080004080 8 6)) = true := g_10.2.1
lemma c_c201m : ckA 8 64 0 3 5 false 24 0x740173015401530143012401410174000303730053144310540053004300241024004100030223102300310063187310 (.X 34 0x55c00055800050800040c00040800043000051800081800055c00055800154c00124c00144c000f44001244000f00000f4000081c000f3800040c000830000d30000430000b24000724000a240003240005180008180007180005080004080003080001002 2 3 7 (.L 14 0x55c00055800155c20154c00145820144c00124c001244000f44000f38000a38200a240003240003080 23 5) (.L 17 0xf44000f40000f38001244000b40200b24000a38200a2400124c00072400154c00071800175430055c0005180005080003080 17 15)) = true := g_10.2.2.1
lemma c_c201p : ckA 8 64 0 3 5 true 23 0x23002400540053152311241143114300530041017400310173000303240153014301310041007301030263197311 (.X 33 0xc24000a24000b24000d2400122c000d44000844001240001140000d20000f54000d44000844000f5800161400122c001510000f50001340001240001140000f38000d24000c24000b24000a240008180007180005080004080000080003080001002 6 7 15 (.L 12 0xc24000a24001430200f50000e28200f38000f5400151000040800030800070c2007180 9 12) (.L 13 0x408000508001510001614000f54000f58000f38000a38300a24000d24000d200008180007180 2 4)) = true := g_10.2.2.2.1
lemma c_c202m : ckA 9 132 0 4 6 false 27 0x250035015100840004033410251035108501640104028401540165012400410024105101250135006400541064145400340074188410 (.X 32 0x104800103c00184000102c000c28000b28001a50001a60001460000958000e6400184000165c000c2c00102c001600001528301514001350301314001048000e4400103c000e34000c28000b2800092000070c00060c0005100003080001002 3 6 19 (.L 9 0x184000102c001a60000c2c00076830070c00023030030800060c0 16 24) (.L 13 0x103c00104800113c200e44000d48200e34000e6400086420092000095800165c00065c20060c0 15 16)) = true := g_10.2.2.2.2.1
lemma c_c202p : ckA 9 132 0 4 6 true 28 0x8400410024006415650035003400040385003501510025000402840134115401640154113511510125112501410124115400640074198411 (.X 35 0x144c001b5000141400051000071800085000081c000d10300a3400091c300a24000f44000f68000850001b50001a6400182800170c00160c000f0000141400035400144c001230001140000f38000a3400081c000c2c000a240008180007180005100003080001002 2 3 18 (.L 17 0xf38000f44000b38200c2c00114000123000164030160c00064820081800170c00085000135c30144c001b5000026c2003080 14 15) (.L 9 0xf44000f68001140001a6400164030160c0015643003540003080 17 15)) = true := g_10.2.2.2.2.2.1
lemma c_c210m : ckA 8 64 1 3 5 false 25 0x7411731154115311042104114311421174100313731003125324541053100420041043204210032003104310321063287320 (.X 41 0xd20000d10000d60000d5c000d24000918000d1400050800081800040800070c000718000708000f50000d60000f4c000d5c001648001548001444001344001244000d24000f00000d14000f40000d20000f38000d10000c1c000b0c000a0c00070c0009180008180007180003180005080004080003080001002 6 3 9 (.L 16 0xd60000d5c00166020164800155c201548001244001444000f50000f40000f38000b40200b0c000a38200a0c0003180 24 13) (.L 17 0xf50000f4c000f38001444001344000a38200a0c001244000308001548000408001754300d5c000d10000d200008180003180 20 15)) = true := g_10.2.2.2.2.2.2.1
lemma c_c210p : ckA 8 64 1 3 5 true 24 0x731153255311042104114321431142110321321174100313731003125410531004200410421003104310321063297321 (.X 37 0xc4c000c34000c2c000c50001440000c3c000f38001340001244001240001238000c50000a00000c3c000c4c000a5c001648001544001244001440001340001240001140000f38000a1c000c34000a18000c2c000a1000090c00080c0007140006140003140004080003080001002 5 3 10 (.L 7 0xc34000c2c00093420090c00082c20080c0003140 13 12) (.L 17 0xc4c000c2c00134000082c20080c001140000308001544000408001754300a5c000a10000a1c000a180007140006140003140 19 12)) = true := g_10.2.2.2.2.2.2.2.1
lemma c_c211m : ckA 9 128 1 4 6 false 28 0x3510341005218410521034203520642454205410641042105211041305116411651135115411851105108411052004100420041274288420 (.X 43 0x80800070800060800040800030800050800101000100c00171c001714001640001b5c001b5400175400171c001b48000f6400166800106800126800003800193800183800171400164c00154c00144c001244001010000f2800100c000f34000e34000c24000b24000a240008080007080006080005080004080003080001002 9 10 12 (.L 7 0x608000808000c18200c24000b20200b24000a240 2 6) (.L 17 0x70800040800171c001010001b5c001068001b48001268001244001844301838001938000e34000f64000f34000f28000a240 2 7)) = true := g_10.2.2.2.2.2.2.2.2.1
lemma c_c211p : ckA 9 128 1 4 6 true 29 0x84116425542164115411352105213511051152113421042142118510041384100412651064105410052035100510521034100410421074298421 (.X 43 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001268000e58000c00000e44001754000e50000c70001768001b6800126800156000196000174c00164c00154c00144c001240001140000c20000e3c000c18000e34000c0c000b24000724000a240004240008140007140006140004080003080001002 5 7 10 (.L 8 0xe3c000e34000b3c200b24000a34200a240007240007140 15 14) (.L 19 0xe50000e3400144c000a34200a2400154c000424001560000408001960000308001c64300c70000c0c000c20000c180008140006140007140 20 14)) = true := g_10.2.2.2.2.2.2.2.2.2.1
lemma c_c212m : ckA 10 264 1 5 7 false 35 0x96119511761146117511651106213611061162119610051395100512462075244520652076104610751045106510362006203610061062103520052035100510521085289520 (.X 51 0x158800158400152000150c001514000508000308000610000608001528000a1c00081c000b1c001218301244001770001588001768001584002074001f74001e74001c64001b64001a64001528001700001514001760000b2400152000175800061000150c00142c301444001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 20 0x1588001584002088202074001e84201e74001f74001b7c201b64001c64001770001760001758001060201030000e58200e30000f3000093c20091c0 34 21) (.L 21 0x1770001768001758001c64001a64000e58200e30001b64000d30001f6c301f74000434200408001e7400030800217830158400150c00152000081c00091c0 28 23)) = true := g_10.2.2.2.2.2.2.2.2.2.2.1
lemma c_c212p : ckA 10 264 1 5 7 true 34 0x9511462175254521652146117511651136210621361106116211352105215211961005139510051276104610751045106510062036100610621035100510521085299521 (.X 45 0x105800104400103c00104c001348001448001060001854001654001954001e50301e74001060000e0000104c00195c001058000e84002064302074001f74001e74001c68001b68001954001854001754001654001448001348000e20001044000e1800103c000e0c000d24000c24000b24000a240008140007140006140004080003080001002 5 7 10 (.L 9 0x104400103c000d44200d24000b3c200b24000c240007302007140 17 16) (.L 21 0x105800103c001654000b3c200b24001754000a24001c5c301c68000428200408001b6800030800216c300e84000e0c000e20000e180008140006140007140 22 16)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c220m : ckA 9 129 2 4 6 false 31 0x1531153015201430652064205320542053211521852105300520053105214320142084200430042065215430643454216421042385200422842174388430 (.X 38 0x120c00032c000308000f3800140c00130c000330001678001d4c301d60001c60001b30300f6c000f5c001a5c00185c00176400161c000f2400182400172400165400140c00130c00120c001114000014000540000f3800053400033000032c0007280009200007180005100003080001002 6 7 18 (.L 19 0x32c00120c000e2c300f38001c48301c60000f5c00185c001764000d64300534001114000540001e4430167800154030165400161c0007180 11 3) (.L 20 0x1114000510000534001e44301678001a10201a5c00193420176400161c00185c000728001c6000142830140c00127020120c0003080006082007180 5 17)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c220p : ckA 9 129 2 4 6 true 30 0x53104310521842164356421153115215431542153211431432105308520052004238420042204206520642015301520532014205420432074398431 (.X 39 0xd6c000d3c000d30000d74000d7000177430174c00164c00127030124400155000154c001544000d74000b00000d70000d6c000b6800195400185000155000174c00164c00154c00144c001244000b40000d3c000b38000d30000b2800090c00080c0007140006140003140004080003080001002 5 3 13 (.L 7 0xd3c000d3000093c20090c00083020080c0003140 15 13) (.L 21 0xd6c000d3000166c30164c00083020080c00144c000308001850000408001a60300b68000a10200b28000b40000b380007403007140006383006140003140 27 13)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c221m : ckA 10 257 2 5 7 false 36 0x63196210621952176217521652116314621162163210630053096200620052395200522052075346530762075206520463016304620162063204530153045201520532085389530 (.X 51 0x128800128000125400124400125c00126000055c300508000308000a60300a1c00081c000610000608000b1c00063c00148c001288001484001280001f74001b74001e74001c64001b64001a6400126000140000125c001458000b2400125400144c000610001244000b3c00103c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 19 0x1288001280001f88201f74001e80201e74001b74001b64001c6400237020148c00145800144c000e58200e30000d4c200d3000093000091c0 34 18) (.L 23 0x148c00148400144c001c8c301c64001a84301a64000d4c200d30001b64000430001b74000408001e7400030800207830128000110c20124400125400085430081c00091c0 35 20)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c221p : ckA 10 257 2 5 7 true 35 0x6310531062195217535653175216521463116314621162163214531153153210630962006200523952005220520762075206520163046201620632045201520532085399531 (.X 45 0xf80000f44000f38000f84000f8800148430144c00198830195800175800154c001a58001574000f88000d00000f84001a60000f80000d7c001a74001e7400157400186c001c6c001a5800195800185800175800154c00144c000d48000f44000d40000f38000d30000b24000724000a240004240008140007140006140004080003080001002 5 7 13 (.L 8 0xf44000f38000b44200b24000a38200a240007240007140 17 15) (.L 23 0xf80000f38001780301758000a38200a2400185800042400186c000408001c6c000308001f70300d7c000c0c200d30000d48000d400008483008140006403006140007140 32 15)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c222m : ckA 11 529 2 6 8 false 39 0x720a72186210721a62106220620073117200630163057201721173116205620572107301730762187210623a620762086206320462073214721463056305730763086347320473047209638a630 (.X 41 0x2188002180000d6000030800268400219400139000215400118c00218800217400218000117c000478001c74301c34000934001b3c001a2c00192c000d60000f5c00110000135800145430045000134800040c001140000f38000930000d30000b2800082430081800070c3007180006140004080003080001002 34 33 36 (.L 22 0x114000118c00117c000e40200f38001a8c301a2c00197c30192c001b3c000b2800026c2004080016283013580004780013480026782026840025483021940021880 16 17) (.L 27 0x2684002180001e98300478001880300d60000408000d30001b08301b3c001730300f5c000f3800103830114000118c00117c001a8c301a2c00197c30192c000b280016283013580013900022903021880 33 38)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c222p : ckA 11 529 2 6 8 true 40 0x562007300620072017205721163187201731a620073117308635573163214631763156311721063107214620862076205720632016204731732147210623a72076218621732047200622a6219639a631 (.X 49 0x1e2400094c000920001d24000950001f74300b7c000b54002150301984000c2c000c28001960001a30301a5c001660301758002740000c2c00260c00250c00240c000300002314000788001984001080000b7c001e24001d24000570001b5c001a5c001960001758000b5400095000094c000e4800104400103c000e34000c28000b280009200007180005100003080001002 4 5 13 (.L 25 0x1e2400094c00117820104400154c300b54002740000b2800129c200e48002228300788000e3400071800253420250c00021830030800240c00260c002390302314001c983005700005100 9 30) (.L 9 0x920001e2400202020108000117820104400103c00043c2005100 8 9)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_11 :
    ckA 8 80 0 2 5 false 20 0x73017201430142013201310173000203720043004200321031000202320021006218721052144210 (.X 27 0x64c00064800081400061c00081c00061000081000064c00064800113c00103c000c38000f38000c08000c34000c2c000020000a1400091400081400061c00081c00051c0006100005100003082001003 7 5 7 (.L 15 0x64c00064800114c20113c00104820103c000f38000c38000c34000c2c000a34200a1400092c20091400051c0 19 6) (.L 12 0xc38000c2c000f3800092c20091400103c00051000124030064800061000061c00051c0 14 12)) = true ∧
    ckA 8 80 0 2 5 true 18 0x420031003200430002027201730072000203420131013201210132116219721152154211 (.X 20 0xa24000f44000234000718000f40000d40000f38000614000d30000b24000724000524000a240006200007100006100005100000100003082001003 8 6 13 (.L 5 0x7240005240007180006140006200 9 7) (.L 11 0xa24000b24001128200f44000e2c200f38000f40000d40000d300008302006200 9 10)) = true ∧
    ckA 9 160 0 3 6 false 25 0x8401830154015301430124014101840003038300431054005300430024102400410003022310230031007318831063145310 (.X 35 0x76000075c000710000614000610000638000720000a2000076000075c001650001350001550001048001348001008001044000a2400103c000614000a38000038000638000d2c00092c000c2c00052c000720000a200009200007100006100005100003082001003 4 5 7 (.L 14 0x76000075c00166020165000155c20155000135000134800104800103c000c3c200c2c00052c0005100 24 7) (.L 17 0x104800104400103c001348000d44200d2c000c3c200c2c00135000092c0016500009200018583007600007200007100005100 18 16)) = true ∧
    ckA 9 160 0 3 6 true 24 0x830143115301430124112401410123113101840003038300540053004300240041000302230031007319831163155311 (.X 33 0xd38000d30000d3c00103c001058000d4400134400060800134800065c001358000058001058001250001550000d44001344001244000d3c00103c000d38000d30000814000b24000824000a2400052400061c00081c0006100005100003082001003 4 5 7 (.L 19 0x65c00061c00155c20155000081c001250000824001244000b24000d44000e2c300d38000d30000b24000a30200a240008140005240005100 23 6) (.L 11 0xd38000d30000b38200b24000a30200a2400082400081c00061c0006100005100 14 13)) = true ∧
    ckA 10 324 0 4 7 false 28 0x6501250035013500340094005401640134102510351054105400640024002410040325015101410051009501940104028418941074146410 (.X 33 0x610000510000810000830000d30000710000748001b5400076800126800156400183c000f5c00162c001550000b08001330301340001148301140000040000f38000834000830000d30000b24000a240008100007100006100005100003082001003 9 10 6 (.L 13 0x71000081000076800083400186830183c001734300f5c000f3800163830162c000b24000a240 4 7) (.L 9 0x610000510001b18201b54001414201550001564000a64200a240 4 6)) = true ∧
    ckA 10 324 0 4 7 true 29 0x64019500510025009400040294014101540135014100240025010403510135003400650024113411251135115411540064007415641184199411 (.X 30 0x1b3c000f60000f54001470001b3c001a5c00005c001a64000f60001748001758000a54000f5400144c001244001020001038000f38000838000d14000c14000b140009283009180007203007180002180005100003083001002 4 5 19 (.L 17 0x1a5c001758001a64001c58201470000d64300d1400144c000b1400104c201038001b2c301b3c000f38000f600004602005100 23 26) (.L 9 0x1a5c001748001a64001244000d64300d14000c44300c140005100 23 26)) = true ∧
    ckA 9 160 1 3 6 false 26 0x84118311541153110421041143114211841003138310031254105310042004104320421003200310431032107328832063245320 (.X 42 0xe28000e18000e64000e60000e2c000b20000e1c000710000a20000610000914000920000910001054000e64001050000e6000174c00164c001548001448001348000e2c001008000e1c001044000e2800103c000e18000024000d14000c14000914000b20000a200009200005200007100006100005100003082001003 8 5 10 (.L 16 0xe64000e6000176420174c00166020164c00134800154800105400104400103c000d44200d14000c3c200c140005200 25 14) (.L 17 0x105400105000103c001548001448000c3c200c1400134800051000164c000610001858300e60000e18000e28000a200005200 21 16)) = true ∧
    ckA 9 160 1 3 6 true 25 0x8311531104210411432143114211032132118410031383100312541053100420041042100310431032107329832163255321 (.X 38 0xe54000e3c000e34000e58001648000e4400114000154800144c001448001440000e58000c08000e44000e54000c6000005000174c00144c001648001548001448001348001140000c24000e3c000c20000e34000c18000b14000a1400091c00081c00051c0006100005100003082001003 7 5 10 (.L 7 0xe3c000e34000b3c200b14000a34200a1400051c0 15 14) (.L 17 0xe54000e34001548000a34200a1400134800051000174c00061000185c300c60000c18000c24000c2000091c00081c00051c0 21 14)) = true ∧
    ckA 10 320 1 4 7 false 31 0x3510651064103520521095110520051005210511941134205410341094100420421004120410521154206511351104139510541164117424642084289420 (.X 46 0x1934000d30001734000d50000d3c001a5c000e3c000e30001344001834001e6c001868001e68001b68000e4c001e48001d4800127000162c001b28001328001a5c000b5400193400183400173400161c00001c00151c000d50000e44001344001244000740000e3c000d3c000e30000d30000b20000a080009140008140007180005100003083001002 4 5 18 (.L 18 0x1734000d30001a5c000e30001e68000e44001e4800124400127000107030074000161c00151c00162c000b54000b200008140005100 13 23) (.L 20 0x161c00071800074000162c001d18201d48001c40201270000b20001e48000814001e68000914001a5c001924301934001734000d500004502005100 7 22)) = true ∧
    ckA 10 320 1 4 7 true 30 0x651035106411541152113511352164105210052105119510542194104210541034103421041342110421052005109411041004128429942174256421 (.X 40 0x132c00122c000b40000b24000a24000c2800142c00146400194c001960001570001520001d38001c38000c44001b6800186800195c00185c00115c000e5800151c00142c00132c00122c001100000f14000b40000f34000e34000c28000b24000a240008100002100007100006100005100003082001003 16 11 10 (.L 17 0x610000810000710001b18201b6800152000151c001868001570001960001c3800194c001d3800132c00127430122c000b400 4 6) (.L 13 0x81000071000051000152000151c000f14001570000f34001c38000e34000e58001058300b400 4 8)) = true ∧
    ckA 11 648 1 5 8 false 36 0xa611a51176114611751165110621361106116211a6100513a51005124620452065207610461075104510651036200620361006106210352005203510051052109528a52085247520 (.X 52 0x168c00168800162800161400161c000710000510000818000810001630000c24000a24000d2400142030144c00187400168c00186c001688002178002078001f78001d68001c68001b6800163000180800161c001864000d2c00162800185c00081800161400153430154c00004c00144c001238001138001038000f38000d24000c24000b24000a240008100007100006100005100003082001003 9 11 10 (.L 20 0x168c00168800218c202178001f88201f78002078001c80201c68001d6800187400186400185c00126420123800105c201038001138000b44200b240 35 22) (.L 21 0x187400186c00185c001d68001b6800105c201038001c68000f3800207030207800063c200610001f7800051000227c301688001614001628000a24000b240 29 24)) = true ∧
    ckA 11 648 1 5 8 true 35 0x36106210461006100510a5110620751146210611062105124510a5100513a610521035106521452135210521521136216211361175106510761065114611852575219529a521 (.X 49 0x195000145400144c001460001434000a64000a60000d30000b28000b24000e30001a2c301068000f3830103c001e48001f84002284001008000b2800217000081c00201c001f5c001e5c001d5c001c5c001b14000a64001068001950000a6000146000170000143400075800145400144c00124400103c000e30000d30000b24000a240008180007180005100003083001002 19 20 31 (.L 16 0x1f5c001c5c001e5c001f84002170001e4800228400124400208830201c00164430075800081c00152030145400144c0 23 31) (.L 28 0x145400195000085420081c000a64000758000a24001158201244000424300510001e48001b14001e5c001d6c301d5c001f5c001c5c001f8400217000228400208830201c00075800081800071800131830144c0 21 20)) = true ∧
    ckA 10 321 2 4 7 false 30 0x652114301520053015300520952114209420053164214320532054305420642004200423052104300422942154211521532115318438943074346430 (.X 35 0x92000096000095c000934000928000774001c28301c48001b44001a2400196830116400096000123c00113c00095c001258000c54000c5000074c000c08001240001140000f40000040000f38000934000c2c0009280009200007140006140005100003082001003 5 7 12 (.L 18 0x934000960001634301258001b60301b4400123c00113c000f38001538300c54000c2c000c5000062c3006140004503005100007140 13 9) (.L 7 0x95c000920001d5c20077400132020074c0007140 23 9)) = true ∧
    ckA 10 321 2 4 7 true 31 0x531043105219421642115311521543154215321143143210530952005200423942004220420652064201530152053201420542043208439943174356431 (.X 40 0xf70000f44000f38000f78000f7400197830195400185400147430144c00175800175400174c000f78000d08000f74000f70000d6c00005c001a5800175800195400185400175400165400144c000d48000f44000d40000f38000d30000b14000a1400091c00081c00051c0006100005100003082001003 7 5 13 (.L 7 0xf44000f38000b44200b14000a38200a1400051c0 17 15) (.L 21 0xf70000f38001870301854000a38200a14001654000510001a58000610001b68300d6c000c18200d30000d48000d4000094830091c00084030081c00051c0 28 15)) = true ∧
    ckA 11 641 2 5 8 false 37 0x631a6210621a521762175216521163146211621632106300530a62006200523a52005220520653076207520652046301630462016206320453015304520152053209538a53085347530 (.X 52 0x138c001384001358001348001360001364000760300710000510000c64300c24000a24000818000810000d2400084400159000138c001588001384002078001c78001f78001d68001c68001b6800136400150800136000155c000d2c001358001550000818001348000d44000044000844001038000b38000f38000638000d24000c24000b24000a240008100007100006100005100003082001003 9 11 13 (.L 19 0x138c00138400208c202078001f84201f78001c78001c68001d6800247420159000155c00155000105c201038000f50200f38000b38000b240 35 19) (.L 23 0x1590001588001550001d90301d68001b88301b68000f50200f38001c68000638001c78000610001f7800051000217c301384001214201348001358000a58300a24000b240 36 21)) = true ∧
    ckA 11 641 2 5 8 true 36 0x63105310621a521653175216521463116314621162163214531153153210630a62006200523a5200522052076207520652016304620162063204520152053209539a53185357531 (.X 47 0x118400114c00114000118800118c001688301654001b8c301b60001960001754001c6000177c00118c000f08001188001c68001184000f80001c7c00007c00177c001a74001e74001c60001b60001a60001960001754001654000f5000114c000f48001140000918000f38000d2c00092c000c2c00062c000a1c00091c00081c0006100005100003082001003 4 6 13 (.L 26 0xf80000f50000f48001e80201e74000a50300a1c00084830081c001a7400091c001a6000092c001960000d2c00216420118400133430114c001140000d2c000c40200c2c00091800062c0006100 32 15) (.X 6 0xf50000f48000f380005383005100006100 7 9 12 (.L 8 0x114c001140000d4c200d2c000c40200c2c00092c00091c0 19 17) (.L 7 0xf50000f48000a50300a1c00084830081c00091c0 20 15))) = true ∧
    ckA 12 1297 2 6 9 false 40 0x573057211730472047305630862176218721732017200731b62086205720072116207620562047211630b721b621063007206320463046200620062207301721062376307321173196348630a638b630 (.X 51 0x1228001128000f28000a2c000a24002524302578001e7400102800248c002378000e5c001340300e4c000d3000278c30069c000e3400248c00209800257800247800237800223430068800208400207c001e74001c1c001b1c001a58001958000760000e5c001654001414000e4c001228001128001028000f28000e30000d30000a2c000a240005200007000006080005100003083001002 10 18 31 (.L 22 0x760001c1c001b1c000860300520000470300510001a6c201a58001414001654002650302098000c54200e30002084000e5c001184301128000b5c200a2c0012280 24 7) (.L 27 0xf28000a2c001d3c301e7400172c300e5c002478000e30001990301958001530301654001a58001b68301b1c000760001c1c00086030052000047030051000141400265030209800207c00127c3012280 10 15)) = true ∧
    ckA 12 1297 2 6 9 true 41 0x562007300731b62006200631072017311631172057218720173057311721763156316321463107214620862076205720632016207321473147210623b72076218621732047200622b62196358631a639b631 (.X 50 0x252c000b54000b2800262c000b8c002198300e84000e6800208c301780000e34000d30001758001b34301b6400185830196000284800271400262c00252c000590000b8c000588000e84001780001f1c000978000e34001274000500000770000264001b64000e68001960001758000b5400105000124c00124400103c000e30000d30000b280009200007180005100003083001002 6 7 12 (.L 25 0x252c000b5400139420124c001a54300e68002848000e300014a0201050001e3030097800103c00092000243c200590000420300510000588002714001f88301f1c001c9c3007700007180 11 37) (.L 9 0xb2800252c001d2820127400139420124c0012440006442007180 10 11)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c300m : ckA 8 80 0 2 5 false 20 0x73017201430142013201310173000203720043004200321031000202320021006218721052144210 (.X 27 0x64c00064800081400061c00081c00061000081000064c00064800113c00103c000c38000f38000c08000c34000c2c000020000a1400091400081400061c00081c00051c0006100005100003082001003 7 5 7 (.L 15 0x64c00064800114c20113c00104820103c000f38000c38000c34000c2c000a34200a1400092c20091400051c0 19 6) (.L 12 0xc38000c2c000f3800092c20091400103c00051000124030064800061000061c00051c0 14 12)) = true := g_11.1
lemma c_c300p : ckA 8 80 0 2 5 true 18 0x420031003200430002027201730072000203420131013201210132116219721152154211 (.X 20 0xa24000f44000234000718000f40000d40000f38000614000d30000b24000724000524000a240006200007100006100005100000100003082001003 8 6 13 (.L 5 0x7240005240007180006140006200 9 7) (.L 11 0xa24000b24001128200f44000e2c200f38000f40000d40000d300008302006200 9 10)) = true := g_11.2.1
lemma c_c301m : ckA 9 160 0 3 6 false 25 0x8401830154015301430124014101840003038300431054005300430024102400410003022310230031007318831063145310 (.X 35 0x76000075c000710000614000610000638000720000a2000076000075c001650001350001550001048001348001008001044000a2400103c000614000a38000038000638000d2c00092c000c2c00052c000720000a200009200007100006100005100003082001003 4 5 7 (.L 14 0x76000075c00166020165000155c20155000135000134800104800103c000c3c200c2c00052c0005100 24 7) (.L 17 0x104800104400103c001348000d44200d2c000c3c200c2c00135000092c0016500009200018583007600007200007100005100 18 16)) = true := g_11.2.2.1
lemma c_c301p : ckA 9 160 0 3 6 true 24 0x830143115301430124112401410123113101840003038300540053004300240041000302230031007319831163155311 (.X 33 0xd38000d30000d3c00103c001058000d4400134400060800134800065c001358000058001058001250001550000d44001344001244000d3c00103c000d38000d30000814000b24000824000a2400052400061c00081c0006100005100003082001003 4 5 7 (.L 19 0x65c00061c00155c20155000081c001250000824001244000b24000d44000e2c300d38000d30000b24000a30200a240008140005240005100 23 6) (.L 11 0xd38000d30000b38200b24000a30200a2400082400081c00061c0006100005100 14 13)) = true := g_11.2.2.2.1
lemma c_c302m : ckA 10 324 0 4 7 false 28 0x6501250035013500340094005401640134102510351054105400640024002410040325015101410051009501940104028418941074146410 (.X 33 0x610000510000810000830000d30000710000748001b5400076800126800156400183c000f5c00162c001550000b08001330301340001148301140000040000f38000834000830000d30000b24000a240008100007100006100005100003082001003 9 10 6 (.L 13 0x71000081000076800083400186830183c001734300f5c000f3800163830162c000b24000a240 4 7) (.L 9 0x610000510001b18201b54001414201550001564000a64200a240 4 6)) = true := g_11.2.2.2.2.1
lemma c_c302p : ckA 10 324 0 4 7 true 29 0x64019500510025009400040294014101540135014100240025010403510135003400650024113411251135115411540064007415641184199411 (.X 30 0x1b3c000f60000f54001470001b3c001a5c00005c001a64000f60001748001758000a54000f5400144c001244001020001038000f38000838000d14000c14000b140009283009180007203007180002180005100003083001002 4 5 19 (.L 17 0x1a5c001758001a64001c58201470000d64300d1400144c000b1400104c201038001b2c301b3c000f38000f600004602005100 23 26) (.L 9 0x1a5c001748001a64001244000d64300d14000c44300c140005100 23 26)) = true := g_11.2.2.2.2.2.1
lemma c_c310m : ckA 9 160 1 3 6 false 26 0x84118311541153110421041143114211841003138310031254105310042004104320421003200310431032107328832063245320 (.X 42 0xe28000e18000e64000e60000e2c000b20000e1c000710000a20000610000914000920000910001054000e64001050000e6000174c00164c001548001448001348000e2c001008000e1c001044000e2800103c000e18000024000d14000c14000914000b20000a200009200005200007100006100005100003082001003 8 5 10 (.L 16 0xe64000e6000176420174c00166020164c00134800154800105400104400103c000d44200d14000c3c200c140005200 25 14) (.L 17 0x105400105000103c001548001448000c3c200c1400134800051000164c000610001858300e60000e18000e28000a200005200 21 16)) = true := g_11.2.2.2.2.2.2.1
lemma c_c310p : ckA 9 160 1 3 6 true 25 0x8311531104210411432143114211032132118410031383100312541053100420041042100310431032107329832163255321 (.X 38 0xe54000e3c000e34000e58001648000e4400114000154800144c001448001440000e58000c08000e44000e54000c6000005000174c00144c001648001548001448001348001140000c24000e3c000c20000e34000c18000b14000a1400091c00081c00051c0006100005100003082001003 7 5 10 (.L 7 0xe3c000e34000b3c200b14000a34200a1400051c0 15 14) (.L 17 0xe54000e34001548000a34200a1400134800051000174c00061000185c300c60000c18000c24000c2000091c00081c00051c0 21 14)) = true := g_11.2.2.2.2.2.2.2.1
lemma c_c311m : ckA 10 320 1 4 7 false 31 0x3510651064103520521095110520051005210511941134205410341094100420421004120410521154206511351104139510541164117424642084289420 (.X 46 0x1934000d30001734000d50000d3c001a5c000e3c000e30001344001834001e6c001868001e68001b68000e4c001e48001d4800127000162c001b28001328001a5c000b5400193400183400173400161c00001c00151c000d50000e44001344001244000740000e3c000d3c000e30000d30000b20000a080009140008140007180005100003083001002 4 5 18 (.L 18 0x1734000d30001a5c000e30001e68000e44001e4800124400127000107030074000161c00151c00162c000b54000b200008140005100 13 23) (.L 20 0x161c00071800074000162c001d18201d48001c40201270000b20001e48000814001e68000914001a5c001924301934001734000d500004502005100 7 22)) = true := g_11.2.2.2.2.2.2.2.2.1
lemma c_c311p : ckA 10 320 1 4 7 true 30 0x651035106411541152113511352164105210052105119510542194104210541034103421041342110421052005109411041004128429942174256421 (.X 40 0x132c00122c000b40000b24000a24000c2800142c00146400194c001960001570001520001d38001c38000c44001b6800186800195c00185c00115c000e5800151c00142c00132c00122c001100000f14000b40000f34000e34000c28000b24000a240008100002100007100006100005100003082001003 16 11 10 (.L 17 0x610000810000710001b18201b6800152000151c001868001570001960001c3800194c001d3800132c00127430122c000b400 4 6) (.L 13 0x81000071000051000152000151c000f14001570000f34001c38000e34000e58001058300b400 4 8)) = true := g_11.2.2.2.2.2.2.2.2.2.1
lemma c_c312m : ckA 11 648 1 5 8 false 36 0xa611a51176114611751165110621361106116211a6100513a51005124620452065207610461075104510651036200620361006106210352005203510051052109528a52085247520 (.X 52 0x168c00168800162800161400161c000710000510000818000810001630000c24000a24000d2400142030144c00187400168c00186c001688002178002078001f78001d68001c68001b6800163000180800161c001864000d2c00162800185c00081800161400153430154c00004c00144c001238001138001038000f38000d24000c24000b24000a240008100007100006100005100003082001003 9 11 10 (.L 20 0x168c00168800218c202178001f88201f78002078001c80201c68001d6800187400186400185c00126420123800105c201038001138000b44200b240 35 22) (.L 21 0x187400186c00185c001d68001b6800105c201038001c68000f3800207030207800063c200610001f7800051000227c301688001614001628000a24000b240 29 24)) = true := g_11.2.2.2.2.2.2.2.2.2.2.1
lemma c_c312p : ckA 11 648 1 5 8 true 35 0x36106210461006100510a5110620751146210611062105124510a5100513a610521035106521452135210521521136216211361175106510761065114611852575219529a521 (.X 49 0x195000145400144c001460001434000a64000a60000d30000b28000b24000e30001a2c301068000f3830103c001e48001f84002284001008000b2800217000081c00201c001f5c001e5c001d5c001c5c001b14000a64001068001950000a6000146000170000143400075800145400144c00124400103c000e30000d30000b24000a240008180007180005100003083001002 19 20 31 (.L 16 0x1f5c001c5c001e5c001f84002170001e4800228400124400208830201c00164430075800081c00152030145400144c0 23 31) (.L 28 0x145400195000085420081c000a64000758000a24001158201244000424300510001e48001b14001e5c001d6c301d5c001f5c001c5c001f8400217000228400208830201c00075800081800071800131830144c0 21 20)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c320m : ckA 10 321 2 4 7 false 30 0x652114301520053015300520952114209420053164214320532054305420642004200423052104300422942154211521532115318438943074346430 (.X 35 0x92000096000095c000934000928000774001c28301c48001b44001a2400196830116400096000123c00113c00095c001258000c54000c5000074c000c08001240001140000f40000040000f38000934000c2c0009280009200007140006140005100003082001003 5 7 12 (.L 18 0x934000960001634301258001b60301b4400123c00113c000f38001538300c54000c2c000c5000062c3006140004503005100007140 13 9) (.L 7 0x95c000920001d5c20077400132020074c0007140 23 9)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c320p : ckA 10 321 2 4 7 true 31 0x531043105219421642115311521543154215321143143210530952005200423942004220420652064201530152053201420542043208439943174356431 (.X 40 0xf70000f44000f38000f78000f7400197830195400185400147430144c00175800175400174c000f78000d08000f74000f70000d6c00005c001a5800175800195400185400175400165400144c000d48000f44000d40000f38000d30000b14000a1400091c00081c00051c0006100005100003082001003 7 5 13 (.L 7 0xf44000f38000b44200b14000a38200a1400051c0 17 15) (.L 21 0xf70000f38001870301854000a38200a14001654000510001a58000610001b68300d6c000c18200d30000d48000d4000094830091c00084030081c00051c0 28 15)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c321m : ckA 11 641 2 5 8 false 37 0x631a6210621a521762175216521163146211621632106300530a62006200523a52005220520653076207520652046301630462016206320453015304520152053209538a53085347530 (.X 52 0x138c001384001358001348001360001364000760300710000510000c64300c24000a24000818000810000d2400084400159000138c001588001384002078001c78001f78001d68001c68001b6800136400150800136000155c000d2c001358001550000818001348000d44000044000844001038000b38000f38000638000d24000c24000b24000a240008100007100006100005100003082001003 9 11 13 (.L 19 0x138c00138400208c202078001f84201f78001c78001c68001d6800247420159000155c00155000105c201038000f50200f38000b38000b240 35 19) (.L 23 0x1590001588001550001d90301d68001b88301b68000f50200f38001c68000638001c78000610001f7800051000217c301384001214201348001358000a58300a24000b240 36 21)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c321p : ckA 11 641 2 5 8 true 36 0x63105310621a521653175216521463116314621162163214531153153210630a62006200523a5200522052076207520652016304620162063204520152053209539a53185357531 (.X 47 0x118400114c00114000118800118c001688301654001b8c301b60001960001754001c6000177c00118c000f08001188001c68001184000f80001c7c00007c00177c001a74001e74001c60001b60001a60001960001754001654000f5000114c000f48001140000918000f38000d2c00092c000c2c00062c000a1c00091c00081c0006100005100003082001003 4 6 13 (.L 26 0xf80000f50000f48001e80201e74000a50300a1c00084830081c001a7400091c001a6000092c001960000d2c00216420118400133430114c001140000d2c000c40200c2c00091800062c0006100 32 15) (.X 6 0xf50000f48000f380005383005100006100 7 9 12 (.L 8 0x114c001140000d4c200d2c000c40200c2c00092c00091c0 19 17) (.L 7 0xf50000f48000a50300a1c00084830081c00091c0 20 15))) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c322m : ckA 12 1297 2 6 9 false 40 0x573057211730472047305630862176218721732017200731b62086205720072116207620562047211630b721b621063007206320463046200620062207301721062376307321173196348630a638b630 (.X 51 0x1228001128000f28000a2c000a24002524302578001e7400102800248c002378000e5c001340300e4c000d3000278c30069c000e3400248c00209800257800247800237800223430068800208400207c001e74001c1c001b1c001a58001958000760000e5c001654001414000e4c001228001128001028000f28000e30000d30000a2c000a240005200007000006080005100003083001002 10 18 31 (.L 22 0x760001c1c001b1c000860300520000470300510001a6c201a58001414001654002650302098000c54200e30002084000e5c001184301128000b5c200a2c0012280 24 7) (.L 27 0xf28000a2c001d3c301e7400172c300e5c002478000e30001990301958001530301654001a58001b68301b1c000760001c1c00086030052000047030051000141400265030209800207c00127c3012280 10 15)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c322p : ckA 12 1297 2 6 9 true 41 0x562007300731b62006200631072017311631172057218720173057311721763156316321463107214620862076205720632016207321473147210623b72076218621732047200622b62196358631a639b631 (.X 50 0x252c000b54000b2800262c000b8c002198300e84000e6800208c301780000e34000d30001758001b34301b6400185830196000284800271400262c00252c000590000b8c000588000e84001780001f1c000978000e34001274000500000770000264001b64000e68001960001758000b5400105000124c00124400103c000e30000d30000b280009200007180005100003083001002 6 7 12 (.L 25 0x252c000b5400139420124c001a54300e68002848000e300014a0201050001e3030097800103c00092000243c200590000420300510000588002714001f88301f1c001c9c3007700007180 11 37) (.L 9 0xb2800252c001d2820127400139420124c0012440006442007180 10 11)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

lemma e_a000 : ∀ s, ∃ P Q T, ckA 6 0 2 4 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a000m⟩
  · exact ⟨_, _, _, c_a000p⟩

lemma e_a001 : ∀ s, ∃ P Q T, ckA 7 0 2 4 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a001m⟩
  · exact ⟨_, _, _, c_a001p⟩

lemma e_a002 : ∀ s, ∃ P Q T, ckA 8 64 2 4 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a002m⟩
  · exact ⟨_, _, _, c_a002p⟩

lemma e_a010 : ∀ s, ∃ P Q T, ckA 7 0 2 5 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a010m⟩
  · exact ⟨_, _, _, c_a010p⟩

lemma e_a011 : ∀ s, ∃ P Q T, ckA 8 0 2 5 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a011m⟩
  · exact ⟨_, _, _, c_a011p⟩

lemma e_a012 : ∀ s, ∃ P Q T, ckA 9 128 2 5 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a012m⟩
  · exact ⟨_, _, _, c_a012p⟩

lemma e_a020 : ∀ s, ∃ P Q T, ckA 8 16 2 6 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a020m⟩
  · exact ⟨_, _, _, c_a020p⟩

lemma e_a021 : ∀ s, ∃ P Q T, ckA 9 16 2 6 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a021m⟩
  · exact ⟨_, _, _, c_a021p⟩

lemma e_a022 : ∀ s, ∃ P Q T, ckA 10 272 2 6 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a022m⟩
  · exact ⟨_, _, _, c_a022p⟩

lemma e_a100 : ∀ s, ∃ P Q T, ckA 7 1 3 5 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a100m⟩
  · exact ⟨_, _, _, c_a100p⟩

lemma e_a101 : ∀ s, ∃ P Q T, ckA 8 1 3 5 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a101m⟩
  · exact ⟨_, _, _, c_a101p⟩

lemma e_a102 : ∀ s, ∃ P Q T, ckA 9 129 3 5 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a102m⟩
  · exact ⟨_, _, _, c_a102p⟩

lemma e_a110 : ∀ s, ∃ P Q T, ckA 8 1 3 6 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a110m⟩
  · exact ⟨_, _, _, c_a110p⟩

lemma e_a111 : ∀ s, ∃ P Q T, ckA 9 1 3 6 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a111m⟩
  · exact ⟨_, _, _, c_a111p⟩

lemma e_a112 : ∀ s, ∃ P Q T, ckA 10 257 3 6 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a112m⟩
  · exact ⟨_, _, _, c_a112p⟩

lemma e_a120 : ∀ s, ∃ P Q T, ckA 9 33 3 7 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a120m⟩
  · exact ⟨_, _, _, c_a120p⟩

lemma e_a121 : ∀ s, ∃ P Q T, ckA 10 33 3 7 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a121m⟩
  · exact ⟨_, _, _, c_a121p⟩

lemma e_a122 : ∀ s, ∃ P Q T, ckA 11 545 3 7 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a122m⟩
  · exact ⟨_, _, _, c_a122p⟩

lemma e_a200 : ∀ s, ∃ P Q T, ckA 7 2 3 5 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a200m⟩
  · exact ⟨_, _, _, c_a200p⟩

lemma e_a201 : ∀ s, ∃ P Q T, ckA 8 2 3 5 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a201m⟩
  · exact ⟨_, _, _, c_a201p⟩

lemma e_a202 : ∀ s, ∃ P Q T, ckA 9 130 3 5 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a202m⟩
  · exact ⟨_, _, _, c_a202p⟩

lemma e_a210 : ∀ s, ∃ P Q T, ckA 8 2 3 6 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a210m⟩
  · exact ⟨_, _, _, c_a210p⟩

lemma e_a211 : ∀ s, ∃ P Q T, ckA 9 2 3 6 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a211m⟩
  · exact ⟨_, _, _, c_a211p⟩

lemma e_a212 : ∀ s, ∃ P Q T, ckA 10 258 3 6 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a212m⟩
  · exact ⟨_, _, _, c_a212p⟩

lemma e_a220 : ∀ s, ∃ P Q T, ckA 9 34 3 7 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a220m⟩
  · exact ⟨_, _, _, c_a220p⟩

lemma e_a221 : ∀ s, ∃ P Q T, ckA 10 34 3 7 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a221m⟩
  · exact ⟨_, _, _, c_a221p⟩

lemma e_a222 : ∀ s, ∃ P Q T, ckA 11 546 3 7 0 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a222m⟩
  · exact ⟨_, _, _, c_a222p⟩

lemma e_a300 : ∀ s, ∃ P Q T, ckA 8 5 4 6 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a300m⟩
  · exact ⟨_, _, _, c_a300p⟩

lemma e_a301 : ∀ s, ∃ P Q T, ckA 9 5 4 6 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a301m⟩
  · exact ⟨_, _, _, c_a301p⟩

lemma e_a302 : ∀ s, ∃ P Q T, ckA 10 261 4 6 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a302m⟩
  · exact ⟨_, _, _, c_a302p⟩

lemma e_a310 : ∀ s, ∃ P Q T, ckA 9 5 4 7 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a310m⟩
  · exact ⟨_, _, _, c_a310p⟩

lemma e_a311 : ∀ s, ∃ P Q T, ckA 10 5 4 7 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a311m⟩
  · exact ⟨_, _, _, c_a311p⟩

lemma e_a312 : ∀ s, ∃ P Q T, ckA 11 517 4 7 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a312m⟩
  · exact ⟨_, _, _, c_a312p⟩

lemma e_a320 : ∀ s, ∃ P Q T, ckA 10 69 4 8 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a320m⟩
  · exact ⟨_, _, _, c_a320p⟩

lemma e_a321 : ∀ s, ∃ P Q T, ckA 11 69 4 8 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a321m⟩
  · exact ⟨_, _, _, c_a321p⟩

lemma e_a322 : ∀ s, ∃ P Q T, ckA 12 1093 4 8 1 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_a322m⟩
  · exact ⟨_, _, _, c_a322p⟩

lemma e_b000 : ∀ s, ∃ P Q T, ckA 6 0 0 4 2 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b000m⟩
  · exact ⟨_, _, _, c_b000p⟩

lemma e_b001 : ∀ s, ∃ P Q T, ckA 7 0 0 4 2 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b001m⟩
  · exact ⟨_, _, _, c_b001p⟩

lemma e_b002 : ∀ s, ∃ P Q T, ckA 8 64 0 4 2 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b002m⟩
  · exact ⟨_, _, _, c_b002p⟩

lemma e_b010 : ∀ s, ∃ P Q T, ckA 7 0 1 5 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b010m⟩
  · exact ⟨_, _, _, c_b010p⟩

lemma e_b011 : ∀ s, ∃ P Q T, ckA 8 0 1 5 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b011m⟩
  · exact ⟨_, _, _, c_b011p⟩

lemma e_b012 : ∀ s, ∃ P Q T, ckA 9 128 1 5 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b012m⟩
  · exact ⟨_, _, _, c_b012p⟩

lemma e_b020 : ∀ s, ∃ P Q T, ckA 8 1 2 6 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b020m⟩
  · exact ⟨_, _, _, c_b020p⟩

lemma e_b021 : ∀ s, ∃ P Q T, ckA 9 1 2 6 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b021m⟩
  · exact ⟨_, _, _, c_b021p⟩

lemma e_b022 : ∀ s, ∃ P Q T, ckA 10 257 2 6 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b022m⟩
  · exact ⟨_, _, _, c_b022p⟩

lemma e_b100 : ∀ s, ∃ P Q T, ckA 7 4 0 5 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b100m⟩
  · exact ⟨_, _, _, c_b100p⟩

lemma e_b101 : ∀ s, ∃ P Q T, ckA 8 4 0 5 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b101m⟩
  · exact ⟨_, _, _, c_b101p⟩

lemma e_b102 : ∀ s, ∃ P Q T, ckA 9 132 0 5 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b102m⟩
  · exact ⟨_, _, _, c_b102p⟩

lemma e_b110 : ∀ s, ∃ P Q T, ckA 8 8 1 6 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b110m⟩
  · exact ⟨_, _, _, c_b110p⟩

lemma e_b111 : ∀ s, ∃ P Q T, ckA 9 8 1 6 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b111m⟩
  · exact ⟨_, _, _, c_b111p⟩

lemma e_b112 : ∀ s, ∃ P Q T, ckA 10 264 1 6 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b112m⟩
  · exact ⟨_, _, _, c_b112p⟩

lemma e_b120 : ∀ s, ∃ P Q T, ckA 9 17 2 7 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b120m⟩
  · exact ⟨_, _, _, c_b120p⟩

lemma e_b121 : ∀ s, ∃ P Q T, ckA 10 17 2 7 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b121m⟩
  · exact ⟨_, _, _, c_b121p⟩

lemma e_b122 : ∀ s, ∃ P Q T, ckA 11 529 2 7 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b122m⟩
  · exact ⟨_, _, _, c_b122p⟩

lemma e_b200 : ∀ s, ∃ P Q T, ckA 7 8 0 5 2 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b200m⟩
  · exact ⟨_, _, _, c_b200p⟩

lemma e_b201 : ∀ s, ∃ P Q T, ckA 8 8 0 5 2 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b201m⟩
  · exact ⟨_, _, _, c_b201p⟩

lemma e_b202 : ∀ s, ∃ P Q T, ckA 9 136 0 5 2 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b202m⟩
  · exact ⟨_, _, _, c_b202p⟩

lemma e_b210 : ∀ s, ∃ P Q T, ckA 8 16 1 6 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b210m⟩
  · exact ⟨_, _, _, c_b210p⟩

lemma e_b211 : ∀ s, ∃ P Q T, ckA 9 16 1 6 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b211m⟩
  · exact ⟨_, _, _, c_b211p⟩

lemma e_b212 : ∀ s, ∃ P Q T, ckA 10 272 1 6 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b212m⟩
  · exact ⟨_, _, _, c_b212p⟩

lemma e_b220 : ∀ s, ∃ P Q T, ckA 9 33 2 7 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b220m⟩
  · exact ⟨_, _, _, c_b220p⟩

lemma e_b221 : ∀ s, ∃ P Q T, ckA 10 33 2 7 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b221m⟩
  · exact ⟨_, _, _, c_b221p⟩

lemma e_b222 : ∀ s, ∃ P Q T, ckA 11 545 2 7 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b222m⟩
  · exact ⟨_, _, _, c_b222p⟩

lemma e_b300 : ∀ s, ∃ P Q T, ckA 8 20 0 6 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b300m⟩
  · exact ⟨_, _, _, c_b300p⟩

lemma e_b301 : ∀ s, ∃ P Q T, ckA 9 20 0 6 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b301m⟩
  · exact ⟨_, _, _, c_b301p⟩

lemma e_b302 : ∀ s, ∃ P Q T, ckA 10 276 0 6 3 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b302m⟩
  · exact ⟨_, _, _, c_b302p⟩

lemma e_b310 : ∀ s, ∃ P Q T, ckA 9 40 1 7 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b310m⟩
  · exact ⟨_, _, _, c_b310p⟩

lemma e_b311 : ∀ s, ∃ P Q T, ckA 10 40 1 7 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b311m⟩
  · exact ⟨_, _, _, c_b311p⟩

lemma e_b312 : ∀ s, ∃ P Q T, ckA 11 552 1 7 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b312m⟩
  · exact ⟨_, _, _, c_b312p⟩

lemma e_b320 : ∀ s, ∃ P Q T, ckA 10 81 2 8 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b320m⟩
  · exact ⟨_, _, _, c_b320p⟩

lemma e_b321 : ∀ s, ∃ P Q T, ckA 11 81 2 8 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b321m⟩
  · exact ⟨_, _, _, c_b321p⟩

lemma e_b322 : ∀ s, ∃ P Q T, ckA 12 1105 2 8 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_b322m⟩
  · exact ⟨_, _, _, c_b322p⟩

lemma e_c000 : ∀ s, ∃ P Q T, ckA 6 0 0 2 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c000m⟩
  · exact ⟨_, _, _, c_c000p⟩

lemma e_c001 : ∀ s, ∃ P Q T, ckA 7 0 0 3 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c001m⟩
  · exact ⟨_, _, _, c_c001p⟩

lemma e_c002 : ∀ s, ∃ P Q T, ckA 8 4 0 4 6 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c002m⟩
  · exact ⟨_, _, _, c_c002p⟩

lemma e_c010 : ∀ s, ∃ P Q T, ckA 7 0 1 3 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c010m⟩
  · exact ⟨_, _, _, c_c010p⟩

lemma e_c011 : ∀ s, ∃ P Q T, ckA 8 0 1 4 6 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c011m⟩
  · exact ⟨_, _, _, c_c011p⟩

lemma e_c012 : ∀ s, ∃ P Q T, ckA 9 8 1 5 7 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c012m⟩
  · exact ⟨_, _, _, c_c012p⟩

lemma e_c020 : ∀ s, ∃ P Q T, ckA 8 1 2 4 6 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c020m⟩
  · exact ⟨_, _, _, c_c020p⟩

lemma e_c021 : ∀ s, ∃ P Q T, ckA 9 1 2 5 7 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c021m⟩
  · exact ⟨_, _, _, c_c021p⟩

lemma e_c022 : ∀ s, ∃ P Q T, ckA 10 17 2 6 8 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c022m⟩
  · exact ⟨_, _, _, c_c022p⟩

lemma e_c100 : ∀ s, ∃ P Q T, ckA 7 16 0 2 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c100m⟩
  · exact ⟨_, _, _, c_c100p⟩

lemma e_c101 : ∀ s, ∃ P Q T, ckA 8 32 0 3 6 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c101m⟩
  · exact ⟨_, _, _, c_c101p⟩

lemma e_c102 : ∀ s, ∃ P Q T, ckA 9 68 0 4 7 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c102m⟩
  · exact ⟨_, _, _, c_c102p⟩

lemma e_c110 : ∀ s, ∃ P Q T, ckA 8 32 1 3 6 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c110m⟩
  · exact ⟨_, _, _, c_c110p⟩

lemma e_c111 : ∀ s, ∃ P Q T, ckA 9 64 1 4 7 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c111m⟩
  · exact ⟨_, _, _, c_c111p⟩

lemma e_c112 : ∀ s, ∃ P Q T, ckA 10 136 1 5 8 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c112m⟩
  · exact ⟨_, _, _, c_c112p⟩

lemma e_c120 : ∀ s, ∃ P Q T, ckA 9 65 2 4 7 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c120m⟩
  · exact ⟨_, _, _, c_c120p⟩

lemma e_c121 : ∀ s, ∃ P Q T, ckA 10 129 2 5 8 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c121m⟩
  · exact ⟨_, _, _, c_c121p⟩

lemma e_c122 : ∀ s, ∃ P Q T, ckA 11 273 2 6 9 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c122m⟩
  · exact ⟨_, _, _, c_c122p⟩

lemma e_c200 : ∀ s, ∃ P Q T, ckA 7 32 0 2 4 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c200m⟩
  · exact ⟨_, _, _, c_c200p⟩

lemma e_c201 : ∀ s, ∃ P Q T, ckA 8 64 0 3 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c201m⟩
  · exact ⟨_, _, _, c_c201p⟩

lemma e_c202 : ∀ s, ∃ P Q T, ckA 9 132 0 4 6 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c202m⟩
  · exact ⟨_, _, _, c_c202p⟩

lemma e_c210 : ∀ s, ∃ P Q T, ckA 8 64 1 3 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c210m⟩
  · exact ⟨_, _, _, c_c210p⟩

lemma e_c211 : ∀ s, ∃ P Q T, ckA 9 128 1 4 6 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c211m⟩
  · exact ⟨_, _, _, c_c211p⟩

lemma e_c212 : ∀ s, ∃ P Q T, ckA 10 264 1 5 7 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c212m⟩
  · exact ⟨_, _, _, c_c212p⟩

lemma e_c220 : ∀ s, ∃ P Q T, ckA 9 129 2 4 6 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c220m⟩
  · exact ⟨_, _, _, c_c220p⟩

lemma e_c221 : ∀ s, ∃ P Q T, ckA 10 257 2 5 7 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c221m⟩
  · exact ⟨_, _, _, c_c221p⟩

lemma e_c222 : ∀ s, ∃ P Q T, ckA 11 529 2 6 8 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c222m⟩
  · exact ⟨_, _, _, c_c222p⟩

lemma e_c300 : ∀ s, ∃ P Q T, ckA 8 80 0 2 5 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c300m⟩
  · exact ⟨_, _, _, c_c300p⟩

lemma e_c301 : ∀ s, ∃ P Q T, ckA 9 160 0 3 6 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c301m⟩
  · exact ⟨_, _, _, c_c301p⟩

lemma e_c302 : ∀ s, ∃ P Q T, ckA 10 324 0 4 7 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c302m⟩
  · exact ⟨_, _, _, c_c302p⟩

lemma e_c310 : ∀ s, ∃ P Q T, ckA 9 160 1 3 6 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c310m⟩
  · exact ⟨_, _, _, c_c310p⟩

lemma e_c311 : ∀ s, ∃ P Q T, ckA 10 320 1 4 7 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c311m⟩
  · exact ⟨_, _, _, c_c311p⟩

lemma e_c312 : ∀ s, ∃ P Q T, ckA 11 648 1 5 8 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c312m⟩
  · exact ⟨_, _, _, c_c312p⟩

lemma e_c320 : ∀ s, ∃ P Q T, ckA 10 321 2 4 7 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c320m⟩
  · exact ⟨_, _, _, c_c320p⟩

lemma e_c321 : ∀ s, ∃ P Q T, ckA 11 641 2 5 8 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c321m⟩
  · exact ⟨_, _, _, c_c321p⟩

lemma e_c322 : ∀ s, ∃ P Q T, ckA 12 1297 2 6 9 s P Q T = true := by
  rintro (_ | _)
  · exact ⟨_, _, _, c_c322m⟩
  · exact ⟨_, _, _, c_c322p⟩

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro n N hn d b K W bd rev tri anti isl fit gr i j hij hj full x y hxy s k p q hk hp hq h
  have h2 : b q (2 * (k + 1) + 2) = b q (2 * (k + 1) + 1) := by
    have := h.2
    rwa [show 2 * (k + 1) + 2 = 2 * k + 4 by ring, show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
  have go : ∀ (l : List ℕ) (f A B C : ℕ), (0 < l.length ∧ l.length ≤ 12) →
      (A + 1 < l.length ∧ B + 1 < l.length ∧ C + 1 < l.length ∧
        (C + 1 < A ∨ (A + 1 < C ∧ C + 1 < B) ∨ B + 1 < C) ∧ A + 1 < B) → Gd l f → l.getD 0 0 = 0 →
      l.getD (l.length - 1) 0 + 2 = n → (l.getD A 0 = i ∧ l.getD (A + 1) 0 = i + 1) →
      (l.getD B 0 = j ∧ l.getD (B + 1) 0 = j + 1) → (l.getD C 0 = k ∧ l.getD (C + 1) 0 = k + 1) →
      (∀ s, ∃ P Q T, ckA l.length f A B C s P Q T = true) → False := by
    intro l f A B C g1 g2 g3 g4 g5 g6 g7 g8 g9
    obtain ⟨P, Q, T, g9⟩ := g9 s
    exact close (lay_of g1 g3 g4 g5) bd rev tri anti isl fit hij hj full hxy hp hq h.1 h2 g2.1 g2.2.1 g2.2.2.1
      g6 g7 g8 g2.2.2.2.1 g2.2.2.2.2 g9
  clear bd rev tri anti isl fit gr full hxy hp hq h h2
  rcases hk with hk | hk | hk
  · have m1 : k = 0 ∨ 0 < k := by omega
    have m2 : k + 2 = i ∨ k + 2 < i := by omega
    have o1 := gapO (show i + 2 ≤ j by omega)
    have o2 := gapO (show j + 2 ≤ n - 1 by omega)
    rcases m2 with m2 | m2 <;> rcases m1 with m1 | m1 <;> rcases o1 with o1 | o1 | o1 <;> rcases o2 with o2 | o2 | o2
    · exact go [k, k + 1, i, i + 1, j, j + 1] 0 2 4 0 (show 0 < 6 ∧ 6 ≤ 12 by decide)
        (show 2 + 1 < 6 ∧ 4 + 1 < 6 ∧ 0 + 1 < 6 ∧ (0 + 1 < 2 ∨ (2 + 1 < 0 ∧ 0 + 1 < 4) ∨ 4 + 1 < 0) ∧ 2 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a000
    · exact go [k, k + 1, i, i + 1, j, j + 1, j + 2] 0 2 4 0 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 2 + 1 < 7 ∧ 4 + 1 < 7 ∧ 0 + 1 < 7 ∧ (0 + 1 < 2 ∨ (2 + 1 < 0 ∧ 0 + 1 < 4) ∨ 4 + 1 < 0) ∧ 2 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a001
    · exact go [k, k + 1, i, i + 1, j, j + 1, j + 2, n - 2] 64 2 4 0 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 2 + 1 < 8 ∧ 4 + 1 < 8 ∧ 0 + 1 < 8 ∧ (0 + 1 < 2 ∨ (2 + 1 < 0 ∧ 0 + 1 < 4) ∨ 4 + 1 < 0) ∧ 2 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a002
    · exact go [k, k + 1, i, i + 1, i + 2, j, j + 1] 0 2 5 0 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 2 + 1 < 7 ∧ 5 + 1 < 7 ∧ 0 + 1 < 7 ∧ (0 + 1 < 2 ∨ (2 + 1 < 0 ∧ 0 + 1 < 5) ∨ 5 + 1 < 0) ∧ 2 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a010
    · exact go [k, k + 1, i, i + 1, i + 2, j, j + 1, j + 2] 0 2 5 0 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 2 + 1 < 8 ∧ 5 + 1 < 8 ∧ 0 + 1 < 8 ∧ (0 + 1 < 2 ∨ (2 + 1 < 0 ∧ 0 + 1 < 5) ∨ 5 + 1 < 0) ∧ 2 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a011
    · exact go [k, k + 1, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] 128 2 5 0 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 2 + 1 < 9 ∧ 5 + 1 < 9 ∧ 0 + 1 < 9 ∧ (0 + 1 < 2 ∨ (2 + 1 < 0 ∧ 0 + 1 < 5) ∨ 5 + 1 < 0) ∧ 2 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a012
    · exact go [k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1] 16 2 6 0 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 2 + 1 < 8 ∧ 6 + 1 < 8 ∧ 0 + 1 < 8 ∧ (0 + 1 < 2 ∨ (2 + 1 < 0 ∧ 0 + 1 < 6) ∨ 6 + 1 < 0) ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a020
    · exact go [k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] 16 2 6 0 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 2 + 1 < 9 ∧ 6 + 1 < 9 ∧ 0 + 1 < 9 ∧ (0 + 1 < 2 ∨ (2 + 1 < 0 ∧ 0 + 1 < 6) ∨ 6 + 1 < 0) ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a021
    · exact go [k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] 272 2 6 0 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 2 + 1 < 10 ∧ 6 + 1 < 10 ∧ 0 + 1 < 10 ∧ (0 + 1 < 2 ∨ (2 + 1 < 0 ∧ 0 + 1 < 6) ∨ 6 + 1 < 0) ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a022
    · exact go [0, k, k + 1, i, i + 1, j, j + 1] 1 3 5 1 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 3 + 1 < 7 ∧ 5 + 1 < 7 ∧ 1 + 1 < 7 ∧ (1 + 1 < 3 ∨ (3 + 1 < 1 ∧ 1 + 1 < 5) ∨ 5 + 1 < 1) ∧ 3 + 1 < 5 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a100
    · exact go [0, k, k + 1, i, i + 1, j, j + 1, j + 2] 1 3 5 1 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 3 + 1 < 8 ∧ 5 + 1 < 8 ∧ 1 + 1 < 8 ∧ (1 + 1 < 3 ∨ (3 + 1 < 1 ∧ 1 + 1 < 5) ∨ 5 + 1 < 1) ∧ 3 + 1 < 5 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a101
    · exact go [0, k, k + 1, i, i + 1, j, j + 1, j + 2, n - 2] 129 3 5 1 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 3 + 1 < 9 ∧ 5 + 1 < 9 ∧ 1 + 1 < 9 ∧ (1 + 1 < 3 ∨ (3 + 1 < 1 ∧ 1 + 1 < 5) ∨ 5 + 1 < 1) ∧ 3 + 1 < 5 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a102
    · exact go [0, k, k + 1, i, i + 1, i + 2, j, j + 1] 1 3 6 1 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 3 + 1 < 8 ∧ 6 + 1 < 8 ∧ 1 + 1 < 8 ∧ (1 + 1 < 3 ∨ (3 + 1 < 1 ∧ 1 + 1 < 6) ∨ 6 + 1 < 1) ∧ 3 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a110
    · exact go [0, k, k + 1, i, i + 1, i + 2, j, j + 1, j + 2] 1 3 6 1 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 3 + 1 < 9 ∧ 6 + 1 < 9 ∧ 1 + 1 < 9 ∧ (1 + 1 < 3 ∨ (3 + 1 < 1 ∧ 1 + 1 < 6) ∨ 6 + 1 < 1) ∧ 3 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a111
    · exact go [0, k, k + 1, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] 257 3 6 1 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 3 + 1 < 10 ∧ 6 + 1 < 10 ∧ 1 + 1 < 10 ∧ (1 + 1 < 3 ∨ (3 + 1 < 1 ∧ 1 + 1 < 6) ∨ 6 + 1 < 1) ∧ 3 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a112
    · exact go [0, k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1] 33 3 7 1 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 3 + 1 < 9 ∧ 7 + 1 < 9 ∧ 1 + 1 < 9 ∧ (1 + 1 < 3 ∨ (3 + 1 < 1 ∧ 1 + 1 < 7) ∨ 7 + 1 < 1) ∧ 3 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a120
    · exact go [0, k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] 33 3 7 1 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 3 + 1 < 10 ∧ 7 + 1 < 10 ∧ 1 + 1 < 10 ∧ (1 + 1 < 3 ∨ (3 + 1 < 1 ∧ 1 + 1 < 7) ∨ 7 + 1 < 1) ∧ 3 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a121
    · exact go [0, k, k + 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] 545 3 7 1 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 3 + 1 < 11 ∧ 7 + 1 < 11 ∧ 1 + 1 < 11 ∧ (1 + 1 < 3 ∨ (3 + 1 < 1 ∧ 1 + 1 < 7) ∨ 7 + 1 < 1) ∧ 3 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a122
    · exact go [k, k + 1, i - 1, i, i + 1, j, j + 1] 2 3 5 0 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 3 + 1 < 7 ∧ 5 + 1 < 7 ∧ 0 + 1 < 7 ∧ (0 + 1 < 3 ∨ (3 + 1 < 0 ∧ 0 + 1 < 5) ∨ 5 + 1 < 0) ∧ 3 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a200
    · exact go [k, k + 1, i - 1, i, i + 1, j, j + 1, j + 2] 2 3 5 0 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 3 + 1 < 8 ∧ 5 + 1 < 8 ∧ 0 + 1 < 8 ∧ (0 + 1 < 3 ∨ (3 + 1 < 0 ∧ 0 + 1 < 5) ∨ 5 + 1 < 0) ∧ 3 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a201
    · exact go [k, k + 1, i - 1, i, i + 1, j, j + 1, j + 2, n - 2] 130 3 5 0 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 3 + 1 < 9 ∧ 5 + 1 < 9 ∧ 0 + 1 < 9 ∧ (0 + 1 < 3 ∨ (3 + 1 < 0 ∧ 0 + 1 < 5) ∨ 5 + 1 < 0) ∧ 3 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a202
    · exact go [k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1] 2 3 6 0 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 3 + 1 < 8 ∧ 6 + 1 < 8 ∧ 0 + 1 < 8 ∧ (0 + 1 < 3 ∨ (3 + 1 < 0 ∧ 0 + 1 < 6) ∨ 6 + 1 < 0) ∧ 3 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a210
    · exact go [k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1, j + 2] 2 3 6 0 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 3 + 1 < 9 ∧ 6 + 1 < 9 ∧ 0 + 1 < 9 ∧ (0 + 1 < 3 ∨ (3 + 1 < 0 ∧ 0 + 1 < 6) ∨ 6 + 1 < 0) ∧ 3 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a211
    · exact go [k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] 258 3 6 0 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 3 + 1 < 10 ∧ 6 + 1 < 10 ∧ 0 + 1 < 10 ∧ (0 + 1 < 3 ∨ (3 + 1 < 0 ∧ 0 + 1 < 6) ∨ 6 + 1 < 0) ∧ 3 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a212
    · exact go [k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1] 34 3 7 0 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 3 + 1 < 9 ∧ 7 + 1 < 9 ∧ 0 + 1 < 9 ∧ (0 + 1 < 3 ∨ (3 + 1 < 0 ∧ 0 + 1 < 7) ∨ 7 + 1 < 0) ∧ 3 + 1 < 7 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a220
    · exact go [k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] 34 3 7 0 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 3 + 1 < 10 ∧ 7 + 1 < 10 ∧ 0 + 1 < 10 ∧ (0 + 1 < 3 ∨ (3 + 1 < 0 ∧ 0 + 1 < 7) ∨ 7 + 1 < 0) ∧ 3 + 1 < 7 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a221
    · exact go [k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] 546 3 7 0 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 3 + 1 < 11 ∧ 7 + 1 < 11 ∧ 0 + 1 < 11 ∧ (0 + 1 < 3 ∨ (3 + 1 < 0 ∧ 0 + 1 < 7) ∨ 7 + 1 < 0) ∧ 3 + 1 < 7 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show k = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a222
    · exact go [0, k, k + 1, i - 1, i, i + 1, j, j + 1] 5 4 6 1 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 4 + 1 < 8 ∧ 6 + 1 < 8 ∧ 1 + 1 < 8 ∧ (1 + 1 < 4 ∨ (4 + 1 < 1 ∧ 1 + 1 < 6) ∨ 6 + 1 < 1) ∧ 4 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a300
    · exact go [0, k, k + 1, i - 1, i, i + 1, j, j + 1, j + 2] 5 4 6 1 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 4 + 1 < 9 ∧ 6 + 1 < 9 ∧ 1 + 1 < 9 ∧ (1 + 1 < 4 ∨ (4 + 1 < 1 ∧ 1 + 1 < 6) ∨ 6 + 1 < 1) ∧ 4 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a301
    · exact go [0, k, k + 1, i - 1, i, i + 1, j, j + 1, j + 2, n - 2] 261 4 6 1 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 4 + 1 < 10 ∧ 6 + 1 < 10 ∧ 1 + 1 < 10 ∧ (1 + 1 < 4 ∨ (4 + 1 < 1 ∧ 1 + 1 < 6) ∨ 6 + 1 < 1) ∧ 4 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a302
    · exact go [0, k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1] 5 4 7 1 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 4 + 1 < 9 ∧ 7 + 1 < 9 ∧ 1 + 1 < 9 ∧ (1 + 1 < 4 ∨ (4 + 1 < 1 ∧ 1 + 1 < 7) ∨ 7 + 1 < 1) ∧ 4 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a310
    · exact go [0, k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1, j + 2] 5 4 7 1 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 4 + 1 < 10 ∧ 7 + 1 < 10 ∧ 1 + 1 < 10 ∧ (1 + 1 < 4 ∨ (4 + 1 < 1 ∧ 1 + 1 < 7) ∨ 7 + 1 < 1) ∧ 4 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a311
    · exact go [0, k, k + 1, i - 1, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] 517 4 7 1 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 4 + 1 < 11 ∧ 7 + 1 < 11 ∧ 1 + 1 < 11 ∧ (1 + 1 < 4 ∨ (4 + 1 < 1 ∧ 1 + 1 < 7) ∨ 7 + 1 < 1) ∧ 4 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a312
    · exact go [0, k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1] 69 4 8 1 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 4 + 1 < 10 ∧ 8 + 1 < 10 ∧ 1 + 1 < 10 ∧ (1 + 1 < 4 ∨ (4 + 1 < 1 ∧ 1 + 1 < 8) ∨ 8 + 1 < 1) ∧ 4 + 1 < 8 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a320
    · exact go [0, k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] 69 4 8 1 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 4 + 1 < 11 ∧ 8 + 1 < 11 ∧ 1 + 1 < 11 ∧ (1 + 1 < 4 ∨ (4 + 1 < 1 ∧ 1 + 1 < 8) ∨ 8 + 1 < 1) ∧ 4 + 1 < 8 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a321
    · exact go [0, k, k + 1, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] 1093 4 8 1 (show 0 < 12 ∧ 12 ≤ 12 by decide)
        (show 4 + 1 < 12 ∧ 8 + 1 < 12 ∧ 1 + 1 < 12 ∧ (1 + 1 < 4 ∨ (4 + 1 < 1 ∧ 1 + 1 < 8) ∨ 8 + 1 < 1) ∧ 4 + 1 < 8 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_a322
  · have m1 : k = i + 2 ∨ i + 2 < k := by omega
    have m2 : k + 2 = j ∨ k + 2 < j := by omega
    have o1 := gapO (show 0 ≤ i by omega)
    have o2 := gapO (show j + 2 ≤ n - 1 by omega)
    rcases m2 with m2 | m2 <;> rcases m1 with m1 | m1 <;> rcases o1 with o1 | o1 | o1 <;> rcases o2 with o2 | o2 | o2
    · exact go [i, i + 1, k, k + 1, j, j + 1] 0 0 4 2 (show 0 < 6 ∧ 6 ≤ 12 by decide)
        (show 0 + 1 < 6 ∧ 4 + 1 < 6 ∧ 2 + 1 < 6 ∧ (2 + 1 < 0 ∨ (0 + 1 < 2 ∧ 2 + 1 < 4) ∨ 4 + 1 < 2) ∧ 0 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b000
    · exact go [i, i + 1, k, k + 1, j, j + 1, j + 2] 0 0 4 2 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 0 + 1 < 7 ∧ 4 + 1 < 7 ∧ 2 + 1 < 7 ∧ (2 + 1 < 0 ∨ (0 + 1 < 2 ∧ 2 + 1 < 4) ∨ 4 + 1 < 2) ∧ 0 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b001
    · exact go [i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] 64 0 4 2 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 0 + 1 < 8 ∧ 4 + 1 < 8 ∧ 2 + 1 < 8 ∧ (2 + 1 < 0 ∨ (0 + 1 < 2 ∧ 2 + 1 < 4) ∨ 4 + 1 < 2) ∧ 0 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b002
    · exact go [0, i, i + 1, k, k + 1, j, j + 1] 0 1 5 3 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 1 + 1 < 7 ∧ 5 + 1 < 7 ∧ 3 + 1 < 7 ∧ (3 + 1 < 1 ∨ (1 + 1 < 3 ∧ 3 + 1 < 5) ∨ 5 + 1 < 3) ∧ 1 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b010
    · exact go [0, i, i + 1, k, k + 1, j, j + 1, j + 2] 0 1 5 3 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 1 + 1 < 8 ∧ 5 + 1 < 8 ∧ 3 + 1 < 8 ∧ (3 + 1 < 1 ∨ (1 + 1 < 3 ∧ 3 + 1 < 5) ∨ 5 + 1 < 3) ∧ 1 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b011
    · exact go [0, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] 128 1 5 3 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 1 + 1 < 9 ∧ 5 + 1 < 9 ∧ 3 + 1 < 9 ∧ (3 + 1 < 1 ∨ (1 + 1 < 3 ∧ 3 + 1 < 5) ∨ 5 + 1 < 3) ∧ 1 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b012
    · exact go [0, i - 1, i, i + 1, k, k + 1, j, j + 1] 1 2 6 4 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 2 + 1 < 8 ∧ 6 + 1 < 8 ∧ 4 + 1 < 8 ∧ (4 + 1 < 2 ∨ (2 + 1 < 4 ∧ 4 + 1 < 6) ∨ 6 + 1 < 4) ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b020
    · exact go [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2] 1 2 6 4 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 2 + 1 < 9 ∧ 6 + 1 < 9 ∧ 4 + 1 < 9 ∧ (4 + 1 < 2 ∨ (2 + 1 < 4 ∧ 4 + 1 < 6) ∨ 6 + 1 < 4) ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b021
    · exact go [0, i - 1, i, i + 1, k, k + 1, j, j + 1, j + 2, n - 2] 257 2 6 4 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 2 + 1 < 10 ∧ 6 + 1 < 10 ∧ 4 + 1 < 10 ∧ (4 + 1 < 2 ∨ (2 + 1 < 4 ∧ 4 + 1 < 6) ∨ 6 + 1 < 4) ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b022
    · exact go [i, i + 1, i + 2, k, k + 1, j, j + 1] 4 0 5 3 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 0 + 1 < 7 ∧ 5 + 1 < 7 ∧ 3 + 1 < 7 ∧ (3 + 1 < 0 ∨ (0 + 1 < 3 ∧ 3 + 1 < 5) ∨ 5 + 1 < 3) ∧ 0 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b100
    · exact go [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] 4 0 5 3 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 0 + 1 < 8 ∧ 5 + 1 < 8 ∧ 3 + 1 < 8 ∧ (3 + 1 < 0 ∨ (0 + 1 < 3 ∧ 3 + 1 < 5) ∨ 5 + 1 < 3) ∧ 0 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b101
    · exact go [i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] 132 0 5 3 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 0 + 1 < 9 ∧ 5 + 1 < 9 ∧ 3 + 1 < 9 ∧ (3 + 1 < 0 ∨ (0 + 1 < 3 ∧ 3 + 1 < 5) ∨ 5 + 1 < 3) ∧ 0 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b102
    · exact go [0, i, i + 1, i + 2, k, k + 1, j, j + 1] 8 1 6 4 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 1 + 1 < 8 ∧ 6 + 1 < 8 ∧ 4 + 1 < 8 ∧ (4 + 1 < 1 ∨ (1 + 1 < 4 ∧ 4 + 1 < 6) ∨ 6 + 1 < 4) ∧ 1 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b110
    · exact go [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] 8 1 6 4 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 1 + 1 < 9 ∧ 6 + 1 < 9 ∧ 4 + 1 < 9 ∧ (4 + 1 < 1 ∨ (1 + 1 < 4 ∧ 4 + 1 < 6) ∨ 6 + 1 < 4) ∧ 1 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b111
    · exact go [0, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] 264 1 6 4 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 1 + 1 < 10 ∧ 6 + 1 < 10 ∧ 4 + 1 < 10 ∧ (4 + 1 < 1 ∨ (1 + 1 < 4 ∧ 4 + 1 < 6) ∨ 6 + 1 < 4) ∧ 1 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b112
    · exact go [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1] 17 2 7 5 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 2 + 1 < 9 ∧ 7 + 1 < 9 ∧ 5 + 1 < 9 ∧ (5 + 1 < 2 ∨ (2 + 1 < 5 ∧ 5 + 1 < 7) ∨ 7 + 1 < 5) ∧ 2 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b120
    · exact go [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2] 17 2 7 5 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 2 + 1 < 10 ∧ 7 + 1 < 10 ∧ 5 + 1 < 10 ∧ (5 + 1 < 2 ∨ (2 + 1 < 5 ∧ 5 + 1 < 7) ∨ 7 + 1 < 5) ∧ 2 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b121
    · exact go [0, i - 1, i, i + 1, i + 2, k, k + 1, j, j + 1, j + 2, n - 2] 529 2 7 5 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 2 + 1 < 11 ∧ 7 + 1 < 11 ∧ 5 + 1 < 11 ∧ (5 + 1 < 2 ∨ (2 + 1 < 5 ∧ 5 + 1 < 7) ∨ 7 + 1 < 5) ∧ 2 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b122
    · exact go [i, i + 1, k, k + 1, j - 1, j, j + 1] 8 0 5 2 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 0 + 1 < 7 ∧ 5 + 1 < 7 ∧ 2 + 1 < 7 ∧ (2 + 1 < 0 ∨ (0 + 1 < 2 ∧ 2 + 1 < 5) ∨ 5 + 1 < 2) ∧ 0 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b200
    · exact go [i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] 8 0 5 2 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 0 + 1 < 8 ∧ 5 + 1 < 8 ∧ 2 + 1 < 8 ∧ (2 + 1 < 0 ∨ (0 + 1 < 2 ∧ 2 + 1 < 5) ∨ 5 + 1 < 2) ∧ 0 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b201
    · exact go [i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] 136 0 5 2 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 0 + 1 < 9 ∧ 5 + 1 < 9 ∧ 2 + 1 < 9 ∧ (2 + 1 < 0 ∨ (0 + 1 < 2 ∧ 2 + 1 < 5) ∨ 5 + 1 < 2) ∧ 0 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b202
    · exact go [0, i, i + 1, k, k + 1, j - 1, j, j + 1] 16 1 6 3 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 1 + 1 < 8 ∧ 6 + 1 < 8 ∧ 3 + 1 < 8 ∧ (3 + 1 < 1 ∨ (1 + 1 < 3 ∧ 3 + 1 < 6) ∨ 6 + 1 < 3) ∧ 1 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b210
    · exact go [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] 16 1 6 3 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 1 + 1 < 9 ∧ 6 + 1 < 9 ∧ 3 + 1 < 9 ∧ (3 + 1 < 1 ∨ (1 + 1 < 3 ∧ 3 + 1 < 6) ∨ 6 + 1 < 3) ∧ 1 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b211
    · exact go [0, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] 272 1 6 3 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 1 + 1 < 10 ∧ 6 + 1 < 10 ∧ 3 + 1 < 10 ∧ (3 + 1 < 1 ∨ (1 + 1 < 3 ∧ 3 + 1 < 6) ∨ 6 + 1 < 3) ∧ 1 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b212
    · exact go [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1] 33 2 7 4 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 2 + 1 < 9 ∧ 7 + 1 < 9 ∧ 4 + 1 < 9 ∧ (4 + 1 < 2 ∨ (2 + 1 < 4 ∧ 4 + 1 < 7) ∨ 7 + 1 < 4) ∧ 2 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b220
    · exact go [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2] 33 2 7 4 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 2 + 1 < 10 ∧ 7 + 1 < 10 ∧ 4 + 1 < 10 ∧ (4 + 1 < 2 ∨ (2 + 1 < 4 ∧ 4 + 1 < 7) ∨ 7 + 1 < 4) ∧ 2 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b221
    · exact go [0, i - 1, i, i + 1, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] 545 2 7 4 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 2 + 1 < 11 ∧ 7 + 1 < 11 ∧ 4 + 1 < 11 ∧ (4 + 1 < 2 ∨ (2 + 1 < 4 ∧ 4 + 1 < 7) ∨ 7 + 1 < 4) ∧ 2 + 1 < 7 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b222
    · exact go [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] 20 0 6 3 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 0 + 1 < 8 ∧ 6 + 1 < 8 ∧ 3 + 1 < 8 ∧ (3 + 1 < 0 ∨ (0 + 1 < 3 ∧ 3 + 1 < 6) ∨ 6 + 1 < 3) ∧ 0 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b300
    · exact go [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] 20 0 6 3 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 0 + 1 < 9 ∧ 6 + 1 < 9 ∧ 3 + 1 < 9 ∧ (3 + 1 < 0 ∨ (0 + 1 < 3 ∧ 3 + 1 < 6) ∨ 6 + 1 < 3) ∧ 0 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b301
    · exact go [i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] 276 0 6 3 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 0 + 1 < 10 ∧ 6 + 1 < 10 ∧ 3 + 1 < 10 ∧ (3 + 1 < 0 ∨ (0 + 1 < 3 ∧ 3 + 1 < 6) ∨ 6 + 1 < 3) ∧ 0 + 1 < 6 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b302
    · exact go [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] 40 1 7 4 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 1 + 1 < 9 ∧ 7 + 1 < 9 ∧ 4 + 1 < 9 ∧ (4 + 1 < 1 ∨ (1 + 1 < 4 ∧ 4 + 1 < 7) ∨ 7 + 1 < 4) ∧ 1 + 1 < 7 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b310
    · exact go [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] 40 1 7 4 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 1 + 1 < 10 ∧ 7 + 1 < 10 ∧ 4 + 1 < 10 ∧ (4 + 1 < 1 ∨ (1 + 1 < 4 ∧ 4 + 1 < 7) ∨ 7 + 1 < 4) ∧ 1 + 1 < 7 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b311
    · exact go [0, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] 552 1 7 4 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 1 + 1 < 11 ∧ 7 + 1 < 11 ∧ 4 + 1 < 11 ∧ (4 + 1 < 1 ∨ (1 + 1 < 4 ∧ 4 + 1 < 7) ∨ 7 + 1 < 4) ∧ 1 + 1 < 7 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b312
    · exact go [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1] 81 2 8 5 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 2 + 1 < 10 ∧ 8 + 1 < 10 ∧ 5 + 1 < 10 ∧ (5 + 1 < 2 ∨ (2 + 1 < 5 ∧ 5 + 1 < 8) ∨ 8 + 1 < 5) ∧ 2 + 1 < 8 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b320
    · exact go [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2] 81 2 8 5 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 2 + 1 < 11 ∧ 8 + 1 < 11 ∧ 5 + 1 < 11 ∧ (5 + 1 < 2 ∨ (2 + 1 < 5 ∧ 5 + 1 < 8) ∨ 8 + 1 < 5) ∧ 2 + 1 < 8 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b321
    · exact go [0, i - 1, i, i + 1, i + 2, k, k + 1, j - 1, j, j + 1, j + 2, n - 2] 1105 2 8 5 (show 0 < 12 ∧ 12 ≤ 12 by decide)
        (show 2 + 1 < 12 ∧ 8 + 1 < 12 ∧ 5 + 1 < 12 ∧ (5 + 1 < 2 ∨ (2 + 1 < 5 ∧ 5 + 1 < 8) ∨ 8 + 1 < 5) ∧ 2 + 1 < 8 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_b322
  · have m1 : k = j + 2 ∨ j + 2 < k := by omega
    have m2 : k + 2 = n - 1 ∨ k + 2 < n - 1 := by omega
    have o1 := gapO (show 0 ≤ i by omega)
    have o2 := gapO (show i + 2 ≤ j by omega)
    rcases m2 with m2 | m2 <;> rcases m1 with m1 | m1 <;> rcases o1 with o1 | o1 | o1 <;> rcases o2 with o2 | o2 | o2
    · exact go [i, i + 1, j, j + 1, k, k + 1] 0 0 2 4 (show 0 < 6 ∧ 6 ≤ 12 by decide)
        (show 0 + 1 < 6 ∧ 2 + 1 < 6 ∧ 4 + 1 < 6 ∧ (4 + 1 < 0 ∨ (0 + 1 < 4 ∧ 4 + 1 < 2) ∨ 2 + 1 < 4) ∧ 0 + 1 < 2 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c000
    · exact go [i, i + 1, i + 2, j, j + 1, k, k + 1] 0 0 3 5 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 0 + 1 < 7 ∧ 3 + 1 < 7 ∧ 5 + 1 < 7 ∧ (5 + 1 < 0 ∨ (0 + 1 < 5 ∧ 5 + 1 < 3) ∨ 3 + 1 < 5) ∧ 0 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c001
    · exact go [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] 4 0 4 6 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 0 + 1 < 8 ∧ 4 + 1 < 8 ∧ 6 + 1 < 8 ∧ (6 + 1 < 0 ∨ (0 + 1 < 6 ∧ 6 + 1 < 4) ∨ 4 + 1 < 6) ∧ 0 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c002
    · exact go [0, i, i + 1, j, j + 1, k, k + 1] 0 1 3 5 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 1 + 1 < 7 ∧ 3 + 1 < 7 ∧ 5 + 1 < 7 ∧ (5 + 1 < 1 ∨ (1 + 1 < 5 ∧ 5 + 1 < 3) ∨ 3 + 1 < 5) ∧ 1 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c010
    · exact go [0, i, i + 1, i + 2, j, j + 1, k, k + 1] 0 1 4 6 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 1 + 1 < 8 ∧ 4 + 1 < 8 ∧ 6 + 1 < 8 ∧ (6 + 1 < 1 ∨ (1 + 1 < 6 ∧ 6 + 1 < 4) ∨ 4 + 1 < 6) ∧ 1 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c011
    · exact go [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] 8 1 5 7 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 1 + 1 < 9 ∧ 5 + 1 < 9 ∧ 7 + 1 < 9 ∧ (7 + 1 < 1 ∨ (1 + 1 < 7 ∧ 7 + 1 < 5) ∨ 5 + 1 < 7) ∧ 1 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c012
    · exact go [0, i - 1, i, i + 1, j, j + 1, k, k + 1] 1 2 4 6 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 2 + 1 < 8 ∧ 4 + 1 < 8 ∧ 6 + 1 < 8 ∧ (6 + 1 < 2 ∨ (2 + 1 < 6 ∧ 6 + 1 < 4) ∨ 4 + 1 < 6) ∧ 2 + 1 < 4 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c020
    · exact go [0, i - 1, i, i + 1, i + 2, j, j + 1, k, k + 1] 1 2 5 7 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 2 + 1 < 9 ∧ 5 + 1 < 9 ∧ 7 + 1 < 9 ∧ (7 + 1 < 2 ∨ (2 + 1 < 7 ∧ 7 + 1 < 5) ∨ 5 + 1 < 7) ∧ 2 + 1 < 5 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c021
    · exact go [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1] 17 2 6 8 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 2 + 1 < 10 ∧ 6 + 1 < 10 ∧ 8 + 1 < 10 ∧ (8 + 1 < 2 ∨ (2 + 1 < 8 ∧ 8 + 1 < 6) ∨ 6 + 1 < 8) ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c022
    · exact go [i, i + 1, j, j + 1, j + 2, k, k + 1] 16 0 2 5 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 0 + 1 < 7 ∧ 2 + 1 < 7 ∧ 5 + 1 < 7 ∧ (5 + 1 < 0 ∨ (0 + 1 < 5 ∧ 5 + 1 < 2) ∨ 2 + 1 < 5) ∧ 0 + 1 < 2 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c100
    · exact go [i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1] 32 0 3 6 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 0 + 1 < 8 ∧ 3 + 1 < 8 ∧ 6 + 1 < 8 ∧ (6 + 1 < 0 ∨ (0 + 1 < 6 ∧ 6 + 1 < 3) ∨ 3 + 1 < 6) ∧ 0 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c101
    · exact go [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] 68 0 4 7 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 0 + 1 < 9 ∧ 4 + 1 < 9 ∧ 7 + 1 < 9 ∧ (7 + 1 < 0 ∨ (0 + 1 < 7 ∧ 7 + 1 < 4) ∨ 4 + 1 < 7) ∧ 0 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c102
    · exact go [0, i, i + 1, j, j + 1, j + 2, k, k + 1] 32 1 3 6 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 1 + 1 < 8 ∧ 3 + 1 < 8 ∧ 6 + 1 < 8 ∧ (6 + 1 < 1 ∨ (1 + 1 < 6 ∧ 6 + 1 < 3) ∨ 3 + 1 < 6) ∧ 1 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c110
    · exact go [0, i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1] 64 1 4 7 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 1 + 1 < 9 ∧ 4 + 1 < 9 ∧ 7 + 1 < 9 ∧ (7 + 1 < 1 ∨ (1 + 1 < 7 ∧ 7 + 1 < 4) ∨ 4 + 1 < 7) ∧ 1 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c111
    · exact go [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] 136 1 5 8 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 1 + 1 < 10 ∧ 5 + 1 < 10 ∧ 8 + 1 < 10 ∧ (8 + 1 < 1 ∨ (1 + 1 < 8 ∧ 8 + 1 < 5) ∨ 5 + 1 < 8) ∧ 1 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c112
    · exact go [0, i - 1, i, i + 1, j, j + 1, j + 2, k, k + 1] 65 2 4 7 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 2 + 1 < 9 ∧ 4 + 1 < 9 ∧ 7 + 1 < 9 ∧ (7 + 1 < 2 ∨ (2 + 1 < 7 ∧ 7 + 1 < 4) ∨ 4 + 1 < 7) ∧ 2 + 1 < 4 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c120
    · exact go [0, i - 1, i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1] 129 2 5 8 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 2 + 1 < 10 ∧ 5 + 1 < 10 ∧ 8 + 1 < 10 ∧ (8 + 1 < 2 ∨ (2 + 1 < 8 ∧ 8 + 1 < 5) ∨ 5 + 1 < 8) ∧ 2 + 1 < 5 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c121
    · exact go [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1] 273 2 6 9 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 2 + 1 < 11 ∧ 6 + 1 < 11 ∧ 9 + 1 < 11 ∧ (9 + 1 < 2 ∨ (2 + 1 < 9 ∧ 9 + 1 < 6) ∨ 6 + 1 < 9) ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show k + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c122
    · exact go [i, i + 1, j, j + 1, k, k + 1, n - 2] 32 0 2 4 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 0 + 1 < 7 ∧ 2 + 1 < 7 ∧ 4 + 1 < 7 ∧ (4 + 1 < 0 ∨ (0 + 1 < 4 ∧ 4 + 1 < 2) ∨ 2 + 1 < 4) ∧ 0 + 1 < 2 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c200
    · exact go [i, i + 1, i + 2, j, j + 1, k, k + 1, n - 2] 64 0 3 5 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 0 + 1 < 8 ∧ 3 + 1 < 8 ∧ 5 + 1 < 8 ∧ (5 + 1 < 0 ∨ (0 + 1 < 5 ∧ 5 + 1 < 3) ∨ 3 + 1 < 5) ∧ 0 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c201
    · exact go [i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] 132 0 4 6 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 0 + 1 < 9 ∧ 4 + 1 < 9 ∧ 6 + 1 < 9 ∧ (6 + 1 < 0 ∨ (0 + 1 < 6 ∧ 6 + 1 < 4) ∨ 4 + 1 < 6) ∧ 0 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c202
    · exact go [0, i, i + 1, j, j + 1, k, k + 1, n - 2] 64 1 3 5 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 1 + 1 < 8 ∧ 3 + 1 < 8 ∧ 5 + 1 < 8 ∧ (5 + 1 < 1 ∨ (1 + 1 < 5 ∧ 5 + 1 < 3) ∨ 3 + 1 < 5) ∧ 1 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c210
    · exact go [0, i, i + 1, i + 2, j, j + 1, k, k + 1, n - 2] 128 1 4 6 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 1 + 1 < 9 ∧ 4 + 1 < 9 ∧ 6 + 1 < 9 ∧ (6 + 1 < 1 ∨ (1 + 1 < 6 ∧ 6 + 1 < 4) ∨ 4 + 1 < 6) ∧ 1 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c211
    · exact go [0, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] 264 1 5 7 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 1 + 1 < 10 ∧ 5 + 1 < 10 ∧ 7 + 1 < 10 ∧ (7 + 1 < 1 ∨ (1 + 1 < 7 ∧ 7 + 1 < 5) ∨ 5 + 1 < 7) ∧ 1 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c212
    · exact go [0, i - 1, i, i + 1, j, j + 1, k, k + 1, n - 2] 129 2 4 6 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 2 + 1 < 9 ∧ 4 + 1 < 9 ∧ 6 + 1 < 9 ∧ (6 + 1 < 2 ∨ (2 + 1 < 6 ∧ 6 + 1 < 4) ∨ 4 + 1 < 6) ∧ 2 + 1 < 4 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c220
    · exact go [0, i - 1, i, i + 1, i + 2, j, j + 1, k, k + 1, n - 2] 257 2 5 7 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 2 + 1 < 10 ∧ 5 + 1 < 10 ∧ 7 + 1 < 10 ∧ (7 + 1 < 2 ∨ (2 + 1 < 7 ∧ 7 + 1 < 5) ∨ 5 + 1 < 7) ∧ 2 + 1 < 5 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c221
    · exact go [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, k, k + 1, n - 2] 529 2 6 8 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 2 + 1 < 11 ∧ 6 + 1 < 11 ∧ 8 + 1 < 11 ∧ (8 + 1 < 2 ∨ (2 + 1 < 8 ∧ 8 + 1 < 6) ∨ 6 + 1 < 8) ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c222
    · exact go [i, i + 1, j, j + 1, j + 2, k, k + 1, n - 2] 80 0 2 5 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 0 + 1 < 8 ∧ 2 + 1 < 8 ∧ 5 + 1 < 8 ∧ (5 + 1 < 0 ∨ (0 + 1 < 5 ∧ 5 + 1 < 2) ∨ 2 + 1 < 5) ∧ 0 + 1 < 2 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c300
    · exact go [i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1, n - 2] 160 0 3 6 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 0 + 1 < 9 ∧ 3 + 1 < 9 ∧ 6 + 1 < 9 ∧ (6 + 1 < 0 ∨ (0 + 1 < 6 ∧ 6 + 1 < 3) ∨ 3 + 1 < 6) ∧ 0 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c301
    · exact go [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] 324 0 4 7 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 0 + 1 < 10 ∧ 4 + 1 < 10 ∧ 7 + 1 < 10 ∧ (7 + 1 < 0 ∨ (0 + 1 < 7 ∧ 7 + 1 < 4) ∨ 4 + 1 < 7) ∧ 0 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c302
    · exact go [0, i, i + 1, j, j + 1, j + 2, k, k + 1, n - 2] 160 1 3 6 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 1 + 1 < 9 ∧ 3 + 1 < 9 ∧ 6 + 1 < 9 ∧ (6 + 1 < 1 ∨ (1 + 1 < 6 ∧ 6 + 1 < 3) ∨ 3 + 1 < 6) ∧ 1 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c310
    · exact go [0, i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1, n - 2] 320 1 4 7 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 1 + 1 < 10 ∧ 4 + 1 < 10 ∧ 7 + 1 < 10 ∧ (7 + 1 < 1 ∨ (1 + 1 < 7 ∧ 7 + 1 < 4) ∨ 4 + 1 < 7) ∧ 1 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c311
    · exact go [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] 648 1 5 8 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 1 + 1 < 11 ∧ 5 + 1 < 11 ∧ 8 + 1 < 11 ∧ (8 + 1 < 1 ∨ (1 + 1 < 8 ∧ 8 + 1 < 5) ∨ 5 + 1 < 8) ∧ 1 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c312
    · exact go [0, i - 1, i, i + 1, j, j + 1, j + 2, k, k + 1, n - 2] 321 2 4 7 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 2 + 1 < 10 ∧ 4 + 1 < 10 ∧ 7 + 1 < 10 ∧ (7 + 1 < 2 ∨ (2 + 1 < 7 ∧ 7 + 1 < 4) ∨ 4 + 1 < 7) ∧ 2 + 1 < 4 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c320
    · exact go [0, i - 1, i, i + 1, i + 2, j, j + 1, j + 2, k, k + 1, n - 2] 641 2 5 8 (show 0 < 11 ∧ 11 ≤ 12 by decide)
        (show 2 + 1 < 11 ∧ 5 + 1 < 11 ∧ 8 + 1 < 11 ∧ (8 + 1 < 2 ∨ (2 + 1 < 8 ∧ 8 + 1 < 5) ∨ 5 + 1 < 8) ∧ 2 + 1 < 5 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c321
    · exact go [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, k, k + 1, n - 2] 1297 2 6 9 (show 0 < 12 ∧ 12 ≤ 12 by decide)
        (show 2 + 1 < 12 ∧ 6 + 1 < 12 ∧ 9 + 1 < 12 ∧ (9 + 1 < 2 ∨ (2 + 1 < 9 ∧ 9 + 1 < 6) ∨ 6 + 1 < 9) ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ e_c322

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2.sol
