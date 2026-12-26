import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
Families that jump over a gap have no break, first family

The proof is uniform in `n`.  It is a port of the sibling proof; only classes with two cells in `i, i+1, j, j+1` need a point (`wn`).
1. Only the points with two cells in `i, i+1, j, j+1` and a third cell among these, `k, k+1`, and the first and the
   last cell of each gap are used.  The ranges between these cells are contracted to one slot (`Lay`, `ps`).
2. A direction `d x y` is read as the order of `x` and `y` at each tick (`Zo`): the order is transitive, it flips once in a
   half turn, and it flips only in a slot where one word is constant true and the other is constant false.
3. This leaves 108 layouts and two signs.  For each of them a short propagation certificate (`Tr`, at most 108 steps, one
   split of an order bit) gives a contradiction.  The chain rule for late changes is one of the propagation rules.
   The kernel checks the certificates (`ck`, `ck_ok`).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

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
  Bool.xor (b1 q 0) (!s) && (Nat.beq (ei q 4) i && (Nat.beq (ei q 8) (j + 1) &&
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
    (hp : Wc n (b p) s i (j + 1) k) (hq : Wc n (b q) s i (j + 1) (k + 1))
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
          · rw [h0, h1, h2, h4, kA.1, kB.2, kC.1]; exact hp
          · intro _; rw [h4, kC.1]; exact ep
        · refine ⟨q, mm_std Y t1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ (isl q) (by omega) ?_⟩
          · rw [h0, h1, h2, h4, kA.1, kB.2, kC.2]; exact hq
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
      exact ⟨Or.inl kA.1, Or.inr (Or.inr (Or.inr kB.2))⟩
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
    ckA 6 0 2 4 0 false 17 0x4310423432114315430542053210531153105300524543154210422153053201528 (.X 26 0x50c00040c00070c00021c300204000c0400093c000a14000c3c00103c000b3c00093c000a10000e10000e34000c04000b04000204000a2000092000070c00060c00050c00040c0002000001000 8 9 3 (.L 9 0x50c00040c000e14000e10000e3400103420103c00093c0009200 3 5) (.L 6 0x50c00040c000a14000a10000a200009200 3 5)) = true ∧
    ckA 6 0 2 4 0 true 17 0x4300525053105300422153054301531543154211529532104235320542043201430 (.X 24 0x428000408000e10000938300914000814001030000f10000e10000c20000c34000c1c000428000918000b0c000a0c0009140008140007140006140004080001080003080001000 0 1 6 (.L 10 0x428000408000a0c000308000b0c000d2c200c340010300000403001000 10 4) (.L 5 0x4280004080001280001080001000 10 4)) = true ∧
    ckA 7 0 2 4 0 false 23 0x64210531653064306520153104310524042364205420543014315421432164315321543104220530152853201530 (.X 32 0xe40001538001438001338001238000e3400062400071000142c00132c000c48000958000458001538001438001338001238000644000e4000043c000c34000e34000c04000b04000204000a2000092000071400061400040c0002000001000 8 10 6 (.L 18 0x45800071000040c00095800071400000c300100000624000614000b0400064400142c001544201538001438000e40000a40300a200 22 4) (.L 15 0x143800133800142c00132c000b0400010000030020040c000458000710000958000714000920000814000a200 14 20)) = true ∧
    ckA 7 0 2 4 0 true 23 0x4306431143064216521053143206420542005250423042215300530543154216530532064305430152953211531 (.X 29 0xb54000b2400063000162c00132c000b48000b5400152000144000131c00121c000c44000c3c000538001038000f38000c34000528000c10000b24000a2400080400070400020400060c00050c00040c0002000001000 9 10 3 (.L 17 0xc3c000c10000c44000f3800040c00004430010000103800100c00080400144000152000165020162c000b54000b24000a240 15 12) (.L 10 0xc3c000630000c10000f3800060c00040c00053800050c000528000a240 15 12)) = true ∧
    ckA 8 64 2 4 0 false 29 0x74217431643154310530753074307520652074206420542064301431432164215321542153201530152804315430653015310423053104220524 (.X 33 0x170c00160c00031c00030800017000016c001a64001930000160000c1000150c00170c00130c00160c000a2400145420144400124c201244000a44001018000a18000e3c000e2c000d2c000c2c000a2000092000031c0006140004080003080001000 2 4 3 (.L 20 0x160c00170c00105820101800055c200614000a18000a2400182420016000016c000170001a6c201a64000d70200d2c001930000c2c000c100004080 3 22) (.L 20 0x16000016c000170000960300a24001a6c201a64000d70200d2c000a18000e64000e2c001018000e3c00164030160c00073c20031c0003080004080 24 1)) = true ∧
    ckA 8 64 2 4 0 true 29 0x65216530642164201531542115295321043075210530742174200525053104227431743054205430643043201430042375305431643153201530 (.X 33 0x1234000d30001434001334001134001c4c201c5c001b24000904000a04001a44201768000a64001858001854001754000354001654001434001334001234001134001014000f14000e14000d3000052c000a1c0009200007180005100003080001000 0 1 7 (.L 21 0x52c001014000e1400082c200920001940200a6400183830185400091c000a1c000354000718000308001418201434000c08300d300012340000483001000 11 5) (.L 12 0x51000052c001014001b10201b2400082c200920001940200a64000904000a040001000 4 5)) = true ∧
    ckA 7 0 2 5 0 false 26 0x6310531653165214631163146216321153145215321063005300522062465300523652046301630462016286320453015305320 (.X 36 0xc5c000c58000c34000c3800063830060c00070c000728000228000964000960000c5c00155c000c5800135800105800154800144800134800113c00103c000c38000c34000610000c2c00092800072800022800092000052000070c00060c00050c00040c0002000001000 0 1 6 (.L 13 0xc5c000c5800155c0013580015480013480014480019502009640009280002280002000001000 23 12) (.L 14 0x96400096000146430144800116030113c00134800103c001358001058000c58000c340001343001000 25 9)) = true ∧
    ckA 7 0 2 5 0 true 23 0x5306530063146316531052306256520463046206320153045304520532065214621632116311629163005220630 (.X 35 0x1544000f44001150000450300510001314001348000148000100001538001604000704001544000f44001528000f34001150001314001348000148001140000f24000510000230000e30000d30000b20000a2000092000071800051800050c00040c0002000001000 0 2 4 (.L 11 0x1544000f44001528000f24000a20000920000b2000162c2016040001000002000 17 21) (.L 8 0x1544000f44001538000f34000e30000d300002300002000 17 21)) = true ∧
    ckA 8 0 2 5 0 false 32 0x65204620463016306320162815311530532165214521752165317531063046214631752076200531063175307630052306246321163105220530653053204530 (.X 41 0xc20000b20000a20000920000e20000d20000e7c000d7c001f78000274001058001e6c001d6c001c6c001c68001b6800176400133c001804001650000228001754001654001410000224001348000448000444001018000f18000e20000d20000c20000b20000a2000092000041c00061400040c0002000001000 5 6 6 (.L 18 0xa20000920000228000224000274001d6c001c6c00117020044400141000044800165000134800105800133c001018000f180006140 8 10) (.L 22 0x141000044400040c001650001c44301c6c00180c301804001654001d6c000100001754000274000200001764000228000c64200c20000a20000b2000052c3006140 4 20)) = true ∧
    ckA 8 0 2 5 0 true 29 0x6317520063046206520052306257521762165211530452053200530653105227531462146314630453076307530653063211629163163201630 (.X 35 0xd3c000d3000177000186400171c00171800186c00176c001a34001534000904001904001844001758000d5000154c00144c00132c000840001240001140000e28000d3c000e30000d30000b10000a1000091400081400071400061400040c0004080003080001000 0 1 6 (.L 21 0x171800176c00177000061400186c000270300408000814001844000a10000840001140000e28001240000e30000f48200d3c000d30001a340000683001000 6 23) (.L 11 0x171c00171800176c00071400061400186c0009140018640009040019040001000 7 23)) = true ∧
    ckA 9 128 2 5 0 false 38 0x46217520762075310630062415316531463106318620053185208530652046200523863075217530463076305321652145216530453053201530853185216320163016280522053063211631 (.X 43 0x1a54001560001550001c54001b5400195400019400253800246420245c00236c20178c001e88000384000380000f7c001e74000174001118001c54001b54001a54001954001560000614001758000658001550000e4c001230001130001030000f34000e34000a2c000c2c000a2400032000031c0006100005100003080001000 0 1 7 (.L 22 0x156000155000126020123000105020103000113000111800061400211420038400031c00032000131c200e4c002220201e88002538001e740001940001740001000 24 21) (.L 24 0x31c00038400030800131c200e4c000584300614000908300a24000e34001118000a2c000f34001130000c2c000f7c001230001a7c201a54001848301560001c540000703001000 7 3)) = true ∧
    ckA 9 128 2 5 0 true 35 0x6308531752086214621762165207530763065308630063185200625853005236321162916318521463165317531153045204530532005220530652175211630463046206320 (.X 43 0x78800078400071800077c00073c001d7c20057400043c200510000578000788000784001c28001c8000077c001278000578000574001c04001238001b64000264000964001a6400124400184c00174c00164c00154c00144c00124000114000073c000e34000d30000b20000a200009200007180005100003000002000001000 0 3 7 (.L 14 0x144c00184c00164c001b50201b64001a60201a64002058201c80000264001c040002000001000003000 19 20) (.L 24 0x174c00164c00144c00105c301240002058201c80001b50201b64001238001c28000964000e34000a20000920000d30000b2000213030078400062c2007180007880003883003000 19 23)) = true ∧
    ckA 8 16 2 6 0 false 32 0x7310631573176315721562176214731173147217321163146216321073006300622072457305630763006237620473017305720472017287320463016306320 (.X 38 0xf70000f64000f40000f4400074430070c00080c000d20300d2c000c2c000a7c000a78000f70001d70000f64001b64001a64001854001754001654001448001348000f44000f40000710000f38000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 0 1 7 (.L 16 0xf70000f64001d70001b6400187420185400166c201654001754001f5c200a7c000a2c000c2c0002302002000001000 28 15) (.L 16 0xa7c000a7800177c301754001478301448001654001348001b58301b64001a4c301a64000f64000f400001403001000 31 10)) = true ∧
    ckA 8 16 2 6 0 true 29 0x57300730063056304731062247304720762157214721173173211729763157311630763007255720562076204620632046307320173006230731 (.X 34 0xb0400011c000100001100301140001060000d60300e34001c2c001b5c000e5c001a5c001140000b6400106000175000160c00150c00144c00124c20104800113c00103c000e34000530000b04000a0400091c00081c00011c0005180005100003080001000 2 3 7 (.L 14 0x11c000b0400081c000b64000620200518000464200510000530001a30201a5c001b5c00026c3003080 7 1) (.L 9 0xb0400011c001c2c00091c00167020160c00152420150c0003080 1 11)) = true ∧
    ckA 9 16 2 6 0 false 38 0x86310630563007308630073106318730463016306320763057304731472176315731072487205621572047201728173073211731572173204730163146216321062276218621062376208620 (.X 43 0x2108002008001f08001e08000a24000200000100002168002558002514000590001a8c000588001a78002108002008001308001f08001e08001d6c001c6c001a64001834001734001654000550000f38001304001104000448001044201028000f28000e28000d3000042c000a2400081800071800050c00040c0002000001000 2 32 7 (.L 23 0x59000058800050c001c90301c6c000e88300e2800040c001d6c000a24000448002374301a8c001924301a64000748200718002168000818002108001f20201f080020080 36 5) (.L 23 0x2108001e08002168001a78001a64000964200a24000e2800223820058800251400050c00255800040c00165400042c00185420183400172c201734000d300020302020080 2 33)) = true ∧
    ckA 9 16 2 6 0 true 35 0x56208620563006300730073147310725472186310622872157218621762186305730163046307321173117296320462006237630873076315731762057204720473017307320 (.X 42 0x1f60001e60001864001854001550001760001750001650002214000a84000584000980001f60001760001e60000a74000f70000f38000a6c001a58200f68000764001864001854001750001650001550000a4c00094c000948001130001030000f34000e34000c2c000a200009200007180005100003000002000001000 0 1 7 (.L 13 0xa84000a4c000a2000058400094c0009200005100009480003102003000002482002000001000 33 10) (.L 24 0xa4c000a84000a7400094c000584000e74300f38000980002214000f70001080201030000b88200c2c000670300718001130000764001f44201f60001864001e600001783001000 19 10)) = true ∧
    ckA 10 272 2 6 0 false 44 0x46214630563087305730072496219631073063201630062206305721862156217621763086306321163186204721473187205731863176317620473057204720172817307320972007310631973096307321173106239620 (.X 44 0x7040006040005040004040008040001000018ac0022a8002968002868002768002680002580002480002380000b2800228400207c001e6c001d6c001c6c001a6400185c001600200f5800150c00140c001320200f4c001240001140000f34000e24000c34200c24000b24000a240008040007040006040005040004040003080001000 2 3 7 (.L 25 0x504000404002814202868001910201a64002768000e9c200e24000a24002328202380002580002480001d94201d6c001190201140001e6c00124000157820150c00144820140c0003080 1 5) (.L 27 0x258000207c002380001d94201d6c00217c302284000a8c300a24001c6c0022a8000e24002b702018ac0029a830296800273830276800185c001a6400065c20060400046430040400070400021c3003080 32 37)) = true ∧
    ckA 10 272 2 6 0 true 41 0x57314630473016300730063096318721562057208620762087305630863057307630962107259620963007319730062317307320472076218621062297217631863157214721172917317321473163204620 (.X 43 0x242c00232c00222c000b5c000c5c200d30000b280003080009a000019c000f9800019400242c00232c00222c002128202134000734002074001f74001e74001c60001b60001a60001960000b5c001644001544001444001344001244000f40000f38000d30000b2800092000051000061c20060c00050c00040c0003080001000 11 36 5 (.L 18 0x1244001444001544001c48201c60001a50201a60001e54201e74001960001f74002664200f98000e7c200f38000f4000244020242c0 17 18) (.L 25 0x1444001544001344001a50201a60001e54201e7400044c30040c001b6000207400030800276c20019c0000802001000028083009a000019400092000239420232c00222030222c00242c0 17 20)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a000m : ckA 6 0 2 4 0 false 17 0x4310423432114315430542053210531153105300524543154210422153053201528 (.X 26 0x50c00040c00070c00021c300204000c0400093c000a14000c3c00103c000b3c00093c000a10000e10000e34000c04000b04000204000a2000092000070c00060c00050c00040c0002000001000 8 9 3 (.L 9 0x50c00040c000e14000e10000e3400103420103c00093c0009200 3 5) (.L 6 0x50c00040c000a14000a10000a200009200 3 5)) = true := g_0.1
lemma c_a000p : ckA 6 0 2 4 0 true 17 0x4300525053105300422153054301531543154211529532104235320542043201430 (.X 24 0x428000408000e10000938300914000814001030000f10000e10000c20000c34000c1c000428000918000b0c000a0c0009140008140007140006140004080001080003080001000 0 1 6 (.L 10 0x428000408000a0c000308000b0c000d2c200c340010300000403001000 10 4) (.L 5 0x4280004080001280001080001000 10 4)) = true := g_0.2.1
lemma c_a001m : ckA 7 0 2 4 0 false 23 0x64210531653064306520153104310524042364205420543014315421432164315321543104220530152853201530 (.X 32 0xe40001538001438001338001238000e3400062400071000142c00132c000c48000958000458001538001438001338001238000644000e4000043c000c34000e34000c04000b04000204000a2000092000071400061400040c0002000001000 8 10 6 (.L 18 0x45800071000040c00095800071400000c300100000624000614000b0400064400142c001544201538001438000e40000a40300a200 22 4) (.L 15 0x143800133800142c00132c000b0400010000030020040c000458000710000958000714000920000814000a200 14 20)) = true := g_0.2.2.1
lemma c_a001p : ckA 7 0 2 4 0 true 23 0x4306431143064216521053143206420542005250423042215300530543154216530532064305430152953211531 (.X 29 0xb54000b2400063000162c00132c000b48000b5400152000144000131c00121c000c44000c3c000538001038000f38000c34000528000c10000b24000a2400080400070400020400060c00050c00040c0002000001000 9 10 3 (.L 17 0xc3c000c10000c44000f3800040c00004430010000103800100c00080400144000152000165020162c000b54000b24000a240 15 12) (.L 10 0xc3c000630000c10000f3800060c00040c00053800050c000528000a240 15 12)) = true := g_0.2.2.2.1
lemma c_a002m : ckA 8 64 2 4 0 false 29 0x74217431643154310530753074307520652074206420542064301431432164215321542153201530152804315430653015310423053104220524 (.X 33 0x170c00160c00031c00030800017000016c001a64001930000160000c1000150c00170c00130c00160c000a2400145420144400124c201244000a44001018000a18000e3c000e2c000d2c000c2c000a2000092000031c0006140004080003080001000 2 4 3 (.L 20 0x160c00170c00105820101800055c200614000a18000a2400182420016000016c000170001a6c201a64000d70200d2c001930000c2c000c100004080 3 22) (.L 20 0x16000016c000170000960300a24001a6c201a64000d70200d2c000a18000e64000e2c001018000e3c00164030160c00073c20031c0003080004080 24 1)) = true := g_0.2.2.2.2.1
lemma c_a002p : ckA 8 64 2 4 0 true 29 0x65216530642164201531542115295321043075210530742174200525053104227431743054205430643043201430042375305431643153201530 (.X 33 0x1234000d30001434001334001134001c4c201c5c001b24000904000a04001a44201768000a64001858001854001754000354001654001434001334001234001134001014000f14000e14000d3000052c000a1c0009200007180005100003080001000 0 1 7 (.L 21 0x52c001014000e1400082c200920001940200a6400183830185400091c000a1c000354000718000308001418201434000c08300d300012340000483001000 11 5) (.L 12 0x51000052c001014001b10201b2400082c200920001940200a64000904000a040001000 4 5)) = true := g_0.2.2.2.2.2.1
lemma c_a010m : ckA 7 0 2 5 0 false 26 0x6310531653165214631163146216321153145215321063005300522062465300523652046301630462016286320453015305320 (.X 36 0xc5c000c58000c34000c3800063830060c00070c000728000228000964000960000c5c00155c000c5800135800105800154800144800134800113c00103c000c38000c34000610000c2c00092800072800022800092000052000070c00060c00050c00040c0002000001000 0 1 6 (.L 13 0xc5c000c5800155c0013580015480013480014480019502009640009280002280002000001000 23 12) (.L 14 0x96400096000146430144800116030113c00134800103c001358001058000c58000c340001343001000 25 9)) = true := g_0.2.2.2.2.2.2.1
lemma c_a010p : ckA 7 0 2 5 0 true 23 0x5306530063146316531052306256520463046206320153045304520532065214621632116311629163005220630 (.X 35 0x1544000f44001150000450300510001314001348000148000100001538001604000704001544000f44001528000f34001150001314001348000148001140000f24000510000230000e30000d30000b20000a2000092000071800051800050c00040c0002000001000 0 2 4 (.L 11 0x1544000f44001528000f24000a20000920000b2000162c2016040001000002000 17 21) (.L 8 0x1544000f44001538000f34000e30000d300002300002000 17 21)) = true := g_0.2.2.2.2.2.2.2.1
lemma c_a011m : ckA 8 0 2 5 0 false 32 0x65204620463016306320162815311530532165214521752165317531063046214631752076200531063175307630052306246321163105220530653053204530 (.X 41 0xc20000b20000a20000920000e20000d20000e7c000d7c001f78000274001058001e6c001d6c001c6c001c68001b6800176400133c001804001650000228001754001654001410000224001348000448000444001018000f18000e20000d20000c20000b20000a2000092000041c00061400040c0002000001000 5 6 6 (.L 18 0xa20000920000228000224000274001d6c001c6c00117020044400141000044800165000134800105800133c001018000f180006140 8 10) (.L 22 0x141000044400040c001650001c44301c6c00180c301804001654001d6c000100001754000274000200001764000228000c64200c20000a20000b2000052c3006140 4 20)) = true := g_0.2.2.2.2.2.2.2.2.1
lemma c_a011p : ckA 8 0 2 5 0 true 29 0x6317520063046206520052306257521762165211530452053200530653105227531462146314630453076307530653063211629163163201630 (.X 35 0xd3c000d3000177000186400171c00171800186c00176c001a34001534000904001904001844001758000d5000154c00144c00132c000840001240001140000e28000d3c000e30000d30000b10000a1000091400081400071400061400040c0004080003080001000 0 1 6 (.L 21 0x171800176c00177000061400186c000270300408000814001844000a10000840001140000e28001240000e30000f48200d3c000d30001a340000683001000 6 23) (.L 11 0x171c00171800176c00071400061400186c0009140018640009040019040001000 7 23)) = true := g_0.2.2.2.2.2.2.2.2.2.1
lemma c_a012m : ckA 9 128 2 5 0 false 38 0x46217520762075310630062415316531463106318620053185208530652046200523863075217530463076305321652145216530453053201530853185216320163016280522053063211631 (.X 43 0x1a54001560001550001c54001b5400195400019400253800246420245c00236c20178c001e88000384000380000f7c001e74000174001118001c54001b54001a54001954001560000614001758000658001550000e4c001230001130001030000f34000e34000a2c000c2c000a2400032000031c0006100005100003080001000 0 1 7 (.L 22 0x156000155000126020123000105020103000113000111800061400211420038400031c00032000131c200e4c002220201e88002538001e740001940001740001000 24 21) (.L 24 0x31c00038400030800131c200e4c000584300614000908300a24000e34001118000a2c000f34001130000c2c000f7c001230001a7c201a54001848301560001c540000703001000 7 3)) = true := g_0.2.2.2.2.2.2.2.2.2.2.1
lemma c_a012p : ckA 9 128 2 5 0 true 35 0x6308531752086214621762165207530763065308630063185200625853005236321162916318521463165317531153045204530532005220530652175211630463046206320 (.X 43 0x78800078400071800077c00073c001d7c20057400043c200510000578000788000784001c28001c8000077c001278000578000574001c04001238001b64000264000964001a6400124400184c00174c00164c00154c00144c00124000114000073c000e34000d30000b20000a200009200007180005100003000002000001000 0 3 7 (.L 14 0x144c00184c00164c001b50201b64001a60201a64002058201c80000264001c040002000001000003000 19 20) (.L 24 0x174c00164c00144c00105c301240002058201c80001b50201b64001238001c28000964000e34000a20000920000d30000b2000213030078400062c2007180007880003883003000 19 23)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a020m : ckA 8 16 2 6 0 false 32 0x7310631573176315721562176214731173147217321163146216321073006300622072457305630763006237620473017305720472017287320463016306320 (.X 38 0xf70000f64000f40000f4400074430070c00080c000d20300d2c000c2c000a7c000a78000f70001d70000f64001b64001a64001854001754001654001448001348000f44000f40000710000f38000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 0 1 7 (.L 16 0xf70000f64001d70001b6400187420185400166c201654001754001f5c200a7c000a2c000c2c0002302002000001000 28 15) (.L 16 0xa7c000a7800177c301754001478301448001654001348001b58301b64001a4c301a64000f64000f400001403001000 31 10)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a020p : ckA 8 16 2 6 0 true 29 0x57300730063056304731062247304720762157214721173173211729763157311630763007255720562076204620632046307320173006230731 (.X 34 0xb0400011c000100001100301140001060000d60300e34001c2c001b5c000e5c001a5c001140000b6400106000175000160c00150c00144c00124c20104800113c00103c000e34000530000b04000a0400091c00081c00011c0005180005100003080001000 2 3 7 (.L 14 0x11c000b0400081c000b64000620200518000464200510000530001a30201a5c001b5c00026c3003080 7 1) (.L 9 0xb0400011c001c2c00091c00167020160c00152420150c0003080 1 11)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a021m : ckA 9 16 2 6 0 false 38 0x86310630563007308630073106318730463016306320763057304731472176315731072487205621572047201728173073211731572173204730163146216321062276218621062376208620 (.X 43 0x2108002008001f08001e08000a24000200000100002168002558002514000590001a8c000588001a78002108002008001308001f08001e08001d6c001c6c001a64001834001734001654000550000f38001304001104000448001044201028000f28000e28000d3000042c000a2400081800071800050c00040c0002000001000 2 32 7 (.L 23 0x59000058800050c001c90301c6c000e88300e2800040c001d6c000a24000448002374301a8c001924301a64000748200718002168000818002108001f20201f080020080 36 5) (.L 23 0x2108001e08002168001a78001a64000964200a24000e2800223820058800251400050c00255800040c00165400042c00185420183400172c201734000d300020302020080 2 33)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a021p : ckA 9 16 2 6 0 true 35 0x56208620563006300730073147310725472186310622872157218621762186305730163046307321173117296320462006237630873076315731762057204720473017307320 (.X 42 0x1f60001e60001864001854001550001760001750001650002214000a84000584000980001f60001760001e60000a74000f70000f38000a6c001a58200f68000764001864001854001750001650001550000a4c00094c000948001130001030000f34000e34000c2c000a200009200007180005100003000002000001000 0 1 7 (.L 13 0xa84000a4c000a2000058400094c0009200005100009480003102003000002482002000001000 33 10) (.L 24 0xa4c000a84000a7400094c000584000e74300f38000980002214000f70001080201030000b88200c2c000670300718001130000764001f44201f60001864001e600001783001000 19 10)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a022m : ckA 10 272 2 6 0 false 44 0x46214630563087305730072496219631073063201630062206305721862156217621763086306321163186204721473187205731863176317620473057204720172817307320972007310631973096307321173106239620 (.X 44 0x7040006040005040004040008040001000018ac0022a8002968002868002768002680002580002480002380000b2800228400207c001e6c001d6c001c6c001a6400185c001600200f5800150c00140c001320200f4c001240001140000f34000e24000c34200c24000b24000a240008040007040006040005040004040003080001000 2 3 7 (.L 25 0x504000404002814202868001910201a64002768000e9c200e24000a24002328202380002580002480001d94201d6c001190201140001e6c00124000157820150c00144820140c0003080 1 5) (.L 27 0x258000207c002380001d94201d6c00217c302284000a8c300a24001c6c0022a8000e24002b702018ac0029a830296800273830276800185c001a6400065c20060400046430040400070400021c3003080 32 37)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a022p : ckA 10 272 2 6 0 true 41 0x57314630473016300730063096318721562057208620762087305630863057307630962107259620963007319730062317307320472076218621062297217631863157214721172917317321473163204620 (.X 43 0x242c00232c00222c000b5c000c5c200d30000b280003080009a000019c000f9800019400242c00232c00222c002128202134000734002074001f74001e74001c60001b60001a60001960000b5c001644001544001444001344001244000f40000f38000d30000b2800092000051000061c20060c00050c00040c0003080001000 11 36 5 (.L 18 0x1244001444001544001c48201c60001a50201a60001e54201e74001960001f74002664200f98000e7c200f38000f4000244020242c0 17 18) (.L 25 0x1444001544001344001a50201a60001e54201e7400044c30040c001b6000207400030800276c20019c0000802001000028083009a000019400092000239420232c00222030222c00242c0 17 20)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_1 :
    ckA 7 1 3 5 1 false 18 0x64106406540054105326541264164310533653065312541543164302640263816340630 (.X 25 0xc34000d1c000d4000034030040c000f10000c34000944000d40000d0000093c000f10000938000d1c000c28000b2800072800040c0009200004200007140006140004080003080001003 5 6 10 (.L 10 0xc34000d1c000c28000728000b2800112c2009440009380006383006140 13 12) (.L 5 0xc34000d1c000c140007140006140 13 12)) = true ∧
    ckA 7 1 3 5 1 true 18 0x64065302640543025406430654005320540654165312639643126410533064116350631 (.X 27 0x34000032c000308000408300510000814000a44000a24000828000a1c000340000e40000a44001030000f30000300000e3400032c000c2c000a240008140007140006140006100005100003080001003 13 14 9 (.L 10 0x34000032c001030000c2c000f3000113c200a44000a24000d24300e340 16 3) (.L 5 0x34000032c000e40000e2c000e340 16 3)) = true ∧
    ckA 8 1 3 5 1 false 24 0x754076402541543105417541053306417630753006400532753165316541264164316540653026406430263816340630 (.X 29 0x114c00114000065c001744000658001158001550000a5000113c00114c001138000030000948000c48001140000f14000e14000c34000a2c000c2c000a1c00091c00081c00060c00040c00050c0004080003080001003 7 8 10 (.L 18 0xc34000c2c000c4800043430040c000a2c00094800060c000a5000142400065c00155000174400135420114c00114000084030081c0 13 12) (.L 15 0x174400115800065c00065800060c00040c000d10200c34000c2c000c48000a2c000948000a1c00091c00081c0 17 23)) = true ∧
    ckA 8 1 3 5 1 true 24 0x654106407541254054307530753176316531764006410532054005337540643126412639653026406540643016350631 (.X 29 0x1530000c2c00172000175400163000113000103000153000135000081c001214001314000e2800122800002800113c00103c00083c000e0c000a34000c2c000a240003240008180007180005080004080003080001003 2 4 9 (.L 9 0x1228000e28000a24001214000e0c0003240005080003080004080 10 18) (.L 18 0xa34001228000a2400073430081c00121400032400172000131400130c001754001350001530000b50200c2c0016300004583004080 13 10)) = true ∧
    ckA 9 129 3 5 1 false 30 0x864085400641064075412541753026416541054185417630764075406530654085302640643026385431753164316531053285310533863016340630 (.X 35 0x1d0c00037000036c000350000334000308001d0c00037000036c001a14001564001824001734200f5c00161c00151c00035000054c001208200f48000500000e44000e40000f2c000e2c000c2c000334000c28000b280009180008180007180005100003080001003 7 22 10 (.L 21 0x1a1400054c000510000c68300c2c00194c201564000810200818000e2c001524000918000e40001824001c4030037000146020035000036c00166c30161c0 5 26) (.L 19 0x1d0c000370001174200e44001070200e40000e2c000c2c001a30201a1400054c00051000194c20156400081020081800151c00071800161c0 3 29)) = true ∧
    ckA 9 129 3 5 1 true 30 0x64105408540853075302540543075407640064005328541754165418631763185317531653126416431263926406530654064300533864016350631 (.X 31 0x1350001348001d0c001c4c00133400036c00036800133c00066400030000065c00185c000558000554001350001348001140000a24001024000e3c200e2c000c34200c2c00092c000a200009200007100006100005100003080001003 4 7 10 (.L 12 0x36800036c00030800196820066400166c2005580015082005540006100005100007100 26 3) (.L 21 0x36800036c001d0c00196820066400166c200558000a74300a2400065c00055c00102400185c001140001c60201c4c0012443013480013500007503007100 26 3)) = true ∧
    ckA 8 1 3 6 1 false 27 0x264006400740643006417630573027402738743007415640063357407640764176312641563164310632573127415741743117340730 (.X 41 0x191800062c000628000660001360301344000d44000f30000d30001638000d44000e40000e30001a5c00191800066000173c001538001638001550001348001444001344001244000d44000e40000f30000e30000d3000062c000b0c00052800062800082800091c00081c0006000005080004080003080001003 2 4 9 (.L 15 0x628001918000828001a64301a5c00081c00173c00091c000f30001624201638000e30000e400004403004080 10 6) (.L 7 0x62800062c000528000b0c0005080003080004080 10 6)) = true ∧
    ckA 8 1 3 6 1 true 24 0x264064305640764056307630764107405741763157310633074157405730274174312739743027400632064017350731 (.X 33 0xc50000c48000c2c00082c30081c000f1c00030800003000135800165c001654000a50000c50001550000f44001348000c4800122400110c00100c000e0c000f1c00081c000e34000734000c2c000a140009140008180007180005100003080001003 4 5 9 (.L 12 0xc48000c5000134800155000135800165400165c00025c20030800100c0004403005100 18 12) (.L 7 0xc50000c48000a50001224000a140009140005100 20 12)) = true ∧
    ckA 9 1 3 6 1 false 33 0x763157312640573064307641574187300641864186310740064006327430273827408740574056408640764007417630063386307431274156312641643117340730 (.X 44 0xf2000182000083000082800192000081c00192400091c000480001d2400192400205800207c00067c00176c001e70001d48000e48001c34001244000668001b68001920000f2000182000004c00174c00164c00154c00144c001240001140000830000f2c000e2c000d2c000c2c00082800091c00081c0006140004080003080001003 5 6 9 (.L 18 0xf20000830000f2c000c2c000e2c000e4800124000154020154c00164c00174c00205800176c00207c001b6800067c0006680006140 8 15) (.L 22 0x164c00154c00144c002058001054301240001e50301e70000480000e48001c34000408000e2c000d2c000308000c2c00180c2018200008300008280005283006140 19 22)) = true ∧
    ckA 9 1 3 6 1 true 30 0x764187408641064086310740764086400632873176318630763057415731274174312739264056405630643057405730274074300633074117350731 (.X 39 0x1854001b54001a5400195400155000120c00037000194c001b7400107400030000075c000a5c001c5c001b54001a5400195400185400035800175800135000155000133c001244000644000944000e34001034000f34000e30000d30000b20000a200009200007100006100005100003080001003 4 5 9 (.L 11 0x37000035800120c001c5c00175800124400075c0006440007100006100005100 28 3) (.L 21 0x30800035800120c000e08300e34001758001244001034000a5c000944001074000a20000920001b74000b20001b54001a2c201a540018540005603005100 2 3)) = true ∧
    ckA 10 257 3 6 1 false 39 0x873026408641264176415730274027386430863174300641973096400741763164315631963196419740864056405740874076407630863006339630074057315741274174310632064017340730 (.X 46 0x1b28001928001828000a48000a24000b24200c2c001c3c001a28002668200c98000c84001e9400171c00229000235800207c002218002170002070001f70001e40001774001c3c001b28001a2800192800182800175400165400140c00000c00130c000a48001134001034000f34000e34000c2c000a240003200007100006100005100003080001003 4 5 9 (.L 24 0x140c000308000320001d50201774002508301e94002020302070001754001e40001c3c001654001034000f34002358001134001b8c201b280019443019280018280005603005100 3 20) (.L 22 0x1928000a48001164201134000e48200e34000f34001c3c00207000088020032000140c00130c001d5020177400244c20229000171c0022180007100006100005100 10 25)) = true ∧
    ckA 10 257 3 6 1 true 36 0x864057318731574186417641863097409630763097319631964156302640064096406430564074312741273987400633074176407631863127405730574074300632074017350731 (.X 43 0x170c00035000030800190c00180c002164200984000860200920000a8c000988001668002040002240000984002078001f78001a7400103c001c30001b30000030001a1800190c00180c00170c001648001548000350000c4c000a44001244001038000f38000a34000c2c000a140009200007100006100005100003080001003 4 7 10 (.L 14 0x1b30000c4c001c30001d6c201a7400234c200a8c000d70200a34001a18000a140006100005100007100 12 27) (.L 24 0xc2c001b30000c4c000f2c30103c001d6c201a7400234c200a8c002040001668000a44002078001648001244001f7800154800177c30170c0014542003500003080007083007100 11 12)) = true ∧
    ckA 9 33 3 7 1 false 33 0x84007402741573174315740274074308741684158402840683058302838843007326831873167318730074108410733674087406840583128415841843118340830 (.X 43 0x107c001060001038001080001580301544001644000720000658300718000b24000a24000724000c2400108000107c001060001e70001d70001548001000001b64001a6400185c000c50001644001544001350201344001244001038000f38000e34000c24000b24000a240007240007200007180005080004080003080001003 2 4 10 (.L 17 0x103800107c000e34001a7c301a64001d34201d70001b64001e7000086c300720000b78200b24000724000a240004283004080 14 16) (.L 9 0x1038001060000f3800185c00053c20050800035c2003080004080 14 16)) = true ∧
    ckA 9 33 3 7 1 true 30 0x874168410841673087318730683067400733274057300740073208407430574058416831583187406840284184312839583058408430284018350831 (.X 37 0x156000152800156c00086c30081c000d1c001c34301d70001148001140001560001174001d7000156c00186800116400193000185c00162800152800150000143c00133c001148001140000f38000d1c000b30200b1c00081c000a2400081800071800050c00040c0003080001003 2 3 9 (.L 14 0x156000152800186800162800136820133c000e58200f3800143c0012502011480011400002403003080 24 21) (.L 9 0x156000152800185c000a2400055c20050c00042420040c0003080 24 21)) = true ∧
    ckA 10 33 3 7 1 false 39 0x583057406731683187315840973057317430274008416830843028402838743127419731084097418741684107320740873098300733074167409840974087406840583128415841843118340830 (.X 46 0xc24000c70000c20000c2c002030000c34002038000e34000e6c001a6400266c201a98002030001e94002488001588002388001a84000c24002038001f5c001e74000c70000e6c001a6000196000175800124c00004000154000144000134000124400103c000c20000c34000e34000c2c000a1c00091c00081c0007180005080004080003080001003 2 4 9 (.L 25 0x103c001440001540001d3c301e74001950301a64001588001e94001a84002488000a94300a1c000684300718001f90201f5c00081c001758000c20000b58200c2c000c700004703004080 15 16) (.L 21 0xc24000c2000091c00081c000718002118201a84001a6400146420144000154000134000158800124c00238800124400058c2005080003442003080004080 9 12)) = true ∧
    ckA 10 33 3 7 1 true 36 0x673087319831074097310840073268315831974187416841973057305740274074300733084187306830674068409740984087402840583058408430584184312841283918350831 (.X 40 0x2074001e74001d68002174001f7400174000108c002188001f88001c88002174002074001f74001e7400040c001d68001b7020046c001a64001960001748000048000c4800122c00164c00154c00144c00124400103c000e28000d28000c28000b280009180008180007180004140004080003080001003 6 9 9 (.L 13 0x1748000c4800122c001740000c28000b2800103c000d2800083c2008180007342007180009180 18 23) (.L 24 0x1748000c48001244001740000c2800034430040c00108c000e2800041400168c20164c00153820154c00181430196000144c001a64002050202074001d68001e740009783009180 18 23)) = true ∧
    ckA 11 545 3 7 1 false 45 0x58312740a7319731974067310740084058416740684087316831a730a840a83087409840a741073284312841a7409730743057406841873098308741974107416830583028385840284084302741573174310733084118340830 (.X 48 0x1e0c000358000334000308001f0c00037400157c20115400107420114000091c002c60002b50002a6400298400113000287000219c001998001994001890001c8c001c88002180001f0c001e0c000374001c6c00196800190000185c00035800115400144c000a20000f48001140000f38000334000b30200b1c000a1c00091c00081c0006100005100003080001003 23 24 10 (.L 25 0x358001e0c002858202870001b78201c6c001c8800098820091c00081c002520201994002a640019680029a8202984000e68200f38002180000f48002c80202c6000244820189000185c0 22 3) (.L 27 0x1998001994002a64002b98302b5000089430081c0029a820298400144c00091c00219c00234c301c8c002224301c8800059c2005100028700006100016a0300358000d1820033400030800170830185c0 38 25)) = true ∧
    ckA 11 545 3 7 1 true 42 0x983197318731a740a7306730a741a840a73107330841074097300840683158315841873068302841843128390732a831573027405740743097406740984068408740684197418741583058402840843018350831 (.X 42 0x137800137000234c0013840013480029482027a40028842027a000276c00268000258000008000246000234c00208800138400207c001378001874001370001a6c201a5400165400195400185c001650001550001348001138001038000f38000d24000c24000b24000a240008180007180005080004080003080001003 2 3 10 (.L 16 0x2580002680002088001d94201874000d98200d24000b88200b2400185c000a2400055c2005080004282004080003080 32 37) (.L 27 0x207c00258000268000167c301654001d94201874000d98200d24001954002460000c24000864300818001190201138000f30200f3800071800103800231c30234c001e402013780013700003703003080 31 32)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a100m : ckA 7 1 3 5 1 false 18 0x64106406540054105326541264164310533653065312541543164302640263816340630 (.X 25 0xc34000d1c000d4000034030040c000f10000c34000944000d40000d0000093c000f10000938000d1c000c28000b2800072800040c0009200004200007140006140004080003080001003 5 6 10 (.L 10 0xc34000d1c000c28000728000b2800112c2009440009380006383006140 13 12) (.L 5 0xc34000d1c000c140007140006140 13 12)) = true := g_1.1
lemma c_a100p : ckA 7 1 3 5 1 true 18 0x64065302640543025406430654005320540654165312639643126410533064116350631 (.X 27 0x34000032c000308000408300510000814000a44000a24000828000a1c000340000e40000a44001030000f30000300000e3400032c000c2c000a240008140007140006140006100005100003080001003 13 14 9 (.L 10 0x34000032c001030000c2c000f3000113c200a44000a24000d24300e340 16 3) (.L 5 0x34000032c000e40000e2c000e340 16 3)) = true := g_1.2.1
lemma c_a101m : ckA 8 1 3 5 1 false 24 0x754076402541543105417541053306417630753006400532753165316541264164316540653026406430263816340630 (.X 29 0x114c00114000065c001744000658001158001550000a5000113c00114c001138000030000948000c48001140000f14000e14000c34000a2c000c2c000a1c00091c00081c00060c00040c00050c0004080003080001003 7 8 10 (.L 18 0xc34000c2c000c4800043430040c000a2c00094800060c000a5000142400065c00155000174400135420114c00114000084030081c0 13 12) (.L 15 0x174400115800065c00065800060c00040c000d10200c34000c2c000c48000a2c000948000a1c00091c00081c0 17 23)) = true := g_1.2.2.1
lemma c_a101p : ckA 8 1 3 5 1 true 24 0x654106407541254054307530753176316531764006410532054005337540643126412639653026406540643016350631 (.X 29 0x1530000c2c00172000175400163000113000103000153000135000081c001214001314000e2800122800002800113c00103c00083c000e0c000a34000c2c000a240003240008180007180005080004080003080001003 2 4 9 (.L 9 0x1228000e28000a24001214000e0c0003240005080003080004080 10 18) (.L 18 0xa34001228000a2400073430081c00121400032400172000131400130c001754001350001530000b50200c2c0016300004583004080 13 10)) = true := g_1.2.2.2.1
lemma c_a102m : ckA 9 129 3 5 1 false 30 0x864085400641064075412541753026416541054185417630764075406530654085302640643026385431753164316531053285310533863016340630 (.X 35 0x1d0c00037000036c000350000334000308001d0c00037000036c001a14001564001824001734200f5c00161c00151c00035000054c001208200f48000500000e44000e40000f2c000e2c000c2c000334000c28000b280009180008180007180005100003080001003 7 22 10 (.L 21 0x1a1400054c000510000c68300c2c00194c201564000810200818000e2c001524000918000e40001824001c4030037000146020035000036c00166c30161c0 5 26) (.L 19 0x1d0c000370001174200e44001070200e40000e2c000c2c001a30201a1400054c00051000194c20156400081020081800151c00071800161c0 3 29)) = true := g_1.2.2.2.2.1
lemma c_a102p : ckA 9 129 3 5 1 true 30 0x64105408540853075302540543075407640064005328541754165418631763185317531653126416431263926406530654064300533864016350631 (.X 31 0x1350001348001d0c001c4c00133400036c00036800133c00066400030000065c00185c000558000554001350001348001140000a24001024000e3c200e2c000c34200c2c00092c000a200009200007100006100005100003080001003 4 7 10 (.L 12 0x36800036c00030800196820066400166c2005580015082005540006100005100007100 26 3) (.L 21 0x36800036c001d0c00196820066400166c200558000a74300a2400065c00055c00102400185c001140001c60201c4c0012443013480013500007503007100 26 3)) = true := g_1.2.2.2.2.2.1
lemma c_a110m : ckA 8 1 3 6 1 false 27 0x264006400740643006417630573027402738743007415640063357407640764176312641563164310632573127415741743117340730 (.X 41 0x191800062c000628000660001360301344000d44000f30000d30001638000d44000e40000e30001a5c00191800066000173c001538001638001550001348001444001344001244000d44000e40000f30000e30000d3000062c000b0c00052800062800082800091c00081c0006000005080004080003080001003 2 4 9 (.L 15 0x628001918000828001a64301a5c00081c00173c00091c000f30001624201638000e30000e400004403004080 10 6) (.L 7 0x62800062c000528000b0c0005080003080004080 10 6)) = true := g_1.2.2.2.2.2.2.1
lemma c_a110p : ckA 8 1 3 6 1 true 24 0x264064305640764056307630764107405741763157310633074157405730274174312739743027400632064017350731 (.X 33 0xc50000c48000c2c00082c30081c000f1c00030800003000135800165c001654000a50000c50001550000f44001348000c4800122400110c00100c000e0c000f1c00081c000e34000734000c2c000a140009140008180007180005100003080001003 4 5 9 (.L 12 0xc48000c5000134800155000135800165400165c00025c20030800100c0004403005100 18 12) (.L 7 0xc50000c48000a50001224000a140009140005100 20 12)) = true := g_1.2.2.2.2.2.2.2.1
lemma c_a111m : ckA 9 1 3 6 1 false 33 0x763157312640573064307641574187300641864186310740064006327430273827408740574056408640764007417630063386307431274156312641643117340730 (.X 44 0xf2000182000083000082800192000081c00192400091c000480001d2400192400205800207c00067c00176c001e70001d48000e48001c34001244000668001b68001920000f2000182000004c00174c00164c00154c00144c001240001140000830000f2c000e2c000d2c000c2c00082800091c00081c0006140004080003080001003 5 6 9 (.L 18 0xf20000830000f2c000c2c000e2c000e4800124000154020154c00164c00174c00205800176c00207c001b6800067c0006680006140 8 15) (.L 22 0x164c00154c00144c002058001054301240001e50301e70000480000e48001c34000408000e2c000d2c000308000c2c00180c2018200008300008280005283006140 19 22)) = true := g_1.2.2.2.2.2.2.2.2.1
lemma c_a111p : ckA 9 1 3 6 1 true 30 0x764187408641064086310740764086400632873176318630763057415731274174312739264056405630643057405730274074300633074117350731 (.X 39 0x1854001b54001a5400195400155000120c00037000194c001b7400107400030000075c000a5c001c5c001b54001a5400195400185400035800175800135000155000133c001244000644000944000e34001034000f34000e30000d30000b20000a200009200007100006100005100003080001003 4 5 9 (.L 11 0x37000035800120c001c5c00175800124400075c0006440007100006100005100 28 3) (.L 21 0x30800035800120c000e08300e34001758001244001034000a5c000944001074000a20000920001b74000b20001b54001a2c201a540018540005603005100 2 3)) = true := g_1.2.2.2.2.2.2.2.2.2.1
lemma c_a112m : ckA 10 257 3 6 1 false 39 0x873026408641264176415730274027386430863174300641973096400741763164315631963196419740864056405740874076407630863006339630074057315741274174310632064017340730 (.X 46 0x1b28001928001828000a48000a24000b24200c2c001c3c001a28002668200c98000c84001e9400171c00229000235800207c002218002170002070001f70001e40001774001c3c001b28001a2800192800182800175400165400140c00000c00130c000a48001134001034000f34000e34000c2c000a240003200007100006100005100003080001003 4 5 9 (.L 24 0x140c000308000320001d50201774002508301e94002020302070001754001e40001c3c001654001034000f34002358001134001b8c201b280019443019280018280005603005100 3 20) (.L 22 0x1928000a48001164201134000e48200e34000f34001c3c00207000088020032000140c00130c001d5020177400244c20229000171c0022180007100006100005100 10 25)) = true := g_1.2.2.2.2.2.2.2.2.2.2.1
lemma c_a112p : ckA 10 257 3 6 1 true 36 0x864057318731574186417641863097409630763097319631964156302640064096406430564074312741273987400633074176407631863127405730574074300632074017350731 (.X 43 0x170c00035000030800190c00180c002164200984000860200920000a8c000988001668002040002240000984002078001f78001a7400103c001c30001b30000030001a1800190c00180c00170c001648001548000350000c4c000a44001244001038000f38000a34000c2c000a140009200007100006100005100003080001003 4 7 10 (.L 14 0x1b30000c4c001c30001d6c201a7400234c200a8c000d70200a34001a18000a140006100005100007100 12 27) (.L 24 0xc2c001b30000c4c000f2c30103c001d6c201a7400234c200a8c002040001668000a44002078001648001244001f7800154800177c30170c0014542003500003080007083007100 11 12)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a120m : ckA 9 33 3 7 1 false 33 0x84007402741573174315740274074308741684158402840683058302838843007326831873167318730074108410733674087406840583128415841843118340830 (.X 43 0x107c001060001038001080001580301544001644000720000658300718000b24000a24000724000c2400108000107c001060001e70001d70001548001000001b64001a6400185c000c50001644001544001350201344001244001038000f38000e34000c24000b24000a240007240007200007180005080004080003080001003 2 4 10 (.L 17 0x103800107c000e34001a7c301a64001d34201d70001b64001e7000086c300720000b78200b24000724000a240004283004080 14 16) (.L 9 0x1038001060000f3800185c00053c20050800035c2003080004080 14 16)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a120p : ckA 9 33 3 7 1 true 30 0x874168410841673087318730683067400733274057300740073208407430574058416831583187406840284184312839583058408430284018350831 (.X 37 0x156000152800156c00086c30081c000d1c001c34301d70001148001140001560001174001d7000156c00186800116400193000185c00162800152800150000143c00133c001148001140000f38000d1c000b30200b1c00081c000a2400081800071800050c00040c0003080001003 2 3 9 (.L 14 0x156000152800186800162800136820133c000e58200f3800143c0012502011480011400002403003080 24 21) (.L 9 0x156000152800185c000a2400055c20050c00042420040c0003080 24 21)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a121m : ckA 10 33 3 7 1 false 39 0x583057406731683187315840973057317430274008416830843028402838743127419731084097418741684107320740873098300733074167409840974087406840583128415841843118340830 (.X 46 0xc24000c70000c20000c2c002030000c34002038000e34000e6c001a6400266c201a98002030001e94002488001588002388001a84000c24002038001f5c001e74000c70000e6c001a6000196000175800124c00004000154000144000134000124400103c000c20000c34000e34000c2c000a1c00091c00081c0007180005080004080003080001003 2 4 9 (.L 25 0x103c001440001540001d3c301e74001950301a64001588001e94001a84002488000a94300a1c000684300718001f90201f5c00081c001758000c20000b58200c2c000c700004703004080 15 16) (.L 21 0xc24000c2000091c00081c000718002118201a84001a6400146420144000154000134000158800124c00238800124400058c2005080003442003080004080 9 12)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a121p : ckA 10 33 3 7 1 true 36 0x673087319831074097310840073268315831974187416841973057305740274074300733084187306830674068409740984087402840583058408430584184312841283918350831 (.X 40 0x2074001e74001d68002174001f7400174000108c002188001f88001c88002174002074001f74001e7400040c001d68001b7020046c001a64001960001748000048000c4800122c00164c00154c00144c00124400103c000e28000d28000c28000b280009180008180007180004140004080003080001003 6 9 9 (.L 13 0x1748000c4800122c001740000c28000b2800103c000d2800083c2008180007342007180009180 18 23) (.L 24 0x1748000c48001244001740000c2800034430040c00108c000e2800041400168c20164c00153820154c00181430196000144c001a64002050202074001d68001e740009783009180 18 23)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a122m : ckA 11 545 3 7 1 false 45 0x58312740a7319731974067310740084058416740684087316831a730a840a83087409840a741073284312841a7409730743057406841873098308741974107416830583028385840284084302741573174310733084118340830 (.X 48 0x1e0c000358000334000308001f0c00037400157c20115400107420114000091c002c60002b50002a6400298400113000287000219c001998001994001890001c8c001c88002180001f0c001e0c000374001c6c00196800190000185c00035800115400144c000a20000f48001140000f38000334000b30200b1c000a1c00091c00081c0006100005100003080001003 23 24 10 (.L 25 0x358001e0c002858202870001b78201c6c001c8800098820091c00081c002520201994002a640019680029a8202984000e68200f38002180000f48002c80202c6000244820189000185c0 22 3) (.L 27 0x1998001994002a64002b98302b5000089430081c0029a820298400144c00091c00219c00234c301c8c002224301c8800059c2005100028700006100016a0300358000d1820033400030800170830185c0 38 25)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a122p : ckA 11 545 3 7 1 true 42 0x983197318731a740a7306730a741a840a73107330841074097300840683158315841873068302841843128390732a831573027405740743097406740984068408740684197418741583058402840843018350831 (.X 42 0x137800137000234c0013840013480029482027a40028842027a000276c00268000258000008000246000234c00208800138400207c001378001874001370001a6c201a5400165400195400185c001650001550001348001138001038000f38000d24000c24000b24000a240008180007180005080004080003080001003 2 3 10 (.L 16 0x2580002680002088001d94201874000d98200d24000b88200b2400185c000a2400055c2005080004282004080003080 32 37) (.L 27 0x207c00258000268000167c301654001d94201874000d98200d24001954002460000c24000864300818001190201138000f30200f3800071800103800231c30234c001e402013780013700003703003080 31 32)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_2 :
    ckA 7 2 3 5 0 false 18 0x64106400634654005410532654126416431053365306531254154316430264016382630 (.X 25 0xb30000c18000c40000240300308000e0c000b30000844000c40000c3c000838000e0c000834000c18000b24000a2400062400030800081c00031c0006100005100003000002000001002 4 5 9 (.L 10 0xb30000c18000b24000624000a240011282008440008340005343005100 12 11) (.L 5 0xb30000c18000b100006100005100 12 11)) = true ∧
    ckA 7 2 3 5 0 true 18 0x64065302640063554302540643065400532054065416531643126410533064116392631 (.X 27 0x340000328000308000408300510000714000944000920000724000918000340000d4000094400102c000f2c000338000d30000328000b280009200007140006140000140000100005100003080001002 12 13 10 (.L 10 0x34000032800102c000b28000f2c00113c200944000920000c20300d300 16 3) (.L 5 0x340000328000d40000d28000d300 16 3)) = true ∧
    ckA 8 2 3 5 0 false 24 0x754076402541543105410634754105330641763075300640053275316531654126416431654065302640643016382630 (.X 29 0x104c00103c00055c00174000055800105800155000095000103800104c00103400122c000844000b4400103c000e10000d10000b30000928000b280009180008180007180005080003080004080003000002000001002 6 7 10 (.L 18 0xb30000b28000b4400033030030800092800084400050800095000142000055c00155000174000135420104c00103c00073c3007180 12 11) (.L 15 0x174000105800055c000558000508000308000c0c200b30000b28000b440009280008440009180008180007180 16 23)) = true ∧
    ckA 8 2 3 5 0 true 24 0x54025405430264065306430063575307540064105320640753176316531754165416431264165400533764016392631 (.X 28 0xd30000834001734000b34000a3400043c00155800154c00104c00044800144800134800110c00100c000f0c000e0c000d30000b24000a2400062400061400081c00061c0006000005000004080003080001002 18 20 9 (.L 9 0xf0c00030800100c00043c00040800104c0004480013480014480 3 15) (.L 18 0xe0c000f0c00100c00053830061400043c00104c00061c00151000154c00081c001558000834001758201734000d300014303014480 3 14)) = true ∧
    ckA 9 130 3 5 0 false 30 0x753026417640853185410640643175416541864085300641854005410533753175406531053206348630763054312541653065402640643016382630 (.X 34 0x123c00113c00103c00143c00133c001d4c200574000c5c001c5c00030000046c001a2c00192c000b6000175400165400143c00133c00123c00113c00093c00103c000c38000434000c1c000b280008242005200007180005080004080003080000080001002 6 7 10 (.L 19 0x143c00113c001b5020046c000d4420043400040800030800180c200b60001a2c00192c000e68200c38001664201654000c1c00151c0007180 15 20) (.L 21 0xb60001a2c00192c000360300308000e68200c38001664201654000408000c5c00175400046c001c5c00146c30143c00127020123c00103c0006403007180 24 11)) = true ∧
    ckA 9 130 3 5 0 true 30 0x64105408540853075300635254054307540764006400532854175416541863176318531753165312641643126406530654064300533864016392631 (.X 31 0x124c001244001d0c001c4800123000036c00036800123800066400036000065800175800055400055000124c00124400103c000920000f20000d38200d28000b30200b280008280009000008000007100006100005100003080001002 4 7 9 (.L 12 0x36800036c00030800196820066400156c2005540014082005500006100005100007100 26 3) (.L 21 0x36800036c001d0c00196820066400156c200554000974300920000658000558000f2000175800103c001c5c201c4800114030124400124c00074c3007100 26 3)) = true ∧
    ckA 8 2 3 6 0 false 27 0x264006400740643006417630573027407430074156400633574076407641763126415631643106320734573127415741743117382730 (.X 41 0x191c00073000072c000760001360301348000e48001034000e3400163c000e48000f44000f34001a5c00191c00076000174000153c00163c001550001300001448001348000048000e48000f44001034000f34000e34000730000c0c00052c00072c00092c000a200009200007180005080004080003080001002 2 4 9 (.L 15 0x72c00191c00092c001a64301a5c000920001740000a2000103400162820163c000f34000f440004443004080 11 7) (.L 7 0x72c00073000052c000c0c0005080003080004080 11 7)) = true ∧
    ckA 8 2 3 6 0 true 24 0x73526406430564076405630763076410740574176315731063307415740573027417431743027400632064017392731 (.X 33 0xb4c000b44000b28000728300718000e1800030800172c00125400155800155000094c000b4c00144c000e40001244000b4400112000100c000f0c000d0c000e18000718000d30000630000b280009140008140007000006000005100003080001002 4 5 10 (.L 12 0xb44000b4c00124400144c001254001550001558000258200308000f0c00043c3005100 17 11) (.L 7 0xb4c000b4400094c0011200009140008140005100 19 11)) = true ∧
    ckA 9 2 3 6 0 false 33 0x763157312640573064307641574187300641073486418631074006400632743027408740574056408640764007417630063386307431274156312641643117382730 (.X 44 0xf2000182000083000082800192000081c00192400091c000480001d2400192400205400207c00067c00166c001e70001d44000e44001c34001100000668001b68001920000f20001820001748001648001548001448001348001140000040000830000f2c000e2c000d2c000c2c00082800091c00081c0006140004080003080001002 5 6 9 (.L 18 0xf20000830000f2c000c2c000e2c000e4400114000144020144800154800164800205400166c00207c001b6800067c0006680006140 8 15) (.L 22 0x1548001448001348002054001050301140001e4c301e70000480000e44001c34000408000e2c000d2c000308000c2c00180c2018200008300008280005283006140 18 21)) = true ∧
    ckA 9 2 3 6 0 true 30 0x564076316430264076415740274076408640074107358740063374308731064086418631074006325741573127417431863056305730763017392731 (.X 40 0xb28000e28000d28000c28001c30000f28000f70001c2000155800167400166000046c001d6c001c30001b68000964000d6400184000174000164800054400154400144400134400124400070000100c000f28000e28000d28000c28000b280009180008180007180000180005080004080003080001002 16 23 9 (.L 11 0x154400124400054400155800164800050800166000030800184000100c0017400 17 21) (.L 21 0x54400154400144400050800155800075030071800040800167400091800046c001d6c000964001b68000d64000e68200e28000d28000b2800172c3017400 17 5)) = true ∧
    ckA 10 258 3 6 0 false 35 0x96408640064197407640874007419641074096308730863076302641963106339730574027405730743064315741573156318631763176418641063207347431274117382730 (.X 42 0x224c00138000137c00137000136400176420175800134800224c00217800117800138000137c001e74001000001370001b14000568001364000730001848201858000f58001758000d54000550001348001138001038000f38000038000d28000c28000c0c000b0c000b20000a200009200007180005100003080001002 2 3 9 (.L 22 0x224c00137c002188202178001d7c201e74001178001138001038001a40200568001b1400055000066c200718000950200920000730000b20000c0c000b0c0003080 19 34) (.L 29 0xc28028730100c28030d28100d30000730000728000718001b18301b14000568000550001068301038000950200920001138000a20001178000d28002178000d5400228430224c0020542013800013700002703003080 10 12)) = true ∧
    ckA 10 258 3 6 0 true 36 0x864057318731574186417641863097409630073576309731963196415630264006409640643056407431274187400633074176407631863127405730574074300632074017392731 (.X 43 0x160c00034c00030800180c00170c00216020098400085c200920000a8c00098800156400203c00223c000984002078001f78001974000f38001c30001b30001a3000191800180c00170c00160c00154400144400034c000c48000a40001140000f00000e00000a34000c2c000a140009200007100006100005100003080001002 4 7 9 (.L 14 0x1b30000c48001c30001d6c201974002348200a8c000d70200a34001918000a140006100005100007100 12 27) (.L 24 0xc2c001b30000c48000e2c300f38001d6c201974002348200a8c00203c001564000a40002078001544001140001f7800144400167c30160c00135020034c0003080007083007100 11 12)) = true ∧
    ckA 9 34 3 7 0 false 33 0x84007402741573174310834574027407430874168415840284068305830843007326831873167318730074108410733674087406840583128415841843118382830 (.X 43 0x107c00105c001038001080001480301444001544000720000654300718000b24000a24000724000c2400108000107c00105c001e70001d7000140000106c001a60001960001758000c4c00154400144400124c201244000044001038000f38000e34000c24000b24000a240007240007200007180005080004080003080001002 2 4 9 (.L 17 0x103800107c000e3400197c301960001d34201d70001a60001e70000868300720000b78200b24000724000a240004283004080 14 16) (.L 9 0x103800105c000f3800175800053c2005080003582003080004080 14 16)) = true ∧
    ckA 9 34 3 7 0 true 30 0x874168410841673087318730683067400733083527405730074007320840743057405841683158318740684028418431583058408430284018392831 (.X 37 0x156000152400156c00076c300718000c18001c30301d7000104400103c001560001074001d7000156c00186800106400192c00185c00162400152400155000133800123800104400103c000e34000c18000a2c200a1800071800092000070000060000050c00040c0003080001002 2 3 9 (.L 14 0x1560001524001868001624001268201238000d58200e3400133800114c20104400103c00023c3003080 24 21) (.L 9 0x156000152400185c00092000055c20050c00042020040c0003080 24 21)) = true ∧
    ckA 10 34 3 7 0 false 39 0x583057406731683187315840973057317430274008416830843028407431274108349731084097418741684107320740873098300733074167409840974087406840583128415841843118382830 (.X 46 0xc24000c70000c20000c2c002030000c34002038000e34000e6c001a6400266c201a98002030001e94002488001588002388001a84000c24002038001f60001e74000c70000e6c001a0000190000185c00124c00164000154000144000134000124400103c000c20000c34000e34000c2c000a1c00091c00081c0007180005080004080003080001002 2 4 9 (.L 25 0x103c001440001540001d3c301e74001950301a64001588001e94001a84002488000a94300a1c000684300718001f90201f6000081c00185c000c20000b5c200c2c000c700004703004080 15 16) (.L 21 0xc24000c2000091c00081c000718002118201a84001a6400146420144000154000134000158800124c00238800124400058c2005080003442003080004080 9 12)) = true ∧
    ckA 10 34 3 7 0 true 36 0x84157402740683097306730873058305840974068409840084007408740674058416841583107328741974174305730073308352841843184302840973198316831873118392831 (.X 43 0x1740001640001038000540000508000440000408000308000b8c000b7c000b68000d88000d84002074001f74001e74000b60001c1c001b1c001a5400195400185400054000044000174000164000092000155000084c00123c00110c200844001038000f38000d30000b280009000008000007180005080004080003080001002 6 7 10 (.L 24 0xb68000b7c000b8c001a54001f7400098c300920001550001e7400084c002250200d88000c78200d3000124c30123c000d84000f3800168420164000103800174000065c3007180 26 11) (.L 13 0xb7c000b68000b60001f74001a54001854002074001954001c80201c1c001b64201b1c0007180 31 11)) = true ∧
    ckA 11 546 3 7 0 false 45 0x57315841684108400740a74187419741a73168400841a7400741a8400733274057407430a8309830a730973087309731583107320834674067319740584074312741683058302840843087409840873168318431284118382830 (.X 42 0x2178002078001f78002c34002b0c002a9800294c00284c00274c00269400139000078c002278001878002178001a78002078001f78001d6c001c6c001968201958001760201758000b5800151400035000134800074400054000073c000920000e20000d30000a2c2008280009000008000007180005100003080001002 2 3 9 (.L 25 0x2178001f78000f8420073c00067c20071800078c000e8c200e2000092000292420294c00274c00139000259c202694001590201514002a98000510002ba8202b0c0014102003500003080 30 33) (.L 27 0x294c00284c0013900009a4300920001da0301d6c001590201514000e20001c6c00054000233830078c001170300744002c40202c3400073c000d3000213c3021780020302020780022780002883003080 19 41)) = true ∧
    ckA 11 546 3 7 0 true 42 0x8409730673068308730a731973197406740984087406840a83108350841a74068412740574087319831a840a7410733a73074305730683158315841583058400732074084302840843128418741974118392831 (.X 42 0x9a400094c0009200009740015742016540009900009a400289400279400269400239020235800163800227c00217c00207c001f78000974001c48001b48001a4800190c00106000105c00165400125000094c00124400103c000d38200d14000c14000b1c000a1c0009200007180005000005100000100003080001002 6 7 10 (.L 27 0x1b48001a4800124400046c30051000226820227c002844202894000c1400217c00279400193030190c00178420105c000f9c20103c00030800106000130830094c0008602009200009a40006a43007180 18 27) (.L 16 0x1244001a4800125000284420289400226820227c00205020207c002694001f78000b98200b1c000a78200a1c0007180 17 18)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a200m : ckA 7 2 3 5 0 false 18 0x64106400634654005410532654126416431053365306531254154316430264016382630 (.X 25 0xb30000c18000c40000240300308000e0c000b30000844000c40000c3c000838000e0c000834000c18000b24000a2400062400030800081c00031c0006100005100003000002000001002 4 5 9 (.L 10 0xb30000c18000b24000624000a240011282008440008340005343005100 12 11) (.L 5 0xb30000c18000b100006100005100 12 11)) = true := g_2.1
lemma c_a200p : ckA 7 2 3 5 0 true 18 0x64065302640063554302540643065400532054065416531643126410533064116392631 (.X 27 0x340000328000308000408300510000714000944000920000724000918000340000d4000094400102c000f2c000338000d30000328000b280009200007140006140000140000100005100003080001002 12 13 10 (.L 10 0x34000032800102c000b28000f2c00113c200944000920000c20300d300 16 3) (.L 5 0x340000328000d40000d28000d300 16 3)) = true := g_2.2.1
lemma c_a201m : ckA 8 2 3 5 0 false 24 0x754076402541543105410634754105330641763075300640053275316531654126416431654065302640643016382630 (.X 29 0x104c00103c00055c00174000055800105800155000095000103800104c00103400122c000844000b4400103c000e10000d10000b30000928000b280009180008180007180005080003080004080003000002000001002 6 7 10 (.L 18 0xb30000b28000b4400033030030800092800084400050800095000142000055c00155000174000135420104c00103c00073c3007180 12 11) (.L 15 0x174000105800055c000558000508000308000c0c200b30000b28000b440009280008440009180008180007180 16 23)) = true := g_2.2.2.1
lemma c_a201p : ckA 8 2 3 5 0 true 24 0x54025405430264065306430063575307540064105320640753176316531754165416431264165400533764016392631 (.X 28 0xd30000834001734000b34000a3400043c00155800154c00104c00044800144800134800110c00100c000f0c000e0c000d30000b24000a2400062400061400081c00061c0006000005000004080003080001002 18 20 9 (.L 9 0xf0c00030800100c00043c00040800104c0004480013480014480 3 15) (.L 18 0xe0c000f0c00100c00053830061400043c00104c00061c00151000154c00081c001558000834001758201734000d300014303014480 3 14)) = true := g_2.2.2.2.1
lemma c_a202m : ckA 9 130 3 5 0 false 30 0x753026417640853185410640643175416541864085300641854005410533753175406531053206348630763054312541653065402640643016382630 (.X 34 0x123c00113c00103c00143c00133c001d4c200574000c5c001c5c00030000046c001a2c00192c000b6000175400165400143c00133c00123c00113c00093c00103c000c38000434000c1c000b280008242005200007180005080004080003080000080001002 6 7 10 (.L 19 0x143c00113c001b5020046c000d4420043400040800030800180c200b60001a2c00192c000e68200c38001664201654000c1c00151c0007180 15 20) (.L 21 0xb60001a2c00192c000360300308000e68200c38001664201654000408000c5c00175400046c001c5c00146c30143c00127020123c00103c0006403007180 24 11)) = true := g_2.2.2.2.2.1
lemma c_a202p : ckA 9 130 3 5 0 true 30 0x64105408540853075300635254054307540764006400532854175416541863176318531753165312641643126406530654064300533864016392631 (.X 31 0x124c001244001d0c001c4800123000036c00036800123800066400036000065800175800055400055000124c00124400103c000920000f20000d38200d28000b30200b280008280009000008000007100006100005100003080001002 4 7 9 (.L 12 0x36800036c00030800196820066400156c2005540014082005500006100005100007100 26 3) (.L 21 0x36800036c001d0c00196820066400156c200554000974300920000658000558000f2000175800103c001c5c201c4800114030124400124c00074c3007100 26 3)) = true := g_2.2.2.2.2.2.1
lemma c_a210m : ckA 8 2 3 6 0 false 27 0x264006400740643006417630573027407430074156400633574076407641763126415631643106320734573127415741743117382730 (.X 41 0x191c00073000072c000760001360301348000e48001034000e3400163c000e48000f44000f34001a5c00191c00076000174000153c00163c001550001300001448001348000048000e48000f44001034000f34000e34000730000c0c00052c00072c00092c000a200009200007180005080004080003080001002 2 4 9 (.L 15 0x72c00191c00092c001a64301a5c000920001740000a2000103400162820163c000f34000f440004443004080 11 7) (.L 7 0x72c00073000052c000c0c0005080003080004080 11 7)) = true := g_2.2.2.2.2.2.2.1
lemma c_a210p : ckA 8 2 3 6 0 true 24 0x73526406430564076405630763076410740574176315731063307415740573027417431743027400632064017392731 (.X 33 0xb4c000b44000b28000728300718000e1800030800172c00125400155800155000094c000b4c00144c000e40001244000b4400112000100c000f0c000d0c000e18000718000d30000630000b280009140008140007000006000005100003080001002 4 5 10 (.L 12 0xb44000b4c00124400144c001254001550001558000258200308000f0c00043c3005100 17 11) (.L 7 0xb4c000b4400094c0011200009140008140005100 19 11)) = true := g_2.2.2.2.2.2.2.2.1
lemma c_a211m : ckA 9 2 3 6 0 false 33 0x763157312640573064307641574187300641073486418631074006400632743027408740574056408640764007417630063386307431274156312641643117382730 (.X 44 0xf2000182000083000082800192000081c00192400091c000480001d2400192400205400207c00067c00166c001e70001d44000e44001c34001100000668001b68001920000f20001820001748001648001548001448001348001140000040000830000f2c000e2c000d2c000c2c00082800091c00081c0006140004080003080001002 5 6 9 (.L 18 0xf20000830000f2c000c2c000e2c000e4400114000144020144800154800164800205400166c00207c001b6800067c0006680006140 8 15) (.L 22 0x1548001448001348002054001050301140001e4c301e70000480000e44001c34000408000e2c000d2c000308000c2c00180c2018200008300008280005283006140 18 21)) = true := g_2.2.2.2.2.2.2.2.2.1
lemma c_a211p : ckA 9 2 3 6 0 true 30 0x564076316430264076415740274076408640074107358740063374308731064086418631074006325741573127417431863056305730763017392731 (.X 40 0xb28000e28000d28000c28001c30000f28000f70001c2000155800167400166000046c001d6c001c30001b68000964000d6400184000174000164800054400154400144400134400124400070000100c000f28000e28000d28000c28000b280009180008180007180000180005080004080003080001002 16 23 9 (.L 11 0x154400124400054400155800164800050800166000030800184000100c0017400 17 21) (.L 21 0x54400154400144400050800155800075030071800040800167400091800046c001d6c000964001b68000d64000e68200e28000d28000b2800172c3017400 17 5)) = true := g_2.2.2.2.2.2.2.2.2.2.1
lemma c_a212m : ckA 10 258 3 6 0 false 35 0x96408640064197407640874007419641074096308730863076302641963106339730574027405730743064315741573156318631763176418641063207347431274117382730 (.X 42 0x224c00138000137c00137000136400176420175800134800224c00217800117800138000137c001e74001000001370001b14000568001364000730001848201858000f58001758000d54000550001348001138001038000f38000038000d28000c28000c0c000b0c000b20000a200009200007180005100003080001002 2 3 9 (.L 22 0x224c00137c002188202178001d7c201e74001178001138001038001a40200568001b1400055000066c200718000950200920000730000b20000c0c000b0c0003080 19 34) (.L 29 0xc28028730100c28030d28100d30000730000728000718001b18301b14000568000550001068301038000950200920001138000a20001178000d28002178000d5400228430224c0020542013800013700002703003080 10 12)) = true := g_2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a212p : ckA 10 258 3 6 0 true 36 0x864057318731574186417641863097409630073576309731963196415630264006409640643056407431274187400633074176407631863127405730574074300632074017392731 (.X 43 0x160c00034c00030800180c00170c00216020098400085c200920000a8c00098800156400203c00223c000984002078001f78001974000f38001c30001b30001a3000191800180c00170c00160c00154400144400034c000c48000a40001140000f00000e00000a34000c2c000a140009200007100006100005100003080001002 4 7 9 (.L 14 0x1b30000c48001c30001d6c201974002348200a8c000d70200a34001918000a140006100005100007100 12 27) (.L 24 0xc2c001b30000c48000e2c300f38001d6c201974002348200a8c00203c001564000a40002078001544001140001f7800144400167c30160c00135020034c0003080007083007100 11 12)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a220m : ckA 9 34 3 7 0 false 33 0x84007402741573174310834574027407430874168415840284068305830843007326831873167318730074108410733674087406840583128415841843118382830 (.X 43 0x107c00105c001038001080001480301444001544000720000654300718000b24000a24000724000c2400108000107c00105c001e70001d7000140000106c001a60001960001758000c4c00154400144400124c201244000044001038000f38000e34000c24000b24000a240007240007200007180005080004080003080001002 2 4 9 (.L 17 0x103800107c000e3400197c301960001d34201d70001a60001e70000868300720000b78200b24000724000a240004283004080 14 16) (.L 9 0x103800105c000f3800175800053c2005080003582003080004080 14 16)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a220p : ckA 9 34 3 7 0 true 30 0x874168410841673087318730683067400733083527405730074007320840743057405841683158318740684028418431583058408430284018392831 (.X 37 0x156000152400156c00076c300718000c18001c30301d7000104400103c001560001074001d7000156c00186800106400192c00185c00162400152400155000133800123800104400103c000e34000c18000a2c200a1800071800092000070000060000050c00040c0003080001002 2 3 9 (.L 14 0x1560001524001868001624001268201238000d58200e3400133800114c20104400103c00023c3003080 24 21) (.L 9 0x156000152400185c00092000055c20050c00042020040c0003080 24 21)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a221m : ckA 10 34 3 7 0 false 39 0x583057406731683187315840973057317430274008416830843028407431274108349731084097418741684107320740873098300733074167409840974087406840583128415841843118382830 (.X 46 0xc24000c70000c20000c2c002030000c34002038000e34000e6c001a6400266c201a98002030001e94002488001588002388001a84000c24002038001f60001e74000c70000e6c001a0000190000185c00124c00164000154000144000134000124400103c000c20000c34000e34000c2c000a1c00091c00081c0007180005080004080003080001002 2 4 9 (.L 25 0x103c001440001540001d3c301e74001950301a64001588001e94001a84002488000a94300a1c000684300718001f90201f6000081c00185c000c20000b5c200c2c000c700004703004080 15 16) (.L 21 0xc24000c2000091c00081c000718002118201a84001a6400146420144000154000134000158800124c00238800124400058c2005080003442003080004080 9 12)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a221p : ckA 10 34 3 7 0 true 36 0x84157402740683097306730873058305840974068409840084007408740674058416841583107328741974174305730073308352841843184302840973198316831873118392831 (.X 43 0x1740001640001038000540000508000440000408000308000b8c000b7c000b68000d88000d84002074001f74001e74000b60001c1c001b1c001a5400195400185400054000044000174000164000092000155000084c00123c00110c200844001038000f38000d30000b280009000008000007180005080004080003080001002 6 7 10 (.L 24 0xb68000b7c000b8c001a54001f7400098c300920001550001e7400084c002250200d88000c78200d3000124c30123c000d84000f3800168420164000103800174000065c3007180 26 11) (.L 13 0xb7c000b68000b60001f74001a54001854002074001954001c80201c1c001b64201b1c0007180 31 11)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a222m : ckA 11 546 3 7 0 false 45 0x57315841684108400740a74187419741a73168400841a7400741a8400733274057407430a8309830a730973087309731583107320834674067319740584074312741683058302840843087409840873168318431284118382830 (.X 42 0x2178002078001f78002c34002b0c002a9800294c00284c00274c00269400139000078c002278001878002178001a78002078001f78001d6c001c6c001968201958001760201758000b5800151400035000134800074400054000073c000920000e20000d30000a2c2008280009000008000007180005100003080001002 2 3 9 (.L 25 0x2178001f78000f8420073c00067c20071800078c000e8c200e2000092000292420294c00274c00139000259c202694001590201514002a98000510002ba8202b0c0014102003500003080 30 33) (.L 27 0x294c00284c0013900009a4300920001da0301d6c001590201514000e20001c6c00054000233830078c001170300744002c40202c3400073c000d3000213c3021780020302020780022780002883003080 19 41)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a222p : ckA 11 546 3 7 0 true 42 0x8409730673068308730a731973197406740984087406840a83108350841a74068412740574087319831a840a7410733a73074305730683158315841583058400732074084302840843128418741974118392831 (.X 42 0x9a400094c0009200009740015742016540009900009a400289400279400269400239020235800163800227c00217c00207c001f78000974001c48001b48001a4800190c00106000105c00165400125000094c00124400103c000d38200d14000c14000b1c000a1c0009200007180005000005100000100003080001002 6 7 10 (.L 27 0x1b48001a4800124400046c30051000226820227c002844202894000c1400217c00279400193030190c00178420105c000f9c20103c00030800106000130830094c0008602009200009a40006a43007180 18 27) (.L 16 0x1244001a4800125000284420289400226820227c00205020207c002694001f78000b98200b1c000a78200a1c0007180 17 18)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_3 :
    ckA 8 5 4 6 1 false 19 0x750064276517541375106510751064376403750765075407641365165411744074027483740 (.X 29 0x114000111800114800094830091c00081c000d2c000b30000b2000114000114800110800111800103c00063c000f38000a2c000d2c000b30000b20000900000a1c00091c00081c00001c0006100005100003083001002 4 5 13 (.L 10 0x114000111800103c00063c000f38000c38200b30000d2c0005343005100 16 17) (.L 5 0x11400011180010100006100005100 16 17)) = true ∧
    ckA 8 5 4 6 1 true 19 0x3650654076400650075006423750765176410751375175417540064376501745074127493741 (.X 26 0x101400051000052400082430081c000b1c001018001244001044000214001014000b34000f34000d38000d28000630000b1c000a1c00081c0005240008000007000006100005100003083001002 12 6 12 (.L 10 0x1014000510001044001110001244000f48200f34000d38000c383006300 5 16) (.L 5 0x10140005100010180006100006300 5 16)) = true ∧
    ckA 9 5 4 6 1 false 25 0x3651864087400751875086518650375176510643065165417541864176417640375076507540064207501744074027483740 (.X 34 0xf54000f48000f3800143c00173c000f58000d6000095c00134000143c00173c000958000f58000f5400141c001314000f48000748000800001130001030000f3800050800052c000d28000c28000b280009180008180007180000180005100003083001002 14 15 23 (.L 17 0x143c000f4800141c00074800071800081800042020051000131400052c001340000b28000d40000d28000d60000e60200f380 15 20) (.L 16 0x51000131400052c000810300818001340000b28000718001030000c2800141c00113000143c001544200f54000f380 4 5)) = true ∧
    ckA 9 5 4 6 1 true 25 0x8641874186510750765076406540365075403750075186408650875006437641765137517541064206502749374117450741 (.X 32 0x55800055400081800051000056000096000055c00095c00143000055800085800055400144000142c000d4c00104c00124c00124400103c00021c000028000e28000d28000c28000b280009180002180008180007180005100003082001003 15 16 13 (.L 18 0xe28000c28000d28000738300718001430000d4c00081800144800124c000858001244000558000444200510000554000f5430103c0 10 14) (.L 9 0xc28000b28000d2800143000142c000d4c00144000104c00103c0 10 12)) = true ∧
    ckA 10 261 4 6 1 false 31 0x8650864176410750765087507541375196410651654136519650064296519640864097408740764097500643075137507540765186511744074027483740 (.X 34 0x1524000948000928000920000718001814000668001e68001470001d70001870001b44000244001a6400185c001158000f24001524000d2400144c000948001140000e3c200e2c000c34200c2c00062c0009280009200007000006000005100003083001002 4 5 24 (.L 9 0x152400092000135430144c00172030185c0014140018140005100 9 21) (.X 3 0x11400004402005100 28 29 25 (.L 13 0x948000928001e48201e68001928201a64000668000718001b1c201b44001158001d58201d700 18 9) (.L 9 0x152400092000135430144c00172030185c001470001870001d700 9 21))) = true ∧
    ckA 10 261 4 6 1 true 31 0x8641865096410750965106500642075196509750974187410643964065403650765087507640864086517641765175403750375175411745074127493741 (.X 34 0x1b60001a60001960001c60001e70201e24001030000730000738000e74001c60001b60001a6000196000146000174800164800024800154800135020094c00124400103c000e34000c2c0008280005100009100008100007180005000004000003083001002 6 7 12 (.L 21 0x174800124400164800055c300510000b44200c2c001d58200e7400081000103000103800082800103c001a28301a6000193c201960001b6000066c3007180 18 23) (.L 12 0x1244001648001548000b44200c2c001d58200e74000d54200e340007300007380007180 17 18)) = true ∧
    ckA 9 5 4 7 1 false 28 0x751684168518751075008518540385068506750875037518741754167417540375085413851074208506840074387401844084028483840 (.X 43 0xf2000182000172000081c00141c301550001354001344001244001b14000558000544000510000610000f68001864001b14001a28001928000c48000220000f20001820001720000558000654001354000054000050001550001344000544001244000e40000f34000e34000c2c000a2400081c0006100005100003083001002 9 10 12 (.L 7 0xf20001820000f68001864001a28001928000a240 8 15) (.L 15 0xf20001720000f34000b5c300c2c000e34000c48000e40001244001b40201b14000544000558000958300a240 8 15)) = true ∧
    ckA 9 5 4 7 1 true 25 0x850874107500851874068408540385067406841675007436850875038518541074268518751754037502849384118450841 (.X 38 0x1434000d2c001534000a54300a2400072400071800162000081800182000172000173c00144000182000172000162000003400153400143400123000124c00144c001244000e14001014000a24000f24000724000e2c000d2c000c2c000a080009080008180007180005100003082001003 4 5 13 (.L 12 0xd2c001434000c2c00144c00123000124c0012440018442018200016200004583005100 11 13) (.L 7 0xd2c001434000e2c001440000e140010140005100 11 13)) = true ∧
    ckA 10 5 4 7 1 false 34 0x8751085197500751985067416851875038519741975107500850974067503750754007439840754137518740685068408741854168413850854007421844084028483840 (.X 37 0x1824001b84001784001f68002040001f40001e40001a74001074001a4c000970000e70001b20001a2c000864001810001710001610001510001050000c5000134400124400103c000c3c000e34000c28000b14000614000a1400091c00081c0006000005000004080003083001002 25 8 13 (.L 18 0x1f40001074001f68001a74001a2c000b14000614001518201510001710001810001784001824001b8400091c001b2000081c0008640 16 31) (.L 22 0x1610001510001810001258301244000654300614001824001344000b14000970001a4c001a2c000e70001f68000e34001f40001e34201e400020400019803008640 4 22)) = true ∧
    ckA 10 5 4 7 1 true 31 0x3750754008509741975167503850874198418750685067403851684198509750974008510743854087406840875185416851074207502849384118450841 (.X 41 0x510001c14000568000558001758000718001374001208001d78001d64001b14001c14001b5c00115c000868000568001054000f54001954000b60000558001758000b50001550001328000e2800121c00111c00021c001030000f30000e30000030000d30000b24000a240008180007180005100003082001003 24 11 12 (.L 21 0xd30000e30000f3000123430121c000e28000f54000718001328001954000818001374001d64000868001d78000568000478200510001c14001870300b600 12 13) (.L 11 0x1030000f30000e30001054000f54000e28001550000a24000b50000b24000b600 12 16)) = true ∧
    ckA 11 517 4 7 1 false 40 0x75175403750a85067509850685198403751a750a840875197518750975008519740974168418740754187416741685038506840854085413851a751a7410850075007420743a7402848384018440840 (.X 45 0x56000059c00059000057800057400051000239800059c002694000590000c84002368001068002268002170002074202050001f4c000c54000578000574001c6c001a6400056000171020145c001648001548001438001344001244000f08001034000f34000e34000234000c2c000a180009180000180008180007180005100003082001003 11 12 13 (.L 22 0x590000578002290202268001978201a64001068001034000f3400083c200818000a18000918001b28201c6c001624201648002170001548000c84000c54000c2c0 36 5) (.L 24 0x91800071800081800162420164800251c302694000f20300f34001244002398001034001344002368001068001f4c001a6400277c20059c001e64300578000560000b60300c2c0 6 9)) = true ∧
    ckA 11 517 4 7 1 true 37 0x38500851a85007503750a74067409850685097518751754067500743a7500850a751a84198419741874138516851684185410742a7419740875097508540874068401845084128493841 (.X 42 0x212c000b54000b50000b28001128201140002418001c1800170800178c00178800212c001e64002064000b4c00177c001e14001d20001c20000f00001b68000e68001960000860001758000b54000b5000124c201240000d40001140000f30000e30000d30000030000b2800052400081c0006100005100003083001002 6 36 13 (.L 14 0x178800175800177c001d88201d2000075820081c00097c200524001c20000510001c180006100024180 34 23) (.L 24 0x177c00175800178c00097c20052400075820081c000f8c300f30001e14000860000e30001e64001960000e68002064001b6800218020212c00146c300b50000b540024543024180 31 23)) = true ∧
    ckA 10 69 4 8 1 false 34 0x7841095068413851854179519851095198417941385085406850085169510842085069419541395198400843785069507940694039509540985079501944094029483940 (.X 41 0x194800126c001244002048000780300718000a18000b14000428300510000c14002164001948002048001f74001e7400126c001c6c001208000c6800196000165c001654000c50000c34000f4c000700001244000f40000f38000d24000c14000b14000a180008242008180007180000180005100003083001002 26 12 10 (.L 11 0x126c001948001c6c001960001370200f4c001060200f40000f38001a38200c680 27 18) (.L 15 0x194800124400216400174430165c001f84201f74001654001e74000b54300b14001478200c50000c14000c680 18 25)) = true ∧
    ckA 10 69 4 8 1 true 31 0x3950794079510950985169516941695095406940784068406850984009517950084395413951085098507850854038500842794198412949394119450941 (.X 41 0x1138000e28001038000c40300d30001934001c64301c68001b18001a1800062c000610000510001678001d44001c68001b18001a1800193400181420183400165c00165400115000084c000848000d08001138001038000038000f28000e28000d3000023000062c000a2400081c0006100005100003082001003 7 8 12 (.L 14 0xe28001138000f28001d4400173c20165c001574201654001678001b78201b1800062c00072c30081c0 10 14) (.L 9 0x1138000e28001150000a2400135020084c00122420084800081c0 14 17)) = true ∧
    ckA 11 69 4 8 1 false 40 0x385109517841a850a8410950085138506850854008507951a8519851a95085416841795008426940695039509540a9400843a84098417941395169416951954198407940985078502948394019440940 (.X 47 0x243c00263c000f84000f64000f38000738000f4000101c00071800189c00243c00263c002534001b54002414000d8c00158c000f40001588000f84002078001f78001574001c68001b68000f6400056400185c00055800150000024800141820144400134400024400124400101c000f38000738000d30000b20000a200009200007180005100003082001003 8 11 12 (.L 25 0x158800157400158c001288301244002074302078000d8c001344001f7800253400164c30055800047c30051000179420185c00241400189c00243c00219c200f8400263c000b98300b200 34 21) (.L 21 0x243c000f6400241400056400055800135820134400124400224820158800158c001b54000d8c001b68000d30001c68000a30200a20000970200920000b200 15 36)) = true ∧
    ckA 11 69 4 8 1 true 37 0x951385068407940a840a8507850a8410950a9410842085098417951a85198510843a9509840784098507950695069403950954085406850794169413951695195411945094129493941 (.X 41 0x1c68001a64001668001d68001b6800140800149000232800222800128400147c00187400148000128000186c001f40001078001668001d68001c68001b68001a6400182000175400165400060000144c00104c00124400103c000e2c000d2c000c2c000a240007202007100006100005100000100003083001002 11 12 12 (.L 13 0x147c00144c001480001f4000104c00128000103c001284000e3c200e2c000d84200d2c000c2c0 31 20) (.L 24 0x149000148000147c000690300610001280001f40000510001244001078001714301754002244202228000978200a2400165400232800166800198c201a64001c68000c70300c2c0 36 20)) = true ∧
    ckA 12 1093 4 8 1 false 43 0x951b8510851b8417951a851785198517941a8417841984169513951694195416851385168418541b9500950b85008420843b840a9507950a8509850b940a940a8409840695039507940694095402948394019440940 (.X 44 0x12a80012a0001258001250001244000a44200a240012a80013a40012a000139c00268c00258c00248c00227c00217c00207c001e6c001d6c001c6c001a5c00195c00185c001258001354001250001230000708001300001244001034000f34000e34000b30200b24000624000a240008100007100005182005100002100003082001003 23 25 13 (.L 27 0x13a400139c0013540025a420258c00219c20217c00075430071000268c00227c000810001e98201e6c001c88201c6c000f20300f34001d6c001034002a742012a80016403012580012a00019a030195c0 41 19) (.L 25 0x1258001250001058201034000e50200e34000f3400083c20081000071000151c2013540013a400139c0025a420258c00219c20217c00248c00207c001a90201a5c00188020185c00195c0 22 18)) = true ∧
    ckA 12 1093 4 8 1 true 43 0x69406950b950b8500951b85108506850385009500843b840b941a941a8419841a84079407840984079416941395169519541a9507950a85078509850854068400842b8417951a8519851954039502949394119450941 (.X 43 0x2528002428000a84001348000a240005a80005a4002880002780002098002528002428001e28000250002330002230002000000a8400207c001d78201d6c001c24201c6c001b58001a5c00195c00185c001558201548000248001448001348001134001034000f34000e34000c2c000a240008180007180005100003082001003 4 5 13 (.L 27 0x209800278000207c001498301448000f9c200f34001a7c201a5c001348000e3400185c00084c300818002338202330000b60200c2c00071800223000251c302528002488202428000a840004843005100 38 32) (.L 16 0x207c002880002780001a7c201a5c0011a0201134000f9c200f3400195c001034002a642005a80029402005a40005100 31 32)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a300m : ckA 8 5 4 6 1 false 19 0x750064276517541375106510751064376403750765075407641365165411744074027483740 (.X 29 0x114000111800114800094830091c00081c000d2c000b30000b2000114000114800110800111800103c00063c000f38000a2c000d2c000b30000b20000900000a1c00091c00081c00001c0006100005100003083001002 4 5 13 (.L 10 0x114000111800103c00063c000f38000c38200b30000d2c0005343005100 16 17) (.L 5 0x11400011180010100006100005100 16 17)) = true := g_3.1
lemma c_a300p : ckA 8 5 4 6 1 true 19 0x3650654076400650075006423750765176410751375175417540064376501745074127493741 (.X 26 0x101400051000052400082430081c000b1c001018001244001044000214001014000b34000f34000d38000d28000630000b1c000a1c00081c0005240008000007000006100005100003083001002 12 6 12 (.L 10 0x1014000510001044001110001244000f48200f34000d38000c383006300 5 16) (.L 5 0x10140005100010180006100006300 5 16)) = true := g_3.2.1
lemma c_a301m : ckA 9 5 4 6 1 false 25 0x3651864087400751875086518650375176510643065165417541864176417640375076507540064207501744074027483740 (.X 34 0xf54000f48000f3800143c00173c000f58000d6000095c00134000143c00173c000958000f58000f5400141c001314000f48000748000800001130001030000f3800050800052c000d28000c28000b280009180008180007180000180005100003083001002 14 15 23 (.L 17 0x143c000f4800141c00074800071800081800042020051000131400052c001340000b28000d40000d28000d60000e60200f380 15 20) (.L 16 0x51000131400052c000810300818001340000b28000718001030000c2800141c00113000143c001544200f54000f380 4 5)) = true := g_3.2.2.1
lemma c_a301p : ckA 9 5 4 6 1 true 25 0x8641874186510750765076406540365075403750075186408650875006437641765137517541064206502749374117450741 (.X 32 0x55800055400081800051000056000096000055c00095c00143000055800085800055400144000142c000d4c00104c00124c00124400103c00021c000028000e28000d28000c28000b280009180002180008180007180005100003082001003 15 16 13 (.L 18 0xe28000c28000d28000738300718001430000d4c00081800144800124c000858001244000558000444200510000554000f5430103c0 10 14) (.L 9 0xc28000b28000d2800143000142c000d4c00144000104c00103c0 10 12)) = true := g_3.2.2.2.1
lemma c_a302m : ckA 10 261 4 6 1 false 31 0x8650864176410750765087507541375196410651654136519650064296519640864097408740764097500643075137507540765186511744074027483740 (.X 34 0x1524000948000928000920000718001814000668001e68001470001d70001870001b44000244001a6400185c001158000f24001524000d2400144c000948001140000e3c200e2c000c34200c2c00062c0009280009200007000006000005100003083001002 4 5 24 (.L 9 0x152400092000135430144c00172030185c0014140018140005100 9 21) (.X 3 0x11400004402005100 28 29 25 (.L 13 0x948000928001e48201e68001928201a64000668000718001b1c201b44001158001d58201d700 18 9) (.L 9 0x152400092000135430144c00172030185c001470001870001d700 9 21))) = true := g_3.2.2.2.2.1
lemma c_a302p : ckA 10 261 4 6 1 true 31 0x8641865096410750965106500642075196509750974187410643964065403650765087507640864086517641765175403750375175411745074127493741 (.X 34 0x1b60001a60001960001c60001e70201e24001030000730000738000e74001c60001b60001a6000196000146000174800164800024800154800135020094c00124400103c000e34000c2c0008280005100009100008100007180005000004000003083001002 6 7 12 (.L 21 0x174800124400164800055c300510000b44200c2c001d58200e7400081000103000103800082800103c001a28301a6000193c201960001b6000066c3007180 18 23) (.L 12 0x1244001648001548000b44200c2c001d58200e74000d54200e340007300007380007180 17 18)) = true := g_3.2.2.2.2.2.1
lemma c_a310m : ckA 9 5 4 7 1 false 28 0x751684168518751075008518540385068506750875037518741754167417540375085413851074208506840074387401844084028483840 (.X 43 0xf2000182000172000081c00141c301550001354001344001244001b14000558000544000510000610000f68001864001b14001a28001928000c48000220000f20001820001720000558000654001354000054000050001550001344000544001244000e40000f34000e34000c2c000a2400081c0006100005100003083001002 9 10 12 (.L 7 0xf20001820000f68001864001a28001928000a240 8 15) (.L 15 0xf20001720000f34000b5c300c2c000e34000c48000e40001244001b40201b14000544000558000958300a240 8 15)) = true := g_3.2.2.2.2.2.2.1
lemma c_a310p : ckA 9 5 4 7 1 true 25 0x850874107500851874068408540385067406841675007436850875038518541074268518751754037502849384118450841 (.X 38 0x1434000d2c001534000a54300a2400072400071800162000081800182000172000173c00144000182000172000162000003400153400143400123000124c00144c001244000e14001014000a24000f24000724000e2c000d2c000c2c000a080009080008180007180005100003082001003 4 5 13 (.L 12 0xd2c001434000c2c00144c00123000124c0012440018442018200016200004583005100 11 13) (.L 7 0xd2c001434000e2c001440000e140010140005100 11 13)) = true := g_3.2.2.2.2.2.2.2.1
lemma c_a311m : ckA 10 5 4 7 1 false 34 0x8751085197500751985067416851875038519741975107500850974067503750754007439840754137518740685068408741854168413850854007421844084028483840 (.X 37 0x1824001b84001784001f68002040001f40001e40001a74001074001a4c000970000e70001b20001a2c000864001810001710001610001510001050000c5000134400124400103c000c3c000e34000c28000b14000614000a1400091c00081c0006000005000004080003083001002 25 8 13 (.L 18 0x1f40001074001f68001a74001a2c000b14000614001518201510001710001810001784001824001b8400091c001b2000081c0008640 16 31) (.L 22 0x1610001510001810001258301244000654300614001824001344000b14000970001a4c001a2c000e70001f68000e34001f40001e34201e400020400019803008640 4 22)) = true := g_3.2.2.2.2.2.2.2.2.1
lemma c_a311p : ckA 10 5 4 7 1 true 31 0x3750754008509741975167503850874198418750685067403851684198509750974008510743854087406840875185416851074207502849384118450841 (.X 41 0x510001c14000568000558001758000718001374001208001d78001d64001b14001c14001b5c00115c000868000568001054000f54001954000b60000558001758000b50001550001328000e2800121c00111c00021c001030000f30000e30000030000d30000b24000a240008180007180005100003082001003 24 11 12 (.L 21 0xd30000e30000f3000123430121c000e28000f54000718001328001954000818001374001d64000868001d78000568000478200510001c14001870300b600 12 13) (.L 11 0x1030000f30000e30001054000f54000e28001550000a24000b50000b24000b600 12 16)) = true := g_3.2.2.2.2.2.2.2.2.2.1
lemma c_a312m : ckA 11 517 4 7 1 false 40 0x75175403750a85067509850685198403751a750a840875197518750975008519740974168418740754187416741685038506840854085413851a751a7410850075007420743a7402848384018440840 (.X 45 0x56000059c00059000057800057400051000239800059c002694000590000c84002368001068002268002170002074202050001f4c000c54000578000574001c6c001a6400056000171020145c001648001548001438001344001244000f08001034000f34000e34000234000c2c000a180009180000180008180007180005100003082001003 11 12 13 (.L 22 0x590000578002290202268001978201a64001068001034000f3400083c200818000a18000918001b28201c6c001624201648002170001548000c84000c54000c2c0 36 5) (.L 24 0x91800071800081800162420164800251c302694000f20300f34001244002398001034001344002368001068001f4c001a6400277c20059c001e64300578000560000b60300c2c0 6 9)) = true := g_3.2.2.2.2.2.2.2.2.2.2.1
lemma c_a312p : ckA 11 517 4 7 1 true 37 0x38500851a85007503750a74067409850685097518751754067500743a7500850a751a84198419741874138516851684185410742a7419740875097508540874068401845084128493841 (.X 42 0x212c000b54000b50000b28001128201140002418001c1800170800178c00178800212c001e64002064000b4c00177c001e14001d20001c20000f00001b68000e68001960000860001758000b54000b5000124c201240000d40001140000f30000e30000d30000030000b2800052400081c0006100005100003083001002 6 36 13 (.L 14 0x178800175800177c001d88201d2000075820081c00097c200524001c20000510001c180006100024180 34 23) (.L 24 0x177c00175800178c00097c20052400075820081c000f8c300f30001e14000860000e30001e64001960000e68002064001b6800218020212c00146c300b50000b540024543024180 31 23)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a320m : ckA 10 69 4 8 1 false 34 0x7841095068413851854179519851095198417941385085406850085169510842085069419541395198400843785069507940694039509540985079501944094029483940 (.X 41 0x194800126c001244002048000780300718000a18000b14000428300510000c14002164001948002048001f74001e7400126c001c6c001208000c6800196000165c001654000c50000c34000f4c000700001244000f40000f38000d24000c14000b14000a180008242008180007180000180005100003083001002 26 12 10 (.L 11 0x126c001948001c6c001960001370200f4c001060200f40000f38001a38200c680 27 18) (.L 15 0x194800124400216400174430165c001f84201f74001654001e74000b54300b14001478200c50000c14000c680 18 25)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a320p : ckA 10 69 4 8 1 true 31 0x3950794079510950985169516941695095406940784068406850984009517950084395413951085098507850854038500842794198412949394119450941 (.X 41 0x1138000e28001038000c40300d30001934001c64301c68001b18001a1800062c000610000510001678001d44001c68001b18001a1800193400181420183400165c00165400115000084c000848000d08001138001038000038000f28000e28000d3000023000062c000a2400081c0006100005100003082001003 7 8 12 (.L 14 0xe28001138000f28001d4400173c20165c001574201654001678001b78201b1800062c00072c30081c0 10 14) (.L 9 0x1138000e28001150000a2400135020084c00122420084800081c0 14 17)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a321m : ckA 11 69 4 8 1 false 40 0x385109517841a850a8410950085138506850854008507951a8519851a95085416841795008426940695039509540a9400843a84098417941395169416951954198407940985078502948394019440940 (.X 47 0x243c00263c000f84000f64000f38000738000f4000101c00071800189c00243c00263c002534001b54002414000d8c00158c000f40001588000f84002078001f78001574001c68001b68000f6400056400185c00055800150000024800141820144400134400024400124400101c000f38000738000d30000b20000a200009200007180005100003082001003 8 11 12 (.L 25 0x158800157400158c001288301244002074302078000d8c001344001f7800253400164c30055800047c30051000179420185c00241400189c00243c00219c200f8400263c000b98300b200 34 21) (.L 21 0x243c000f6400241400056400055800135820134400124400224820158800158c001b54000d8c001b68000d30001c68000a30200a20000970200920000b200 15 36)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a321p : ckA 11 69 4 8 1 true 37 0x951385068407940a840a8507850a8410950a9410842085098417951a85198510843a9509840784098507950695069403950954085406850794169413951695195411945094129493941 (.X 41 0x1c68001a64001668001d68001b6800140800149000232800222800128400147c00187400148000128000186c001f40001078001668001d68001c68001b68001a6400182000175400165400060000144c00104c00124400103c000e2c000d2c000c2c000a240007202007100006100005100000100003083001002 11 12 12 (.L 13 0x147c00144c001480001f4000104c00128000103c001284000e3c200e2c000d84200d2c000c2c0 31 20) (.L 24 0x149000148000147c000690300610001280001f40000510001244001078001714301754002244202228000978200a2400165400232800166800198c201a64001c68000c70300c2c0 36 20)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a322m : ckA 12 1093 4 8 1 false 43 0x951b8510851b8417951a851785198517941a8417841984169513951694195416851385168418541b9500950b85008420843b840a9507950a8509850b940a940a8409840695039507940694095402948394019440940 (.X 44 0x12a80012a0001258001250001244000a44200a240012a80013a40012a000139c00268c00258c00248c00227c00217c00207c001e6c001d6c001c6c001a5c00195c00185c001258001354001250001230000708001300001244001034000f34000e34000b30200b24000624000a240008100007100005182005100002100003082001003 23 25 13 (.L 27 0x13a400139c0013540025a420258c00219c20217c00075430071000268c00227c000810001e98201e6c001c88201c6c000f20300f34001d6c001034002a742012a80016403012580012a00019a030195c0 41 19) (.L 25 0x1258001250001058201034000e50200e34000f3400083c20081000071000151c2013540013a400139c0025a420258c00219c20217c00248c00207c001a90201a5c00188020185c00195c0 22 18)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a322p : ckA 12 1093 4 8 1 true 43 0x69406950b950b8500951b85108506850385009500843b840b941a941a8419841a84079407840984079416941395169519541a9507950a85078509850854068400842b8417951a8519851954039502949394119450941 (.X 43 0x2528002428000a84001348000a240005a80005a4002880002780002098002528002428001e28000250002330002230002000000a8400207c001d78201d6c001c24201c6c001b58001a5c00195c00185c001558201548000248001448001348001134001034000f34000e34000c2c000a240008180007180005100003082001003 4 5 13 (.L 27 0x209800278000207c001498301448000f9c200f34001a7c201a5c001348000e3400185c00084c300818002338202330000b60200c2c00071800223000251c302528002488202428000a840004843005100 38 32) (.L 16 0x207c002880002780001a7c201a5c0011a0201134000f9c200f3400195c001034002a642005a80029402005a40005100 31 32)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_4 :
    ckA 6 0 0 4 2 false 18 0x241125013501510125114101240154013401040354003508341135115411040225045100 (.X 16 0xc44000e40000c20000e20000228000f28000e34000c2c000a2400081c00071800020c00050c00040c0002000001000 3 4 12 (.L 11 0xe20000c20000e40000c2c000f40300f2800092c300a2400022800020c00040c0 8 14) (.L 13 0x20c00022800050c000a24001114200c44000b24200c2c000c20000e20000e3400043430040c0 3 2)) = true ∧
    ckA 6 0 0 4 2 true 18 0x351054103410251034003500540024100402350954010403250551015100250041002400 (.X 16 0x64000114000103c000124000e0c00090c00062c000d2c000c2c00012800091c00081c0006100005100003080001000 0 1 6 (.L 11 0x64000062c001140000c2c000e44200e0c00023020030800090c0001240001000 16 6) (.L 13 0x90c000124000e0c000128001138301140000f2830103c00064000062c000d2c0000342001000 3 9)) = true ∧
    ckA 7 0 0 4 2 false 25 0x2501241054113511040341006411341064105410410124013401350151012511650064003508540025045100540104026401 (.X 27 0xe5000105000010000182800135c001648001654000a50000850000e5000105000075000130400120400113c00103c000e3400023000022c000a2400081400071400061400010c00040c0002000001000 0 2 19 (.L 9 0xe50000a50000e34001828000c34300230000b6030022c0002000 20 14) (.L 14 0x1050000a5000103c000a2400113c00152430165400174420135c0016480013040012040001000002000 20 16)) = true ∧
    ckA 7 0 0 4 2 true 22 0x2410351065016401040225105410341041002400510025005401350925053500340054006400641051010403 (.X 25 0x112c000300000200000100000d5400143c000f08000d4400134400132400114800094800112c00102c000f38000d30000b280009200007040006100005100003100003000002000001000 4 3 19 (.L 9 0x112c000d44000b28000d300006283006100005303005100003100 11 17) (.L 12 0x112c000d4400102c000d5400144030143c000e54300f38000f080002000003000003100 11 17)) = true ∧
    ckA 8 64 0 4 2 false 30 0x641074015410341025012511351174117410510125045100750065007400640035085400241004024100240104034101541164113401350164015401 (.X 34 0xb24000a24001c28000a5800151c00141c000a48000718001b74001c28001b6800195000185000055c000a5800111c00151c000f1c00141c001348000a48001044201030000e3c200e30000d30000b24000a240008180007180005100003000002000001000 0 1 19 (.L 17 0x141c00151c001850001d54201b7400176030055c001b68000510000b68200b24001610300a58000a24001c280001702001000 7 20) (.L 9 0x71800141c0008180019500003203003000002643002000001000 6 7)) = true ∧
    ckA 8 64 0 4 2 true 26 0x34002500640065016401251074005400350024102400341054013509040374103510541064105101250574015100410075010402 (.X 29 0x30000020000132c000b2800040000010000126400180c00125c001604200d58001510200d5400035000062c00132c001244001008000f08000e20000d30000b2800082400081c0006140004000003000002000001000 7 8 19 (.L 14 0x200000300000f0800180c00193c30126400116030124400125c00135c30132c000b2800072820081c0 0 2) (.L 9 0x200000300001008000350000e40300e2000095030082400081c0 0 2)) = true ∧
    ckA 7 0 1 5 3 false 25 0x4621352052104511361462100520062065210610051265114611362136116520452005213511521165104618051362110621 (.X 31 0x1038000d38000920001238001138000f38000200001060001258001758000d5400114c000f4c00144c000708000908000408001238001138001038000f38000d38000d30000b04000a0400092000071400061400040c0002000001000 0 1 3 (.L 9 0x1038000d38001060000d30000b60200b04000a30200a040001000 14 16) (.L 14 0xd38001238000d5400125800065420061400175800071400085c3009200007080009080002000001000 14 13)) = true ∧
    ckA 7 0 1 5 3 true 22 0x4620361036200513461965116520452062100620451035103520651046100512521005200621061136156211 (.X 23 0x63000061000153c001434001334000848000f48000348000248000640001140000f38000630000d3000082c00052800052400081c0006100005100003000002000001000 4 5 4 (.L 12 0x848000f4800081c00153c00141c201434001354201334000d300006300006100005100 18 8) (.L 9 0x848000f4800082c000f38000a2c2005280009382005240005100 18 8)) = true ∧
    ckA 8 0 1 5 3 false 30 0x452075216520752036213520521005206521462135110521521145113611062006103614621062110513062146110512651175117610751046186510 (.X 35 0x1c18000948000658000920000610001b74000e18001c18000d18001c54001b6800096800090c000a64001760000948000908001758000658001550001344001244001014000a3c000e2c000d2c000c2c000a2000092000051c0006100005100003000002000001000 4 5 22 (.L 11 0x948000920001244000a20001344000a3c00104c30101400073c30051c0005100 18 9) (.L 16 0x920000968000a20001b68000a64001b74001464301550001874201760001c54001758001c180006580006100005100 8 9)) = true ∧
    ckA 8 0 1 5 3 true 26 0x36204510452075200620051246100520652046203510621036100611062152103520761175114619651162113615651005137510 (.X 31 0x10000160400155000013000012c00115800193800026000115c000e5400160400125000085000075000155000024c001228001140000a3c000e3400043000013000042c00012c000a2400081400071400061400040c0002000001000 0 2 21 (.L 14 0x1250001550001228000e54000a2400193800172430115c0010643011400011580016040001000002000 20 18) (.L 11 0x1250001550001228000e54000a3c000e3400183c30026000133430024c0002000 20 18)) = true ∧
    ckA 9 128 1 5 3 false 35 0x5204520852105216520752075215210352045114611521135110620062136218610761085107510652146216510461862113611061065117511051285116210361405138520 (.X 36 0x1f0400015000051000010000058800226c002178001f5c000580001004001f04000148001e74000e70001b6800191c00181c001758000554000354000a50000150000a4c001148201130000f40200f30000e34000c2c000a240005200003200007180005100003080001000 6 7 21 (.L 11 0x1f04000150001f5c000a50001758000a2400195830191c00182430181c0007180 1 31) (.L 19 0x100000150001d00201e74000a50002178000a4c001a84201b68000d4c300e3400226c000e700005880020703005800005100006102007180 0 1)) = true ∧
    ckA 9 128 1 5 3 true 30 0x851085117511351005207611062106115210352045200513852086114620651146197510451046106510362036100512621006206520752062113615 (.X 32 0x610000664001244000640000670001d48001b70201b3800066400125c001a54001954001840200e6000170400125800015800155000034c00124400064000033c000e34000c24000b24000a240008140007140006100005100003080001000 2 3 22 (.L 16 0x664000610001954000510001a54000714000b68300b24000a1c300a24000c24001d30301d480012440002442003080 25 6) (.L 11 0x66400061000195400051000155000081400135030034c000f2030033c0003080 25 6)) = true ∧
    ckA 8 1 2 6 4 false 30 0x172056307630073117304721063007305621572176211630462116316321063147310622072073204724632046307631573106235728762073211731 (.X 31 0xc4c001730000630001630000c2c001d2c301d28001c6c00046c000468001958300a6400180400173000063000163000154c00144c000c4c00122000113c00103c000438000134000c2c000a2400081c0006140004080003080001000 0 1 6 (.L 9 0xc4c00063000144c000614001850201804000d142001340001000 19 12) (.L 17 0x1730000c4c00125c30122000154c00081c00115420113c001c1c301c6c00103c00046c000e402004380004680000683001000 12 23)) = true ∧
    ckA 8 1 2 6 4 true 26 0x16301731073056205630763057304620072117216320463006307620572057290622762106230731473047207321472573201730 (.X 29 0x1724000c1c00075000093400092000071800193c00181830180c00172400111c000c1c000c5800075000155000144c000f48001044300340000f38000934000c2c000a200009200007180005040004040003080001000 0 1 6 (.L 14 0xc1c000750000c58001550001258200f48000e54200f3800193c000d6420093400172400005c3001000 7 12) (.L 9 0x750000c1c00144c000c2c00054c20050400042c2004040001000 20 7)) = true ∧
    ckA 9 1 2 6 4 false 35 0x6308631573176311631572147241720472147310731063187204630073073201730862006238630732117317630563063214621632016305621762057280720062276218621 (.X 40 0x210800028800020000020c000250001b0c30136c00125030134800103c00210800028800217c00207c000a7800017400137000136c001a38001938001840001740001058001614000854000250001348001044000544000c3c00103c000e34000c2c000a2400081c00011800051000020c0002000001000 0 1 24 (.L 13 0x1840001740000d60300e34001e5c300a78001a38000a24001d683001740006243001180001000 16 24) (.L 18 0x184000103c000d60300e34000c3c001938000c2c00206430207c00152c20085400217c00081c00210800221c2002880002000001000 16 24)) = true ∧
    ckA 9 1 2 6 4 true 30 0x473057300730472057208621463016304620632087217630563076215729863007315620062206307620062386200721172147251731732173201730 (.X 33 0x81c000e20000d20000b28000334300308001d04000e48001c48001b2c000b60000168000964001840001750001650001550000b4c00104c00124400103c000e20000d20000930000b2800081800091c00081c0005183005080004080003080001000 0 1 7 (.L 16 0xe2000081c000e4800091c001244000930001744201750001530201550001650000a58200b28001b2c00006c3001000 8 14) (.L 11 0xe2000081c000e4800091c001c48000964001d70201d04001a642001680001000 8 14)) = true ∧
    ckA 10 257 2 6 4 false 40 0x4621163163219630163086316320463086300631763056300623073176315731572186210630962107209720872096208620572876200730173047247320172006229631762156214731472117317321 (.X 41 0x718001b78001b6800151c00141c00131c00084c30092000279400269400246c00106c002384001988001b48002180001d7c001b78001d70001b6800196000171400161400151c00141c000c1c00131c001148201134000f40200f34000e34000b30300b24000a240009200007180005100003000002000001000 0 1 6 (.L 21 0x151c00141c002354302384001650201614002180000510001c80301d70002710202794001d7c00269400247c30246c001e98201b78001b680001683001000 7 21) (.L 13 0x71800141c00221820198800165020161400196000171400036020030000025c2002000001000 6 7)) = true ∧
    ckA 10 257 2 6 4 true 34 0x8630173047209620573057208620732047300630163046204630632097218721962186215729762107311731072117217630563076205620062207300623963073214725 (.X 32 0x510000308000984001a80001a7c00037800032c000974001c1c00076c001a6400181400131400111400175000165000155000124c201238001044201038000f38000334000c34300c04000a2c300a040009200007180005100003080001000 20 23 7 (.L 13 0x378000308001b7820076c0021082009840007180009200016182016500015202015500017500 30 3) (.L 18 0x378000308001b7820076c002108200984001c1c000974001f70201a7c001974201a64001a800004802005100018140017603017500 30 3)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b000m : ckA 6 0 0 4 2 false 18 0x241125013501510125114101240154013401040354003508341135115411040225045100 (.X 16 0xc44000e40000c20000e20000228000f28000e34000c2c000a2400081c00071800020c00050c00040c0002000001000 3 4 12 (.L 11 0xe20000c20000e40000c2c000f40300f2800092c300a2400022800020c00040c0 8 14) (.L 13 0x20c00022800050c000a24001114200c44000b24200c2c000c20000e20000e3400043430040c0 3 2)) = true := g_4.1
lemma c_b000p : ckA 6 0 0 4 2 true 18 0x351054103410251034003500540024100402350954010403250551015100250041002400 (.X 16 0x64000114000103c000124000e0c00090c00062c000d2c000c2c00012800091c00081c0006100005100003080001000 0 1 6 (.L 11 0x64000062c001140000c2c000e44200e0c00023020030800090c0001240001000 16 6) (.L 13 0x90c000124000e0c000128001138301140000f2830103c00064000062c000d2c0000342001000 3 9)) = true := g_4.2.1
lemma c_b001m : ckA 7 0 0 4 2 false 25 0x2501241054113511040341006411341064105410410124013401350151012511650064003508540025045100540104026401 (.X 27 0xe5000105000010000182800135c001648001654000a50000850000e5000105000075000130400120400113c00103c000e3400023000022c000a2400081400071400061400010c00040c0002000001000 0 2 19 (.L 9 0xe50000a50000e34001828000c34300230000b6030022c0002000 20 14) (.L 14 0x1050000a5000103c000a2400113c00152430165400174420135c0016480013040012040001000002000 20 16)) = true := g_4.2.2.1
lemma c_b001p : ckA 7 0 0 4 2 true 22 0x2410351065016401040225105410341041002400510025005401350925053500340054006400641051010403 (.X 25 0x112c000300000200000100000d5400143c000f08000d4400134400132400114800094800112c00102c000f38000d30000b280009200007040006100005100003100003000002000001000 4 3 19 (.L 9 0x112c000d44000b28000d300006283006100005303005100003100 11 17) (.L 12 0x112c000d4400102c000d5400144030143c000e54300f38000f080002000003000003100 11 17)) = true := g_4.2.2.2.1
lemma c_b002m : ckA 8 64 0 4 2 false 30 0x641074015410341025012511351174117410510125045100750065007400640035085400241004024100240104034101541164113401350164015401 (.X 34 0xb24000a24001c28000a5800151c00141c000a48000718001b74001c28001b6800195000185000055c000a5800111c00151c000f1c00141c001348000a48001044201030000e3c200e30000d30000b24000a240008180007180005100003000002000001000 0 1 19 (.L 17 0x141c00151c001850001d54201b7400176030055c001b68000510000b68200b24001610300a58000a24001c280001702001000 7 20) (.L 9 0x71800141c0008180019500003203003000002643002000001000 6 7)) = true := g_4.2.2.2.2.1
lemma c_b002p : ckA 8 64 0 4 2 true 26 0x34002500640065016401251074005400350024102400341054013509040374103510541064105101250574015100410075010402 (.X 29 0x30000020000132c000b2800040000010000126400180c00125c001604200d58001510200d5400035000062c00132c001244001008000f08000e20000d30000b2800082400081c0006140004000003000002000001000 7 8 19 (.L 14 0x200000300000f0800180c00193c30126400116030124400125c00135c30132c000b2800072820081c0 0 2) (.L 9 0x200000300001008000350000e40300e2000095030082400081c0 0 2)) = true := g_4.2.2.2.2.2.1
lemma c_b010m : ckA 7 0 1 5 3 false 25 0x4621352052104511361462100520062065210610051265114611362136116520452005213511521165104618051362110621 (.X 31 0x1038000d38000920001238001138000f38000200001060001258001758000d5400114c000f4c00144c000708000908000408001238001138001038000f38000d38000d30000b04000a0400092000071400061400040c0002000001000 0 1 3 (.L 9 0x1038000d38001060000d30000b60200b04000a30200a040001000 14 16) (.L 14 0xd38001238000d5400125800065420061400175800071400085c3009200007080009080002000001000 14 13)) = true := g_4.2.2.2.2.2.2.1
lemma c_b010p : ckA 7 0 1 5 3 true 22 0x4620361036200513461965116520452062100620451035103520651046100512521005200621061136156211 (.X 23 0x63000061000153c001434001334000848000f48000348000248000640001140000f38000630000d3000082c00052800052400081c0006100005100003000002000001000 4 5 4 (.L 12 0x848000f4800081c00153c00141c201434001354201334000d300006300006100005100 18 8) (.L 9 0x848000f4800082c000f38000a2c2005280009382005240005100 18 8)) = true := g_4.2.2.2.2.2.2.2.1
lemma c_b011m : ckA 8 0 1 5 3 false 30 0x452075216520752036213520521005206521462135110521521145113611062006103614621062110513062146110512651175117610751046186510 (.X 35 0x1c18000948000658000920000610001b74000e18001c18000d18001c54001b6800096800090c000a64001760000948000908001758000658001550001344001244001014000a3c000e2c000d2c000c2c000a2000092000051c0006100005100003000002000001000 4 5 22 (.L 11 0x948000920001244000a20001344000a3c00104c30101400073c30051c0005100 18 9) (.L 16 0x920000968000a20001b68000a64001b74001464301550001874201760001c54001758001c180006580006100005100 8 9)) = true := g_4.2.2.2.2.2.2.2.2.1
lemma c_b011p : ckA 8 0 1 5 3 true 26 0x36204510452075200620051246100520652046203510621036100611062152103520761175114619651162113615651005137510 (.X 31 0x10000160400155000013000012c00115800193800026000115c000e5400160400125000085000075000155000024c001228001140000a3c000e3400043000013000042c00012c000a2400081400071400061400040c0002000001000 0 2 21 (.L 14 0x1250001550001228000e54000a2400193800172430115c0010643011400011580016040001000002000 20 18) (.L 11 0x1250001550001228000e54000a3c000e3400183c30026000133430024c0002000 20 18)) = true := g_4.2.2.2.2.2.2.2.2.2.1
lemma c_b012m : ckA 9 128 1 5 3 false 35 0x5204520852105216520752075215210352045114611521135110620062136218610761085107510652146216510461862113611061065117511051285116210361405138520 (.X 36 0x1f0400015000051000010000058800226c002178001f5c000580001004001f04000148001e74000e70001b6800191c00181c001758000554000354000a50000150000a4c001148201130000f40200f30000e34000c2c000a240005200003200007180005100003080001000 6 7 21 (.L 11 0x1f04000150001f5c000a50001758000a2400195830191c00182430181c0007180 1 31) (.L 19 0x100000150001d00201e74000a50002178000a4c001a84201b68000d4c300e3400226c000e700005880020703005800005100006102007180 0 1)) = true := g_4.2.2.2.2.2.2.2.2.2.2.1
lemma c_b012p : ckA 9 128 1 5 3 true 30 0x851085117511351005207611062106115210352045200513852086114620651146197510451046106510362036100512621006206520752062113615 (.X 32 0x610000664001244000640000670001d48001b70201b3800066400125c001a54001954001840200e6000170400125800015800155000034c00124400064000033c000e34000c24000b24000a240008140007140006100005100003080001000 2 3 22 (.L 16 0x664000610001954000510001a54000714000b68300b24000a1c300a24000c24001d30301d480012440002442003080 25 6) (.L 11 0x66400061000195400051000155000081400135030034c000f2030033c0003080 25 6)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b020m : ckA 8 1 2 6 4 false 30 0x172056307630073117304721063007305621572176211630462116316321063147310622072073204724632046307631573106235728762073211731 (.X 31 0xc4c001730000630001630000c2c001d2c301d28001c6c00046c000468001958300a6400180400173000063000163000154c00144c000c4c00122000113c00103c000438000134000c2c000a2400081c0006140004080003080001000 0 1 6 (.L 9 0xc4c00063000144c000614001850201804000d142001340001000 19 12) (.L 17 0x1730000c4c00125c30122000154c00081c00115420113c001c1c301c6c00103c00046c000e402004380004680000683001000 12 23)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b020p : ckA 8 1 2 6 4 true 26 0x16301731073056205630763057304620072117216320463006307620572057290622762106230731473047207321472573201730 (.X 29 0x1724000c1c00075000093400092000071800193c00181830180c00172400111c000c1c000c5800075000155000144c000f48001044300340000f38000934000c2c000a200009200007180005040004040003080001000 0 1 6 (.L 14 0xc1c000750000c58001550001258200f48000e54200f3800193c000d6420093400172400005c3001000 7 12) (.L 9 0x750000c1c00144c000c2c00054c20050400042c2004040001000 20 7)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b021m : ckA 9 1 2 6 4 false 35 0x6308631573176311631572147241720472147310731063187204630073073201730862006238630732117317630563063214621632016305621762057280720062276218621 (.X 40 0x210800028800020000020c000250001b0c30136c00125030134800103c00210800028800217c00207c000a7800017400137000136c001a38001938001840001740001058001614000854000250001348001044000544000c3c00103c000e34000c2c000a2400081c00011800051000020c0002000001000 0 1 24 (.L 13 0x1840001740000d60300e34001e5c300a78001a38000a24001d683001740006243001180001000 16 24) (.L 18 0x184000103c000d60300e34000c3c001938000c2c00206430207c00152c20085400217c00081c00210800221c2002880002000001000 16 24)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b021p : ckA 9 1 2 6 4 true 30 0x473057300730472057208621463016304620632087217630563076215729863007315620062206307620062386200721172147251731732173201730 (.X 33 0x81c000e20000d20000b28000334300308001d04000e48001c48001b2c000b60000168000964001840001750001650001550000b4c00104c00124400103c000e20000d20000930000b2800081800091c00081c0005183005080004080003080001000 0 1 7 (.L 16 0xe2000081c000e4800091c001244000930001744201750001530201550001650000a58200b28001b2c00006c3001000 8 14) (.L 11 0xe2000081c000e4800091c001c48000964001d70201d04001a642001680001000 8 14)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b022m : ckA 10 257 2 6 4 false 40 0x4621163163219630163086316320463086300631763056300623073176315731572186210630962107209720872096208620572876200730173047247320172006229631762156214731472117317321 (.X 41 0x718001b78001b6800151c00141c00131c00084c30092000279400269400246c00106c002384001988001b48002180001d7c001b78001d70001b6800196000171400161400151c00141c000c1c00131c001148201134000f40200f34000e34000b30300b24000a240009200007180005100003000002000001000 0 1 6 (.L 21 0x151c00141c002354302384001650201614002180000510001c80301d70002710202794001d7c00269400247c30246c001e98201b78001b680001683001000 7 21) (.L 13 0x71800141c00221820198800165020161400196000171400036020030000025c2002000001000 6 7)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b022p : ckA 10 257 2 6 4 true 34 0x8630173047209620573057208620732047300630163046204630632097218721962186215729762107311731072117217630563076205620062207300623963073214725 (.X 32 0x510000308000984001a80001a7c00037800032c000974001c1c00076c001a6400181400131400111400175000165000155000124c201238001044201038000f38000334000c34300c04000a2c300a040009200007180005100003080001000 20 23 7 (.L 13 0x378000308001b7820076c0021082009840007180009200016182016500015202015500017500 30 3) (.L 18 0x378000308001b7820076c002108200984001c1c000974001f70201a7c001974201a64001a800004802005100018140017603017500 30 3)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_5 :
    ckA 7 4 0 5 3 false 19 0x2501461126010502450125116511451165014601261151016101460805036500610036042600 (.X 22 0xc3c000f2800071000061000040c00074800023c000c3c000c44001018000f28000e28000734000c2c000a2400062000071000061000050c00040c0002000001003 9 10 15 (.L 13 0xf28000c3c000e28000c2c001238200748000d2c200734000710000610001018000940300a240 10 15) (.L 11 0x610000710000620000734001120300c44000b34300c2c000c3c000f28000a240 4 6)) = true ∧
    ckA 7 4 0 5 3 true 19 0x4500460065004610050365104510260026106100251061010502650146095100250036052601 (.X 17 0xd38001240000e40001140000d3c000e1c000d30000b24000a240009180003180003200007000006140005100003080001003 2 3 7 (.L 11 0xe40000d38001140000d3c000b44200b24000a3c200a240009180003180003080 16 14) (.L 13 0x918000318000a24000320000f28300d3c000c20300d30000d38000e400012400002482003080 6 9)) = true ∧
    ckA 8 4 0 5 3 false 26 0x46114510250151012510460176006511260151006100751165107510610126114501050375006500460865010502750136042600 (.X 32 0x1054000e0c00030800085800100c000f0c00083000126400082c00084c00183400085800175800105400141000003c001318001238000b4400100c000f0c000e0c000830000d30000b2800042400081c00061c0006140004080003080001003 2 4 22 (.L 9 0x82c000858000b4400175800144430141000095c3004240004080 11 8) (.L 14 0x83000082c000d30000b2800183400192830126400156020105400123800100c000e0c0003080004080 12 8)) = true ∧
    ckA 8 4 0 5 3 true 23 0x61012510460076017501451045006501460946106510751005022610610026005100250005036500750036052601 (.X 26 0xa1800042c000a20000408000458001600001328001518000a18000350000a4800133c00123c000c44000340000f38000c3400042c000c2c000a2000092000081c0006140004080003080001003 2 3 21 (.L 12 0xa18000a20001518000920001154300c44000d24300c34000c2c00042c0004080003080 6 10) (.L 9 0xa20000a1800081c00061400141c3003500010143003400003080 8 10)) = true ∧
    ckA 9 132 0 5 3 false 31 0x7500451025014608260185118501651075107511461165118510510185008600050365007600251051004501460105026100650175016101261136042600 (.X 33 0x338001238001138000f38000c3c200d30001038001e40201e34001774001c44000d6c00036800191c00181c00175800154c00144c000338001238001138001038000f38000d30000b280007280009140008140007180000180005100003080001003 4 5 21 (.L 9 0x1138000338001c440003680009703009140008683008140005100 14 17) (.L 17 0x33800123800030800164820175800140830144c00177400154c000b74200b2800195430191c00072800181c0004602005100 14 3)) = true ∧
    ckA 9 132 0 5 3 true 27 0x851005022510850075004600450065005100250026108601760185017501460965010503610161002600451046106510751036052601 (.X 25 0x1948000764000d64001a2400193c00194800184800095c00164c00154c00144c001244000740000e3c200e28000c34200c28000b280009200000200007180003140003100003080001003 2 3 21 (.L 14 0x76400194800071800124400151830154c00144430144c00164c00175830095c001a240002682003080 25 7) (.L 9 0x19480007640018480007400005603003140004403003100003080 18 25)) = true ∧
    ckA 8 8 1 6 4 false 26 0x76105718762056205611071007203721361176115711371172100620061276215721621036206211062106137211072147143710 (.X 32 0x175800171000102c000b30000b2800041400040800191000171000196000142c00132c00102c001758000b3000105400143400133400034800064400103c000338000d00000c20000b28000a2400081c0004140006140004080003080001003 2 3 3 (.L 9 0xb2800102c000a2400103c001224200348000e3c2003380003080 10 11) (.L 14 0xb3000102c000c2000105400081c00115420064400161c3017580006140017100004140004080003080 12 11)) = true ∧
    ckA 8 8 1 6 4 true 23 0x6203610071107217211571976116210362056107610571006135620762057200612371037200720721047153711 (.X 25 0xa30000a2000060c000658000f58000a50000a4c000f54001448001348000048000640001140000f38000a30000d30000c2c000a2000092000081c00060c0005080004080003080001003 2 3 4 (.L 9 0xa30000a20000c2c00081c00052c20050800041c2004080003080 12 10) (.L 12 0xa30000a20000d30000920001534200f54000e24200f38000f5800065800060c0003080 12 10)) = true ∧
    ckA 9 8 1 6 4 false 31 0x8710861057113721072186213611862056207620061362110621721137115611762157213620062062107610571876110612861107100720721047143710 (.X 40 0x1918000614001468000b1800041800144800060c000408000308001750001478000978001474000974001c1c00116c000e64001468001168000b1800041800191800136000175400165400144800134800060c00114000073c000e34000c28000b280009200007140006140000080004080003080001003 5 7 24 (.L 11 0x1468001448001168001348001140001360001c40301c1c000f6030073c0007140 26 20) (.L 16 0x175000146800175400116800165400116c000c58200c28000d6c300e34000b28000e64000b180019180006140007140 20 23)) = true ∧
    ckA 9 8 1 6 4 true 27 0x361006205610562062103620862087118611571976113720371057100612721007207620572007210711721176100613861047153711 (.X 30 0x350000c28000308001a58001664000c64000460000c4c00095c00070c000318000c48001654000950000350001340001240001140000f2c000e2c000434000c28000b280009200007140006140000140004080003080001003 2 4 25 (.L 14 0xc64000c28001664000b28001654000f2c00175430095c00083c3009200009500003500003080004080 25 12) (.L 11 0xc64000c28001664000b28001a58000e2c001868300460000d383004340004080 25 12)) = true ∧
    ckA 10 264 1 6 4 false 36 0x572107213721061396203611062162119610861096215611362072113711562086207620621006205711072007107210762186210612961197108710761057187611861147143710 (.X 39 0x208800207400207c001924000940000920000b8c001b8000201c00168800208800207400168400207c001e70001d70001a6c201a14000e24000d2400192400180c00115c00165400144800134800114000094000033c000e30000d30000030000b2800092000061c2005180005100003080001003 2 3 24 (.L 11 0x2074002088001d70001688001e7000165400187830180c000f5430033c0003080 29 32) (.L 19 0x208800207c00168800137c201348001684001448002384300b8c00175020115c000b280011400019283019240009400009200002202003080 34 32)) = true ∧
    ckA 10 264 1 6 4 true 31 0x9711861157199620562037100720062036200711072106129611572006139610621036107210372072117611871157108610561076107620862047153711 (.X 35 0x136000135c00137800087820092000134800103c001378001d48201d24001c24001b4000154000144000136000135c001a0c00193000183000173800163800152800142800134800034400103c000e34000c2c000a000009200007100006100005100003080001003 2 3 24 (.L 16 0x136000135c001830001738001930000e34000764300710000534300510000610000f1830103c001b4000026c2003080 24 19) (.L 11 0x135c001360001738001830001638000c2c001a58301a0c00112c3003440003080 23 19)) = true ∧
    ckA 9 17 2 7 5 false 31 0x4730732017300731472168288720732117310730672148318731683107220723083187216821082018200830183083204821873067308321183158244820 (.X 32 0x510001034001054001048000f38001d78001d70000f14000f6c000b40001034001a5c000f60001960001758001054000d5000130c001048001244001024000f38000d30000a2c300a1c00082430081c00001c0003180005100003080001003 2 3 6 (.L 9 0x1048001034001244000d3000134420130c0006302003180003080 18 16) (.L 17 0x1054001034001c54301d70000d50001d78001a50201a5c000478300510001758000f14001b58200f6c000f380002383003080 21 16)) = true ∧
    ckA 9 17 2 7 5 true 27 0x673007236720083118310821182108300730483048201830832087306830072287206820473047208721682983217320173058254821 (.X 26 0xd64001928001a34001564000d6400195c001928000a6000165c300458001454300450000b4c000b48001138001038000f38000d30000b18000a2400080c00070c0006140004000003080001003 2 3 6 (.L 14 0xd64001928000d30000a24001130201138001024201038000f3800133c200b4c000b480002483003080 25 13) (.L 9 0xd64001928001a34000a6000086820080c00076020070c0003080 25 13)) = true ∧
    ckA 10 17 2 7 5 false 36 0x683118314831083147211731732197200730672147306821673097308730732017300731083018300820182083208731973183214821072398208720682807228721972158244820 (.X 39 0x880001b1000085800084800042c000408000c8c001c20000a88000a84000880001f74001e74001c18000f10001b10001110000858001a0c00146400036000175400165400144c000848001044301034000e3c300e34000034000c2c00042c000a2400081c00061c0006140004080003080001003 2 3 27 (.L 13 0x848000880001e48301e74002280300a88001f74000a24001a7c301a0c0018243003600003080 18 8) (.L 18 0x858000880001654002280300a88001754000a8400195c201464002384300c8c00144c000c2c001b4c201b1000042c0004080003080 22 8)) = true ∧
    ckA 10 17 2 7 5 true 31 0x4730672068201730872168299730673087209720072308311831482008211821073098219721832187306830483007220830732047208320183058254821 (.X 33 0x718000e1c000d1c000c1c000a60001a34000578001d58001c58001a3000056c001a64001850000a5c00165400145400144000144c00124c30122c00110c000f40300b3c000e1c000d1c000c1c000b00000a240003200007180005100003080001003 2 3 6 (.L 16 0x1850001454000a60001654000a5c001d58001e5c20057800047420051000056c000e6c200e1c0007180002183003080 20 24) (.L 11 0x1454001850001654000a60001c58000a2400117020110c0008242003200003080 21 20)) = true ∧
    ckA 11 529 2 7 5 false 41 0x472168216721073108310830482148311831832173211731a7319730073017301820a8209820a720972068288720873067300723a73073204730a72197316831873183201830072208208721972158244820 (.X 42 0x57000056800052c00231400068c300718000f38000510001ea000270c00260c00253c000f90000f5400231400227c00217c00207c000f5c001e7400057000116c000568000d6400181030181c00001c00165c201648001454201448001348001140000f38000d3000052c000a200009200007180005100003080001003 2 3 27 (.L 13 0xf9000253c00209030207c001d94301e7400227c001ea000278830270c0026a030260c0003080 36 15) (.L 21 0xf90000f3800209030207c001b3820116c00217c001140000984300920000c40200d30000a20000d64001c28300570001a6420056800052c00022c2003080 36 15)) = true ∧
    ckA 11 529 2 7 5 true 35 0x730972047304820183068306730973087306720182118310831a72008214720072208300723a730832048308321a8219821a721972168298721872068207320173058254821 (.X 36 0x154000103c001640001440001244002248000b4800058400200c001f38001224000e78001d68001c68001b6800056400185030183000175830173000164000154000144000034c00124400103c000e34000c00000a2c200a180008242008180007180005100003080001003 2 3 7 (.L 18 0x154000103c002154200584001b3c201b68000510001d68001f10201f38000d74200e34000e780011782012440022480002883003080 16 21) (.L 13 0x103c001540001b3c201b68002154200584001c6800056400207020200c00136420034c0003080 15 16)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b100m : ckA 7 4 0 5 3 false 19 0x2501461126010502450125116511451165014601261151016101460805036500610036042600 (.X 22 0xc3c000f2800071000061000040c00074800023c000c3c000c44001018000f28000e28000734000c2c000a2400062000071000061000050c00040c0002000001003 9 10 15 (.L 13 0xf28000c3c000e28000c2c001238200748000d2c200734000710000610001018000940300a240 10 15) (.L 11 0x610000710000620000734001120300c44000b34300c2c000c3c000f28000a240 4 6)) = true := g_5.1
lemma c_b100p : ckA 7 4 0 5 3 true 19 0x4500460065004610050365104510260026106100251061010502650146095100250036052601 (.X 17 0xd38001240000e40001140000d3c000e1c000d30000b24000a240009180003180003200007000006140005100003080001003 2 3 7 (.L 11 0xe40000d38001140000d3c000b44200b24000a3c200a240009180003180003080 16 14) (.L 13 0x918000318000a24000320000f28300d3c000c20300d30000d38000e400012400002482003080 6 9)) = true := g_5.2.1
lemma c_b101m : ckA 8 4 0 5 3 false 26 0x46114510250151012510460176006511260151006100751165107510610126114501050375006500460865010502750136042600 (.X 32 0x1054000e0c00030800085800100c000f0c00083000126400082c00084c00183400085800175800105400141000003c001318001238000b4400100c000f0c000e0c000830000d30000b2800042400081c00061c0006140004080003080001003 2 4 22 (.L 9 0x82c000858000b4400175800144430141000095c3004240004080 11 8) (.L 14 0x83000082c000d30000b2800183400192830126400156020105400123800100c000e0c0003080004080 12 8)) = true := g_5.2.2.1
lemma c_b101p : ckA 8 4 0 5 3 true 23 0x61012510460076017501451045006501460946106510751005022610610026005100250005036500750036052601 (.X 26 0xa1800042c000a20000408000458001600001328001518000a18000350000a4800133c00123c000c44000340000f38000c3400042c000c2c000a2000092000081c0006140004080003080001003 2 3 21 (.L 12 0xa18000a20001518000920001154300c44000d24300c34000c2c00042c0004080003080 6 10) (.L 9 0xa20000a1800081c00061400141c3003500010143003400003080 8 10)) = true := g_5.2.2.2.1
lemma c_b102m : ckA 9 132 0 5 3 false 31 0x7500451025014608260185118501651075107511461165118510510185008600050365007600251051004501460105026100650175016101261136042600 (.X 33 0x338001238001138000f38000c3c200d30001038001e40201e34001774001c44000d6c00036800191c00181c00175800154c00144c000338001238001138001038000f38000d30000b280007280009140008140007180000180005100003080001003 4 5 21 (.L 9 0x1138000338001c440003680009703009140008683008140005100 14 17) (.L 17 0x33800123800030800164820175800140830144c00177400154c000b74200b2800195430191c00072800181c0004602005100 14 3)) = true := g_5.2.2.2.2.1
lemma c_b102p : ckA 9 132 0 5 3 true 27 0x851005022510850075004600450065005100250026108601760185017501460965010503610161002600451046106510751036052601 (.X 25 0x1948000764000d64001a2400193c00194800184800095c00164c00154c00144c001244000740000e3c200e28000c34200c28000b280009200000200007180003140003100003080001003 2 3 21 (.L 14 0x76400194800071800124400151830154c00144430144c00164c00175830095c001a240002682003080 25 7) (.L 9 0x19480007640018480007400005603003140004403003100003080 18 25)) = true := g_5.2.2.2.2.2.1
lemma c_b110m : ckA 8 8 1 6 4 false 26 0x76105718762056205611071007203721361176115711371172100620061276215721621036206211062106137211072147143710 (.X 32 0x175800171000102c000b30000b2800041400040800191000171000196000142c00132c00102c001758000b3000105400143400133400034800064400103c000338000d00000c20000b28000a2400081c0004140006140004080003080001003 2 3 3 (.L 9 0xb2800102c000a2400103c001224200348000e3c2003380003080 10 11) (.L 14 0xb3000102c000c2000105400081c00115420064400161c3017580006140017100004140004080003080 12 11)) = true := g_5.2.2.2.2.2.2.1
lemma c_b110p : ckA 8 8 1 6 4 true 23 0x6203610071107217211571976116210362056107610571006135620762057200612371037200720721047153711 (.X 25 0xa30000a2000060c000658000f58000a50000a4c000f54001448001348000048000640001140000f38000a30000d30000c2c000a2000092000081c00060c0005080004080003080001003 2 3 4 (.L 9 0xa30000a20000c2c00081c00052c20050800041c2004080003080 12 10) (.L 12 0xa30000a20000d30000920001534200f54000e24200f38000f5800065800060c0003080 12 10)) = true := g_5.2.2.2.2.2.2.2.1
lemma c_b111m : ckA 9 8 1 6 4 false 31 0x8710861057113721072186213611862056207620061362110621721137115611762157213620062062107610571876110612861107100720721047143710 (.X 40 0x1918000614001468000b1800041800144800060c000408000308001750001478000978001474000974001c1c00116c000e64001468001168000b1800041800191800136000175400165400144800134800060c00114000073c000e34000c28000b280009200007140006140000080004080003080001003 5 7 24 (.L 11 0x1468001448001168001348001140001360001c40301c1c000f6030073c0007140 26 20) (.L 16 0x175000146800175400116800165400116c000c58200c28000d6c300e34000b28000e64000b180019180006140007140 20 23)) = true := g_5.2.2.2.2.2.2.2.2.1
lemma c_b111p : ckA 9 8 1 6 4 true 27 0x361006205610562062103620862087118611571976113720371057100612721007207620572007210711721176100613861047153711 (.X 30 0x350000c28000308001a58001664000c64000460000c4c00095c00070c000318000c48001654000950000350001340001240001140000f2c000e2c000434000c28000b280009200007140006140000140004080003080001003 2 4 25 (.L 14 0xc64000c28001664000b28001654000f2c00175430095c00083c3009200009500003500003080004080 25 12) (.L 11 0xc64000c28001664000b28001a58000e2c001868300460000d383004340004080 25 12)) = true := g_5.2.2.2.2.2.2.2.2.2.1
lemma c_b112m : ckA 10 264 1 6 4 false 36 0x572107213721061396203611062162119610861096215611362072113711562086207620621006205711072007107210762186210612961197108710761057187611861147143710 (.X 39 0x208800207400207c001924000940000920000b8c001b8000201c00168800208800207400168400207c001e70001d70001a6c201a14000e24000d2400192400180c00115c00165400144800134800114000094000033c000e30000d30000030000b2800092000061c2005180005100003080001003 2 3 24 (.L 11 0x2074002088001d70001688001e7000165400187830180c000f5430033c0003080 29 32) (.L 19 0x208800207c00168800137c201348001684001448002384300b8c00175020115c000b280011400019283019240009400009200002202003080 34 32)) = true := g_5.2.2.2.2.2.2.2.2.2.2.1
lemma c_b112p : ckA 10 264 1 6 4 true 31 0x9711861157199620562037100720062036200711072106129611572006139610621036107210372072117611871157108610561076107620862047153711 (.X 35 0x136000135c00137800087820092000134800103c001378001d48201d24001c24001b4000154000144000136000135c001a0c00193000183000173800163800152800142800134800034400103c000e34000c2c000a000009200007100006100005100003080001003 2 3 24 (.L 16 0x136000135c001830001738001930000e34000764300710000534300510000610000f1830103c001b4000026c2003080 24 19) (.L 11 0x135c001360001738001830001638000c2c001a58301a0c00112c3003440003080 23 19)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b120m : ckA 9 17 2 7 5 false 31 0x4730732017300731472168288720732117310730672148318731683107220723083187216821082018200830183083204821873067308321183158244820 (.X 32 0x510001034001054001048000f38001d78001d70000f14000f6c000b40001034001a5c000f60001960001758001054000d5000130c001048001244001024000f38000d30000a2c300a1c00082430081c00001c0003180005100003080001003 2 3 6 (.L 9 0x1048001034001244000d3000134420130c0006302003180003080 18 16) (.L 17 0x1054001034001c54301d70000d50001d78001a50201a5c000478300510001758000f14001b58200f6c000f380002383003080 21 16)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b120p : ckA 9 17 2 7 5 true 27 0x673007236720083118310821182108300730483048201830832087306830072287206820473047208721682983217320173058254821 (.X 26 0xd64001928001a34001564000d6400195c001928000a6000165c300458001454300450000b4c000b48001138001038000f38000d30000b18000a2400080c00070c0006140004000003080001003 2 3 6 (.L 14 0xd64001928000d30000a24001130201138001024201038000f3800133c200b4c000b480002483003080 25 13) (.L 9 0xd64001928001a34000a6000086820080c00076020070c0003080 25 13)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b121m : ckA 10 17 2 7 5 false 36 0x683118314831083147211731732197200730672147306821673097308730732017300731083018300820182083208731973183214821072398208720682807228721972158244820 (.X 39 0x880001b1000085800084800042c000408000c8c001c20000a88000a84000880001f74001e74001c18000f10001b10001110000858001a0c00146400036000175400165400144c000848001044301034000e3c300e34000034000c2c00042c000a2400081c00061c0006140004080003080001003 2 3 27 (.L 13 0x848000880001e48301e74002280300a88001f74000a24001a7c301a0c0018243003600003080 18 8) (.L 18 0x858000880001654002280300a88001754000a8400195c201464002384300c8c00144c000c2c001b4c201b1000042c0004080003080 22 8)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b121p : ckA 10 17 2 7 5 true 31 0x4730672068201730872168299730673087209720072308311831482008211821073098219721832187306830483007220830732047208320183058254821 (.X 33 0x718000e1c000d1c000c1c000a60001a34000578001d58001c58001a3000056c001a64001850000a5c00165400145400144000144c00124c30122c00110c000f40300b3c000e1c000d1c000c1c000b00000a240003200007180005100003080001003 2 3 6 (.L 16 0x1850001454000a60001654000a5c001d58001e5c20057800047420051000056c000e6c200e1c0007180002183003080 20 24) (.L 11 0x1454001850001654000a60001c58000a2400117020110c0008242003200003080 21 20)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b122m : ckA 11 529 2 7 5 false 41 0x472168216721073108310830482148311831832173211731a7319730073017301820a8209820a720972068288720873067300723a73073204730a72197316831873183201830072208208721972158244820 (.X 42 0x57000056800052c00231400068c300718000f38000510001ea000270c00260c00253c000f90000f5400231400227c00217c00207c000f5c001e7400057000116c000568000d6400181030181c00001c00165c201648001454201448001348001140000f38000d3000052c000a200009200007180005100003080001003 2 3 27 (.L 13 0xf9000253c00209030207c001d94301e7400227c001ea000278830270c0026a030260c0003080 36 15) (.L 21 0xf90000f3800209030207c001b3820116c00217c001140000984300920000c40200d30000a20000d64001c28300570001a6420056800052c00022c2003080 36 15)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b122p : ckA 11 529 2 7 5 true 35 0x730972047304820183068306730973087306720182118310831a72008214720072208300723a730832048308321a8219821a721972168298721872068207320173058254821 (.X 36 0x154000103c001640001440001244002248000b4800058400200c001f38001224000e78001d68001c68001b6800056400185030183000175830173000164000154000144000034c00124400103c000e34000c00000a2c200a180008242008180007180005100003080001003 2 3 7 (.L 18 0x154000103c002154200584001b3c201b68000510001d68001f10201f38000d74200e34000e780011782012440022480002883003080 16 21) (.L 13 0x103c001540001b3c201b68002154200584001c6800056400207020200c00136420034c0003080 15 16)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_6 :
    ckA 7 8 0 5 2 false 19 0x4611451165114601450165012611260161012511250151010503650005022604610036084600 (.X 17 0x440001240001140000434000f34000e34000628000c28000b2800061c00091c00081c0006140000140004080003080001002 7 6 18 (.L 9 0x440000434001140000e3400094420091c00083820081c00061c0 16 4) (.L 10 0x440000434001240000f34000c48200c28000b3c200b2800062800061c0 16 4)) = true ∧
    ckA 7 8 0 5 2 true 19 0x4500460065004610050365104510260026106100251061012605050265015100250036094601 (.X 17 0xd38001240000e40001140000d3c000e1c000d30000b24000a240009140003140003200007180005100004000003080001002 2 3 7 (.L 11 0xe40000d38001140000d3c000b44200b24000a3c200a240009140003140003080 16 14) (.L 13 0x914000314000a24000320000f28300d3c000c20300d30000d38000e400012400002482003080 5 9)) = true ∧
    ckA 8 8 0 5 2 false 26 0x46114510250151012510460126047600651126015100610075116510751061012611450105037500650065010502750136084600 (.X 32 0xf54000d0c000308000758000f0c000e0c00072c001164000728000748001830000758001758000f54001410001338001214001134000a40000f0c000e0c000d0c00072c000c2c000a240004200007180005180005000004080003080001002 2 4 22 (.L 9 0x728000758000a4000175800144030141000085c3004200004080 10 7) (.L 14 0x72c000728000c2c000a24001830001924301164001560200f54001134000f0c000d0c0003080004080 11 7)) = true ∧
    ckA 8 8 0 5 2 true 23 0x61012605251046007601750145104500650146106510751005022610610026005100250005036500750036094601 (.X 26 0xa1800042c000a20000408000458001654001228001418000a1800034c000a44001238001138000c4000033c000e00000c3400042c000c2c000a2000092000081c0006140004080003080001002 2 3 21 (.L 12 0xa18000a20001418000920001050300c40000d24300c34000c2c00042c0004080003080 6 10) (.L 9 0xa20000a1800081c00061400131c30034c000f1430033c0003080 8 10)) = true ∧
    ckA 9 136 0 5 2 false 31 0x7500451025012601851185016510751075114611651185105101850086000503650076002510510045014601050226046100650175016101261136084600 (.X 33 0x33c00133c00123c00103c000d40200e3400113c001e44201e38001874001c48000e0000036c001a2000192000185c00165000155000033c00133c00123c00113c00103c000e34000c2c00082c000a140009140008180007180005100003080001002 4 5 21 (.L 9 0x123c00033c001c4800036c000a70300a1400096c3009140005100 15 18) (.L 17 0x33c00133c00030800174c20185c001508301550001874001650000c74200c2c001a58301a2000082c0019200004642005100 15 3)) = true ∧
    ckA 9 136 0 5 2 true 27 0x851005022510850075004600450065005100250026108601760185017501650105032605610161002600451046106510751036094601 (.X 25 0x1948000764000d64001a2800193c001948001848000a5c00164c00154c00144c001244000740000e3c200e2c000c34200c2c00002c000a200009200007180003140003100003080001002 2 3 21 (.L 14 0x76400194800071800124400151830154c00144430144c00164c001758300a5c001a280002682003080 25 7) (.L 9 0x19480007640018480007400005603003140004403003100003080 18 25)) = true ∧
    ckA 8 16 1 6 3 false 26 0x76107620562056110710072037213611761157113711721037140620061276215721621036206211062106137211072147185710 (.X 32 0x185c00181000112c000b30000b2800041400040800191000181000190000152c00142c00112c00185c000b3000115800153800143800034c00064800114000033c000e34000c20000b28000a2400081c0004140006140004080003080001002 2 3 3 (.L 9 0xb2800112c000a2400114000132420034c000f4020033c0003080 10 11) (.L 14 0xb3000112c000c2000115800081c00125820064800171c30185c0006140018100004140004080003080 12 11)) = true ∧
    ckA 8 16 1 6 3 true 23 0x6203610071107213715721176116210362056107610571006135620762057200612371037200720721047195711 (.X 25 0xa30000a2000060c000658000f58000a50000a4c000f54001444001344001244000640000040000f38000a30000d30000c2c000a2000092000081c00060c0005080004080003080001002 2 3 4 (.L 9 0xa30000a20000c2c00081c00052c20050800041c2004080003080 12 10) (.L 12 0xa30000a20000d30000920001534200f54000e24200f38000f5800065800060c0003080 12 10)) = true ∧
    ckA 9 16 1 6 3 false 31 0x8710861057113721072186213611862056207620061362110621721137115611762157213620062062107610761106128611371407100720721047185710 (.X 40 0x191c000718001468000b1c00041c00144800070c000408000308001750001478000978001474000974001c2000116c000e64001468001168000b1c00041c00191c00136000175400165400144800134800070c00114000083c000e34000c28000b280009000008180007180005080004080003080001002 6 8 24 (.L 11 0x1468001448001168001348001140001360001c40301c20000f6030083c0008180 26 20) (.L 16 0x175000146800175400116800165400116c000c58200c28000d6c300e34000b28000e64000b1c00191c0007180008180 20 23)) = true ∧
    ckA 9 16 1 6 3 true 27 0x361006205610562062103620862087118611761137203710571006127210072076205720072107113715721176100613861047195711 (.X 30 0x350000d2c000308001a58001664000d64000460000d4c000a5c00080c00031c000d48001654000a50000350001344001244000044001030000f30000438000d2c000c2c000a240008140007140006140004080003080001002 2 4 25 (.L 14 0xd64000d2c001664000c2c001654001030001754300a5c000940300a24000a500003500003080004080 25 13) (.L 11 0xd64000d2c001664000c2c001a58000f30001868300460000e3c3004380004080 25 13)) = true ∧
    ckA 10 272 1 6 3 false 36 0x572107213721061396203611062162119610861096215611362072113711562086207620621006205711072007103714721076218621061296119710871076107611861147185710 (.X 39 0x208800207400207c00192000084000081c000a8c001b8000201800168800208800207400168400207c001e70001d70001a6c201a10000e20000d2000192000180c00115c00165400144800134800114000084000033c000e2c000d2c000c2c000a2400081c0005182004140004000003080001002 2 3 24 (.L 11 0x2074002088001d70001688001e7000165400187830180c000f5430033c0003080 29 32) (.L 19 0x208800207c00168800137c201348001684001448002384300a8c00175020115c000a2400114000192430192000084000081c00021c2003080 34 32)) = true ∧
    ckA 10 272 1 6 3 true 31 0x3620572086205710361086100720371037207210621006120620761056107620562096200613961097118711961186117611072107113715721147195711 (.X 33 0x184c001348000c34000c2c001e50000f74000530000f70000c10001b4400146800116400084c00184c000a4c001854001754001654001448001348001140000f38000c34000c2c0009282009180007202007180000180005080004080003080001002 25 17 24 (.L 16 0x184c001348001854001448001654001e50001d58300f74000e78300f38000f70000d70300c34000c2c00192c2011640 19 24) (.L 11 0x184c001348001854001448001754001468001b5c301b440010683011400011640 19 24)) = true ∧
    ckA 9 33 2 7 4 false 31 0x4730732017300731472187207321173107306721483187316831072207230831872168210820182008301830482483204821873067308321183158286820 (.X 32 0x51000113800115800114c00103c001d78001d7000101400106c000c44001138001a6000106400006400185c001158000e5400140c00114c00134800112800103c000e34000b30300b1c00092830091c00081c0003180005100003080001002 2 3 6 (.L 9 0x114c001138001348000e3400144820140c0006342003180003080 19 17) (.L 17 0x1158001138001c58301d70000e54001d78001a54201a6000047830051000185c001014001b5c20106c00103c00023c3003080 22 17)) = true ∧
    ckA 9 33 2 7 4 true 27 0x673007236720083118310821182108300730483048201830832087306830072287206820473047208721832148257320173058296821 (.X 26 0xd64001928001a34001564000d6400195c001928000a6000165c300558001454300550000b4c000b48001138001038000f38000d30000b18000a2400080c00070c0006000005100003080001002 2 3 6 (.L 14 0xd64001928000d30000a24001130201138001024201038000f3800133c200b4c000b480002483003080 25 13) (.L 9 0xd64001928001a34000a6000086820080c00076020070c0003080 25 13)) = true ∧
    ckA 10 33 2 7 4 false 36 0x683118314831083147211731732197200730672147306821673097308730732017300731083018300820182048248320873197318321482107239820872007228721972158286820 (.X 39 0x780001b10000758000748000428000408000b8c001c1c000988000984000780001f74001e74001c14000f10001b10001110000758001a0c00146400036000175400165400144c000748001044301030000e3c300e30000d30000b280004280009200007180005180005000004080003080001002 2 3 27 (.L 13 0x748000780001e48301e74002280300988001f74000920001a7c301a0c0018203003600003080 18 7) (.L 18 0x75800078000165400228030098800175400098400195c201464002384300b8c00144c000b28001b4c201b100004280004080003080 22 7)) = true ∧
    ckA 10 33 2 7 4 true 31 0x4730672068201730872197306730872097200723083118314820082118210730982197218321482587306830483007220830732047208320183058296821 (.X 33 0x718000f1c000e1c000d1c000a64001a38000578001d5c001c5c001a3400056c001a00001954000a6000175800155800154400155000135030133000120c001044300c40000f1c000e1c000d1c000c2c000a240003200007180005100003080001002 2 3 6 (.L 16 0x1954001558000a64001758000a60001d5c001e6020057800047420051000056c000f6c200f1c0007180002183003080 21 25) (.L 11 0x1558001954001758000a64001c5c000a2400127020120c0008242003200003080 22 21)) = true ∧
    ckA 11 545 2 7 4 false 41 0x472168216721073108310830482148311831832173211731a73197300730173018204824a8209820a72097208720873067300723a73073204730a72197316831873183201830072208208721972158286820 (.X 42 0x57000056800052c00231400068c300718000f38000510001ea000270c00260c00253c000f90000f5000231400227c00217c00207c000f58001e7400057000116c000568000d6400181030181c00171c001558201548001350201348000048001140000f38000d3000052c000a200009200007180005100003080001002 2 3 27 (.L 13 0xf9000253c00209030207c001d94301e7400227c001ea000278830270c0026a030260c0003080 36 15) (.L 21 0xf90000f3800209030207c001b3820116c00217c001140000984300920000c40200d30000a20000d64001c28300570001a6420056800052c00022c2003080 36 15)) = true ∧
    ckA 11 545 2 7 4 true 35 0x730972047304820183068306730973087306720182118310831a72008214720072208300723a7308320483083214825a8219821a72197218721872068207320173058296821 (.X 36 0x154000103c001640001440001244002248000a4800058400200c001f38001220000e78001d68001c68001b6800056400185030183000175830173000164000154000144000034c00124400103c000e34000c2c0009282009180007202007180000180005100003080001002 2 3 7 (.L 18 0x154000103c002154200584001b3c201b68000510001d68001f10201f38000d74200e34000e780011782012440022480002883003080 16 21) (.L 13 0x103c001540001b3c201b68002154200584001c6800056400207020200c00136420034c0003080 15 16)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b200m : ckA 7 8 0 5 2 false 19 0x4611451165114601450165012611260161012511250151010503650005022604610036084600 (.X 17 0x440001240001140000434000f34000e34000628000c28000b2800061c00091c00081c0006140000140004080003080001002 7 6 18 (.L 9 0x440000434001140000e3400094420091c00083820081c00061c0 16 4) (.L 10 0x440000434001240000f34000c48200c28000b3c200b2800062800061c0 16 4)) = true := g_6.1
lemma c_b200p : ckA 7 8 0 5 2 true 19 0x4500460065004610050365104510260026106100251061012605050265015100250036094601 (.X 17 0xd38001240000e40001140000d3c000e1c000d30000b24000a240009140003140003200007180005100004000003080001002 2 3 7 (.L 11 0xe40000d38001140000d3c000b44200b24000a3c200a240009140003140003080 16 14) (.L 13 0x914000314000a24000320000f28300d3c000c20300d30000d38000e400012400002482003080 5 9)) = true := g_6.2.1
lemma c_b201m : ckA 8 8 0 5 2 false 26 0x46114510250151012510460126047600651126015100610075116510751061012611450105037500650065010502750136084600 (.X 32 0xf54000d0c000308000758000f0c000e0c00072c001164000728000748001830000758001758000f54001410001338001214001134000a40000f0c000e0c000d0c00072c000c2c000a240004200007180005180005000004080003080001002 2 4 22 (.L 9 0x728000758000a4000175800144030141000085c3004200004080 10 7) (.L 14 0x72c000728000c2c000a24001830001924301164001560200f54001134000f0c000d0c0003080004080 11 7)) = true := g_6.2.2.1
lemma c_b201p : ckA 8 8 0 5 2 true 23 0x61012605251046007601750145104500650146106510751005022610610026005100250005036500750036094601 (.X 26 0xa1800042c000a20000408000458001654001228001418000a1800034c000a44001238001138000c4000033c000e00000c3400042c000c2c000a2000092000081c0006140004080003080001002 2 3 21 (.L 12 0xa18000a20001418000920001050300c40000d24300c34000c2c00042c0004080003080 6 10) (.L 9 0xa20000a1800081c00061400131c30034c000f1430033c0003080 8 10)) = true := g_6.2.2.2.1
lemma c_b202m : ckA 9 136 0 5 2 false 31 0x7500451025012601851185016510751075114611651185105101850086000503650076002510510045014601050226046100650175016101261136084600 (.X 33 0x33c00133c00123c00103c000d40200e3400113c001e44201e38001874001c48000e0000036c001a2000192000185c00165000155000033c00133c00123c00113c00103c000e34000c2c00082c000a140009140008180007180005100003080001002 4 5 21 (.L 9 0x123c00033c001c4800036c000a70300a1400096c3009140005100 15 18) (.L 17 0x33c00133c00030800174c20185c001508301550001874001650000c74200c2c001a58301a2000082c0019200004642005100 15 3)) = true := g_6.2.2.2.2.1
lemma c_b202p : ckA 9 136 0 5 2 true 27 0x851005022510850075004600450065005100250026108601760185017501650105032605610161002600451046106510751036094601 (.X 25 0x1948000764000d64001a2800193c001948001848000a5c00164c00154c00144c001244000740000e3c200e2c000c34200c2c00002c000a200009200007180003140003100003080001002 2 3 21 (.L 14 0x76400194800071800124400151830154c00144430144c00164c001758300a5c001a280002682003080 25 7) (.L 9 0x19480007640018480007400005603003140004403003100003080 18 25)) = true := g_6.2.2.2.2.2.1
lemma c_b210m : ckA 8 16 1 6 3 false 26 0x76107620562056110710072037213611761157113711721037140620061276215721621036206211062106137211072147185710 (.X 32 0x185c00181000112c000b30000b2800041400040800191000181000190000152c00142c00112c00185c000b3000115800153800143800034c00064800114000033c000e34000c20000b28000a2400081c0004140006140004080003080001002 2 3 3 (.L 9 0xb2800112c000a2400114000132420034c000f4020033c0003080 10 11) (.L 14 0xb3000112c000c2000115800081c00125820064800171c30185c0006140018100004140004080003080 12 11)) = true := g_6.2.2.2.2.2.2.1
lemma c_b210p : ckA 8 16 1 6 3 true 23 0x6203610071107213715721176116210362056107610571006135620762057200612371037200720721047195711 (.X 25 0xa30000a2000060c000658000f58000a50000a4c000f54001444001344001244000640000040000f38000a30000d30000c2c000a2000092000081c00060c0005080004080003080001002 2 3 4 (.L 9 0xa30000a20000c2c00081c00052c20050800041c2004080003080 12 10) (.L 12 0xa30000a20000d30000920001534200f54000e24200f38000f5800065800060c0003080 12 10)) = true := g_6.2.2.2.2.2.2.2.1
lemma c_b211m : ckA 9 16 1 6 3 false 31 0x8710861057113721072186213611862056207620061362110621721137115611762157213620062062107610761106128611371407100720721047185710 (.X 40 0x191c000718001468000b1c00041c00144800070c000408000308001750001478000978001474000974001c2000116c000e64001468001168000b1c00041c00191c00136000175400165400144800134800070c00114000083c000e34000c28000b280009000008180007180005080004080003080001002 6 8 24 (.L 11 0x1468001448001168001348001140001360001c40301c20000f6030083c0008180 26 20) (.L 16 0x175000146800175400116800165400116c000c58200c28000d6c300e34000b28000e64000b1c00191c0007180008180 20 23)) = true := g_6.2.2.2.2.2.2.2.2.1
lemma c_b211p : ckA 9 16 1 6 3 true 27 0x361006205610562062103620862087118611761137203710571006127210072076205720072107113715721176100613861047195711 (.X 30 0x350000d2c000308001a58001664000d64000460000d4c000a5c00080c00031c000d48001654000a50000350001344001244000044001030000f30000438000d2c000c2c000a240008140007140006140004080003080001002 2 4 25 (.L 14 0xd64000d2c001664000c2c001654001030001754300a5c000940300a24000a500003500003080004080 25 13) (.L 11 0xd64000d2c001664000c2c001a58000f30001868300460000e3c3004380004080 25 13)) = true := g_6.2.2.2.2.2.2.2.2.2.1
lemma c_b212m : ckA 10 272 1 6 3 false 36 0x572107213721061396203611062162119610861096215611362072113711562086207620621006205711072007103714721076218621061296119710871076107611861147185710 (.X 39 0x208800207400207c00192000084000081c000a8c001b8000201800168800208800207400168400207c001e70001d70001a6c201a10000e20000d2000192000180c00115c00165400144800134800114000084000033c000e2c000d2c000c2c000a2400081c0005182004140004000003080001002 2 3 24 (.L 11 0x2074002088001d70001688001e7000165400187830180c000f5430033c0003080 29 32) (.L 19 0x208800207c00168800137c201348001684001448002384300a8c00175020115c000a2400114000192430192000084000081c00021c2003080 34 32)) = true := g_6.2.2.2.2.2.2.2.2.2.2.1
lemma c_b212p : ckA 10 272 1 6 3 true 31 0x3620572086205710361086100720371037207210621006120620761056107620562096200613961097118711961186117611072107113715721147195711 (.X 33 0x184c001348000c34000c2c001e50000f74000530000f70000c10001b4400146800116400084c00184c000a4c001854001754001654001448001348001140000f38000c34000c2c0009282009180007202007180000180005080004080003080001002 25 17 24 (.L 16 0x184c001348001854001448001654001e50001d58300f74000e78300f38000f70000d70300c34000c2c00192c2011640 19 24) (.L 11 0x184c001348001854001448001754001468001b5c301b440010683011400011640 19 24)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b220m : ckA 9 33 2 7 4 false 31 0x4730732017300731472187207321173107306721483187316831072207230831872168210820182008301830482483204821873067308321183158286820 (.X 32 0x51000113800115800114c00103c001d78001d7000101400106c000c44001138001a6000106400006400185c001158000e5400140c00114c00134800112800103c000e34000b30300b1c00092830091c00081c0003180005100003080001002 2 3 6 (.L 9 0x114c001138001348000e3400144820140c0006342003180003080 19 17) (.L 17 0x1158001138001c58301d70000e54001d78001a54201a6000047830051000185c001014001b5c20106c00103c00023c3003080 22 17)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b220p : ckA 9 33 2 7 4 true 27 0x673007236720083118310821182108300730483048201830832087306830072287206820473047208721832148257320173058296821 (.X 26 0xd64001928001a34001564000d6400195c001928000a6000165c300558001454300550000b4c000b48001138001038000f38000d30000b18000a2400080c00070c0006000005100003080001002 2 3 6 (.L 14 0xd64001928000d30000a24001130201138001024201038000f3800133c200b4c000b480002483003080 25 13) (.L 9 0xd64001928001a34000a6000086820080c00076020070c0003080 25 13)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b221m : ckA 10 33 2 7 4 false 36 0x683118314831083147211731732197200730672147306821673097308730732017300731083018300820182048248320873197318321482107239820872007228721972158286820 (.X 39 0x780001b10000758000748000428000408000b8c001c1c000988000984000780001f74001e74001c14000f10001b10001110000758001a0c00146400036000175400165400144c000748001044301030000e3c300e30000d30000b280004280009200007180005180005000004080003080001002 2 3 27 (.L 13 0x748000780001e48301e74002280300988001f74000920001a7c301a0c0018203003600003080 18 7) (.L 18 0x75800078000165400228030098800175400098400195c201464002384300b8c00144c000b28001b4c201b100004280004080003080 22 7)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b221p : ckA 10 33 2 7 4 true 31 0x4730672068201730872197306730872097200723083118314820082118210730982197218321482587306830483007220830732047208320183058296821 (.X 33 0x718000f1c000e1c000d1c000a64001a38000578001d5c001c5c001a3400056c001a00001954000a6000175800155800154400155000135030133000120c001044300c40000f1c000e1c000d1c000c2c000a240003200007180005100003080001002 2 3 6 (.L 16 0x1954001558000a64001758000a60001d5c001e6020057800047420051000056c000f6c200f1c0007180002183003080 21 25) (.L 11 0x1558001954001758000a64001c5c000a2400127020120c0008242003200003080 22 21)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b222m : ckA 11 545 2 7 4 false 41 0x472168216721073108310830482148311831832173211731a73197300730173018204824a8209820a72097208720873067300723a73073204730a72197316831873183201830072208208721972158286820 (.X 42 0x57000056800052c00231400068c300718000f38000510001ea000270c00260c00253c000f90000f5000231400227c00217c00207c000f58001e7400057000116c000568000d6400181030181c00171c001558201548001350201348000048001140000f38000d3000052c000a200009200007180005100003080001002 2 3 27 (.L 13 0xf9000253c00209030207c001d94301e7400227c001ea000278830270c0026a030260c0003080 36 15) (.L 21 0xf90000f3800209030207c001b3820116c00217c001140000984300920000c40200d30000a20000d64001c28300570001a6420056800052c00022c2003080 36 15)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b222p : ckA 11 545 2 7 4 true 35 0x730972047304820183068306730973087306720182118310831a72008214720072208300723a7308320483083214825a8219821a72197218721872068207320173058296821 (.X 36 0x154000103c001640001440001244002248000a4800058400200c001f38001220000e78001d68001c68001b6800056400185030183000175830173000164000154000144000034c00124400103c000e34000c2c0009282009180007202007180000180005100003080001002 2 3 7 (.L 18 0x154000103c002154200584001b3c201b68000510001d68001f10201f38000d74200e34000e780011782012440022480002883003080 16 21) (.L 13 0x103c001540001b3c201b68002154200584001c6800056400207020200c00136420034c0003080 15 16)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_7 :
    ckA 8 20 0 6 3 false 18 0x271171015601261156116101260157117601761106020603760071004708570037042700 (.X 18 0x640001140000f24000630000e30000d20000920000c2c00082800091c00081c0008100007100006140002140004000003082001003 10 8 19 (.L 13 0x81c00091c000d20000f24000e34200e30000b3c200c2c000630000640001140000a443008280 7 8) (.L 10 0x91002481010081001072010091002072411072410091c00081c0008280 4 9)) = true ∧
    ckA 8 20 0 6 3 true 20 0x26005610571076102700271071000602610026107601560076005700060371013705270147095701 (.X 18 0xc2c000b4c001240000540001140000c34000f34000e34000c24000b2800090000051c00081c0007180005100004080003083001002 6 7 19 (.L 11 0xc2c000c34000b28000e3400122830124000113830114000054000051c0007180 11 12) (.L 13 0x51c00054000081c001240001320200b4c000a48200b28000c2c000c34000f3400063c3007180 7 5)) = true ∧
    ckA 9 20 0 6 3 false 27 0x571176118611870086106101260127015701860156017601710127117100761056100603860076000602261061003704270047085700 (.X 31 0x51000093800095400095800061000196800196000181800172400171c000644000938000954000b58000958001550000e4c00123c00113c00103c000e34000630000c08000b280009200007200007000006100005100003083001002 15 17 25 (.L 14 0x938000958000e34000b58001a34301968000b2800196000052820051000181800061000064400113c0 14 9) (.L 9 0x938000954000e4c00155000124c30123c00105030103c00113c0 14 9)) = true ∧
    ckA 9 20 0 6 3 true 24 0x861056107610571026008701610026102710710157005600710027000603760086000602760186014709570137052701 (.X 28 0x64400062c00091c00061000051000155c00095c00155800121800064400155000114c00121400021400114000062c000f2c000938000038000d20000c20000b2800091c00081c0006100005100003082001003 7 8 24 (.L 12 0x64400062c001140000f2c00164030155800143c30155000155c00095c00091c00081c0 17 6) (.L 9 0x62c000644000b2800114c000d28300d20000c4c300c2000081c0 11 6)) = true ∧
    ckA 10 276 0 6 3 false 32 0x86005610761086105701961186112701271176115711260156012610610097006101710196007600870006029601760186017100060396104708570037042700 (.X 35 0xf14000e14000510001014000b40200c2c000534000a24001f34200c7c001d78001d70000c08001b20001a28001664001838001738001654000f5000084c001244000a44001014000f14000e14000534000a18000c2c000a2400081c0006000005100003082001003 7 8 25 (.L 9 0xe14000f14001838000f50001b60301b2000135030084c00081c0 5 14) (.L 17 0xe14000510001738001c10201d7000155c301654001d78001664001278201244001a64301a28000a44000a2400072420081c0 5 14)) = true ∧
    ckA 10 276 0 6 3 true 28 0x9600260096102700271071006100261006025610571086005600570076007610861097018701960186017601060371013705270147095701 (.X 25 0x154c001b14001568000564001858001758001358001328001550001320001230001130001034000f34000e34000c2c0009282009180007202007180000180005100002100003083001002 11 12 25 (.L 14 0x154c001358001568001858000f68300f34000e60300e34001034001b40301b14000564000b64200c2c0 19 21) (.L 9 0x154c00135800155000175800125030123000115c301130000c2c0 19 21)) = true ∧
    ckA 9 40 1 7 4 false 27 0x72137207210682138213811681187206720721137116711821108210720871187210712082008108210071387105818681048143810 (.X 34 0x1348000c24000b24000a24000824000724000818000718001a14001314001a44000c60001960000a5c001638001538000b50001348001140000b3c000534000e34000c24000b24000a240008240007240000180008180007180005100002100003082001003 13 14 4 (.L 9 0xa24000b24000a5c000b5000165c201638001550201538000e340 9 10) (.L 14 0xb24000c24000b3c000c6000103c201140001960001a44001264301348001a14001314000534000e340 9 11)) = true ∧
    ckA 9 40 1 7 4 true 24 0x81137200821071367206820872038106810871067108210382037107210082007208211071287115819681148153811 (.X 27 0x144400081400071400051000143800145c00065c001624001454000654001444001344001244001030000830000e3c000e34000c2c00092800091c0008140007140006000002100005100003082001003 7 9 3 (.L 12 0x1438001444000e3c00124400103c201030000b48200c2c00083000081400071400091c0 14 20) (.L 9 0x1444001438001344000e3400164c201624000a3420092800091c0 17 20)) = true ∧
    ckA 10 40 1 7 4 false 32 0x97106711681182106720981068218721082008109721072072103720872097203821871038118211071308213711072172118711071297114814381058186810 (.X 40 0x151400055000051000082c001714001614000b40000b28001f2c00082c001f38001e18001d18001c5c001c58001c08001b44000b68000e68001864001854001714001614001514001350000550001348000b40001140000c3c000e00000c34000c28000b2800091c00081c0006100005100003083001002 4 6 28 (.L 11 0x82c000b2800081c000c2800091c000c34001e24301e18001d34301d180006100 11 8) (.L 16 0xb28000b40000c28001140000c3c001b4400193c30186400126c2013480018540013500015140005500005100006100 10 11)) = true ∧
    ckA 10 40 1 7 4 true 28 0x9710071338103820072067108710681097113720972067206820872072103710081108218211981187118210071208204815381158196811 (.X 32 0x51000171400054c000520001168001b68001a2c001734001b54001a2800191800181800171400155800155000074c00054c000d48001138001038000f38000d30000b24000a240002240007200005200007000006100005100003083001002 4 6 3 (.L 14 0x1168001b68001138001b54001038001558001240200d48000c58200d300017340017140005100006100 26 17) (.L 11 0x1b68001168001b54001138001550000f3800195020191800183c2018180006100 26 27)) = true ∧
    ckA 11 552 1 7 4 false 37 0x381138216720a720a810981087209720a7109710a71108100820682197218721821068116711971187110721371172113720072072100713821108210712a72187104814381058186810 (.X 42 0x62c00061400093c000984001a1800191800066000091c00202400242000232000146400093c002278000970000984001f80201f10001e74001b7020046c001a1800191800062c001460000660001754001654001408001340001240001140000f34000e34000c28000b2800091c00081c0006140004000003083001002 7 8 3 (.L 13 0x1a1800061400116820114000161420165400134000175400244c20242000235c20232000081c0 6 26) (.L 18 0x1a1800062c001168201140000b28001240000c28000e48200e34002230302278000f34001e7400093c00217430098400091c00081c0 6 26)) = true ∧
    ckA 11 552 1 7 4 true 32 0x3720a711082068103710a720a71072100712072097103820821038100713a8119811971187118710671008210811682097206720872082114815381158196811 (.X 34 0x1774001758001e5c000e78200e34001f60001e5c001374001774001740000c7000186c001a44001944000a44001858001758000c54001350001348001124000f40200f34000034000e34000c2c000a100009100008140007140006140004080003083001002 5 7 27 (.L 11 0x1774001758001374001858001350001f6000085030081400067c3006140007140 29 23) (.L 16 0x177400175800137400185800134800186c001c48300c70000b6c300c2c000c54001954301944001a440007682007140 29 23)) = true ∧
    ckA 10 81 2 8 5 false 28 0x1930093108310823192009300920193193204821082278319820492148319321493178219831793198217921832118316928792059244920 (.X 30 0x1124000744001960001158001154000744001b58301b4c001a60000f6000196000175430135c001158001154001430001300001214001124001024000f08000c38000534000c2c0007280009200007180005100003082001003 4 5 7 (.L 9 0x744001124000728001024001228201214000d402005340005100 17 7) (.L 14 0x744001124000718000920000e18200c38000b20200c2c001430001a50201a600019600004643005100 17 7)) = true ∧
    ckA 10 81 2 8 5 true 28 0x7830083079200823483048208320183098307930082209300921192109311931932198207820982149204930193093206929792159254921 (.X 27 0x1828001140001b4c001360000f60001168001928001828001834001754001654001120001550001348001140000e3c300e2c000c34300c2c00002c000a240008080007100006100005100003082001003 4 5 7 (.L 9 0x18280013600019280013480007642007100006482006100005100 10 24) (.L 14 0x1360001828001b4c000a2400176c201754001624201654001550001a502011680011400005403005100 24 19)) = true ∧
    ckA 11 81 2 8 5 false 37 0x8314921493119207830a9209830a830a82008300920093019307931a83198319320082279217821a8219821183148218321483018308320932119310823093198205924492069287920 (.X 40 0x164c001340000674001b4c001a4c00061400069000232000222000216830148400067c002078001f10000674001e74000670000470001b4c001a4c00194c00164c00186430146000175400165400140800134000123c00113c00103c000e30000d30000b24000a2400081c0006140004000003083001002 7 8 6 (.L 11 0x134000164c00103c00165400123c00175400234820232000225c20222000081c0 16 19) (.L 19 0x1340001b4c00103c000a6c300a2400113c000b24000d44200d3000202c302078000e30001e7400243820069000067400061400071430081c0 16 19)) = true ∧
    ckA 11 81 2 8 5 true 32 0x93078307920083049301930a821982078209830793008229821a921932049204830482018308320a820a8300823092119210931193193216929792159254921 (.X 35 0x1f50001470001448001348000a24001f50001678001464000b60001d60001470001b44001a4400194c00024c00185c001628001654001448001348001140000f30000e30000d30000b24000824000a240006240007203007100005183005100000100003082001003 12 13 6 (.L 11 0xa24000b24001628000b6000167800185c000f78200f30000e5c200e30000d300 9 10) (.L 16 0xa24000b24001628000b60001654001d60001b54201b44001074201140001a44001f68201f50001470000d70300d300 9 10)) = true ∧
    ckA 12 1105 2 8 5 false 36 0x7831482118310831082309311920b83109207931193149314921932109309831a831932019300822b821b920a92079217821a8219821b820a8208321483198206928792059244920 (.X 40 0x1c4000103c001b40001054001d6c301274001154301244001f80001f7800148c001f20000048000688000684001f80001f38001f78001274001c40001b4000146800195800185800175800105400144c00124400103c000d38200434000c24000b24000a2400072020041c0006140004080003082001003 9 10 31 (.L 18 0x1f80001f7800218030068400197830195800061400185800231430148c001a6030146800144c001c4c301c4000103c000a3c200a240 32 31) (.L 13 0x1f78001f80001978301958002180300684001758000688000c5c300c24000b88300b24000a240 30 31)) = true ∧
    ckA 12 1105 2 8 5 true 36 0xb830b82008231830193048308320482049200930083008220921192109311931b921a921b821a82198217820792078307930a83098309321932049309820a8206929792159254921 (.X 34 0x1a6000196000238400228400158400178400207400077c001d78001d7000076c001160001a6000196000136000165c30085800145430085000124c20123c00104420103c00023c000e14000d14000c24000b24000a240008000007180005100003082001003 4 5 30 (.L 18 0x1960001a60002064302074001f6830077c001d78000718000c78300c24000b18300b24000a240023283023840022840004882005100 24 25) (.L 13 0x1960001a60002064302074001f6830077c001d7000076c000e70300e14000d6c300d140005100 24 25)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b300m : ckA 8 20 0 6 3 false 18 0x271171015601261156116101260157117601761106020603760071004708570037042700 (.X 18 0x640001140000f24000630000e30000d20000920000c2c00082800091c00081c0008100007100006140002140004000003082001003 10 8 19 (.L 13 0x81c00091c000d20000f24000e34200e30000b3c200c2c000630000640001140000a443008280 7 8) (.L 10 0x91002481010081001072010091002072411072410091c00081c0008280 4 9)) = true := g_7.1
lemma c_b300p : ckA 8 20 0 6 3 true 20 0x26005610571076102700271071000602610026107601560076005700060371013705270147095701 (.X 18 0xc2c000b4c001240000540001140000c34000f34000e34000c24000b2800090000051c00081c0007180005100004080003083001002 6 7 19 (.L 11 0xc2c000c34000b28000e3400122830124000113830114000054000051c0007180 11 12) (.L 13 0x51c00054000081c001240001320200b4c000a48200b28000c2c000c34000f3400063c3007180 7 5)) = true := g_7.2.1
lemma c_b301m : ckA 9 20 0 6 3 false 27 0x571176118611870086106101260127015701860156017601710127117100761056100603860076000602261061003704270047085700 (.X 31 0x51000093800095400095800061000196800196000181800172400171c000644000938000954000b58000958001550000e4c00123c00113c00103c000e34000630000c08000b280009200007200007000006100005100003083001002 15 17 25 (.L 14 0x938000958000e34000b58001a34301968000b2800196000052820051000181800061000064400113c0 14 9) (.L 9 0x938000954000e4c00155000124c30123c00105030103c00113c0 14 9)) = true := g_7.2.2.1
lemma c_b301p : ckA 9 20 0 6 3 true 24 0x861056107610571026008701610026102710710157005600710027000603760086000602760186014709570137052701 (.X 28 0x64400062c00091c00061000051000155c00095c00155800121800064400155000114c00121400021400114000062c000f2c000938000038000d20000c20000b2800091c00081c0006100005100003082001003 7 8 24 (.L 12 0x64400062c001140000f2c00164030155800143c30155000155c00095c00091c00081c0 17 6) (.L 9 0x62c000644000b2800114c000d28300d20000c4c300c2000081c0 11 6)) = true := g_7.2.2.2.1
lemma c_b302m : ckA 10 276 0 6 3 false 32 0x86005610761086105701961186112701271176115711260156012610610097006101710196007600870006029601760186017100060396104708570037042700 (.X 35 0xf14000e14000510001014000b40200c2c000534000a24001f34200c7c001d78001d70000c08001b20001a28001664001838001738001654000f5000084c001244000a44001014000f14000e14000534000a18000c2c000a2400081c0006000005100003082001003 7 8 25 (.L 9 0xe14000f14001838000f50001b60301b2000135030084c00081c0 5 14) (.L 17 0xe14000510001738001c10201d7000155c301654001d78001664001278201244001a64301a28000a44000a2400072420081c0 5 14)) = true := g_7.2.2.2.2.1
lemma c_b302p : ckA 10 276 0 6 3 true 28 0x9600260096102700271071006100261006025610571086005600570076007610861097018701960186017601060371013705270147095701 (.X 25 0x154c001b14001568000564001858001758001358001328001550001320001230001130001034000f34000e34000c2c0009282009180007202007180000180005100002100003083001002 11 12 25 (.L 14 0x154c001358001568001858000f68300f34000e60300e34001034001b40301b14000564000b64200c2c0 19 21) (.L 9 0x154c00135800155000175800125030123000115c301130000c2c0 19 21)) = true := g_7.2.2.2.2.2.1
lemma c_b310m : ckA 9 40 1 7 4 false 27 0x72137207210682138213811681187206720721137116711821108210720871187210712082008108210071387105818681048143810 (.X 34 0x1348000c24000b24000a24000824000724000818000718001a14001314001a44000c60001960000a5c001638001538000b50001348001140000b3c000534000e34000c24000b24000a240008240007240000180008180007180005100002100003082001003 13 14 4 (.L 9 0xa24000b24000a5c000b5000165c201638001550201538000e340 9 10) (.L 14 0xb24000c24000b3c000c6000103c201140001960001a44001264301348001a14001314000534000e340 9 11)) = true := g_7.2.2.2.2.2.2.1
lemma c_b310p : ckA 9 40 1 7 4 true 24 0x81137200821071367206820872038106810871067108210382037107210082007208211071287115819681148153811 (.X 27 0x144400081400071400051000143800145c00065c001624001454000654001444001344001244001030000830000e3c000e34000c2c00092800091c0008140007140006000002100005100003082001003 7 9 3 (.L 12 0x1438001444000e3c00124400103c201030000b48200c2c00083000081400071400091c0 14 20) (.L 9 0x1444001438001344000e3400164c201624000a3420092800091c0 17 20)) = true := g_7.2.2.2.2.2.2.2.1
lemma c_b311m : ckA 10 40 1 7 4 false 32 0x97106711681182106720981068218721082008109721072072103720872097203821871038118211071308213711072172118711071297114814381058186810 (.X 40 0x151400055000051000082c001714001614000b40000b28001f2c00082c001f38001e18001d18001c5c001c58001c08001b44000b68000e68001864001854001714001614001514001350000550001348000b40001140000c3c000e00000c34000c28000b2800091c00081c0006100005100003083001002 4 6 28 (.L 11 0x82c000b2800081c000c2800091c000c34001e24301e18001d34301d180006100 11 8) (.L 16 0xb28000b40000c28001140000c3c001b4400193c30186400126c2013480018540013500015140005500005100006100 10 11)) = true := g_7.2.2.2.2.2.2.2.2.1
lemma c_b311p : ckA 10 40 1 7 4 true 28 0x9710071338103820072067108710681097113720972067206820872072103710081108218211981187118210071208204815381158196811 (.X 32 0x51000171400054c000520001168001b68001a2c001734001b54001a2800191800181800171400155800155000074c00054c000d48001138001038000f38000d30000b24000a240002240007200005200007000006100005100003083001002 4 6 3 (.L 14 0x1168001b68001138001b54001038001558001240200d48000c58200d300017340017140005100006100 26 17) (.L 11 0x1b68001168001b54001138001550000f3800195020191800183c2018180006100 26 27)) = true := g_7.2.2.2.2.2.2.2.2.2.1
lemma c_b312m : ckA 11 552 1 7 4 false 37 0x381138216720a720a810981087209720a7109710a71108100820682197218721821068116711971187110721371172113720072072100713821108210712a72187104814381058186810 (.X 42 0x62c00061400093c000984001a1800191800066000091c00202400242000232000146400093c002278000970000984001f80201f10001e74001b7020046c001a1800191800062c001460000660001754001654001408001340001240001140000f34000e34000c28000b2800091c00081c0006140004000003083001002 7 8 3 (.L 13 0x1a1800061400116820114000161420165400134000175400244c20242000235c20232000081c0 6 26) (.L 18 0x1a1800062c001168201140000b28001240000c28000e48200e34002230302278000f34001e7400093c00217430098400091c00081c0 6 26)) = true := g_7.2.2.2.2.2.2.2.2.2.2.1
lemma c_b312p : ckA 11 552 1 7 4 true 32 0x3720a711082068103710a720a71072100712072097103820821038100713a8119811971187118710671008210811682097206720872082114815381158196811 (.X 34 0x1774001758001e5c000e78200e34001f60001e5c001374001774001740000c7000186c001a44001944000a44001858001758000c54001350001348001124000f40200f34000034000e34000c2c000a100009100008140007140006140004080003083001002 5 7 27 (.L 11 0x1774001758001374001858001350001f6000085030081400067c3006140007140 29 23) (.L 16 0x177400175800137400185800134800186c001c48300c70000b6c300c2c000c54001954301944001a440007682007140 29 23)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b320m : ckA 10 81 2 8 5 false 28 0x1930093108310823192009300920193193204821082278319820492148319321493178219831793198217921832118316928792059244920 (.X 30 0x1124000744001960001158001154000744001b58301b4c001a60000f6000196000175430135c001158001154001430001300001214001124001024000f08000c38000534000c2c0007280009200007180005100003082001003 4 5 7 (.L 9 0x744001124000728001024001228201214000d402005340005100 17 7) (.L 14 0x744001124000718000920000e18200c38000b20200c2c001430001a50201a600019600004643005100 17 7)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b320p : ckA 10 81 2 8 5 true 28 0x7830083079200823483048208320183098307930082209300921192109311931932198207820982149204930193093206929792159254921 (.X 27 0x1828001140001b4c001360000f60001168001928001828001834001754001654001120001550001348001140000e3c300e2c000c34300c2c00002c000a240008080007100006100005100003082001003 4 5 7 (.L 9 0x18280013600019280013480007642007100006482006100005100 10 24) (.L 14 0x1360001828001b4c000a2400176c201754001624201654001550001a502011680011400005403005100 24 19)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b321m : ckA 11 81 2 8 5 false 37 0x8314921493119207830a9209830a830a82008300920093019307931a83198319320082279217821a8219821183148218321483018308320932119310823093198205924492069287920 (.X 40 0x164c001340000674001b4c001a4c00061400069000232000222000216830148400067c002078001f10000674001e74000670000470001b4c001a4c00194c00164c00186430146000175400165400140800134000123c00113c00103c000e30000d30000b24000a2400081c0006140004000003083001002 7 8 6 (.L 11 0x134000164c00103c00165400123c00175400234820232000225c20222000081c0 16 19) (.L 19 0x1340001b4c00103c000a6c300a2400113c000b24000d44200d3000202c302078000e30001e7400243820069000067400061400071430081c0 16 19)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b321p : ckA 11 81 2 8 5 true 32 0x93078307920083049301930a821982078209830793008229821a921932049204830482018308320a820a8300823092119210931193193216929792159254921 (.X 35 0x1f50001470001448001348000a24001f50001678001464000b60001d60001470001b44001a4400194c00024c00185c001628001654001448001348001140000f30000e30000d30000b24000824000a240006240007203007100005183005100000100003082001003 12 13 6 (.L 11 0xa24000b24001628000b6000167800185c000f78200f30000e5c200e30000d300 9 10) (.L 16 0xa24000b24001628000b60001654001d60001b54201b44001074201140001a44001f68201f50001470000d70300d300 9 10)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b322m : ckA 12 1105 2 8 5 false 36 0x7831482118310831082309311920b83109207931193149314921932109309831a831932019300822b821b920a92079217821a8219821b820a8208321483198206928792059244920 (.X 40 0x1c4000103c001b40001054001d6c301274001154301244001f80001f7800148c001f20000048000688000684001f80001f38001f78001274001c40001b4000146800195800185800175800105400144c00124400103c000d38200434000c24000b24000a2400072020041c0006140004080003082001003 9 10 31 (.L 18 0x1f80001f7800218030068400197830195800061400185800231430148c001a6030146800144c001c4c301c4000103c000a3c200a240 32 31) (.L 13 0x1f78001f80001978301958002180300684001758000688000c5c300c24000b88300b24000a240 30 31)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b322p : ckA 12 1105 2 8 5 true 36 0xb830b82008231830193048308320482049200930083008220921192109311931b921a921b821a82198217820792078307930a83098309321932049309820a8206929792159254921 (.X 34 0x1a6000196000238400228400158400178400207400077c001d78001d7000076c001160001a6000196000136000165c30085800145430085000124c20123c00104420103c00023c000e14000d14000c24000b24000a240008000007180005100003082001003 4 5 30 (.L 18 0x1960001a60002064302074001f6830077c001d78000718000c78300c24000b18300b24000a240023283023840022840004882005100 24 25) (.L 13 0x1960001a60002064302074001f6830077c001d7000076c000e70300e14000d6c300d140005100 24 25)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_8 :
    ckA 6 0 0 2 4 false 17 0x32014201530821013101421132115201521102020203520021003100430442003200 (.X 24 0xc18000d18000614000114200100000400000c4000103400103c000204000c18000e18000d18000c28000b2800041c00091c00081c00031c0006140004000003000002000001000 10 11 12 (.L 10 0xc18000d18000c4000103400103c00093c30091c00081c000b20200b280 6 12) (.L 5 0xc18000d18000c28000d28000b280 6 12)) = true ∧
    ckA 6 0 0 2 4 true 17 0x52005309520152100203421002023210210031002101420131014305320132004200 (.X 24 0x828000a1c000e28000538200508000608000c18000c40000828000f28000e28000c34000c1000050c000b24000a1c00091c0008040007040006080005080004080003080001000 0 1 12 (.L 10 0x828000a1c00082400091c000b24000d2c300c34000c400000402001000 10 8) (.L 5 0x828000a1c0008040007040001000 10 8)) = true ∧
    ckA 7 0 0 3 5 false 26 0x31006301631124015311030241002300240064084101431124116310430054045300030363005301310143012301231053104310 (.X 34 0xf2000052000083000081c00091c200b2400122c001908001948001950001850001750000f5800161000153800144c00114c00122c00112c000f20001020000520000f34000e34000830000b28000b24000a2400081c00041800050c00040c0002000001000 0 1 16 (.L 13 0xf20000520000f5800050c00161000040c0004180018183018500019500019080002000001000 8 15) (.L 14 0x185000175000066020041800155c201538001610000e34000f58000f34000f200008300001302001000 20 24)) = true ∧
    ckA 7 0 0 3 5 true 23 0x64094101430031016310630143105310241024004100240153012301540543010302230023103100030353006300 (.X 37 0x63000060c000644000a44200a1c00091c001324000248000200001308000254001038000658001308001010000b54000254000d5000055000015000132400024800064400103c000a20000630000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 0 1 18 (.L 11 0x63000060c000e3000040c00103800101000103c00123c3002480002000001000 12 6) (.L 8 0x63000060c000d3000050c000d500005500001500001000 12 6)) = true ∧
    ckA 8 4 0 4 6 false 32 0x24002410410035016411351154117400750874107411250154013401510024010403410164103410541025003500650434006400540051012511640104027401 (.X 38 0xf58000f10000f3800183c000660200614000714000100001f1c201f74001e74001d0400024c001c4c001b64001a6400183c000f5c000f58000818000154001410000f10001348000144000a44001038000f38000d2c000c2c00092830091400081400071400061400040c0002000001000 0 2 21 (.L 10 0xf10000f38001410001038001c50301c4c00124030134800024c0002000 4 15) (.L 16 0xf58000f10000d58200d2c00040c000c2c001a0c301a64001e30201e74001b64001d0400156c3001540001000002000 22 15)) = true ∧
    ckA 8 4 0 4 6 true 29 0x25002400510025103500351051017509410024106410741041012401340125013501040274016401540165055400340054103410640004037400 (.X 39 0x1a2c000b50000b28000928200920000e20000f3820103c001004000144000100001604001c68001a2c001634001b50000b50001a6400181800021800045c001604001004000b5400144c00044800014400103c000e20000920000c34300c20000b2800091c00081c00061400040c0002000001000 0 2 22 (.L 13 0x1a2c000b50001a6400144c00176430045c00034c30040c0004480011483001440001000002000 11 26) (.L 10 0x1a2c000b50001c68001b5000187030181800056c3006140002180002000 11 26)) = true ∧
    ckA 7 0 1 3 5 false 23 0x32116311031003200421032163106418031304200410431153110312632132104210532142114321531043105414 (.X 29 0x95000094c00092000162c001644000954000b1000121000093400095000094c00141c00131c001238001138001038000f38000d18000930000630000b2800092000020400070400060400050c00040c0002000001000 3 5 15 (.L 18 0x113800123800103800164400121000024020020400162c000b10000704000b2800141c00152830095400095000092000052020050c0 14 17) (.L 15 0x95000094c00141c00131c00070400020400100830103800113800123800164400121000160c00040c00050c0 20 9)) = true ∧
    ckA 7 0 1 3 5 true 23 0x4116320631004215320432042105310321043100310641903200420631103120313032142115415531132114311 (.X 30 0x65400065000061400010000065800161000065400065000064c00044c000308000c38000e28001024001044001244001034000f34000e34000c1c000b1c000a1c00091c00081c0006140001140004000003000002000001000 13 15 16 (.L 9 0x91c000c1c000a1c001024000c38000e28001034000e34000f340 7 9) (.L 18 0x91c000a1c00081c001024000e28000220200200001044000e44000100001244000114001548300654000614000650000f50200f340 7 9)) = true ∧
    ckA 8 0 1 4 6 false 32 0x64210520041074116420042074213511341142115210041205105411641154215211352164103510341065145410042174200521751874100413421054203420 (.X 42 0x1d50001c5000146800146400144c00154c001e50001e54001f4000153000027400183c000f1800022c001e50001d50001c50001b04000d2800026800146800146400174800184800175800085800154c00144c001244001038000f38000d24000c24000b24000a2400080c00070c00060c00050c00040c0002000001000 17 18 18 (.L 18 0x1d5000146800027400026800022c000b24000d2400043430040c00080c00060c000858000f1800175800183c0017480018480012440 20 29) (.L 22 0x40c00070c00060c000d10200d24001b1c201b04000f18000b24000100000f3800022c000200001038000268001f4000146800197c301464001c500011702012440 3 4)) = true ∧
    ckA 8 0 1 4 6 true 29 0x74206420042075197411741005203520521004120410051142105420342035115211052164116515041304214211541134113410641035105410 (.X 39 0x81c001c2000085c00082c000c2c000510001c20001120000340001a40001b3c00153c001a4c00194c00164c00184c00085c001650001550000150001048001348001130000d30001038000f38000d14000a1400082c000c2c000a2400052400081c00061c0006100005100003000002000001000 0 2 19 (.L 11 0x1a4c00134800164c001a400010480016500003400001500003000001000002000 19 26) (.L 21 0x164c001a4c00184c001650001a40000a60200a1400155000103800051000153c000f38000610001b3c00061c001c6c301c2000081c00085c00025c2002000 19 22)) = true ∧
    ckA 9 8 1 5 7 false 38 0x35114511461145205211451046108618052165107614751035104621752165218510652075203520621036105210062085118521061005200510051205138520651175110621361136216211 (.X 45 0xd20000c20000a20000920000e20000b20000e44000b44001140002194002414002314002250002174000e44000b44002070001f40301f70001c6c001e1c00031c001d1c001c68001b6800193c00185800175800075400144c000f28000f48001140000f24000e20000d20000c20000b20000a200009200007180005100003000002000001000 4 5 21 (.L 21 0xa20000920000f28000f2400193c002064302070001c68001568300754001d1c00031c0021740003000021940002000024943024140023083023140005100 8 10) (.L 25 0x31c000754000718000300001a54201c6800131820144c00010000207000225000180430185800198020193c001288200f48001758000f28000c5c300c20000a20000d200004342005100 7 3)) = true ∧
    ckA 9 8 1 5 7 true 35 0x75204620062085116520452052113511361005103510352052100520621036208520052185100621061105136211051286193611461145114510461065107510751165117615 (.X 39 0x1234001134001034000f34000e34001e88002050001e84001c4400202c00192c001f2c001e74001c6c001468001958001858001758000b5400165400144c000c3c000c38001234001134001034000f34000e34000c24000b2800082430080400020400011c00061000051000040c0002000001000 3 4 22 (.L 24 0x202c000b54001f2c00205000165400027c20020400144c00175800011c00214c301e84001d5c301e74001b1c201c6c001e88001c4400128830123400113400103400034020040c0 11 32) (.L 13 0x192c000b5400202c00195800165400205000185800146800066030061000056830051000040c0 11 25)) = true ∧
    ckA 8 1 2 4 6 false 29 0x64310430042074314321143104221420143043200520152005301530532005317420043154311531532154217421642164205420652404237528 (.X 30 0x1618000a7000166c00166800076000166400164800161800185c00164000040c00154c00144c00034c001148301138000f40300f38000338000d04000c04000b04000a200007200009200007140006140004080003080001000 5 6 21 (.L 20 0xc04000b04000d0400043020040c00172c30185c00093430092000034c000a60000a2000144c000a70001b5020166c0019703016640016180006140 1 12) (.L 20 0x166800166c00156830154c00146c30144c00034c00040c000c10300c04000b04000d0400172c30185c0009343009200007600007200007140006140 26 22)) = true ∧
    ckA 8 1 2 4 6 true 29 0x74210430053004201431153115210431742005317430052104231530432153216525642154210422752964305430532064201430142054204320 (.X 33 0x1240001540001440001340001140000c2c001c24001b24001a24001924000e6000174c300d5c001644300d58001540001440001340001240001140000f14000e28000d28000c28000b280009200005180007180005040004040003000002000001000 1 4 18 (.L 12 0x1a24001b24001924000f68300f1400036c3003000002643002000005040001000004040 9 26) (.L 21 0x1c24001a24001b24000b70200b28000f68300f1400036c300300000e28000518000600000e6000071800156020154000121c3012400014400004502004040 9 28)) = true ∧
    ckA 9 1 2 5 7 false 38 0x16304520462045306520752076241520752175316521452185210630052065307530062063201620532015306531462116314631632105300522853153211531862806318520853005310523 (.X 44 0x1924000928000920001724000950001250301348001824002560301394001190002484000e6c00138c00218c00118800225800218000217c00207c001178001b74001c3c000768001b68001924001824001724001654000950001348001140000f30000e2c000d2c000c2c0009280009200007180005000004000003000002000001000 9 25 9 (.L 22 0x30000020000040000200c202180001508201654000d10300d2c002484002258000c2c001190001188000f30001140001c3c000a402009280008703009200019240 0 3) (.L 24 0x1724000928001e5c301178001028301140001190002484002180000380300300000400000100000d10300d2c000604300718000e2c000768000e6c001b68001b740019743019240 9 23)) = true ∧
    ckA 9 1 2 5 7 true 35 0x16301621862905200630753015204530532015306530632046301631632146218530063185200621053075217625153153216521452105228521452046206520752005230531 (.X 41 0x1004000100001204001104000f0400092000225c00213c30148400186c00201c001f1c001e1c001874000934001710001c68001b68000568001a6400185800175800154430145400144c00094c001204001104001004000f04000738000930000d30000a2c000a2000092000071800050c00040c0003080001000 2 3 22 (.L 24 0x738001e1c000718001938301a6400227830225c000d18200934001b6800175800092000186c001858000a20001874000a2c00127430120400002c2001000010040002402003080 14 7) (.L 14 0x1f1c000738001e1c001c7c301c68001938301a6400227830225c00056800171000050c00040c0003080 7 31)) = true ∧
    ckA 10 17 2 6 8 false 44 0x17301720972807315721962016319630863156200730063096316321462106205630163046204630732056214731472173211731072047205720632016207620862087247621862106229621763086300623063176315731 (.X 44 0x201c001f1c00077000071800211c000744002b84302b5c002a44302a5c0003a40003a000099c000398001e94000390002304000c8800211c00201c001f1c001e74000770001b14001a3800193800183800174000095800154c001350001348000744000c2c000f40300c3c000e34000c28000b280009200007180005100003080001000 8 9 24 (.L 25 0x201c000770001a80301a38000d70300e34001938002264300c88000c2c00262c3003980003a00003080012a0301348002508301e94001350001e7400275030099c0016743009580009200 7 32) (.L 27 0x3980003900003a0000b98200c2c0004902005100012a0301348000c88001b1400154c00198820193800186c201838000054300100001a3800230400206820201c001f8c301f1c0007180008182009200 38 3)) = true ∧
    ckA 10 17 2 6 8 true 41 0x7300620962146210721972986209630562057308630762057200731962063211631472047305621572116304620763056307320173006220630162006230631632046308621762187251731472117217321 (.X 44 0xa84000a68000a24000a6c00242800036c300300000190300100000200002834002734002634001994002428000d8c002274000a84001d8000117c001178001d70000a6c000a6800196000173c00163c000614001514001408301414001320001220001140000f38000d3000082c000a2400081c0006100005100003000002000001000 29 34 24 (.L 16 0xd30002734002834001330301320000b9c30082c000ea0300f3800122000173c002048301d80001c5c301d700022740 12 13) (.L 27 0x2834000d30002634000ea0300f3800133030132000069820061400163c00081c001514001f5830117c00101c301140002554201994001178001960002178300a84000960200a24000a680022682022740 13 40)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c000m : ckA 6 0 0 2 4 false 17 0x32014201530821013101421132115201521102020203520021003100430442003200 (.X 24 0xc18000d18000614000114200100000400000c4000103400103c000204000c18000e18000d18000c28000b2800041c00091c00081c00031c0006140004000003000002000001000 10 11 12 (.L 10 0xc18000d18000c4000103400103c00093c30091c00081c000b20200b280 6 12) (.L 5 0xc18000d18000c28000d28000b280 6 12)) = true := g_8.1
lemma c_c000p : ckA 6 0 0 2 4 true 17 0x52005309520152100203421002023210210031002101420131014305320132004200 (.X 24 0x828000a1c000e28000538200508000608000c18000c40000828000f28000e28000c34000c1000050c000b24000a1c00091c0008040007040006080005080004080003080001000 0 1 12 (.L 10 0x828000a1c00082400091c000b24000d2c300c34000c400000402001000 10 8) (.L 5 0x828000a1c0008040007040001000 10 8)) = true := g_8.2.1
lemma c_c001m : ckA 7 0 0 3 5 false 26 0x31006301631124015311030241002300240064084101431124116310430054045300030363005301310143012301231053104310 (.X 34 0xf2000052000083000081c00091c200b2400122c001908001948001950001850001750000f5800161000153800144c00114c00122c00112c000f20001020000520000f34000e34000830000b28000b24000a2400081c00041800050c00040c0002000001000 0 1 16 (.L 13 0xf20000520000f5800050c00161000040c0004180018183018500019500019080002000001000 8 15) (.L 14 0x185000175000066020041800155c201538001610000e34000f58000f34000f200008300001302001000 20 24)) = true := g_8.2.2.1
lemma c_c001p : ckA 7 0 0 3 5 true 23 0x64094101430031016310630143105310241024004100240153012301540543010302230023103100030353006300 (.X 37 0x63000060c000644000a44200a1c00091c001324000248000200001308000254001038000658001308001010000b54000254000d5000055000015000132400024800064400103c000a20000630000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 0 1 18 (.L 11 0x63000060c000e3000040c00103800101000103c00123c3002480002000001000 12 6) (.L 8 0x63000060c000d3000050c000d500005500001500001000 12 6)) = true := g_8.2.2.2.1
lemma c_c002m : ckA 8 4 0 4 6 false 32 0x24002410410035016411351154117400750874107411250154013401510024010403410164103410541025003500650434006400540051012511640104027401 (.X 38 0xf58000f10000f3800183c000660200614000714000100001f1c201f74001e74001d0400024c001c4c001b64001a6400183c000f5c000f58000818000154001410000f10001348000144000a44001038000f38000d2c000c2c00092830091400081400071400061400040c0002000001000 0 2 21 (.L 10 0xf10000f38001410001038001c50301c4c00124030134800024c0002000 4 15) (.L 16 0xf58000f10000d58200d2c00040c000c2c001a0c301a64001e30201e74001b64001d0400156c3001540001000002000 22 15)) = true := g_8.2.2.2.2.1
lemma c_c002p : ckA 8 4 0 4 6 true 29 0x25002400510025103500351051017509410024106410741041012401340125013501040274016401540165055400340054103410640004037400 (.X 39 0x1a2c000b50000b28000928200920000e20000f3820103c001004000144000100001604001c68001a2c001634001b50000b50001a6400181800021800045c001604001004000b5400144c00044800014400103c000e20000920000c34300c20000b2800091c00081c00061400040c0002000001000 0 2 22 (.L 13 0x1a2c000b50001a6400144c00176430045c00034c30040c0004480011483001440001000002000 11 26) (.L 10 0x1a2c000b50001c68001b5000187030181800056c3006140002180002000 11 26)) = true := g_8.2.2.2.2.2.1
lemma c_c010m : ckA 7 0 1 3 5 false 23 0x32116311031003200421032163106418031304200410431153110312632132104210532142114321531043105414 (.X 29 0x95000094c00092000162c001644000954000b1000121000093400095000094c00141c00131c001238001138001038000f38000d18000930000630000b2800092000020400070400060400050c00040c0002000001000 3 5 15 (.L 18 0x113800123800103800164400121000024020020400162c000b10000704000b2800141c00152830095400095000092000052020050c0 14 17) (.L 15 0x95000094c00141c00131c00070400020400100830103800113800123800164400121000160c00040c00050c0 20 9)) = true := g_8.2.2.2.2.2.2.1
lemma c_c010p : ckA 7 0 1 3 5 true 23 0x4116320631004215320432042105310321043100310641903200420631103120313032142115415531132114311 (.X 30 0x65400065000061400010000065800161000065400065000064c00044c000308000c38000e28001024001044001244001034000f34000e34000c1c000b1c000a1c00091c00081c0006140001140004000003000002000001000 13 15 16 (.L 9 0x91c000c1c000a1c001024000c38000e28001034000e34000f340 7 9) (.L 18 0x91c000a1c00081c001024000e28000220200200001044000e44000100001244000114001548300654000614000650000f50200f340 7 9)) = true := g_8.2.2.2.2.2.2.2.1
lemma c_c011m : ckA 8 0 1 4 6 false 32 0x64210520041074116420042074213511341142115210041205105411641154215211352164103510341065145410042174200521751874100413421054203420 (.X 42 0x1d50001c5000146800146400144c00154c001e50001e54001f4000153000027400183c000f1800022c001e50001d50001c50001b04000d2800026800146800146400174800184800175800085800154c00144c001244001038000f38000d24000c24000b24000a2400080c00070c00060c00050c00040c0002000001000 17 18 18 (.L 18 0x1d5000146800027400026800022c000b24000d2400043430040c00080c00060c000858000f1800175800183c0017480018480012440 20 29) (.L 22 0x40c00070c00060c000d10200d24001b1c201b04000f18000b24000100000f3800022c000200001038000268001f4000146800197c301464001c500011702012440 3 4)) = true := g_8.2.2.2.2.2.2.2.2.1
lemma c_c011p : ckA 8 0 1 4 6 true 29 0x74206420042075197411741005203520521004120410051142105420342035115211052164116515041304214211541134113410641035105410 (.X 39 0x81c001c2000085c00082c000c2c000510001c20001120000340001a40001b3c00153c001a4c00194c00164c00184c00085c001650001550000150001048001348001130000d30001038000f38000d14000a1400082c000c2c000a2400052400081c00061c0006100005100003000002000001000 0 2 19 (.L 11 0x1a4c00134800164c001a400010480016500003400001500003000001000002000 19 26) (.L 21 0x164c001a4c00184c001650001a40000a60200a1400155000103800051000153c000f38000610001b3c00061c001c6c301c2000081c00085c00025c2002000 19 22)) = true := g_8.2.2.2.2.2.2.2.2.2.1
lemma c_c012m : ckA 9 8 1 5 7 false 38 0x35114511461145205211451046108618052165107614751035104621752165218510652075203520621036105210062085118521061005200510051205138520651175110621361136216211 (.X 45 0xd20000c20000a20000920000e20000b20000e44000b44001140002194002414002314002250002174000e44000b44002070001f40301f70001c6c001e1c00031c001d1c001c68001b6800193c00185800175800075400144c000f28000f48001140000f24000e20000d20000c20000b20000a200009200007180005100003000002000001000 4 5 21 (.L 21 0xa20000920000f28000f2400193c002064302070001c68001568300754001d1c00031c0021740003000021940002000024943024140023083023140005100 8 10) (.L 25 0x31c000754000718000300001a54201c6800131820144c00010000207000225000180430185800198020193c001288200f48001758000f28000c5c300c20000a20000d200004342005100 7 3)) = true := g_8.2.2.2.2.2.2.2.2.2.2.1
lemma c_c012p : ckA 9 8 1 5 7 true 35 0x75204620062085116520452052113511361005103510352052100520621036208520052185100621061105136211051286193611461145114510461065107510751165117615 (.X 39 0x1234001134001034000f34000e34001e88002050001e84001c4400202c00192c001f2c001e74001c6c001468001958001858001758000b5400165400144c000c3c000c38001234001134001034000f34000e34000c24000b2800082430080400020400011c00061000051000040c0002000001000 3 4 22 (.L 24 0x202c000b54001f2c00205000165400027c20020400144c00175800011c00214c301e84001d5c301e74001b1c201c6c001e88001c4400128830123400113400103400034020040c0 11 32) (.L 13 0x192c000b5400202c00195800165400205000185800146800066030061000056830051000040c0 11 25)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c020m : ckA 8 1 2 4 6 false 29 0x64310430042074314321143104221420143043200520152005301530532005317420043154311531532154217421642164205420652404237528 (.X 30 0x1618000a7000166c00166800076000166400164800161800185c00164000040c00154c00144c00034c001148301138000f40300f38000338000d04000c04000b04000a200007200009200007140006140004080003080001000 5 6 21 (.L 20 0xc04000b04000d0400043020040c00172c30185c00093430092000034c000a60000a2000144c000a70001b5020166c0019703016640016180006140 1 12) (.L 20 0x166800166c00156830154c00146c30144c00034c00040c000c10300c04000b04000d0400172c30185c0009343009200007600007200007140006140 26 22)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c020p : ckA 8 1 2 4 6 true 29 0x74210430053004201431153115210431742005317430052104231530432153216525642154210422752964305430532064201430142054204320 (.X 33 0x1240001540001440001340001140000c2c001c24001b24001a24001924000e6000174c300d5c001644300d58001540001440001340001240001140000f14000e28000d28000c28000b280009200005180007180005040004040003000002000001000 1 4 18 (.L 12 0x1a24001b24001924000f68300f1400036c3003000002643002000005040001000004040 9 26) (.L 21 0x1c24001a24001b24000b70200b28000f68300f1400036c300300000e28000518000600000e6000071800156020154000121c3012400014400004502004040 9 28)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c021m : ckA 9 1 2 5 7 false 38 0x16304520462045306520752076241520752175316521452185210630052065307530062063201620532015306531462116314631632105300522853153211531862806318520853005310523 (.X 44 0x1924000928000920001724000950001250301348001824002560301394001190002484000e6c00138c00218c00118800225800218000217c00207c001178001b74001c3c000768001b68001924001824001724001654000950001348001140000f30000e2c000d2c000c2c0009280009200007180005000004000003000002000001000 9 25 9 (.L 22 0x30000020000040000200c202180001508201654000d10300d2c002484002258000c2c001190001188000f30001140001c3c000a402009280008703009200019240 0 3) (.L 24 0x1724000928001e5c301178001028301140001190002484002180000380300300000400000100000d10300d2c000604300718000e2c000768000e6c001b68001b740019743019240 9 23)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c021p : ckA 9 1 2 5 7 true 35 0x16301621862905200630753015204530532015306530632046301631632146218530063185200621053075217625153153216521452105228521452046206520752005230531 (.X 41 0x1004000100001204001104000f0400092000225c00213c30148400186c00201c001f1c001e1c001874000934001710001c68001b68000568001a6400185800175800154430145400144c00094c001204001104001004000f04000738000930000d30000a2c000a2000092000071800050c00040c0003080001000 2 3 22 (.L 24 0x738001e1c000718001938301a6400227830225c000d18200934001b6800175800092000186c001858000a20001874000a2c00127430120400002c2001000010040002402003080 14 7) (.L 14 0x1f1c000738001e1c001c7c301c68001938301a6400227830225c00056800171000050c00040c0003080 7 31)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c022m : ckA 10 17 2 6 8 false 44 0x17301720972807315721962016319630863156200730063096316321462106205630163046204630732056214731472173211731072047205720632016207620862087247621862106229621763086300623063176315731 (.X 44 0x201c001f1c00077000071800211c000744002b84302b5c002a44302a5c0003a40003a000099c000398001e94000390002304000c8800211c00201c001f1c001e74000770001b14001a3800193800183800174000095800154c001350001348000744000c2c000f40300c3c000e34000c28000b280009200007180005100003080001000 8 9 24 (.L 25 0x201c000770001a80301a38000d70300e34001938002264300c88000c2c00262c3003980003a00003080012a0301348002508301e94001350001e7400275030099c0016743009580009200 7 32) (.L 27 0x3980003900003a0000b98200c2c0004902005100012a0301348000c88001b1400154c00198820193800186c201838000054300100001a3800230400206820201c001f8c301f1c0007180008182009200 38 3)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c022p : ckA 10 17 2 6 8 true 41 0x7300620962146210721972986209630562057308630762057200731962063211631472047305621572116304620763056307320173006220630162006230631632046308621762187251731472117217321 (.X 44 0xa84000a68000a24000a6c00242800036c300300000190300100000200002834002734002634001994002428000d8c002274000a84001d8000117c001178001d70000a6c000a6800196000173c00163c000614001514001408301414001320001220001140000f38000d3000082c000a2400081c0006100005100003000002000001000 29 34 24 (.L 16 0xd30002734002834001330301320000b9c30082c000ea0300f3800122000173c002048301d80001c5c301d700022740 12 13) (.L 27 0x2834000d30002634000ea0300f3800133030132000069820061400163c00081c001514001f5830117c00101c301140002554201994001178001960002178300a84000960200a24000a680022682022740 13 40)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_9 :
    ckA 7 16 0 2 5 false 18 0x621163086201020362000202420131012101320132114211420031002100320053044300 (.X 26 0xa38000938000e34000534200508000308000c0c000a38000938000c44000e40000c3c000c10000a1c000e34000c0c000b20000a200009200005000007180005080004080003080000080001003 6 7 12 (.L 5 0xa38000938000a1c00091c0007180 14 10) (.L 10 0xa38000938000a20000920000b20000f2c300c3c000c440006442007180 14 10)) = true ∧
    ckA 7 16 0 2 5 true 18 0x630942103210020262016200621002032101420131013201310021004200320053054301 (.X 25 0x538000e10000e34000834200818000918000538000e10000e4400053c00103c000e34000c28000b28000928000a1c0008000009180008180007180000180005080004080003080001003 2 3 13 (.L 5 0x538000e100005080004080003080 14 5) (.L 10 0x538000e1000053c00043c00103c000b40300b28000c280003302003080 14 5)) = true ∧
    ckA 8 32 0 3 6 false 27 0x231073107300241141014310531031007311740823005300430043115311730124000302410003033101240153012301430164045400 (.X 42 0x764000758000718000760000f60200f3800103800136800134000132400122400092c000920000a20001368001568000764001340000d5c000f00000760000758000558001758001550001324001224000744001038000a38000f38000038000d3000092c000a200009200007180003180005080004080003080001003 2 4 16 (.L 15 0x764000758001464201550001758001568000d5c001368000d3000132400123030122400092c00042c2004080 25 7) (.L 7 0x7580007180005580003180005080003080004080 22 7)) = true ∧
    ckA 8 32 0 3 6 true 24 0x740931004101731073007301240103024100230103033101530143012300530024004300241053102310431064055401 (.X 37 0x105800103c001048000b48200b28000e28000e30001434001334000d30001534001544001740000958000358001058001534001434001334001048000e28001128000b2800053c00103c00073c000e30000d30000b00000a000009180008180007180005080004080003080001003 2 4 16 (.L 7 0x103c00105800053c0003580005080003080004080 15 16) (.L 12 0x105800103c00095800073c0009180007180008180013203013340014340004502004080 22 16)) = true ∧
    ckA 9 68 0 4 7 false 30 0x640124012501241124003401641135112511410084018411040254013501541134113400640035005400510025004101840051018508040375046500 (.X 40 0x608000408000508000b14200b24000c2400193020195000144400134400124400084400081c001074000670001b10000668000b00001950001060000e5c000e5800045400084400144400134400124400103c000e34000c24000b24000a1c300a2400002400081c0006080005080004080003080001003 17 18 3 (.L 12 0x608000408000670001b10001870301060000f6c30103c0010740013743013440012440 2 6) (.L 11 0x408000608000454000668001654300e58000d68300e34000e5c00125c3012440 2 4)) = true ∧
    ckA 9 68 0 4 7 true 30 0x240024108509410084013500340024014101540064003401510125013501840004038410040225102500510035106410341054106401540175056501 (.X 39 0x1a2c000b2000192c000364200308001208001648201654000d38000d30000d54000d44001d68001c68001b2c001a2c00192c00146000145c000d5400165400144c000308001208001044000d44000f4030023c000d38000d30000b20000a200009200007100006100005100003000002000001003 4 6 18 (.L 9 0xb20001a2c000a20001c680007283007100005703005100006100 8 11) (.L 14 0xb20001a2c000920001d6800182430146000177430145c00144c000e4c300d38000d300006302006100 8 11)) = true ∧
    ckA 8 32 1 3 6 false 24 0x731173210320041004207418042103120310531143113210421053104310731053214211432132110313032164145410 (.X 29 0x154000103c00174000164000144000154000134000153000142c00132c00034800034400064400103c000c3c000028000434000e34000634000c24000b24000024000a240003200007140006140004080003080001003 5 7 16 (.L 18 0x308000344000320000408000644000a20200a24000434000634000c24000e34000c3c00173830174000103c0016400007582007140 2 3) (.L 15 0x154000103c001530000c3c000c24000a240008283003200003080003440004080006440004140006140007140 16 21)) = true ∧
    ckA 8 32 1 3 6 true 24 0x731104207419042104117320532043204210031042110321321103123210032003137310431153114310531064155411 (.X 29 0x748000718001728000730000f58000a58000a54000750000d5000074c000d4c000748000f40001140000f0c000a38000324000e24000d14000c2c00052c000510000a200009200007180005000004000003080001003 2 3 15 (.L 18 0x1728000a58000a2000045c200510000f5800092000052c000f40001024000c2c0011400007300012443007480007180002182003080 10 23) (.L 9 0xa58000a38000a20000f58000e24000920000f0c0003240003080 22 10)) = true ∧
    ckA 9 64 1 4 7 false 33 0x351034105421642164200410051084113411521005205410641035218421542034204210041204208420841085180521641154115211351142110413042175146510 (.X 44 0x1b38001938000e48000e34001a38000e5800176800175800205c001768002054001f54000054001810001f3c001b3c001e4c001e74001c44001b38001a3800193800181c001758000e58000050001550001318000918000e48000f40001140000f34000e34000c0c000b0c000a0c00090c0007200007140006140004080003080001003 8 7 18 (.L 18 0x1b38000e34001b3c000f34001f3c001f54001550000b50300b0c00030800090c00040800091800181000061400181c0007140007200 14 27) (.L 22 0x90c000b0c000c0c00091800142c201550001c30201c44001318001f54001140001e4c001f3c000f40001e74000f34001274300e48000e340019380008642007200 3 9)) = true ∧
    ckA 9 64 1 4 7 true 30 0x351042115210341004210511052184105211341135113420642035205420541064104210041384206411541104200520851904108411041275156511 (.X 39 0x162c000b2800192c00182c00172c00073000066c000c48001560001b74001d38001970001470001b4000155c000c68000e6800192c00182c00172c00162c00154c00142000092000132000123c00113c00103c000e34000c10000b280009000008000007080006080005080004080003080001003 13 14 19 (.L 21 0x30800070800060800090c20092000073000066c001420000c48001b4000147000123c00103c00197000113c00192c000a44300b2800162c000d58200e340 2 3) (.L 11 0x60800070800040800066c000730000c10001b74000c68001d38000e68000e340 2 6)) = true ∧
    ckA 10 136 1 5 8 false 39 0x361046103510462136213611521035205211351195100521961805100520061095119521752045106521752165204520651075107511461145116511621106216210051206200513952086147610 (.X 45 0x191400181400161400151400171400051000065c000610002618002064002598300e9400209000206000065c001b7800128c00222000212000207c001e74000e34001c0c001b0c001a0c001914001814001714001614001514001050000e4c00124400103c000e00000d00000c24000b24000a2400081c00031c0006100005100003080001003 9 12 21 (.L 25 0x1c0c00030800031c000d70200e3400140820105000081c000e4c00103c00222000244c202090001f3c20207c00238830128c002060001244001814001544301514001614000c58200c240 3 28) (.L 21 0x1914001814002064002060002090001390300e4c000e34001c34301c0c00031c001b0c00081c001b78002120001e74000b84300b24000a74300a24000c240 5 25)) = true ∧
    ckA 10 136 1 5 8 true 36 0x462006203520051036100611961995103611461145117520951175107511651105120520621036200521351152116520452052103510621106214510051395206510461086157611 (.X 40 0x51000053c00057000051c00081c002244000c8c00224c001380001e1400212800202800117c00053c001e20001b20001374000570001a6c301a50001950001550000c6000135c00160c001500001400001348000a48001140000f34000e34000c2c000a2400051c00081c0003180005100003080001003 3 22 22 (.L 13 0x138000134800224c002028000a48002244000a2400117c00062430031800027c30030800160c0 32 19) (.L 24 0x135c00224c00134800155c201550002244000a48001950001140002128000e64200e34002340300c8c000b84300c2c000f34000c6000053c00046030051000057000167020160c0 23 19)) = true ∧
    ckA 9 65 2 4 7 false 30 0x642114200420143084211531043105316431532154318420042385280530153005201520843104220430542114314321532043206420542075246520 (.X 32 0xa64000a2c000a24001d20000850000470001b28000d28000f28000468000a6400146000174400164400154c00144c001148001140000300000e3c300538000c34300530000a2c000a240008180007180005080004080003080000080001003 2 3 18 (.L 8 0x1b28000a24001c6c300470001a243004680004080003080 10 27) (.X 5 0x17440016440011480003482003080 6 7 6 (.L 14 0xa64000a2c001d64201d2000152c20154c00085000144c00146000166020164400174400075c3007180 25 10) (.L 9 0xa64000a2c001d64201d2000152c20154c0008180013180007180 25 10))) = true ∧
    ckA 9 65 2 4 7 true 30 0x643014315430153053208421852905300420143014204320153184300531842004310423052115215420642004220430432153216421542175256521 (.X 33 0xe30000d30001030000f30001b74000570001b64001a6400096400181c00171c00161c00075400094800144800134800113c301110001030000f30000e30000d30000c2c000a2c3004280009200003000007180005080004080003080000080001003 8 9 18 (.L 21 0x161c00071800181c001a58301a64001418301448000360200308001b64001b48000508001b74000570001074301030000d70200d30000e300008382009200 7 22) (.L 12 0x161c000718000754001a58301a640014183014480013543013480009640009480009200 7 22)) = true ∧
    ckA 10 129 2 5 8 false 39 0x962806310531163163211620953046316531753175306530462175216521462075206520452115315321453045201530152053200523952063201630062005200530953106309521052286247620 (.X 46 0x708000608000508000308000808000408002120300a84000910300a24002630002530002430000a5c001f88001a88002388000a84000c80001f78000058001e7400116c001c6c001460001a60001960001754001054000054001654001448001348001134001034000f34000e34000c2c000a240008080007080006080005080004080003080001003 13 15 6 (.L 24 0x508000308001d14201e7400190c201960001f78001a60001f88001a8800238800258c202530000c80000c2c001c80201c6c00162c20165400116c001054001134001034000f340 2 5) (.L 24 0xc2c00243000253000162c201654001390301348002394302388001054001448001a88001034001460001a60000e34001960000738200708000364300308000608000f18300f340 11 12)) = true ∧
    ckA 10 129 2 5 8 true 36 0x162116310530063015301520163045214530753095200621063195305321153165304630962905230531632146215320052005229521652175216320752045204620652086257621 (.X 41 0x164000103c00194000184000174000236030233800225c302238000a84000a80001f30001b30001e30000674001570000870001b4c001368001940001840001740001640001550000648001348000a4400103c000e34000834000800000c10000a2c000a2400081c00001c00060c0005080004080003080001003 2 5 21 (.L 14 0xa84000a2c000a80001f84301f30001e2c301e30001d80300674000c1000060c0004080003080005080 33 10) (.L 24 0xa84000a80000a24001f84301f30001d8030067400072420081c001b30000648000870001b4c001348001570001368001550001668301640000f5020103c0019400005642005080 33 10)) = true ∧
    ckA 11 273 2 6 9 false 45 0xa631a62107308630a7280631a62056214621163163210731573157214630462016207621862176305630763186310630632016300623a63006220620473147211731732107201720173073205620862047205720762097248720 (.X 45 0x105400103c0010b00010ac0010a80008a830081c0010b00010ac0010280010a80019a4002848002748002648001b9400248800238800128400205c001b7c001478001474001470001b6800050000196000175800105400144c00124400103c000e2c000d2c000c2c00092830091c00041c00081c0006080005080003103003080000080001003 19 20 6 (.L 27 0x274800128400264800239c302388000c84300c2c000598200508002488000d2c000608002590301b94001f34301b7c001d18201474001b68001470002b683010ac000f7020103c00105400135430144c0 18 39) (.L 28 0x10b00010ac0016b0201758001aac201b6800205c001b7c000e80200e2c000d7c200d2c000c2c0021302012840012440026480029442019a4000598200508001960000608001e60201478001d1820147400144c0 44 16)) = true ∧
    ckA 11 273 2 6 9 true 42 0x631072107300620073146301721732117315730a72956304720a6214620473076308630a62006220630462116207320173063211631472157218621562176216320163057205620762086200623a63097258721 (.X 44 0x35c00030800290c0003a00003940023a030228c00219430228400290c0003a0002758002658000c0000039400099000223800228c00228400206400167c001978001d4800167000096c00126800196000035c00165400144000094c00124400103c000d38300d28000c28000b2800002800092000051c0005180005100003080001003 4 5 24 (.L 27 0x1670002758001654000c70200c2800119c301244000854300920000b2800126800099000142c201440002068302064001e9030197800103c00196000293c20290c00026030030800035c00045c2005100 28 22) (.L 16 0x275800265800165400119c30124400139830094c000854300920001d4800096c00077430051c00066c3005180005100 22 39)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c100m : ckA 7 16 0 2 5 false 18 0x621163086201020362000202420131012101320132114211420031002100320053044300 (.X 26 0xa38000938000e34000534200508000308000c0c000a38000938000c44000e40000c3c000c10000a1c000e34000c0c000b20000a200009200005000007180005080004080003080000080001003 6 7 12 (.L 5 0xa38000938000a1c00091c0007180 14 10) (.L 10 0xa38000938000a20000920000b20000f2c300c3c000c440006442007180 14 10)) = true := g_9.1
lemma c_c100p : ckA 7 16 0 2 5 true 18 0x630942103210020262016200621002032101420131013201310021004200320053054301 (.X 25 0x538000e10000e34000834200818000918000538000e10000e4400053c00103c000e34000c28000b28000928000a1c0008000009180008180007180000180005080004080003080001003 2 3 13 (.L 5 0x538000e100005080004080003080 14 5) (.L 10 0x538000e1000053c00043c00103c000b40300b28000c280003302003080 14 5)) = true := g_9.2.1
lemma c_c101m : ckA 8 32 0 3 6 false 27 0x231073107300241141014310531031007311740823005300430043115311730124000302410003033101240153012301430164045400 (.X 42 0x764000758000718000760000f60200f3800103800136800134000132400122400092c000920000a20001368001568000764001340000d5c000f00000760000758000558001758001550001324001224000744001038000a38000f38000038000d3000092c000a200009200007180003180005080004080003080001003 2 4 16 (.L 15 0x764000758001464201550001758001568000d5c001368000d3000132400123030122400092c00042c2004080 25 7) (.L 7 0x7580007180005580003180005080003080004080 22 7)) = true := g_9.2.2.1
lemma c_c101p : ckA 8 32 0 3 6 true 24 0x740931004101731073007301240103024100230103033101530143012300530024004300241053102310431064055401 (.X 37 0x105800103c001048000b48200b28000e28000e30001434001334000d30001534001544001740000958000358001058001534001434001334001048000e28001128000b2800053c00103c00073c000e30000d30000b00000a000009180008180007180005080004080003080001003 2 4 16 (.L 7 0x103c00105800053c0003580005080003080004080 15 16) (.L 12 0x105800103c00095800073c0009180007180008180013203013340014340004502004080 22 16)) = true := g_9.2.2.2.1
lemma c_c102m : ckA 9 68 0 4 7 false 30 0x640124012501241124003401641135112511410084018411040254013501541134113400640035005400510025004101840051018508040375046500 (.X 40 0x608000408000508000b14200b24000c2400193020195000144400134400124400084400081c001074000670001b10000668000b00001950001060000e5c000e5800045400084400144400134400124400103c000e34000c24000b24000a1c300a2400002400081c0006080005080004080003080001003 17 18 3 (.L 12 0x608000408000670001b10001870301060000f6c30103c0010740013743013440012440 2 6) (.L 11 0x408000608000454000668001654300e58000d68300e34000e5c00125c3012440 2 4)) = true := g_9.2.2.2.2.1
lemma c_c102p : ckA 9 68 0 4 7 true 30 0x240024108509410084013500340024014101540064003401510125013501840004038410040225102500510035106410341054106401540175056501 (.X 39 0x1a2c000b2000192c000364200308001208001648201654000d38000d30000d54000d44001d68001c68001b2c001a2c00192c00146000145c000d5400165400144c000308001208001044000d44000f4030023c000d38000d30000b20000a200009200007100006100005100003000002000001003 4 6 18 (.L 9 0xb20001a2c000a20001c680007283007100005703005100006100 8 11) (.L 14 0xb20001a2c000920001d6800182430146000177430145c00144c000e4c300d38000d300006302006100 8 11)) = true := g_9.2.2.2.2.2.1
lemma c_c110m : ckA 8 32 1 3 6 false 24 0x731173210320041004207418042103120310531143113210421053104310731053214211432132110313032164145410 (.X 29 0x154000103c00174000164000144000154000134000153000142c00132c00034800034400064400103c000c3c000028000434000e34000634000c24000b24000024000a240003200007140006140004080003080001003 5 7 16 (.L 18 0x308000344000320000408000644000a20200a24000434000634000c24000e34000c3c00173830174000103c0016400007582007140 2 3) (.L 15 0x154000103c001530000c3c000c24000a240008283003200003080003440004080006440004140006140007140 16 21)) = true := g_9.2.2.2.2.2.2.1
lemma c_c110p : ckA 8 32 1 3 6 true 24 0x731104207419042104117320532043204210031042110321321103123210032003137310431153114310531064155411 (.X 29 0x748000718001728000730000f58000a58000a54000750000d5000074c000d4c000748000f40001140000f0c000a38000324000e24000d14000c2c00052c000510000a200009200007180005000004000003080001003 2 3 15 (.L 18 0x1728000a58000a2000045c200510000f5800092000052c000f40001024000c2c0011400007300012443007480007180002182003080 10 23) (.L 9 0xa58000a38000a20000f58000e24000920000f0c0003240003080 22 10)) = true := g_9.2.2.2.2.2.2.2.1
lemma c_c111m : ckA 9 64 1 4 7 false 33 0x351034105421642164200410051084113411521005205410641035218421542034204210041204208420841085180521641154115211351142110413042175146510 (.X 44 0x1b38001938000e48000e34001a38000e5800176800175800205c001768002054001f54000054001810001f3c001b3c001e4c001e74001c44001b38001a3800193800181c001758000e58000050001550001318000918000e48000f40001140000f34000e34000c0c000b0c000a0c00090c0007200007140006140004080003080001003 8 7 18 (.L 18 0x1b38000e34001b3c000f34001f3c001f54001550000b50300b0c00030800090c00040800091800181000061400181c0007140007200 14 27) (.L 22 0x90c000b0c000c0c00091800142c201550001c30201c44001318001f54001140001e4c001f3c000f40001e74000f34001274300e48000e340019380008642007200 3 9)) = true := g_9.2.2.2.2.2.2.2.2.1
lemma c_c111p : ckA 9 64 1 4 7 true 30 0x351042115210341004210511052184105211341135113420642035205420541064104210041384206411541104200520851904108411041275156511 (.X 39 0x162c000b2800192c00182c00172c00073000066c000c48001560001b74001d38001970001470001b4000155c000c68000e6800192c00182c00172c00162c00154c00142000092000132000123c00113c00103c000e34000c10000b280009000008000007080006080005080004080003080001003 13 14 19 (.L 21 0x30800070800060800090c20092000073000066c001420000c48001b4000147000123c00103c00197000113c00192c000a44300b2800162c000d58200e340 2 3) (.L 11 0x60800070800040800066c000730000c10001b74000c68001d38000e68000e340 2 6)) = true := g_9.2.2.2.2.2.2.2.2.2.1
lemma c_c112m : ckA 10 136 1 5 8 false 39 0x361046103510462136213611521035205211351195100521961805100520061095119521752045106521752165204520651075107511461145116511621106216210051206200513952086147610 (.X 45 0x191400181400161400151400171400051000065c000610002618002064002598300e9400209000206000065c001b7800128c00222000212000207c001e74000e34001c0c001b0c001a0c001914001814001714001614001514001050000e4c00124400103c000e00000d00000c24000b24000a2400081c00031c0006100005100003080001003 9 12 21 (.L 25 0x1c0c00030800031c000d70200e3400140820105000081c000e4c00103c00222000244c202090001f3c20207c00238830128c002060001244001814001544301514001614000c58200c240 3 28) (.L 21 0x1914001814002064002060002090001390300e4c000e34001c34301c0c00031c001b0c00081c001b78002120001e74000b84300b24000a74300a24000c240 5 25)) = true := g_9.2.2.2.2.2.2.2.2.2.2.1
lemma c_c112p : ckA 10 136 1 5 8 true 36 0x462006203520051036100611961995103611461145117520951175107511651105120520621036200521351152116520452052103510621106214510051395206510461086157611 (.X 40 0x51000053c00057000051c00081c002244000c8c00224c001380001e1400212800202800117c00053c001e20001b20001374000570001a6c301a50001950001550000c6000135c00160c001500001400001348000a48001140000f34000e34000c2c000a2400051c00081c0003180005100003080001003 3 22 22 (.L 13 0x138000134800224c002028000a48002244000a2400117c00062430031800027c30030800160c0 32 19) (.L 24 0x135c00224c00134800155c201550002244000a48001950001140002128000e64200e34002340300c8c000b84300c2c000f34000c6000053c00046030051000057000167020160c0 23 19)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c120m : ckA 9 65 2 4 7 false 30 0x642114200420143084211531043105316431532154318420042385280530153005201520843104220430542114314321532043206420542075246520 (.X 32 0xa64000a2c000a24001d20000850000470001b28000d28000f28000468000a6400146000174400164400154c00144c001148001140000300000e3c300538000c34300530000a2c000a240008180007180005080004080003080000080001003 2 3 18 (.L 8 0x1b28000a24001c6c300470001a243004680004080003080 10 27) (.X 5 0x17440016440011480003482003080 6 7 6 (.L 14 0xa64000a2c001d64201d2000152c20154c00085000144c00146000166020164400174400075c3007180 25 10) (.L 9 0xa64000a2c001d64201d2000152c20154c0008180013180007180 25 10))) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c120p : ckA 9 65 2 4 7 true 30 0x643014315430153053208421852905300420143014204320153184300531842004310423052115215420642004220430432153216421542175256521 (.X 33 0xe30000d30001030000f30001b74000570001b64001a6400096400181c00171c00161c00075400094800144800134800113c301110001030000f30000e30000d30000c2c000a2c3004280009200003000007180005080004080003080000080001003 8 9 18 (.L 21 0x161c00071800181c001a58301a64001418301448000360200308001b64001b48000508001b74000570001074301030000d70200d30000e300008382009200 7 22) (.L 12 0x161c000718000754001a58301a640014183014480013543013480009640009480009200 7 22)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c121m : ckA 10 129 2 5 8 false 39 0x962806310531163163211620953046316531753175306530462175216521462075206520452115315321453045201530152053200523952063201630062005200530953106309521052286247620 (.X 46 0x708000608000508000308000808000408002120300a84000910300a24002630002530002430000a5c001f88001a88002388000a84000c80001f78000058001e7400116c001c6c001460001a60001960001754001054000054001654001448001348001134001034000f34000e34000c2c000a240008080007080006080005080004080003080001003 13 15 6 (.L 24 0x508000308001d14201e7400190c201960001f78001a60001f88001a8800238800258c202530000c80000c2c001c80201c6c00162c20165400116c001054001134001034000f340 2 5) (.L 24 0xc2c00243000253000162c201654001390301348002394302388001054001448001a88001034001460001a60000e34001960000738200708000364300308000608000f18300f340 11 12)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c121p : ckA 10 129 2 5 8 true 36 0x162116310530063015301520163045214530753095200621063195305321153165304630962905230531632146215320052005229521652175216320752045204620652086257621 (.X 41 0x164000103c00194000184000174000236030233800225c302238000a84000a80001f30001b30001e30000674001570000870001b4c001368001940001840001740001640001550000648001348000a4400103c000e34000834000800000c10000a2c000a2400081c00001c00060c0005080004080003080001003 2 5 21 (.L 14 0xa84000a2c000a80001f84301f30001e2c301e30001d80300674000c1000060c0004080003080005080 33 10) (.L 24 0xa84000a80000a24001f84301f30001d8030067400072420081c001b30000648000870001b4c001348001570001368001550001668301640000f5020103c0019400005642005080 33 10)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c122m : ckA 11 273 2 6 9 false 45 0xa631a62107308630a7280631a62056214621163163210731573157214630462016207621862176305630763186310630632016300623a63006220620473147211731732107201720173073205620862047205720762097248720 (.X 45 0x105400103c0010b00010ac0010a80008a830081c0010b00010ac0010280010a80019a4002848002748002648001b9400248800238800128400205c001b7c001478001474001470001b6800050000196000175800105400144c00124400103c000e2c000d2c000c2c00092830091c00041c00081c0006080005080003103003080000080001003 19 20 6 (.L 27 0x274800128400264800239c302388000c84300c2c000598200508002488000d2c000608002590301b94001f34301b7c001d18201474001b68001470002b683010ac000f7020103c00105400135430144c0 18 39) (.L 28 0x10b00010ac0016b0201758001aac201b6800205c001b7c000e80200e2c000d7c200d2c000c2c0021302012840012440026480029442019a4000598200508001960000608001e60201478001d1820147400144c0 44 16)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c122p : ckA 11 273 2 6 9 true 42 0x631072107300620073146301721732117315730a72956304720a6214620473076308630a62006220630462116207320173063211631472157218621562176216320163057205620762086200623a63097258721 (.X 44 0x35c00030800290c0003a00003940023a030228c00219430228400290c0003a0002758002658000c0000039400099000223800228c00228400206400167c001978001d4800167000096c00126800196000035c00165400144000094c00124400103c000d38300d28000c28000b2800002800092000051c0005180005100003080001003 4 5 24 (.L 27 0x1670002758001654000c70200c2800119c301244000854300920000b2800126800099000142c201440002068302064001e9030197800103c00196000293c20290c00026030030800035c00045c2005100 28 22) (.L 16 0x275800265800165400119c30124400139830094c000854300920001d4800096c00077430051c00066c3005180005100 22 39)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_10 :
    ckA 7 32 0 2 4 false 18 0x621162010203620002024201310121013201321142114200310021004304320053086300 (.X 26 0xb3c000a3c000f38000638200608000408000d10000b3c000a3c000d44000f00000d40000d14000b20000f38000d10000c24000b24000a2400060c00081c0006080005080004080003080001002 7 8 12 (.L 5 0xb3c000a3c000b20000a2000081c0 15 11) (.L 10 0xb3c000a3c000b24000a24000c24001030300d40000d4400074420081c0 15 11)) = true ∧
    ckA 7 32 0 2 4 true 18 0x421032100202620162006210020321014201310143053201310021004200320053096301 (.X 25 0x53c000f10000f38000938200918000a1800053c000f10000f00000540001140000f38000d2c000c2c000a2c000b2000091c000a180009180008180007180005080004080003080001002 2 3 13 (.L 5 0x53c000f100005080004080003080 15 5) (.L 10 0x53c000f10000540000440001140000c44300c2c000d2c0003342003080 15 5)) = true ∧
    ckA 8 64 0 3 5 false 27 0x231073107300241141014310531031007311230053005404430043115311730124000302410003033101240153012301430164087400 (.X 42 0x76400075800071800076000106020103800113800136800134400132400122400092c000920000a20001368001568000764001344000d5c00103c000760000758000558001758001550001324001224000700001138000a38001038000f38000d3000092c000a200009200007180003180005080004080003080001002 2 4 16 (.L 15 0x764000758001464201550001758001568000d5c001368000d3000132400123030122400092c00042c2004080 25 7) (.L 7 0x7580007180005580003180005080003080004080 22 7)) = true ∧
    ckA 8 64 0 3 5 true 24 0x310041017310730073012401030241002301030331015301430154052300530024004300241053102310431064097401 (.X 37 0x115c00114000114c000c4c200c2c000f2c000f34001538001438000e3400163800164800004400095c00035c00115c00163800153800143800114c000f2c00122c000c2c000540001140000740000f34000e34000c28000b280009180008180007180005080004080003080001002 2 4 16 (.L 7 0x114000115c00054000035c0005080003080004080 16 17) (.L 12 0x115c00114000095c0007400009180007180008180014203014380015380004542004080 23 17)) = true ∧
    ckA 9 132 0 4 6 false 33 0x340064013401250035006410841151008401641135115411541034108410840025010403510125115401350141012401540064006504241004024100240075088500 (.X 43 0xa3c00123c000f3800113c00074420081c00088000050c00028020030800181000040c001a10001910001d64000880001f30001e30001c7430087000146c001a1000191000181000175400165400144c000a3c00123c00003c00113c001038000f38000e34000c2c00081c000a2400081800071800050c00040c0003080001002 4 24 20 (.L 15 0xf3800123c000e34001b4820146c00163430165400144c00175400054c20050c001a5c301a1000040c0018100 14 15) (.L 11 0xa3c000f38000a24001038001e24301e30000b40300c2c001f3000187c3018100 15 10)) = true ∧
    ckA 9 132 0 4 6 true 30 0x240024104100840135003400240141015400640034015101250135018400040384100402251025005100351064103410541064015401650575098501 (.X 39 0x1b30000c24001a3000046820040c00130c00174c201758000e3c000e34000e58000e48001d6c001c6c000030001b30001a30001564001560000e5800175800155000040c00130c001148000e48001044300340000e3c000e34000c24000b24000a240008140007140006140004080003080001002 5 7 18 (.L 9 0xc24001b30000b24001c6c00082c3008140006703006140007140 9 12) (.L 14 0xc24001b30000a24001d6c001928301564001874301560001550000f50300e3c000e340007342007140 9 12)) = true ∧
    ckA 8 64 1 3 5 false 24 0x731173210320041004200421031203105311431132104210541453104310731053214211432132110313032164187410 (.X 29 0x1544001140001744001644001444001544001344001534001430001330000300000348000648001140000d40000b28000438000f38000638000d24000c24000b24000a240003200007140006140004080003080001002 5 7 15 (.L 18 0x308000348000320000408000648000a20200a24000438000638000d24000f38000d4000173c3017440011400016440007582007140 2 3) (.L 15 0x1544001140001534000d40000d24000a240008283003200003080003480004080006480004140006140007140 17 21)) = true ∧
    ckA 8 64 1 3 5 true 24 0x731104200421041173205320432042100310421103213211031232100320031373104311531154154310531064197411 (.X 29 0x84c00081c00172c000834001058000b58000b00000854000e54000850000e5000084c00104400124400100c000b3c000328000f28000e18000d30000630000614000b24000a2400081c0006100005100003080001002 2 3 16 (.L 18 0x172c000b58000b2400055c200614001058000a24000630001044001128000d3000124400083400134830084c00081c00021c2003080 11 23) (.L 9 0xb58000b3c000b24001058000f28000a2400100c0003280003080 22 11)) = true ∧
    ckA 9 128 1 4 6 false 33 0x351034105421642164200410051084113411521005206514541064103521842154203420421004120420842084100521641154115211351142110413042175188510 (.X 44 0x1b34001934000d44000d30001a34000d5800176800175800205c001768002050001f50001550001810001f38001b38001e48001e74001c40001b34001a3400193400181c001758000d5800154c00144c001218000918000d44000e3c00103c000e30000d30000b0c000a0c00000c00090c0007200007140006140004080003080001002 8 7 18 (.L 18 0x1b34000d30001b38000e30001f38001f5000144c000a4c300a0c00030800090c00040800091800181000061400181c0007140007200 13 27) (.L 22 0x90c000a0c000b0c00091800132820144c001c2c201c40001218001f5000103c001e48001f38000e3c001e74000e30001174300d44000d300019340008642007200 3 9)) = true ∧
    ckA 9 128 1 4 6 true 30 0x351042115210341004210511052184105211341135113420642035205420541064104210041384206411541165150420052004108411041275198511 (.X 39 0x162c000b2800192c00182c00172c00063000056c000c48001560001b74001d38001970001470001b4000155c000c68000e6800192c00182c00172c00162c00154c00142000092000132000123c00113c00103c000e34000c10000b2800091c00081c0006080005080000080004080003080001002 13 14 19 (.L 21 0x30800060800050800090c20092000063000056c001420000c48001b4000147000123c00103c00197000113c00192c000a44300b2800162c000d58200e340 2 3) (.L 11 0x50800060800040800056c000630000c10001b74000c68001d38000e68000e340 2 5)) = true ∧
    ckA 10 264 1 5 7 false 39 0x351035115211462175117520521035204511652045200521951095200513361106216211362136104610761475104510651062106521752165114611952105200610051006209511051286189610 (.X 46 0x808000708000508000308000608000408000d18000d10000f38002098001b9000259000133400233000201c002228001d84000d1800201400207c000a78001140001d70001b60001a6000166000196000006000175400165400155000124c301238001138001038000f38000d10000c2c000a240008080007080006080005080004080003080001002 2 3 27 (.L 23 0x1660001a60001960001654001068201038002164201d84001550000f38001d7000235030233000263c202098001f7020207c000c2c00201c00082c3008080007080003080 24 22) (.L 23 0x70800050800201c002014002098000f98300f38001038001a40301a60001b60001660001b90001654002590001754001e94300a7800095c300a240022280003883003080 2 7)) = true ∧
    ckA 10 264 1 5 7 true 36 0x951035203510052175204520521135119520362065204620051352100611062162103610751045104610651062110620051005209511051245113611461176157511651186199611 (.X 37 0x178000176c00235c001754002258002158001d8000178000162c00197c001978001d7000176c00040c001a4c000c4c001960001750001628001534001434001348001138001038000f38000d18000c20000b20000020000a200009200007080005183005080004080003080001002 14 17 22 (.L 13 0xb20000a20000c2000162c001628000c4c002158001348001084301038000f48300f380011380 8 11) (.L 24 0x920000a20000c20000324200308001628000c4c000708002258001a4c001c1c201d70001e88301978001868301960001d8000197c001780001b7c30176c00235c00118c2011380 8 9)) = true ∧
    ckA 9 129 2 4 6 false 30 0x152015300531842015315431643114200431532004236420542065246421532154214320143043211431052004300420053084218431042275288520 (.X 35 0x708000608000408000308000808000508001d20301d50001c14301470001b4c001a4c00183800193800185c000c58001354001244001444000c44001300001240001140000f34000a34000e34000c2c000a240008080007080006080005080004080003080001002 13 15 19 (.L 21 0x1a4c001354001b4c001268201244000954300a2400196c301938000c44000a60001838000c2c00185c00072c20070800035c300308000408000f10200f340 19 26) (.L 19 0x608000708001618300c58000b1c300c2c000c44001244001a48301a4c001354001b4c000954300a2400196c301938000a34000e34000f340 2 6)) = true ∧
    ckA 9 129 2 4 6 true 30 0x643014315430153053208421053004201430142043201531843005318420043104230521152154206420042204304321532164216525542175298521 (.X 33 0xf34000e34001134001034001b74000670001b64001a64000a64001820000020001720000858000a4c00154c00144c001240301214001134001034000f34000e34000d30000b3030052c000a2400040c00081c0006080005080004080003080001002 9 10 18 (.L 21 0x172000081c001820001a5c301a6400151c30154c000460200408001b64001b4c000608001b74000670001174301134000e70200e34000f3400093c200a240 8 23) (.L 12 0x172000081c000858001a5c301a6400151c30154c00145830144c000a64000a4c000a240 8 23)) = true ∧
    ckA 10 257 2 5 7 false 39 0x753105319520953006316531053015311631462146316321052015301520752153200620162095210630163005230522953165215321452145307530653063204520752046207624652086289620 (.X 40 0xf4c000f38002684002540002440002340001088000d74002170000f80001f30001e6c001d6c001c6c000f68001958000a58001858000d5c000f48000f5400161800145430141c000f4c001148300744001000000f38000d2c000c2c000a2000092000071000050c0006080005080004080003080001002 22 25 6 (.L 24 0xf4c000f3800174c200d5c002638202684000d74002170001d6c001c6c001e6c00227820108800234000244000098c200920000590200508000a20000608000a580016180019580 19 15) (.L 24 0x2440001088002540000590200508001e88301e6c001f94301f30000608001d6c000c2c001618000d74000d2c001858000d5c001a60200f6800135c300f4c000f800019803019580 16 36)) = true ∧
    ckA 10 257 2 5 7 true 36 0x162116310530063015301520163045214530753095200621063195305321153165304630052305316321462153200520052295216521762575216320752045204620652086299621 (.X 41 0x164400114000194400184400174400236030233c00225c30223c000b84000b80001f34001b34001e34000674001570000970001b4c001368001944001844001744001644001550000648001348000b00001140000f38000938000920000d10000b30000b2800091c00081c00060c0005080004080003080001002 2 5 21 (.L 14 0xb84000b30000b80001f84301f34001e30301e34001d80300674000d1000060c0004080003080005080 33 11) (.L 24 0xb84000b80000b28001f84301f34001d8030067400072820091c001b34000648000970001b4c0013480015700013680015500016683016440010502011400019440005642005080 33 11)) = true ∧
    ckA 11 529 2 6 8 false 45 0xa631a621073086300631a62056214621163163210731573157214630462016207621862176305630763186310630632016300623a63006220620473147211731732107201720173073205620862047205720872476209728a720 (.X 45 0x11580011400011b00011ac0011a80009a83009200011b00011ac00112c0011a8001aa400004c00284c00274c001c9800258c00248c001388002160001c8000157c001578001574001c6c00060c001a6400185c001158001550001348001140000f30000e30000d30000a2c300a200005200009200007080006080004143004080003080001002 2 6 25 (.L 10 0x1140001158001d403015740014583015500015780007783007080006080 16 17) (.X 6 0x284c00138800134800274c00069c2006080 12 13 6 (.L 21 0x11ac001158001bac201c6c001458301550001c9800157c00259820258c00197c301a6400248c001aa400289020284c0012a4301348001388000d88300d300 43 17) (.L 13 0x11b00011ac0017b020185c001bac201c6c002160001c80000f84200f30000e80200e30000d300 44 17))) = true ∧
    ckA 11 529 2 6 8 true 42 0x63107210730062007314630172173211731573056304720a6214620473076308630a620062206304621162073201730632116314721572186215621872576216320163057205620762086200623a6309729a721 (.X 44 0x36000030800290c0003a00003940023a030228c00219430228400290c0003a000275c00265c000d2c00039400099000223c00228c002284002068001700001a7c001e4c00177400097000136c001a64000360001758001544000950001348001140000e3c300e28000d28000c28000b2800092000051c0005180005100003080001002 4 5 25 (.L 27 0x177400275c001758000d74200d2800129c301348000858300920000c2800136c00099000153020154400206c302068001f90301a7c001140001a6400294020290c0002643003080003600004602005100 29 23) (.L 16 0x275c00265c00175800129c301348001498300950000858300920001e4c00097000077830051c0006703005180005100 23 39)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c200m : ckA 7 32 0 2 4 false 18 0x621162010203620002024201310121013201321142114200310021004304320053086300 (.X 26 0xb3c000a3c000f38000638200608000408000d10000b3c000a3c000d44000f00000d40000d14000b20000f38000d10000c24000b24000a2400060c00081c0006080005080004080003080001002 7 8 12 (.L 5 0xb3c000a3c000b20000a2000081c0 15 11) (.L 10 0xb3c000a3c000b24000a24000c24001030300d40000d4400074420081c0 15 11)) = true := g_10.1
lemma c_c200p : ckA 7 32 0 2 4 true 18 0x421032100202620162006210020321014201310143053201310021004200320053096301 (.X 25 0x53c000f10000f38000938200918000a1800053c000f10000f00000540001140000f38000d2c000c2c000a2c000b2000091c000a180009180008180007180005080004080003080001002 2 3 13 (.L 5 0x53c000f100005080004080003080 15 5) (.L 10 0x53c000f10000540000440001140000c44300c2c000d2c0003342003080 15 5)) = true := g_10.2.1
lemma c_c201m : ckA 8 64 0 3 5 false 27 0x231073107300241141014310531031007311230053005404430043115311730124000302410003033101240153012301430164087400 (.X 42 0x76400075800071800076000106020103800113800136800134400132400122400092c000920000a20001368001568000764001344000d5c00103c000760000758000558001758001550001324001224000700001138000a38001038000f38000d3000092c000a200009200007180003180005080004080003080001002 2 4 16 (.L 15 0x764000758001464201550001758001568000d5c001368000d3000132400123030122400092c00042c2004080 25 7) (.L 7 0x7580007180005580003180005080003080004080 22 7)) = true := g_10.2.2.1
lemma c_c201p : ckA 8 64 0 3 5 true 24 0x310041017310730073012401030241002301030331015301430154052300530024004300241053102310431064097401 (.X 37 0x115c00114000114c000c4c200c2c000f2c000f34001538001438000e3400163800164800004400095c00035c00115c00163800153800143800114c000f2c00122c000c2c000540001140000740000f34000e34000c28000b280009180008180007180005080004080003080001002 2 4 16 (.L 7 0x114000115c00054000035c0005080003080004080 16 17) (.L 12 0x115c00114000095c0007400009180007180008180014203014380015380004542004080 23 17)) = true := g_10.2.2.2.1
lemma c_c202m : ckA 9 132 0 4 6 false 33 0x340064013401250035006410841151008401641135115411541034108410840025010403510125115401350141012401540064006504241004024100240075088500 (.X 43 0xa3c00123c000f3800113c00074420081c00088000050c00028020030800181000040c001a10001910001d64000880001f30001e30001c7430087000146c001a1000191000181000175400165400144c000a3c00123c00003c00113c001038000f38000e34000c2c00081c000a2400081800071800050c00040c0003080001002 4 24 20 (.L 15 0xf3800123c000e34001b4820146c00163430165400144c00175400054c20050c001a5c301a1000040c0018100 14 15) (.L 11 0xa3c000f38000a24001038001e24301e30000b40300c2c001f3000187c3018100 15 10)) = true := g_10.2.2.2.2.1
lemma c_c202p : ckA 9 132 0 4 6 true 30 0x240024104100840135003400240141015400640034015101250135018400040384100402251025005100351064103410541064015401650575098501 (.X 39 0x1b30000c24001a3000046820040c00130c00174c201758000e3c000e34000e58000e48001d6c001c6c000030001b30001a30001564001560000e5800175800155000040c00130c001148000e48001044300340000e3c000e34000c24000b24000a240008140007140006140004080003080001002 5 7 18 (.L 9 0xc24001b30000b24001c6c00082c3008140006703006140007140 9 12) (.L 14 0xc24001b30000a24001d6c001928301564001874301560001550000f50300e3c000e340007342007140 9 12)) = true := g_10.2.2.2.2.2.1
lemma c_c210m : ckA 8 64 1 3 5 false 24 0x731173210320041004200421031203105311431132104210541453104310731053214211432132110313032164187410 (.X 29 0x1544001140001744001644001444001544001344001534001430001330000300000348000648001140000d40000b28000438000f38000638000d24000c24000b24000a240003200007140006140004080003080001002 5 7 15 (.L 18 0x308000348000320000408000648000a20200a24000438000638000d24000f38000d4000173c3017440011400016440007582007140 2 3) (.L 15 0x1544001140001534000d40000d24000a240008283003200003080003480004080006480004140006140007140 17 21)) = true := g_10.2.2.2.2.2.2.1
lemma c_c210p : ckA 8 64 1 3 5 true 24 0x731104200421041173205320432042100310421103213211031232100320031373104311531154154310531064197411 (.X 29 0x84c00081c00172c000834001058000b58000b00000854000e54000850000e5000084c00104400124400100c000b3c000328000f28000e18000d30000630000614000b24000a2400081c0006100005100003080001002 2 3 16 (.L 18 0x172c000b58000b2400055c200614001058000a24000630001044001128000d3000124400083400134830084c00081c00021c2003080 11 23) (.L 9 0xb58000b3c000b24001058000f28000a2400100c0003280003080 22 11)) = true := g_10.2.2.2.2.2.2.2.1
lemma c_c211m : ckA 9 128 1 4 6 false 33 0x351034105421642164200410051084113411521005206514541064103521842154203420421004120420842084100521641154115211351142110413042175188510 (.X 44 0x1b34001934000d44000d30001a34000d5800176800175800205c001768002050001f50001550001810001f38001b38001e48001e74001c40001b34001a3400193400181c001758000d5800154c00144c001218000918000d44000e3c00103c000e30000d30000b0c000a0c00000c00090c0007200007140006140004080003080001002 8 7 18 (.L 18 0x1b34000d30001b38000e30001f38001f5000144c000a4c300a0c00030800090c00040800091800181000061400181c0007140007200 13 27) (.L 22 0x90c000a0c000b0c00091800132820144c001c2c201c40001218001f5000103c001e48001f38000e3c001e74000e30001174300d44000d300019340008642007200 3 9)) = true := g_10.2.2.2.2.2.2.2.2.1
lemma c_c211p : ckA 9 128 1 4 6 true 30 0x351042115210341004210511052184105211341135113420642035205420541064104210041384206411541165150420052004108411041275198511 (.X 39 0x162c000b2800192c00182c00172c00063000056c000c48001560001b74001d38001970001470001b4000155c000c68000e6800192c00182c00172c00162c00154c00142000092000132000123c00113c00103c000e34000c10000b2800091c00081c0006080005080000080004080003080001002 13 14 19 (.L 21 0x30800060800050800090c20092000063000056c001420000c48001b4000147000123c00103c00197000113c00192c000a44300b2800162c000d58200e340 2 3) (.L 11 0x50800060800040800056c000630000c10001b74000c68001d38000e68000e340 2 5)) = true := g_10.2.2.2.2.2.2.2.2.2.1
lemma c_c212m : ckA 10 264 1 5 7 false 39 0x351035115211462175117520521035204511652045200521951095200513361106216211362136104610761475104510651062106521752165114611952105200610051006209511051286189610 (.X 46 0x808000708000508000308000608000408000d18000d10000f38002098001b9000259000133400233000201c002228001d84000d1800201400207c000a78001140001d70001b60001a6000166000196000006000175400165400155000124c301238001138001038000f38000d10000c2c000a240008080007080006080005080004080003080001002 2 3 27 (.L 23 0x1660001a60001960001654001068201038002164201d84001550000f38001d7000235030233000263c202098001f7020207c000c2c00201c00082c3008080007080003080 24 22) (.L 23 0x70800050800201c002014002098000f98300f38001038001a40301a60001b60001660001b90001654002590001754001e94300a7800095c300a240022280003883003080 2 7)) = true := g_10.2.2.2.2.2.2.2.2.2.2.1
lemma c_c212p : ckA 10 264 1 5 7 true 36 0x951035203510052175204520521135119520362065204620051352100611062162103610751045104610651062110620051005209511051245113611461176157511651186199611 (.X 37 0x178000176c00235c001754002258002158001d8000178000162c00197c001978001d7000176c00040c001a4c000c4c001960001750001628001534001434001348001138001038000f38000d18000c20000b20000020000a200009200007080005183005080004080003080001002 14 17 22 (.L 13 0xb20000a20000c2000162c001628000c4c002158001348001084301038000f48300f380011380 8 11) (.L 24 0x920000a20000c20000324200308001628000c4c000708002258001a4c001c1c201d70001e88301978001868301960001d8000197c001780001b7c30176c00235c00118c2011380 8 9)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c220m : ckA 9 129 2 4 6 false 30 0x152015300531842015315431643114200431532004236420542065246421532154214320143043211431052004300420053084218431042275288520 (.X 35 0x708000608000408000308000808000508001d20301d50001c14301470001b4c001a4c00183800193800185c000c58001354001244001444000c44001300001240001140000f34000a34000e34000c2c000a240008080007080006080005080004080003080001002 13 15 19 (.L 21 0x1a4c001354001b4c001268201244000954300a2400196c301938000c44000a60001838000c2c00185c00072c20070800035c300308000408000f10200f340 19 26) (.L 19 0x608000708001618300c58000b1c300c2c000c44001244001a48301a4c001354001b4c000954300a2400196c301938000a34000e34000f340 2 6)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c220p : ckA 9 129 2 4 6 true 30 0x643014315430153053208421053004201430142043201531843005318420043104230521152154206420042204304321532164216525542175298521 (.X 33 0xf34000e34001134001034001b74000670001b64001a64000a64001820000020001720000858000a4c00154c00144c001240301214001134001034000f34000e34000d30000b3030052c000a2400040c00081c0006080005080004080003080001002 9 10 18 (.L 21 0x172000081c001820001a5c301a6400151c30154c000460200408001b64001b4c000608001b74000670001174301134000e70200e34000f3400093c200a240 8 23) (.L 12 0x172000081c000858001a5c301a6400151c30154c00145830144c000a64000a4c000a240 8 23)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c221m : ckA 10 257 2 5 7 false 39 0x753105319520953006316531053015311631462146316321052015301520752153200620162095210630163005230522953165215321452145307530653063204520752046207624652086289620 (.X 40 0xf4c000f38002684002540002440002340001088000d74002170000f80001f30001e6c001d6c001c6c000f68001958000a58001858000d5c000f48000f5400161800145430141c000f4c001148300744001000000f38000d2c000c2c000a2000092000071000050c0006080005080004080003080001002 22 25 6 (.L 24 0xf4c000f3800174c200d5c002638202684000d74002170001d6c001c6c001e6c00227820108800234000244000098c200920000590200508000a20000608000a580016180019580 19 15) (.L 24 0x2440001088002540000590200508001e88301e6c001f94301f30000608001d6c000c2c001618000d74000d2c001858000d5c001a60200f6800135c300f4c000f800019803019580 16 36)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c221p : ckA 10 257 2 5 7 true 36 0x162116310530063015301520163045214530753095200621063195305321153165304630052305316321462153200520052295216521762575216320752045204620652086299621 (.X 41 0x164400114000194400184400174400236030233c00225c30223c000b84000b80001f34001b34001e34000674001570000970001b4c001368001944001844001744001644001550000648001348000b00001140000f38000938000920000d10000b30000b2800091c00081c00060c0005080004080003080001002 2 5 21 (.L 14 0xb84000b30000b80001f84301f34001e30301e34001d80300674000d1000060c0004080003080005080 33 11) (.L 24 0xb84000b80000b28001f84301f34001d8030067400072820091c001b34000648000970001b4c0013480015700013680015500016683016440010502011400019440005642005080 33 11)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c222m : ckA 11 529 2 6 8 false 45 0xa631a621073086300631a62056214621163163210731573157214630462016207621862176305630763186310630632016300623a63006220620473147211731732107201720173073205620862047205720872476209728a720 (.X 45 0x11580011400011b00011ac0011a80009a83009200011b00011ac00112c0011a8001aa400004c00284c00274c001c9800258c00248c001388002160001c8000157c001578001574001c6c00060c001a6400185c001158001550001348001140000f30000e30000d30000a2c300a200005200009200007080006080004143004080003080001002 2 6 25 (.L 10 0x1140001158001d403015740014583015500015780007783007080006080 16 17) (.X 6 0x284c00138800134800274c00069c2006080 12 13 6 (.L 21 0x11ac001158001bac201c6c001458301550001c9800157c00259820258c00197c301a6400248c001aa400289020284c0012a4301348001388000d88300d300 43 17) (.L 13 0x11b00011ac0017b020185c001bac201c6c002160001c80000f84200f30000e80200e30000d300 44 17))) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c222p : ckA 11 529 2 6 8 true 42 0x63107210730062007314630172173211731573056304720a6214620473076308630a620062206304621162073201730632116314721572186215621872576216320163057205620762086200623a6309729a721 (.X 44 0x36000030800290c0003a00003940023a030228c00219430228400290c0003a000275c00265c000d2c00039400099000223c00228c002284002068001700001a7c001e4c00177400097000136c001a64000360001758001544000950001348001140000e3c300e28000d28000c28000b2800092000051c0005180005100003080001002 4 5 25 (.L 27 0x177400275c001758000d74200d2800129c301348000858300920000c2800136c00099000153020154400206c302068001f90301a7c001140001a6400294020290c0002643003080003600004602005100 29 23) (.L 16 0x275c00265c00175800129c301348001498300950000858300920001e4c00097000077830051c0006703005180005100 23 39)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_11 :
    ckA 8 80 0 2 5 false 19 0x4201721172000203320121013101421132112100720102023100320042005304430063087300 (.X 26 0xf30000f34000f4000044020051000091400003c000f30001238000c3800111c00091c000f40000f34000e34000c28000b280009140007200007180005180005100005080004080003083001002 10 11 12 (.L 10 0xf30000f34000c38000e3400123800084830072000111c000b44200b280 12 15) (.L 5 0xf30000f34000c28000d28000b280 12 15)) = true ∧
    ckA 8 80 0 2 5 true 19 0x7201420021012100320031017200020231003201420132104210020372106309730153054301 (.X 28 0xb3c000b28000b48000848200920000940000530000510000b48001138000540000940000b3c000e3c000b28000e28000534000934000530000b08000920000a1c0009000008000007180005100003082001003 6 7 13 (.L 10 0xb3c000b28000e3c000e28001138000c443005300005100006102007180 15 11) (.L 5 0xb3c000b28000f1c000a1c0007180 15 11)) = true ∧
    ckA 9 160 0 3 6 false 28 0x8310241141013101831153100302830141002400530023012401431153114301530143102310030383003100430023007408840064045400 (.X 42 0x86400086c00086000081c00111c20111400051000062400061000151800155c00155000051000022000086400086c001968001a3800193c00106000086000154c00151800155c000a58001114001550001348000548001100000500001030000f30000e34000c2c000a2400062400081c0006100005100003082001003 11 12 15 (.L 7 0x86000086400106000193c001030000f30000c2c0 24 8) (.L 15 0x86c00086400166c200a58001968000a24001a38000624000e3400151800173430155c001550000b50200c2c0 27 8)) = true ∧
    ckA 9 160 0 3 6 true 25 0x5310830083102410830103024100230024004310310023100303230131014300530041012401430153017409840164055401 (.X 36 0x124c00133800144c00045020051000052c000b28001630000c28000f60001730000730001630000510001254000f5400052c00124c00024c00144c001138001338001240001124001024000f34000e34000c28000b280009200007180005180005000004000003082001003 8 9 15 (.L 12 0x124c001338001254000e34000f54000f34000f6000166030163000173000085c2009200 19 18) (.L 7 0x133800124c0011380012400011240010240009200 14 19)) = true ∧
    ckA 10 324 0 4 7 false 34 0x3511250125112500350024105101340094005411641141012401040394106410341054105400640024004100510094013501640134015401040294118508950075046500 (.X 45 0x1650001b5000144c001464000e64200f38000f68000c70000d68200c34000a14000510000f68000c14000b1400188400206c001b7c000b78001d78301d3c00003c000c70001650000250001b50000f6800146400185c00165400144c001240001140000038000f38000c34000c14000b14000a140009180008180007180005100003082001003 6 8 18 (.L 17 0x144c001b5000124c201240001b7c00114000217c301884001c44200c7000185c000c1400045c300510000a140008282008180 19 20) (.L 9 0x1b5000165000206c0016540009803009180007543007180008180 20 27)) = true ∧
    ckA 10 324 0 4 7 true 31 0x6410341034005410351094109400241034013501251025002400240141019401410051000402040335005101250154006400540164018509950175056501 (.X 41 0xe30000d30000f3000043c20051000161400115820114000192c00182c000b40000b24000920001e6c001d6c001c1c001b6800192c00182c001738001614001520301514001434001334000e48001140000b40000230000f30000e30000d30000b240007280009200007180005000005100000100003082001003 6 7 19 (.L 14 0xe30000d30001738001434001d5c301d6c001a50301b68001e6c00197830192c00182c0006602007180 12 14) (.L 9 0xe30000d30000e48001334001c48301c1c000a4c3007280007180 12 14)) = true ∧
    ckA 9 160 1 3 6 false 25 0x8310042143215321831104100420421003128321031003203210431053100313032142115311321143117418841064145410 (.X 33 0xe40001440001034000b3000103c00075c001824001724000224000758001654001340000e40001240001440001344001244000b44001034000b0000103c000e30000b30000d30000b280000280009200005200007100006100005100003082001003 4 6 15 (.L 18 0x1824001724000920000a60200b2800075c000520000b30000758000558000d30001654001034000f5430103c0014400006502006100 9 24) (.L 15 0xe40001034000e30000d30000b30000b2800182830182400172400092000075c0005200007100005100006100 16 14)) = true ∧
    ckA 9 160 1 3 6 true 25 0x5310432053208310041142110421531143113211032143103210831103100320031383204210031204206415541174198411 (.X 33 0x83800081c000854000848001348001834001718000d18001758000854000850001350001140000f40001340000848001348001108001008000f38000838000d30000a30000930000b14000a1400091400001400081c0006100005100003083001002 13 24 15 (.L 9 0x510000a14000914000610000a30000930000d18000d300018340 4 5) (.L 18 0xb1400051000091400112c201140000610000930000f40001718001730000f3800175800083800075830081c0008540018542018340 5 11)) = true ∧
    ckA 10 320 1 4 7 false 34 0x9420642134114211042194219411052094103511341004200410041205105210351054116411542135215410641042103420542064200413521105218518951075146510 (.X 39 0x1458001454001e7c000218002118002038001f40001e7400067400147000146c00146800126800066400106000056000173000145800145400172800162800152800144c00124c001244000c44000c2c00103c000e34000534000c00000b00000824000a2400081c0006100005100003082001003 15 16 19 (.L 18 0x1458001454001628001528001728001730000c2c00192c300664000674000610001e74000510001e7c000560001f4000106000103c0 22 20) (.L 22 0x610000664002118000510000b64200c2c00078420081c000534001730000824000e34001728000a24002038001628001c8030147000145800146c000f6c20103c0 4 6)) = true ∧
    ckA 10 320 1 4 7 true 31 0x3520521064203411351154204210342042110410941105200420041252115411641134106410351054109420052104210511941004138519951175156511 (.X 42 0x910000710000510000810000610001020001018001e74001b58001e64001d4c001068001d2c001560000d60001260001970001b3c001a3c000f3800102000195c00185c00161c001544001444001344001244000244001018000f00000e00000d28000c28000b280009100008100007100006100005100003082001003 10 12 18 (.L 11 0x1544001244001344001560001260001d4c000d60001d2c000d28000b28000c280 17 21) (.L 21 0x1344001244001444001d4c001260000e50200f38001e7400185c001b3c001e6400195c001b5800197000161c000970300910000710000510000c14200c280 17 19)) = true ∧
    ckA 11 648 1 5 8 false 40 0x362106210620a51045203610461062113611a52162100610052035200510351052107510351165207520651045105211052175214621652146114511751165110513a5200512a5119618a61086147610 (.X 45 0x510001b14000564000578000570001d7000124400209c002514001b1400209800079800257400227400056400079000148c00218830128400207c000578000570001d70001b5c001a5c00195c00185c00120000125800005800154000070800144c00124400073c00103c000e30000d30000b20000a200009200007180005100003082001003 8 9 22 (.L 25 0x71800079000079800131820144c00169020125800209800148c00124400209c001a8c201a5c00184420185c000d9c300d30001b5c000e30001b14001e383005780005100009102009200 6 7) (.L 21 0x1b14000564001b5c00195c00185c00116030124400125800245830079000079800073c00209800103c00207c001540000b7c300b20000a54300a200009200 5 27)) = true ∧
    ckA 11 648 1 5 8 true 37 0x75204620a52006210620a511652045203511a510361005103510352052100520621036200512061152110513052162113611461145114510461065107510751165119619a61186157611 (.X 41 0xf6c000f38000f88000f84000f44001e90002050001e8c000f88000d84000f84002048001948001f48001e74001070000f6c00146800195800185800175800125400165400144c001208000d44000f44001038000f38000d30000b30300b1000051000042800091c00081c0007180005000004000003082001003 6 7 22 (.L 24 0x2048001254001f4800205000165400057c20051000144c00175800042800234c301e8c001d5c301e74001c28201070001e90001038002290300f88000f38000f6c00066c2007180 18 32) (.L 13 0x194800125400204800195800165400205000185800146800096030091c00086830081c0007180 18 25)) = true ∧
    ckA 10 321 2 4 7 false 31 0x9431143015301420053094211431042094200531043104231531042204300520152043215320432064205420532164315431542164218528952075246520 (.X 35 0x116400115c001140001e44001168001e4400113c000b74001c68300c70000b6c00002800116800116400183400115c00164c00154c00144c00024c000848001140000e3c300c38000814000d14000c24000b24000024000a240008180007180005100003082001003 4 5 18 (.L 19 0x114000115c001d40300b74001b5c300b6c000b24000a2400162830164c00154c00144c001254300848001850301834000814000d140005100 16 17) (.L 21 0x154c00144c00164c001254300848001850301834000a58200a24000818000d18000b24000718000b74001e1c301e440010742011400011640004642005100 19 21)) = true ∧
    ckA 10 321 2 4 7 true 31 0x9420053014319430042015300521152114201430532043200431153154206420543064300430042305315321642143215421042294217525652185299521 (.X 34 0x1e2c000b6c000b48000b28001e2c000014000b60000574000808000770000b6c000568001950000e5000176030095c00164c00154c001440001340000b4800112830094400103c000e34000530000b280009180008180007180002180005100003083001002 11 30 12 (.L 14 0x57400056800053000197430195000166830164c00153030154c00144000134000103c001e3c301e2c0 29 5) (.L 19 0x57400053000051000197430195000153030154c000810200818000e50000e4c000718000e34000770001b34300b6c001270200b48001e2c0 29 5)) = true ∧
    ckA 11 641 2 5 8 false 40 0x153153214521753065307531453015301520532016201630632075204520462065206531a52006310531a530a531a5210520053006200630052246211631463163216521752105239628a62086247620 (.X 47 0x112c00102c000f2c000e2c000d2c000c2c001d34301d6c001c30301c6c00269c002694002518000a1800218c00248c002258002178002078001978001f7800186c001d6c001c6c001a00001a5c00195c00185c00005c00162000151000141000131000121000112c00102c000f2c000e2c000d2c000c2c000a1c00091c00081c0006140004080003082001003 5 6 22 (.L 22 0xe2c000f2c002038302078001f3c301f7800197800195c001a5c00156830151000131000141000274c30269c00095030091c002694000a1c002518000a180006140 11 14) (.L 24 0x141000121000151000095030091c00244820248c001a54201a5c00081c00218c00195c00162000217800197800225800207800118830112c000e80200e2c00102c0005402006140 4 20)) = true ∧
    ckA 11 641 2 5 8 true 37 0x530152016311530063163211621063053200621a520532115310531462145217521652105200522a521453046306530753046207520452065200523a530632016309629a62186257621 (.X 44 0x76800075c00071800201c00076c002280301f88001e6c301f7800167c001190002370001954001c3c001f88001c8400110800201c001f7800052c001174001c2400076c00053800076800140000196000075c00164c00154c00144c00004c001148001140000f34000e34000d30000b20000a200009200007180005100003082001003 8 10 22 (.L 14 0x1174001148001190000474300510002348302370002190301c8400052c001c24000b20000920000a200 29 17) (.L 24 0x114000119000117400144020144c002190301c8400047430051000154c001c3c000538001954000f34000e34001960000d3000176020075c000630300718000768000a68200a200 16 17)) = true ∧
    ckA 12 1297 2 6 9 false 46 0x62007200731b62007308631b630163186301720b631463016207631573146204721473117317321763056307320173063201630632146210631063006235620472057200622b621562157218621762186207620a728b72097248720 (.X 48 0xb8c000b40000b28000bb4000bb0000ba40024b03017900016a4301758000bb4000bb0002b3c002a3c000ba4000510002880000f9c00264c001994000d5c001790000b8c00225400215400207c001578001d68001c68001b68001960001758001550001348000f44000b40000f08000438000c34300430000b280009180008180007180005000004000003082001003 6 7 25 (.L 27 0x2b3c000f9c002a3c001bac301b6800259c2019940005a8200510001c68001960000438001f7030207c002260202254001e382015780028800015500023a0300b8c001050200b40000b280007282007180 15 43) (.L 25 0xbb4000b400021b4302154001440301550001578000e78300438000510002a14302a3c000f44002b3c00264430264c001bac301b68001348001d680009483009180008743008180007180 45 11)) = true ∧
    ckA 12 1297 2 6 9 true 43 0x5630163007315620462047304720b620b63006315730062007307630863046301721732117316320162006230721732017300630562186214721572176214621632116315720762086200622b62197258721a729b721 (.X 45 0x158c0015880015840015500015a0001a503019680018a0301960001da80017a40015a000079c00179800254c00244c00158c001588001584001d80000014001f14001e14001d7000176c001938001968001960001758001550001348000f08000544001030000f30000d38300d30000230000b28000a240007200007180005100003083001002 6 7 24 (.L 27 0x544001e140005100029443017a4001278301348000f10200f3000176c00254c001030002a6c301da8002094301d80000b40200b28001d70000a2400227030158800212420158400158c00068c2007180 17 5) (.L 16 0x544001f14001e140029443017a400167c30175800127830134800179800244c00279830079c0008903007200007180 17 5)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c300m : ckA 8 80 0 2 5 false 19 0x4201721172000203320121013101421132112100720102023100320042005304430063087300 (.X 26 0xf30000f34000f4000044020051000091400003c000f30001238000c3800111c00091c000f40000f34000e34000c28000b280009140007200007180005180005100005080004080003083001002 10 11 12 (.L 10 0xf30000f34000c38000e3400123800084830072000111c000b44200b280 12 15) (.L 5 0xf30000f34000c28000d28000b280 12 15)) = true := g_11.1
lemma c_c300p : ckA 8 80 0 2 5 true 19 0x7201420021012100320031017200020231003201420132104210020372106309730153054301 (.X 28 0xb3c000b28000b48000848200920000940000530000510000b48001138000540000940000b3c000e3c000b28000e28000534000934000530000b08000920000a1c0009000008000007180005100003082001003 6 7 13 (.L 10 0xb3c000b28000e3c000e28001138000c443005300005100006102007180 15 11) (.L 5 0xb3c000b28000f1c000a1c0007180 15 11)) = true := g_11.2.1
lemma c_c301m : ckA 9 160 0 3 6 false 28 0x8310241141013101831153100302830141002400530023012401431153114301530143102310030383003100430023007408840064045400 (.X 42 0x86400086c00086000081c00111c20111400051000062400061000151800155c00155000051000022000086400086c001968001a3800193c00106000086000154c00151800155c000a58001114001550001348000548001100000500001030000f30000e34000c2c000a2400062400081c0006100005100003082001003 11 12 15 (.L 7 0x86000086400106000193c001030000f30000c2c0 24 8) (.L 15 0x86c00086400166c200a58001968000a24001a38000624000e3400151800173430155c001550000b50200c2c0 27 8)) = true := g_11.2.2.1
lemma c_c301p : ckA 9 160 0 3 6 true 25 0x5310830083102410830103024100230024004310310023100303230131014300530041012401430153017409840164055401 (.X 36 0x124c00133800144c00045020051000052c000b28001630000c28000f60001730000730001630000510001254000f5400052c00124c00024c00144c001138001338001240001124001024000f34000e34000c28000b280009200007180005180005000004000003082001003 8 9 15 (.L 12 0x124c001338001254000e34000f54000f34000f6000166030163000173000085c2009200 19 18) (.L 7 0x133800124c0011380012400011240010240009200 14 19)) = true := g_11.2.2.2.1
lemma c_c302m : ckA 10 324 0 4 7 false 34 0x3511250125112500350024105101340094005411641141012401040394106410341054105400640024004100510094013501640134015401040294118508950075046500 (.X 45 0x1650001b5000144c001464000e64200f38000f68000c70000d68200c34000a14000510000f68000c14000b1400188400206c001b7c000b78001d78301d3c00003c000c70001650000250001b50000f6800146400185c00165400144c001240001140000038000f38000c34000c14000b14000a140009180008180007180005100003082001003 6 8 18 (.L 17 0x144c001b5000124c201240001b7c00114000217c301884001c44200c7000185c000c1400045c300510000a140008282008180 19 20) (.L 9 0x1b5000165000206c0016540009803009180007543007180008180 20 27)) = true := g_11.2.2.2.2.1
lemma c_c302p : ckA 10 324 0 4 7 true 31 0x6410341034005410351094109400241034013501251025002400240141019401410051000402040335005101250154006400540164018509950175056501 (.X 41 0xe30000d30000f3000043c20051000161400115820114000192c00182c000b40000b24000920001e6c001d6c001c1c001b6800192c00182c001738001614001520301514001434001334000e48001140000b40000230000f30000e30000d30000b240007280009200007180005000005100000100003082001003 6 7 19 (.L 14 0xe30000d30001738001434001d5c301d6c001a50301b68001e6c00197830192c00182c0006602007180 12 14) (.L 9 0xe30000d30000e48001334001c48301c1c000a4c3007280007180 12 14)) = true := g_11.2.2.2.2.2.1
lemma c_c310m : ckA 9 160 1 3 6 false 25 0x8310042143215321831104100420421003128321031003203210431053100313032142115311321143117418841064145410 (.X 33 0xe40001440001034000b3000103c00075c001824001724000224000758001654001340000e40001240001440001344001244000b44001034000b0000103c000e30000b30000d30000b280000280009200005200007100006100005100003082001003 4 6 15 (.L 18 0x1824001724000920000a60200b2800075c000520000b30000758000558000d30001654001034000f5430103c0014400006502006100 9 24) (.L 15 0xe40001034000e30000d30000b30000b2800182830182400172400092000075c0005200007100005100006100 16 14)) = true := g_11.2.2.2.2.2.2.1
lemma c_c310p : ckA 9 160 1 3 6 true 25 0x5310432053208310041142110421531143113211032143103210831103100320031383204210031204206415541174198411 (.X 33 0x83800081c000854000848001348001834001718000d18001758000854000850001350001140000f40001340000848001348001108001008000f38000838000d30000a30000930000b14000a1400091400001400081c0006100005100003083001002 13 24 15 (.L 9 0x510000a14000914000610000a30000930000d18000d300018340 4 5) (.L 18 0xb1400051000091400112c201140000610000930000f40001718001730000f3800175800083800075830081c0008540018542018340 5 11)) = true := g_11.2.2.2.2.2.2.2.1
lemma c_c311m : ckA 10 320 1 4 7 false 34 0x9420642134114211042194219411052094103511341004200410041205105210351054116411542135215410641042103420542064200413521105218518951075146510 (.X 39 0x1458001454001e7c000218002118002038001f40001e7400067400147000146c00146800126800066400106000056000173000145800145400172800162800152800144c00124c001244000c44000c2c00103c000e34000534000c00000b00000824000a2400081c0006100005100003082001003 15 16 19 (.L 18 0x1458001454001628001528001728001730000c2c00192c300664000674000610001e74000510001e7c000560001f4000106000103c0 22 20) (.L 22 0x610000664002118000510000b64200c2c00078420081c000534001730000824000e34001728000a24002038001628001c8030147000145800146c000f6c20103c0 4 6)) = true := g_11.2.2.2.2.2.2.2.2.1
lemma c_c311p : ckA 10 320 1 4 7 true 31 0x3520521064203411351154204210342042110410941105200420041252115411641134106410351054109420052104210511941004138519951175156511 (.X 42 0x910000710000510000810000610001020001018001e74001b58001e64001d4c001068001d2c001560000d60001260001970001b3c001a3c000f3800102000195c00185c00161c001544001444001344001244000244001018000f00000e00000d28000c28000b280009100008100007100006100005100003082001003 10 12 18 (.L 11 0x1544001244001344001560001260001d4c000d60001d2c000d28000b28000c280 17 21) (.L 21 0x1344001244001444001d4c001260000e50200f38001e7400185c001b3c001e6400195c001b5800197000161c000970300910000710000510000c14200c280 17 19)) = true := g_11.2.2.2.2.2.2.2.2.2.1
lemma c_c312m : ckA 11 648 1 5 8 false 40 0x362106210620a51045203610461062113611a52162100610052035200510351052107510351165207520651045105211052175214621652146114511751165110513a5200512a5119618a61086147610 (.X 45 0x510001b14000564000578000570001d7000124400209c002514001b1400209800079800257400227400056400079000148c00218830128400207c000578000570001d70001b5c001a5c00195c00185c00120000125800005800154000070800144c00124400073c00103c000e30000d30000b20000a200009200007180005100003082001003 8 9 22 (.L 25 0x71800079000079800131820144c00169020125800209800148c00124400209c001a8c201a5c00184420185c000d9c300d30001b5c000e30001b14001e383005780005100009102009200 6 7) (.L 21 0x1b14000564001b5c00195c00185c00116030124400125800245830079000079800073c00209800103c00207c001540000b7c300b20000a54300a200009200 5 27)) = true := g_11.2.2.2.2.2.2.2.2.2.2.1
lemma c_c312p : ckA 11 648 1 5 8 true 37 0x75204620a52006210620a511652045203511a510361005103510352052100520621036200512061152110513052162113611461145114510461065107510751165119619a61186157611 (.X 41 0xf6c000f38000f88000f84000f44001e90002050001e8c000f88000d84000f84002048001948001f48001e74001070000f6c00146800195800185800175800125400165400144c001208000d44000f44001038000f38000d30000b30300b1000051000042800091c00081c0007180005000004000003082001003 6 7 22 (.L 24 0x2048001254001f4800205000165400057c20051000144c00175800042800234c301e8c001d5c301e74001c28201070001e90001038002290300f88000f38000f6c00066c2007180 18 32) (.L 13 0x194800125400204800195800165400205000185800146800096030091c00086830081c0007180 18 25)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c320m : ckA 10 321 2 4 7 false 31 0x9431143015301420053094211431042094200531043104231531042204300520152043215320432064205420532164315431542164218528952075246520 (.X 35 0x116400115c001140001e44001168001e4400113c000b74001c68300c70000b6c00002800116800116400183400115c00164c00154c00144c00024c000848001140000e3c300c38000814000d14000c24000b24000024000a240008180007180005100003082001003 4 5 18 (.L 19 0x114000115c001d40300b74001b5c300b6c000b24000a2400162830164c00154c00144c001254300848001850301834000814000d140005100 16 17) (.L 21 0x154c00144c00164c001254300848001850301834000a58200a24000818000d18000b24000718000b74001e1c301e440010742011400011640004642005100 19 21)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c320p : ckA 10 321 2 4 7 true 31 0x9420053014319430042015300521152114201430532043200431153154206420543064300430042305315321642143215421042294217525652185299521 (.X 34 0x1e2c000b6c000b48000b28001e2c000014000b60000574000808000770000b6c000568001950000e5000176030095c00164c00154c001440001340000b4800112830094400103c000e34000530000b280009180008180007180002180005100003083001002 11 30 12 (.L 14 0x57400056800053000197430195000166830164c00153030154c00144000134000103c001e3c301e2c0 29 5) (.L 19 0x57400053000051000197430195000153030154c000810200818000e50000e4c000718000e34000770001b34300b6c001270200b48001e2c0 29 5)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c321m : ckA 11 641 2 5 8 false 40 0x153153214521753065307531453015301520532016201630632075204520462065206531a52006310531a530a531a5210520053006200630052246211631463163216521752105239628a62086247620 (.X 47 0x112c00102c000f2c000e2c000d2c000c2c001d34301d6c001c30301c6c00269c002694002518000a1800218c00248c002258002178002078001978001f7800186c001d6c001c6c001a00001a5c00195c00185c00005c00162000151000141000131000121000112c00102c000f2c000e2c000d2c000c2c000a1c00091c00081c0006140004080003082001003 5 6 22 (.L 22 0xe2c000f2c002038302078001f3c301f7800197800195c001a5c00156830151000131000141000274c30269c00095030091c002694000a1c002518000a180006140 11 14) (.L 24 0x141000121000151000095030091c00244820248c001a54201a5c00081c00218c00195c00162000217800197800225800207800118830112c000e80200e2c00102c0005402006140 4 20)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c321p : ckA 11 641 2 5 8 true 37 0x530152016311530063163211621063053200621a520532115310531462145217521652105200522a521453046306530753046207520452065200523a530632016309629a62186257621 (.X 44 0x76800075c00071800201c00076c002280301f88001e6c301f7800167c001190002370001954001c3c001f88001c8400110800201c001f7800052c001174001c2400076c00053800076800140000196000075c00164c00154c00144c00004c001148001140000f34000e34000d30000b20000a200009200007180005100003082001003 8 10 22 (.L 14 0x1174001148001190000474300510002348302370002190301c8400052c001c24000b20000920000a200 29 17) (.L 24 0x114000119000117400144020144c002190301c8400047430051000154c001c3c000538001954000f34000e34001960000d3000176020075c000630300718000768000a68200a200 16 17)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c322m : ckA 12 1297 2 6 9 false 46 0x62007200731b62007308631b630163186301720b631463016207631573146204721473117317321763056307320173063201630632146210631063006235620472057200622b621562157218621762186207620a728b72097248720 (.X 48 0xb8c000b40000b28000bb4000bb0000ba40024b03017900016a4301758000bb4000bb0002b3c002a3c000ba4000510002880000f9c00264c001994000d5c001790000b8c00225400215400207c001578001d68001c68001b68001960001758001550001348000f44000b40000f08000438000c34300430000b280009180008180007180005000004000003082001003 6 7 25 (.L 27 0x2b3c000f9c002a3c001bac301b6800259c2019940005a8200510001c68001960000438001f7030207c002260202254001e382015780028800015500023a0300b8c001050200b40000b280007282007180 15 43) (.L 25 0xbb4000b400021b4302154001440301550001578000e78300438000510002a14302a3c000f44002b3c00264430264c001bac301b68001348001d680009483009180008743008180007180 45 11)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c322p : ckA 12 1297 2 6 9 true 43 0x5630163007315620462047304720b620b63006315730062007307630863046301721732117316320162006230721732017300630562186214721572176214621632116315720762086200622b62197258721a729b721 (.X 45 0x158c0015880015840015500015a0001a503019680018a0301960001da80017a40015a000079c00179800254c00244c00158c001588001584001d80000014001f14001e14001d7000176c001938001968001960001758001550001348000f08000544001030000f30000d38300d30000230000b28000a240007200007180005100003083001002 6 7 24 (.L 27 0x544001e140005100029443017a4001278301348000f10200f3000176c00254c001030002a6c301da8002094301d80000b40200b28001d70000a2400227030158800212420158400158c00068c2007180 17 5) (.L 16 0x544001f14001e140029443017a400167c30175800127830134800179800244c00279830079c0008903007200007180 17 5)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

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

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1.sol
