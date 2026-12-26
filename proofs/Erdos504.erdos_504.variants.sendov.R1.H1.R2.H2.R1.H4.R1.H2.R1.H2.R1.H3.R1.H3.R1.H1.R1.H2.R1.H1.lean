import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Families that jump over a gap have no break, first family

The proof is uniform in `n`.  It is a port of the sibling proof; only classes with two cells in `i, i+1, j, j+1`
need a point (`wn`), and the bad classes `Bx` with the sign true can be empty (`nx`).  The certificates are new.
1. Only the points with two cells in `i, i+1, j, j+1` and a third cell among these, `k, k+1`, and the first and the
   last cell of each gap are used.  The ranges between these cells are contracted to one slot (`Lay`, `ps`).
2. A direction `d x y` is read as the order of `x` and `y` at each tick (`Zo`): the order is transitive, it flips once in a
   half turn, and it flips only in a slot where one word is constant true and the other is constant false.
3. This leaves 108 layouts and two signs.  For each of them a short propagation certificate (`Tr`, at most 108 steps, one
   split of an order bit) gives a contradiction.  The chain rule for late changes is one of the propagation rules.
   The kernel checks the certificates (`ck`, `ck_ok`).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1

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

def okc (Z i j k : ℕ) (s : Bool) (q : ℕ) : Bool :=
  bif b1 q 1 then Nat.beq (ei q 4) i && Nat.beq (ei q 8) j else
  bif Nat.beq (fg q) 0 then Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) && (wn i j (ei q 4) && (wn i j (ei q 8) && nx i j q)))))) else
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
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ¬ Bx i j s u v k → ∃ x, Wc n (b x) s u v k) {x y p q : Fin N} {s : Bool}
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
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hr
        have t2 := Nat.eq_of_beq_eq_true t2
        have T1 := Y.top h2
        have T2 := Y.top h3
        obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4) (Y.ne h3 h2 h5) (wnk _ h6) (wnk _ h7) (nx_ok Y hA hB kA kB h8 (by omega) h2 h3)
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
      simp only [Bool.and_eq_true, Nat.beq_eq] at hr
      rw [hr.2.1, hr.2.2.1]
      exact ⟨Or.inl kA.1, Or.inr (Or.inr (Or.inr kB.2)), fun h => by have h := h.2; rw [kA.1, kB.2] at h; omega⟩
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
    ckA 6 0 2 4 0 true 17 0x5310525153115295431542153210530042204300423153054305320143054204320 (.X 30 0x610000604000640000e40300e28000c2800082400081c00083000082c000c28000b28000640000e3400063c00083000082c000e28000d28000c28000b2800082400081c00061000060400050c00040c00010c0002000001000 0 2 7 (.L 5 0x6100006040004000001000002000 4 6) (.L 10 0x61000060400040c00010c00050c00091420082400081c00021c3002000 4 6)) = true ∧
    ckA 7 0 2 4 0 false 26 0x5310431643164211531543153211431542143210530043004220524042365306430652064201530152854305420532014304320 (.X 38 0xb64000b60000b28000b24000b2000080c000b1c00070c000408000308000b64000d5c000b60000d5800175000164400154c00144c00114c001240001140000b28000d3c000b24000d38000b20000614000d30000b1c000a1000091000080c00070c0006080005080004080003080001000 4 9 19 (.L 19 0xb64000b6000156430154c00126030124000114c001140001644000d58000d3c000d3800063c3006080001383001000004080004000009100 25 11) (.L 17 0xd5c000d58000d3c00175000164400063c30060800144c00114c00040800154c000a10001954200b64000b28000b240009100 23 13)) = true ∧
    ckA 7 0 2 4 0 true 23 0x5310525643165216421153115295431542153210530042204300423653064306420153054301430542053204320 (.X 36 0xb30000b28000b50000b4c001338000b48001238000f34000e34000958000b50000b4c001140000954000b4800143c001338001238001134001034000f34000e34000920000b3000091c000b280009180008100007100006080005040004040002040003000002000001000 0 3 6 (.L 21 0xb50000b3000143c000530300504000f3400040400113400081000164420095800092000091c0009180008100007100006080004000002000001000003000 20 11) (.L 14 0x92000091c000918000810000710000608000404000204000504000c14200b30000b280003283003000 8 9)) = true ∧
    ckA 8 64 2 4 0 false 29 0x75300531043164217430143154214321532115316520643075206530743105245431643104237420153054301528532074210422053054206420 (.X 35 0x1c28001b28001a28000a60000a40000a24000024200100001c28001b28001a28001458001430001664000a6000175400165400144c000818001240200148000744000a4000073c000e0c000d0c000c2c000a240008140007140001140006140003100003080001000 10 26 28 (.L 19 0x308000310000e0c000808300814001910201664000b38200c2c00071400145800143000073c00144c001c3c301c28001b4c201b28001a280 2 3) (.L 21 0xa60001c28001160200744000f7020073c000714000814000220200308000310000e0c001910201664000b38200c2c001654000c54001754001a5c201a280 24 10)) = true ∧
    ckA 8 64 2 4 0 true 29 0x5317431752105257421643165216421153115295431542153217530053074300422043004237420653064306420153054301430542053204320 (.X 38 0xc6c000c38000c2c000c68000c60001668201644001560201544001240001140000a70000c6c000c6800144c000a64000c60001748001644001544001440001340001240001140000a3c000c38000a34000c2c000a240008100007100006080005040004040002040003000002000001000 0 3 7 (.L 25 0xc6c000c3800176c201748000538300504001240000404001440000810001c50200a70000f20300a3c000a34000a240008100007342007100006242006080004000002000001000003000 27 12) (.L 17 0xa3c000a34000a2400083c200810000734200710000624200608000404000204000504000e14200c38000c2c00032c3003000 15 10)) = true ∧
    ckA 7 0 2 5 0 false 26 0x6310531653165214631163146216321153145215321063005300522062465300523652046301630462016286320453015305320 (.X 36 0xc5c000c58000c34000c3800063830060c00070c000728000228000964000960000c5c00155c000c5800135800105800154800144800134800113c00103c000c38000c34000610000c2c00092800072800022800092000052000070c00060c00050c00040c0002000001000 0 1 6 (.L 13 0xc5c000c5800155c0013580015480013480014480019502009640009280002280002000001000 23 12) (.L 14 0x96400096000146430144800116030113c00134800103c001358001058000c58000c340001343001000 25 9)) = true ∧
    ckA 7 0 2 5 0 true 23 0x6310625653165214631163146211629632106300522053065300523652046301630462063204530153045205320 (.X 34 0x928000920000958001158301138001238001250000c34000c2c00095800113c000954000c50001250000c4c00104c001238001138001038000f38000c34000c2c0009280007280003280009200005200001200007100006100005100003000002000001000 0 1 12 (.L 14 0xc34000c2c00063430061000022c3002000007100003000007280003280009280009200001200001000 13 12) (.L 13 0x928000920000728000520000710000510000610000d18200c34000c2c00022c3002000001000 10 9)) = true ∧
    ckA 8 0 2 5 0 false 32 0x6310531753165317521652146311631462163211531452153210630053005220624052376307530653076207520652046301630462016286320453015305320 (.X 41 0xe7c000e78000e34000e30000e24000920000e7c001074000e7800106c001970001d70001768001b6800146800195800185800175800154c00144c000e34001048000e30001044000e2800061000103c000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 11 12 22 (.L 23 0xe7c000e7800187c30185800157830154c00175800144c001768001468001b6800106c00104800104400064830060c00014430010000070c00020000072c00022c000c2c0 31 14) (.L 20 0x107400106c001048001d70001b6800064830060c00197000176800070c00195800175800072c001858000d2c001f60200e7c000e34000e30000c2c0 29 16)) = true ∧
    ckA 8 0 2 5 0 true 29 0x6250631053015305320752146307530453046314621652176211629632116316320063016306531052275314520462065307630052365207520 (.X 44 0x86800082c00081c00085c00084000115c001140001148000e4c000e48000f38001630001508001c0800026c000868000c1400196000066000146000082c00085c00115c001610001510001410000e4c00094c000e48001148000840001140000f34000e34000c28000b2800091c00081c00060400050400020c00040c0002000001000 10 11 3 (.L 12 0x150800020c00020000151000040c000100001610000504001630000c14000c28000b280 2 21) (.L 20 0x20000150800026c000100001510000d6c300e34000604001410000e4c00066000146000094c00196000091c001a6420086800081c00082c000b280 0 2)) = true ∧
    ckA 9 128 2 5 0 false 38 0x85317530062485214630453015305320632116317620462045217521462165210530652075200631053186200522063086304631753165318530532115316320162816306530763005238520 (.X 47 0x1204001104000134000124001004000100001b40201b5000130020144c001a5000253c00240c00200c000f8c000c74000f88000684000384001920002078001f78001d5c001270001d70000668001b50001a50001958001858001758000f5400144c001204001104001004000614000f38000134000c28000b2800012400081c0006100005100003080001000 28 18 4 (.L 23 0xf88000f54000f38001888201858001f54301f7800043830061000195800207800068400192000200c00038400081c00240c00111c2011040009903001240012040012700 34 15) (.L 23 0x12400013400242420240c000234200308000384000684000610000e10200f3800253c000f88000b94200b28001888201858000c28001758000c74001d5c001d700012700 9 1)) = true ∧
    ckA 9 128 2 5 0 true 35 0x6308621853105307630753005228521463146204530153045205320653046307621462175216521632116291631652075206531753163201630852086300631853005230625 (.X 43 0x2270002070001f70002170001c6c00128420123c00106c20103c00113c001a38001138002270002170002070001f70000b64001460001478001474001c6c001a24000b5800191c000e3400185400175400165400144c00074c00123c00113c00103c000e30000d30000b280009200007180005040004040003040002040001000 6 7 7 (.L 24 0x304000204000504000c0c300e30001d08201474000a14200b28001a38001460000b58001a24001854001654000920001754002020302070001f5c201f700022700006883007180 1 3) (.L 14 0x504000404000204000a14200b28001e10201478001d08201474000b6400144c00191c00074c0007180 1 5)) = true ∧
    ckA 8 16 2 6 0 false 32 0x7310631573176315721562176214731173147217321163146216321073006300622072457305630763006237620473017305720472017287320463016306320 (.X 38 0xf70000f64000f40000f4400074430070c00080c000d20300d2c000c2c000a7c000a78000f70001d70000f64001b64001a64001854001754001654001448001348000f44000f40000710000f38000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 0 1 7 (.L 16 0xf70000f64001d70001b6400187420185400166c201654001754001f5c200a7c000a2c000c2c0002302002000001000 28 15) (.L 16 0xa7c000a7800177c301754001478301448001654001348001b58301b64001a4c301a64000f64000f400001403001000 31 10)) = true ∧
    ckA 8 16 2 6 0 true 29 0x57204731472156305721472073211729173146301630462063205730573117305620763176210630073006227320473076207630072506230731 (.X 40 0x404000304000100001400301650001b58000e6c300b38000b1c00091c00081c000a1c000a60000470001b58001a60201a58000364000a60001654000d1800171800165000155000134000124000114000033c000b38000d20000430000b1c000a1c00091c00081c0006140004040003040002040001000 8 13 4 (.L 13 0x30400040400036400043000136420134000113020114000124000094820091c00081c000d200 1 3) (.L 10 0x40400030400047000033c00177020171800053c200614000d18000d200 1 4)) = true ∧
    ckA 9 16 2 6 0 false 38 0x7310631573186317631572186215621762147311731472173211631462163210730063006220724062387305730863056307630872086207620473017305720472017287320463016306320 (.X 42 0x1194001190001140001138001128000a2400119400138800119000137c002384002284002074001f74001e74001c64001b64001a6400185800175800114000135400113800135000112c000710001348001128001030000f30000e30000d30000b24000624000a2400080c00070c00051820050c00040c0002000001000 3 7 7 (.L 8 0x1140001138001030000e30000f3000083c20080c00070c0 16 17) (.X 6 0x138800137c00135000135400075430070c0 0 1 7 (.L 19 0x138800137c002284001f74002384002074001c8c201c64001a80201a64001b6400256c201194001138000e30000d300002342002000001000 34 19) (.L 17 0x1194001190001b94301b64001890301858001a64001758002068302074001e5c301e74001f7400137c0013500001503001000 37 17))) = true ∧
    ckA 9 16 2 6 0 true 35 0x56208620563006300730073147310725472186310622872157218621762186305730163046307321173117296320462006237630873076315731762057204720473017307320 (.X 42 0x1f60001e60001864001854001550001760001750001650002214000a84000584000980001f60001760001e60000a74000f70000f38000a6c001a58200f68000764001864001854001750001650001550000a4c00094c000948001130001030000f34000e34000c2c000a200009200007180005100003000002000001000 0 1 7 (.L 13 0xa84000a4c000a2000058400094c0009200005100009480003102003000002482002000001000 33 10) (.L 24 0xa4c000a84000a7400094c000584000e74300f38000980002214000f70001080201030000b88200c2c000670300718001130000764001f44201f60001864001e600001783001000 19 10)) = true ∧
    ckA 10 272 2 6 0 false 44 0x7319631063196215731863176315721862156217621473117314721732116314621632197300730963006300622072406239620873057308630563076309720872086207620473017305720472017287320463016306320 (.X 44 0x13ac0013a400136400135c001348000a48200a240013ac0015a80013a40015a0002794002694002484002384002284002074001f74001e74001c68001b6800136400156000135c001558001330000710001550001348001134001034000f34000e34000b30200b24000624000a2400080c00070c00051820050c00040c0002000001000 3 7 7 (.L 10 0x136400135c001164201134000f5c200f3400103400084020080c00070c0 25 19) (.X 6 0x15a80015a000155800156000076030070c0 0 1 6 (.L 22 0x15a80015a00026a82026940023a020238400279400248400209c202074001e90201e74001f74002b7c2013ac00135c000f5c200f34000e340002382002000001000 42 21) (.L 18 0x13ac0013a4001fac301f74001ca4301c68001e74001b6800247830248400226c30228400238400288c3015a00015580001583001000 43 19))) = true ∧
    ckA 10 272 2 6 0 true 41 0x7319631072596215731863176319721872186217621473117315721472117297321973007309630062206300623962087305730863056307630572086205620762047301730472073204630163046206320 (.X 42 0x145800144c00149c001494001f94201f780012a000149c001484001c64001298001494002488002388002084202078001b78001f78001d60001c60001a6c201a6000196000125c001458001254000f3400144c001244001030000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 2 7 (.L 33 0x149c00145800239c202388000658300610002488000710001d90201d60000f1c300f30001c600010300028702012a000174030125c001254001244001030000e54200e30000a44200a20000f34000d300009200003342003000001242001000002000 39 20) (.L 21 0x125c00125400124400105c201030000e54200e30000a44200a20000f30000b2000073c20071000052c20051000061000161820145800144c00024c3002000 23 18)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a000m : ckA 6 0 2 4 0 false 17 0x4310423432114315430542053210531153105300524543154210422153053201528 (.X 26 0x50c00040c00070c00021c300204000c0400093c000a14000c3c00103c000b3c00093c000a10000e10000e34000c04000b04000204000a2000092000070c00060c00050c00040c0002000001000 8 9 3 (.L 9 0x50c00040c000e14000e10000e3400103420103c00093c0009200 3 5) (.L 6 0x50c00040c000a14000a10000a200009200 3 5)) = true := g_0.1
lemma c_a000p : ckA 6 0 2 4 0 true 17 0x5310525153115295431542153210530042204300423153054305320143054204320 (.X 30 0x610000604000640000e40300e28000c2800082400081c00083000082c000c28000b28000640000e3400063c00083000082c000e28000d28000c28000b2800082400081c00061000060400050c00040c00010c0002000001000 0 2 7 (.L 5 0x6100006040004000001000002000 4 6) (.L 10 0x61000060400040c00010c00050c00091420082400081c00021c3002000 4 6)) = true := g_0.2.1
lemma c_a001m : ckA 7 0 2 4 0 false 26 0x5310431643164211531543153211431542143210530043004220524042365306430652064201530152854305420532014304320 (.X 38 0xb64000b60000b28000b24000b2000080c000b1c00070c000408000308000b64000d5c000b60000d5800175000164400154c00144c00114c001240001140000b28000d3c000b24000d38000b20000614000d30000b1c000a1000091000080c00070c0006080005080004080003080001000 4 9 19 (.L 19 0xb64000b6000156430154c00126030124000114c001140001644000d58000d3c000d3800063c3006080001383001000004080004000009100 25 11) (.L 17 0xd5c000d58000d3c00175000164400063c30060800144c00114c00040800154c000a10001954200b64000b28000b240009100 23 13)) = true := g_0.2.2.1
lemma c_a001p : ckA 7 0 2 4 0 true 23 0x5310525643165216421153115295431542153210530042204300423653064306420153054301430542053204320 (.X 36 0xb30000b28000b50000b4c001338000b48001238000f34000e34000958000b50000b4c001140000954000b4800143c001338001238001134001034000f34000e34000920000b3000091c000b280009180008100007100006080005040004040002040003000002000001000 0 3 6 (.L 21 0xb50000b3000143c000530300504000f3400040400113400081000164420095800092000091c0009180008100007100006080004000002000001000003000 20 11) (.L 14 0x92000091c000918000810000710000608000404000204000504000c14200b30000b280003283003000 8 9)) = true := g_0.2.2.2.1
lemma c_a002m : ckA 8 64 2 4 0 false 29 0x75300531043164217430143154214321532115316520643075206530743105245431643104237420153054301528532074210422053054206420 (.X 35 0x1c28001b28001a28000a60000a40000a24000024200100001c28001b28001a28001458001430001664000a6000175400165400144c000818001240200148000744000a4000073c000e0c000d0c000c2c000a240008140007140001140006140003100003080001000 10 26 28 (.L 19 0x308000310000e0c000808300814001910201664000b38200c2c00071400145800143000073c00144c001c3c301c28001b4c201b28001a280 2 3) (.L 21 0xa60001c28001160200744000f7020073c000714000814000220200308000310000e0c001910201664000b38200c2c001654000c54001754001a5c201a280 24 10)) = true := g_0.2.2.2.2.1
lemma c_a002p : ckA 8 64 2 4 0 true 29 0x5317431752105257421643165216421153115295431542153217530053074300422043004237420653064306420153054301430542053204320 (.X 38 0xc6c000c38000c2c000c68000c60001668201644001560201544001240001140000a70000c6c000c6800144c000a64000c60001748001644001544001440001340001240001140000a3c000c38000a34000c2c000a240008100007100006080005040004040002040003000002000001000 0 3 7 (.L 25 0xc6c000c3800176c201748000538300504001240000404001440000810001c50200a70000f20300a3c000a34000a240008100007342007100006242006080004000002000001000003000 27 12) (.L 17 0xa3c000a34000a2400083c200810000734200710000624200608000404000204000504000e14200c38000c2c00032c3003000 15 10)) = true := g_0.2.2.2.2.2.1
lemma c_a010m : ckA 7 0 2 5 0 false 26 0x6310531653165214631163146216321153145215321063005300522062465300523652046301630462016286320453015305320 (.X 36 0xc5c000c58000c34000c3800063830060c00070c000728000228000964000960000c5c00155c000c5800135800105800154800144800134800113c00103c000c38000c34000610000c2c00092800072800022800092000052000070c00060c00050c00040c0002000001000 0 1 6 (.L 13 0xc5c000c5800155c0013580015480013480014480019502009640009280002280002000001000 23 12) (.L 14 0x96400096000146430144800116030113c00134800103c001358001058000c58000c340001343001000 25 9)) = true := g_0.2.2.2.2.2.2.1
lemma c_a010p : ckA 7 0 2 5 0 true 23 0x6310625653165214631163146211629632106300522053065300523652046301630462063204530153045205320 (.X 34 0x928000920000958001158301138001238001250000c34000c2c00095800113c000954000c50001250000c4c00104c001238001138001038000f38000c34000c2c0009280007280003280009200005200001200007100006100005100003000002000001000 0 1 12 (.L 14 0xc34000c2c00063430061000022c3002000007100003000007280003280009280009200001200001000 13 12) (.L 13 0x928000920000728000520000710000510000610000d18200c34000c2c00022c3002000001000 10 9)) = true := g_0.2.2.2.2.2.2.2.1
lemma c_a011m : ckA 8 0 2 5 0 false 32 0x6310531753165317521652146311631462163211531452153210630053005220624052376307530653076207520652046301630462016286320453015305320 (.X 41 0xe7c000e78000e34000e30000e24000920000e7c001074000e7800106c001970001d70001768001b6800146800195800185800175800154c00144c000e34001048000e30001044000e2800061000103c000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 11 12 22 (.L 23 0xe7c000e7800187c30185800157830154c00175800144c001768001468001b6800106c00104800104400064830060c00014430010000070c00020000072c00022c000c2c0 31 14) (.L 20 0x107400106c001048001d70001b6800064830060c00197000176800070c00195800175800072c001858000d2c001f60200e7c000e34000e30000c2c0 29 16)) = true := g_0.2.2.2.2.2.2.2.2.1
lemma c_a011p : ckA 8 0 2 5 0 true 29 0x6250631053015305320752146307530453046314621652176211629632116316320063016306531052275314520462065307630052365207520 (.X 44 0x86800082c00081c00085c00084000115c001140001148000e4c000e48000f38001630001508001c0800026c000868000c1400196000066000146000082c00085c00115c001610001510001410000e4c00094c000e48001148000840001140000f34000e34000c28000b2800091c00081c00060400050400020c00040c0002000001000 10 11 3 (.L 12 0x150800020c00020000151000040c000100001610000504001630000c14000c28000b280 2 21) (.L 20 0x20000150800026c000100001510000d6c300e34000604001410000e4c00066000146000094c00196000091c001a6420086800081c00082c000b280 0 2)) = true := g_0.2.2.2.2.2.2.2.2.2.1
lemma c_a012m : ckA 9 128 2 5 0 false 38 0x85317530062485214630453015305320632116317620462045217521462165210530652075200631053186200522063086304631753165318530532115316320162816306530763005238520 (.X 47 0x1204001104000134000124001004000100001b40201b5000130020144c001a5000253c00240c00200c000f8c000c74000f88000684000384001920002078001f78001d5c001270001d70000668001b50001a50001958001858001758000f5400144c001204001104001004000614000f38000134000c28000b2800012400081c0006100005100003080001000 28 18 4 (.L 23 0xf88000f54000f38001888201858001f54301f7800043830061000195800207800068400192000200c00038400081c00240c00111c2011040009903001240012040012700 34 15) (.L 23 0x12400013400242420240c000234200308000384000684000610000e10200f3800253c000f88000b94200b28001888201858000c28001758000c74001d5c001d700012700 9 1)) = true := g_0.2.2.2.2.2.2.2.2.2.2.1
lemma c_a012p : ckA 9 128 2 5 0 true 35 0x6308621853105307630753005228521463146204530153045205320653046307621462175216521632116291631652075206531753163201630852086300631853005230625 (.X 43 0x2270002070001f70002170001c6c00128420123c00106c20103c00113c001a38001138002270002170002070001f70000b64001460001478001474001c6c001a24000b5800191c000e3400185400175400165400144c00074c00123c00113c00103c000e30000d30000b280009200007180005040004040003040002040001000 6 7 7 (.L 24 0x304000204000504000c0c300e30001d08201474000a14200b28001a38001460000b58001a24001854001654000920001754002020302070001f5c201f700022700006883007180 1 3) (.L 14 0x504000404000204000a14200b28001e10201478001d08201474000b6400144c00191c00074c0007180 1 5)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a020m : ckA 8 16 2 6 0 false 32 0x7310631573176315721562176214731173147217321163146216321073006300622072457305630763006237620473017305720472017287320463016306320 (.X 38 0xf70000f64000f40000f4400074430070c00080c000d20300d2c000c2c000a7c000a78000f70001d70000f64001b64001a64001854001754001654001448001348000f44000f40000710000f38000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 0 1 7 (.L 16 0xf70000f64001d70001b6400187420185400166c201654001754001f5c200a7c000a2c000c2c0002302002000001000 28 15) (.L 16 0xa7c000a7800177c301754001478301448001654001348001b58301b64001a4c301a64000f64000f400001403001000 31 10)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a020p : ckA 8 16 2 6 0 true 29 0x57204731472156305721472073211729173146301630462063205730573117305620763176210630073006227320473076207630072506230731 (.X 40 0x404000304000100001400301650001b58000e6c300b38000b1c00091c00081c000a1c000a60000470001b58001a60201a58000364000a60001654000d1800171800165000155000134000124000114000033c000b38000d20000430000b1c000a1c00091c00081c0006140004040003040002040001000 8 13 4 (.L 13 0x30400040400036400043000136420134000113020114000124000094820091c00081c000d200 1 3) (.L 10 0x40400030400047000033c00177020171800053c200614000d18000d200 1 4)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a021m : ckA 9 16 2 6 0 false 38 0x7310631573186317631572186215621762147311731472173211631462163210730063006220724062387305730863056307630872086207620473017305720472017287320463016306320 (.X 42 0x1194001190001140001138001128000a2400119400138800119000137c002384002284002074001f74001e74001c64001b64001a6400185800175800114000135400113800135000112c000710001348001128001030000f30000e30000d30000b24000624000a2400080c00070c00051820050c00040c0002000001000 3 7 7 (.L 8 0x1140001138001030000e30000f3000083c20080c00070c0 16 17) (.X 6 0x138800137c00135000135400075430070c0 0 1 7 (.L 19 0x138800137c002284001f74002384002074001c8c201c64001a80201a64001b6400256c201194001138000e30000d300002342002000001000 34 19) (.L 17 0x1194001190001b94301b64001890301858001a64001758002068302074001e5c301e74001f7400137c0013500001503001000 37 17))) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a021p : ckA 9 16 2 6 0 true 35 0x56208620563006300730073147310725472186310622872157218621762186305730163046307321173117296320462006237630873076315731762057204720473017307320 (.X 42 0x1f60001e60001864001854001550001760001750001650002214000a84000584000980001f60001760001e60000a74000f70000f38000a6c001a58200f68000764001864001854001750001650001550000a4c00094c000948001130001030000f34000e34000c2c000a200009200007180005100003000002000001000 0 1 7 (.L 13 0xa84000a4c000a2000058400094c0009200005100009480003102003000002482002000001000 33 10) (.L 24 0xa4c000a84000a7400094c000584000e74300f38000980002214000f70001080201030000b88200c2c000670300718001130000764001f44201f60001864001e600001783001000 19 10)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a022m : ckA 10 272 2 6 0 false 44 0x7319631063196215731863176315721862156217621473117314721732116314621632197300730963006300622072406239620873057308630563076309720872086207620473017305720472017287320463016306320 (.X 44 0x13ac0013a400136400135c001348000a48200a240013ac0015a80013a40015a0002794002694002484002384002284002074001f74001e74001c68001b6800136400156000135c001558001330000710001550001348001134001034000f34000e34000b30200b24000624000a2400080c00070c00051820050c00040c0002000001000 3 7 7 (.L 10 0x136400135c001164201134000f5c200f3400103400084020080c00070c0 25 19) (.X 6 0x15a80015a000155800156000076030070c0 0 1 6 (.L 22 0x15a80015a00026a82026940023a020238400279400248400209c202074001e90201e74001f74002b7c2013ac00135c000f5c200f34000e340002382002000001000 42 21) (.L 18 0x13ac0013a4001fac301f74001ca4301c68001e74001b6800247830248400226c30228400238400288c3015a00015580001583001000 43 19))) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a022p : ckA 10 272 2 6 0 true 41 0x7319631072596215731863176319721872186217621473117315721472117297321973007309630062206300623962087305730863056307630572086205620762047301730472073204630163046206320 (.X 42 0x145800144c00149c001494001f94201f780012a000149c001484001c64001298001494002488002388002084202078001b78001f78001d60001c60001a6c201a6000196000125c001458001254000f3400144c001244001030000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 2 7 (.L 33 0x149c00145800239c202388000658300610002488000710001d90201d60000f1c300f30001c600010300028702012a000174030125c001254001244001030000e54200e30000a44200a20000f34000d300009200003342003000001242001000002000 39 20) (.L 21 0x125c00125400124400105c201030000e54200e30000a44200a20000f30000b2000073c20071000052c20051000061000161820145800144c00024c3002000 23 18)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_1 :
    ckA 7 1 3 5 1 false 21 0x254054302541543106400540054165400641263826406531264164300533653005326431654116340630 (.X 36 0x4c734100910000f10000408001010000a40300728000734000e18000d18000c1800061400073400071400072c00074c00144c000944001244000734000910001010000f10000e18000d18000c18000728000b2800090c00080c0004000007140006140004080003080001003 3 8 9 (.L 13 0x910000f1000094400143c30144c001244001334000e48200e18000d18000c1800083030080c0 4 9) (.L 5 0x91000040800090c00030800080c0 4 9)) = true ∧
    ckA 7 1 3 5 1 true 18 0x64105336431263926416540264064306531054065410640053265305430254016350631 (.X 29 0xc40000440001140000d44300f34000f1c000814000714000614000914000f24000f1c000f38000c40001140000440000040000f34000e34000c28000428000b2800091400081400071400061400040c0003080001003 2 3 9 (.L 10 0xc40000440000c28000428000b2800062c2006140008140002203003080 16 12) (.L 5 0xc40000440000c0c00040c0003080 16 12)) = true ∧
    ckA 8 1 3 5 1 false 27 0x64105417541753126416541643125416531543106400540053205337640754076307530264026386540653064302540543016340630 (.X 39 0xd68000d64000d30000d2c000d28000a14000d24000914000610000510000d68000e60000d64000e5c001854001748001650001550001250001344001244000d30000e40000d2c000e3c000d2800081c000e00000d24000c18000b18000a140009140008100007100006100005100003080001003 6 11 22 (.L 19 0xd68000d64001668301650001364301344001250001244001748000e5c000e40000e3c00084030081000033c300308000610000608000b180 26 13) (.L 17 0xe60000e5c000e40001854001748000840300810001550001250000610001650000c18001a58200d68000d30000d2c000b180 24 14)) = true ∧
    ckA 8 1 3 5 1 true 24 0x64175417631753126412639654165316431064005320540053376407540753026406540254065306430543016350631 (.X 37 0xd38000d30000d58000d54001540000d5000144000113c00103c000b5c000d58000d54001348000b00000d5000164400154000144000133c00123c00113c00103c000b28000d38000b24000d30000b20000a1800091800081000070c00060c00040c0005080004080003080001003 2 5 10 (.L 21 0xd58000d3800164400073830070c00113c00060c00133c000a1800174c200b5c000b28000b24000b20000a180009180008100006080004080003080005080 22 13) (.L 14 0xb28000b24000b20000a1800091800081000060c00040c00070c000e1c200d38000d300005303005080 10 11)) = true ∧
    ckA 9 129 3 5 1 false 33 0x764025418640654075408630763085410640643026402638853126410641853054302540653075300541053385405431753165310532054075416431654116340630 (.X 37 0x1e2c000b48000b30000b28000b44000d44200e34001d80001d5c00097c001e2c001b2c001d70001a6c201a3800173800175800191800181800001800175400165400065000034c000b48000b4400103c000e34000b30000b2800091c00031c00081c0006140004080003080001003 19 3 10 (.L 19 0x1e2c000b28002078201d80001c28201d70001d5c00175800185820181800065000191800085020081c00046420040800031c00030800034c0 11 30) (.L 21 0x65000061400181800085020081c000f1430103c00166030175800091c001d40001d5c00097c001d70000c7c200b30000a70300b28000b4800134830034c0 20 6)) = true ∧
    ckA 9 129 3 5 1 true 30 0x64185418631853175417631753126412639654165316431864006408540053205400533853076407540753026406540254065306430543016350631 (.X 39 0xe70000e40000e34000e6c000e6800186c20184c00176820174c001448001348000c74000e70000e6c001654000c00000e6800195000184c00174c001648001548001448001348000c44000e40000c3c000e34000c2c000a1800091800081000070c00060c00040c0005080004080003080001003 2 5 10 (.L 25 0xe70000e4000197020195000074030070c00144800060c001648000a18001d58200c74001128300c44000c3c000c2c000a1800093c20091800082c2008100006080004080003080005080 28 14) (.L 17 0xc44000c3c000c2c000a44200a1800093c20091800082c20081000060c00040c00070c00101c200e40000e340005343005080 17 12)) = true ∧
    ckA 8 1 3 6 1 false 27 0x74106417641763157412741573174312641563164310740064006327640063376305740274057302738743056402640643017340730 (.X 37 0xd60000d5c000d38000d3c00083c300814000914000930000430000b68000b64000d60001660000d5c00145c00115c00164c00154c00144c001240001140000d3c000d38000818000d00000b30000930000430000b280007280009140008140007140006140004080003080001003 2 3 10 (.L 13 0xd60000d5c00166000145c00164c00144c00154c001a54200b68000b300004300004080003080 24 13) (.L 14 0xb68000b6400156830154c00126430124000144c00114000145c00115c000d5c000d380003383003080 26 11)) = true ∧
    ckA 8 1 3 6 1 true 24 0x74176417631574127415731273974310740063206407640063376305740274057307430564026405630643017350731 (.X 35 0xb30000b28000b5c00135c301340001440001458000e3c000e34000b5c001344000b00000e58001458000e54001254001440001340001240001140000e3c000e34000b30000930000530000b280007280003280009180008180007180005080004080003080001003 2 3 16 (.L 14 0xe3c000e3400083c300818000434300408000918000508000930000530000b30000b280003280003080 15 14) (.L 13 0xb30000b28000930000728000918000718000818000f20200e3c000e340004343004080003080 12 11)) = true ∧
    ckA 9 1 3 6 1 false 33 0x264187400741864087305740064057305731743127418631743027402738764056407630863006330641063207408641574176416430264064317631563117340730 (.X 45 0x1f34000d30001e34000d74000d38000f38001c34001c3c000f6400117c000480001f34001c34001e3400144c001174000d74001c3c00116c00146c00092c001a2c001464000f64001760000360001720001758000354000b54000b00001448001348001140000640000d38000f38000d30000b2800091c00081c0006140004080003080001003 22 23 9 (.L 18 0x1f34000d7400117c00117400116c00146c00144c000a4c200b28000b5400092c00035400091c00036000081c0017600017200017580 13 31) (.L 22 0xb28001a2c000b5400132830144c00056830061400035400146c00064000030800116c001140000408001174000480000d74000c80200d30001e340016783017580 10 11)) = true ∧
    ckA 9 1 3 6 1 true 30 0x264027412739074186300633743157315741564057408640874076405730643076305630764174302740763186310740064086418731063217350731 (.X 44 0x60800050800040800070800030800072000080c000858001754001758001438001328000720001c6c000e74001c5c001b5c001754000d64000060001260001a6000116000196000085800175800152c001440001340001240001140000a3c000d3c000e30000d30000b10000a2400080c0007080006080005080004080003080001003 9 10 9 (.L 21 0x1260001960001a60001240000d64001c68301c5c001440000d30001754001438000e3000152c000e74000b10000574200508000408000608000918300a240 24 18) (.L 11 0x1260001160001960001240001140000d64001340000d3c001328000a3c000a240 24 18)) = true ∧
    ckA 10 257 3 6 1 false 39 0x74196410641963186417641863176315741274157317431264156316431974007409640064006320633963087408640764097308730863076305740274057302738743056402640643017340730 (.X 44 0x129800129000125c001254001244000b44200b2800129800139400129000138c001e84002284001c7c00207c00197c001e6c001d6c001c6c001a6000196000125c001358001254001350001234000818001300001244001038000938000f38000438000c34200c28000728000b280009140008140007140006140004080003080001003 5 8 10 (.L 9 0x125c00125400105c201038000f54200f380009380009140008140 23 18) (.X 6 0x139400138c0013500013580008583008140 2 3 10 (.L 19 0x139400138c00229420228400208c20207c001e84001c7c001e6c001c6c001d6c002674201298001254000f54200f380004380004080003080 37 19) (.L 16 0x1298001290001d98301d6c001a90301a60001c6c001960001c7c00197c00207c00238030138c0013500003503003080 38 18))) = true ∧
    ckA 10 257 3 6 1 true 36 0x74196419631864176419731873186317631574127415731273974319740074096400632064006339630874086407640863076305740274057307430564026405630643017350731 (.X 42 0x1250001244001288001284001c84201c6c00108c00128800127800195c001000001284001a7c00207c001d78201d6c00186c001c6c001a5800195800185800175800105400125000104c00091400124400103c000e30000930000d30000530000728000b280003280009180008180007180005080004080003080001003 2 4 10 (.L 29 0x128800125000208820207c000850300818001a7c000918001a58000930001958000e3000236420108c00153830105400104c00103c000e30000d4c200d30000b3c200b280009140005300003280005080003080004080 34 18) (.L 19 0x105400104c00103c000e54200e30000d4c200d30000b3c200b280009300007280009180007180008180014202012500012440004443004080 21 16)) = true ∧
    ckA 9 33 3 7 1 false 33 0x84107416841874168316731873158412841583184312741573174310840074007326840674087400733873058402840683058302838843057402740743018340830 (.X 39 0x1074001068001044001048000948300914000a14000f28300f34000e34000c80000c7c001074001e74001068001c68001b6800195800185800175800154c00144c001048001044000918001000000c34000f34000e34000c2c00082c000a140009140007202007140006140004080003080001003 2 3 10 (.L 16 0x1074001068001e74001c68001978201958001770201758001858002060200c80000c34000e340004382004080003080 29 16) (.L 16 0xc80000c7c00188030185800157c30154c00175800144c001c5c301c68001b50301b680010680010440003443003080 32 12)) = true ∧
    ckA 9 33 3 7 1 true 30 0x274028405841574028392841584068416730683087308431583167406840874084305830743057300733084168318741074087310840073218350831 (.X 41 0x1324000938000920001820301260001b4800166c30065800060800050800030800040800041c00111c201244001d2c001c34001b48000b68001264001260001960000d5c000658001354001350000024001324001244001038000f38000938000d30000b2800092000041c0006080005080004080003080001003 13 28 9 (.L 9 0x938001324000f3800135000173c200d5c000c50200d30001c340 14 9) (.L 14 0x938001324001038001354001a40200b68000a54200b28001d2c000574200508000308001c0c301c340 14 9)) = true ∧
    ckA 10 33 3 7 1 false 39 0x584158405830683187416841583128408430283857400841074107339840974068408731673157318431284197419731084007407430274074312741683098309730873087406740073218340830 (.X 46 0x1b64001a64001864001764000764000664000714000614000814002648002240002578002420202478001f7800153c00158c002284001280001f74001e74001c30001b64001a64001864000764001764000664001810001710001610001550001328001244001008000f08000e08000d08000c2c000a2400081400071400061400040c0002000001003 4 23 28 (.L 27 0x1b64001a6400116c301244000968300a2400128000132800238030158c00144c30155000153c000f08000e08000d08001f38301f78000b34300c2c002578001c3000169430161000037030040c0017100 25 27) (.L 23 0x1008000f08000e0800224000153c001f38301f7800228400158c00257800268420264800208c201280001694301610001244001810001b44201b640018640017640017100 2 16)) = true ∧
    ckA 10 33 3 7 1 true 36 0x84168419741874198319731873158412841683158312839843108400732074007339840684097406740874068309730673087305840284058308430574027405730743018350831 (.X 41 0x1558001550001584001578001e7400138c00158400157c001b60001300001578002280002180001f74001a74001e74001c5c001b5c00196820195c00185c00134800155800134000113c001550001330001238001138001038000f38000d28000c28000b280009180008180007180005080004080003080001003 2 4 10 (.L 29 0x1584001558002180000858300818002280000918001c88201c5c001124301138001b5c00123800236c20138c001348001340001330001238001038000c2800113c000f38000b2800053c20050800032c2003080004080 33 21) (.L 18 0x1348001340001330001238001038000c28001138000d280009442009180007342007180008180016202015580015500004503004080 18 19)) = true ∧
    ckA 11 545 3 7 1 false 45 0x841a7410741a73168419741874168319731673187315841284158318431274157317431a8400840a740074007320733a73098406840974067408740a83098309730873058402840683058302838843057402740743018340830 (.X 46 0x15b00015a8001568001560001550000c50200c2c0015b00016ac0015a80016a4002898002798002588002488002388002178002078001f78001d6c001c6c00156800166400156000124000165c00153800091800160000155000133c00123c00113c00103c000d38200d2c00082c000c2c000a140009140007202007140006140004080003080001003 2 3 10 (.L 33 0x16ac0016a40016640027ac2027980024a4202488000964300914002898002588000a140021a0202178001f94201f7800122830123c00207800133c002c802015b0001a4c30156800156000133c00116020113c00124000103c0004402004080003080 43 22) (.X 3 0x165c00035c3003080 15 17 28 (.L 22 0x15b00015a80020b0302078001da8301d6c001f78001c6c00257c3025880023703023880024880029903016a4001664000964300914000a1400122830123c00113c0 44 21) (.L 21 0x16a40016640024a4202488000964300914002588000a14001f94201f7800122830123c00207800133c002c802015b0001a4c30156800156000116020113c0 41 22))) = true ∧
    ckA 11 545 3 7 1 true 42 0x841a741a731684197418741a831983197318731584128416831583128398431a8400840a740073207400733a7309840684097406740874068309730673087305840284058308430574027405730743018350831 (.X 43 0x16600016540016a000169c00219c2021800014a40016a000168c001e6c00140000169c00269000259000228c202280001d80002180001f68001e68001c74201c68001b6800146400166000145c00113c00165400144c001238001138001038000f38000d28000c28000b280009180008180007180005080004080003080001003 2 4 10 (.L 33 0x16a00016600025a0202590000860300818002690000918001f98201f68001124301138001e680012380029782014a400194830146400145c00144c00123800105c201038000c4c200c2800113c000f38000b2800053c20050800032c2003080004080 40 22) (.L 21 0x146400145c00144c00126420123800105c201038000c4c200c28001138000d280009442009180007342007180008180018202016600016540004543004080 25 20)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a100m : ckA 7 1 3 5 1 false 21 0x254054302541543106400540054165400641263826406531264164300533653005326431654116340630 (.X 36 0x4c734100910000f10000408001010000a40300728000734000e18000d18000c1800061400073400071400072c00074c00144c000944001244000734000910001010000f10000e18000d18000c18000728000b2800090c00080c0004000007140006140004080003080001003 3 8 9 (.L 13 0x910000f1000094400143c30144c001244001334000e48200e18000d18000c1800083030080c0 4 9) (.L 5 0x91000040800090c00030800080c0 4 9)) = true := g_1.1
lemma c_a100p : ckA 7 1 3 5 1 true 18 0x64105336431263926416540264064306531054065410640053265305430254016350631 (.X 29 0xc40000440001140000d44300f34000f1c000814000714000614000914000f24000f1c000f38000c40001140000440000040000f34000e34000c28000428000b2800091400081400071400061400040c0003080001003 2 3 9 (.L 10 0xc40000440000c28000428000b2800062c2006140008140002203003080 16 12) (.L 5 0xc40000440000c0c00040c0003080 16 12)) = true := g_1.2.1
lemma c_a101m : ckA 8 1 3 5 1 false 27 0x64105417541753126416541643125416531543106400540053205337640754076307530264026386540653064302540543016340630 (.X 39 0xd68000d64000d30000d2c000d28000a14000d24000914000610000510000d68000e60000d64000e5c001854001748001650001550001250001344001244000d30000e40000d2c000e3c000d2800081c000e00000d24000c18000b18000a140009140008100007100006100005100003080001003 6 11 22 (.L 19 0xd68000d64001668301650001364301344001250001244001748000e5c000e40000e3c00084030081000033c300308000610000608000b180 26 13) (.L 17 0xe60000e5c000e40001854001748000840300810001550001250000610001650000c18001a58200d68000d30000d2c000b180 24 14)) = true := g_1.2.2.1
lemma c_a101p : ckA 8 1 3 5 1 true 24 0x64175417631753126412639654165316431064005320540053376407540753026406540254065306430543016350631 (.X 37 0xd38000d30000d58000d54001540000d5000144000113c00103c000b5c000d58000d54001348000b00000d5000164400154000144000133c00123c00113c00103c000b28000d38000b24000d30000b20000a1800091800081000070c00060c00040c0005080004080003080001003 2 5 10 (.L 21 0xd58000d3800164400073830070c00113c00060c00133c000a1800174c200b5c000b28000b24000b20000a180009180008100006080004080003080005080 22 13) (.L 14 0xb28000b24000b20000a1800091800081000060c00040c00070c000e1c200d38000d300005303005080 10 11)) = true := g_1.2.2.2.1
lemma c_a102m : ckA 9 129 3 5 1 false 33 0x764025418640654075408630763085410640643026402638853126410641853054302540653075300541053385405431753165310532054075416431654116340630 (.X 37 0x1e2c000b48000b30000b28000b44000d44200e34001d80001d5c00097c001e2c001b2c001d70001a6c201a3800173800175800191800181800001800175400165400065000034c000b48000b4400103c000e34000b30000b2800091c00031c00081c0006140004080003080001003 19 3 10 (.L 19 0x1e2c000b28002078201d80001c28201d70001d5c00175800185820181800065000191800085020081c00046420040800031c00030800034c0 11 30) (.L 21 0x65000061400181800085020081c000f1430103c00166030175800091c001d40001d5c00097c001d70000c7c200b30000a70300b28000b4800134830034c0 20 6)) = true := g_1.2.2.2.2.1
lemma c_a102p : ckA 9 129 3 5 1 true 30 0x64185418631853175417631753126412639654165316431864006408540053205400533853076407540753026406540254065306430543016350631 (.X 39 0xe70000e40000e34000e6c000e6800186c20184c00176820174c001448001348000c74000e70000e6c001654000c00000e6800195000184c00174c001648001548001448001348000c44000e40000c3c000e34000c2c000a1800091800081000070c00060c00040c0005080004080003080001003 2 5 10 (.L 25 0xe70000e4000197020195000074030070c00144800060c001648000a18001d58200c74001128300c44000c3c000c2c000a1800093c20091800082c2008100006080004080003080005080 28 14) (.L 17 0xc44000c3c000c2c000a44200a1800093c20091800082c20081000060c00040c00070c00101c200e40000e340005343005080 17 12)) = true := g_1.2.2.2.2.2.1
lemma c_a110m : ckA 8 1 3 6 1 false 27 0x74106417641763157412741573174312641563164310740064006327640063376305740274057302738743056402640643017340730 (.X 37 0xd60000d5c000d38000d3c00083c300814000914000930000430000b68000b64000d60001660000d5c00145c00115c00164c00154c00144c001240001140000d3c000d38000818000d00000b30000930000430000b280007280009140008140007140006140004080003080001003 2 3 10 (.L 13 0xd60000d5c00166000145c00164c00144c00154c001a54200b68000b300004300004080003080 24 13) (.L 14 0xb68000b6400156830154c00126430124000144c00114000145c00115c000d5c000d380003383003080 26 11)) = true := g_1.2.2.2.2.2.2.1
lemma c_a110p : ckA 8 1 3 6 1 true 24 0x74176417631574127415731273974310740063206407640063376305740274057307430564026405630643017350731 (.X 35 0xb30000b28000b5c00135c301340001440001458000e3c000e34000b5c001344000b00000e58001458000e54001254001440001340001240001140000e3c000e34000b30000930000530000b280007280003280009180008180007180005080004080003080001003 2 3 16 (.L 14 0xe3c000e3400083c300818000434300408000918000508000930000530000b30000b280003280003080 15 14) (.L 13 0xb30000b28000930000728000918000718000818000f20200e3c000e340004343004080003080 12 11)) = true := g_1.2.2.2.2.2.2.2.1
lemma c_a111m : ckA 9 1 3 6 1 false 33 0x264187400741864087305740064057305731743127418631743027402738764056407630863006330641063207408641574176416430264064317631563117340730 (.X 45 0x1f34000d30001e34000d74000d38000f38001c34001c3c000f6400117c000480001f34001c34001e3400144c001174000d74001c3c00116c00146c00092c001a2c001464000f64001760000360001720001758000354000b54000b00001448001348001140000640000d38000f38000d30000b2800091c00081c0006140004080003080001003 22 23 9 (.L 18 0x1f34000d7400117c00117400116c00146c00144c000a4c200b28000b5400092c00035400091c00036000081c0017600017200017580 13 31) (.L 22 0xb28001a2c000b5400132830144c00056830061400035400146c00064000030800116c001140000408001174000480000d74000c80200d30001e340016783017580 10 11)) = true := g_1.2.2.2.2.2.2.2.2.1
lemma c_a111p : ckA 9 1 3 6 1 true 30 0x264027412739074186300633743157315741564057408640874076405730643076305630764174302740763186310740064086418731063217350731 (.X 44 0x60800050800040800070800030800072000080c000858001754001758001438001328000720001c6c000e74001c5c001b5c001754000d64000060001260001a6000116000196000085800175800152c001440001340001240001140000a3c000d3c000e30000d30000b10000a2400080c0007080006080005080004080003080001003 9 10 9 (.L 21 0x1260001960001a60001240000d64001c68301c5c001440000d30001754001438000e3000152c000e74000b10000574200508000408000608000918300a240 24 18) (.L 11 0x1260001160001960001240001140000d64001340000d3c001328000a3c000a240 24 18)) = true := g_1.2.2.2.2.2.2.2.2.2.1
lemma c_a112m : ckA 10 257 3 6 1 false 39 0x74196410641963186417641863176315741274157317431264156316431974007409640064006320633963087408640764097308730863076305740274057302738743056402640643017340730 (.X 44 0x129800129000125c001254001244000b44200b2800129800139400129000138c001e84002284001c7c00207c00197c001e6c001d6c001c6c001a6000196000125c001358001254001350001234000818001300001244001038000938000f38000438000c34200c28000728000b280009140008140007140006140004080003080001003 5 8 10 (.L 9 0x125c00125400105c201038000f54200f380009380009140008140 23 18) (.X 6 0x139400138c0013500013580008583008140 2 3 10 (.L 19 0x139400138c00229420228400208c20207c001e84001c7c001e6c001c6c001d6c002674201298001254000f54200f380004380004080003080 37 19) (.L 16 0x1298001290001d98301d6c001a90301a60001c6c001960001c7c00197c00207c00238030138c0013500003503003080 38 18))) = true := g_1.2.2.2.2.2.2.2.2.2.2.1
lemma c_a112p : ckA 10 257 3 6 1 true 36 0x74196419631864176419731873186317631574127415731273974319740074096400632064006339630874086407640863076305740274057307430564026405630643017350731 (.X 42 0x1250001244001288001284001c84201c6c00108c00128800127800195c001000001284001a7c00207c001d78201d6c00186c001c6c001a5800195800185800175800105400125000104c00091400124400103c000e30000930000d30000530000728000b280003280009180008180007180005080004080003080001003 2 4 10 (.L 29 0x128800125000208820207c000850300818001a7c000918001a58000930001958000e3000236420108c00153830105400104c00103c000e30000d4c200d30000b3c200b280009140005300003280005080003080004080 34 18) (.L 19 0x105400104c00103c000e54200e30000d4c200d30000b3c200b280009300007280009180007180008180014202012500012440004443004080 21 16)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a120m : ckA 9 33 3 7 1 false 33 0x84107416841874168316731873158412841583184312741573174310840074007326840674087400733873058402840683058302838843057402740743018340830 (.X 39 0x1074001068001044001048000948300914000a14000f28300f34000e34000c80000c7c001074001e74001068001c68001b6800195800185800175800154c00144c001048001044000918001000000c34000f34000e34000c2c00082c000a140009140007202007140006140004080003080001003 2 3 10 (.L 16 0x1074001068001e74001c68001978201958001770201758001858002060200c80000c34000e340004382004080003080 29 16) (.L 16 0xc80000c7c00188030185800157c30154c00175800144c001c5c301c68001b50301b680010680010440003443003080 32 12)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a120p : ckA 9 33 3 7 1 true 30 0x274028405841574028392841584068416730683087308431583167406840874084305830743057300733084168318741074087310840073218350831 (.X 41 0x1324000938000920001820301260001b4800166c30065800060800050800030800040800041c00111c201244001d2c001c34001b48000b68001264001260001960000d5c000658001354001350000024001324001244001038000f38000938000d30000b2800092000041c0006080005080004080003080001003 13 28 9 (.L 9 0x938001324000f3800135000173c200d5c000c50200d30001c340 14 9) (.L 14 0x938001324001038001354001a40200b68000a54200b28001d2c000574200508000308001c0c301c340 14 9)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a121m : ckA 10 33 3 7 1 false 39 0x584158405830683187416841583128408430283857400841074107339840974068408731673157318431284197419731084007407430274074312741683098309730873087406740073218340830 (.X 46 0x1b64001a64001864001764000764000664000714000614000814002648002240002578002420202478001f7800153c00158c002284001280001f74001e74001c30001b64001a64001864000764001764000664001810001710001610001550001328001244001008000f08000e08000d08000c2c000a2400081400071400061400040c0002000001003 4 23 28 (.L 27 0x1b64001a6400116c301244000968300a2400128000132800238030158c00144c30155000153c000f08000e08000d08001f38301f78000b34300c2c002578001c3000169430161000037030040c0017100 25 27) (.L 23 0x1008000f08000e0800224000153c001f38301f7800228400158c00257800268420264800208c201280001694301610001244001810001b44201b640018640017640017100 2 16)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a121p : ckA 10 33 3 7 1 true 36 0x84168419741874198319731873158412841683158312839843108400732074007339840684097406740874068309730673087305840284058308430574027405730743018350831 (.X 41 0x1558001550001584001578001e7400138c00158400157c001b60001300001578002280002180001f74001a74001e74001c5c001b5c00196820195c00185c00134800155800134000113c001550001330001238001138001038000f38000d28000c28000b280009180008180007180005080004080003080001003 2 4 10 (.L 29 0x1584001558002180000858300818002280000918001c88201c5c001124301138001b5c00123800236c20138c001348001340001330001238001038000c2800113c000f38000b2800053c20050800032c2003080004080 33 21) (.L 18 0x1348001340001330001238001038000c28001138000d280009442009180007342007180008180016202015580015500004503004080 18 19)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a122m : ckA 11 545 3 7 1 false 45 0x841a7410741a73168419741874168319731673187315841284158318431274157317431a8400840a740074007320733a73098406840974067408740a83098309730873058402840683058302838843057402740743018340830 (.X 46 0x15b00015a8001568001560001550000c50200c2c0015b00016ac0015a80016a4002898002798002588002488002388002178002078001f78001d6c001c6c00156800166400156000124000165c00153800091800160000155000133c00123c00113c00103c000d38200d2c00082c000c2c000a140009140007202007140006140004080003080001003 2 3 10 (.L 33 0x16ac0016a40016640027ac2027980024a4202488000964300914002898002588000a140021a0202178001f94201f7800122830123c00207800133c002c802015b0001a4c30156800156000133c00116020113c00124000103c0004402004080003080 43 22) (.X 3 0x165c00035c3003080 15 17 28 (.L 22 0x15b00015a80020b0302078001da8301d6c001f78001c6c00257c3025880023703023880024880029903016a4001664000964300914000a1400122830123c00113c0 44 21) (.L 21 0x16a40016640024a4202488000964300914002588000a14001f94201f7800122830123c00207800133c002c802015b0001a4c30156800156000116020113c0 41 22))) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a122p : ckA 11 545 3 7 1 true 42 0x841a741a731684197418741a831983197318731584128416831583128398431a8400840a740073207400733a7309840684097406740874068309730673087305840284058308430574027405730743018350831 (.X 43 0x16600016540016a000169c00219c2021800014a40016a000168c001e6c00140000169c00269000259000228c202280001d80002180001f68001e68001c74201c68001b6800146400166000145c00113c00165400144c001238001138001038000f38000d28000c28000b280009180008180007180005080004080003080001003 2 4 10 (.L 33 0x16a00016600025a0202590000860300818002690000918001f98201f68001124301138001e680012380029782014a400194830146400145c00144c00123800105c201038000c4c200c2800113c000f38000b2800053c20050800032c2003080004080 40 22) (.L 21 0x146400145c00144c00126420123800105c201038000c4c200c28001138000d280009442009180007342007180008180018202016600016540004543004080 25 20)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_2 :
    ckA 7 2 3 5 0 false 21 0x254054302541543106400540054165400641264065312641063464300533653005326431654116382630 (.X 36 0x4c734100a10000f10000408001010000b4030072c000734000e18000d18000c1800061400073400071400070000074c00144c000a44001244000734000a10001010000f10000e18000d18000c1800072c00002c000a0c00090c0004200007140006140004080003080001002 3 9 9 (.L 13 0xa10000f10000a4400143c30144c001244001334000e48200e18000d18000c1800093030090c0 4 10) (.L 5 0xa10000408000a0c00030800090c0 4 10)) = true ∧
    ckA 7 2 3 5 0 true 18 0x64106350533643126416540264064306531054065410640053265305430254016392631 (.X 29 0xc3c00043c00113c000d44300e34000e1c000814000714000614000914000e24000e1c000e00000c3c00113c00043c00103c000e34000034000c28000428000b2800091400081400071400061400040c0003080001002 2 3 9 (.L 10 0xc3c00043c000c28000428000b2800062c2006140008140002203003080 15 12) (.L 5 0xc3c00043c000c0c00040c0003080 15 12)) = true ∧
    ckA 8 2 3 5 0 false 27 0x64105417541753126416541643125416531543106400540053206340533764075407630753026406540653064302540543016382630 (.X 39 0xc68000c64000c2c000c28000c24000914000c20000814000610000510000c68000e60000c64000e5c001854001748001650001550001250001344001244000c2c000e40000c28000e3c000c24000700000e34000c20000b18000a180009140008140007100000100006100005100003080001002 6 10 22 (.L 19 0xc68000c64001668301650001364301344001250001244001748000e5c000e40000e3c00074030071000033c300308000610000608000a180 26 12) (.L 17 0xe60000e5c000e40001854001748000740300710001550001250000610001650000b18001a58200c68000c2c000c28000a180 24 14)) = true ∧
    ckA 8 2 3 5 0 true 24 0x64106357541763175312641654165316431064005320540053376407540753026406540254065306430543016392631 (.X 37 0xd38000d30000d54000d50001440000d4c00134000113c00103c000b5c000d54000d50001200000b58000d4c00154400144000134000123c00003c00113c00103c000b28000d38000b24000d30000b20000a1800091800081000070c00060c00040c0005080004080003080001002 2 5 10 (.L 21 0xd54000d3800154400073830070c00113c00060c00123c000a18001748200b5c000b28000b24000b20000a180009180008100006080004080003080005080 21 13) (.L 14 0xb28000b24000b20000a1800091800081000060c00040c00070c000e1c200d38000d300005303005080 10 11)) = true ∧
    ckA 9 130 3 5 0 false 30 0x854006415431254175310541754165312641654164317540764085307530053386400634064085418531053286307630654065302640643016382630 (.X 33 0x1d38001c38000e60000e34001b58000738001038001d38001c3800000c001b68001664000e6000175000164c00154c00144c000548000544000f4020043c000e34000c20000b20000a2000092000061c2004180005080004080000080003080001002 24 14 34 (.L 21 0x1d38000e34001274200548001134200544000508000308000b0c200b20000920000a20001924201664001728201750001b58001b50001b68001868200e600 14 29) (.L 19 0x920000a20000b2000192420166400172820175000032c30030800164c00144c00050800154c000544001c54201c38000d44300e34000e600 8 9)) = true ∧
    ckA 9 130 3 5 0 true 30 0x64185418631063585317541763175312641654165316431864006408540053205400533853076407540753026406540254065306430543016392631 (.X 39 0xe70000e40000e34000e6c000e6400176c20174c00166420164c001448001348000c74000e70000e6c001500000c68000e6400185000174c00164c001548000048001448001348000c44000e40000c3c000e34000c2c000a1800091800081000070c00060c00040c0005080004080003080001002 2 5 10 (.L 25 0xe70000e4000187020185000074030070c00144800060c001548000a18001d54200c74001128300c44000c3c000c2c000a1800093c20091800082c2008100006080004080003080005080 28 14) (.L 17 0xc44000c3c000c2c000a44200a1800093c20091800082c20081000060c00040c00070c00101c200e40000e340005343005080 17 12)) = true ∧
    ckA 8 2 3 6 0 false 27 0x74106417641763157412741573174312641563164310740064006320734764006337630574027405730743056402640643017382730 (.X 37 0xd60000d5c000d38000d3c00073c30071400081400082c00042c000a68000a64000d60001660000d5c00145c00115c00164c00154c00144c001240001140000d3c000d38000700000d30000a2c00082c00042c000a240006240008140007140006140000140004080003080001002 2 3 10 (.L 13 0xd60000d5c00166000145c00164c00144c00154c001a54200a68000a2c00042c0004080003080 24 13) (.L 14 0xa68000a6400156830154c00126430124000144c00114000145c00115c000d5c000d380003383003080 26 10)) = true ∧
    ckA 8 2 3 6 0 true 24 0x74107357641763157412741573174310740063206407640063376305740274057307430564026405630643017392731 (.X 35 0xb30000b28000b5c00125c301240001340001354000e3c000e34000b5c001200000b58000e54001354000e50001150001340001240001140000040000e3c000e34000b30000930000530000b280007280003280009180008180007180005080004080003080001002 2 3 16 (.L 14 0xe3c000e3400083c300818000434300408000918000508000930000530000b30000b280003280003080 15 14) (.L 13 0xb30000b28000930000728000918000718000818000f20200e3c000e340004343004080003080 12 11)) = true ∧
    ckA 9 2 3 6 0 false 33 0x264157412741643026405730873006417430274076416431564086405740874076407630863074310640074007348641063256315731863176310633074117382730 (.X 45 0x130c00190c000344000308001a0c000338001a3c000f38001b3c00205400147400167c001848001f34000d7800186c001d70001a3c001b3c00185c001a0c00130c00190c00180000170000162400151c000344001440001340001240001140000f38000338000d18000c20000b20000a200009200008140007100006100005100003080001002 16 19 24 (.L 23 0x190c000308002064302054001e08300d7800151c000d18000710000610000510000814000c20000b20001c30301d7000172c30185c0014740018480014400012400013400 3 25) (.L 20 0xb2000092000081400172c30185c00162400051000184800167c000610001240001f34000d18001140000d7800034400027820030800130c0013400 8 11)) = true ∧
    ckA 9 2 3 6 0 true 30 0x264027410735074186300633743157315741564057408640874076405730643076305630764174302740763186310740064086418731063217392731 (.X 44 0x60800050800040800070800030800072000080c000858001754001758001438001328000720001c00000e74001c5c00005c001754000d64001b60001260001a6000116000196000085800175800152c001440001340001240001140000a3c000d3c000e30000d30000b10000a2400080c0007080006080005080004080003080001002 9 10 9 (.L 21 0x1260001960001a60001240000d64001c68301c5c001440000d30001754001438000e3000152c000e74000b10000574200508000408000608000918300a240 24 18) (.L 11 0x1260001160001960001240001140000d64001340000d3c001328000a3c000a240 24 18)) = true ∧
    ckA 10 258 3 6 0 false 39 0x74196410641963186417641863176315741274157317431264156316431974007409640064006320734063396308740864076409730873086307630574027405730743056402640643017382730 (.X 44 0x119800119000115c001154001140000a40200a2400119800139400119000138c001e84002284001c7c00207c00197c001e6c001d6c001c6c001a6000196000115c001358001154001350001130000700001348001140000f34000834000e34000434000b30200b24000624000a240008140007140006140000140004080003080001002 5 7 10 (.L 9 0x115c001154000f5c200f34000e54200e340008340008140007140 23 17) (.X 6 0x139400138c0013500013580007583007140 2 3 10 (.L 19 0x139400138c00229420228400208c20207c001e84001c7c001e6c001c6c001d6c002674201198001154000e54200e340004340004080003080 37 19) (.L 16 0x1198001190001d98301d6c001a90301a60001c6c001960001c7c00197c00207c00238030138c0013500003503003080 38 17))) = true ∧
    ckA 10 258 3 6 0 true 36 0x74196410735963186417641973187318631763157412741573174319740074096400632064006339630874086407640863076305740274057307430564026405630643017392731 (.X 42 0x1250001244001288001280001b80201b6800108c001288001274001800001084001280001978001f78001c74201c68001768001b6800195800185800175800005800105400125000104c00091400124400103c000e30000930000d30000530000728000b280003280009180008180007180005080004080003080001002 2 4 10 (.L 29 0x1288001250001f88201f78000850300818001978000918001958000930001858000e3000236020108c00153830105400104c00103c000e30000d4c200d30000b3c200b280009140005300003280005080003080004080 34 18) (.L 19 0x105400104c00103c000e54200e30000d4c200d30000b3c200b280009300007280009180007180008180014202012500012440004443004080 21 16)) = true ∧
    ckA 9 34 3 7 0 false 33 0x84107416841874168316731873158412841583184312741573174310840074007320834684067408740073387305840284068305830843057402740743018382830 (.X 39 0x1074001068001044001048000848300814000914000e24300e30000d30000b80000b7c001074001e74001068001c68001b6800195800185800175800154c00144c00104800104400080000103c000b30000e30000d30000b2800072800091400081400061c2006140000140004080003080001002 2 3 10 (.L 16 0x1074001068001e74001c68001978201958001770201758001858002060200b80000b30000d300004342004080003080 29 16) (.L 16 0xb80000b7c00188030185800157c30154c00175800144c001c5c301c68001b50301b680010680010440003443003080 32 11)) = true ∧
    ckA 9 34 3 7 0 true 30 0x274028405841574028415840684167306830083587308431583167406840874084305830743057300733084168318741074087310840073218392831 (.X 41 0x1324000938000920001920301264001b4800176c30065c00060800050800030800040800041c00111c201244001d2c001c34001b48000b68001200001264000064000d6000065c001358001354001424001324001244001038000f38000938000d30000b2800092000041c0006080005080004080003080001002 2 3 5 (.L 11 0x938001324000f3800135400183c200d60000c54200d30001c340003702003080 14 9) (.L 12 0x938001324001038001358001a40200b68000a58200b28001d2c0005742005080003080 14 9)) = true ∧
    ckA 10 34 3 7 0 false 39 0x84107416841974187416831973167318731584128415831843127415731743108400740073208340733984068409740674087409830973087305840284068305830843057402740743018382830 (.X 43 0x129800129400124400123c00122c000b2800129800148c001294001480002488002388002178002078001f78001d68001c68001b6800195c00185c00124400145800123c00145400123000080000144c00122c001134001034000f34000e34000c28000728000b2800091400081400061c2006140000140004080003080001002 5 8 10 (.L 8 0x124400123c001134000f340010340009402009140008140 17 18) (.X 6 0x148c0014800014540014580008583008140 2 3 9 (.L 19 0x148c001480002388002078002488002178001d90201d68001b84201b68001c6800267020129800123c000f34000e340004382004080003080 35 20) (.L 17 0x1298001294001c98301c6800199430195c001b6800185c00216c302178001f60301f780020780014800014540003543003080 38 18))) = true ∧
    ckA 10 34 3 7 0 true 36 0x84108356841974187419831973187315841284168315831843108400732074007339840684097406740874068309730673087305840284058308430574027405730743018392831 (.X 41 0x1558001550001580001574001d7000138c001580001578001a0000138800157400217c00207c001e70001970001d70001b5c001a5c00186420185c00005c00134800155800134000113c001550001330001238001138001038000f38000d28000c28000b280009180008180007180005080004080003080001002 2 4 10 (.L 29 0x158000155800207c00085830081800217c000918001b84201b5c001124301138001a5c00123800236820138c001348001340001330001238001038000c2800113c000f38000b2800053c20050800032c2003080004080 32 21) (.L 18 0x1348001340001330001238001038000c28001138000d280009442009180007342007180008180016202015580015500004503004080 18 19)) = true ∧
    ckA 11 546 3 7 0 false 45 0x841a7410741a73168419741874168319731673187315841284158318431274157317431a8400840a7400740073208340733a73098406840974067408740a8309830973087305840284068305830843057402740743018382830 (.X 46 0x14b00014a800146800146000144c000b4c200b280014b00016ac0014a80016a4002898002798002588002488002388002178002078001f78001d6c001c6c00146800166400146000113c00165c00143400080000165400144c001238001138001038000f38000c34200c28000728000b2800091400081400061c2006140000140004080003080001002 2 3 10 (.L 33 0x16ac0016a40016640027ac2027980024a42024880008643008140028980025880009140021a0202178001f94201f78001124301138002078001238002c802014b0001a4830146800146000123800106020103800113c000f3800043c2004080003080 43 22) (.X 3 0x165c00035c3003080 14 16 28 (.L 22 0x14b00014a80020b0302078001da8301d6c001f78001c6c00257c3025880023703023880024880029903016a40016640008643008140009140011243011380010380 44 20) (.L 21 0x16a40016640024a4202488000864300814002588000914001f94201f78001124301138002078001238002c802014b0001a483014680014600010602010380 41 22))) = true ∧
    ckA 11 546 3 7 0 true 42 0x841a7410835a731684197418741a83198319731873158412841683158318431a8400840a740073207400733a7309840684097406740874068309730673087305840284058308430574027405730743018392831 (.X 43 0x16600016540016a000169800209820207c0014a40016a0001688001d0000149c00169800258c00248c00218820217c001c7c00207c001e68001d68001b70201b6800006800146400166000145c00113c00165400144c001238001138001038000f38000d28000c28000b280009180008180007180005080004080003080001002 2 4 10 (.L 33 0x16a00016600024a020248c00086030081800258c000918001e94201e68001124301138001d680012380029742014a400194830146400145c00144c00123800105c201038000c4c200c2800113c000f38000b2800053c20050800032c2003080004080 40 22) (.L 21 0x146400145c00144c00126420123800105c201038000c4c200c28001138000d280009442009180007342007180008180018202016600016540004543004080 25 20)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a200m : ckA 7 2 3 5 0 false 21 0x254054302541543106400540054165400641264065312641063464300533653005326431654116382630 (.X 36 0x4c734100a10000f10000408001010000b4030072c000734000e18000d18000c1800061400073400071400070000074c00144c000a44001244000734000a10001010000f10000e18000d18000c1800072c00002c000a0c00090c0004200007140006140004080003080001002 3 9 9 (.L 13 0xa10000f10000a4400143c30144c001244001334000e48200e18000d18000c1800093030090c0 4 10) (.L 5 0xa10000408000a0c00030800090c0 4 10)) = true := g_2.1
lemma c_a200p : ckA 7 2 3 5 0 true 18 0x64106350533643126416540264064306531054065410640053265305430254016392631 (.X 29 0xc3c00043c00113c000d44300e34000e1c000814000714000614000914000e24000e1c000e00000c3c00113c00043c00103c000e34000034000c28000428000b2800091400081400071400061400040c0003080001002 2 3 9 (.L 10 0xc3c00043c000c28000428000b2800062c2006140008140002203003080 15 12) (.L 5 0xc3c00043c000c0c00040c0003080 15 12)) = true := g_2.2.1
lemma c_a201m : ckA 8 2 3 5 0 false 27 0x64105417541753126416541643125416531543106400540053206340533764075407630753026406540653064302540543016382630 (.X 39 0xc68000c64000c2c000c28000c24000914000c20000814000610000510000c68000e60000c64000e5c001854001748001650001550001250001344001244000c2c000e40000c28000e3c000c24000700000e34000c20000b18000a180009140008140007100000100006100005100003080001002 6 10 22 (.L 19 0xc68000c64001668301650001364301344001250001244001748000e5c000e40000e3c00074030071000033c300308000610000608000a180 26 12) (.L 17 0xe60000e5c000e40001854001748000740300710001550001250000610001650000b18001a58200c68000c2c000c28000a180 24 14)) = true := g_2.2.2.1
lemma c_a201p : ckA 8 2 3 5 0 true 24 0x64106357541763175312641654165316431064005320540053376407540753026406540254065306430543016392631 (.X 37 0xd38000d30000d54000d50001440000d4c00134000113c00103c000b5c000d54000d50001200000b58000d4c00154400144000134000123c00003c00113c00103c000b28000d38000b24000d30000b20000a1800091800081000070c00060c00040c0005080004080003080001002 2 5 10 (.L 21 0xd54000d3800154400073830070c00113c00060c00123c000a18001748200b5c000b28000b24000b20000a180009180008100006080004080003080005080 21 13) (.L 14 0xb28000b24000b20000a1800091800081000060c00040c00070c000e1c200d38000d300005303005080 10 11)) = true := g_2.2.2.2.1
lemma c_a202m : ckA 9 130 3 5 0 false 30 0x854006415431254175310541754165312641654164317540764085307530053386400634064085418531053286307630654065302640643016382630 (.X 33 0x1d38001c38000e60000e34001b58000738001038001d38001c3800000c001b68001664000e6000175000164c00154c00144c000548000544000f4020043c000e34000c20000b20000a2000092000061c2004180005080004080000080003080001002 24 14 34 (.L 21 0x1d38000e34001274200548001134200544000508000308000b0c200b20000920000a20001924201664001728201750001b58001b50001b68001868200e600 14 29) (.L 19 0x920000a20000b2000192420166400172820175000032c30030800164c00144c00050800154c000544001c54201c38000d44300e34000e600 8 9)) = true := g_2.2.2.2.2.1
lemma c_a202p : ckA 9 130 3 5 0 true 30 0x64185418631063585317541763175312641654165316431864006408540053205400533853076407540753026406540254065306430543016392631 (.X 39 0xe70000e40000e34000e6c000e6400176c20174c00166420164c001448001348000c74000e70000e6c001500000c68000e6400185000174c00164c001548000048001448001348000c44000e40000c3c000e34000c2c000a1800091800081000070c00060c00040c0005080004080003080001002 2 5 10 (.L 25 0xe70000e4000187020185000074030070c00144800060c001548000a18001d54200c74001128300c44000c3c000c2c000a1800093c20091800082c2008100006080004080003080005080 28 14) (.L 17 0xc44000c3c000c2c000a44200a1800093c20091800082c20081000060c00040c00070c00101c200e40000e340005343005080 17 12)) = true := g_2.2.2.2.2.2.1
lemma c_a210m : ckA 8 2 3 6 0 false 27 0x74106417641763157412741573174312641563164310740064006320734764006337630574027405730743056402640643017382730 (.X 37 0xd60000d5c000d38000d3c00073c30071400081400082c00042c000a68000a64000d60001660000d5c00145c00115c00164c00154c00144c001240001140000d3c000d38000700000d30000a2c00082c00042c000a240006240008140007140006140000140004080003080001002 2 3 10 (.L 13 0xd60000d5c00166000145c00164c00144c00154c001a54200a68000a2c00042c0004080003080 24 13) (.L 14 0xa68000a6400156830154c00126430124000144c00114000145c00115c000d5c000d380003383003080 26 10)) = true := g_2.2.2.2.2.2.2.1
lemma c_a210p : ckA 8 2 3 6 0 true 24 0x74107357641763157412741573174310740063206407640063376305740274057307430564026405630643017392731 (.X 35 0xb30000b28000b5c00125c301240001340001354000e3c000e34000b5c001200000b58000e54001354000e50001150001340001240001140000040000e3c000e34000b30000930000530000b280007280003280009180008180007180005080004080003080001002 2 3 16 (.L 14 0xe3c000e3400083c300818000434300408000918000508000930000530000b30000b280003280003080 15 14) (.L 13 0xb30000b28000930000728000918000718000818000f20200e3c000e340004343004080003080 12 11)) = true := g_2.2.2.2.2.2.2.2.1
lemma c_a211m : ckA 9 2 3 6 0 false 33 0x264157412741643026405730873006417430274076416431564086405740874076407630863074310640074007348641063256315731863176310633074117382730 (.X 45 0x130c00190c000344000308001a0c000338001a3c000f38001b3c00205400147400167c001848001f34000d7800186c001d70001a3c001b3c00185c001a0c00130c00190c00180000170000162400151c000344001440001340001240001140000f38000338000d18000c20000b20000a200009200008140007100006100005100003080001002 16 19 24 (.L 23 0x190c000308002064302054001e08300d7800151c000d18000710000610000510000814000c20000b20001c30301d7000172c30185c0014740018480014400012400013400 3 25) (.L 20 0xb2000092000081400172c30185c00162400051000184800167c000610001240001f34000d18001140000d7800034400027820030800130c0013400 8 11)) = true := g_2.2.2.2.2.2.2.2.2.1
lemma c_a211p : ckA 9 2 3 6 0 true 30 0x264027410735074186300633743157315741564057408640874076405730643076305630764174302740763186310740064086418731063217392731 (.X 44 0x60800050800040800070800030800072000080c000858001754001758001438001328000720001c00000e74001c5c00005c001754000d64001b60001260001a6000116000196000085800175800152c001440001340001240001140000a3c000d3c000e30000d30000b10000a2400080c0007080006080005080004080003080001002 9 10 9 (.L 21 0x1260001960001a60001240000d64001c68301c5c001440000d30001754001438000e3000152c000e74000b10000574200508000408000608000918300a240 24 18) (.L 11 0x1260001160001960001240001140000d64001340000d3c001328000a3c000a240 24 18)) = true := g_2.2.2.2.2.2.2.2.2.2.1
lemma c_a212m : ckA 10 258 3 6 0 false 39 0x74196410641963186417641863176315741274157317431264156316431974007409640064006320734063396308740864076409730873086307630574027405730743056402640643017382730 (.X 44 0x119800119000115c001154001140000a40200a2400119800139400119000138c001e84002284001c7c00207c00197c001e6c001d6c001c6c001a6000196000115c001358001154001350001130000700001348001140000f34000834000e34000434000b30200b24000624000a240008140007140006140000140004080003080001002 5 7 10 (.L 9 0x115c001154000f5c200f34000e54200e340008340008140007140 23 17) (.X 6 0x139400138c0013500013580007583007140 2 3 10 (.L 19 0x139400138c00229420228400208c20207c001e84001c7c001e6c001c6c001d6c002674201198001154000e54200e340004340004080003080 37 19) (.L 16 0x1198001190001d98301d6c001a90301a60001c6c001960001c7c00197c00207c00238030138c0013500003503003080 38 17))) = true := g_2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a212p : ckA 10 258 3 6 0 true 36 0x74196410735963186417641973187318631763157412741573174319740074096400632064006339630874086407640863076305740274057307430564026405630643017392731 (.X 42 0x1250001244001288001280001b80201b6800108c001288001274001800001084001280001978001f78001c74201c68001768001b6800195800185800175800005800105400125000104c00091400124400103c000e30000930000d30000530000728000b280003280009180008180007180005080004080003080001002 2 4 10 (.L 29 0x1288001250001f88201f78000850300818001978000918001958000930001858000e3000236020108c00153830105400104c00103c000e30000d4c200d30000b3c200b280009140005300003280005080003080004080 34 18) (.L 19 0x105400104c00103c000e54200e30000d4c200d30000b3c200b280009300007280009180007180008180014202012500012440004443004080 21 16)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a220m : ckA 9 34 3 7 0 false 33 0x84107416841874168316731873158412841583184312741573174310840074007320834684067408740073387305840284068305830843057402740743018382830 (.X 39 0x1074001068001044001048000848300814000914000e24300e30000d30000b80000b7c001074001e74001068001c68001b6800195800185800175800154c00144c00104800104400080000103c000b30000e30000d30000b2800072800091400081400061c2006140000140004080003080001002 2 3 10 (.L 16 0x1074001068001e74001c68001978201958001770201758001858002060200b80000b30000d300004342004080003080 29 16) (.L 16 0xb80000b7c00188030185800157c30154c00175800144c001c5c301c68001b50301b680010680010440003443003080 32 11)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a220p : ckA 9 34 3 7 0 true 30 0x274028405841574028415840684167306830083587308431583167406840874084305830743057300733084168318741074087310840073218392831 (.X 41 0x1324000938000920001920301264001b4800176c30065c00060800050800030800040800041c00111c201244001d2c001c34001b48000b68001200001264000064000d6000065c001358001354001424001324001244001038000f38000938000d30000b2800092000041c0006080005080004080003080001002 2 3 5 (.L 11 0x938001324000f3800135400183c200d60000c54200d30001c340003702003080 14 9) (.L 12 0x938001324001038001358001a40200b68000a58200b28001d2c0005742005080003080 14 9)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a221m : ckA 10 34 3 7 0 false 39 0x84107416841974187416831973167318731584128415831843127415731743108400740073208340733984068409740674087409830973087305840284068305830843057402740743018382830 (.X 43 0x129800129400124400123c00122c000b2800129800148c001294001480002488002388002178002078001f78001d68001c68001b6800195c00185c00124400145800123c00145400123000080000144c00122c001134001034000f34000e34000c28000728000b2800091400081400061c2006140000140004080003080001002 5 8 10 (.L 8 0x124400123c001134000f340010340009402009140008140 17 18) (.X 6 0x148c0014800014540014580008583008140 2 3 9 (.L 19 0x148c001480002388002078002488002178001d90201d68001b84201b68001c6800267020129800123c000f34000e340004382004080003080 35 20) (.L 17 0x1298001294001c98301c6800199430195c001b6800185c00216c302178001f60301f780020780014800014540003543003080 38 18))) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a221p : ckA 10 34 3 7 0 true 36 0x84108356841974187419831973187315841284168315831843108400732074007339840684097406740874068309730673087305840284058308430574027405730743018392831 (.X 41 0x1558001550001580001574001d7000138c001580001578001a0000138800157400217c00207c001e70001970001d70001b5c001a5c00186420185c00005c00134800155800134000113c001550001330001238001138001038000f38000d28000c28000b280009180008180007180005080004080003080001002 2 4 10 (.L 29 0x158000155800207c00085830081800217c000918001b84201b5c001124301138001a5c00123800236820138c001348001340001330001238001038000c2800113c000f38000b2800053c20050800032c2003080004080 32 21) (.L 18 0x1348001340001330001238001038000c28001138000d280009442009180007342007180008180016202015580015500004503004080 18 19)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a222m : ckA 11 546 3 7 0 false 45 0x841a7410741a73168419741874168319731673187315841284158318431274157317431a8400840a7400740073208340733a73098406840974067408740a8309830973087305840284068305830843057402740743018382830 (.X 46 0x14b00014a800146800146000144c000b4c200b280014b00016ac0014a80016a4002898002798002588002488002388002178002078001f78001d6c001c6c00146800166400146000113c00165c00143400080000165400144c001238001138001038000f38000c34200c28000728000b2800091400081400061c2006140000140004080003080001002 2 3 10 (.L 33 0x16ac0016a40016640027ac2027980024a42024880008643008140028980025880009140021a0202178001f94201f78001124301138002078001238002c802014b0001a4830146800146000123800106020103800113c000f3800043c2004080003080 43 22) (.X 3 0x165c00035c3003080 14 16 28 (.L 22 0x14b00014a80020b0302078001da8301d6c001f78001c6c00257c3025880023703023880024880029903016a40016640008643008140009140011243011380010380 44 20) (.L 21 0x16a40016640024a4202488000864300814002588000914001f94201f78001124301138002078001238002c802014b0001a483014680014600010602010380 41 22))) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a222p : ckA 11 546 3 7 0 true 42 0x841a7410835a731684197418741a83198319731873158412841683158318431a8400840a740073207400733a7309840684097406740874068309730673087305840284058308430574027405730743018392831 (.X 43 0x16600016540016a000169800209820207c0014a40016a0001688001d0000149c00169800258c00248c00218820217c001c7c00207c001e68001d68001b70201b6800006800146400166000145c00113c00165400144c001238001138001038000f38000d28000c28000b280009180008180007180005080004080003080001002 2 4 10 (.L 33 0x16a00016600024a020248c00086030081800258c000918001e94201e68001124301138001d680012380029742014a400194830146400145c00144c00123800105c201038000c4c200c2800113c000f38000b2800053c20050800032c2003080004080 40 22) (.L 21 0x146400145c00144c00126420123800105c201038000c4c200c28001138000d280009442009180007342007180008180018202016600016540004543004080 25 20)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_3 :
    ckA 8 5 4 6 1 false 19 0x750064276517541375106510751064376403750765075407641365165411744074027483740 (.X 29 0x114000111800114800094830091c00081c000d2c000b30000b2000114000114800110800111800103c00063c000f38000a2c000d2c000b30000b20000900000a1c00091c00081c00001c0006100005100003083001002 4 5 13 (.L 10 0x114000111800103c00063c000f38000c38200b30000d2c0005343005100 16 17) (.L 5 0x11400011180010100006100005100 16 17)) = true ∧
    ckA 8 5 4 6 1 true 19 0x750764165403650754037500650375176400751765006437541064276511745074127493741 (.X 31 0xa1c00081c00091c000b24300b18000610000530000510001214000544000610000b18001214000a40000644000544000a3800083800103c000e34000530000b00000600000a1c00091c00081c0007080006100005100003083001002 13 14 13 (.L 10 0xa1c00081c000a4000084000103c000c3c200530001214000d48300e340 7 10) (.L 5 0xa1c00081c000a38000838000e340 7 10)) = true ∧
    ckA 9 5 4 6 1 false 25 0x651865037508740754076408640075036516541864107510643765087507641375186517541765106421744074027483740 (.X 37 0x1730000c34000c28001830000c4800134800153000154c00144c00173000153000183000172c00142c00145800140000160000154c00144c00041c000c4800134800044400103c00093c000438000938000c34000c28000b280009180008180007140006140004080003083001002 6 8 12 (.L 18 0x44400043800041c00164430145800093800071400142c00093c000f1400172c00103c001730001840201830000c340008343008180 17 4) (.L 15 0x1730000c2800172c000b2800142c00145800115820044400043800041c0009380007140009180006140008180 12 23)) = true ∧
    ckA 9 5 4 6 1 true 25 0x751865187418641375176517641754107500642065006438750865086403750765036507640754065402749374117450741 (.X 38 0xf40000f38000f5c000f58001648000f54001548001344001244000d60000f5c000f58001408000d00000f5400174c001648001548001444000244001344001244000d30000f40000d2c000f38000d28000c20000b20000a180009140008140006140007100006100005100003082001003 4 7 13 (.L 21 0xf5c000f4000174c000940300914001344000814001444000c20001850200d60000d30000d2c000d28000c20000b20000a180008100006100005100007100 23 15) (.L 14 0xd30000d2c000d28000c20000b20000a18000814000614000914001024200f40000f380007383007100 12 13)) = true ∧
    ckA 10 261 4 6 1 false 31 0x3751874006519750075197409650064396403750875075408650765076408640864107509641754186517651365176416541064296512748374017440740 (.X 40 0x1c5c001b5c001a5c00185c00195c001758001d64201d40000f5820103c00134000134400024c000b78001340001d40001c5c001b5c001a5c00195c00185c001758000b1c00025400135400144400134400124400103c000738000d14000c14000014000b24000a240008180007180005100003082001003 6 8 12 (.L 21 0xd14000c14000510001534301354000e30200738000a10200a24001344000b1c000b24001444000b78001b50301b5c001a78201a5c001c5c0008703008180 5 13) (.L 19 0x1b5c00185c00146c201444001260201244001344001354000d54200d14000c14000510000e30200738000a10200a240007180009180008180 23 27)) = true ∧
    ckA 10 261 4 6 1 true 31 0x8641865096410750965106500642075196509750974187410643964065403650765087507640864086517641765175403750375175411745074127493741 (.X 34 0x1b60001a60001960001c60001e70201e24001030000730000738000e74001c60001b60001a6000196000146000174800164800024800154800135020094c00124400103c000e34000c2c0008280005100009100008100007180005000004000003083001002 6 7 12 (.L 21 0x174800124400164800055c300510000b44200c2c001d58200e7400081000103000103800082800103c001a28301a6000193c201960001b6000066c3007180 18 23) (.L 12 0x1244001648001548000b44200c2c001d58200e74000d54200e340007300007380007180 17 18)) = true ∧
    ckA 9 5 4 7 1 false 28 0x851075187518741685138516841854137516741754108500750074287500743874068503850684085406750375075402848384018440840 (.X 38 0xe64000e60000e3c000e4000094030091c000a1c000a34000634000c6c000c68000e64001764000e60001560001260001750001650001550001344001244000e40000e3c000908000e00000c34000a34000634000c2c00082c000a1c00091c00081c00021c0006100005100003082001003 4 5 13 (.L 13 0xe64000e60001764001560001750001550001650001b58200c6c000c340006340006100005100 25 14) (.L 14 0xc6c000c6800166c301650001368301344001550001244001560001260000e60000e3c00053c3005100 27 12)) = true ∧
    ckA 9 5 4 7 1 true 25 0x851875187416851385168418541085007420750875007438740685038506840854067503750674075402849384118450841 (.X 36 0xd38000d30000d6000146030144800154800155c00104400103c000d60001408000d0000105c00155c00105800135800154800144800134800024800104400103c000d38000b38000738000d30000930000530000b20000a200009200007100006100005100003082001003 4 5 19 (.L 14 0x104400103c000a44300a2000063c300610000b20000710000b38000738000d38000d300005300005100 17 16) (.L 13 0xd38000d30000b38000930000b20000920000a2000112820104400103c00063c3006100005100 14 13)) = true ∧
    ckA 10 5 4 7 1 false 34 0x3750754037513850684007519840875185409850675097506850875087409740075008509751974107428741754167416851385168418541074308512848384018440840 (.X 47 0x1814001c14001614000510001b14000548001b4c001348001d4c001954002180001780001d64001978001f2c001908001e08000c1c001d4c001b4c001814001c14001b14001614000968000f68001954001850001750001650001550001348000548000c38001134001034000034000f34000e34000c28000b280009180008180007180005100003082001003 6 8 12 (.L 22 0xe34001134001034000c38002144302180001e40301978000c28001780001954000b28001750001550001f2c001650001c7c201c140016140005100008103008180 13 14) (.L 18 0x1814001614001850001650001550001954001978001078201034000f34000e34000f68000c38000968000c1c0009180007180008180 5 24)) = true ∧
    ckA 10 5 4 7 1 true 31 0x851975187519841974187416851385168418541085007420750074398509750875097408740685038506840854067503750674075402849384118450841 (.X 41 0x1350001348001374001368001a6400117800137400136c001708001100001368001870001d70001b64001664001a6400185400175400165400025400114000135000113c000b1c001348001134001038000b38000f38000738000930000d30000530000b20000a200009200007100006100005100003082001003 4 6 13 (.L 25 0x1374001350001d70000a50300a20001870000b20001854000b38001754001038001e5c20117800114000113c001134001038000f38000d30000b1c0007380005300007100005100006100 29 19) (.L 16 0x114000113c001134001038000f38000d30000b38000930000b20000920000a200014282013500013480006483006100 16 17)) = true ∧
    ckA 11 517 4 7 1 false 40 0x851a7510751a74197518751974187416851385168418541375167417541a8500850a750075007420743a740985097508750a84098409740874068503850684085406750375075402848384018440840 (.X 46 0x139c001394001360001358001348000c48200c2c00139c001498001394001490001f88002388001d80002180001a80001f70001e70001d70001b64001a6400136000145c001358000a1800145400133800090800140000134800113c000a3c00103c00063c000d38200d2c00082c000c2c000a1c00091c00081c00021c0006100005100003082001003 4 5 13 (.L 29 0x149800149000145c00239820238800219020218000095c30091c001f88001d80000a1c001f70001d70000a3c001e7000113c00277820139c00184430136000135800113c00105820103c000a1800063c0006100005100 38 20) (.X 3 0x14540005543005100 21 20 23 (.L 14 0x139c001394001e9c301e70001b94301b64001d70001a64001d80001a800021800024843014900014540 39 19) (.L 12 0x136000135800116020113c00105820103c000a3c000a1c00091c00172420145c0014540 24 19))) = true ∧
    ckA 11 517 4 7 1 true 37 0x851a751a74197518751a8419841974187416851385168418541a8500850a750074207500743a74098509750875097408740685038506840854067503750674075402849384118450841 (.X 43 0x145800144c00148c001488001d88201d7000129000148c00147c001a08001200001488001b80002180001e7c201e70001970001d70001b60001a6000196000026000125c001458001254000b1c00144c001244001038000b38000f38000738000930000d30000530000b20000a200009200007100006100005100003082001003 4 6 13 (.L 29 0x148c00145800218c202180000a58300a20001b80000b20001b60000b38001a6000103800246820129000174030125c001254001244001038000f54200f38000d44200d30000b1c0007380005300007100005100006100 35 20) (.L 19 0x125c00125400124400105c201038000f54200f38000d44200d30000b38000930000b20000920000a2000162820145800144c00064c3006100 23 18)) = true ∧
    ckA 10 69 4 8 1 false 34 0x3851685079516950695169408540385079400851984095403950095185416841785008437950985069419851085009507941084278419841954139511944094029483940 (.X 45 0xc20000b20000818000a20001528301654001678001138000f78300f3800184000105000103800174000195c00214c00206c000c7c001678000574001c64201670001b6800195c001654001840001740001600001500001050001348001138001038000f38000534000c20000b20000a200002200009180008180007180005100003083001002 4 5 13 (.L 9 0xc20000818000c7c000918001d7c200574000d242005340005100 8 12) (.L 17 0x818000b20000718001a2c301b6800121c20134800206c00214c0011803011380018842018400010380010500004503005100 6 8)) = true ∧
    ckA 10 69 4 8 1 true 31 0x951795198519841695139517941694195410950084208507950785098500843794078409840695039506940954068503850684085402949394119450941 (.X 38 0xf40000f30000f78001978301958001a58001d68301d7000145400144c000f78001908000f00001470001d7000146c00186c001a5800195800176020175800025800145400144c000f40001240001140000f30000e30000d30000b20000a200009200007100006100005100003082001003 4 5 19 (.L 17 0x145400144c000a54300a2000064c300610000b2000071000122c30124000111c301140000f40000f30000d300005342005100 21 20) (.L 15 0xf40000f30001240000e30000b48200b20000938200920000a2000152820145400144c00064c3006100005100 16 15)) = true ∧
    ckA 11 69 4 8 1 false 40 0x78413951794179506950695198410851785039507940a84009500850a841a851084238516850a850985179519840a9409850a95085416841954169418540385008430951954069401944094029483940 (.X 48 0x201c000750000738000718000770000740001c44001140001d44000474200510002784000b9800219400243c00058c000b8800216400201c001360000578000f7c000770000500001e00001d44001c44001b5c001a5c00195c00185c00025c001634001524000f50000750001348000740001140000f38000738000d30000b280009200007180005100003083001002 6 7 28 (.L 23 0x750000738000f50000f3800243c00239020058c000578001b78201b5c00185c00195c001360002164001348002194002248200b88000a94200b28000b980006982007180 20 7) (.L 23 0x195c001b5c001a5c002164001e6c30057800086830092000278400058c001524000c9c200d3000248c30243c001f54300f7c001634000f5000205820201c0007500007180 23 25)) = true ∧
    ckA 11 69 4 8 1 true 37 0x9517951a8519851a941a8419841695139517941694195410950084208500843a9507950a850785098507940a84078409840695039506940954068503850684085402949394119450941 (.X 42 0x176000175800178800177c001f78001590001788001780001c0800150000177c002384002284002078001b78001f78001d64001c64001a6c201a64000264001550001760001548001344001758001538001440001340001240001140000f30000e30000d30000b20000a200009200007100006100005100003082001003 4 6 13 (.L 29 0x1788001760002284000a60300a20002384000b20001d8c201d6400132c301340001c64001440002470201590001550001548001538001440001240000e30001344001140000d300007442007100005342005100006100 34 23) (.L 18 0x1550001548001538001440001240000e30001340000f30000b4c200b2000093c200920000a200018282017600017580006583006100 20 21)) = true ∧
    ckA 12 1093 4 8 1 false 46 0xa85079516941695168413950b950b9406850b85069409541395108519851a851a940794085403850085009510843b8407841a84179419841954069507850b8519840a840a950b8419850795008420950854138512948394019440940 (.X 51 0x275c00179000178000176000265c001758001d98201d34000c58200d30001c3400237020118c001140002d24001fb00022ac0022a800280800291400284400024400275c00265c001b9400179000118c002284001780001f78001d34001c34001b6800076400176000175800154800144800134800114000093c000738000700000d3000092c0007280009200007180005100003082001003 4 5 13 (.X 10 0x7640007380007180007280014282014480015480029542029140005100 14 7 8 (.L 24 0x764000718001a64301b68002818302844001b94001140000f9430093c000840300920002d240024b43017900017600021603022840022a8002ca8301fb0001f78000e783007380 25 7) (.L 13 0x179000275c002d90202d24000b9c20092c0009200010202011400028440006a02007180007380 36 23)) (.L 27 0x718000728000738002818302844001428201448001e38201f78001140001348001fb0000840300920002b4c2022ac002ab02022a800092c00228400272c30275c0018842017600017800004803005100 6 7)) = true ∧
    ckA 12 1093 4 8 1 true 43 0xa84079400850b941b8516940395069509540b84179507850b850095108420950a950a85179519851a94198407840b840685068409841a8419850a8500843b95085403850695179416941395195411945094129493941 (.X 46 0x1c98001c6c002870002770001c8400169c201640000f8420103c002a540020380015a4002870002770001c98002588002488002388001c8400207c000e7c001e30000230001d30001c6c000e6800195c00185c000500000740001640001550000c4c000a48000a4400103c000e34000c2c000a2400081000061c2006100005100000100003083001002 9 10 12 (.L 21 0xc4c000c2c001e30002a4c202a54001a2c200e68000d78200e340015a40020380025a4202588002380202388002488001b90201c6c0028700009a0300a240 19 12) (.L 33 0x1c98001c6c00199820195c00246c30248800185c00238800086020081000208c302038000510000e68001d14201d30000b68300c2c001e30000c4c000e68000d78200e34002a4c202a5400207c000e7c00155000127c200a48001150200a44000a240 38 28)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a300m : ckA 8 5 4 6 1 false 19 0x750064276517541375106510751064376403750765075407641365165411744074027483740 (.X 29 0x114000111800114800094830091c00081c000d2c000b30000b2000114000114800110800111800103c00063c000f38000a2c000d2c000b30000b20000900000a1c00091c00081c00001c0006100005100003083001002 4 5 13 (.L 10 0x114000111800103c00063c000f38000c38200b30000d2c0005343005100 16 17) (.L 5 0x11400011180010100006100005100 16 17)) = true := g_3.1
lemma c_a300p : ckA 8 5 4 6 1 true 19 0x750764165403650754037500650375176400751765006437541064276511745074127493741 (.X 31 0xa1c00081c00091c000b24300b18000610000530000510001214000544000610000b18001214000a40000644000544000a3800083800103c000e34000530000b00000600000a1c00091c00081c0007080006100005100003083001002 13 14 13 (.L 10 0xa1c00081c000a4000084000103c000c3c200530001214000d48300e340 7 10) (.L 5 0xa1c00081c000a38000838000e340 7 10)) = true := g_3.2.1
lemma c_a301m : ckA 9 5 4 6 1 false 25 0x651865037508740754076408640075036516541864107510643765087507641375186517541765106421744074027483740 (.X 37 0x1730000c34000c28001830000c4800134800153000154c00144c00173000153000183000172c00142c00145800140000160000154c00144c00041c000c4800134800044400103c00093c000438000938000c34000c28000b280009180008180007140006140004080003083001002 6 8 12 (.L 18 0x44400043800041c00164430145800093800071400142c00093c000f1400172c00103c001730001840201830000c340008343008180 17 4) (.L 15 0x1730000c2800172c000b2800142c00145800115820044400043800041c0009380007140009180006140008180 12 23)) = true := g_3.2.2.1
lemma c_a301p : ckA 9 5 4 6 1 true 25 0x751865187418641375176517641754107500642065006438750865086403750765036507640754065402749374117450741 (.X 38 0xf40000f38000f5c000f58001648000f54001548001344001244000d60000f5c000f58001408000d00000f5400174c001648001548001444000244001344001244000d30000f40000d2c000f38000d28000c20000b20000a180009140008140006140007100006100005100003082001003 4 7 13 (.L 21 0xf5c000f4000174c000940300914001344000814001444000c20001850200d60000d30000d2c000d28000c20000b20000a180008100006100005100007100 23 15) (.L 14 0xd30000d2c000d28000c20000b20000a18000814000614000914001024200f40000f380007383007100 12 13)) = true := g_3.2.2.2.1
lemma c_a302m : ckA 10 261 4 6 1 false 31 0x3751874006519750075197409650064396403750875075408650765076408640864107509641754186517651365176416541064296512748374017440740 (.X 40 0x1c5c001b5c001a5c00185c00195c001758001d64201d40000f5820103c00134000134400024c000b78001340001d40001c5c001b5c001a5c00195c00185c001758000b1c00025400135400144400134400124400103c000738000d14000c14000014000b24000a240008180007180005100003082001003 6 8 12 (.L 21 0xd14000c14000510001534301354000e30200738000a10200a24001344000b1c000b24001444000b78001b50301b5c001a78201a5c001c5c0008703008180 5 13) (.L 19 0x1b5c00185c00146c201444001260201244001344001354000d54200d14000c14000510000e30200738000a10200a240007180009180008180 23 27)) = true := g_3.2.2.2.2.1
lemma c_a302p : ckA 10 261 4 6 1 true 31 0x8641865096410750965106500642075196509750974187410643964065403650765087507640864086517641765175403750375175411745074127493741 (.X 34 0x1b60001a60001960001c60001e70201e24001030000730000738000e74001c60001b60001a6000196000146000174800164800024800154800135020094c00124400103c000e34000c2c0008280005100009100008100007180005000004000003083001002 6 7 12 (.L 21 0x174800124400164800055c300510000b44200c2c001d58200e7400081000103000103800082800103c001a28301a6000193c201960001b6000066c3007180 18 23) (.L 12 0x1244001648001548000b44200c2c001d58200e74000d54200e340007300007380007180 17 18)) = true := g_3.2.2.2.2.2.1
lemma c_a310m : ckA 9 5 4 7 1 false 28 0x851075187518741685138516841854137516741754108500750074287500743874068503850684085406750375075402848384018440840 (.X 38 0xe64000e60000e3c000e4000094030091c000a1c000a34000634000c6c000c68000e64001764000e60001560001260001750001650001550001344001244000e40000e3c000908000e00000c34000a34000634000c2c00082c000a1c00091c00081c00021c0006100005100003082001003 4 5 13 (.L 13 0xe64000e60001764001560001750001550001650001b58200c6c000c340006340006100005100 25 14) (.L 14 0xc6c000c6800166c301650001368301344001550001244001560001260000e60000e3c00053c3005100 27 12)) = true := g_3.2.2.2.2.2.2.1
lemma c_a310p : ckA 9 5 4 7 1 true 25 0x851875187416851385168418541085007420750875007438740685038506840854067503750674075402849384118450841 (.X 36 0xd38000d30000d6000146030144800154800155c00104400103c000d60001408000d0000105c00155c00105800135800154800144800134800024800104400103c000d38000b38000738000d30000930000530000b20000a200009200007100006100005100003082001003 4 5 19 (.L 14 0x104400103c000a44300a2000063c300610000b20000710000b38000738000d38000d300005300005100 17 16) (.L 13 0xd38000d30000b38000930000b20000920000a2000112820104400103c00063c3006100005100 14 13)) = true := g_3.2.2.2.2.2.2.2.1
lemma c_a311m : ckA 10 5 4 7 1 false 34 0x3750754037513850684007519840875185409850675097506850875087409740075008509751974107428741754167416851385168418541074308512848384018440840 (.X 47 0x1814001c14001614000510001b14000548001b4c001348001d4c001954002180001780001d64001978001f2c001908001e08000c1c001d4c001b4c001814001c14001b14001614000968000f68001954001850001750001650001550001348000548000c38001134001034000034000f34000e34000c28000b280009180008180007180005100003082001003 6 8 12 (.L 22 0xe34001134001034000c38002144302180001e40301978000c28001780001954000b28001750001550001f2c001650001c7c201c140016140005100008103008180 13 14) (.L 18 0x1814001614001850001650001550001954001978001078201034000f34000e34000f68000c38000968000c1c0009180007180008180 5 24)) = true := g_3.2.2.2.2.2.2.2.2.1
lemma c_a311p : ckA 10 5 4 7 1 true 31 0x851975187519841974187416851385168418541085007420750074398509750875097408740685038506840854067503750674075402849384118450841 (.X 41 0x1350001348001374001368001a6400117800137400136c001708001100001368001870001d70001b64001664001a6400185400175400165400025400114000135000113c000b1c001348001134001038000b38000f38000738000930000d30000530000b20000a200009200007100006100005100003082001003 4 6 13 (.L 25 0x1374001350001d70000a50300a20001870000b20001854000b38001754001038001e5c20117800114000113c001134001038000f38000d30000b1c0007380005300007100005100006100 29 19) (.L 16 0x114000113c001134001038000f38000d30000b38000930000b20000920000a200014282013500013480006483006100 16 17)) = true := g_3.2.2.2.2.2.2.2.2.2.1
lemma c_a312m : ckA 11 517 4 7 1 false 40 0x851a7510751a74197518751974187416851385168418541375167417541a8500850a750075007420743a740985097508750a84098409740874068503850684085406750375075402848384018440840 (.X 46 0x139c001394001360001358001348000c48200c2c00139c001498001394001490001f88002388001d80002180001a80001f70001e70001d70001b64001a6400136000145c001358000a1800145400133800090800140000134800113c000a3c00103c00063c000d38200d2c00082c000c2c000a1c00091c00081c00021c0006100005100003082001003 4 5 13 (.L 29 0x149800149000145c00239820238800219020218000095c30091c001f88001d80000a1c001f70001d70000a3c001e7000113c00277820139c00184430136000135800113c00105820103c000a1800063c0006100005100 38 20) (.X 3 0x14540005543005100 21 20 23 (.L 14 0x139c001394001e9c301e70001b94301b64001d70001a64001d80001a800021800024843014900014540 39 19) (.L 12 0x136000135800116020113c00105820103c000a3c000a1c00091c00172420145c0014540 24 19))) = true := g_3.2.2.2.2.2.2.2.2.2.2.1
lemma c_a312p : ckA 11 517 4 7 1 true 37 0x851a751a74197518751a8419841974187416851385168418541a8500850a750074207500743a74098509750875097408740685038506840854067503750674075402849384118450841 (.X 43 0x145800144c00148c001488001d88201d7000129000148c00147c001a08001200001488001b80002180001e7c201e70001970001d70001b60001a6000196000026000125c001458001254000b1c00144c001244001038000b38000f38000738000930000d30000530000b20000a200009200007100006100005100003082001003 4 6 13 (.L 29 0x148c00145800218c202180000a58300a20001b80000b20001b60000b38001a6000103800246820129000174030125c001254001244001038000f54200f38000d44200d30000b1c0007380005300007100005100006100 35 20) (.L 19 0x125c00125400124400105c201038000f54200f38000d44200d30000b38000930000b20000920000a2000162820145800144c00064c3006100 23 18)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a320m : ckA 10 69 4 8 1 false 34 0x3851685079516950695169408540385079400851984095403950095185416841785008437950985069419851085009507941084278419841954139511944094029483940 (.X 45 0xc20000b20000818000a20001528301654001678001138000f78300f3800184000105000103800174000195c00214c00206c000c7c001678000574001c64201670001b6800195c001654001840001740001600001500001050001348001138001038000f38000534000c20000b20000a200002200009180008180007180005100003083001002 4 5 13 (.L 9 0xc20000818000c7c000918001d7c200574000d242005340005100 8 12) (.L 17 0x818000b20000718001a2c301b6800121c20134800206c00214c0011803011380018842018400010380010500004503005100 6 8)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a320p : ckA 10 69 4 8 1 true 31 0x951795198519841695139517941694195410950084208507950785098500843794078409840695039506940954068503850684085402949394119450941 (.X 38 0xf40000f30000f78001978301958001a58001d68301d7000145400144c000f78001908000f00001470001d7000146c00186c001a5800195800176020175800025800145400144c000f40001240001140000f30000e30000d30000b20000a200009200007100006100005100003082001003 4 5 19 (.L 17 0x145400144c000a54300a2000064c300610000b2000071000122c30124000111c301140000f40000f30000d300005342005100 21 20) (.L 15 0xf40000f30001240000e30000b48200b20000938200920000a2000152820145400144c00064c3006100005100 16 15)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a321m : ckA 11 69 4 8 1 false 40 0x78413951794179506950695198410851785039507940a84009500850a841a851084238516850a850985179519840a9409850a95085416841954169418540385008430951954069401944094029483940 (.X 48 0x201c000750000738000718000770000740001c44001140001d44000474200510002784000b9800219400243c00058c000b8800216400201c001360000578000f7c000770000500001e00001d44001c44001b5c001a5c00195c00185c00025c001634001524000f50000750001348000740001140000f38000738000d30000b280009200007180005100003083001002 6 7 28 (.L 23 0x750000738000f50000f3800243c00239020058c000578001b78201b5c00185c00195c001360002164001348002194002248200b88000a94200b28000b980006982007180 20 7) (.L 23 0x195c001b5c001a5c002164001e6c30057800086830092000278400058c001524000c9c200d3000248c30243c001f54300f7c001634000f5000205820201c0007500007180 23 25)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a321p : ckA 11 69 4 8 1 true 37 0x9517951a8519851a941a8419841695139517941694195410950084208500843a9507950a850785098507940a84078409840695039506940954068503850684085402949394119450941 (.X 42 0x176000175800178800177c001f78001590001788001780001c0800150000177c002384002284002078001b78001f78001d64001c64001a6c201a64000264001550001760001548001344001758001538001440001340001240001140000f30000e30000d30000b20000a200009200007100006100005100003082001003 4 6 13 (.L 29 0x1788001760002284000a60300a20002384000b20001d8c201d6400132c301340001c64001440002470201590001550001548001538001440001240000e30001344001140000d300007442007100005342005100006100 34 23) (.L 18 0x1550001548001538001440001240000e30001340000f30000b4c200b2000093c200920000a200018282017600017580006583006100 20 21)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a322m : ckA 12 1093 4 8 1 false 46 0xa85079516941695168413950b950b9406850b85069409541395108519851a851a940794085403850085009510843b8407841a84179419841954069507850b8519840a840a950b8419850795008420950854138512948394019440940 (.X 51 0x275c00179000178000176000265c001758001d98201d34000c58200d30001c3400237020118c001140002d24001fb00022ac0022a800280800291400284400024400275c00265c001b9400179000118c002284001780001f78001d34001c34001b6800076400176000175800154800144800134800114000093c000738000700000d3000092c0007280009200007180005100003082001003 4 5 13 (.X 10 0x7640007380007180007280014282014480015480029542029140005100 14 7 8 (.L 24 0x764000718001a64301b68002818302844001b94001140000f9430093c000840300920002d240024b43017900017600021603022840022a8002ca8301fb0001f78000e783007380 25 7) (.L 13 0x179000275c002d90202d24000b9c20092c0009200010202011400028440006a02007180007380 36 23)) (.L 27 0x718000728000738002818302844001428201448001e38201f78001140001348001fb0000840300920002b4c2022ac002ab02022a800092c00228400272c30275c0018842017600017800004803005100 6 7)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a322p : ckA 12 1093 4 8 1 true 43 0xa84079400850b941b8516940395069509540b84179507850b850095108420950a950a85179519851a94198407840b840685068409841a8419850a8500843b95085403850695179416941395195411945094129493941 (.X 46 0x1c98001c6c002870002770001c8400169c201640000f8420103c002a540020380015a4002870002770001c98002588002488002388001c8400207c000e7c001e30000230001d30001c6c000e6800195c00185c000500000740001640001550000c4c000a48000a4400103c000e34000c2c000a2400081000061c2006100005100000100003083001002 9 10 12 (.L 21 0xc4c000c2c001e30002a4c202a54001a2c200e68000d78200e340015a40020380025a4202588002380202388002488001b90201c6c0028700009a0300a240 19 12) (.L 33 0x1c98001c6c00199820195c00246c30248800185c00238800086020081000208c302038000510000e68001d14201d30000b68300c2c001e30000c4c000e68000d78200e34002a4c202a5400207c000e7c00155000127c200a48001150200a44000a240 38 28)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_4 :
    ckA 6 0 0 4 2 false 20 0x35115411350134015401251125015101240141013410541004033508540025045100040224104100 (.X 21 0x10000092000020000024800134800023c00113c00103c000730000e30000d30000728000b2800072000092000071400061400020c00040c0002000001000 15 17 13 (.L 12 0x730000720000e3000092000133830134800012420010000024800020000023c00113c0 12 7) (.L 14 0x23c00020000103c000100000b40200b28000904300920000728000720000730000d3000113430113c0 15 2)) = true ∧
    ckA 6 0 0 4 2 true 18 0x350954012505510135103410541004033500340054002510250051000402241024004100 (.X 20 0xa2c000a1c000310000300000340001140000a38000f38000a2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.L 13 0x310000300000610000200000d18300d2c000c08300c2c000a2c000a1c00081c0001202001000 4 3) (.L 11 0xa2c000a1c000d2c00091c0006342006100005242005100003100003000001000 11 10)) = true ∧
    ckA 7 0 0 4 2 false 25 0x3511641154113501640134015401251125015101240141010403641034105410650035086400540025045100040224104100 (.X 31 0x100000c3c000c34000c2c000c1800061400020000025c000250001858001758001548001448001348000c3c00113c00103c000c34000e34000c2c000c20000c18000b24000a2400081400071400061400020c00040c0002000001000 9 11 19 (.L 15 0xc3c000c3400103c000e34001540301548001338301348001448000250000200000100000a04300a24000b240 15 12) (.L 13 0x25c00025000175800144800185800154800116020113c00105420103c000c3c000c2c000b240 23 2)) = true ∧
    ckA 7 0 0 4 2 true 22 0x6401241034002510410024003509510025005401040265016400040351012505540035003510641034105410 (.X 28 0xb44000b38000b28000b54000c2800082400080800081c000c54000b54000b44001150001314001238000b38001140000c3c000e34000c28000b280008240005240008080007180005100003000002000001000 0 2 19 (.L 9 0xb38000b440012380011500003483003000001503001000002000 14 11) (.L 12 0xb44000b38001140000e340013403013140004343005100005240008240008080002000 17 11)) = true ∧
    ckA 8 64 0 4 2 false 30 0x340124106500251124013508750074104101740004035101250135113410250454006400541164115410641035015401640141005100740174110402 (.X 37 0x164c00124c00154c00144c000470000200000100000c50200d3000174c000400000300000674000470001b5c201b34001a48001954000d6000174c00164c00124c00154c00144c00124400102c000f24000338000d30000b2800092000061c0006140004000003000002000001000 5 6 19 (.L 9 0x154c00124c001954001244001d6430067400074430061c0006140 19 21) (.L 17 0x164c00124c000858200920001a48000f2400106830102c001c3c200470000b280004000001283001000002000005082006140 19 22)) = true ∧
    ckA 8 64 0 4 2 true 26 0x74017501650135096401540125055101741004037400351064103410541035006400340054002510250051000402241024004100 (.X 29 0x31000030000036400156420155000104400103c00036000036400176020175000165000155000104800134800104400103c000e2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.L 17 0x310000300000610000200000e18300e2c000c08300c2c000d2c00113430104400103c00093c20091c00081c0001202001000 4 3) (.L 15 0x104400103c000d44200d2c00093c20091c000e2c000a1c0006382006100005282005100003100003000001000 17 16)) = true ∧
    ckA 7 0 1 5 3 false 25 0x4621652146114511651136210621361162110521351152110512452065200513461865100620361406106210352005205210 (.X 30 0xc5c000c50000c04000c10000b2800040c00094800093c000c5c00185c000c50001650001550001340001240001140000f34000e34000c18000c04000c10000928000b2800091c00081c00060c00050c00040c0002000001000 0 1 3 (.L 15 0xc5c000c5000185c001650001360201340001158201140001240000948000928000b2800022c2002000001000 23 12) (.L 13 0x94800093c001240000f34001140000e34001644301650001538301550000c50000c040001000 18 9)) = true ∧
    ckA 7 0 1 5 3 true 22 0x611352045103620351065114619651046100621361062100620621136150512521005200513462045206520 (.X 25 0x33800062400061000030000101800035400085400055000033800133800122800054400103c000e34000330000830000a2c000624000a2400081c0006100005100003000002000001000 0 2 15 (.L 15 0x30000033800010000133800140420055000114c200544000510000610000624000a240012280002483002000 0 3) (.L 13 0x610000624000510000a24000544000a2c001344301338000d2c300e340003380003000002000 4 6)) = true ∧
    ckA 8 0 1 5 3 false 30 0x451152103520362136116211351146187610062146114621452062103614651075106521652075205211051305216511052006200610752175110512 (.X 41 0x82800081c001420000834000200000100000e34001520000500000400000300000570000440000674001c6c001538001a6000196000146000172400100c000e5800152000142000064c00123000112c00103c000e34000834000c08000828000b2800091c00081c0006040005000004000003000002000001000 1 6 22 (.L 11 0x81c00142000091c001460001724001960001d5c30067400136430064c0006040 7 8) (.L 16 0x828001420000b2800146000112c001a60001b44201c6c001268301230000570000c080005000002000001000006040 10 8)) = true ∧
    ckA 8 0 1 5 3 true 26 0x76114619751165110621361506116211051205134620752045206520461075104510651036200620361062103520052035105210 (.X 34 0x103800102800111800110800104c00115c00175800134800105400116400104c00115c001958001858001758001548001448001348001118001038001108001028000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 10 (.L 17 0x1118001108000610000200000710000300000f1c300f30000d0c300d30000e30001038001028000a200009200001242001000 6 17) (.L 15 0x1038001028000e30000a20000f30000b2000073c20071000052c2005100006100011180011080002000001000 14 16)) = true ∧
    ckA 9 128 1 5 3 false 35 0x36118521461845205211351146217610651075100610361406206210051285110520461145113621621152103520652175216520752005218610852006218510051365117511 (.X 44 0x70800050800040800060800030800144800144c002150001b18201a6c00190c201a64001458001654002238002150002068001460001f24000778001e74001458001448001c2c001a6c001a6400185400175400165400144c001234001104001004000e3c000e10000d30000b280009200007080006080005080004080003080001000 0 1 21 (.L 11 0x408000708000e10000778002238001e740011883011040010743010040001000 2 4) (.L 19 0x408000508000e10000814200920000e3c001f24001c3c301c2c000c7c200d30000b2800123400212830215000144800144c00004c2001000 2 4)) = true ∧
    ckA 9 128 1 5 3 true 30 0x851186117611461975116511062136150611621185200512051385104620752045206520461075104510651036200620361062103520052035105210 (.X 36 0x114c00114000121800120800115400127400197420196000155000115c001270001154001274001b70201b60001a6000196000175000165000155000121800114c001208001140000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 10 (.L 19 0x1218001208000610000200000710000300000f1c300f30000d0c300d30000e3000133830114c001140000a40200a200009200001242001000 6 18) (.L 17 0x114c001140000e4c200e30000a40200a20000f30000b2000073c20071000052c2005100006100012180012080002000001000 19 17)) = true ∧
    ckA 8 1 2 6 4 false 30 0x73106315731763157215621762147311731472173211631462163210630062207205630763006235728762007301730472417207320463016306320 (.X 32 0xe68000e5c000e3c000e34000c2c00043430040c000a74000a70000e68001b68000e5c00195c00185c00164c00154c00144c001240001140000e1c000e3c000e34000a2c000c2c000a2000092000061c30060c00050c00040c0002000001000 0 1 7 (.L 16 0xe68000e5c001b6800195c00166c20164c00146420144c00154c001d54200a74000a2c000c2c0002302002000001000 26 14) (.L 16 0xa74000a7000157430154c00127030124000144c00114000195030195c00184430185c000e5c000e3c00013c3001000 29 10)) = true ∧
    ckA 8 1 2 6 4 true 26 0x7215729762107311731472517217321073006220630573056307630062357205620762047301730472073204630163046206320 (.X 29 0xb30000b20000b6400136430134800104400103c000b58000b6400105c00185c00155830154800144800134800104400103c000b30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 13 (.L 17 0x104400103c00064430061000023c300200000710000300000e1c300e30000d0c300d30000b30000b200009200001242001000 17 16) (.L 15 0xb30000b20000e30000a2000073820071000052820051000061000111820104400103c00023c3002000001000 12 11)) = true ∧
    ckA 9 1 2 6 4 false 35 0x57285630163106306321462157317620172047241730732047211630073057215621473173211731632046300720763186317630073106318720862086300623062276218621 (.X 45 0x80c00070c00040c00027c00022800020000060c00050c000250001b18001b1400185030185c00023000226c00212400207800027c001e74001c2c001b18001b14001a30301a5c00195c00185c00105800153800025000130400120400104400103c000e34000230000228000b2800091000080c00070c00060c00050c00040c0002000001000 0 1 24 (.L 13 0x80c00070c000f2030103c00201c302078001058001e740013583013040012743012040001000 3 8) (.L 18 0x40c00080c000910000f2030103c002124001044000d84200e34001c44301c2c001538000b28001f5420027c0002280002000001000 3 4)) = true ∧
    ckA 9 1 2 6 4 true 30 0x72187215729862176210731173147251721732107300622063006235730863056307630572086205620762047301730472073204630163046206320 (.X 36 0x103800102800124c001244001074001268001a64001574301550001060001270001074001268001c64001b64001a6400176030175000165000155000124c001038001244001028000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 13 (.L 19 0x124c00124400064c300610000244300200000710000300000f1c300f30000d0c300d30000e30001038001028000a200009200001242001000 19 18) (.L 17 0x1038001028000e30000a20000f30000b2000073c20071000052c20051000061000131820124c0012440002443002000001000 14 16)) = true ∧
    ckA 10 257 2 6 4 false 40 0x731963106319621573186317631572186215621762147311731472173211631462163219630063006220720062396208630563076309720872057288620762007301730472417207320463016306320 (.X 44 0x119c00139800119400139000115400135000134800114000094020092000044830040c00119c001398001194001390002384002284002074001f74001e74001c64001b64001a6400185800175800131c001154001350001130001348001140000f34000e34000b30200b20000a2000092000061c30060c00050c00040c0002000001000 0 1 7 (.L 22 0x1398001390002298202284001f90201f74002384002074001c8c201c64001a80201a64001b6400276c20119c001154000f54200f34000e340002382002000001000 38 19) (.L 18 0x119c001194001b9c301b64001894301858001a64001758002068302074001e5c301e74001f7400247c3013900013500001503001000 39 17)) = true ∧
    ckA 10 257 2 6 4 true 34 0x4725472017300630573017318621863007307630563046305620572096214620732047308721762086206320163073211721762157299620072196300731062306229721 (.X 40 0x608000408000308000508001c0c300a70000914300a24001e0400016400014c00010000212800118000117c001e04001d60000a70001b4c201b2000186800016400185c00163000153800143800014c000c48001140000f0020083c000e34000c2c000a2400081c0006080005080004080003080001000 11 12 7 (.L 18 0x608000408000d18200e34001a10201868001438001d6000205020118000107420114000117c00197c200164001e04000b78300c2c0 2 6) (.L 13 0x408000608001a10201868000d18200e3400185c00153800165c201630001254200c48000c2c0 2 4)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b000m : ckA 6 0 0 4 2 false 20 0x35115411350134015401251125015101240141013410541004033508540025045100040224104100 (.X 21 0x10000092000020000024800134800023c00113c00103c000730000e30000d30000728000b2800072000092000071400061400020c00040c0002000001000 15 17 13 (.L 12 0x730000720000e3000092000133830134800012420010000024800020000023c00113c0 12 7) (.L 14 0x23c00020000103c000100000b40200b28000904300920000728000720000730000d3000113430113c0 15 2)) = true := g_4.1
lemma c_b000p : ckA 6 0 0 4 2 true 18 0x350954012505510135103410541004033500340054002510250051000402241024004100 (.X 20 0xa2c000a1c000310000300000340001140000a38000f38000a2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.L 13 0x310000300000610000200000d18300d2c000c08300c2c000a2c000a1c00081c0001202001000 4 3) (.L 11 0xa2c000a1c000d2c00091c0006342006100005242005100003100003000001000 11 10)) = true := g_4.2.1
lemma c_b001m : ckA 7 0 0 4 2 false 25 0x3511641154113501640134015401251125015101240141010403641034105410650035086400540025045100040224104100 (.X 31 0x100000c3c000c34000c2c000c1800061400020000025c000250001858001758001548001448001348000c3c00113c00103c000c34000e34000c2c000c20000c18000b24000a2400081400071400061400020c00040c0002000001000 9 11 19 (.L 15 0xc3c000c3400103c000e34001540301548001338301348001448000250000200000100000a04300a24000b240 15 12) (.L 13 0x25c00025000175800144800185800154800116020113c00105420103c000c3c000c2c000b240 23 2)) = true := g_4.2.2.1
lemma c_b001p : ckA 7 0 0 4 2 true 22 0x6401241034002510410024003509510025005401040265016400040351012505540035003510641034105410 (.X 28 0xb44000b38000b28000b54000c2800082400080800081c000c54000b54000b44001150001314001238000b38001140000c3c000e34000c28000b280008240005240008080007180005100003000002000001000 0 2 19 (.L 9 0xb38000b440012380011500003483003000001503001000002000 14 11) (.L 12 0xb44000b38001140000e340013403013140004343005100005240008240008080002000 17 11)) = true := g_4.2.2.2.1
lemma c_b002m : ckA 8 64 0 4 2 false 30 0x340124106500251124013508750074104101740004035101250135113410250454006400541164115410641035015401640141005100740174110402 (.X 37 0x164c00124c00154c00144c000470000200000100000c50200d3000174c000400000300000674000470001b5c201b34001a48001954000d6000174c00164c00124c00154c00144c00124400102c000f24000338000d30000b2800092000061c0006140004000003000002000001000 5 6 19 (.L 9 0x154c00124c001954001244001d6430067400074430061c0006140 19 21) (.L 17 0x164c00124c000858200920001a48000f2400106830102c001c3c200470000b280004000001283001000002000005082006140 19 22)) = true := g_4.2.2.2.2.1
lemma c_b002p : ckA 8 64 0 4 2 true 26 0x74017501650135096401540125055101741004037400351064103410541035006400340054002510250051000402241024004100 (.X 29 0x31000030000036400156420155000104400103c00036000036400176020175000165000155000104800134800104400103c000e2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.L 17 0x310000300000610000200000e18300e2c000c08300c2c000d2c00113430104400103c00093c20091c00081c0001202001000 4 3) (.L 15 0x104400103c000d44200d2c00093c20091c000e2c000a1c0006382006100005282005100003100003000001000 17 16)) = true := g_4.2.2.2.2.2.1
lemma c_b010m : ckA 7 0 1 5 3 false 25 0x4621652146114511651136210621361162110521351152110512452065200513461865100620361406106210352005205210 (.X 30 0xc5c000c50000c04000c10000b2800040c00094800093c000c5c00185c000c50001650001550001340001240001140000f34000e34000c18000c04000c10000928000b2800091c00081c00060c00050c00040c0002000001000 0 1 3 (.L 15 0xc5c000c5000185c001650001360201340001158201140001240000948000928000b2800022c2002000001000 23 12) (.L 13 0x94800093c001240000f34001140000e34001644301650001538301550000c50000c040001000 18 9)) = true := g_4.2.2.2.2.2.2.1
lemma c_b010p : ckA 7 0 1 5 3 true 22 0x611352045103620351065114619651046100621361062100620621136150512521005200513462045206520 (.X 25 0x33800062400061000030000101800035400085400055000033800133800122800054400103c000e34000330000830000a2c000624000a2400081c0006100005100003000002000001000 0 2 15 (.L 15 0x30000033800010000133800140420055000114c200544000510000610000624000a240012280002483002000 0 3) (.L 13 0x610000624000510000a24000544000a2c001344301338000d2c300e340003380003000002000 4 6)) = true := g_4.2.2.2.2.2.2.2.1
lemma c_b011m : ckA 8 0 1 5 3 false 30 0x451152103520362136116211351146187610062146114621452062103614651075106521652075205211051305216511052006200610752175110512 (.X 41 0x82800081c001420000834000200000100000e34001520000500000400000300000570000440000674001c6c001538001a6000196000146000172400100c000e5800152000142000064c00123000112c00103c000e34000834000c08000828000b2800091c00081c0006040005000004000003000002000001000 1 6 22 (.L 11 0x81c00142000091c001460001724001960001d5c30067400136430064c0006040 7 8) (.L 16 0x828001420000b2800146000112c001a60001b44201c6c001268301230000570000c080005000002000001000006040 10 8)) = true := g_4.2.2.2.2.2.2.2.2.1
lemma c_b011p : ckA 8 0 1 5 3 true 26 0x76114619751165110621361506116211051205134620752045206520461075104510651036200620361062103520052035105210 (.X 34 0x103800102800111800110800104c00115c00175800134800105400116400104c00115c001958001858001758001548001448001348001118001038001108001028000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 10 (.L 17 0x1118001108000610000200000710000300000f1c300f30000d0c300d30000e30001038001028000a200009200001242001000 6 17) (.L 15 0x1038001028000e30000a20000f30000b2000073c20071000052c2005100006100011180011080002000001000 14 16)) = true := g_4.2.2.2.2.2.2.2.2.2.1
lemma c_b012m : ckA 9 128 1 5 3 false 35 0x36118521461845205211351146217610651075100610361406206210051285110520461145113621621152103520652175216520752005218610852006218510051365117511 (.X 44 0x70800050800040800060800030800144800144c002150001b18201a6c00190c201a64001458001654002238002150002068001460001f24000778001e74001458001448001c2c001a6c001a6400185400175400165400144c001234001104001004000e3c000e10000d30000b280009200007080006080005080004080003080001000 0 1 21 (.L 11 0x408000708000e10000778002238001e740011883011040010743010040001000 2 4) (.L 19 0x408000508000e10000814200920000e3c001f24001c3c301c2c000c7c200d30000b2800123400212830215000144800144c00004c2001000 2 4)) = true := g_4.2.2.2.2.2.2.2.2.2.2.1
lemma c_b012p : ckA 9 128 1 5 3 true 30 0x851186117611461975116511062136150611621185200512051385104620752045206520461075104510651036200620361062103520052035105210 (.X 36 0x114c00114000121800120800115400127400197420196000155000115c001270001154001274001b70201b60001a6000196000175000165000155000121800114c001208001140000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 10 (.L 19 0x1218001208000610000200000710000300000f1c300f30000d0c300d30000e3000133830114c001140000a40200a200009200001242001000 6 18) (.L 17 0x114c001140000e4c200e30000a40200a20000f30000b2000073c20071000052c2005100006100012180012080002000001000 19 17)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b020m : ckA 8 1 2 6 4 false 30 0x73106315731763157215621762147311731472173211631462163210630062207205630763006235728762007301730472417207320463016306320 (.X 32 0xe68000e5c000e3c000e34000c2c00043430040c000a74000a70000e68001b68000e5c00195c00185c00164c00154c00144c001240001140000e1c000e3c000e34000a2c000c2c000a2000092000061c30060c00050c00040c0002000001000 0 1 7 (.L 16 0xe68000e5c001b6800195c00166c20164c00146420144c00154c001d54200a74000a2c000c2c0002302002000001000 26 14) (.L 16 0xa74000a7000157430154c00127030124000144c00114000195030195c00184430185c000e5c000e3c00013c3001000 29 10)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b020p : ckA 8 1 2 6 4 true 26 0x7215729762107311731472517217321073006220630573056307630062357205620762047301730472073204630163046206320 (.X 29 0xb30000b20000b6400136430134800104400103c000b58000b6400105c00185c00155830154800144800134800104400103c000b30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 13 (.L 17 0x104400103c00064430061000023c300200000710000300000e1c300e30000d0c300d30000b30000b200009200001242001000 17 16) (.L 15 0xb30000b20000e30000a2000073820071000052820051000061000111820104400103c00023c3002000001000 12 11)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b021m : ckA 9 1 2 6 4 false 35 0x57285630163106306321462157317620172047241730732047211630073057215621473173211731632046300720763186317630073106318720862086300623062276218621 (.X 45 0x80c00070c00040c00027c00022800020000060c00050c000250001b18001b1400185030185c00023000226c00212400207800027c001e74001c2c001b18001b14001a30301a5c00195c00185c00105800153800025000130400120400104400103c000e34000230000228000b2800091000080c00070c00060c00050c00040c0002000001000 0 1 24 (.L 13 0x80c00070c000f2030103c00201c302078001058001e740013583013040012743012040001000 3 8) (.L 18 0x40c00080c000910000f2030103c002124001044000d84200e34001c44301c2c001538000b28001f5420027c0002280002000001000 3 4)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b021p : ckA 9 1 2 6 4 true 30 0x72187215729862176210731173147251721732107300622063006235730863056307630572086205620762047301730472073204630163046206320 (.X 36 0x103800102800124c001244001074001268001a64001574301550001060001270001074001268001c64001b64001a6400176030175000165000155000124c001038001244001028000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 13 (.L 19 0x124c00124400064c300610000244300200000710000300000f1c300f30000d0c300d30000e30001038001028000a200009200001242001000 19 18) (.L 17 0x1038001028000e30000a20000f30000b2000073c20071000052c20051000061000131820124c0012440002443002000001000 14 16)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b022m : ckA 10 257 2 6 4 false 40 0x731963106319621573186317631572186215621762147311731472173211631462163219630063006220720062396208630563076309720872057288620762007301730472417207320463016306320 (.X 44 0x119c00139800119400139000115400135000134800114000094020092000044830040c00119c001398001194001390002384002284002074001f74001e74001c64001b64001a6400185800175800131c001154001350001130001348001140000f34000e34000b30200b20000a2000092000061c30060c00050c00040c0002000001000 0 1 7 (.L 22 0x1398001390002298202284001f90201f74002384002074001c8c201c64001a80201a64001b6400276c20119c001154000f54200f34000e340002382002000001000 38 19) (.L 18 0x119c001194001b9c301b64001894301858001a64001758002068302074001e5c301e74001f7400247c3013900013500001503001000 39 17)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b022p : ckA 10 257 2 6 4 true 34 0x4725472017300630573017318621863007307630563046305620572096214620732047308721762086206320163073211721762157299620072196300731062306229721 (.X 40 0x608000408000308000508001c0c300a70000914300a24001e0400016400014c00010000212800118000117c001e04001d60000a70001b4c201b2000186800016400185c00163000153800143800014c000c48001140000f0020083c000e34000c2c000a2400081c0006080005080004080003080001000 11 12 7 (.L 18 0x608000408000d18200e34001a10201868001438001d6000205020118000107420114000117c00197c200164001e04000b78300c2c0 2 6) (.L 13 0x408000608001a10201868000d18200e3400185c00153800165c201630001254200c48000c2c0 2 4)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_5 :
    ckA 7 4 0 5 3 false 21 0x461165114601450165012611260161012501510145106510050346086500610005022510510036042600 (.X 22 0x308000a2400040800044c00144c000440001240001140000834000f34000e3400082c000c2c000824000a240008180007180004140000140004080003080001003 16 18 16 (.L 12 0x834000824000f34000a2400143c30144c00032820030800044c0004080004400012400 13 8) (.L 14 0x440000408001140000308000c44200c2c000a0c300a2400082c000824000834000e340012383012400 16 4)) = true ∧
    ckA 7 4 0 5 3 true 19 0x4609650161014610451065100503460045006500261026006100050225102500510036052601 (.X 21 0xc34000c24000518000508000544001244000c40000040000c34000f34000e34000c24000b24000a240005180008180007180005080004080003080001003 2 3 7 (.L 13 0x518000508000818000408000f20300f34000e10300e34000c34000c24000a240003282003080 6 5) (.L 11 0xc34000c24000f34000b2400083c20081800072c2007180005180005080003080 13 12)) = true ∧
    ckA 8 4 0 5 3 false 26 0x46117511651146017501450165012611260161012501510105037510451065107600460875006500610005022510510036042600 (.X 32 0x308000d40000d38000d30000d1c00071800040800046000045400195c00185c00164c00154c00144c000d40001240001140000d38000f38000d30000d24000d1c000c28000b280009180008180007180004140000140004080003080001003 10 12 22 (.L 15 0xd40000d38001140000f3800164430164c00143c30144c00154c000454000408000308000b0c300b28000c280 16 13) (.L 13 0x46000045400185c00154c00195c00164c001264201240001158201140000d40000d30000c280 24 4)) = true ∧
    ckA 8 4 0 5 3 true 23 0x45104610460025106500450026002610250065014609750061016510050375107501760151006100050236052601 (.X 29 0x81c000408000308000b20000a2000060800050800122c000d18000d1400162400152400125000044c00124400034000033c000438000d30000028000b20000a2000091c00081c0006080005080004080003080001003 7 9 22 (.L 12 0x30800040800034000043800144030125000113830124400122c000b2000081c00091c0 2 3) (.L 9 0x40800030800044c00033c00164c30162400153c30152400091c0 2 4)) = true ∧
    ckA 9 132 0 5 3 false 31 0x4611250176002611450175104608460161008511860051016101260185006510451065007500651175110503851065017501510025100502850136042600 (.X 38 0x92000051000150c000308001324001224000940000c40200d3000050c00160c001424000b78001d4c001c50201c34001600001b4800076800193c000d6000075c00050c00160c00150c001424001324001224001244000940000f38000d30000b280009200007180005100003080001003 6 7 22 (.L 9 0x1324001224001d4c001244001a7430076800174430075c0007180 9 19) (.L 17 0x92000122400192020193c001b48000f38001e6c300b78000438200510000b2800050c00152830150c0003080006082007180 8 9)) = true ∧
    ckA 9 132 0 5 3 true 27 0x850186017601460975016501610185100503850046107510451065104600750045006500261026006100050225102500510036052601 (.X 30 0x51800050800056800166820165400124c00124400056400056800186420185400175400165400125000005000124c001244001034000f34000e34000c24000b24000a240005180008180007180005080004080003080001003 2 3 7 (.L 17 0x518000508000818000408001020301034000e10300e34000f3400133c30124c001244000b44200b24000a240003282003080 6 5) (.L 15 0x124c001244000f4c200f34000b44200b24001034000c240008402008180007302007180005180005080003080 19 18)) = true ∧
    ckA 8 8 1 6 4 false 26 0x57217621571156117611372107213711721106213611621106125620762006135718761007200710721036200620621047143710 (.X 31 0xd60000d54000d0c000d18000c2c000614000a4c000a40000d60001960000d54001754001654001444001344001244001038000f38000d1c000d0c000d18000a2c000c2c000a200009200007140000140006140004080003080001003 2 3 4 (.L 15 0xd60000d5400196000175400146420144400125c201244001344000a4c000a2c000c2c0004302004080003080 24 13) (.L 13 0xa4c000a40001344001038001244000f3800174830175400163c301654000d54000d0c0003080 19 10)) = true ∧
    ckA 8 8 1 6 4 true 23 0x56205720362037105610571037206210361057197211761007110721762006137210761106200720061247153711 (.X 31 0xb1c00081c000a1c00091c000408000308000a3000093000050800162000152000043c000f50001318000b48000b44000640000f38000534000030000a30000930000b1c000a1c00091c00081c00060c0005080004080003080001003 3 6 4 (.L 12 0x81c000b1c001620000b48001458200f50000e48200f3800043c00040800030800060c0 7 8) (.L 9 0xb1c00081c000b4400152000134420131800105420064000060c0 7 11)) = true ∧
    ckA 9 8 1 6 4 false 31 0x5721862176215711861156117611372107213711721106213611621106120613862056207620871057188610761007200710721036200620621047143710 (.X 41 0xf58001074000f4c001068000f3800100c001018000f24000920000614000f58001074000f4c001068001e70001d70001b60001a6000196000175000165000155000134400124400101c000f3800100c000f2c001018000f24000e30000d30000b20000a200009200007140000140006140004080003080001003 2 3 4 (.L 18 0x1074001068001d70001a60001e70001b6000177820175000156c201550001650000f58000f38000e30000d300004342004080003080 29 16) (.L 14 0xf58000f4c001650001344001550001244001b54301b60001948301960001a6000106800100c0003080 22 15)) = true ∧
    ckA 9 8 1 6 4 true 27 0x871157198611761107210711721106120613572086205620762057108610561076103720072037107210362006203610621047153711 (.X 35 0x124000123000132000131000125400136000185c001550001258001368001254001360001a5c00195c00185c001650000050001550001320001240001310001230001138001038000f38000d28000c28000b280009180008180007180005080004080003080001003 2 3 10 (.L 17 0x1320001310000818000408000918000508001124301138000f14300f38001038001240001230000c28000b2800032c2003080 8 19) (.L 15 0x1240001230001038000c28001138000d280009442009180007342007180008180013200013100004080003080 16 18)) = true ∧
    ckA 10 264 1 6 4 false 36 0x962196115721862176215711861156117611372107213711721106213611621196200612061396108620562076209710871057188610761007200710721036200620621047143710 (.X 43 0x116400128c00115800128800114c00120c00121800114000094020092000061400116400128c00115800128800217c00207c001e6c001d6c001c6c001a5c00195c00185c00165000155000121c00114c00120c001130001218001140000f34000e34000b30200b20000a200009200007140000140006140004080003080001003 2 3 4 (.L 21 0x128c00128800208c20207c001d88201d6c00217c001e6c001a84201a5c00187820185c00195c00116400114c000f4c200f34000e340004382004080003080 35 18) (.L 15 0x116400115800195c00165000185c001550001e60301e6c001c54301c6c001d6c00227430128800120c0003080 25 17)) = true ∧
    ckA 10 264 1 6 4 true 31 0x8711571086103720861157208620721037109711062007200721761056109610762056203610761157199620061296116210362072110613071147153711 (.X 38 0x142000132000033c00032400030800152000120c00040800081c000650000448001e54200b7800174c001d4400117000176c001a1c200b6800193800183800175800152000142000132000120c00040000114000033c000e34000630000b2800032400081c0006140004080003080001003 14 24 24 (.L 11 0x132000142000174c00065000176c00061400196c301938000d14300e340018380 8 19) (.L 16 0x132000142000174c000650001758000630001d58301d44001030301140001170000f7030033c0003240018242018380 8 19)) = true ∧
    ckA 9 17 2 7 5 false 31 0x831073168318731682167218721483118314821832117314721732107300722082067308730072368288720083018301820832047301730732058244820 (.X 33 0xf6c000f60000f40000f38000d30000638300614000b78000b74000f6c001c6c000f60001a60001960001750001650001550001344001244000f20000f40000f38000b30000d30000b24000a240007203007140000140006140004080003080001003 2 3 7 (.L 16 0xf6c000f60001c6c001a60001770201750001568201550001650001e58200b78000b30000d300004342004080003080 27 15) (.L 16 0xb78000b74001678301650001374301344001550001244001a54301a60001948301960000f60000f400003403003080 30 11)) = true ∧
    ckA 9 17 2 7 5 true 27 0x82168298721083118311821832108300722073068306730873007236820672087204830183048208320473017304720732058254821 (.X 30 0xd38000d28000d6800156830155000124c001244000d5c000d6800126000196000165c30165000005000155000124c001244000d38001038000f38000d28000c28000b280009180008180007180005080004080003080001003 2 3 13 (.L 17 0x124c00124400084c300818000444300408000918000508001024301038000f14300f38000d38000d28000b2800032c2003080 19 18) (.L 15 0xd38000d28001038000c2800094020091800073020071800081800132020124c0012440004443004080003080 14 13)) = true ∧
    ckA 10 17 2 7 5 false 36 0x83107316831973187316821972167218721483118314821832117314721732107300722082007239730673087309820682897208720083018301820832047301730732058244820 (.X 43 0x108c00128000108800127400103c00124c001244001028000a2400064430061400108c00128000108800127400217c00207c001e6c001d6c001c6c001a5c00195c00185c00165000155000122000103c00124c001030001244001028000f34000e34000c24000b24000a240007203007140000140006140004080003080001003 2 3 7 (.L 19 0x128000127400207c001d6c00217c001e6c001a84201a5c00187820185c00195c00236420108c00103c000f34000e340004382004080003080 32 18) (.L 17 0x108c00108800198c30195c00168830165000185c001550001e60301e6c001c54301c6c001d6c00127400124c00034c3003080 35 16)) = true ∧
    ckA 10 17 2 7 5 true 31 0x1730183118304830683068200730982197210831973097208720672083204820873067304720872168290722083007230821732047308321182158254821 (.X 38 0x92000141c00131c00071800182400172400162400151c000218300308000578001d54300374000b5c00107000124c00106c000b58001a3800143800126400182400172400162400151c00141c00131c00030000124400103c000e34000530000b280009200007180005100003080001003 7 20 4 (.L 14 0x920001824001c20301070001e6030057800106c000510001a6c301a38000d10300e3400143800141c0 8 9) (.L 15 0x920001824001c20301070001e6030057800103c00053000193c30126400113030124400124c00131c00141c0 8 9)) = true ∧
    ckA 11 529 2 7 5 false 41 0x831a7310731a72168319731873168219721672187214831183148218321173147217321a7300730072208200723a720973067308730a8209820682897208720083018301820832047301730732058244820 (.X 45 0x12a000149c00129800149400125800145400144c001244000a44200a2400064c3006140012a000149c001298001494002488002388002178002078001f78001d68001c68001b6800195c00185c00142000125800145400123400144c001244001038000f38000c34200c24000b24000a240007203007140000140006140004080003080001003 2 3 7 (.L 22 0x149c00149400239c202388002094202078002488002178001d90201d68001b84201b68001c680028702012a0001258001058201038000f3800043c2004080003080 39 20) (.L 18 0x12a0001298001ca0301c6800199830195c001b6800185c00216c302178001f60301f780020780025803014940014540003543003080 40 18)) = true ∧
    ckA 11 529 2 7 5 true 35 0x683048201830483083206730972068200730083018310831a7300821a8210722a721872067200723a72047304720832118218730973068299821732017308721972158254821 (.X 43 0x163c000f3800173c000f54001a4c00136400185c300b60000a54300b2800135000134800065020060c000248200308000988002178002078001f78000974001c44001b44001a4c00136400002c000b6000173c00163c000f54001350001348001140000f38000534000530000b2800092000070c00060c0005100003080001003 4 5 7 (.L 18 0xf3800163c001c38201c44000858200920001b4400098800216c202178001f88201f78002078001980201364001a4c0004683005100 14 15) (.L 13 0x163c000f38000858200920001c38201c44000974001140000d74200534000c402005300005100 15 22)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b100m : ckA 7 4 0 5 3 false 21 0x461165114601450165012611260161012501510145106510050346086500610005022510510036042600 (.X 22 0x308000a2400040800044c00144c000440001240001140000834000f34000e3400082c000c2c000824000a240008180007180004140000140004080003080001003 16 18 16 (.L 12 0x834000824000f34000a2400143c30144c00032820030800044c0004080004400012400 13 8) (.L 14 0x440000408001140000308000c44200c2c000a0c300a2400082c000824000834000e340012383012400 16 4)) = true := g_5.1
lemma c_b100p : ckA 7 4 0 5 3 true 19 0x4609650161014610451065100503460045006500261026006100050225102500510036052601 (.X 21 0xc34000c24000518000508000544001244000c40000040000c34000f34000e34000c24000b24000a240005180008180007180005080004080003080001003 2 3 7 (.L 13 0x518000508000818000408000f20300f34000e10300e34000c34000c24000a240003282003080 6 5) (.L 11 0xc34000c24000f34000b2400083c20081800072c2007180005180005080003080 13 12)) = true := g_5.2.1
lemma c_b101m : ckA 8 4 0 5 3 false 26 0x46117511651146017501450165012611260161012501510105037510451065107600460875006500610005022510510036042600 (.X 32 0x308000d40000d38000d30000d1c00071800040800046000045400195c00185c00164c00154c00144c000d40001240001140000d38000f38000d30000d24000d1c000c28000b280009180008180007180004140000140004080003080001003 10 12 22 (.L 15 0xd40000d38001140000f3800164430164c00143c30144c00154c000454000408000308000b0c300b28000c280 16 13) (.L 13 0x46000045400185c00154c00195c00164c001264201240001158201140000d40000d30000c280 24 4)) = true := g_5.2.2.1
lemma c_b101p : ckA 8 4 0 5 3 true 23 0x45104610460025106500450026002610250065014609750061016510050375107501760151006100050236052601 (.X 29 0x81c000408000308000b20000a2000060800050800122c000d18000d1400162400152400125000044c00124400034000033c000438000d30000028000b20000a2000091c00081c0006080005080004080003080001003 7 9 22 (.L 12 0x30800040800034000043800144030125000113830124400122c000b2000081c00091c0 2 3) (.L 9 0x40800030800044c00033c00164c30162400153c30152400091c0 2 4)) = true := g_5.2.2.2.1
lemma c_b102m : ckA 9 132 0 5 3 false 31 0x4611250176002611450175104608460161008511860051016101260185006510451065007500651175110503851065017501510025100502850136042600 (.X 38 0x92000051000150c000308001324001224000940000c40200d3000050c00160c001424000b78001d4c001c50201c34001600001b4800076800193c000d6000075c00050c00160c00150c001424001324001224001244000940000f38000d30000b280009200007180005100003080001003 6 7 22 (.L 9 0x1324001224001d4c001244001a7430076800174430075c0007180 9 19) (.L 17 0x92000122400192020193c001b48000f38001e6c300b78000438200510000b2800050c00152830150c0003080006082007180 8 9)) = true := g_5.2.2.2.2.1
lemma c_b102p : ckA 9 132 0 5 3 true 27 0x850186017601460975016501610185100503850046107510451065104600750045006500261026006100050225102500510036052601 (.X 30 0x51800050800056800166820165400124c00124400056400056800186420185400175400165400125000005000124c001244001034000f34000e34000c24000b24000a240005180008180007180005080004080003080001003 2 3 7 (.L 17 0x518000508000818000408001020301034000e10300e34000f3400133c30124c001244000b44200b24000a240003282003080 6 5) (.L 15 0x124c001244000f4c200f34000b44200b24001034000c240008402008180007302007180005180005080003080 19 18)) = true := g_5.2.2.2.2.2.1
lemma c_b110m : ckA 8 8 1 6 4 false 26 0x57217621571156117611372107213711721106213611621106125620762006135718761007200710721036200620621047143710 (.X 31 0xd60000d54000d0c000d18000c2c000614000a4c000a40000d60001960000d54001754001654001444001344001244001038000f38000d1c000d0c000d18000a2c000c2c000a200009200007140000140006140004080003080001003 2 3 4 (.L 15 0xd60000d5400196000175400146420144400125c201244001344000a4c000a2c000c2c0004302004080003080 24 13) (.L 13 0xa4c000a40001344001038001244000f3800174830175400163c301654000d54000d0c0003080 19 10)) = true := g_5.2.2.2.2.2.2.1
lemma c_b110p : ckA 8 8 1 6 4 true 23 0x56205720362037105610571037206210361057197211761007110721762006137210761106200720061247153711 (.X 31 0xb1c00081c000a1c00091c000408000308000a3000093000050800162000152000043c000f50001318000b48000b44000640000f38000534000030000a30000930000b1c000a1c00091c00081c00060c0005080004080003080001003 3 6 4 (.L 12 0x81c000b1c001620000b48001458200f50000e48200f3800043c00040800030800060c0 7 8) (.L 9 0xb1c00081c000b4400152000134420131800105420064000060c0 7 11)) = true := g_5.2.2.2.2.2.2.2.1
lemma c_b111m : ckA 9 8 1 6 4 false 31 0x5721862176215711861156117611372107213711721106213611621106120613862056207620871057188610761007200710721036200620621047143710 (.X 41 0xf58001074000f4c001068000f3800100c001018000f24000920000614000f58001074000f4c001068001e70001d70001b60001a6000196000175000165000155000134400124400101c000f3800100c000f2c001018000f24000e30000d30000b20000a200009200007140000140006140004080003080001003 2 3 4 (.L 18 0x1074001068001d70001a60001e70001b6000177820175000156c201550001650000f58000f38000e30000d300004342004080003080 29 16) (.L 14 0xf58000f4c001650001344001550001244001b54301b60001948301960001a6000106800100c0003080 22 15)) = true := g_5.2.2.2.2.2.2.2.2.1
lemma c_b111p : ckA 9 8 1 6 4 true 27 0x871157198611761107210711721106120613572086205620762057108610561076103720072037107210362006203610621047153711 (.X 35 0x124000123000132000131000125400136000185c001550001258001368001254001360001a5c00195c00185c001650000050001550001320001240001310001230001138001038000f38000d28000c28000b280009180008180007180005080004080003080001003 2 3 10 (.L 17 0x1320001310000818000408000918000508001124301138000f14300f38001038001240001230000c28000b2800032c2003080 8 19) (.L 15 0x1240001230001038000c28001138000d280009442009180007342007180008180013200013100004080003080 16 18)) = true := g_5.2.2.2.2.2.2.2.2.2.1
lemma c_b112m : ckA 10 264 1 6 4 false 36 0x962196115721862176215711861156117611372107213711721106213611621196200612061396108620562076209710871057188610761007200710721036200620621047143710 (.X 43 0x116400128c00115800128800114c00120c00121800114000094020092000061400116400128c00115800128800217c00207c001e6c001d6c001c6c001a5c00195c00185c00165000155000121c00114c00120c001130001218001140000f34000e34000b30200b20000a200009200007140000140006140004080003080001003 2 3 4 (.L 21 0x128c00128800208c20207c001d88201d6c00217c001e6c001a84201a5c00187820185c00195c00116400114c000f4c200f34000e340004382004080003080 35 18) (.L 15 0x116400115800195c00165000185c001550001e60301e6c001c54301c6c001d6c00227430128800120c0003080 25 17)) = true := g_5.2.2.2.2.2.2.2.2.2.2.1
lemma c_b112p : ckA 10 264 1 6 4 true 31 0x8711571086103720861157208620721037109711062007200721761056109610762056203610761157199620061296116210362072110613071147153711 (.X 38 0x142000132000033c00032400030800152000120c00040800081c000650000448001e54200b7800174c001d4400117000176c001a1c200b6800193800183800175800152000142000132000120c00040000114000033c000e34000630000b2800032400081c0006140004080003080001003 14 24 24 (.L 11 0x132000142000174c00065000176c00061400196c301938000d14300e340018380 8 19) (.L 16 0x132000142000174c000650001758000630001d58301d44001030301140001170000f7030033c0003240018242018380 8 19)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b120m : ckA 9 17 2 7 5 false 31 0x831073168318731682167218721483118314821832117314721732107300722082067308730072368288720083018301820832047301730732058244820 (.X 33 0xf6c000f60000f40000f38000d30000638300614000b78000b74000f6c001c6c000f60001a60001960001750001650001550001344001244000f20000f40000f38000b30000d30000b24000a240007203007140000140006140004080003080001003 2 3 7 (.L 16 0xf6c000f60001c6c001a60001770201750001568201550001650001e58200b78000b30000d300004342004080003080 27 15) (.L 16 0xb78000b74001678301650001374301344001550001244001a54301a60001948301960000f60000f400003403003080 30 11)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b120p : ckA 9 17 2 7 5 true 27 0x82168298721083118311821832108300722073068306730873007236820672087204830183048208320473017304720732058254821 (.X 30 0xd38000d28000d6800156830155000124c001244000d5c000d6800126000196000165c30165000005000155000124c001244000d38001038000f38000d28000c28000b280009180008180007180005080004080003080001003 2 3 13 (.L 17 0x124c00124400084c300818000444300408000918000508001024301038000f14300f38000d38000d28000b2800032c2003080 19 18) (.L 15 0xd38000d28001038000c2800094020091800073020071800081800132020124c0012440004443004080003080 14 13)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b121m : ckA 10 17 2 7 5 false 36 0x83107316831973187316821972167218721483118314821832117314721732107300722082007239730673087309820682897208720083018301820832047301730732058244820 (.X 43 0x108c00128000108800127400103c00124c001244001028000a2400064430061400108c00128000108800127400217c00207c001e6c001d6c001c6c001a5c00195c00185c00165000155000122000103c00124c001030001244001028000f34000e34000c24000b24000a240007203007140000140006140004080003080001003 2 3 7 (.L 19 0x128000127400207c001d6c00217c001e6c001a84201a5c00187820185c00195c00236420108c00103c000f34000e340004382004080003080 32 18) (.L 17 0x108c00108800198c30195c00168830165000185c001550001e60301e6c001c54301c6c001d6c00127400124c00034c3003080 35 16)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b121p : ckA 10 17 2 7 5 true 31 0x1730183118304830683068200730982197210831973097208720672083204820873067304720872168290722083007230821732047308321182158254821 (.X 38 0x92000141c00131c00071800182400172400162400151c000218300308000578001d54300374000b5c00107000124c00106c000b58001a3800143800126400182400172400162400151c00141c00131c00030000124400103c000e34000530000b280009200007180005100003080001003 7 20 4 (.L 14 0x920001824001c20301070001e6030057800106c000510001a6c301a38000d10300e3400143800141c0 8 9) (.L 15 0x920001824001c20301070001e6030057800103c00053000193c30126400113030124400124c00131c00141c0 8 9)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b122m : ckA 11 529 2 7 5 false 41 0x831a7310731a72168319731873168219721672187214831183148218321173147217321a7300730072208200723a720973067308730a8209820682897208720083018301820832047301730732058244820 (.X 45 0x12a000149c00129800149400125800145400144c001244000a44200a2400064c3006140012a000149c001298001494002488002388002178002078001f78001d68001c68001b6800195c00185c00142000125800145400123400144c001244001038000f38000c34200c24000b24000a240007203007140000140006140004080003080001003 2 3 7 (.L 22 0x149c00149400239c202388002094202078002488002178001d90201d68001b84201b68001c680028702012a0001258001058201038000f3800043c2004080003080 39 20) (.L 18 0x12a0001298001ca0301c6800199830195c001b6800185c00216c302178001f60301f780020780025803014940014540003543003080 40 18)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b122p : ckA 11 529 2 7 5 true 35 0x683048201830483083206730972068200730083018310831a7300821a8210722a721872067200723a72047304720832118218730973068299821732017308721972158254821 (.X 43 0x163c000f3800173c000f54001a4c00136400185c300b60000a54300b2800135000134800065020060c000248200308000988002178002078001f78000974001c44001b44001a4c00136400002c000b6000173c00163c000f54001350001348001140000f38000534000530000b2800092000070c00060c0005100003080001003 4 5 7 (.L 18 0xf3800163c001c38201c44000858200920001b4400098800216c202178001f88201f78002078001980201364001a4c0004683005100 14 15) (.L 13 0x163c000f38000858200920001c38201c44000974001140000d74200534000c402005300005100 15 22)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_6 :
    ckA 7 8 0 5 2 false 21 0x250151016100260451002510651146116500050245016501460126012611610105034510651036084600 (.X 24 0x30800103c000b24000414000408000e2c000b4000044c00144c000430000b4800124400103c000e34000c00000b24000a240009200004140007140006140004080003080001002 5 7 6 (.L 12 0xb24000b40000a2400103c00142820144c00033c30030800044c0004080004140007140 9 11) (.L 14 0x414000408000614000308000d18300e34000f0c20103c000e2c000b40000b240009200007202007140 5 4)) = true ∧
    ckA 7 8 0 5 2 true 19 0x6501260561014610451065100503460045006500261026006100050225102500510036094601 (.X 21 0xc34000c24000518000508000548000048000c40001140000c34000f34000e34000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 13 0x518000508000818000408000f20300f34000e10300e34000c34000c24000a240003282003080 6 5) (.L 11 0xc34000c24000f34000b2400083c20081800072c2007180005180005080003080 13 12)) = true ∧
    ckA 8 8 0 5 2 false 26 0x46117511651146017501450165012611260161012501510105037510451065107600750065002604610005022510510036084600 (.X 32 0x308000d40000d38000d30000d2000081c00040800046000045400195c00185c00164c00154c00144c000d40001240001140000d38000f38000d30000d24000d20000c28000b2800091c00001c00081c0004140006140004080003080001002 10 12 22 (.L 15 0xd40000d38001140000f3800164430164c00143c30144c00154c000454000408000308000b0c300b28000c280 16 13) (.L 13 0x46000045400185c00154c00195c00164c001264201240001158201140000d40000d30000c280 24 4)) = true ∧
    ckA 8 8 0 5 2 true 23 0x45104610460025106500450026002610250065012605750061016510050375107501760151006100050236094601 (.X 29 0x81c000408000308000b20000a2000060800050800122c000d18000d1400162400152400125000044c00124400034000033c000438000d00000c28000b20000a2000091c00081c0006080005080004080003080001002 7 9 22 (.L 12 0x30800040800034000043800144030125000113830124400122c000b2000081c00091c0 2 3) (.L 9 0x40800030800044c00033c00164c30162400153c30152400091c0 2 4)) = true ∧
    ckA 9 136 0 5 2 false 31 0x4611250176002604261145017510460161008511860051016101260185006510451065007500651175110503851065017501510025100502850136084600 (.X 38 0x92000051000150c000308001324001224000940000c40200d3000050c00160c001424000b78001d4c001c50201c3400166c001a4800076400183c000d0000075c00050c00160c00150c001424001324001224001244000940000f38000d30000b280009200007180005100003080001002 6 7 22 (.L 9 0x1324001224001d4c00124400197430076400174430075c0007180 9 19) (.L 17 0x92000122400182020183c001a48000f38001e68300b78000438200510000b2800050c00152830150c0003080006082007180 8 9)) = true ∧
    ckA 9 136 0 5 2 true 27 0x850186017601750165012605610185100503850046107510451065104600750045006500261026006100050225102500510036094601 (.X 30 0x51800050800056800176820175800124c00124400056400056800186420185800005800175800125000155000124c001244001034000f34000e34000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 17 0x518000508000818000408001020301034000e10300e34000f3400133c30124c001244000b44200b24000a240003282003080 6 5) (.L 15 0x124c001244000f4c200f34000b44200b24001034000c240008402008180007302007180005180005080003080 19 18)) = true ∧
    ckA 8 16 1 6 3 false 26 0x57217621571156117611372107213711721106213611621106125620762006137610072037140710721036200620621047185710 (.X 31 0xd60000d54000d0c000d18000c2c000614000a4c000a40000d60001960000d54001754001654001444001344001244001038000f38000d20000d0c000d18000a2c000c2c000a240000240008140007140006140004080003080001002 2 3 4 (.L 15 0xd60000d5400196000175400146420144400125c201244001344000a4c000a2c000c2c0004302004080003080 24 13) (.L 13 0xa4c000a40001344001038001244000f3800174830175400163c301654000d54000d0c0003080 19 10)) = true ∧
    ckA 8 16 1 6 3 true 23 0x56205720362037105610571037206210361037157211761007110721762006137210761106200720061247195711 (.X 31 0xb1c00081c000a1c00091c000408000308000a3000093000050800162000152000043c000f50001318000b48000b44000640000f38000500000d30000a30000930000b1c000a1c00091c00081c00060c0005080004080003080001002 3 6 4 (.L 12 0x81c000b1c001620000b48001458200f50000e48200f3800043c00040800030800060c0 7 8) (.L 9 0xb1c00081c000b4400152000134420131800105420064000060c0 7 11)) = true ∧
    ckA 9 16 1 6 3 false 31 0x5721862176215711861156117611372107213711721106213611621106120613862056207620871086107610072037140710721036200620621047185710 (.X 41 0xf58001074000f4c001068000f3800100c001018000f28000a24000614000f58001074000f4c001068001e70001d70001b60001a60001960001750001650001550001344001244001020000f3800100c000f2c001018000f28000e30000d30000b24000024000a240008140007140006140004080003080001002 2 3 4 (.L 18 0x1074001068001d70001a60001e70001b6000177820175000156c201550001650000f58000f38000e30000d300004342004080003080 29 16) (.L 14 0xf58000f4c001650001344001550001244001b54301b60001948301960001a6000106800100c0003080 22 15)) = true ∧
    ckA 9 16 1 6 3 true 27 0x871186117611072137150711721106120613572086205620762057108610561076103720072037107210362006203610621047195711 (.X 35 0x124000123000132000131000125400136400196000155000125c001368001254001364001a60000060001960001750001650001550001320001240001310001230001138001038000f38000d28000c28000b280009180008180007180005080004080003080001002 2 3 10 (.L 17 0x1320001310000818000408000918000508001124301138000f14300f38001038001240001230000c28000b2800032c2003080 8 19) (.L 15 0x1240001230001038000c28001138000d280009442009180007342007180008180013200013100004080003080 16 18)) = true ∧
    ckA 10 272 1 6 3 false 36 0x962196115721862176215711861156117611372107213711721106213611621196200612061396108620562076209710871086107610072037140710721036200620621047185710 (.X 43 0x116400128c00115800128800114c00120c001218001140000a40200a2400061400116400128c00115800128800217c00207c001e6c001d6c001c6c001a5c00195c00185c00165000155000122000114c00120c001130001218001140000f34000e34000b30200b24000024000a240008140007140006140004080003080001002 2 3 4 (.L 21 0x128c00128800208c20207c001d88201d6c00217c001e6c001a84201a5c00187820185c00195c00116400114c000f4c200f34000e340004382004080003080 35 18) (.L 15 0x116400115800195c00165000185c001550001e60301e6c001c54301c6c001d6c00227430128800120c0003080 25 17)) = true ∧
    ckA 10 272 1 6 3 true 31 0x8711571086103720861157208620721037109711062007200721371576105610961076205620361076119620061296116210362072110613071147195711 (.X 38 0x142000132000033800032400030800152000120c00040800081c000650000448001e54200a7800174c001d4000107000176c001a1c200a6800193400183400175800152000142000132000120c00044400103c000338000d3000062c000a0000032400081c0006140004080003080001002 14 3 29 (.L 14 0x132000142000174c00065000176c00061400196c301934000c14300d300018340009603003240003380 8 19) (.L 13 0x132000142000174c00065000175800062c001d58301d40000f2c30103c001070000e703003380 8 19)) = true ∧
    ckA 9 33 2 7 4 false 31 0x831073168318731682167218721483118314821832117314721732107300722082067308730072387200830183048241820832047301730732058286820 (.X 33 0xf6c000f60000f40000f38000d30000638300614000b78000b74000f6c001c6c000f60001a60001960001750001650001550001344001244000f24000f40000f38000b30000d30000b280000280008243008140007140006140004080003080001002 2 3 7 (.L 16 0xf6c000f60001c6c001a60001770201750001568201550001650001e58200b78000b30000d300004342004080003080 27 15) (.L 16 0xb78000b74001678301650001374301344001550001244001a54301a60001948301960000f60000f400003403003080 30 11)) = true ∧
    ckA 9 33 2 7 4 true 27 0x82187210831183148251821832108300722073068306730873007236820672087204830183048208320473017304720732058296821 (.X 30 0xd38000d28000d6800156830155000124c001244000d60000d6800126400006400176030175000165000155000124c001244000d38001038000f38000d28000c28000b280009180008180007180005080004080003080001002 2 3 13 (.L 17 0x124c00124400084c300818000444300408000918000508001024301038000f14300f38000d38000d28000b2800032c2003080 19 18) (.L 15 0xd38000d28001038000c2800094020091800073020071800081800132020124c0012440004443004080003080 14 13)) = true ∧
    ckA 10 33 2 7 4 false 36 0x83107316831973187316821972167218721483118314821832117314721732107300722082007239730673087309820972087200830183048241820832047301730732058286820 (.X 43 0x108c00128000108800127400103c00124c00124400102c000b2800064430061400108c00128000108800127400217c00207c001e6c001d6c001c6c001a5c00195c00185c00165000155000122400103c00124c00103000124400102c000f34000e34000c28000028000b280008243008140007140006140004080003080001002 2 3 7 (.L 19 0x128000127400207c001d6c00217c001e6c001a84201a5c00187820185c00195c00236420108c00103c000f34000e340004382004080003080 32 18) (.L 17 0x108c00108800198c30195c00168830165000185c001550001e60301e6c001c54301c6c001d6c00127400124c00034c3003080 35 16)) = true ∧
    ckA 10 33 2 7 4 true 31 0x821982197218721083118314825182183210830072207300723683097306730873068209720672087204830183048208320473017304720732058296821 (.X 37 0x124000123000145400144c001278001470001c6c001778301758001268001474001278001470001d6c00006c001c6c00196830195800185800175800145400124000144c001230001138001038000f38000d28000c28000b280009180008180007180005080004080003080001002 2 3 13 (.L 19 0x145400144c00085430081800044c300408000918000508001124301138000f14300f38001038001240001230000c28000b2800032c2003080 21 20) (.L 17 0x1240001230001038000c28001138000d2800094420091800073420071800081800152020145400144c00044c3004080003080 16 18)) = true ∧
    ckA 11 545 2 7 4 false 41 0x831a7310731a72168319731873168219721672187214831183148218321173147217321a7300730072208200723a720973067308730a8209820972087200830183048241820832047301730732058286820 (.X 45 0x12a000149c00129800149400125800145400144c001244000b44200b2800064c3006140012a000149c001298001494002488002388002178002078001f78001d68001c68001b6800195c00185c00142400125800145400123400144c001244001038000f38000c34200c28000028000b280008243008140007140006140004080003080001002 2 3 7 (.L 22 0x149c00149400239c202388002094202078002488002178001d90201d68001b84201b68001c680028702012a0001258001058201038000f3800043c2004080003080 39 20) (.L 18 0x12a0001298001ca0301c6800199830195c001b6800185c00216c302178001f60301f780020780025803014940014540003543003080 40 18)) = true ∧
    ckA 11 545 2 7 4 true 35 0x6830482018304830832067309720682007300830482518310831a7300821a8210722a721872067200723a7204730472083211821873097309821732017308721972158296821 (.X 43 0x1538000e34001638000e50001a48001264001758300a5c000950300a2400124c00124400064c20060c000244200308000888002178002078001f78000874001c40001b40001a48001264001828000a5c001638001538000e5000124c00124400103c000e3400053000052c000a2400081c00000c00060c0005100003080001002 4 5 7 (.L 18 0xe34001538001c34201c4000075420081c001b4000088800216c202178001f88201f78002078001980201264001a480004683005100 13 14) (.L 13 0x1538000e3400075420081c001c34201c4000087400103c000c74200530000b3c20052c0005100 14 21)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b200m : ckA 7 8 0 5 2 false 21 0x250151016100260451002510651146116500050245016501460126012611610105034510651036084600 (.X 24 0x30800103c000b24000414000408000e2c000b4000044c00144c000430000b4800124400103c000e34000c00000b24000a240009200004140007140006140004080003080001002 5 7 6 (.L 12 0xb24000b40000a2400103c00142820144c00033c30030800044c0004080004140007140 9 11) (.L 14 0x414000408000614000308000d18300e34000f0c20103c000e2c000b40000b240009200007202007140 5 4)) = true := g_6.1
lemma c_b200p : ckA 7 8 0 5 2 true 19 0x6501260561014610451065100503460045006500261026006100050225102500510036094601 (.X 21 0xc34000c24000518000508000548000048000c40001140000c34000f34000e34000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 13 0x518000508000818000408000f20300f34000e10300e34000c34000c24000a240003282003080 6 5) (.L 11 0xc34000c24000f34000b2400083c20081800072c2007180005180005080003080 13 12)) = true := g_6.2.1
lemma c_b201m : ckA 8 8 0 5 2 false 26 0x46117511651146017501450165012611260161012501510105037510451065107600750065002604610005022510510036084600 (.X 32 0x308000d40000d38000d30000d2000081c00040800046000045400195c00185c00164c00154c00144c000d40001240001140000d38000f38000d30000d24000d20000c28000b2800091c00001c00081c0004140006140004080003080001002 10 12 22 (.L 15 0xd40000d38001140000f3800164430164c00143c30144c00154c000454000408000308000b0c300b28000c280 16 13) (.L 13 0x46000045400185c00154c00195c00164c001264201240001158201140000d40000d30000c280 24 4)) = true := g_6.2.2.1
lemma c_b201p : ckA 8 8 0 5 2 true 23 0x45104610460025106500450026002610250065012605750061016510050375107501760151006100050236094601 (.X 29 0x81c000408000308000b20000a2000060800050800122c000d18000d1400162400152400125000044c00124400034000033c000438000d00000c28000b20000a2000091c00081c0006080005080004080003080001002 7 9 22 (.L 12 0x30800040800034000043800144030125000113830124400122c000b2000081c00091c0 2 3) (.L 9 0x40800030800044c00033c00164c30162400153c30152400091c0 2 4)) = true := g_6.2.2.2.1
lemma c_b202m : ckA 9 136 0 5 2 false 31 0x4611250176002604261145017510460161008511860051016101260185006510451065007500651175110503851065017501510025100502850136084600 (.X 38 0x92000051000150c000308001324001224000940000c40200d3000050c00160c001424000b78001d4c001c50201c3400166c001a4800076400183c000d0000075c00050c00160c00150c001424001324001224001244000940000f38000d30000b280009200007180005100003080001002 6 7 22 (.L 9 0x1324001224001d4c00124400197430076400174430075c0007180 9 19) (.L 17 0x92000122400182020183c001a48000f38001e68300b78000438200510000b2800050c00152830150c0003080006082007180 8 9)) = true := g_6.2.2.2.2.1
lemma c_b202p : ckA 9 136 0 5 2 true 27 0x850186017601750165012605610185100503850046107510451065104600750045006500261026006100050225102500510036094601 (.X 30 0x51800050800056800176820175800124c00124400056400056800186420185800005800175800125000155000124c001244001034000f34000e34000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 17 0x518000508000818000408001020301034000e10300e34000f3400133c30124c001244000b44200b24000a240003282003080 6 5) (.L 15 0x124c001244000f4c200f34000b44200b24001034000c240008402008180007302007180005180005080003080 19 18)) = true := g_6.2.2.2.2.2.1
lemma c_b210m : ckA 8 16 1 6 3 false 26 0x57217621571156117611372107213711721106213611621106125620762006137610072037140710721036200620621047185710 (.X 31 0xd60000d54000d0c000d18000c2c000614000a4c000a40000d60001960000d54001754001654001444001344001244001038000f38000d20000d0c000d18000a2c000c2c000a240000240008140007140006140004080003080001002 2 3 4 (.L 15 0xd60000d5400196000175400146420144400125c201244001344000a4c000a2c000c2c0004302004080003080 24 13) (.L 13 0xa4c000a40001344001038001244000f3800174830175400163c301654000d54000d0c0003080 19 10)) = true := g_6.2.2.2.2.2.2.1
lemma c_b210p : ckA 8 16 1 6 3 true 23 0x56205720362037105610571037206210361037157211761007110721762006137210761106200720061247195711 (.X 31 0xb1c00081c000a1c00091c000408000308000a3000093000050800162000152000043c000f50001318000b48000b44000640000f38000500000d30000a30000930000b1c000a1c00091c00081c00060c0005080004080003080001002 3 6 4 (.L 12 0x81c000b1c001620000b48001458200f50000e48200f3800043c00040800030800060c0 7 8) (.L 9 0xb1c00081c000b4400152000134420131800105420064000060c0 7 11)) = true := g_6.2.2.2.2.2.2.2.1
lemma c_b211m : ckA 9 16 1 6 3 false 31 0x5721862176215711861156117611372107213711721106213611621106120613862056207620871086107610072037140710721036200620621047185710 (.X 41 0xf58001074000f4c001068000f3800100c001018000f28000a24000614000f58001074000f4c001068001e70001d70001b60001a60001960001750001650001550001344001244001020000f3800100c000f2c001018000f28000e30000d30000b24000024000a240008140007140006140004080003080001002 2 3 4 (.L 18 0x1074001068001d70001a60001e70001b6000177820175000156c201550001650000f58000f38000e30000d300004342004080003080 29 16) (.L 14 0xf58000f4c001650001344001550001244001b54301b60001948301960001a6000106800100c0003080 22 15)) = true := g_6.2.2.2.2.2.2.2.2.1
lemma c_b211p : ckA 9 16 1 6 3 true 27 0x871186117611072137150711721106120613572086205620762057108610561076103720072037107210362006203610621047195711 (.X 35 0x124000123000132000131000125400136400196000155000125c001368001254001364001a60000060001960001750001650001550001320001240001310001230001138001038000f38000d28000c28000b280009180008180007180005080004080003080001002 2 3 10 (.L 17 0x1320001310000818000408000918000508001124301138000f14300f38001038001240001230000c28000b2800032c2003080 8 19) (.L 15 0x1240001230001038000c28001138000d280009442009180007342007180008180013200013100004080003080 16 18)) = true := g_6.2.2.2.2.2.2.2.2.2.1
lemma c_b212m : ckA 10 272 1 6 3 false 36 0x962196115721862176215711861156117611372107213711721106213611621196200612061396108620562076209710871086107610072037140710721036200620621047185710 (.X 43 0x116400128c00115800128800114c00120c001218001140000a40200a2400061400116400128c00115800128800217c00207c001e6c001d6c001c6c001a5c00195c00185c00165000155000122000114c00120c001130001218001140000f34000e34000b30200b24000024000a240008140007140006140004080003080001002 2 3 4 (.L 21 0x128c00128800208c20207c001d88201d6c00217c001e6c001a84201a5c00187820185c00195c00116400114c000f4c200f34000e340004382004080003080 35 18) (.L 15 0x116400115800195c00165000185c001550001e60301e6c001c54301c6c001d6c00227430128800120c0003080 25 17)) = true := g_6.2.2.2.2.2.2.2.2.2.2.1
lemma c_b212p : ckA 10 272 1 6 3 true 31 0x8711571086103720861157208620721037109711062007200721371576105610961076205620361076119620061296116210362072110613071147195711 (.X 38 0x142000132000033800032400030800152000120c00040800081c000650000448001e54200a7800174c001d4000107000176c001a1c200a6800193400183400175800152000142000132000120c00044400103c000338000d3000062c000a0000032400081c0006140004080003080001002 14 3 29 (.L 14 0x132000142000174c00065000176c00061400196c301934000c14300d300018340009603003240003380 8 19) (.L 13 0x132000142000174c00065000175800062c001d58301d40000f2c30103c001070000e703003380 8 19)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b220m : ckA 9 33 2 7 4 false 31 0x831073168318731682167218721483118314821832117314721732107300722082067308730072387200830183048241820832047301730732058286820 (.X 33 0xf6c000f60000f40000f38000d30000638300614000b78000b74000f6c001c6c000f60001a60001960001750001650001550001344001244000f24000f40000f38000b30000d30000b280000280008243008140007140006140004080003080001002 2 3 7 (.L 16 0xf6c000f60001c6c001a60001770201750001568201550001650001e58200b78000b30000d300004342004080003080 27 15) (.L 16 0xb78000b74001678301650001374301344001550001244001a54301a60001948301960000f60000f400003403003080 30 11)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b220p : ckA 9 33 2 7 4 true 27 0x82187210831183148251821832108300722073068306730873007236820672087204830183048208320473017304720732058296821 (.X 30 0xd38000d28000d6800156830155000124c001244000d60000d6800126400006400176030175000165000155000124c001244000d38001038000f38000d28000c28000b280009180008180007180005080004080003080001002 2 3 13 (.L 17 0x124c00124400084c300818000444300408000918000508001024301038000f14300f38000d38000d28000b2800032c2003080 19 18) (.L 15 0xd38000d28001038000c2800094020091800073020071800081800132020124c0012440004443004080003080 14 13)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b221m : ckA 10 33 2 7 4 false 36 0x83107316831973187316821972167218721483118314821832117314721732107300722082007239730673087309820972087200830183048241820832047301730732058286820 (.X 43 0x108c00128000108800127400103c00124c00124400102c000b2800064430061400108c00128000108800127400217c00207c001e6c001d6c001c6c001a5c00195c00185c00165000155000122400103c00124c00103000124400102c000f34000e34000c28000028000b280008243008140007140006140004080003080001002 2 3 7 (.L 19 0x128000127400207c001d6c00217c001e6c001a84201a5c00187820185c00195c00236420108c00103c000f34000e340004382004080003080 32 18) (.L 17 0x108c00108800198c30195c00168830165000185c001550001e60301e6c001c54301c6c001d6c00127400124c00034c3003080 35 16)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b221p : ckA 10 33 2 7 4 true 31 0x821982197218721083118314825182183210830072207300723683097306730873068209720672087204830183048208320473017304720732058296821 (.X 37 0x124000123000145400144c001278001470001c6c001778301758001268001474001278001470001d6c00006c001c6c00196830195800185800175800145400124000144c001230001138001038000f38000d28000c28000b280009180008180007180005080004080003080001002 2 3 13 (.L 19 0x145400144c00085430081800044c300408000918000508001124301138000f14300f38001038001240001230000c28000b2800032c2003080 21 20) (.L 17 0x1240001230001038000c28001138000d2800094420091800073420071800081800152020145400144c00044c3004080003080 16 18)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b222m : ckA 11 545 2 7 4 false 41 0x831a7310731a72168319731873168219721672187214831183148218321173147217321a7300730072208200723a720973067308730a8209820972087200830183048241820832047301730732058286820 (.X 45 0x12a000149c00129800149400125800145400144c001244000b44200b2800064c3006140012a000149c001298001494002488002388002178002078001f78001d68001c68001b6800195c00185c00142400125800145400123400144c001244001038000f38000c34200c28000028000b280008243008140007140006140004080003080001002 2 3 7 (.L 22 0x149c00149400239c202388002094202078002488002178001d90201d68001b84201b68001c680028702012a0001258001058201038000f3800043c2004080003080 39 20) (.L 18 0x12a0001298001ca0301c6800199830195c001b6800185c00216c302178001f60301f780020780025803014940014540003543003080 40 18)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b222p : ckA 11 545 2 7 4 true 35 0x6830482018304830832067309720682007300830482518310831a7300821a8210722a721872067200723a7204730472083211821873097309821732017308721972158296821 (.X 43 0x1538000e34001638000e50001a48001264001758300a5c000950300a2400124c00124400064c20060c000244200308000888002178002078001f78000874001c40001b40001a48001264001828000a5c001638001538000e5000124c00124400103c000e3400053000052c000a2400081c00000c00060c0005100003080001002 4 5 7 (.L 18 0xe34001538001c34201c4000075420081c001b4000088800216c202178001f88201f78002078001980201264001a480004683005100 13 14) (.L 13 0x1538000e3400075420081c001c34201c4000087400103c000c74200530000b3c20052c0005100 14 21)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_7 :
    ckA 8 20 0 6 3 false 22 0x5711761157015601760127112701710126016101561076100603760071000602261061004708570037042700 (.X 23 0x510000b28000610000650001550000644001344001244000938001038000f38000930000d30000928000b2800092000022000061c00001c0006100005100003082001003 20 6 35 (.L 10 0x938000930000f38000d3000133c3013440012343012440006440006500 14 9) (.L 15 0x644000610001244000510000d48200d30000b14300b280009300009280009380010380015403015500006500 17 6)) = true ∧
    ckA 8 20 0 6 3 true 20 0x76017101571056107610060357005600760027102700710006022610260061004709570137052701 (.X 22 0xe3c000e2c00072000071000074c00024c000e48000048000e3c00113c00103c000e2c000d2c000c2c000720000a200009200007100006100005100003082001003 4 5 7 (.L 13 0x720000710000a2000061000112830113c00101830103c000e3c000e2c000c2c0005302005100 8 7) (.L 11 0xe3c000e2c00113c000d2c000a44200a200009342009200007200007100005100 15 14)) = true ∧
    ckA 9 20 0 6 3 false 27 0x571186117611570186015601760127112701710126016101060386105610761087008600760071000602261061004708570037042700 (.X 33 0x510000e44000e3c000e34000e24000920000610000664000658001a60001960001750001650001550000e44001344001244000e3c00103c000e34000e28000e24000d2c000c2c000a2000022000092000061c00001c0006100005100003082001003 11 13 25 (.L 15 0xe44000e3c00124400103c001748301750001540301550001650000658000610000510000c14300c2c000d2c0 17 14) (.L 13 0x664000658001960001650001a6000175000136820134400125c201244000e44000e34000d2c0 25 6)) = true ∧
    ckA 9 20 0 6 3 true 24 0x870186017601710106035710861056107610570086005600760027102700710006022610260061004709570137052701 (.X 29 0x72000071000075800165400134400133400075c00075800175400025400165400135000005000134400133400123c00113c00103c000e2c000d2c000c2c000720000a200009200007100006100005100003082001003 4 5 7 (.L 15 0x720000710000a2000061000122830123c00101830103c00113c001344001334000d2c000c2c0005302005100 8 7) (.L 13 0x134400133400113c000d2c00123c000e2c000a48200a200009382009200007200007100005100 17 19)) = true ∧
    ckA 10 276 0 6 3 false 32 0x96119601571186117611570186015601760127112701710126016101961006039600861056107610970087008600760071000602261061004708570037042700 (.X 35 0x51000105000104800104400103c00093c20092000061000067c000678001d6c001c6c001a5c00195c00185c00105000165000155000104800134800104400102c00103c000e30000d30000a2c200a2000022000092000061c00001c0006100005100003082001003 17 16 0 (.L 14 0x67c000678001c7c201c6c00197820195c001d6c001a5c0016742016500015682015500010500010440 31 6) (.L 18 0x1050001048001550001348001a54301a5c00184c30185c00195c001e64300678000610000510000d14300d30000e300011383010440 20 16)) = true ∧
    ckA 10 276 0 6 3 true 28 0x5610560096018601970187017601570057109600961006032610710161002600761086107600860006022700271071003705270147095701 (.X 27 0x73400071000076400075c000b6c00096800186420185400165c201654000054000950000b4c001240001140001038000f34000734000e08000d30000b280009200007100006100005100003083001002 4 6 7 (.L 17 0x734000710000f34000510001b3c300b6c001314300b4c000b280011283011400012400008482009200009500006502006100 13 7) (.L 15 0x1140001240000a44200b28000848200920000b6c000968000f6c200f34000c68200d300007340007100006100 16 17)) = true ∧
    ckA 9 40 1 7 4 false 27 0x682187216811671187113821082138118211072137117211071267208720071387100820081082103720072072105818681048143810 (.X 32 0xe64000e58000e14000e20000d3000081c000b50000b44000e64001a64000e5800185800175800154800144800134800113c00103c000e24000e14000e20000b30000d30000b2800022800091c00001c00081c0006100005100003082001003 4 5 4 (.L 15 0xe64000e58001a64001858001568201548001360201348001448000b50000b30000d300006342006100005100 25 14) (.L 13 0xb50000b4400144800113c00134800103c00184c301858001740301758000e58000e140005100 20 11)) = true ∧
    ckA 9 40 1 7 4 true 24 0x871108210811821107126820672087200713681067108710382008203810821037200720371072105819681148153811 (.X 29 0xf40000f30000f54001550001328001318000f58000f5400135c00025c001650000050001550001328001318000f40001240001140000f30000e30000d30000b20000a200009200007100006100005100003082001003 4 5 10 (.L 15 0x1328001318000a20000610000b2000071000122c30124000111c301140000f40000f30000d300005342005100 10 19) (.L 13 0xf40000f30001240000e30000b48200b20000938200920000a200013280013180006100005100 16 15)) = true ∧
    ckA 10 40 1 7 4 false 32 0x68219721872168119711671187113821082138118211072137117211071207139720672087209810971087100820081082103720072072105818681048143810 (.X 42 0x105c00117800105000116c00103c00111400112000102c000b2800081c00105c00117800105000116c001f74001e74001c64001b64001a6400185400175400165400144800134800112400103c00111400103000112000102c000f34000e34000c28000228000b2800091c00001c00081c0006100005100003082001003 4 5 4 (.L 18 0x117800116c001e74001b64001f74001c6400187c20185400167020165400175400105c00103c000f34000e340006382006100005100 30 17) (.L 14 0x105c001050001754001448001654001348001c58301c64001a4c301a64001b6400116c0011140005100 23 16)) = true ∧
    ckA 10 40 1 7 4 true 28 0x6820382037206810671072103710871182103810871087206720821198110820072097110712972008119710082107134815381158196811 (.X 39 0x810000610000710000510000c24000b24000a24000e1c000e14001428000d24000d5000106c00102000136800023800133000195800162c001844001744001400001654001428001348000e1c00111800103c000e14000d24000c24000b24000a240008100007100006100005100003083001002 6 17 28 (.L 14 0xc24000b2400133000162c001368001958001b6830106c000f6430103c0010200008100006100011180 9 12) (.L 11 0xc24000b2400133000162c0013480016540018483018440017543017440011180 9 12)) = true ∧
    ckA 11 552 1 7 4 false 37 0xa721a71168219721872168119711671187113821082138118211072137117211a72007120713a710972067208720a8109810971087100820081082103720072072105818681048143810 (.X 44 0x126800139000125c00138c001250001314001320001244000b44200b2800081c00126800139000125c00138c002280002180001f70001e70001d70001b60001a60001960001754001654001324001250001314001234001320001244001038000f38000c34200c28000228000b2800091c00001c00081c0006100005100003082001003 4 5 4 (.L 21 0x139000138c002190202180001e8c201e70002280001f70001b88201b6000197c201960001a60001268001250001050201038000f3800063c2006100005100 36 19) (.L 15 0x126800125c001a60001754001960001654001f64301f70001d58301d70001e7000237830138c0013140005100 26 18)) = true ∧
    ckA 11 552 1 7 4 true 32 0xa7113820072038103720681082100820a72098116710a7100712a811081197206820871097107210371087206720871197118211071308215819681148153811 (.X 41 0x55c000550001374001360001348000510001f4c00164820085800077c20081c000544000610001f4c001978000220000c74001374001970000c6c001a3800196000136000055c000858000e54000550001348000644000544001028000f28000e34000c2c000a2400060000081c0006100005100003082001003 24 25 3 (.L 16 0x55c00055000105c201028000d50200e34000a24000e54001b24200c6c000b54200c2c000c740013740013600019600 23 5) (.L 13 0x55c00055000105c201028000d50200e34000f28001a38001e3c201978001c682019700019600 23 5)) = true ∧
    ckA 10 81 2 8 5 false 32 0x18311920193093204830093008307830493198300831193108230931832148210920982093214921832018307921782198210822793198315924492069287920 (.X 34 0x191800061c000610001a1800134800063c00117c001e3c301e70001d68301d70000270000b6c001a1800191800166000173400164c00154c000e4c000d5000134800114000063c000e00000d30000b2800091c00061c00081c0006100005100003083001002 4 5 24 (.L 15 0x134800154c001448300d50001f5430117c000d3000114000093030091c00084030081c00061c0006100005100 18 19) (.L 20 0x191800061c000a64300b2800081c000b6c00102020114000186c30166000117c00164c00157c20154c001348001448300d5000173400055c3005100 6 25)) = true ∧
    ckA 10 81 2 8 5 true 28 0x921982109311931192193210930082208307930783098300823792078209820493019304920932048301830482083206929792159254921 (.X 31 0xf40000f30000f6c00176c30175800145400144c000f64000f6c00146800026800186430185800005800175800145400144c000f40001240001140000f30000e30000d30000b20000a200009200007100006100005100003082001003 4 5 13 (.L 17 0x145400144c000a54300a2000064c300610000b2000071000122c30124000111c301140000f40000f30000d300005342005100 21 20) (.L 15 0xf40000f30001240000e30000b48200b20000938200920000a2000152820145400144c00064c3006100005100 16 15)) = true ∧
    ckA 11 81 2 8 5 false 37 0x93108317931a83198317921a8217821982149311931492193211831482183210830082209200823a83078309830a920a820982009301930192093204830183083206928792059244920 (.X 44 0x119000138400118c001378001140001350001348001130000c2c00084830081c00119000138400118c001378002280002180001f70001e70001d70001b60001a60001960001754001654001328001140001350001134001348001130001038000f38000d2c00022c000c2c00092830091c00001c00081c0006100005100003082001003 4 5 7 (.L 19 0x1384001378002180001e70002280001f70001b88201b6000197c201960001a60002468201190001140001038000f3800063c2006100005100 33 19) (.L 17 0x119000118c001a90301a6000178c301754001960001654001f64301f70001d58301d70001e700013780013500005503005100 36 17)) = true ∧
    ckA 11 81 2 8 5 true 32 0x830493018304830792019300930a921782093204920093109211921a830793008239820a820832048209830783008229821a821932119316929792159254921 (.X 40 0xf34001f2000113c000864000860000760000f50000450300510000818000718001f2000167800021c000c7400133c00113c000c70001b38001668000864000860000760000e5c001654000f5000124c300548001128001028000f34000e34000c2c000a240005000008180007180005100003082001003 26 22 7 (.L 16 0x113c000f34001128000e34000a24000e5c001c24200c70000b5c200c2c000c74001f74201f20000864001a643016680 15 17) (.L 11 0x113c000f34001128000e34001028001b38001e4020167800156c2016540016680 15 17)) = true ∧
    ckA 12 1105 2 8 5 false 42 0x183078214921193148217921a820a830b821b8310830a8319830783009208321183119209320193098317931a920832048309821a821b820b8300931b92008230831982093214931082209306928792059244920 (.X 48 0x2114002014001f14000510000d28000c28000a2400056c00186c30185c001610301758000e28000b280012a400284000271c00261c00256800109000233820088c001d88002114002014001f14001578001d7000056c001a6400005c00185c00175800155000132c20084c00124400103c000e28000d28000c28000b28000a240008080007180005100003082001003 15 16 30 (.L 13 0xa24000c28001924301a6400263030261c00256800271c00289430284000249c30109000103c0 9 10) (.L 21 0xc28000d2800263030261c002234201d88000718001d700014183015500011702012440015780012a4002078302014001fa4201f14002114000f8420103c0 10 12)) = true ∧
    ckA 12 1105 2 8 5 true 36 0x921b821b921a921a821982109311931192193210930b830082208300823b8207930a830783098307920a82078209820493019304920932048301830482083206929792159254921 (.X 40 0x156000155000176400175800158c001788001f88201f78001b8c301b6800157400178400158c001788002084202078000278001f78001c74301c68000068001b68001764001560001758001550001340001240001140000f30000e30000d30000b20000a200009200007100006100005100003082001003 4 5 13 (.L 21 0x1764001758000a64300a20000658300610000b2000071000132c30134000111c301140001240001848301560001550000e50200e30000d300005342005100 25 23) (.L 19 0x1560001550001260201240000e50200e30001340000f30000b4c200b2000093c200920000a200019282017640017580006583006100005100 24 21)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b300m : ckA 8 20 0 6 3 false 22 0x5711761157015601760127112701710126016101561076100603760071000602261061004708570037042700 (.X 23 0x510000b28000610000650001550000644001344001244000938001038000f38000930000d30000928000b2800092000022000061c00001c0006100005100003082001003 20 6 35 (.L 10 0x938000930000f38000d3000133c3013440012343012440006440006500 14 9) (.L 15 0x644000610001244000510000d48200d30000b14300b280009300009280009380010380015403015500006500 17 6)) = true := g_7.1
lemma c_b300p : ckA 8 20 0 6 3 true 20 0x76017101571056107610060357005600760027102700710006022610260061004709570137052701 (.X 22 0xe3c000e2c00072000071000074c00024c000e48000048000e3c00113c00103c000e2c000d2c000c2c000720000a200009200007100006100005100003082001003 4 5 7 (.L 13 0x720000710000a2000061000112830113c00101830103c000e3c000e2c000c2c0005302005100 8 7) (.L 11 0xe3c000e2c00113c000d2c000a44200a200009342009200007200007100005100 15 14)) = true := g_7.2.1
lemma c_b301m : ckA 9 20 0 6 3 false 27 0x571186117611570186015601760127112701710126016101060386105610761087008600760071000602261061004708570037042700 (.X 33 0x510000e44000e3c000e34000e24000920000610000664000658001a60001960001750001650001550000e44001344001244000e3c00103c000e34000e28000e24000d2c000c2c000a2000022000092000061c00001c0006100005100003082001003 11 13 25 (.L 15 0xe44000e3c00124400103c001748301750001540301550001650000658000610000510000c14300c2c000d2c0 17 14) (.L 13 0x664000658001960001650001a6000175000136820134400125c201244000e44000e34000d2c0 25 6)) = true := g_7.2.2.1
lemma c_b301p : ckA 9 20 0 6 3 true 24 0x870186017601710106035710861056107610570086005600760027102700710006022610260061004709570137052701 (.X 29 0x72000071000075800165400134400133400075c00075800175400025400165400135000005000134400133400123c00113c00103c000e2c000d2c000c2c000720000a200009200007100006100005100003082001003 4 5 7 (.L 15 0x720000710000a2000061000122830123c00101830103c00113c001344001334000d2c000c2c0005302005100 8 7) (.L 13 0x134400133400113c000d2c00123c000e2c000a48200a200009382009200007200007100005100 17 19)) = true := g_7.2.2.2.1
lemma c_b302m : ckA 10 276 0 6 3 false 32 0x96119601571186117611570186015601760127112701710126016101961006039600861056107610970087008600760071000602261061004708570037042700 (.X 35 0x51000105000104800104400103c00093c20092000061000067c000678001d6c001c6c001a5c00195c00185c00105000165000155000104800134800104400102c00103c000e30000d30000a2c200a2000022000092000061c00001c0006100005100003082001003 17 16 0 (.L 14 0x67c000678001c7c201c6c00197820195c001d6c001a5c0016742016500015682015500010500010440 31 6) (.L 18 0x1050001048001550001348001a54301a5c00184c30185c00195c001e64300678000610000510000d14300d30000e300011383010440 20 16)) = true := g_7.2.2.2.2.1
lemma c_b302p : ckA 10 276 0 6 3 true 28 0x5610560096018601970187017601570057109600961006032610710161002600761086107600860006022700271071003705270147095701 (.X 27 0x73400071000076400075c000b6c00096800186420185400165c201654000054000950000b4c001240001140001038000f34000734000e08000d30000b280009200007100006100005100003083001002 4 6 7 (.L 17 0x734000710000f34000510001b3c300b6c001314300b4c000b280011283011400012400008482009200009500006502006100 13 7) (.L 15 0x1140001240000a44200b28000848200920000b6c000968000f6c200f34000c68200d300007340007100006100 16 17)) = true := g_7.2.2.2.2.2.1
lemma c_b310m : ckA 9 40 1 7 4 false 27 0x682187216811671187113821082138118211072137117211071267208720071387100820081082103720072072105818681048143810 (.X 32 0xe64000e58000e14000e20000d3000081c000b50000b44000e64001a64000e5800185800175800154800144800134800113c00103c000e24000e14000e20000b30000d30000b2800022800091c00001c00081c0006100005100003082001003 4 5 4 (.L 15 0xe64000e58001a64001858001568201548001360201348001448000b50000b30000d300006342006100005100 25 14) (.L 13 0xb50000b4400144800113c00134800103c00184c301858001740301758000e58000e140005100 20 11)) = true := g_7.2.2.2.2.2.2.1
lemma c_b310p : ckA 9 40 1 7 4 true 24 0x871108210811821107126820672087200713681067108710382008203810821037200720371072105819681148153811 (.X 29 0xf40000f30000f54001550001328001318000f58000f5400135c00025c001650000050001550001328001318000f40001240001140000f30000e30000d30000b20000a200009200007100006100005100003082001003 4 5 10 (.L 15 0x1328001318000a20000610000b2000071000122c30124000111c301140000f40000f30000d300005342005100 10 19) (.L 13 0xf40000f30001240000e30000b48200b20000938200920000a200013280013180006100005100 16 15)) = true := g_7.2.2.2.2.2.2.2.1
lemma c_b311m : ckA 10 40 1 7 4 false 32 0x68219721872168119711671187113821082138118211072137117211071207139720672087209810971087100820081082103720072072105818681048143810 (.X 42 0x105c00117800105000116c00103c00111400112000102c000b2800081c00105c00117800105000116c001f74001e74001c64001b64001a6400185400175400165400144800134800112400103c00111400103000112000102c000f34000e34000c28000228000b2800091c00001c00081c0006100005100003082001003 4 5 4 (.L 18 0x117800116c001e74001b64001f74001c6400187c20185400167020165400175400105c00103c000f34000e340006382006100005100 30 17) (.L 14 0x105c001050001754001448001654001348001c58301c64001a4c301a64001b6400116c0011140005100 23 16)) = true := g_7.2.2.2.2.2.2.2.2.1
lemma c_b311p : ckA 10 40 1 7 4 true 28 0x6820382037206810671072103710871182103810871087206720821198110820072097110712972008119710082107134815381158196811 (.X 39 0x810000610000710000510000c24000b24000a24000e1c000e14001428000d24000d5000106c00102000136800023800133000195800162c001844001744001400001654001428001348000e1c00111800103c000e14000d24000c24000b24000a240008100007100006100005100003083001002 6 17 28 (.L 14 0xc24000b2400133000162c001368001958001b6830106c000f6430103c0010200008100006100011180 9 12) (.L 11 0xc24000b2400133000162c0013480016540018483018440017543017440011180 9 12)) = true := g_7.2.2.2.2.2.2.2.2.2.1
lemma c_b312m : ckA 11 552 1 7 4 false 37 0xa721a71168219721872168119711671187113821082138118211072137117211a72007120713a710972067208720a8109810971087100820081082103720072072105818681048143810 (.X 44 0x126800139000125c00138c001250001314001320001244000b44200b2800081c00126800139000125c00138c002280002180001f70001e70001d70001b60001a60001960001754001654001324001250001314001234001320001244001038000f38000c34200c28000228000b2800091c00001c00081c0006100005100003082001003 4 5 4 (.L 21 0x139000138c002190202180001e8c201e70002280001f70001b88201b6000197c201960001a60001268001250001050201038000f3800063c2006100005100 36 19) (.L 15 0x126800125c001a60001754001960001654001f64301f70001d58301d70001e7000237830138c0013140005100 26 18)) = true := g_7.2.2.2.2.2.2.2.2.2.2.1
lemma c_b312p : ckA 11 552 1 7 4 true 32 0xa7113820072038103720681082100820a72098116710a7100712a811081197206820871097107210371087206720871197118211071308215819681148153811 (.X 41 0x55c000550001374001360001348000510001f4c00164820085800077c20081c000544000610001f4c001978000220000c74001374001970000c6c001a3800196000136000055c000858000e54000550001348000644000544001028000f28000e34000c2c000a2400060000081c0006100005100003082001003 24 25 3 (.L 16 0x55c00055000105c201028000d50200e34000a24000e54001b24200c6c000b54200c2c000c740013740013600019600 23 5) (.L 13 0x55c00055000105c201028000d50200e34000f28001a38001e3c201978001c682019700019600 23 5)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b320m : ckA 10 81 2 8 5 false 32 0x18311920193093204830093008307830493198300831193108230931832148210920982093214921832018307921782198210822793198315924492069287920 (.X 34 0x191800061c000610001a1800134800063c00117c001e3c301e70001d68301d70000270000b6c001a1800191800166000173400164c00154c000e4c000d5000134800114000063c000e00000d30000b2800091c00061c00081c0006100005100003083001002 4 5 24 (.L 15 0x134800154c001448300d50001f5430117c000d3000114000093030091c00084030081c00061c0006100005100 18 19) (.L 20 0x191800061c000a64300b2800081c000b6c00102020114000186c30166000117c00164c00157c20154c001348001448300d5000173400055c3005100 6 25)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b320p : ckA 10 81 2 8 5 true 28 0x921982109311931192193210930082208307930783098300823792078209820493019304920932048301830482083206929792159254921 (.X 31 0xf40000f30000f6c00176c30175800145400144c000f64000f6c00146800026800186430185800005800175800145400144c000f40001240001140000f30000e30000d30000b20000a200009200007100006100005100003082001003 4 5 13 (.L 17 0x145400144c000a54300a2000064c300610000b2000071000122c30124000111c301140000f40000f30000d300005342005100 21 20) (.L 15 0xf40000f30001240000e30000b48200b20000938200920000a2000152820145400144c00064c3006100005100 16 15)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b321m : ckA 11 81 2 8 5 false 37 0x93108317931a83198317921a8217821982149311931492193211831482183210830082209200823a83078309830a920a820982009301930192093204830183083206928792059244920 (.X 44 0x119000138400118c001378001140001350001348001130000c2c00084830081c00119000138400118c001378002280002180001f70001e70001d70001b60001a60001960001754001654001328001140001350001134001348001130001038000f38000d2c00022c000c2c00092830091c00001c00081c0006100005100003082001003 4 5 7 (.L 19 0x1384001378002180001e70002280001f70001b88201b6000197c201960001a60002468201190001140001038000f3800063c2006100005100 33 19) (.L 17 0x119000118c001a90301a6000178c301754001960001654001f64301f70001d58301d70001e700013780013500005503005100 36 17)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b321p : ckA 11 81 2 8 5 true 32 0x830493018304830792019300930a921782093204920093109211921a830793008239820a820832048209830783008229821a821932119316929792159254921 (.X 40 0xf34001f2000113c000864000860000760000f50000450300510000818000718001f2000167800021c000c7400133c00113c000c70001b38001668000864000860000760000e5c001654000f5000124c300548001128001028000f34000e34000c2c000a240005000008180007180005100003082001003 26 22 7 (.L 16 0x113c000f34001128000e34000a24000e5c001c24200c70000b5c200c2c000c74001f74201f20000864001a643016680 15 17) (.L 11 0x113c000f34001128000e34001028001b38001e4020167800156c2016540016680 15 17)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b322m : ckA 12 1105 2 8 5 false 42 0x183078214921193148217921a820a830b821b8310830a8319830783009208321183119209320193098317931a920832048309821a821b820b8300931b92008230831982093214931082209306928792059244920 (.X 48 0x2114002014001f14000510000d28000c28000a2400056c00186c30185c001610301758000e28000b280012a400284000271c00261c00256800109000233820088c001d88002114002014001f14001578001d7000056c001a6400005c00185c00175800155000132c20084c00124400103c000e28000d28000c28000b28000a240008080007180005100003082001003 15 16 30 (.L 13 0xa24000c28001924301a6400263030261c00256800271c00289430284000249c30109000103c0 9 10) (.L 21 0xc28000d2800263030261c002234201d88000718001d700014183015500011702012440015780012a4002078302014001fa4201f14002114000f8420103c0 10 12)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b322p : ckA 12 1105 2 8 5 true 36 0x921b821b921a921a821982109311931192193210930b830082208300823b8207930a830783098307920a82078209820493019304920932048301830482083206929792159254921 (.X 40 0x156000155000176400175800158c001788001f88201f78001b8c301b6800157400178400158c001788002084202078000278001f78001c74301c68000068001b68001764001560001758001550001340001240001140000f30000e30000d30000b20000a200009200007100006100005100003082001003 4 5 13 (.L 21 0x1764001758000a64300a20000658300610000b2000071000132c30134000111c301140001240001848301560001550000e50200e30000d300005342005100 25 23) (.L 19 0x1560001550001260201240000e50200e30001340000f30000b4c200b2000093c200920000a200019282017640017580006583006100005100 24 21)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_8 :
    ckA 6 0 0 2 4 false 17 0x43044200321153084201310121013201320042112100520131005211020202035200 (.X 30 0xb04000a04000100000f0020083c00062000060800050800030800040800081000062000102000103c00083c000b38000e1c000b04000a04000d04000c24000b24000a2400081000070c0006080005080004080003080001000 3 7 15 (.L 6 0xb04000a04000b38000a38000e1c00070c0 1 11) (.L 9 0xb04000a04000b24000a24000c2400053030050800030800070c0 1 11)) = true ∧
    ckA 6 0 0 2 4 true 17 0x53095201430542013101320121015210020352004210420032103100020232002100 (.X 30 0x20c00020000023c000d3c200d2c000b2800082800082400081c000830000b30000b2800024000023c000e34000e2c000d2c000830000b30000828000b2800082400081c00061000050400020c00040c00010c0002000001000 3 1 7 (.L 11 0x20c00020000040c00040000061000091830082400081c00051c20050400010c0 3 2) (.L 11 0x82400081c00062420061000051c20050400040000010000020000020c00010c0 9 8)) = true ∧
    ckA 7 0 0 3 5 false 26 0x63116301531143115301430124112401410123013101631064080303630053104310540453004300240041000302231023003100 (.X 43 0xc44000c3c000c38000c2c00072c200718000118000200000100000364000360000300000310000510000518000118000364000360001358001758001250001550001050000c44001344001244000c3c00103c000c38000c34000c2c00081c000a240002240008180005180007180001180003100005100003000002000001000 9 10 15 (.L 13 0xc44000c3c00124400103c001250001050001550001854300360000300000200000224000a240 17 12) (.L 14 0x364000360001764201758001560201550001358001250001344001244000c44000c38000a38200a240 25 3)) = true ∧
    ckA 7 0 0 3 5 true 23 0x63014100030264093100630063103101410103035310241023104310240053002300430053012301540524014301 (.X 38 0x125000155000165000045820040000030000033c001134001034000f34000e34000e0400010000085400040800152c00033c00165000125000155000144c001228000e04001218001134001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 5 7 15 (.L 7 0x15500012500008540012180008140006140007140 20 21) (.L 12 0x155000125000152c001228000b24000a24000c240010303010340011340007442007140 20 21)) = true ∧
    ckA 8 4 0 4 6 false 32 0x34016411510075083501250035007410741134007400540164010403251134106410541065045400640024005101250141002410040274014101240154113511 (.X 41 0x348001260001224001254000b54200c2c000c58000a58200728000718000c5800055c00051000147c000714001d14001e04000348001d6800127000146c001968301930000d3000126000055c000c5800125400144c001224001124001038000f38000d2c000c2c0007280009200007180005100003080001000 0 1 12 (.L 18 0x51000071400131020144c00071800147c00101830103800027c200308000f3800034800183c3012600012240011240000443001000 4 5) (.L 15 0x348001224000308000920001f0830147c001b2030146c00144c00044c30051000055c001e5c201e040001000 18 3)) = true ∧
    ckA 8 4 0 4 6 true 29 0x25007410740024102400410024010403410134013501351034107509040274015401640165055410641051012501350064005100251054003400 (.X 39 0x338000e5c000e34000b34200c2c00133000164c201650001568001550001b54000754000718001c0c001b5400075400033800156800195c00185c000e5c001650001550001330001218301230001124001024000e3c000c2c000e34000c28000b280009200007180005040004040003080001000 1 4 18 (.L 9 0x338000e5c001c0c00185c0005703005040000603001000004040 14 3) (.L 14 0x338000e5c00030800195c001108301124001064301024000920001b20301b540015680004682004040 14 3)) = true ∧
    ckA 7 0 1 3 5 false 26 0x63216311532153110421432142110321431132116320641803136310031253204320541453100420041042100320031043103210 (.X 38 0xb0c000b08000b64000b60000b18000610000b14000510000110000100000d54000b64000d48000b6000175000164400154c00144c00114c001240001140000b18000d3c000b0c000d38000b14000d3000081c000b08000a240008040007040006100005100001100003000002000001000 0 3 4 (.L 19 0xb64000b6000176420175000166020164400144c00114c00154c000d54000d3c000d30000a3c200a240007302007040009000001000003000 25 11) (.L 17 0xd54000d48000d3000154c00124000073020070400114c001140000100001644000200001858300b60000b08000b0c0003000 21 13)) = true ∧
    ckA 7 0 1 3 5 true 23 0x64196311541553110421041142110321431132116320031363100312532053100420432042100320031043103210 (.X 35 0xb3c000b30000b28000b48001240000b44001140000e40000e34000b48000b3c000958000b4400095400144c001438001338001240001140000e40000f34000e34000918000b3000090c000b280009080008140007040006100005100001100003000002000001000 1 7 16 (.L 9 0x91800090c0009080006100003000002000001100001000007040 6 9) (.L 18 0x95400091800090c001354201338000610000300000e34000510000500000f34000814000b3c000c20300b30000b280007282007040 21 9)) = true ∧
    ckA 8 0 1 4 6 false 32 0x5205210051075183510742074213410741004130521341104214211342064205420651454106410041054113511421004200412641174116421521154213521 (.X 45 0x66400062c00061c00061000067c000674001e7c001e74000d60001120001b78001e7c00067c001428001e7400067400167000164c001b34000e34001668000664000860000d6000165c000254001654000a1400144800134800113c00103c000e30000d3000082c00062c000224000a2400081c00061c0006100005100003040002000001000 4 5 22 (.L 19 0x62c00061c00082c00081c000860000d60000d3000173030165c00164c001654001348000254001448000224001428000a24000a140005100 11 6) (.L 21 0x165400166800165c00025400106820103c000c5c200d3000020000113c000d6000010000112000086000030400081c00190c30066400061c0006100005100 21 22)) = true ∧
    ckA 8 0 1 4 6 true 29 0x4207519651554116411342064205420352034113410742074113511051105215211421104130421351054107410641052100520421004120410 (.X 43 0x1128000628000a24000e28000a34000e30000d30000f30001364001708001c08000f64001a64001364001c04001b04001a6000196000175400165400045000155000132c000248000748000e28001128000628000140000a34000f30000e30000d30000b24000a2400072000042000071400061400010c00040c0002000001000 5 6 22 (.L 12 0x1c0400010000010c001c0800020000040c0002480004200007480007200007140006140 1 28) (.L 20 0x1c0400010c000140001c0800040c00184020196000170800045000136400175400155000132c001654000b24001158301128000a240006280006140 1 28)) = true ∧
    ckA 9 8 1 5 7 false 38 0x85218511462175216521461175114511651136210621361162110521351152118520861805138510051275204520652076144610751045106510062036100610621035200520351005105210 (.X 47 0x119400119000110c001104001120001118000814000614000714000c1c300c24000a2400136c001194001360001190002384002284002074001f74001e74001c64001b64001a6400185800175800112000135400110c001350001118001348000d2c001104001038000f38000d24000c24000b24000a240008140007140006140004000003000002000001000 0 3 4 (.L 27 0x1194001190002294202284001f90201f74002384002074001c8c201c64001a80201a64001b6400136c001354001348001054201038000b48200b24000f38000a2400043c2004000002282002000003000 37 17) (.L 23 0x136c001360001348001b64001858000b48200b24001a64001758000a24002068302074001e5c301e74000228200200001f7400010000247c30119000110400110c0003000 27 19)) = true ∧
    ckA 9 8 1 5 7 true 35 0x86198511761546117511451165110621361106116211052135115211852005138510051246207520452065204610751045106510362006203610621035200520351005105210 (.X 44 0x135c00135000134800136c001364001b60001960001a60001f68301f70001d7000136c00135c001188001364001184002078002070001f70001e70001d70001b60001a6000196000175400165400111c00135000110c001348001104001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 10 (.L 27 0x118400111c00110c001e84201e70000714000300001d70000814000400001674201654001020301034000e10300e34001754000f3400135c00143c301350001348000b48200b24000a240002282002000 33 17) (.L 19 0x1350001348000f50200f34000b48200b24001034000c2400084020081400063020061400071400111c00110c0011040003000001000002000 20 19)) = true ∧
    ckA 8 1 2 4 6 false 32 0x64311430152005305431052075281431743074314320142074200531532015306430543065245420642004200423043104300422742143216421542153211531 (.X 37 0x65800062800061c000614000670000668001070301140001b7c001e54001d68301d44000670001b04000668000964000460001530001130000d3000095c00065800155000094c000948001140000f38000d2c000c2c00062800092000061c0006140004080001080003080001000 2 3 18 (.L 21 0x94800094c00095c000048300100000b4c200c2c000f5c200f38001b04001530001538001b7c001e5400167c30065800077820061c0006140003142003080 18 9) (.L 19 0x61c000628001e1c301e54001428301550001530000c2c00132c30094c0009200009480018203004600000483001000004080001080003080 7 6)) = true ∧
    ckA 8 1 2 4 6 true 29 0x15211530052104300420742014307430742164305430532115316421652575290531042205300423043153206420542014315421432143201420 (.X 35 0x95c000954000920000930001a24001030301140000308001c68301c44001b1c001a2400192c00182c00095c00160400110c000f0c000954000b50001348000748001140000f38000338000b34000930000b280009200007140006140001140004080003080001000 5 6 18 (.L 12 0xb2800192c00182c001b28301b1c0016643016040000603001000007140001140006140 10 11) (.L 21 0xb2800192c000b50001b28301b1c001664301604000f50200f0c00074800014800030800134800040800154c30095400081020092000095c00065c2006140 10 11)) = true ∧
    ckA 9 1 2 5 7 false 38 0x6318531053185217531653175216521463116314621632115314521532106308530053086280620052385200522052075306530762475206520163046201620632045301530452015205320 (.X 48 0xf90000f88000f50000f38000f58000f48000858300814000648300614000714000724000224001194000f9000118c000f88001d80002180001b78001f78001878001d68001c68001b6800195c00185c000f58001154000f5000114c000f48001140000b28000f38000d30000430000b24000724000a240002240008140007140006140004000003000002000001000 0 3 7 (.L 24 0xf90000f88002190202180001f88201f78001d80001b78001d68001b68001c68002570201194001154001140000d54200d30000a40200a240004300002240004000002000003000 36 15) (.L 24 0x119400118c001140001c94301c6800198c30195c000a40200a24001b6800185c000224001b78001878000200001f7800010000227c300f88000e04200f38000f500003503003000 37 17)) = true ∧
    ckA 9 1 2 5 7 true 35 0x6310531862906218521762575216521163146211621632115314521532106308530053005238520052205207530653075206520463016304620632045301530452015205320 (.X 45 0x108400104800103c00108800107c001a88301a5c00187c30185c00195c00196c00156c001088001084000e8000107c000e78001d70001d6c00196c001c6c00156c001a5c00195c00185c001650001550000e4c001048000e4400103c000e3400082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 13 (.L 26 0xe78000e4c000e44001c78201c6c00074c30071400034430030000156c00081400040000155000082c00042c001650000c2c00215820108400123030104800103c000a3c200a240002240002000 30 14) (.L 20 0x104800103c000c48200c2c000a3c200a2400082c00062400081400061400071400131c200e4c000e44000e340003443003000001343001000002000 18 16)) = true ∧
    ckA 10 17 2 6 8 false 44 0x7319631063196215731863176315721862156217621473117314721732116314621632107309630063097280720062396200622062086305630763087245720862056207620173047201720732046301630462016206320 (.X 49 0x12a80012a000125c001244001264001254000864300814000654300614000714000c1c300c24000a240014ac0012a80014a40012a0002794002694002484002384002284002074001f74001e74001c68001b6800126400146000125c00145800125400144c000d2c001244001038000f38000d24000c24000b24000a240008140007140006140004000003000002000001000 0 3 7 (.L 28 0x12a80012a00026a82026940023a020238400279400248400209c202074001e90201e74001f74002b7c2014ac00146000144c001060201038000b4c200b24000f38000a2400043c2004000002282002000003000 42 18) (.L 27 0x14ac0014a400144c001fac301f74001ca4301c68000b4c200b24001e74001b68000a2400247830248400226c30228400022820020000238400010000288c3012a000110420124400125c00035c3003000 43 20)) = true ∧
    ckA 10 17 2 6 8 true 41 0x7310631972907219621872557218621562176211731472117217321163146216321073096300630062396200622062057308630563076305720862056207620473017304720732046301630462016206320 (.X 46 0x149c00145800144c0014a0001494001ea0301e6c001c94301c6c001d6c00227430227c00207c0014a000149c00129800149400129000238400237c00227c00217c00207c001e6c001d6c001c6c001a6000196000125c00145800125400144c001244001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 30 0x129000125c00125400219020217c00075c30071400035430030000207c000814000400001980201960001020301034000e10300e34001a60000f3400276820149c00163c30145800144c000b4c200b24000a240002282002000 36 18) (.L 22 0x145800144c000f58200f34000b4c200b24001034000c2400084020081400063020061400071400171c20125c0012540012440003543003000001443001000002000 22 20)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c000m : ckA 6 0 0 2 4 false 17 0x43044200321153084201310121013201320042112100520131005211020202035200 (.X 30 0xb04000a04000100000f0020083c00062000060800050800030800040800081000062000102000103c00083c000b38000e1c000b04000a04000d04000c24000b24000a2400081000070c0006080005080004080003080001000 3 7 15 (.L 6 0xb04000a04000b38000a38000e1c00070c0 1 11) (.L 9 0xb04000a04000b24000a24000c2400053030050800030800070c0 1 11)) = true := g_8.1
lemma c_c000p : ckA 6 0 0 2 4 true 17 0x53095201430542013101320121015210020352004210420032103100020232002100 (.X 30 0x20c00020000023c000d3c200d2c000b2800082800082400081c000830000b30000b2800024000023c000e34000e2c000d2c000830000b30000828000b2800082400081c00061000050400020c00040c00010c0002000001000 3 1 7 (.L 11 0x20c00020000040c00040000061000091830082400081c00051c20050400010c0 3 2) (.L 11 0x82400081c00062420061000051c20050400040000010000020000020c00010c0 9 8)) = true := g_8.2.1
lemma c_c001m : ckA 7 0 0 3 5 false 26 0x63116301531143115301430124112401410123013101631064080303630053104310540453004300240041000302231023003100 (.X 43 0xc44000c3c000c38000c2c00072c200718000118000200000100000364000360000300000310000510000518000118000364000360001358001758001250001550001050000c44001344001244000c3c00103c000c38000c34000c2c00081c000a240002240008180005180007180001180003100005100003000002000001000 9 10 15 (.L 13 0xc44000c3c00124400103c001250001050001550001854300360000300000200000224000a240 17 12) (.L 14 0x364000360001764201758001560201550001358001250001344001244000c44000c38000a38200a240 25 3)) = true := g_8.2.2.1
lemma c_c001p : ckA 7 0 0 3 5 true 23 0x63014100030264093100630063103101410103035310241023104310240053002300430053012301540524014301 (.X 38 0x125000155000165000045820040000030000033c001134001034000f34000e34000e0400010000085400040800152c00033c00165000125000155000144c001228000e04001218001134001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 5 7 15 (.L 7 0x15500012500008540012180008140006140007140 20 21) (.L 12 0x155000125000152c001228000b24000a24000c240010303010340011340007442007140 20 21)) = true := g_8.2.2.2.1
lemma c_c002m : ckA 8 4 0 4 6 false 32 0x34016411510075083501250035007410741134007400540164010403251134106410541065045400640024005101250141002410040274014101240154113511 (.X 41 0x348001260001224001254000b54200c2c000c58000a58200728000718000c5800055c00051000147c000714001d14001e04000348001d6800127000146c001968301930000d3000126000055c000c5800125400144c001224001124001038000f38000d2c000c2c0007280009200007180005100003080001000 0 1 12 (.L 18 0x51000071400131020144c00071800147c00101830103800027c200308000f3800034800183c3012600012240011240000443001000 4 5) (.L 15 0x348001224000308000920001f0830147c001b2030146c00144c00044c30051000055c001e5c201e040001000 18 3)) = true := g_8.2.2.2.2.1
lemma c_c002p : ckA 8 4 0 4 6 true 29 0x25007410740024102400410024010403410134013501351034107509040274015401640165055410641051012501350064005100251054003400 (.X 39 0x338000e5c000e34000b34200c2c00133000164c201650001568001550001b54000754000718001c0c001b5400075400033800156800195c00185c000e5c001650001550001330001218301230001124001024000e3c000c2c000e34000c28000b280009200007180005040004040003080001000 1 4 18 (.L 9 0x338000e5c001c0c00185c0005703005040000603001000004040 14 3) (.L 14 0x338000e5c00030800195c001108301124001064301024000920001b20301b540015680004682004040 14 3)) = true := g_8.2.2.2.2.2.1
lemma c_c010m : ckA 7 0 1 3 5 false 26 0x63216311532153110421432142110321431132116320641803136310031253204320541453100420041042100320031043103210 (.X 38 0xb0c000b08000b64000b60000b18000610000b14000510000110000100000d54000b64000d48000b6000175000164400154c00144c00114c001240001140000b18000d3c000b0c000d38000b14000d3000081c000b08000a240008040007040006100005100001100003000002000001000 0 3 4 (.L 19 0xb64000b6000176420175000166020164400144c00114c00154c000d54000d3c000d30000a3c200a240007302007040009000001000003000 25 11) (.L 17 0xd54000d48000d3000154c00124000073020070400114c001140000100001644000200001858300b60000b08000b0c0003000 21 13)) = true := g_8.2.2.2.2.2.2.1
lemma c_c010p : ckA 7 0 1 3 5 true 23 0x64196311541553110421041142110321431132116320031363100312532053100420432042100320031043103210 (.X 35 0xb3c000b30000b28000b48001240000b44001140000e40000e34000b48000b3c000958000b4400095400144c001438001338001240001140000e40000f34000e34000918000b3000090c000b280009080008140007040006100005100001100003000002000001000 1 7 16 (.L 9 0x91800090c0009080006100003000002000001100001000007040 6 9) (.L 18 0x95400091800090c001354201338000610000300000e34000510000500000f34000814000b3c000c20300b30000b280007282007040 21 9)) = true := g_8.2.2.2.2.2.2.2.1
lemma c_c011m : ckA 8 0 1 4 6 false 32 0x5205210051075183510742074213410741004130521341104214211342064205420651454106410041054113511421004200412641174116421521154213521 (.X 45 0x66400062c00061c00061000067c000674001e7c001e74000d60001120001b78001e7c00067c001428001e7400067400167000164c001b34000e34001668000664000860000d6000165c000254001654000a1400144800134800113c00103c000e30000d3000082c00062c000224000a2400081c00061c0006100005100003040002000001000 4 5 22 (.L 19 0x62c00061c00082c00081c000860000d60000d3000173030165c00164c001654001348000254001448000224001428000a24000a140005100 11 6) (.L 21 0x165400166800165c00025400106820103c000c5c200d3000020000113c000d6000010000112000086000030400081c00190c30066400061c0006100005100 21 22)) = true := g_8.2.2.2.2.2.2.2.2.1
lemma c_c011p : ckA 8 0 1 4 6 true 29 0x4207519651554116411342064205420352034113410742074113511051105215211421104130421351054107410641052100520421004120410 (.X 43 0x1128000628000a24000e28000a34000e30000d30000f30001364001708001c08000f64001a64001364001c04001b04001a6000196000175400165400045000155000132c000248000748000e28001128000628000140000a34000f30000e30000d30000b24000a2400072000042000071400061400010c00040c0002000001000 5 6 22 (.L 12 0x1c0400010000010c001c0800020000040c0002480004200007480007200007140006140 1 28) (.L 20 0x1c0400010c000140001c0800040c00184020196000170800045000136400175400155000132c001654000b24001158301128000a240006280006140 1 28)) = true := g_8.2.2.2.2.2.2.2.2.2.1
lemma c_c012m : ckA 9 8 1 5 7 false 38 0x85218511462175216521461175114511651136210621361162110521351152118520861805138510051275204520652076144610751045106510062036100610621035200520351005105210 (.X 47 0x119400119000110c001104001120001118000814000614000714000c1c300c24000a2400136c001194001360001190002384002284002074001f74001e74001c64001b64001a6400185800175800112000135400110c001350001118001348000d2c001104001038000f38000d24000c24000b24000a240008140007140006140004000003000002000001000 0 3 4 (.L 27 0x1194001190002294202284001f90201f74002384002074001c8c201c64001a80201a64001b6400136c001354001348001054201038000b48200b24000f38000a2400043c2004000002282002000003000 37 17) (.L 23 0x136c001360001348001b64001858000b48200b24001a64001758000a24002068302074001e5c301e74000228200200001f7400010000247c30119000110400110c0003000 27 19)) = true := g_8.2.2.2.2.2.2.2.2.2.2.1
lemma c_c012p : ckA 9 8 1 5 7 true 35 0x86198511761546117511451165110621361106116211052135115211852005138510051246207520452065204610751045106510362006203610621035200520351005105210 (.X 44 0x135c00135000134800136c001364001b60001960001a60001f68301f70001d7000136c00135c001188001364001184002078002070001f70001e70001d70001b60001a6000196000175400165400111c00135000110c001348001104001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 10 (.L 27 0x118400111c00110c001e84201e70000714000300001d70000814000400001674201654001020301034000e10300e34001754000f3400135c00143c301350001348000b48200b24000a240002282002000 33 17) (.L 19 0x1350001348000f50200f34000b48200b24001034000c2400084020081400063020061400071400111c00110c0011040003000001000002000 20 19)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c020m : ckA 8 1 2 4 6 false 32 0x64311430152005305431052075281431743074314320142074200531532015306430543065245420642004200423043104300422742143216421542153211531 (.X 37 0x65800062800061c000614000670000668001070301140001b7c001e54001d68301d44000670001b04000668000964000460001530001130000d3000095c00065800155000094c000948001140000f38000d2c000c2c00062800092000061c0006140004080001080003080001000 2 3 18 (.L 21 0x94800094c00095c000048300100000b4c200c2c000f5c200f38001b04001530001538001b7c001e5400167c30065800077820061c0006140003142003080 18 9) (.L 19 0x61c000628001e1c301e54001428301550001530000c2c00132c30094c0009200009480018203004600000483001000004080001080003080 7 6)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c020p : ckA 8 1 2 4 6 true 29 0x15211530052104300420742014307430742164305430532115316421652575290531042205300423043153206420542014315421432143201420 (.X 35 0x95c000954000920000930001a24001030301140000308001c68301c44001b1c001a2400192c00182c00095c00160400110c000f0c000954000b50001348000748001140000f38000338000b34000930000b280009200007140006140001140004080003080001000 5 6 18 (.L 12 0xb2800192c00182c001b28301b1c0016643016040000603001000007140001140006140 10 11) (.L 21 0xb2800192c000b50001b28301b1c001664301604000f50200f0c00074800014800030800134800040800154c30095400081020092000095c00065c2006140 10 11)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c021m : ckA 9 1 2 5 7 false 38 0x6318531053185217531653175216521463116314621632115314521532106308530053086280620052385200522052075306530762475206520163046201620632045301530452015205320 (.X 48 0xf90000f88000f50000f38000f58000f48000858300814000648300614000714000724000224001194000f9000118c000f88001d80002180001b78001f78001878001d68001c68001b6800195c00185c000f58001154000f5000114c000f48001140000b28000f38000d30000430000b24000724000a240002240008140007140006140004000003000002000001000 0 3 7 (.L 24 0xf90000f88002190202180001f88201f78001d80001b78001d68001b68001c68002570201194001154001140000d54200d30000a40200a240004300002240004000002000003000 36 15) (.L 24 0x119400118c001140001c94301c6800198c30195c000a40200a24001b6800185c000224001b78001878000200001f7800010000227c300f88000e04200f38000f500003503003000 37 17)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c021p : ckA 9 1 2 5 7 true 35 0x6310531862906218521762575216521163146211621632115314521532106308530053005238520052205207530653075206520463016304620632045301530452015205320 (.X 45 0x108400104800103c00108800107c001a88301a5c00187c30185c00195c00196c00156c001088001084000e8000107c000e78001d70001d6c00196c001c6c00156c001a5c00195c00185c001650001550000e4c001048000e4400103c000e3400082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 13 (.L 26 0xe78000e4c000e44001c78201c6c00074c30071400034430030000156c00081400040000155000082c00042c001650000c2c00215820108400123030104800103c000a3c200a240002240002000 30 14) (.L 20 0x104800103c000c48200c2c000a3c200a2400082c00062400081400061400071400131c200e4c000e44000e340003443003000001343001000002000 18 16)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c022m : ckA 10 17 2 6 8 false 44 0x7319631063196215731863176315721862156217621473117314721732116314621632107309630063097280720062396200622062086305630763087245720862056207620173047201720732046301630462016206320 (.X 49 0x12a80012a000125c001244001264001254000864300814000654300614000714000c1c300c24000a240014ac0012a80014a40012a0002794002694002484002384002284002074001f74001e74001c68001b6800126400146000125c00145800125400144c000d2c001244001038000f38000d24000c24000b24000a240008140007140006140004000003000002000001000 0 3 7 (.L 28 0x12a80012a00026a82026940023a020238400279400248400209c202074001e90201e74001f74002b7c2014ac00146000144c001060201038000b4c200b24000f38000a2400043c2004000002282002000003000 42 18) (.L 27 0x14ac0014a400144c001fac301f74001ca4301c68000b4c200b24001e74001b68000a2400247830248400226c30228400022820020000238400010000288c3012a000110420124400125c00035c3003000 43 20)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c022p : ckA 10 17 2 6 8 true 41 0x7310631972907219621872557218621562176211731472117217321163146216321073096300630062396200622062057308630563076305720862056207620473017304720732046301630462016206320 (.X 46 0x149c00145800144c0014a0001494001ea0301e6c001c94301c6c001d6c00227430227c00207c0014a000149c00129800149400129000238400237c00227c00217c00207c001e6c001d6c001c6c001a6000196000125c00145800125400144c001244001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 30 0x129000125c00125400219020217c00075c30071400035430030000207c000814000400001980201960001020301034000e10300e34001a60000f3400276820149c00163c30145800144c000b4c200b24000a240002282002000 36 18) (.L 22 0x145800144c000f58200f34000b4c200b24001034000c2400084020081400063020061400071400171c20125c0012540012440003543003000001443001000002000 22 20)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_9 :
    ckA 7 16 0 2 5 false 18 0x420162016211020263082101320131002100420032004211310132110203620053044300 (.X 29 0xc0c00031400030800080820081c00091c000938001038000f3800091c000b44000b30000a38000938001038000f38000d0c000c0c000b14000314000020000a1c00001c00091c00081c0006100005100003080001003 4 6 13 (.L 10 0xc0c000314000b30000b14000b44001044301038000f3800063c2006100 3 12) (.L 5 0xc0c000314000c100005100006100 3 12)) = true ∧
    ckA 7 16 0 2 5 true 18 0x620162102100421062006309210142010202321031000203320131013200420053054301 (.X 30 0x93c00091c001124000a44200a14000b1400062c00064000063400061000051000112400062c00064000093c000a00000f0c000838000634000930000b14000a1400001400091c00081c00031c0006100005100003080001003 2 3 13 (.L 10 0x93c00091c000f2000081c0008380010383006400006340002342003080 15 9) (.L 5 0x93c00091c000f0c00031c0003080 15 9)) = true ∧
    ckA 8 32 0 3 6 false 27 0x731173015311431153014301241124014101230131017310740803037300531043105300430024004100030223102300310064045400 (.X 44 0xd48000d40000d3c000d3000093020092000032000040800030800056800056400050800051800071800072000032000056800056400145c00185c001354001654001154000d48001448001348000d40001140000d3c000d38000d30000024000b280004280000200007200009200003200005180007180005080004080003080001003 10 11 16 (.L 13 0xd48000d40001348001140001354001154001654001958300564000508000408000428000b280 18 13) (.L 14 0x56800056400186820185c00166420165400145c001354001448001348000d48000d3c000b3c200b280 26 5)) = true ∧
    ckA 8 32 0 3 6 true 24 0x740973015301430124014101230131017310030373005310431053004300241024004100030223102300310064055401 (.X 40 0x518000508000558001558201550001150001140000e40000e3c000e34000e4800134800135000115000055c000558000054000050001350001550001150000e48001348000e40001140000e3c000e3400082c000c2c00042c000724000a240003240005180008180007180005080004080003080001003 2 3 7 (.L 14 0x51800050800081800040800082c00042c000c2c000f30300e3c000e34000a34200a240003240003080 6 5) (.L 13 0xe3c000e34000c3c200c2c000a34200a2400082c0007240008180007180005180005080003080 15 14)) = true ∧
    ckA 9 68 0 4 7 false 33 0x251125016400240135002500510084012410240041006410350134015101410184008410351104038508540034000402841154103410541164115401640175046500 (.X 46 0x1234001134000f34001034001e40200b78000b28001858001728201758000964000958000920000968001b68001c6c300b70000b28002048001f48000b78000b00001e00001174000b70000968001b6800096400095800185800175800075400140c00130c001234001134001034000f34000538000d30000b280009200007180005100003080001003 2 3 19 (.L 9 0x1234001134001f4800117400147c30140c00137430130c0003080 13 18) (.L 17 0xf3400123400153c200754002048000718000e803005380018182018580005100009580008103009200009640002642003080 13 15)) = true ∧
    ckA 9 68 0 4 7 true 30 0x240124102500640135002510340084104101840004033410351054006400240035015410641051012501540134014100510085098401040275056501 (.X 42 0x608000508000308001a0c20086800081c001d1c20157400164c00154c00144c001328000a24000d2430083400081c00157400067000086800056c000800001a0000194000056000105c00164c00154c00144c00132800123000113000103c000638000834000c2c000a2400081c0006080005080004080003080001003 11 12 19 (.L 14 0x50800060800056c00063800196c30194000173830105c00103c00143c30144c00164c000b58200c2c0 2 5) (.L 9 0x608000508000670000560001270301230001160301130000c2c0 2 6)) = true ∧
    ckA 8 32 1 3 6 false 27 0x732173115321531104214321421103214311321173207418031373100312532043205310042004104210032003104310321064145410 (.X 39 0xc14000c10000c68000c64000c20000818000c1c000718000318000308000e58000c68000e4c000c64001854001748001650001550001250001344001244000c20000e40000c14000e3c000c1c000e34000024000c10000b2800000c00090c0008180007180003180005080004080003080001003 2 5 3 (.L 19 0xc68000c64001868201854001764201748001550001250001650000e58000e40000e34000b40200b2800093420090c000a080003080005080 26 12) (.L 17 0xe58000e4c000e3400165000134400093420090c00125000124400030800174800040800195c300c64000c10000c140005080 22 14)) = true ∧
    ckA 8 32 1 3 6 true 24 0x741973115311042104114211032143113211732003137310031253205310042043204210032003104310321064155411 (.X 36 0xd44000d38000d30000d50001448000d4c00134800104800103c000d50000d44000b5c000d4c000b5800005400004000154000144800134800104800113c00103c000b20000d38000b14000d30000b10000a1c00090c0008180007180003180005080004080003080001003 3 9 16 (.L 9 0xb20000b14000b1000081800050800040800031800030800090c0 8 11) (.L 18 0xb58000b20000b1400155820154000081800050800103c00071800070800113c000a1c000d44000e28300d38000d3000093020090c0 22 11)) = true ∧
    ckA 9 64 1 4 7 false 33 0x42164203510641084200520842104205210051084110521641154103410841004138518041204105211351154204210342064213521542142115411341175146510 (.X 44 0xe58000e34001a38001938000e5c00185c001348001b38001b60001e60000480002040000a7c000964001e4c00004c000074001374001070001b38001a3800193800185c000e5c000e58000c18000c5400105400035000094800134800104400103c000934000e34000c2c00032c000a200009200007140006140004080003080001003 22 14 26 (.L 20 0x1938000e34000964000934000948001348001374001174301044001054002040000c54000480000c2c00040800032c000308000350001650300e580 14 25) (.L 20 0x1054001044001070000c54001d44201374001f70200a7c000c18001348000a20000614000948000920000714000964001a1c301a38001938000e580 21 16)) = true ∧
    ckA 9 64 1 4 7 true 30 0x351042115210341004210511052184105211341135113420642035205420541064104210041384206411541104200520851904108411041275156511 (.X 39 0x162c000b2800192c00182c00172c00073000066c000c48001560001b74001d38001970001470001b4000155c000c68000e6800192c00182c00172c00162c00154c00142000092000132000123c00113c00103c000e34000c10000b280009000008000007080006080005080004080003080001003 13 14 19 (.L 21 0x30800070800060800090c20092000073000066c001420000c48001b4000147000123c00103c00197000113c00192c000a44300b2800162c000d58200e340 2 3) (.L 11 0x60800070800040800066c000730000c10001b74000c68001d38000e68000e340 2 6)) = true ∧
    ckA 10 136 1 5 8 false 39 0x952195114621752165214611751145116511362106213611621105213511521195209618051395100512752045206520461075104510651006203610061062103520052035100510521086147610 (.X 48 0x129800129400121400120c001228001220000a1c00081c00091c000e24300e2c000c2c001470001298001464001294002488002388002178002078001f78001d68001c68001b6800195c00185c00122800145800121400145400122000144c00003400120c00113c00103c00002c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 2 5 4 (.L 27 0x1298001294002398202388002094202078002488002178001d90201d68001b84201b68001c6800147000145800144c00115820113c000d4c200d2c00103c000c2c0006402006080004302004080005080 38 18) (.L 23 0x147000146400144c001c6800195c000d4c200d2c001b6800185c000c2c00216c302178001f60301f7800043020040800207800030800258030129400120c0012140005080 28 20)) = true ∧
    ckA 10 136 1 5 8 true 36 0x961995114611751145116511062136110611621105213511521195200513951005124620752045206520461075104510651036200620361062103520052035100510521086157611 (.X 45 0x156400155800155000157400156c001d68001b68001c68002170302178001f7800157400156400138c00156c001388000080000078002178002078001f78001d68001c68001b6800195c00185c00132400155800131400155000130c00123c00113c00103c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 2 4 10 (.L 27 0x138800132400131400208820207800091c000508001f78000a1c00060800187c20185c00122830123c00101830103c00195c00113c001564001644301558001550000d50200d2c000c2c0004302004080 34 19) (.L 19 0x155800155000115820113c000d50200d2c00123c000e2c000a48200a1c00083820081c00091c00132400131400130c0005080003080004080 22 21)) = true ∧
    ckA 9 65 2 4 7 false 30 0x153015201431532054206420053084310430052084211531053114208420852804220420042304314320143043216421542164315321543175246520 (.X 38 0x1634001534000d4c000d30001734000d50001d5c301d68001c50301c68001a64001d68001c6800076c000964000064001a64000060001960001734001634001534000d50000d4c000348000b44000940000b3c000b38000d30000b280009200007140003140006140004080003080001003 2 4 19 (.L 21 0xb28000b44000b3c001b2830076c00124430034800183c201960000714000314000964000614000940001318300d4c000c40200d300016340004582004080 10 11) (.L 19 0xd30001534001030300940000854300920000964001960000f60300b3c000b28000b44001b2830076c0012443003480007080003080004080 12 13)) = true ∧
    ckA 9 65 2 4 7 true 33 0x543164311430643054301530532054206420052184218431043085291531053143201420842005300422042004311431432153211521042384306421542175256521 (.X 38 0x53800052800051000054400055c00124430074800065c30071800207c001078001c74001c68001a6c001064001a6400196000030800070800055c001630001530000c50000c4c00074800054400103c000538000c34000c2c0005280009200002200007180005100003000002000001003 8 9 6 (.L 17 0xc50000c2c000c34001e50301078000f2c30103c001b34301a6c001064001a64001960000e603005380005280009283009200 20 12) (.L 20 0x510000538001d10201c74001838201960001c68001a64001a6c000d6c200c34001530001630001f5420207c0003582003080020200002200009200 4 5)) = true ∧
    ckA 10 129 2 5 8 false 39 0x63195310531952175316531752165214631163146216321153145215321063095300530962806200523952005220520753065307520652016304620162063204530153045201520532086247620 (.X 49 0x109400108c00105400103c00105c00104c000a5c300a1c00084c30081c00091c00092c00042c00129800109400129000108c001e84002284001c7c00207c00197c001e6c001d6c001c6c001a6000196000105c00125800105400125000104c00124400003000103c000e3400063400002c00092c000c2c00042c000a1c00091c00081c0006080005080004080003080001003 2 5 7 (.L 24 0x109400108c00229420228400208c20207c001e84001c7c001e6c001c6c001d6c002674201298001258001244000e58200e34000c44200c2c00063400042c0006080004080005080 37 16) (.L 24 0x1298001290001244001d98301d6c001a90301a60000c44200c2c001c6c00196000042c001c7c00197c00040800207c00030800238030108c000f0c20103c0010540005543005080 38 18)) = true ∧
    ckA 10 129 2 5 8 true 36 0x63105319629062195217521652116314621162163211531452153210630953005300523952005220520753065307520652046301630462063204530153045201520532086257621 (.X 46 0x128800125000124400128c001280001c8c301c64001a80301a64001b64001b7400177400128c00128800108400128000107c000078000074001b74001e74001774001c64001b64001a6400185800175800105400125000104c00124400103c000a34000e3400063400082c000c2c00042c000a1c00091c00081c0006080005080004080003080001003 2 4 13 (.L 26 0x107c00105400104c001e7c201e7400095430091c00054c300508001774000a1c000608001758000a34000634001858000e34002260201288001438301250001244000c44200c2c00042c0004080 31 16) (.L 20 0x1250001244000e50200e34000c44200c2c000a3400082c000a1c00081c00091c00152420105400104c00103c00054c30050800033c3003080004080 20 18)) = true ∧
    ckA 11 273 2 6 9 false 45 0x731a6310631a621573186317631572186215621762147311731472173211631462163210730a6300630a72807200623a62006220620863056307630572086205620762017304720172073204630163046201620632097248720 (.X 50 0x13ac0013a4001360001348001368001358000a68300a1c00085830081c00091c000e24300e2c000c2c0015b00013ac0015a80013a4002898002798002588002488002388002178002078001f78001d6c001c6c00136800156400136000155c00135800155000003400134800113c00103c00002c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 2 5 7 (.L 28 0x13ac0013a40027ac2027980024a42024880028980025880021a0202178001f94201f78002078002c802015b000156400155000116420113c000d50200d2c00103c000c2c0006402006080004302004080005080 43 19) (.L 27 0x15b00015a80015500020b0302078001da8301d6c000d50200d2c001f78001c6c000c2c00257c3025880023703023880004302004080024880003080029903013a400120c2013480013600005603005080 44 21)) = true ∧
    ckA 11 273 2 6 9 true 42 0x7310631a7290721a621572186215621762117314721172173211631462163210730a63006300623a620062206205730863056307630572086205620762047301730472073204630163046201620632097258721 (.X 47 0x16a00016600016540016a40016980020a4302074001e98301e74001f7400247c3024840022840016a40016a000149c00169800149400008c000084002484002384002284002074001f74001e74001c68001b6800146400166000145c00165400144c00123c00113c00103c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 2 4 13 (.L 30 0x149400146400145c00239420238400096430091c00055c300508002284000a1c000608001b88201b6800122830123c00101830103c001c6800113c0028702016a0001844301660001654000d54200d2c000c2c0004302004080 37 20) (.L 22 0x166000165400116020113c000d54200d2c00123c000e2c000a48200a1c00083820081c00091c00192420146400145c00144c00055c30050800034c3003080004080 24 22)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c100m : ckA 7 16 0 2 5 false 18 0x420162016211020263082101320131002100420032004211310132110203620053044300 (.X 29 0xc0c00031400030800080820081c00091c000938001038000f3800091c000b44000b30000a38000938001038000f38000d0c000c0c000b14000314000020000a1c00001c00091c00081c0006100005100003080001003 4 6 13 (.L 10 0xc0c000314000b30000b14000b44001044301038000f3800063c2006100 3 12) (.L 5 0xc0c000314000c100005100006100 3 12)) = true := g_9.1
lemma c_c100p : ckA 7 16 0 2 5 true 18 0x620162102100421062006309210142010202321031000203320131013200420053054301 (.X 30 0x93c00091c001124000a44200a14000b1400062c00064000063400061000051000112400062c00064000093c000a00000f0c000838000634000930000b14000a1400001400091c00081c00031c0006100005100003080001003 2 3 13 (.L 10 0x93c00091c000f2000081c0008380010383006400006340002342003080 15 9) (.L 5 0x93c00091c000f0c00031c0003080 15 9)) = true := g_9.2.1
lemma c_c101m : ckA 8 32 0 3 6 false 27 0x731173015311431153014301241124014101230131017310740803037300531043105300430024004100030223102300310064045400 (.X 44 0xd48000d40000d3c000d3000093020092000032000040800030800056800056400050800051800071800072000032000056800056400145c00185c001354001654001154000d48001448001348000d40001140000d3c000d38000d30000024000b280004280000200007200009200003200005180007180005080004080003080001003 10 11 16 (.L 13 0xd48000d40001348001140001354001154001654001958300564000508000408000428000b280 18 13) (.L 14 0x56800056400186820185c00166420165400145c001354001448001348000d48000d3c000b3c200b280 26 5)) = true := g_9.2.2.1
lemma c_c101p : ckA 8 32 0 3 6 true 24 0x740973015301430124014101230131017310030373005310431053004300241024004100030223102300310064055401 (.X 40 0x518000508000558001558201550001150001140000e40000e3c000e34000e4800134800135000115000055c000558000054000050001350001550001150000e48001348000e40001140000e3c000e3400082c000c2c00042c000724000a240003240005180008180007180005080004080003080001003 2 3 7 (.L 14 0x51800050800081800040800082c00042c000c2c000f30300e3c000e34000a34200a240003240003080 6 5) (.L 13 0xe3c000e34000c3c200c2c000a34200a2400082c0007240008180007180005180005080003080 15 14)) = true := g_9.2.2.2.1
lemma c_c102m : ckA 9 68 0 4 7 false 33 0x251125016400240135002500510084012410240041006410350134015101410184008410351104038508540034000402841154103410541164115401640175046500 (.X 46 0x1234001134000f34001034001e40200b78000b28001858001728201758000964000958000920000968001b68001c6c300b70000b28002048001f48000b78000b00001e00001174000b70000968001b6800096400095800185800175800075400140c00130c001234001134001034000f34000538000d30000b280009200007180005100003080001003 2 3 19 (.L 9 0x1234001134001f4800117400147c30140c00137430130c0003080 13 18) (.L 17 0xf3400123400153c200754002048000718000e803005380018182018580005100009580008103009200009640002642003080 13 15)) = true := g_9.2.2.2.2.1
lemma c_c102p : ckA 9 68 0 4 7 true 30 0x240124102500640135002510340084104101840004033410351054006400240035015410641051012501540134014100510085098401040275056501 (.X 42 0x608000508000308001a0c20086800081c001d1c20157400164c00154c00144c001328000a24000d2430083400081c00157400067000086800056c000800001a0000194000056000105c00164c00154c00144c00132800123000113000103c000638000834000c2c000a2400081c0006080005080004080003080001003 11 12 19 (.L 14 0x50800060800056c00063800196c30194000173830105c00103c00143c30144c00164c000b58200c2c0 2 5) (.L 9 0x608000508000670000560001270301230001160301130000c2c0 2 6)) = true := g_9.2.2.2.2.2.1
lemma c_c110m : ckA 8 32 1 3 6 false 27 0x732173115321531104214321421103214311321173207418031373100312532043205310042004104210032003104310321064145410 (.X 39 0xc14000c10000c68000c64000c20000818000c1c000718000318000308000e58000c68000e4c000c64001854001748001650001550001250001344001244000c20000e40000c14000e3c000c1c000e34000024000c10000b2800000c00090c0008180007180003180005080004080003080001003 2 5 3 (.L 19 0xc68000c64001868201854001764201748001550001250001650000e58000e40000e34000b40200b2800093420090c000a080003080005080 26 12) (.L 17 0xe58000e4c000e3400165000134400093420090c00125000124400030800174800040800195c300c64000c10000c140005080 22 14)) = true := g_9.2.2.2.2.2.2.1
lemma c_c110p : ckA 8 32 1 3 6 true 24 0x741973115311042104114211032143113211732003137310031253205310042043204210032003104310321064155411 (.X 36 0xd44000d38000d30000d50001448000d4c00134800104800103c000d50000d44000b5c000d4c000b5800005400004000154000144800134800104800113c00103c000b20000d38000b14000d30000b10000a1c00090c0008180007180003180005080004080003080001003 3 9 16 (.L 9 0xb20000b14000b1000081800050800040800031800030800090c0 8 11) (.L 18 0xb58000b20000b1400155820154000081800050800103c00071800070800113c000a1c000d44000e28300d38000d3000093020090c0 22 11)) = true := g_9.2.2.2.2.2.2.2.1
lemma c_c111m : ckA 9 64 1 4 7 false 33 0x42164203510641084200520842104205210051084110521641154103410841004138518041204105211351154204210342064213521542142115411341175146510 (.X 44 0xe58000e34001a38001938000e5c00185c001348001b38001b60001e60000480002040000a7c000964001e4c00004c000074001374001070001b38001a3800193800185c000e5c000e58000c18000c5400105400035000094800134800104400103c000934000e34000c2c00032c000a200009200007140006140004080003080001003 22 14 26 (.L 20 0x1938000e34000964000934000948001348001374001174301044001054002040000c54000480000c2c00040800032c000308000350001650300e580 14 25) (.L 20 0x1054001044001070000c54001d44201374001f70200a7c000c18001348000a20000614000948000920000714000964001a1c301a38001938000e580 21 16)) = true := g_9.2.2.2.2.2.2.2.2.1
lemma c_c111p : ckA 9 64 1 4 7 true 30 0x351042115210341004210511052184105211341135113420642035205420541064104210041384206411541104200520851904108411041275156511 (.X 39 0x162c000b2800192c00182c00172c00073000066c000c48001560001b74001d38001970001470001b4000155c000c68000e6800192c00182c00172c00162c00154c00142000092000132000123c00113c00103c000e34000c10000b280009000008000007080006080005080004080003080001003 13 14 19 (.L 21 0x30800070800060800090c20092000073000066c001420000c48001b4000147000123c00103c00197000113c00192c000a44300b2800162c000d58200e340 2 3) (.L 11 0x60800070800040800066c000730000c10001b74000c68001d38000e68000e340 2 6)) = true := g_9.2.2.2.2.2.2.2.2.2.1
lemma c_c112m : ckA 10 136 1 5 8 false 39 0x952195114621752165214611751145116511362106213611621105213511521195209618051395100512752045206520461075104510651006203610061062103520052035100510521086147610 (.X 48 0x129800129400121400120c001228001220000a1c00081c00091c000e24300e2c000c2c001470001298001464001294002488002388002178002078001f78001d68001c68001b6800195c00185c00122800145800121400145400122000144c00003400120c00113c00103c00002c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 2 5 4 (.L 27 0x1298001294002398202388002094202078002488002178001d90201d68001b84201b68001c6800147000145800144c00115820113c000d4c200d2c00103c000c2c0006402006080004302004080005080 38 18) (.L 23 0x147000146400144c001c6800195c000d4c200d2c001b6800185c000c2c00216c302178001f60301f7800043020040800207800030800258030129400120c0012140005080 28 20)) = true := g_9.2.2.2.2.2.2.2.2.2.2.1
lemma c_c112p : ckA 10 136 1 5 8 true 36 0x961995114611751145116511062136110611621105213511521195200513951005124620752045206520461075104510651036200620361062103520052035100510521086157611 (.X 45 0x156400155800155000157400156c001d68001b68001c68002170302178001f7800157400156400138c00156c001388000080000078002178002078001f78001d68001c68001b6800195c00185c00132400155800131400155000130c00123c00113c00103c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 2 4 10 (.L 27 0x138800132400131400208820207800091c000508001f78000a1c00060800187c20185c00122830123c00101830103c00195c00113c001564001644301558001550000d50200d2c000c2c0004302004080 34 19) (.L 19 0x155800155000115820113c000d50200d2c00123c000e2c000a48200a1c00083820081c00091c00132400131400130c0005080003080004080 22 21)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c120m : ckA 9 65 2 4 7 false 30 0x153015201431532054206420053084310430052084211531053114208420852804220420042304314320143043216421542164315321543175246520 (.X 38 0x1634001534000d4c000d30001734000d50001d5c301d68001c50301c68001a64001d68001c6800076c000964000064001a64000060001960001734001634001534000d50000d4c000348000b44000940000b3c000b38000d30000b280009200007140003140006140004080003080001003 2 4 19 (.L 21 0xb28000b44000b3c001b2830076c00124430034800183c201960000714000314000964000614000940001318300d4c000c40200d300016340004582004080 10 11) (.L 19 0xd30001534001030300940000854300920000964001960000f60300b3c000b28000b44001b2830076c0012443003480007080003080004080 12 13)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c120p : ckA 9 65 2 4 7 true 33 0x543164311430643054301530532054206420052184218431043085291531053143201420842005300422042004311431432153211521042384306421542175256521 (.X 38 0x53800052800051000054400055c00124430074800065c30071800207c001078001c74001c68001a6c001064001a6400196000030800070800055c001630001530000c50000c4c00074800054400103c000538000c34000c2c0005280009200002200007180005100003000002000001003 8 9 6 (.L 17 0xc50000c2c000c34001e50301078000f2c30103c001b34301a6c001064001a64001960000e603005380005280009283009200 20 12) (.L 20 0x510000538001d10201c74001838201960001c68001a64001a6c000d6c200c34001530001630001f5420207c0003582003080020200002200009200 4 5)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c121m : ckA 10 129 2 5 8 false 39 0x63195310531952175316531752165214631163146216321153145215321063095300530962806200523952005220520753065307520652016304620162063204530153045201520532086247620 (.X 49 0x109400108c00105400103c00105c00104c000a5c300a1c00084c30081c00091c00092c00042c00129800109400129000108c001e84002284001c7c00207c00197c001e6c001d6c001c6c001a6000196000105c00125800105400125000104c00124400003000103c000e3400063400002c00092c000c2c00042c000a1c00091c00081c0006080005080004080003080001003 2 5 7 (.L 24 0x109400108c00229420228400208c20207c001e84001c7c001e6c001c6c001d6c002674201298001258001244000e58200e34000c44200c2c00063400042c0006080004080005080 37 16) (.L 24 0x1298001290001244001d98301d6c001a90301a60000c44200c2c001c6c00196000042c001c7c00197c00040800207c00030800238030108c000f0c20103c0010540005543005080 38 18)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c121p : ckA 10 129 2 5 8 true 36 0x63105319629062195217521652116314621162163211531452153210630953005300523952005220520753065307520652046301630462063204530153045201520532086257621 (.X 46 0x128800125000124400128c001280001c8c301c64001a80301a64001b64001b7400177400128c00128800108400128000107c000078000074001b74001e74001774001c64001b64001a6400185800175800105400125000104c00124400103c000a34000e3400063400082c000c2c00042c000a1c00091c00081c0006080005080004080003080001003 2 4 13 (.L 26 0x107c00105400104c001e7c201e7400095430091c00054c300508001774000a1c000608001758000a34000634001858000e34002260201288001438301250001244000c44200c2c00042c0004080 31 16) (.L 20 0x1250001244000e50200e34000c44200c2c000a3400082c000a1c00081c00091c00152420105400104c00103c00054c30050800033c3003080004080 20 18)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c122m : ckA 11 273 2 6 9 false 45 0x731a6310631a621573186317631572186215621762147311731472173211631462163210730a6300630a72807200623a62006220620863056307630572086205620762017304720172073204630163046201620632097248720 (.X 50 0x13ac0013a4001360001348001368001358000a68300a1c00085830081c00091c000e24300e2c000c2c0015b00013ac0015a80013a4002898002798002588002488002388002178002078001f78001d6c001c6c00136800156400136000155c00135800155000003400134800113c00103c00002c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 2 5 7 (.L 28 0x13ac0013a40027ac2027980024a42024880028980025880021a0202178001f94201f78002078002c802015b000156400155000116420113c000d50200d2c00103c000c2c0006402006080004302004080005080 43 19) (.L 27 0x15b00015a80015500020b0302078001da8301d6c000d50200d2c001f78001c6c000c2c00257c3025880023703023880004302004080024880003080029903013a400120c2013480013600005603005080 44 21)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c122p : ckA 11 273 2 6 9 true 42 0x7310631a7290721a621572186215621762117314721172173211631462163210730a63006300623a620062206205730863056307630572086205620762047301730472073204630163046201620632097258721 (.X 47 0x16a00016600016540016a40016980020a4302074001e98301e74001f7400247c3024840022840016a40016a000149c00169800149400008c000084002484002384002284002074001f74001e74001c68001b6800146400166000145c00165400144c00123c00113c00103c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 2 4 13 (.L 30 0x149400146400145c00239420238400096430091c00055c300508002284000a1c000608001b88201b6800122830123c00101830103c001c6800113c0028702016a0001844301660001654000d54200d2c000c2c0004302004080 37 20) (.L 22 0x166000165400116020113c000d54200d2c00123c000e2c000a48200a1c00083820081c00091c00192420146400145c00144c00055c30050800034c3003080004080 24 22)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_10 :
    ckA 7 32 0 2 4 false 18 0x420162016211020221013201310043042100420032004211310132110203620053086300 (.X 29 0xd0c00031400030800080820081c00091c000938001038000f3800091c000c44000c34000b38000938001038000f3800000c000d0c000c14000314000a20000b1c000a1c00091c00081c0006100005100003080001002 4 6 13 (.L 10 0xd0c000314000c34000c14000c44001044301038000f3800063c2006100 3 13) (.L 5 0xd0c000314000d100005100006100 3 13)) = true ∧
    ckA 7 32 0 2 4 true 18 0x620162102100421062002101420143050202321031000203320131013200420053096301 (.X 30 0x93c00091c001124000b44200b14000c1400063000064000063400061000051000112400063000064000093c000b28000f0c000838000634000900000c14000b14000a1400091c00081c00031c0006100005100003080001002 2 3 13 (.L 10 0x93c00091c000f2000081c0008380010383006400006340002342003080 15 9) (.L 5 0x93c00091c000f0c00031c0003080 15 9)) = true ∧
    ckA 8 64 0 3 5 false 27 0x731173015311431153014301241124014101230131017310030373005310431054045300430024004100030223102300310064087400 (.X 44 0xe48000e40000e3c000e3400093420092000032000040800030800056800056400050800051800071800072000032000056800056400145c00185c001354001654001154000e48001448001348000e40001140000e3c000e00000e34000a24000c2c00042c000a200007200009200003200005180007180005080004080003080001002 11 12 16 (.L 13 0xe48000e4000134800114000135400115400165400195830056400050800040800042c000c2c0 18 14) (.L 14 0x56800056400186820185c00166420165400145c001354001448001348000e48000e3c000c3c200c2c0 26 5)) = true ∧
    ckA 8 64 0 3 5 true 24 0x730154055301430124014101230131017310030373005310431053004300241024004100030223102300310064097401 (.X 40 0x51800050800055c00155c201550001150001140000e40000e3c000e34000e4800134800135000115000050000055c001654001650001350001550001150000e48001348000e40001140000e3c000e3400082c000c2c00042c000724000a240003240005180008180007180005080004080003080001002 2 3 7 (.L 14 0x51800050800081800040800082c00042c000c2c000f30300e3c000e34000a34200a240003240003080 6 5) (.L 13 0xe3c000e34000c3c200c2c000a34200a2400082c0007240008180007180005180005080003080 15 14)) = true ∧
    ckA 9 132 0 4 6 false 33 0x251125016400650424013500250051008401241024004100641035013401510141018400841035110403540034000402841154103410541164115401640175088500 (.X 46 0x1130001030000e30000f30001e3c200b78000b28001754001628201654000960000954000920000964001a64001b68300b6c000b28002044001f44000b78000b74001e74001070000b6c000964001a6400096000095400175400165400075000130c00120c001130001030000f30000e30000534000c00000b280009200007180005100003080001002 2 3 18 (.L 9 0x1130001030001f4400107000137c30130c00127030120c0003080 12 17) (.L 17 0xe30001130001438200750002044000718000d803005340017182017540005100009540008103009200009600002602003080 12 14)) = true ∧
    ckA 9 132 0 4 6 true 30 0x240124102500640165053500251034008410410184000403341035105400640024003501541064105101250154013401410051008401040275098501 (.X 42 0x508000408000308001a0c200768000718001d18201474001548001448001348001224000920000c2030073000071800147400057000076800046c000764001a6400183c00045c000f5800154800144800134800122400112c00102c000f38000534000730000b280009200007180005080004080000080003080001002 10 11 18 (.L 14 0x40800050800046c00053400186c30183c001634300f58000f38001338301348001548000a54200b280 2 4) (.L 9 0x50800040800057000045c00117030112c00105c30102c000b280 2 5)) = true ∧
    ckA 8 64 1 3 5 false 27 0x732173115321531104214321421103214311321173200313731003125320432054145310042004104210032003104310321064187410 (.X 39 0xd14000d10000d68000d64000d20000818000d1c000718000318000308000f58000d68000f4c000d64001854001748001650001550001250001344001244000d20000f40000d14000f00000d1c000f38000a24000d10000c2c000a0c00090c0008180007180003180005080004080003080001002 2 5 3 (.L 19 0xd68000d64001868201854001764201748001550001250001650000f58000f40000f38000c40200c2c00093820090c000b080003080005080 26 13) (.L 17 0xf58000f4c000f3800165000134400093820090c00125000124400030800174800040800195c300d64000d10000d140005080 22 15)) = true ∧
    ckA 8 64 1 3 5 true 24 0x731154155311042104114211032143113211732003137310031253205310042043204210032003104310321064197411 (.X 36 0xd44000d38000d30000d50001448000d4c00134800104800103c000d50000d44000b00000d4c000b5c00165400164000154000144800134800104800113c00103c000b20000d38000b14000d30000b10000a1c00090c0008180007180003180005080004080003080001002 3 9 16 (.L 9 0xb20000b14000b1000081800050800040800031800030800090c0 8 11) (.L 18 0xb5c000b20000b1400155c20154000081800050800103c00071800070800113c000a1c000d44000e28300d38000d3000093020090c0 23 11)) = true ∧
    ckA 9 128 1 4 6 false 33 0x42164203510651464108420052084210420521005108411052164115410341084100413041204105211351154204210342064213521542142115411341175188510 (.X 44 0xe54000e34001938001838000e58001758001244001a38001a5c001e5c00048000203c000a7c000960001e48001d48001d70001270000f6c001a38001938001838001758000e58000e54000c18000c50000f5000034c000944001244000f40000f00000934000e34000c2c00032c000a200009200007140006140004080003080001002 21 14 26 (.L 20 0x1838000e34000960000934000944001244001270001070300f40000f5000203c000c50000480000c2c00040800032c00030800034c00154c300e540 14 24) (.L 20 0xf50000f40000f6c000c50001c40201270001f6c200a7c000c18001244000a2000061400094400092000071400096000191c301938001838000e540 20 15)) = true ∧
    ckA 9 128 1 4 6 true 30 0x351042115210341004210511052184105211341135113420642035205420541064104210041384206411541165150420052004108411041275198511 (.X 39 0x162c000b2800192c00182c00172c00063000056c000c48001560001b74001d38001970001470001b4000155c000c68000e6800192c00182c00172c00162c00154c00142000092000132000123c00113c00103c000e34000c10000b2800091c00081c0006080005080000080004080003080001002 13 14 19 (.L 21 0x30800060800050800090c20092000063000056c001420000c48001b4000147000123c00103c00197000113c00192c000a44300b2800162c000d58200e340 2 3) (.L 11 0x50800060800040800056c000630000c10001b74000c68001d38000e68000e340 2 5)) = true ∧
    ckA 10 264 1 5 7 false 39 0x952195114621752165214611751145116511362106213611621105213511521195200513951005127520452065207614461075104510651006203610061062103520052035100510521086189610 (.X 48 0x139800139400131400130c001328001320000a1c00081c00091c000e24300e2c000c2c001570001398001564001394002488002388002178002078001f78001d68001c68001b6800195c00185c001328001558001314001500001320001550000f3400130c001240001140000f2c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 2 5 4 (.L 27 0x1398001394002398202388002094202078002488002178001d90201d68001b84201b68001c68001570001558001550001258201240000d50200d2c001140000c2c0006442006080004302004080005080 38 19) (.L 23 0x1570001564001550001c6800195c000d50200d2c001b6800185c000c2c00216c302178001f60301f7800043020040800207800030800258030139400130c0013140005080 28 21)) = true ∧
    ckA 10 264 1 5 7 true 36 0x951176154611751145116511062136110611621105213511521195200513951005124620752045206520461075104510651036200620361062103520052035100510521086199611 (.X 45 0x156400155800155000157400156c001d68001b68001c68002170302178001f7800157400156400130000156c00138c002280002278002178002078001f78001d68001c68001b6800195c00185c00132400155800131400155000130c00123c00113c00103c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 2 4 10 (.L 27 0x138c00132400131400208c20207800091c000508001f78000a1c00060800187c20185c00122830123c00101830103c00195c00113c001564001644301558001550000d50200d2c000c2c0004302004080 35 19) (.L 19 0x155800155000115820113c000d50200d2c00123c000e2c000a48200a1c00083820081c00091c00132400131400130c0005080003080004080 22 21)) = true ∧
    ckA 9 129 2 4 6 false 30 0x153015201431532065245420642005308431043005208421153105311420842004220420042304314320143043216421542164315321543175288520 (.X 38 0x1534001434000d48000d30001634000d4c001d58301d68001c4c301c68001a60001d68001c6800076c000960001960001a6000195c00185c001634001534001434000d4c000d48000344000b4000093c000b38000b00000d30000b280009200007140003140006140004080003080001002 2 4 18 (.L 21 0xb28000b40000b38001b2830076c00114030034400173820185c00071400031400096000061400093c001218300d48000c3c200d300015340004542004080 10 11) (.L 19 0xd30001434000f3030093c00085030092000096000185c000e5c300b38000b28000b40001b2830076c0011403003440007080003080004080 12 13)) = true ∧
    ckA 9 129 2 4 6 true 33 0x543164311430643054301530532054206420052184218431043015310531432014208420053004220420043114314321532115210423843064215421652575298521 (.X 38 0x63c00062c00061400064800065c00134830084c00075c30081c00207c001178001c74001c68001a6c001164001a6400196000040c00080c00065c001634001534000d50000d0000084c00064800114000063c000d38000d3000062c000a2400032400081c0006140004080003080001002 9 10 7 (.L 17 0xd50000d30000d38001e50301178001030301140001b38301a6c001164001a64001960000f6030063c00062c000a2c300a240 20 13) (.L 20 0x61400063c001d14201c7400183c201960001c68001a64001a6c000e6c200d38001534001634001f5420207c00045820040c002024000324000a240 5 6)) = true ∧
    ckA 10 257 2 5 7 false 39 0x163175311620752146216531632146311530053195209530753045306530652145216320163006319531062006300530052095210522532115317520452046207624652005235320152086289620 (.X 45 0x1230000f30000e30000d3000103000144030155000113000268000219400244430245400178c00208800178800217c00207c00190c00080c00037800151c001d10001c10001b10001a60001960000b5800175800155000044c001230001130001030000f30000e30000d30000918000b280009140008140007140006140004000003080001002 12 15 1 (.L 22 0x1c1000044c001d1000097020091400264c302680000a74300b28000814002088000b5800080c00178800175800030800178c000e08200e30000d8c300d30000f300 4 28) (.L 26 0xd3000123000233420178c00254820219400178800217c00208800207c00268000139820044c001b10001c10001a6c201a6000097020091400196000081400190c00080c000378000f78200f300 12 13)) = true ∧
    ckA 10 257 2 5 7 true 36 0x63105310621952176257521652116314621162163211531452153210630953005300523952005220520753065307520652046301630462063204530153045201520532086299621 (.X 46 0x128800125000124400128c001284001c8c301c64001a84301a64001b64001b7400177400128c001288001000001284001080001f78001f74001b74001e74001774001c64001b64001a6400185800175800105400125000104c00124400103c000a34000e3400063400082c000c2c00042c000a1c00091c00081c0006080005080004080003080001002 2 4 13 (.L 26 0x108000105400104c001e80201e7400095430091c00054c300508001774000a1c000608001758000a34000634001858000e34002260201288001438301250001244000c44200c2c00042c0004080 32 16) (.L 20 0x1250001244000e50200e34000c44200c2c000a3400082c000a1c00081c00091c00152420105400104c00103c00054c30050800033c3003080004080 20 18)) = true ∧
    ckA 11 529 2 6 8 false 45 0x731a6310631a621573186317631572186215621762147311731472173211631462163210730a630063007200623a62006220620863056307630872457208620562076201730472017207320463016304620162063209728a720 (.X 50 0x14ac0014a400146000144c00146800145c000a68300a1c00085c30081c00091c000e24300e2c000c2c0016b00014ac0016a80014a4002898002798002588002488002388002178002078001f78001d6c001c6c00146800166400146000160000145c001654000f3400144c001240001140000f2c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 2 5 7 (.L 28 0x14ac0014a40027ac2027980024a42024880028980025880021a0202178001f94201f78002078002c802016b0001664001654001264201240000d54200d2c001140000c2c0006442006080004302004080005080 43 20) (.L 27 0x16b00016a80016540020b0302078001da8301d6c000d54200d2c001f78001c6c000c2c00257c3025880023703023880004302004080024880003080029903014a400130c20144c0014600005603005080 44 22)) = true ∧
    ckA 11 529 2 6 8 true 42 0x73106310721a6218725572186215621762117314721172173211631462163210730a63006300623a62006220620573086305630763057208620562076204730173047207320463016304620162063209729a721 (.X 47 0x16a00016600016540016a400169c0020a4302074001e9c301e74001f7400247c3024840022840016a40016a000140000169c00149800258c002584002484002384002284002074001f74001e74001c68001b6800146400166000145c00165400144c00123c00113c00103c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 2 4 13 (.L 30 0x149800146400145c00239820238400096430091c00055c300508002284000a1c000608001b88201b6800122830123c00101830103c001c6800113c0028702016a0001844301660001654000d54200d2c000c2c0004302004080 38 20) (.L 22 0x166000165400116020113c000d54200d2c00123c000e2c000a48200a1c00083820081c00091c00192420146400145c00144c00055c30050800034c3003080004080 24 22)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c200m : ckA 7 32 0 2 4 false 18 0x420162016211020221013201310043042100420032004211310132110203620053086300 (.X 29 0xd0c00031400030800080820081c00091c000938001038000f3800091c000c44000c34000b38000938001038000f3800000c000d0c000c14000314000a20000b1c000a1c00091c00081c0006100005100003080001002 4 6 13 (.L 10 0xd0c000314000c34000c14000c44001044301038000f3800063c2006100 3 13) (.L 5 0xd0c000314000d100005100006100 3 13)) = true := g_10.1
lemma c_c200p : ckA 7 32 0 2 4 true 18 0x620162102100421062002101420143050202321031000203320131013200420053096301 (.X 30 0x93c00091c001124000b44200b14000c1400063000064000063400061000051000112400063000064000093c000b28000f0c000838000634000900000c14000b14000a1400091c00081c00031c0006100005100003080001002 2 3 13 (.L 10 0x93c00091c000f2000081c0008380010383006400006340002342003080 15 9) (.L 5 0x93c00091c000f0c00031c0003080 15 9)) = true := g_10.2.1
lemma c_c201m : ckA 8 64 0 3 5 false 27 0x731173015311431153014301241124014101230131017310030373005310431054045300430024004100030223102300310064087400 (.X 44 0xe48000e40000e3c000e3400093420092000032000040800030800056800056400050800051800071800072000032000056800056400145c00185c001354001654001154000e48001448001348000e40001140000e3c000e00000e34000a24000c2c00042c000a200007200009200003200005180007180005080004080003080001002 11 12 16 (.L 13 0xe48000e4000134800114000135400115400165400195830056400050800040800042c000c2c0 18 14) (.L 14 0x56800056400186820185c00166420165400145c001354001448001348000e48000e3c000c3c200c2c0 26 5)) = true := g_10.2.2.1
lemma c_c201p : ckA 8 64 0 3 5 true 24 0x730154055301430124014101230131017310030373005310431053004300241024004100030223102300310064097401 (.X 40 0x51800050800055c00155c201550001150001140000e40000e3c000e34000e4800134800135000115000050000055c001654001650001350001550001150000e48001348000e40001140000e3c000e3400082c000c2c00042c000724000a240003240005180008180007180005080004080003080001002 2 3 7 (.L 14 0x51800050800081800040800082c00042c000c2c000f30300e3c000e34000a34200a240003240003080 6 5) (.L 13 0xe3c000e34000c3c200c2c000a34200a2400082c0007240008180007180005180005080003080 15 14)) = true := g_10.2.2.2.1
lemma c_c202m : ckA 9 132 0 4 6 false 33 0x251125016400650424013500250051008401241024004100641035013401510141018400841035110403540034000402841154103410541164115401640175088500 (.X 46 0x1130001030000e30000f30001e3c200b78000b28001754001628201654000960000954000920000964001a64001b68300b6c000b28002044001f44000b78000b74001e74001070000b6c000964001a6400096000095400175400165400075000130c00120c001130001030000f30000e30000534000c00000b280009200007180005100003080001002 2 3 18 (.L 9 0x1130001030001f4400107000137c30130c00127030120c0003080 12 17) (.L 17 0xe30001130001438200750002044000718000d803005340017182017540005100009540008103009200009600002602003080 12 14)) = true := g_10.2.2.2.2.1
lemma c_c202p : ckA 9 132 0 4 6 true 30 0x240124102500640165053500251034008410410184000403341035105400640024003501541064105101250154013401410051008401040275098501 (.X 42 0x508000408000308001a0c200768000718001d18201474001548001448001348001224000920000c2030073000071800147400057000076800046c000764001a6400183c00045c000f5800154800144800134800122400112c00102c000f38000534000730000b280009200007180005080004080000080003080001002 10 11 18 (.L 14 0x40800050800046c00053400186c30183c001634300f58000f38001338301348001548000a54200b280 2 4) (.L 9 0x50800040800057000045c00117030112c00105c30102c000b280 2 5)) = true := g_10.2.2.2.2.2.1
lemma c_c210m : ckA 8 64 1 3 5 false 27 0x732173115321531104214321421103214311321173200313731003125320432054145310042004104210032003104310321064187410 (.X 39 0xd14000d10000d68000d64000d20000818000d1c000718000318000308000f58000d68000f4c000d64001854001748001650001550001250001344001244000d20000f40000d14000f00000d1c000f38000a24000d10000c2c000a0c00090c0008180007180003180005080004080003080001002 2 5 3 (.L 19 0xd68000d64001868201854001764201748001550001250001650000f58000f40000f38000c40200c2c00093820090c000b080003080005080 26 13) (.L 17 0xf58000f4c000f3800165000134400093820090c00125000124400030800174800040800195c300d64000d10000d140005080 22 15)) = true := g_10.2.2.2.2.2.2.1
lemma c_c210p : ckA 8 64 1 3 5 true 24 0x731154155311042104114211032143113211732003137310031253205310042043204210032003104310321064197411 (.X 36 0xd44000d38000d30000d50001448000d4c00134800104800103c000d50000d44000b00000d4c000b5c00165400164000154000144800134800104800113c00103c000b20000d38000b14000d30000b10000a1c00090c0008180007180003180005080004080003080001002 3 9 16 (.L 9 0xb20000b14000b1000081800050800040800031800030800090c0 8 11) (.L 18 0xb5c000b20000b1400155c20154000081800050800103c00071800070800113c000a1c000d44000e28300d38000d3000093020090c0 23 11)) = true := g_10.2.2.2.2.2.2.2.1
lemma c_c211m : ckA 9 128 1 4 6 false 33 0x42164203510651464108420052084210420521005108411052164115410341084100413041204105211351154204210342064213521542142115411341175188510 (.X 44 0xe54000e34001938001838000e58001758001244001a38001a5c001e5c00048000203c000a7c000960001e48001d48001d70001270000f6c001a38001938001838001758000e58000e54000c18000c50000f5000034c000944001244000f40000f00000934000e34000c2c00032c000a200009200007140006140004080003080001002 21 14 26 (.L 20 0x1838000e34000960000934000944001244001270001070300f40000f5000203c000c50000480000c2c00040800032c00030800034c00154c300e540 14 24) (.L 20 0xf50000f40000f6c000c50001c40201270001f6c200a7c000c18001244000a2000061400094400092000071400096000191c301938001838000e540 20 15)) = true := g_10.2.2.2.2.2.2.2.2.1
lemma c_c211p : ckA 9 128 1 4 6 true 30 0x351042115210341004210511052184105211341135113420642035205420541064104210041384206411541165150420052004108411041275198511 (.X 39 0x162c000b2800192c00182c00172c00063000056c000c48001560001b74001d38001970001470001b4000155c000c68000e6800192c00182c00172c00162c00154c00142000092000132000123c00113c00103c000e34000c10000b2800091c00081c0006080005080000080004080003080001002 13 14 19 (.L 21 0x30800060800050800090c20092000063000056c001420000c48001b4000147000123c00103c00197000113c00192c000a44300b2800162c000d58200e340 2 3) (.L 11 0x50800060800040800056c000630000c10001b74000c68001d38000e68000e340 2 5)) = true := g_10.2.2.2.2.2.2.2.2.2.1
lemma c_c212m : ckA 10 264 1 5 7 false 39 0x952195114621752165214611751145116511362106213611621105213511521195200513951005127520452065207614461075104510651006203610061062103520052035100510521086189610 (.X 48 0x139800139400131400130c001328001320000a1c00081c00091c000e24300e2c000c2c001570001398001564001394002488002388002178002078001f78001d68001c68001b6800195c00185c001328001558001314001500001320001550000f3400130c001240001140000f2c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 2 5 4 (.L 27 0x1398001394002398202388002094202078002488002178001d90201d68001b84201b68001c68001570001558001550001258201240000d50200d2c001140000c2c0006442006080004302004080005080 38 19) (.L 23 0x1570001564001550001c6800195c000d50200d2c001b6800185c000c2c00216c302178001f60301f7800043020040800207800030800258030139400130c0013140005080 28 21)) = true := g_10.2.2.2.2.2.2.2.2.2.2.1
lemma c_c212p : ckA 10 264 1 5 7 true 36 0x951176154611751145116511062136110611621105213511521195200513951005124620752045206520461075104510651036200620361062103520052035100510521086199611 (.X 45 0x156400155800155000157400156c001d68001b68001c68002170302178001f7800157400156400130000156c00138c002280002278002178002078001f78001d68001c68001b6800195c00185c00132400155800131400155000130c00123c00113c00103c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 2 4 10 (.L 27 0x138c00132400131400208c20207800091c000508001f78000a1c00060800187c20185c00122830123c00101830103c00195c00113c001564001644301558001550000d50200d2c000c2c0004302004080 35 19) (.L 19 0x155800155000115820113c000d50200d2c00123c000e2c000a48200a1c00083820081c00091c00132400131400130c0005080003080004080 22 21)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c220m : ckA 9 129 2 4 6 false 30 0x153015201431532065245420642005308431043005208421153105311420842004220420042304314320143043216421542164315321543175288520 (.X 38 0x1534001434000d48000d30001634000d4c001d58301d68001c4c301c68001a60001d68001c6800076c000960001960001a6000195c00185c001634001534001434000d4c000d48000344000b4000093c000b38000b00000d30000b280009200007140003140006140004080003080001002 2 4 18 (.L 21 0xb28000b40000b38001b2830076c00114030034400173820185c00071400031400096000061400093c001218300d48000c3c200d300015340004542004080 10 11) (.L 19 0xd30001434000f3030093c00085030092000096000185c000e5c300b38000b28000b40001b2830076c0011403003440007080003080004080 12 13)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c220p : ckA 9 129 2 4 6 true 33 0x543164311430643054301530532054206420052184218431043015310531432014208420053004220420043114314321532115210423843064215421652575298521 (.X 38 0x63c00062c00061400064800065c00134830084c00075c30081c00207c001178001c74001c68001a6c001164001a6400196000040c00080c00065c001634001534000d50000d0000084c00064800114000063c000d38000d3000062c000a2400032400081c0006140004080003080001002 9 10 7 (.L 17 0xd50000d30000d38001e50301178001030301140001b38301a6c001164001a64001960000f6030063c00062c000a2c300a240 20 13) (.L 20 0x61400063c001d14201c7400183c201960001c68001a64001a6c000e6c200d38001534001634001f5420207c00045820040c002024000324000a240 5 6)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c221m : ckA 10 257 2 5 7 false 39 0x163175311620752146216531632146311530053195209530753045306530652145216320163006319531062006300530052095210522532115317520452046207624652005235320152086289620 (.X 45 0x1230000f30000e30000d3000103000144030155000113000268000219400244430245400178c00208800178800217c00207c00190c00080c00037800151c001d10001c10001b10001a60001960000b5800175800155000044c001230001130001030000f30000e30000d30000918000b280009140008140007140006140004000003080001002 12 15 1 (.L 22 0x1c1000044c001d1000097020091400264c302680000a74300b28000814002088000b5800080c00178800175800030800178c000e08200e30000d8c300d30000f300 4 28) (.L 26 0xd3000123000233420178c00254820219400178800217c00208800207c00268000139820044c001b10001c10001a6c201a6000097020091400196000081400190c00080c000378000f78200f300 12 13)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c221p : ckA 10 257 2 5 7 true 36 0x63105310621952176257521652116314621162163211531452153210630953005300523952005220520753065307520652046301630462063204530153045201520532086299621 (.X 46 0x128800125000124400128c001284001c8c301c64001a84301a64001b64001b7400177400128c001288001000001284001080001f78001f74001b74001e74001774001c64001b64001a6400185800175800105400125000104c00124400103c000a34000e3400063400082c000c2c00042c000a1c00091c00081c0006080005080004080003080001002 2 4 13 (.L 26 0x108000105400104c001e80201e7400095430091c00054c300508001774000a1c000608001758000a34000634001858000e34002260201288001438301250001244000c44200c2c00042c0004080 32 16) (.L 20 0x1250001244000e50200e34000c44200c2c000a3400082c000a1c00081c00091c00152420105400104c00103c00054c30050800033c3003080004080 20 18)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c222m : ckA 11 529 2 6 8 false 45 0x731a6310631a621573186317631572186215621762147311731472173211631462163210730a630063007200623a62006220620863056307630872457208620562076201730472017207320463016304620162063209728a720 (.X 50 0x14ac0014a400146000144c00146800145c000a68300a1c00085c30081c00091c000e24300e2c000c2c0016b00014ac0016a80014a4002898002798002588002488002388002178002078001f78001d6c001c6c00146800166400146000160000145c001654000f3400144c001240001140000f2c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 2 5 7 (.L 28 0x14ac0014a40027ac2027980024a42024880028980025880021a0202178001f94201f78002078002c802016b0001664001654001264201240000d54200d2c001140000c2c0006442006080004302004080005080 43 20) (.L 27 0x16b00016a80016540020b0302078001da8301d6c000d54200d2c001f78001c6c000c2c00257c3025880023703023880004302004080024880003080029903014a400130c20144c0014600005603005080 44 22)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c222p : ckA 11 529 2 6 8 true 42 0x73106310721a6218725572186215621762117314721172173211631462163210730a63006300623a62006220620573086305630763057208620562076204730173047207320463016304620162063209729a721 (.X 47 0x16a00016600016540016a400169c0020a4302074001e9c301e74001f7400247c3024840022840016a40016a000140000169c00149800258c002584002484002384002284002074001f74001e74001c68001b6800146400166000145c00165400144c00123c00113c00103c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 2 4 13 (.L 30 0x149800146400145c00239820238400096430091c00055c300508002284000a1c000608001b88201b6800122830123c00101830103c001c6800113c0028702016a0001844301660001654000d54200d2c000c2c0004302004080 38 20) (.L 22 0x166000165400116020113c000d54200d2c00123c000e2c000a48200a1c00083820081c00091c00192420146400145c00144c00055c30050800034c3003080004080 24 22)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_11 :
    ckA 8 80 0 2 5 false 19 0x3100210072110202720132004200321142113201420131017200210102036308730053044300 (.X 29 0x710000510000610000c18200d30000d44000f44000f40000f38000f48001234000b1c00091c000f44000d44000f40000f38000d00000d30000030000b280009140009200007100006100005100004080003082001003 8 9 13 (.L 5 0x71000051000091c0009140009200 4 7) (.L 10 0x710000510000b1c000b14000b28001028300f40000f380008382009200 4 7)) = true ∧
    ckA 8 80 0 2 5 true 19 0x4210210032103100020272013200420072007210020321013101420132016309730153054301 (.X 28 0xe44000e3c000e34000534200510000710000a20000920001240000238000c44000e44000c3c00103c000e3c000e34000c2c000720000620000a200009200000140007100006100000100005100003082001003 11 12 12 (.L 10 0xe44000e3c00104400103c001240000948300920000a20000b28200c2c0 17 14) (.L 5 0xe44000e3c000c44000c3c000c2c0 17 14)) = true ∧
    ckA 9 160 0 3 6 false 28 0x8311830153114311530143012411240141012301310183100303830053104310530043002400410003022310230031007408840064045400 (.X 45 0xf4c000f44000f40000f38000b38200b2800052800061000051000076c00076800071000072000092000092800052800076c000768001560001960001458001758001258000f4c00154c00144c000f44001244000f40000f08000f3800002c000d30000630000028000928000b280005280007200009200007100006100005100003082001003 12 13 16 (.L 13 0xf4c000f4400144c001244001458001258001758001a5c300768000710000610000630000d300 19 15) (.L 14 0x76c00076800196c20196000176820175800156000145800154c00144c000f4c000f40000d40200d300 27 7)) = true ∧
    ckA 9 160 0 3 6 true 25 0x8301530143012401410123013101831003038300531043105300430024102400410003022310230031007409840164055401 (.X 41 0x72000071000076000176020175800135800134800104800104400103c00105000155000155800135800070800076000005c00005800155800175800135800105000155000104800134800104400103c000a34000e3400063400092c000c2c00052c000720000a200009200007100006100005100003082001003 4 5 7 (.L 14 0x720000710000a20000610000a34000634000e3400113830104400103c000c3c200c2c00052c0005100 8 7) (.L 13 0x104400103c000e44200e34000c3c200c2c000a3400092c000a200009200007200007100005100 17 16)) = true ∧
    ckA 10 324 0 4 7 false 36 0x941194018401740135116411541135016401340154012511250151012401410194100403940064103410541035006400340054002500510004022410240041008508950075046500 (.X 48 0x125800125000124c001244000c44200c28000b2800061000052c20051000078c000788000710000720000920000d24300d28000b2800078c000788002180001f74001e74001c64001b64001a6400125800185800175800125000155000124c001208001244000030001038000f38000028000d28000c28000b280007200009200007100006100005100003082001003 32 33 25 (.L 17 0x125800124c00185800104c201038001f60301f74000f38001e7400063c20061000237830078c0007100007880021882021800 22 18) (.L 11 0x1258001250001758001550001c5c301c64001a54301a64001b6400206c3021800 22 18)) = true ∧
    ckA 10 324 0 4 7 true 31 0x9401350164013401540125015101240141019410040394003510641034105410350064003400540025102500510004022410240041008509950175056501 (.X 43 0x720000710000778001c78201c68001b6800176c20175800145800145400144c001460001960001d64301d68001b68000708000778000070000068001d68001c68001b6800146000196000145800175800145400144c00123c00113c00103c000e2c000d2c000c2c000720000a200009200007100006100005100003082001003 4 5 7 (.L 17 0x720000710000a2000061000122830123c00101830103c00113c00154430145400144c000d4c200d2c000c2c0005302005100 8 7) (.L 15 0x145400144c00115420113c000d4c200d2c00123c000e2c000a48200a200009382009200007200007100005100 21 20)) = true ∧
    ckA 9 160 1 3 6 false 25 0x8311032083103210031004100321321153118321031242100420031343110421532142114321431053106414541074188410 (.X 36 0xe3c001738000e60000e50000e4c000d4c000e30000d30001738000e6000175400162c00122c000d14001514000214000b00000e50001550000e4c000d4c001244000a44000a40000e3c000e30000d30000b24000a1c00091c0008180007180002100005100003083001002 6 8 16 (.L 18 0x122c000b2400162c00124400091c000458200510000a44000a1c001514000a40001550001840300e60000e50000e3c00083c2008180 11 18) (.L 15 0x1738000e5000175400155000151400051000161030162c00122c000b2400124400091c0011180007180008180 14 23)) = true ∧
    ckA 9 160 1 3 6 true 25 0x8311531104210411421103214311321183200313831003125320531004204320421003200310431032107419841164155411 (.X 37 0xf4c000f40000f38000f58001650000f54001550001250001244000f58000f4c000d08000f54000d6000005c000048001748001650001550001250001344001244000d28000f40000d1c000f38000d18000c24000b14000a200009200005200007100006100005100003082001003 5 11 16 (.L 9 0xd28000d1c000d18000a20000710000610000520000510000b140 10 13) (.L 18 0xd60000d28000d1c001760201748000a20000710001244000920000910001344000c24000f4c001030300f40000f38000b38200b140 24 13)) = true ∧
    ckA 10 320 1 4 7 false 34 0x5210351004213410941064215421041394206420342054205410641042106411052005109411042004105411421134113511352105215211041294218518951075146510 (.X 45 0xf14000e14000d14000510001014002140001578001114000c24001184002084001f2c00214000205400005400135c001338001f68000268000768001378001578001a7400086c001c6c001a64001858001758000050001550001334000c48001114001014000f14000e14000d14000c28000b280009180008180007180005100003082001003 18 12 19 (.L 18 0xe14000d14001338001334001378001578001550001d50301a74000768001f68000718001f2c000918000b28000c24000c28000c480 5 14) (.L 22 0x1a64001a7400076800186420185800147420155000071800175800157800081800135c00137800086c001338001c6c000e14000470300510000f1400123c200c480 25 26)) = true ∧
    ckA 10 320 1 4 7 true 31 0x9411641154110521351105115211042134114211942004139410041264205420641054103520052035105210342004203410041042108519951175156511 (.X 45 0x135c00135000134800136c001364001b60001960001a60001a7000167000136c00135c001108001364001178000074000070001a70001d70001670001b60001a6000196000175400165400112c00135000111c001348001114000c3c00103c00083c000a34000e34000634000c24000b24000a240008100007100006100005100003082001003 4 6 10 (.L 23 0x117800112c00111c001d78201d70000b24000710001670000c24000810001654000c3c00083c00175400103c00135c001440301350001348000e48200e340006340006100 30 17) (.L 17 0x135000134800105020103c000e48200e34000c3c000a34000c24000a24000b2400112c00111c0011140007100005100006100 20 19)) = true ∧
    ckA 11 648 1 5 8 false 40 0xa510621036104621461035107510351105215211352045207520652065104510521045114611751165116521752106213611362162110513a520a511a52106200610052005100512861476109618a610 (.X 49 0xa10000910000610000510000810000710000898000798002694002394302364001960002730000c40000898000798001718002694002448000264002364000c00000c7c001788000284001984002078001f78001774001c68001b6800196000171400164c00154c00144c001244001034000f34000e34000c2c000a100009100008100007100006100005100003083001002 19 20 22 (.L 25 0xc40002730000c2c00103400219c201984001b2c201b68000e34001960001c68002438302448002260201788001d70201774001244001718000944300910000610000a1000142820144c0 16 12) (.L 21 0x610000510001718001714001788001888301960001984002784302730000c7c000c40001f78001034002078000f3400168030164c00153c30154c00144c0 4 6)) = true ∧
    ckA 11 648 1 5 8 true 37 0xa51146117511451165110621361106116211052135115211a5200513a5100512462075204520652046107510451065103620062036106210352005203510051052109619a61186157611 (.X 46 0x176c00176000175800177c001774001f70001d70001e7000237830238000218000177c00176c001508001774001590000088000080002380002280002180001f70001e70001d70001b64001a6400152c00176000151c001758001514001444001344001244001034000f34000e34000c24000b24000a240008100007100006100005100003082001003 4 6 10 (.L 27 0x159000152c00151c002290202280000b24000710002180000c24000810001a84201a64001430301444001220301244001b6400134400176c00184c301760001758000f58200f34000e340006382006100 36 21) (.L 19 0x1760001758001360201344000f58200f34001444001034000c50200c24000a40200a24000b2400152c00151c0015140007100005100006100 24 23)) = true ∧
    ckA 10 321 2 4 7 false 31 0x1520153115305320143004310531432014200423942054206420642105300520942104300420532164315431143154214321042294318528952075246520 (.X 36 0xe14000d14000c14000510001014000f14001e3c301e6c000b74001c40301b7000174c001b4c00004c001768001954000254001854001758001550000b1c000048001348000744001014000f14000e14000d14000c14000b24000a240008180007180005100003082001003 9 10 19 (.L 21 0x1854001954001550001d60300b74000864300818001250201348000b1c00071800174c000744001758000e44300e14000c58200c14000510000a10200a240 21 24) (.L 19 0xd14000c14001a3430176800163030175800174c001348001448301550001854001954001d60300b74000864300818000b24000918000a240 5 13)) = true ∧
    ckA 10 321 2 4 7 true 31 0x1430153115305420642053211521643053205430942104300531052143201420942005300422042004311431432164215421042394308529952175256521 (.X 36 0x538000528000510001114001844301960001214001078001d48301d6400167000106c00166c001b6800071800191800196000175400165400143000133000023000121400111400103c000538000c34000c2c0005280009200006200007000006000005100003082001003 8 9 6 (.L 17 0x1330000c2c000c34001e4c301078000f2c30103c001c3430167000106c00166c001b68000e683005380005280009283009200 12 19) (.X 7 0x1330000c340014300007502007180006200009200 28 22 7 (.L 14 0x538000510001a38201b6800171020175400106c001054001078001378201330000c34001c343016700 14 5) (.L 9 0x538000510001a38201b6800171020175400166c0016540016700 14 5))) = true ∧
    ckA 11 641 2 5 8 false 40 0xa520063105311620462015207520652175216320163015304530753065305320652045204631462116316321653175314521153153210523a530a521a53106300620053005200522862476209628a620 (.X 50 0xa1000091000061000051000071000081000241c301e90001d20301e74001e8c00235c00175800273000186c001544000c98000c94001e90001e8c000f8000148000025c00235c000c0000188800028400178400207c001e74001870001b64001a64001858001758001548001448001348001140000f34000e34000c2c000a100009100008100007100006100005100003083001002 4 10 25 (.L 22 0xc98000c2c002730001398301348001a2c201a6400219c201784001548001b6400175800154400186c001858001140001870000940300910000670200610000a100 38 12) (.L 24 0x510000610002214301888001c18301870001858001758001784002784302730000c94000c98000e94300e34001398301348000f34001448000f8000148000207c000a7c300a100 4 5)) = true ∧
    ckA 11 641 2 5 8 true 37 0x63105310621a5217521652116314621162163211531452153210630a53005300523a5200522052075306530752065204630163046206320453015304520152053209629a62186257621 (.X 47 0x148c00145800144c001490001488001e90301e6c001c88301c6c001d6c001d7c00197c00149000148c00120800148800128400008000007c001d7c00207c00197c001e6c001d6c001c6c001a6000196000125c00145800125400144c001244000c3c00103c00083c000a34000e34000634000c24000b24000a240008100007100006100005100003082001003 4 6 13 (.L 26 0x128400125c00125400208420207c000b5c300b2400075430071000197c000c24000810001960000c3c00083c001a6000103c00236820148c00164030145800144c000e4c200e340006340006100 33 18) (.L 20 0x145800144c00105820103c000e4c200e34000c3c000a34000c24000a24000b2400172c20125c0012540012440007543007100005443005100006100 22 20)) = true ∧
    ckA 12 1297 2 6 9 false 46 0x731b6310631b621573186317631572186215621762147311731472173211631462163210730b630063007200623b620062206208630563076305720862056207620173047201720732046301630462016206320a728b72097248720 (.X 51 0x15b00015a800156400155000156c001560000c6c300c24000a60300a24000b2400102c301034000e340017b40015b00017ac0015a800299c00289c00268c00258c00248c00227c00217c00207c001e70001d7000156c00176800156400170800156000175800003c001550001344001244000034001034000f34000e34000c24000b24000a240008100007100006100005100003082001003 4 7 7 (.L 28 0x15b00015a80028b020289c0025a820258c00299c00268c0022a420227c00209820207c00217c002d842017b4001768001758001368201344000f58200f34001244000e340008482008100006382006100007100 44 21) (.L 27 0x17b40017ac0017580021b430217c001eac301e70000f58200f3400207c001d70000e3400268030268c00247430248c00063820061000258c000510002a943015a80014142015500015640007643007100 45 23)) = true ∧
    ckA 12 1297 2 6 9 true 43 0x73106310721b621572186215621762117314721172173211631462163210730b63006300623b6200622062057308630563076305720862056207620473017304720732046301630462016206320a729b72197258721 (.X 48 0x18a400186800185c0018a80018a00022a830227c0020a030207c00217c00268430268c00248c0018a80018a40016080018a000169c00009400008c00268c00258c00248c00227c00217c00207c001e70001d7000166c00186800166400185c001654001444001344001244001034000f34000e34000c24000b24000a240008100007100006100005100003082001003 4 6 13 (.L 30 0x169c00166c00166400259c20258c000b6c300b2400076430071000248c000c24000810001d90201d70001430301444001220301244001e700013440029782018a4001a4c30186800185c000f5c200f34000e340006382006100 39 22) (.L 22 0x186800185c001368201344000f5c200f34001444001034000c50200c24000a40200a24000b24001b2c20166c0016640016540007643007100005543005100006100 26 24)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c300m : ckA 8 80 0 2 5 false 19 0x3100210072110202720132004200321142113201420131017200210102036308730053044300 (.X 29 0x710000510000610000c18200d30000d44000f44000f40000f38000f48001234000b1c00091c000f44000d44000f40000f38000d00000d30000030000b280009140009200007100006100005100004080003082001003 8 9 13 (.L 5 0x71000051000091c0009140009200 4 7) (.L 10 0x710000510000b1c000b14000b28001028300f40000f380008382009200 4 7)) = true := g_11.1
lemma c_c300p : ckA 8 80 0 2 5 true 19 0x4210210032103100020272013200420072007210020321013101420132016309730153054301 (.X 28 0xe44000e3c000e34000534200510000710000a20000920001240000238000c44000e44000c3c00103c000e3c000e34000c2c000720000620000a200009200000140007100006100000100005100003082001003 11 12 12 (.L 10 0xe44000e3c00104400103c001240000948300920000a20000b28200c2c0 17 14) (.L 5 0xe44000e3c000c44000c3c000c2c0 17 14)) = true := g_11.2.1
lemma c_c301m : ckA 9 160 0 3 6 false 28 0x8311830153114311530143012411240141012301310183100303830053104310530043002400410003022310230031007408840064045400 (.X 45 0xf4c000f44000f40000f38000b38200b2800052800061000051000076c00076800071000072000092000092800052800076c000768001560001960001458001758001258000f4c00154c00144c000f44001244000f40000f08000f3800002c000d30000630000028000928000b280005280007200009200007100006100005100003082001003 12 13 16 (.L 13 0xf4c000f4400144c001244001458001258001758001a5c300768000710000610000630000d300 19 15) (.L 14 0x76c00076800196c20196000176820175800156000145800154c00144c000f4c000f40000d40200d300 27 7)) = true := g_11.2.2.1
lemma c_c301p : ckA 9 160 0 3 6 true 25 0x8301530143012401410123013101831003038300531043105300430024102400410003022310230031007409840164055401 (.X 41 0x72000071000076000176020175800135800134800104800104400103c00105000155000155800135800070800076000005c00005800155800175800135800105000155000104800134800104400103c000a34000e3400063400092c000c2c00052c000720000a200009200007100006100005100003082001003 4 5 7 (.L 14 0x720000710000a20000610000a34000634000e3400113830104400103c000c3c200c2c00052c0005100 8 7) (.L 13 0x104400103c000e44200e34000c3c200c2c000a3400092c000a200009200007200007100005100 17 16)) = true := g_11.2.2.2.1
lemma c_c302m : ckA 10 324 0 4 7 false 36 0x941194018401740135116411541135016401340154012511250151012401410194100403940064103410541035006400340054002500510004022410240041008508950075046500 (.X 48 0x125800125000124c001244000c44200c28000b2800061000052c20051000078c000788000710000720000920000d24300d28000b2800078c000788002180001f74001e74001c64001b64001a6400125800185800175800125000155000124c001208001244000030001038000f38000028000d28000c28000b280007200009200007100006100005100003082001003 32 33 25 (.L 17 0x125800124c00185800104c201038001f60301f74000f38001e7400063c20061000237830078c0007100007880021882021800 22 18) (.L 11 0x1258001250001758001550001c5c301c64001a54301a64001b6400206c3021800 22 18)) = true := g_11.2.2.2.2.1
lemma c_c302p : ckA 10 324 0 4 7 true 31 0x9401350164013401540125015101240141019410040394003510641034105410350064003400540025102500510004022410240041008509950175056501 (.X 43 0x720000710000778001c78201c68001b6800176c20175800145800145400144c001460001960001d64301d68001b68000708000778000070000068001d68001c68001b6800146000196000145800175800145400144c00123c00113c00103c000e2c000d2c000c2c000720000a200009200007100006100005100003082001003 4 5 7 (.L 17 0x720000710000a2000061000122830123c00101830103c00113c00154430145400144c000d4c200d2c000c2c0005302005100 8 7) (.L 15 0x145400144c00115420113c000d4c200d2c00123c000e2c000a48200a200009382009200007200007100005100 21 20)) = true := g_11.2.2.2.2.2.1
lemma c_c310m : ckA 9 160 1 3 6 false 25 0x8311032083103210031004100321321153118321031242100420031343110421532142114321431053106414541074188410 (.X 36 0xe3c001738000e60000e50000e4c000d4c000e30000d30001738000e6000175400162c00122c000d14001514000214000b00000e50001550000e4c000d4c001244000a44000a40000e3c000e30000d30000b24000a1c00091c0008180007180002100005100003083001002 6 8 16 (.L 18 0x122c000b2400162c00124400091c000458200510000a44000a1c001514000a40001550001840300e60000e50000e3c00083c2008180 11 18) (.L 15 0x1738000e5000175400155000151400051000161030162c00122c000b2400124400091c0011180007180008180 14 23)) = true := g_11.2.2.2.2.2.2.1
lemma c_c310p : ckA 9 160 1 3 6 true 25 0x8311531104210411421103214311321183200313831003125320531004204320421003200310431032107419841164155411 (.X 37 0xf4c000f40000f38000f58001650000f54001550001250001244000f58000f4c000d08000f54000d6000005c000048001748001650001550001250001344001244000d28000f40000d1c000f38000d18000c24000b14000a200009200005200007100006100005100003082001003 5 11 16 (.L 9 0xd28000d1c000d18000a20000710000610000520000510000b140 10 13) (.L 18 0xd60000d28000d1c001760201748000a20000710001244000920000910001344000c24000f4c001030300f40000f38000b38200b140 24 13)) = true := g_11.2.2.2.2.2.2.2.1
lemma c_c311m : ckA 10 320 1 4 7 false 34 0x5210351004213410941064215421041394206420342054205410641042106411052005109411042004105411421134113511352105215211041294218518951075146510 (.X 45 0xf14000e14000d14000510001014002140001578001114000c24001184002084001f2c00214000205400005400135c001338001f68000268000768001378001578001a7400086c001c6c001a64001858001758000050001550001334000c48001114001014000f14000e14000d14000c28000b280009180008180007180005100003082001003 18 12 19 (.L 18 0xe14000d14001338001334001378001578001550001d50301a74000768001f68000718001f2c000918000b28000c24000c28000c480 5 14) (.L 22 0x1a64001a7400076800186420185800147420155000071800175800157800081800135c00137800086c001338001c6c000e14000470300510000f1400123c200c480 25 26)) = true := g_11.2.2.2.2.2.2.2.2.1
lemma c_c311p : ckA 10 320 1 4 7 true 31 0x9411641154110521351105115211042134114211942004139410041264205420641054103520052035105210342004203410041042108519951175156511 (.X 45 0x135c00135000134800136c001364001b60001960001a60001a7000167000136c00135c001108001364001178000074000070001a70001d70001670001b60001a6000196000175400165400112c00135000111c001348001114000c3c00103c00083c000a34000e34000634000c24000b24000a240008100007100006100005100003082001003 4 6 10 (.L 23 0x117800112c00111c001d78201d70000b24000710001670000c24000810001654000c3c00083c00175400103c00135c001440301350001348000e48200e340006340006100 30 17) (.L 17 0x135000134800105020103c000e48200e34000c3c000a34000c24000a24000b2400112c00111c0011140007100005100006100 20 19)) = true := g_11.2.2.2.2.2.2.2.2.2.1
lemma c_c312m : ckA 11 648 1 5 8 false 40 0xa510621036104621461035107510351105215211352045207520652065104510521045114611751165116521752106213611362162110513a520a511a52106200610052005100512861476109618a610 (.X 49 0xa10000910000610000510000810000710000898000798002694002394302364001960002730000c40000898000798001718002694002448000264002364000c00000c7c001788000284001984002078001f78001774001c68001b6800196000171400164c00154c00144c001244001034000f34000e34000c2c000a100009100008100007100006100005100003083001002 19 20 22 (.L 25 0xc40002730000c2c00103400219c201984001b2c201b68000e34001960001c68002438302448002260201788001d70201774001244001718000944300910000610000a1000142820144c0 16 12) (.L 21 0x610000510001718001714001788001888301960001984002784302730000c7c000c40001f78001034002078000f3400168030164c00153c30154c00144c0 4 6)) = true := g_11.2.2.2.2.2.2.2.2.2.2.1
lemma c_c312p : ckA 11 648 1 5 8 true 37 0xa51146117511451165110621361106116211052135115211a5200513a5100512462075204520652046107510451065103620062036106210352005203510051052109619a61186157611 (.X 46 0x176c00176000175800177c001774001f70001d70001e7000237830238000218000177c00176c001508001774001590000088000080002380002280002180001f70001e70001d70001b64001a6400152c00176000151c001758001514001444001344001244001034000f34000e34000c24000b24000a240008100007100006100005100003082001003 4 6 10 (.L 27 0x159000152c00151c002290202280000b24000710002180000c24000810001a84201a64001430301444001220301244001b6400134400176c00184c301760001758000f58200f34000e340006382006100 36 21) (.L 19 0x1760001758001360201344000f58200f34001444001034000c50200c24000a40200a24000b2400152c00151c0015140007100005100006100 24 23)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c320m : ckA 10 321 2 4 7 false 31 0x1520153115305320143004310531432014200423942054206420642105300520942104300420532164315431143154214321042294318528952075246520 (.X 36 0xe14000d14000c14000510001014000f14001e3c301e6c000b74001c40301b7000174c001b4c00004c001768001954000254001854001758001550000b1c000048001348000744001014000f14000e14000d14000c14000b24000a240008180007180005100003082001003 9 10 19 (.L 21 0x1854001954001550001d60300b74000864300818001250201348000b1c00071800174c000744001758000e44300e14000c58200c14000510000a10200a240 21 24) (.L 19 0xd14000c14001a3430176800163030175800174c001348001448301550001854001954001d60300b74000864300818000b24000918000a240 5 13)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c320p : ckA 10 321 2 4 7 true 31 0x1430153115305420642053211521643053205430942104300531052143201420942005300422042004311431432164215421042394308529952175256521 (.X 36 0x538000528000510001114001844301960001214001078001d48301d6400167000106c00166c001b6800071800191800196000175400165400143000133000023000121400111400103c000538000c34000c2c0005280009200006200007000006000005100003082001003 8 9 6 (.L 17 0x1330000c2c000c34001e4c301078000f2c30103c001c3430167000106c00166c001b68000e683005380005280009283009200 12 19) (.X 7 0x1330000c340014300007502007180006200009200 28 22 7 (.L 14 0x538000510001a38201b6800171020175400106c001054001078001378201330000c34001c343016700 14 5) (.L 9 0x538000510001a38201b6800171020175400166c0016540016700 14 5))) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c321m : ckA 11 641 2 5 8 false 40 0xa520063105311620462015207520652175216320163015304530753065305320652045204631462116316321653175314521153153210523a530a521a53106300620053005200522862476209628a620 (.X 50 0xa1000091000061000051000071000081000241c301e90001d20301e74001e8c00235c00175800273000186c001544000c98000c94001e90001e8c000f8000148000025c00235c000c0000188800028400178400207c001e74001870001b64001a64001858001758001548001448001348001140000f34000e34000c2c000a100009100008100007100006100005100003083001002 4 10 25 (.L 22 0xc98000c2c002730001398301348001a2c201a6400219c201784001548001b6400175800154400186c001858001140001870000940300910000670200610000a100 38 12) (.L 24 0x510000610002214301888001c18301870001858001758001784002784302730000c94000c98000e94300e34001398301348000f34001448000f8000148000207c000a7c300a100 4 5)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c321p : ckA 11 641 2 5 8 true 37 0x63105310621a5217521652116314621162163211531452153210630a53005300523a5200522052075306530752065204630163046206320453015304520152053209629a62186257621 (.X 47 0x148c00145800144c001490001488001e90301e6c001c88301c6c001d6c001d7c00197c00149000148c00120800148800128400008000007c001d7c00207c00197c001e6c001d6c001c6c001a6000196000125c00145800125400144c001244000c3c00103c00083c000a34000e34000634000c24000b24000a240008100007100006100005100003082001003 4 6 13 (.L 26 0x128400125c00125400208420207c000b5c300b2400075430071000197c000c24000810001960000c3c00083c001a6000103c00236820148c00164030145800144c000e4c200e340006340006100 33 18) (.L 20 0x145800144c00105820103c000e4c200e34000c3c000a34000c24000a24000b2400172c20125c0012540012440007543007100005443005100006100 22 20)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c322m : ckA 12 1297 2 6 9 false 46 0x731b6310631b621573186317631572186215621762147311731472173211631462163210730b630063007200623b620062206208630563076305720862056207620173047201720732046301630462016206320a728b72097248720 (.X 51 0x15b00015a800156400155000156c001560000c6c300c24000a60300a24000b2400102c301034000e340017b40015b00017ac0015a800299c00289c00268c00258c00248c00227c00217c00207c001e70001d7000156c00176800156400170800156000175800003c001550001344001244000034001034000f34000e34000c24000b24000a240008100007100006100005100003082001003 4 7 7 (.L 28 0x15b00015a80028b020289c0025a820258c00299c00268c0022a420227c00209820207c00217c002d842017b4001768001758001368201344000f58200f34001244000e340008482008100006382006100007100 44 21) (.L 27 0x17b40017ac0017580021b430217c001eac301e70000f58200f3400207c001d70000e3400268030268c00247430248c00063820061000258c000510002a943015a80014142015500015640007643007100 45 23)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c322p : ckA 12 1297 2 6 9 true 43 0x73106310721b621572186215621762117314721172173211631462163210730b63006300623b6200622062057308630563076305720862056207620473017304720732046301630462016206320a729b72197258721 (.X 48 0x18a400186800185c0018a80018a00022a830227c0020a030207c00217c00268430268c00248c0018a80018a40016080018a000169c00009400008c00268c00258c00248c00227c00217c00207c001e70001d7000166c00186800166400185c001654001444001344001244001034000f34000e34000c24000b24000a240008100007100006100005100003082001003 4 6 13 (.L 30 0x169c00166c00166400259c20258c000b6c300b2400076430071000248c000c24000810001d90201d70001430301444001220301244001e700013440029782018a4001a4c30186800185c000f5c200f34000e340006382006100 39 22) (.L 22 0x186800185c001368201344000f5c200f34001444001034000c50200c24000a40200a24000b24001b2c20166c0016640016540007643007100005543005100006100 26 24)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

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

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1.sol
