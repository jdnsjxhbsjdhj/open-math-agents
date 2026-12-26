import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
import Mathlib

/-!
# Families that jump over a gap have no break, second family

The proof is uniform in `n`.  It is a port of the sibling proof; only classes with two cells in `i, i+1, j, j+1`
need a point (`wn`), and the bad classes `Bx` with the sign true can be empty (`nx`).  The certificates are new.
1. Only the points with two cells in `i, i+1, j, j+1` and a third cell among these, `k, k+1`, and the first and the
   last cell of each gap are used.  The ranges between these cells are contracted to one slot (`Lay`, `ps`).
2. A direction `d x y` is read as the order of `x` and `y` at each tick (`Zo`): the order is transitive, it flips once in a
   half turn, and it flips only in a slot where one word is constant true and the other is constant false.
3. This leaves 108 layouts and two signs.  For each of them a short propagation certificate (`Tr`, at most 180 steps, one
   split of an order bit) gives a contradiction.  The chain rule for late changes is one of the propagation rules.
   The kernel checks the certificates (`ck`, `ck_ok`).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2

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
          · rw [h0, h1, h2, h4, kA.2, kB.1, kC.1]; exact hp
          · intro _; rw [h4, kC.1]; exact ep
        · refine ⟨q, mm_std Y t1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_ (isl q) (by omega) ?_⟩
          · rw [h0, h1, h2, h4, kA.2, kB.1, kC.2]; exact hq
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
      exact ⟨Or.inr (Or.inl kA.2), Or.inr (Or.inr (Or.inl kB.1)), fun h => by have h := h.2; rw [kA.2, kB.1] at h; omega⟩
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
    ckA 6 0 2 4 0 false 18 0x53105211531152154215321053004340422052004231530152054301438542053204320 (.X 25 0x744000740000710000708000400000200000100000744000740000934000f30000e30000d3000092c0009280009200007100007080006040005040004040002040003000002000001000 1 2 13 (.L 12 0x93400092c000d3000062c300604000f3000040400113c2007440007100007080002040 13 9) (.L 15 0x744000740000f44300f30000e40300e30000d3000093400092c00092000062c3006040005203005040002040 17 7)) = true ∧
    ckA 6 0 2 4 0 true 17 0x5310435543115311439542153214321053004220520042315301520543054205320 (.X 24 0x72000071800073800072c000e24000b24000a2400054000053c00073800072c000d28000b28000c24000b24000a240007200007180005080005040004000003000002000001000 0 1 13 (.L 12 0x72c000720000b28000420300400000d280002000010342005400005080005040001000 11 7) (.L 7 0x7200007180004203004000003183003000001000 8 7)) = true ∧
    ckA 7 0 2 4 0 false 24 0x53105216521642115311521542153210530043404220520042365306430652064201530152054301438542053204320 (.X 40 0xb20000b5c000b58000b28000a10000b24000910000808000b1c000708000400000200000100000b5c000d54000b58000d50001544001444001340001240001140000b28000d3c000b24000d38000b20000d30000b1c000a100009100008080007080006040005040004040002040003000002000001000 1 2 13 (.L 17 0xd54000d50000d3c00154400144400063c300604001140000404001340000a1000174c200b5c000b28000b200008080002040 21 13) (.L 16 0xb5c000b5800135c301340001258301240001140001444000d50000d3c000d3000063c3006040005303005040002040 23 11)) = true ∧
    ckA 7 0 2 4 0 true 23 0x5310435643154316521642115311439542153214321053004220520042365306520642015301520543054205320 (.X 36 0xa48000a2c000a24000a5000144c001238000a44001138001330000e30000d30000858000a50000854000a48000a4400144c001238001138001034000e34000f30000e30000d3000081c000a2c000818000a240008140007080006040005040004000003000002000001000 0 1 13 (.L 17 0xa48000a2c00123800042c300400000e3400020000103400070800164020085800081c0008180008140006040005040001000 18 10) (.L 7 0xa2c000a2400042c3004000003243003000001000 11 10)) = true ∧
    ckA 8 64 2 4 0 false 30 0x53175210521742165216421153115215421532175300530743004347520042205200423742065306430652064201530152054301438542053204320 (.X 42 0xc74000c6c000c4c000c3c000c44000c2c000a1000094420091000080800072c200708000400000200000100000c74000e70000c6c000e68001954001854001750001650001550000c4c000e48000c44000e40000c3c000e34000c2c000a100009100008080007080006040005040004040002040003000002000001000 1 2 13 (.L 21 0xe70000e68000e48001970201954001868201854000648300604001550000404001750000a10001d5c200c74001328300c4c000c3c00083c2008080002040 28 14) (.L 17 0xc74000c6c00177430175000166c301650001550001854001a60300e68000e48000e340006483006040005343005040002040 29 12)) = true ∧
    ckA 8 64 2 4 0 true 29 0x5317431043575217421643154316521642115311439542153214321753005307520042205200423742065306520642015301520543054205320 (.X 38 0xb64000b34000b28000b6c000b6000176c20175800154400146020144400163c00113c00103c000970000b6c000968000b64000b6000175800154400144400134000114000123c00113c00103c000938000b34000930000b280009200007080006040005040004000003000002000001000 0 1 13 (.L 21 0xb64000b34001564201544000434300400001140000200001340000708001c4c200970000e1c3009380009300009200006302006040005202005040001000 25 11) (.L 7 0xb34000b280004343004000003283003000001000 13 11)) = true ∧
    ckA 7 0 2 5 0 false 23 0x6310621652116314621162163210630053405220620653005236520463016304620162063204530153845205320 (.X 31 0x604000a58000a54000a24000124000100000a58000a54000d50001250001340001240001140000d3c00080c000d38000d30000604000a2c00082c00032c000a240006240001240008100007100006100005100003000002000001000 4 6 12 (.L 15 0xd50000d3c00125000073c30071000124000081000134000082c00164c200a58000a2c000a240006240006100 20 13) (.L 16 0xa58000a54001358301340001154301140001240001250000d50000d3c000d3000073c3007100005303005100006100 22 10)) = true ∧
    ckA 7 0 2 5 0 true 22 0x631053565316521163146216321453115394521532106300522062065300523652046301630462016206320 (.X 29 0x928000920001030000948000c48000c2c00065400065000103000094c000e4c000948001048000c4800113c00103c000e2c000d2c000c2c00092800092000061c00041c0006140002140004000003000002000001000 0 2 13 (.L 15 0x94800092800104800032830030000103c00040000113c00041c00154420065400061c0006140002140002000 18 9) (.L 7 0x9280009200003283003000001203001000002000 10 9)) = true ∧
    ckA 8 0 2 5 0 false 29 0x6310621762175216521163146211621632106300534052206200523763075306530762075206520463016304620162063204530153845205320 (.X 44 0xf70000f6c000f38000f2c000f28000b24000a24000604000124000100000f70001168000f6c001164001a60001660001960001750001650001550000f3800114c000f3400080c001148000f2c001140000f28000604000e30000830000d30000330000b24000624000a240001240008100007100006100005100003000002000001000 4 6 13 (.L 20 0x116800116400114c001a6000196000074c300710001660000810001650000830001750000e30001c5c200f70000f38000f2c000b240006240006100 26 17) (.L 17 0xf70000f6c00177030175000156c30155000165000166000196000116400114c00114000074c3007100005403005100006100 28 15)) = true ∧
    ckA 8 0 2 5 0 true 28 0x631053575316531762175216521163146216321453115394521532106300522062005237630653076207520652046301630462016206320 (.X 40 0xc5c000c34000c2c000c5800175400165400133c000f54000f38000a6c000c64000a68000c5c000c5800133c001960001160001754001354001654000f54001448001348001138001038000f38000a24000c34000a1c000c2c000a180009200004200007140002140006140004000003000002000001000 0 2 13 (.L 20 0xc5c000c34001754000334300300001354000400001348000420001448000920001b50200a6c000a24000a1c000a180007140006140002140002000 23 12) (.L 7 0xc34000c2c00033430030000012c3001000002000 13 12)) = true ∧
    ckA 9 128 2 5 0 false 35 0x6318621062185217621752165211631462116216321863006300534862005220620052385207630853075306530762075206520463016304620162063204530153845205320 (.X 46 0x118800118000115c001150001140000b24000a40200a2400060400012400010000118800138400118000137c001e70001a70001d70001b60001a6000196000115c00135800113800080c001354001150001348001140000604000f30000830000d38200d30000330000b24000624000a240001240008100007100006100005100003000002000001000 4 6 13 (.L 24 0x138400137c001358001e84201e70001d7c201d70000758300710001a70000810001a60000830001b60000f3000226c20118800173c30115c001150000b50200b240006240006100 33 19) (.L 18 0x1188001180001b88301b60001980301960001a60001a70001d70001f7430137c0013580013480007583007100005483005100006100 34 17)) = true ∧
    ckA 9 128 2 5 0 true 34 0x631053586218521853175316531762175216521163146216321453115394521532186300630862005220620052385207630653076207520652046301630462016206320 (.X 42 0xd7c000d3c000d30000d78001a60001978201960001648001260001244000b84000d74000b80000d7c000d78001648001c74201c6c00146c001a60001660001960001260001754001654001444001344001244000b40000d3c000b38000d30000b280009200004200007140002140006140004000003000002000001000 0 2 13 (.L 24 0xd7c000d3c001a7c201a6000033c30030000166000040000165400042000175400092000215c200b84001024300b40000b38000b280007382007140006282006140002140002000 31 13) (.L 7 0xd3c000d3000033c3003000001303001000002000 15 13)) = true ∧
    ckA 8 16 2 6 0 false 28 0x731072157217621173147211721732107300634062207205730763006235720562076204730173047201720732056304630163846206320 (.X 33 0xc2c000d6c000d68000d28000b2800012c200100000d6c000d6800116000196000175000165000155000114c000f10001148001140000c2c000d38000f38000438000d28000c28000b280009140008140007140006140003102003000002000001000 5 7 13 (.L 18 0x116000114c00196000084c300814001664201650000914001750000f24300f38001b5c200d6c000d38000d28000c280007302007140 24 17) (.L 17 0xd6c000d6800176c30175000156830155000165000195830196000116000114c00114000084c3008140006403006140007140 27 13)) = true ∧
    ckA 8 16 2 6 0 true 27 0x73106357631572156217621173147217321563146311639462163210730062207205730763006235720762047301730472017207320 (.X 31 0xb30000b28001758000b54001654000e58200e34000768000764001758000b60001160000b54001754001654001448001348001044201034000f34000e34000b30000b280007200009200007140006140004000003000002000001000 0 2 13 (.L 18 0xb54000b3000175400033030030000135c201348000400001448000910300920001a502007680007200007140006140002182002000 21 11) (.L 7 0xb30000b280003303003000001283001000002000 12 11)) = true ∧
    ckA 9 16 2 6 0 false 34 0x731072187215721862176211731472117217321073006340622072006238730573086307630872057208620562076204730173047201720732056304630163846206320 (.X 46 0x1384001380001348001338001330000e28000c28000d2c000b2800012c20010000138400157c001380001574001f70001e70001d70001b60001a6000196000134800155c001340001110001558001338001550001330000d2c00123c00113c00103c00043c000e28000d28000c28000b280009140008140007140006140003102003000002000001000 5 7 13 (.L 23 0x157c00157400155c001f70001d7000085c300814001e70000914001a78201a6000112430113c001b6000123c00216c201384001348001338000e28000d280007342007140 31 21) (.L 18 0x1384001380001b84301b60001980301960001a60001e68301e70001d7000157400155c00155000085c3008140006503006140007140 33 19)) = true ∧
    ckA 9 16 2 6 0 true 33 0x73106358631763187215721862156217621173147217321563146311639462163210730062207200623873057307630872057208620762047301730472017207320 (.X 42 0xe70000e3c000e34000e68001c60001a60001b64001960001164201140000c80000e78000c7c000e70000e68001b64001e74001474001c60001b60001a60001960001754001654001350201340001240001140000c2c000e3c000c20000e34000c18000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 23 0xe70000e3c001c6000033c300300001b6000040000166c201654000a10300a24001754000b2400205c200c80000c2c000c20000c1800081400061400071400021c2002000 28 14) (.L 7 0xe3c000e3400033c3003000001343001000002000 15 14)) = true ∧
    ckA 10 272 2 6 0 false 40 0x731972107219621872157218621762117314721172173219730073006349720062207200623962087305730963086307630872057208620562076204730173047201720732056304630163846206320 (.X 48 0x159c00159400156c001560001550000e28000c50200c28000d2c000b2800012c20010000159c001798001594001790002380002280002180001f70001e70001d7000156c001768001544001210001764001560001758001550000d2c00133c00123c00104420103c00043c000e28000d28000c28000b280009140008140007140006140003102003000002000001000 5 7 13 (.L 27 0x1798001790001768002398202380002190202180000868300814002280000914001e88201e7000122430123c001f7000133c00277c20159c001b4c30156c001560000e60200e28000d280007342007140 38 23) (.L 19 0x159c001594001f9c301f70001d94301d70001e700022783022800021800024843017900017680017580008683008140006583006140007140 39 21)) = true ∧
    ckA 10 272 2 6 0 true 39 0x73106359721962196318631763187215721862156217621173147217321563146311639462163219730073097200622072006239620873057307630872057208620762047301730472017207320 (.X 44 0xf90000f44000f38000f8c001f6c001d8c201d6c001e70001c6c00147020144c000d98000f88000d94000f90000f8c001e70002188202180001780001f6c001e6c001d6c001c6c001a6000196000165c20164c00154c00144c000d48000f44000d40000f38000d30000b24000a240008140007140006140004000003000002000001000 0 2 12 (.L 27 0xf90000f44001f90201f6c000344300300001e6c000400001978201960000a10300a24001a60000b24002668200d9800122c300d48000d40000d3000084020081400063020061400071400021c2002000 36 15) (.L 7 0xf44000f380003443003000001383001000002000 17 15)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a000m : ckA 6 0 2 4 0 false 18 0x53105211531152154215321053004340422052004231530152054301438542053204320 (.X 25 0x744000740000710000708000400000200000100000744000740000934000f30000e30000d3000092c0009280009200007100007080006040005040004040002040003000002000001000 1 2 13 (.L 12 0x93400092c000d3000062c300604000f3000040400113c2007440007100007080002040 13 9) (.L 15 0x744000740000f44300f30000e40300e30000d3000093400092c00092000062c3006040005203005040002040 17 7)) = true := g_0.1
lemma c_a000p : ckA 6 0 2 4 0 true 17 0x5310435543115311439542153214321053004220520042315301520543054205320 (.X 24 0x72000071800073800072c000e24000b24000a2400054000053c00073800072c000d28000b28000c24000b24000a240007200007180005080005040004000003000002000001000 0 1 13 (.L 12 0x72c000720000b28000420300400000d280002000010342005400005080005040001000 11 7) (.L 7 0x7200007180004203004000003183003000001000 8 7)) = true := g_0.2.1
lemma c_a001m : ckA 7 0 2 4 0 false 24 0x53105216521642115311521542153210530043404220520042365306430652064201530152054301438542053204320 (.X 40 0xb20000b5c000b58000b28000a10000b24000910000808000b1c000708000400000200000100000b5c000d54000b58000d50001544001444001340001240001140000b28000d3c000b24000d38000b20000d30000b1c000a100009100008080007080006040005040004040002040003000002000001000 1 2 13 (.L 17 0xd54000d50000d3c00154400144400063c300604001140000404001340000a1000174c200b5c000b28000b200008080002040 21 13) (.L 16 0xb5c000b5800135c301340001258301240001140001444000d50000d3c000d3000063c3006040005303005040002040 23 11)) = true := g_0.2.2.1
lemma c_a001p : ckA 7 0 2 4 0 true 23 0x5310435643154316521642115311439542153214321053004220520042365306520642015301520543054205320 (.X 36 0xa48000a2c000a24000a5000144c001238000a44001138001330000e30000d30000858000a50000854000a48000a4400144c001238001138001034000e34000f30000e30000d3000081c000a2c000818000a240008140007080006040005040004000003000002000001000 0 1 13 (.L 17 0xa48000a2c00123800042c300400000e3400020000103400070800164020085800081c0008180008140006040005040001000 18 10) (.L 7 0xa2c000a2400042c3004000003243003000001000 11 10)) = true := g_0.2.2.2.1
lemma c_a002m : ckA 8 64 2 4 0 false 30 0x53175210521742165216421153115215421532175300530743004347520042205200423742065306430652064201530152054301438542053204320 (.X 42 0xc74000c6c000c4c000c3c000c44000c2c000a1000094420091000080800072c200708000400000200000100000c74000e70000c6c000e68001954001854001750001650001550000c4c000e48000c44000e40000c3c000e34000c2c000a100009100008080007080006040005040004040002040003000002000001000 1 2 13 (.L 21 0xe70000e68000e48001970201954001868201854000648300604001550000404001750000a10001d5c200c74001328300c4c000c3c00083c2008080002040 28 14) (.L 17 0xc74000c6c00177430175000166c301650001550001854001a60300e68000e48000e340006483006040005343005040002040 29 12)) = true := g_0.2.2.2.2.1
lemma c_a002p : ckA 8 64 2 4 0 true 29 0x5317431043575217421643154316521642115311439542153214321753005307520042205200423742065306520642015301520543054205320 (.X 38 0xb64000b34000b28000b6c000b6000176c20175800154400146020144400163c00113c00103c000970000b6c000968000b64000b6000175800154400144400134000114000123c00113c00103c000938000b34000930000b280009200007080006040005040004000003000002000001000 0 1 13 (.L 21 0xb64000b34001564201544000434300400001140000200001340000708001c4c200970000e1c3009380009300009200006302006040005202005040001000 25 11) (.L 7 0xb34000b280004343004000003283003000001000 13 11)) = true := g_0.2.2.2.2.2.1
lemma c_a010m : ckA 7 0 2 5 0 false 23 0x6310621652116314621162163210630053405220620653005236520463016304620162063204530153845205320 (.X 31 0x604000a58000a54000a24000124000100000a58000a54000d50001250001340001240001140000d3c00080c000d38000d30000604000a2c00082c00032c000a240006240001240008100007100006100005100003000002000001000 4 6 12 (.L 15 0xd50000d3c00125000073c30071000124000081000134000082c00164c200a58000a2c000a240006240006100 20 13) (.L 16 0xa58000a54001358301340001154301140001240001250000d50000d3c000d3000073c3007100005303005100006100 22 10)) = true := g_0.2.2.2.2.2.2.1
lemma c_a010p : ckA 7 0 2 5 0 true 22 0x631053565316521163146216321453115394521532106300522062065300523652046301630462016206320 (.X 29 0x928000920001030000948000c48000c2c00065400065000103000094c000e4c000948001048000c4800113c00103c000e2c000d2c000c2c00092800092000061c00041c0006140002140004000003000002000001000 0 2 13 (.L 15 0x94800092800104800032830030000103c00040000113c00041c00154420065400061c0006140002140002000 18 9) (.L 7 0x9280009200003283003000001203001000002000 10 9)) = true := g_0.2.2.2.2.2.2.2.1
lemma c_a011m : ckA 8 0 2 5 0 false 29 0x6310621762175216521163146211621632106300534052206200523763075306530762075206520463016304620162063204530153845205320 (.X 44 0xf70000f6c000f38000f2c000f28000b24000a24000604000124000100000f70001168000f6c001164001a60001660001960001750001650001550000f3800114c000f3400080c001148000f2c001140000f28000604000e30000830000d30000330000b24000624000a240001240008100007100006100005100003000002000001000 4 6 13 (.L 20 0x116800116400114c001a6000196000074c300710001660000810001650000830001750000e30001c5c200f70000f38000f2c000b240006240006100 26 17) (.L 17 0xf70000f6c00177030175000156c30155000165000166000196000116400114c00114000074c3007100005403005100006100 28 15)) = true := g_0.2.2.2.2.2.2.2.2.1
lemma c_a011p : ckA 8 0 2 5 0 true 28 0x631053575316531762175216521163146216321453115394521532106300522062005237630653076207520652046301630462016206320 (.X 40 0xc5c000c34000c2c000c5800175400165400133c000f54000f38000a6c000c64000a68000c5c000c5800133c001960001160001754001354001654000f54001448001348001138001038000f38000a24000c34000a1c000c2c000a180009200004200007140002140006140004000003000002000001000 0 2 13 (.L 20 0xc5c000c34001754000334300300001354000400001348000420001448000920001b50200a6c000a24000a1c000a180007140006140002140002000 23 12) (.L 7 0xc34000c2c00033430030000012c3001000002000 13 12)) = true := g_0.2.2.2.2.2.2.2.2.2.1
lemma c_a012m : ckA 9 128 2 5 0 false 35 0x6318621062185217621752165211631462116216321863006300534862005220620052385207630853075306530762075206520463016304620162063204530153845205320 (.X 46 0x118800118000115c001150001140000b24000a40200a2400060400012400010000118800138400118000137c001e70001a70001d70001b60001a6000196000115c00135800113800080c001354001150001348001140000604000f30000830000d38200d30000330000b24000624000a240001240008100007100006100005100003000002000001000 4 6 13 (.L 24 0x138400137c001358001e84201e70001d7c201d70000758300710001a70000810001a60000830001b60000f3000226c20118800173c30115c001150000b50200b240006240006100 33 19) (.L 18 0x1188001180001b88301b60001980301960001a60001a70001d70001f7430137c0013580013480007583007100005483005100006100 34 17)) = true := g_0.2.2.2.2.2.2.2.2.2.2.1
lemma c_a012p : ckA 9 128 2 5 0 true 34 0x631053586218521853175316531762175216521163146216321453115394521532186300630862005220620052385207630653076207520652046301630462016206320 (.X 42 0xd7c000d3c000d30000d78001a60001978201960001648001260001244000b84000d74000b80000d7c000d78001648001c74201c6c00146c001a60001660001960001260001754001654001444001344001244000b40000d3c000b38000d30000b280009200004200007140002140006140004000003000002000001000 0 2 13 (.L 24 0xd7c000d3c001a7c201a6000033c30030000166000040000165400042000175400092000215c200b84001024300b40000b38000b280007382007140006282006140002140002000 31 13) (.L 7 0xd3c000d3000033c3003000001303001000002000 15 13)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a020m : ckA 8 16 2 6 0 false 28 0x731072157217621173147211721732107300634062207205730763006235720562076204730173047201720732056304630163846206320 (.X 33 0xc2c000d6c000d68000d28000b2800012c200100000d6c000d6800116000196000175000165000155000114c000f10001148001140000c2c000d38000f38000438000d28000c28000b280009140008140007140006140003102003000002000001000 5 7 13 (.L 18 0x116000114c00196000084c300814001664201650000914001750000f24300f38001b5c200d6c000d38000d28000c280007302007140 24 17) (.L 17 0xd6c000d6800176c30175000156830155000165000195830196000116000114c00114000084c3008140006403006140007140 27 13)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a020p : ckA 8 16 2 6 0 true 27 0x73106357631572156217621173147217321563146311639462163210730062207205730763006235720762047301730472017207320 (.X 31 0xb30000b28001758000b54001654000e58200e34000768000764001758000b60001160000b54001754001654001448001348001044201034000f34000e34000b30000b280007200009200007140006140004000003000002000001000 0 2 13 (.L 18 0xb54000b3000175400033030030000135c201348000400001448000910300920001a502007680007200007140006140002182002000 21 11) (.L 7 0xb30000b280003303003000001283001000002000 12 11)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a021m : ckA 9 16 2 6 0 false 34 0x731072187215721862176211731472117217321073006340622072006238730573086307630872057208620562076204730173047201720732056304630163846206320 (.X 46 0x1384001380001348001338001330000e28000c28000d2c000b2800012c20010000138400157c001380001574001f70001e70001d70001b60001a6000196000134800155c001340001110001558001338001550001330000d2c00123c00113c00103c00043c000e28000d28000c28000b280009140008140007140006140003102003000002000001000 5 7 13 (.L 23 0x157c00157400155c001f70001d7000085c300814001e70000914001a78201a6000112430113c001b6000123c00216c201384001348001338000e28000d280007342007140 31 21) (.L 18 0x1384001380001b84301b60001980301960001a60001e68301e70001d7000157400155c00155000085c3008140006503006140007140 33 19)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a021p : ckA 9 16 2 6 0 true 33 0x73106358631763187215721862156217621173147217321563146311639462163210730062207200623873057307630872057208620762047301730472017207320 (.X 42 0xe70000e3c000e34000e68001c60001a60001b64001960001164201140000c80000e78000c7c000e70000e68001b64001e74001474001c60001b60001a60001960001754001654001350201340001240001140000c2c000e3c000c20000e34000c18000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 23 0xe70000e3c001c6000033c300300001b6000040000166c201654000a10300a24001754000b2400205c200c80000c2c000c20000c1800081400061400071400021c2002000 28 14) (.L 7 0xe3c000e3400033c3003000001343001000002000 15 14)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a022m : ckA 10 272 2 6 0 false 40 0x731972107219621872157218621762117314721172173219730073006349720062207200623962087305730963086307630872057208620562076204730173047201720732056304630163846206320 (.X 48 0x159c00159400156c001560001550000e28000c50200c28000d2c000b2800012c20010000159c001798001594001790002380002280002180001f70001e70001d7000156c001768001544001210001764001560001758001550000d2c00133c00123c00104420103c00043c000e28000d28000c28000b280009140008140007140006140003102003000002000001000 5 7 13 (.L 27 0x1798001790001768002398202380002190202180000868300814002280000914001e88201e7000122430123c001f7000133c00277c20159c001b4c30156c001560000e60200e28000d280007342007140 38 23) (.L 19 0x159c001594001f9c301f70001d94301d70001e700022783022800021800024843017900017680017580008683008140006583006140007140 39 21)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a022p : ckA 10 272 2 6 0 true 39 0x73106359721962196318631763187215721862156217621173147217321563146311639462163219730073097200622072006239620873057307630872057208620762047301730472017207320 (.X 44 0xf90000f44000f38000f8c001f6c001d8c201d6c001e70001c6c00147020144c000d98000f88000d94000f90000f8c001e70002188202180001780001f6c001e6c001d6c001c6c001a6000196000165c20164c00154c00144c000d48000f44000d40000f38000d30000b24000a240008140007140006140004000003000002000001000 0 2 12 (.L 27 0xf90000f44001f90201f6c000344300300001e6c000400001978201960000a10300a24001a60000b24002668200d9800122c300d48000d40000d3000084020081400063020061400071400021c2002000 36 15) (.L 7 0xf44000f380003443003000001383001000002000 17 15)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_1 :
    ckA 7 1 3 5 1 false 19 0x641063126412631653164310640053206300533264026306540254865306430543015440540 (.X 26 0x948000944000918000910000608000408000308000948000944000b38001034000f34000e34000b30000b00000b2800091800091000080c00070c00060c00040c0005080004080003080001003 3 4 16 (.L 12 0xb38000b30000e3400083030080c00103400060c00124020094800091800091000040c0 14 11) (.L 15 0x948000944001048301034000f44300f34000e34000b38000b30000b2800083030080c00072830070c00040c0 18 9)) = true ∧
    ckA 7 1 3 5 1 true 18 0x64165412641254965316431543106400532063005332640263065406530643015450541 (.X 25 0x92800092000094000093400102c000d2c000c2c000744000700000940000934000f30000d30000e2c000d2c000c2c00092800092000071000070c0006080005080004080003080001003 2 3 16 (.L 12 0x934000928000d30000628300608000f3000040800113c20074400071000070c0003080 13 9) (.L 7 0x9280009200006283006080005203005080003080 10 9)) = true ∧
    ckA 8 1 3 5 1 false 25 0x641063176317531264126316531643106400532063005337640754076307530264026306540254865306430543015440540 (.X 41 0xd28000d60000d5c000d30000c18000d2c000b18000a10000d24000910000608000408000308000d60000f58000d5c000f54001648001548001444001344001244000d30000f40000d2c000f00000d28000f38000d24000c18000b18000a1000091000080c00070c00060c00040c0005080004080003080001003 3 4 16 (.L 17 0xf58000f54000f4000164800154800084030080c00124400060c001444000c18001850200d60000d30000d28000a1000040c0 22 15) (.L 16 0xd60000d5c00146030144400135c301344001244001548000f54000f40000f3800084030080c00073830070c00040c0 24 13)) = true ∧
    ckA 8 1 3 5 1 true 24 0x64175416541763175312641254965316431543106400532063005337640763075302640263065406530643015450541 (.X 37 0xc50000c34000c2c000c58001654001440000c4c001340001538001038000f38000a5c000c58000a00000c50000c4c00165400144000134000123c00103c001138001038000f38000a24000c34000a20000c2c000a1c00091000080c00070c0006080005080004080003080001003 2 3 16 (.L 17 0xc50000c3400144000063430060800103c00040800123c000910001748200a5c000a24000a20000a1c00080c00070c0003080 20 12) (.L 7 0xc34000c2c00063430060800052c3005080003080 13 12)) = true ∧
    ckA 9 129 3 5 1 false 31 0x641863106318531763175312641263165316431864006408540863005320630053385307640754076307530264026306540254865306430543015440540 (.X 43 0xe78000e70000e50000e44000e48000e34000c18000b48200b18000a10000934200910000608000408000308000e78001074000e7000106c001a58001958001854001754001654000e5000104c000e48001000000e4400103c000e34000c18000b18000a1000091000080c00070c00060c00040c0005080004080003080001003 3 4 16 (.L 21 0x107400106c00104c001a74201a5800196c20195800084c30080c00165400060c001854000c18001e60200e78001430300e50000e44000a44200a1000040c0 29 16) (.L 17 0xe78000e70001878301854001770301754001654001958001b6430106c00104c00103c00084c30080c00073c30070c00040c0 30 14)) = true ∧
    ckA 9 129 3 5 1 true 30 0x64185418631853175416541763175312641254965316431543186400640863005320630053385307640763075302640263065406530643015450541 (.X 39 0xd6c000d3c000d30000d70000d6800197020196000174c00166820164c001844001344001244000b74000d70000b00000d6c000d6800196000174c00164c001548001348001444001344001244000b40000d3c000b38000d30000b2800091000080c00070c0006080005080004080003080001003 2 3 16 (.L 21 0xd6c000d3c00176c20174c00063c300608001348000408001548000910001d54200b74001024300b40000b38000b2800083820080c00072820070c0003080 27 13) (.L 7 0xd3c000d3000063c3006080005303005080003080 15 13)) = true ∧
    ckA 8 1 3 6 1 false 24 0x74107317631274157312731743107400632073076400633763057402740573027307430564026485630643016440640 (.X 32 0x80c000c5c000c58000c2c00032c000308000c5c000c58000f54001354001444001344001244000f40000a14000f00000f3800080c000c34000a34000534000c2c00082c00032c000a180009180008180007180005080004080003080001003 6 8 16 (.L 15 0xf54000f40001354000940300918001344000a18001444000a34001750200c5c000c34000c2c00082c0008180 21 15) (.L 16 0xc5c000c5800145c301444001258301244001344001354000f54000f40000f380009403009180007383007180008180 23 12)) = true ∧
    ckA 8 1 3 6 1 true 23 0x7417641763127415731743156412649563164310740063207307640063376305740274057302730743016450641 (.X 30 0xb30000b28001238000b50000e50000e34000858000800001238000b54001054000b50001250000e50001344001244001034000f34000e34000b30000b2800082400062400081c00041c0006080005080004080003080001003 2 4 16 (.L 15 0xb50000b3000125000053030050800124400060800134400062400164c20085800082400081c00041c0004080 20 11) (.L 7 0xb30000b280005303005080003283003080004080 12 11)) = true ∧
    ckA 9 1 3 6 1 false 30 0x74107318731863176312741573127317431074006320730063387408640764087308630763057402740573027307430564026485630643016440640 (.X 45 0x1174001170001140001134001130000d2c000c2c00080c00032c00030800117400136c001170001368001b64001764001a6400185400175400165400114000135000113c000a1400130000113400134800113000080c001038000a38000f38000538000d2c00082c000c2c00032c000a180009180008180007180005080004080003080001003 6 8 16 (.L 20 0x136c001368001350001b64001a64000950300918001764000a18001754000a38001854001038001d60201174001140001134000d2c00082c0008180 27 19) (.L 17 0x1174001170001874301854001670301654001754001764001a640013680013500013480009503009180007483007180008180 29 17)) = true ∧
    ckA 9 1 3 6 1 true 29 0x7418641764187318631763127415731743156412649563164310740063207300633874076408730863076305740274057302730743016450641 (.X 41 0xe64000e3c000e34000e6000195c00185c00154400115c001140000c70000e6c000c00000e64000e60001544001b6800136800195c00155c00185c00115c001650001550001340001240001140000c2c000e3c000c24000e34000c20000b2800062800091c00041c00081c0006080005080004080003080001003 2 4 16 (.L 20 0xe64000e3c00195c00053c30050800155c000608001550000628001650000b28001c58200c70000c2c000c24000c2000091c00081c00041c0004080 25 14) (.L 7 0xe3c000e3400053c3005080003343003080004080 15 14)) = true ∧
    ckA 10 257 3 6 1 false 36 0x74197310731963187318631763127415731273174319740074097300632073006339630874096408640764087308630763057402740573027307430564026485630643016440640 (.X 47 0x138c001384001360001358001348000d2c000c48200c2c00080c00032c00030800138c001588001384001580001f74001b74001e74001c64001b64001a6400136000155c001340000a1400150000135800155000134800080c001138000a38000f40200f38000538000d2c00082c000c2c00032c000a180009180008180007180005080004080003080001003 6 8 16 (.L 24 0x158800158000155c001f88201f74001e80201e7400095c300918001b74000a18001b64000a38001c6400113800237020138c001844301360001358000d58200d2c00082c0008180 34 21) (.L 18 0x138c001384001c8c301c64001a84301a64001b64001b74001e7400207830158000155c00155000095c3009180007503007180008180 35 19)) = true ∧
    ckA 10 257 3 6 1 true 38 0x7419731073196319641864176418731863176312741573127317431564126495631643197400740973006320730063396308740864076408730863076305740274057302730743016450641 (.X 48 0x109000104800103c001088001e70001d88201d70001a54001570001550000e94001084000e00001090000e8c001088001a5400208420207c00177c001e70001a70001d70001570001b60001a60001960001750001650001550000e4c001048000c2c000e4400061000103c000e34000c28000628000b2800091c00041c00081c0006080005080004080003080001003 10 11 24 (.L 27 0xe94000e44000e34001b94301b6000094420091c00083420081c001a6000041c001a70000408001e70000308002478301090000f0c20103c001048000548300508000308000610000608000628000b280 37 14) (.X 2 0x30b28100b280 36 16 21 (.L 22 0x104800103c00054830050800033c30030800040800041c00081c000d20300e34000e94000e8c001b94301b6000198c301960001a60001a70001e700024783010900 18 16) (.L 17 0xe4c000e44000e34000c4c200c2800094420091c00083420081c00062800041c0006080004080005080012142010480010900 19 14))) = true ∧
    ckA 9 33 3 7 1 false 29 0x8410831683187312841583128318431084007320830684087400733683067308730584028405830283084306740574027485730743017440740 (.X 34 0xe34000f70000f6c000f30000d30000334200308000f70000f6c001364001a64001854001754001654001350001118001300001348000e34000f40001140000640000f30000e30000d30000b1c000a1c00091c00081c0005182005080004080003080001003 7 9 16 (.L 18 0x1364001350001a64000a50300a1c001768201754000b1c00185400112c301140001c60200f70000f40000f30000e3000093820091c0 25 19) (.L 17 0xf70000f6c00187030185400166c301654001754001a5c301a64001364001350001348000a50300a1c00084830081c00091c0 28 15)) = true ∧
    ckA 9 33 3 7 1 true 28 0x841874168316731873128415831843167415741274957317431084007320830684087400733683087305840284058302830843017450741 (.X 32 0xd38000d30001960000d5c00185c00106020103c00096c000900001960000d68001368000d5c00195c00185c00165000155000124c20123c00113c00103c000d38000d30000928000b2800091c00081c0006080005080004080003080001003 2 4 16 (.L 18 0xd5c000d3800195c000538300508001564201550000608001650000b18300b28001b5820096c00092800091c00081c0004202004080 23 13) (.L 7 0xd38000d300005383005080003303003080004080 14 13)) = true ∧
    ckA 10 33 3 7 1 false 35 0x8410831983168319731873128415831283184310840073208300733984068409740874098306830973067308730584028405830283084306740574027485730743017440740 (.X 47 0x1588001584001550001540001538001030000e30000f34000d30000334200308001588001780001584001778002074001f74001e74001c64001b64001a64001550001760001548001318001700001540001758001538000f34001444001344001244000644001030000f30000e30000d30000b1c000a1c00091c00081c0005182005080004080003080001003 7 9 16 (.L 23 0x1780001778001760002074001e74000a60300a1c001f74000b1c001b7c201b6400132c301344001c64001444002270201588001550001540001030000f3000093c20091c0 32 23) (.L 18 0x1588001584001c88301c64001a84301a64001b64001f6c301f74001e74001778001760001758000a60300a1c00085830081c00091c0 34 21)) = true ∧
    ckA 10 33 3 7 1 true 35 0x8419741874198316831973167318731284158318431674157412749573174310840183007320830073398406840874098306830973087305840284058302830843017450741 (.X 45 0x107c00104800103c001074001f6c001d6c001e70001c6c00147020144c000e88001084000e0000107c001074001e70002180001780001f6c001e6c001d6c001c6c001a6000196000165c20164c00154c00144c000e34001048000e2800050c00034400103c000e20000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 17 3 7 (.L 18 0xe34000e28000e20000d2c000a1c00081c000c2c00091c00063020060800042420040800050800121420104800103c00113c3003440 13 14) (.L 27 0x107c001048001f6c000548300508001e6c000608001978201960000c18300c2c001a60000d2c002268200e88000e34000e28000e20000a1c00081c00091c00060800042420040800050c0003080003440 31 16)) = true ∧
    ckA 11 545 3 7 1 false 41 0x841a8310831a73198316831973187312841583128318431a8400840a830073208300733a73098406840a7409740874098306830973067308730584028405830283084306740574027485730743017440740 (.X 49 0x17a0001798001770001768001758001030000e58200e30000f34000d300003342003080017a000199c001798001994002484002384002284002074001f74001e7400177000196c00174c001418001900001768001960001758000f3400154400144400124c201244000644001030000f30000e30000d30000b1c000a1c00091c00081c0005182005080004080003080001003 7 9 16 (.L 27 0x199c00199400196c00249c202484002294202284000a6c300a1c002384000b1c001f8c201f7400142c3014440020740015440028802017a0001c54301770001768001068201030000f3000093c20091c0 39 25) (.L 19 0x17a00017980020a0302074001e98301e74001f7400237c30238400228400258830199400196c001960000a6c300a1c00086030081c00091c0 40 23)) = true ∧
    ckA 11 545 3 7 1 true 40 0x841a831a731a741974187419831683197316731873128415831843167415741274957317431a8400840a830073208300733a73098406840874098306830973087305840284058302830843017450741 (.X 45 0x119800114c001140001194002174001f94201f74002078001e74001678201654000f9c001190000f00001198001194002078002390202388001988002174002074001f74001e74001c68001b68001864201854001754001654000f5000114c000f48001140000f38000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 2 5 9 (.L 16 0xf50000f48000f38000d50200d2c000a48200a1c00083820081c000c2c00091c0006302006080004242004080005080 20 15) (.L 24 0xf9c000f48000f38001c9c301c68000a48200a1c00083820081c001b6800091c00206c30207400042420040800217400030800268430119800100c20114000114c00054c3005080 39 15)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a100m : ckA 7 1 3 5 1 false 19 0x641063126412631653164310640053206300533264026306540254865306430543015440540 (.X 26 0x948000944000918000910000608000408000308000948000944000b38001034000f34000e34000b30000b00000b2800091800091000080c00070c00060c00040c0005080004080003080001003 3 4 16 (.L 12 0xb38000b30000e3400083030080c00103400060c00124020094800091800091000040c0 14 11) (.L 15 0x948000944001048301034000f44300f34000e34000b38000b30000b2800083030080c00072830070c00040c0 18 9)) = true := g_1.1
lemma c_a100p : ckA 7 1 3 5 1 true 18 0x64165412641254965316431543106400532063005332640263065406530643015450541 (.X 25 0x92800092000094000093400102c000d2c000c2c000744000700000940000934000f30000d30000e2c000d2c000c2c00092800092000071000070c0006080005080004080003080001003 2 3 16 (.L 12 0x934000928000d30000628300608000f3000040800113c20074400071000070c0003080 13 9) (.L 7 0x9280009200006283006080005203005080003080 10 9)) = true := g_1.2.1
lemma c_a101m : ckA 8 1 3 5 1 false 25 0x641063176317531264126316531643106400532063005337640754076307530264026306540254865306430543015440540 (.X 41 0xd28000d60000d5c000d30000c18000d2c000b18000a10000d24000910000608000408000308000d60000f58000d5c000f54001648001548001444001344001244000d30000f40000d2c000f00000d28000f38000d24000c18000b18000a1000091000080c00070c00060c00040c0005080004080003080001003 3 4 16 (.L 17 0xf58000f54000f4000164800154800084030080c00124400060c001444000c18001850200d60000d30000d28000a1000040c0 22 15) (.L 16 0xd60000d5c00146030144400135c301344001244001548000f54000f40000f3800084030080c00073830070c00040c0 24 13)) = true := g_1.2.2.1
lemma c_a101p : ckA 8 1 3 5 1 true 24 0x64175416541763175312641254965316431543106400532063005337640763075302640263065406530643015450541 (.X 37 0xc50000c34000c2c000c58001654001440000c4c001340001538001038000f38000a5c000c58000a00000c50000c4c00165400144000134000123c00103c001138001038000f38000a24000c34000a20000c2c000a1c00091000080c00070c0006080005080004080003080001003 2 3 16 (.L 17 0xc50000c3400144000063430060800103c00040800123c000910001748200a5c000a24000a20000a1c00080c00070c0003080 20 12) (.L 7 0xc34000c2c00063430060800052c3005080003080 13 12)) = true := g_1.2.2.2.1
lemma c_a102m : ckA 9 129 3 5 1 false 31 0x641863106318531763175312641263165316431864006408540863005320630053385307640754076307530264026306540254865306430543015440540 (.X 43 0xe78000e70000e50000e44000e48000e34000c18000b48200b18000a10000934200910000608000408000308000e78001074000e7000106c001a58001958001854001754001654000e5000104c000e48001000000e4400103c000e34000c18000b18000a1000091000080c00070c00060c00040c0005080004080003080001003 3 4 16 (.L 21 0x107400106c00104c001a74201a5800196c20195800084c30080c00165400060c001854000c18001e60200e78001430300e50000e44000a44200a1000040c0 29 16) (.L 17 0xe78000e70001878301854001770301754001654001958001b6430106c00104c00103c00084c30080c00073c30070c00040c0 30 14)) = true := g_1.2.2.2.2.1
lemma c_a102p : ckA 9 129 3 5 1 true 30 0x64185418631853175416541763175312641254965316431543186400640863005320630053385307640763075302640263065406530643015450541 (.X 39 0xd6c000d3c000d30000d70000d6800197020196000174c00166820164c001844001344001244000b74000d70000b00000d6c000d6800196000174c00164c001548001348001444001344001244000b40000d3c000b38000d30000b2800091000080c00070c0006080005080004080003080001003 2 3 16 (.L 21 0xd6c000d3c00176c20174c00063c300608001348000408001548000910001d54200b74001024300b40000b38000b2800083820080c00072820070c0003080 27 13) (.L 7 0xd3c000d3000063c3006080005303005080003080 15 13)) = true := g_1.2.2.2.2.2.1
lemma c_a110m : ckA 8 1 3 6 1 false 24 0x74107317631274157312731743107400632073076400633763057402740573027307430564026485630643016440640 (.X 32 0x80c000c5c000c58000c2c00032c000308000c5c000c58000f54001354001444001344001244000f40000a14000f00000f3800080c000c34000a34000534000c2c00082c00032c000a180009180008180007180005080004080003080001003 6 8 16 (.L 15 0xf54000f40001354000940300918001344000a18001444000a34001750200c5c000c34000c2c00082c0008180 21 15) (.L 16 0xc5c000c5800145c301444001258301244001344001354000f54000f40000f380009403009180007383007180008180 23 12)) = true := g_1.2.2.2.2.2.2.1
lemma c_a110p : ckA 8 1 3 6 1 true 23 0x7417641763127415731743156412649563164310740063207307640063376305740274057302730743016450641 (.X 30 0xb30000b28001238000b50000e50000e34000858000800001238000b54001054000b50001250000e50001344001244001034000f34000e34000b30000b2800082400062400081c00041c0006080005080004080003080001003 2 4 16 (.L 15 0xb50000b3000125000053030050800124400060800134400062400164c20085800082400081c00041c0004080 20 11) (.L 7 0xb30000b280005303005080003283003080004080 12 11)) = true := g_1.2.2.2.2.2.2.2.1
lemma c_a111m : ckA 9 1 3 6 1 false 30 0x74107318731863176312741573127317431074006320730063387408640764087308630763057402740573027307430564026485630643016440640 (.X 45 0x1174001170001140001134001130000d2c000c2c00080c00032c00030800117400136c001170001368001b64001764001a6400185400175400165400114000135000113c000a1400130000113400134800113000080c001038000a38000f38000538000d2c00082c000c2c00032c000a180009180008180007180005080004080003080001003 6 8 16 (.L 20 0x136c001368001350001b64001a64000950300918001764000a18001754000a38001854001038001d60201174001140001134000d2c00082c0008180 27 19) (.L 17 0x1174001170001874301854001670301654001754001764001a640013680013500013480009503009180007483007180008180 29 17)) = true := g_1.2.2.2.2.2.2.2.2.1
lemma c_a111p : ckA 9 1 3 6 1 true 29 0x7418641764187318631763127415731743156412649563164310740063207300633874076408730863076305740274057302730743016450641 (.X 41 0xe64000e3c000e34000e6000195c00185c00154400115c001140000c70000e6c000c00000e64000e60001544001b6800136800195c00155c00185c00115c001650001550001340001240001140000c2c000e3c000c24000e34000c20000b2800062800091c00041c00081c0006080005080004080003080001003 2 4 16 (.L 20 0xe64000e3c00195c00053c30050800155c000608001550000628001650000b28001c58200c70000c2c000c24000c2000091c00081c00041c0004080 25 14) (.L 7 0xe3c000e3400053c3005080003343003080004080 15 14)) = true := g_1.2.2.2.2.2.2.2.2.2.1
lemma c_a112m : ckA 10 257 3 6 1 false 36 0x74197310731963187318631763127415731273174319740074097300632073006339630874096408640764087308630763057402740573027307430564026485630643016440640 (.X 47 0x138c001384001360001358001348000d2c000c48200c2c00080c00032c00030800138c001588001384001580001f74001b74001e74001c64001b64001a6400136000155c001340000a1400150000135800155000134800080c001138000a38000f40200f38000538000d2c00082c000c2c00032c000a180009180008180007180005080004080003080001003 6 8 16 (.L 24 0x158800158000155c001f88201f74001e80201e7400095c300918001b74000a18001b64000a38001c6400113800237020138c001844301360001358000d58200d2c00082c0008180 34 21) (.L 18 0x138c001384001c8c301c64001a84301a64001b64001b74001e7400207830158000155c00155000095c3009180007503007180008180 35 19)) = true := g_1.2.2.2.2.2.2.2.2.2.2.1
lemma c_a112p : ckA 10 257 3 6 1 true 38 0x7419731073196319641864176418731863176312741573127317431564126495631643197400740973006320730063396308740864076408730863076305740274057302730743016450641 (.X 48 0x109000104800103c001088001e70001d88201d70001a54001570001550000e94001084000e00001090000e8c001088001a5400208420207c00177c001e70001a70001d70001570001b60001a60001960001750001650001550000e4c001048000c2c000e4400061000103c000e34000c28000628000b2800091c00041c00081c0006080005080004080003080001003 10 11 24 (.L 27 0xe94000e44000e34001b94301b6000094420091c00083420081c001a6000041c001a70000408001e70000308002478301090000f0c20103c001048000548300508000308000610000608000628000b280 37 14) (.X 2 0x30b28100b280 36 16 21 (.L 22 0x104800103c00054830050800033c30030800040800041c00081c000d20300e34000e94000e8c001b94301b6000198c301960001a60001a70001e700024783010900 18 16) (.L 17 0xe4c000e44000e34000c4c200c2800094420091c00083420081c00062800041c0006080004080005080012142010480010900 19 14))) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a120m : ckA 9 33 3 7 1 false 29 0x8410831683187312841583128318431084007320830684087400733683067308730584028405830283084306740574027485730743017440740 (.X 34 0xe34000f70000f6c000f30000d30000334200308000f70000f6c001364001a64001854001754001654001350001118001300001348000e34000f40001140000640000f30000e30000d30000b1c000a1c00091c00081c0005182005080004080003080001003 7 9 16 (.L 18 0x1364001350001a64000a50300a1c001768201754000b1c00185400112c301140001c60200f70000f40000f30000e3000093820091c0 25 19) (.L 17 0xf70000f6c00187030185400166c301654001754001a5c301a64001364001350001348000a50300a1c00084830081c00091c0 28 15)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a120p : ckA 9 33 3 7 1 true 28 0x841874168316731873128415831843167415741274957317431084007320830684087400733683087305840284058302830843017450741 (.X 32 0xd38000d30001960000d5c00185c00106020103c00096c000900001960000d68001368000d5c00195c00185c00165000155000124c20123c00113c00103c000d38000d30000928000b2800091c00081c0006080005080004080003080001003 2 4 16 (.L 18 0xd5c000d3800195c000538300508001564201550000608001650000b18300b28001b5820096c00092800091c00081c0004202004080 23 13) (.L 7 0xd38000d300005383005080003303003080004080 14 13)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a121m : ckA 10 33 3 7 1 false 35 0x8410831983168319731873128415831283184310840073208300733984068409740874098306830973067308730584028405830283084306740574027485730743017440740 (.X 47 0x1588001584001550001540001538001030000e30000f34000d30000334200308001588001780001584001778002074001f74001e74001c64001b64001a64001550001760001548001318001700001540001758001538000f34001444001344001244000644001030000f30000e30000d30000b1c000a1c00091c00081c0005182005080004080003080001003 7 9 16 (.L 23 0x1780001778001760002074001e74000a60300a1c001f74000b1c001b7c201b6400132c301344001c64001444002270201588001550001540001030000f3000093c20091c0 32 23) (.L 18 0x1588001584001c88301c64001a84301a64001b64001f6c301f74001e74001778001760001758000a60300a1c00085830081c00091c0 34 21)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a121p : ckA 10 33 3 7 1 true 35 0x8419741874198316831973167318731284158318431674157412749573174310840183007320830073398406840874098306830973087305840284058302830843017450741 (.X 45 0x107c00104800103c001074001f6c001d6c001e70001c6c00147020144c000e88001084000e0000107c001074001e70002180001780001f6c001e6c001d6c001c6c001a6000196000165c20164c00154c00144c000e34001048000e2800050c00034400103c000e20000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 17 3 7 (.L 18 0xe34000e28000e20000d2c000a1c00081c000c2c00091c00063020060800042420040800050800121420104800103c00113c3003440 13 14) (.L 27 0x107c001048001f6c000548300508001e6c000608001978201960000c18300c2c001a60000d2c002268200e88000e34000e28000e20000a1c00081c00091c00060800042420040800050c0003080003440 31 16)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a122m : ckA 11 545 3 7 1 false 41 0x841a8310831a73198316831973187312841583128318431a8400840a830073208300733a73098406840a7409740874098306830973067308730584028405830283084306740574027485730743017440740 (.X 49 0x17a0001798001770001768001758001030000e58200e30000f34000d300003342003080017a000199c001798001994002484002384002284002074001f74001e7400177000196c00174c001418001900001768001960001758000f3400154400144400124c201244000644001030000f30000e30000d30000b1c000a1c00091c00081c0005182005080004080003080001003 7 9 16 (.L 27 0x199c00199400196c00249c202484002294202284000a6c300a1c002384000b1c001f8c201f7400142c3014440020740015440028802017a0001c54301770001768001068201030000f3000093c20091c0 39 25) (.L 19 0x17a00017980020a0302074001e98301e74001f7400237c30238400228400258830199400196c001960000a6c300a1c00086030081c00091c0 40 23)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a122p : ckA 11 545 3 7 1 true 40 0x841a831a731a741974187419831683197316731873128415831843167415741274957317431a8400840a830073208300733a73098406840874098306830973087305840284058302830843017450741 (.X 45 0x119800114c001140001194002174001f94201f74002078001e74001678201654000f9c001190000f00001198001194002078002390202388001988002174002074001f74001e74001c68001b68001864201854001754001654000f5000114c000f48001140000f38000d2c000c2c000a1c00091c00081c0006080005080004080003080001003 2 5 9 (.L 16 0xf50000f48000f38000d50200d2c000a48200a1c00083820081c000c2c00091c0006302006080004242004080005080 20 15) (.L 24 0xf9c000f48000f38001c9c301c68000a48200a1c00083820081c001b6800091c00206c30207400042420040800217400030800268430119800100c20114000114c00054c3005080 39 15)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_2 :
    ckA 7 2 3 5 0 false 19 0x641063126412631653164310640054405320630053326402630654065306430543015482540 (.X 26 0x848000844000814000810000508000408000308000848000844000a38001034000f34000e34000a30000a2c000a2400081400081000070c00060c00050c00040c0000080004080003080001002 3 4 16 (.L 12 0xa38000a30000e3400073030070c00103400050c00124020084800081400081000040c0 14 10) (.L 15 0x848000844001048301034000f44300f34000e34000a38000a30000a2400073030070c00062430060c00040c0 18 8)) = true ∧
    ckA 7 2 3 5 0 true 18 0x64105456541264165316431543106400532063005332640263065406530643015492541 (.X 25 0x92800092000093c000934000f2c000d2c000c2c00074400074000093c000934000e30000d3000002c000d2c000c2c00092800092000071000070c0006080005080004080003080001002 2 3 16 (.L 12 0x934000928000d30000628300608000e3000040800113820074400071000070c0003080 13 9) (.L 7 0x9280009200006283006080005203005080003080 10 9)) = true ∧
    ckA 8 2 3 5 0 false 25 0x641063176317531264126316531643106400544053206300533764075407630753026402630654065306430543015482540 (.X 41 0xc24000c60000c5c000c2c000b14000c28000a14000910000c20000810000508000408000308000c60000e58000c5c000e54001648001548001444001344001244000c2c000e40000c28000e3c000c24000e34000c20000b14000a1400091000081000070c00060c00050c00040c0000080004080003080001002 3 4 16 (.L 17 0xe58000e54000e4000164800154800074030070c00124400050c001444000b14001850200c60000c2c000c2400091000040c0 22 14) (.L 16 0xc60000c5c00146030144400135c301344001244001548000e54000e40000e3400074030070c00063430060c00040c0 24 12)) = true ∧
    ckA 8 2 3 5 0 true 24 0x64105457541654176317531264165316431543106400532063005337640763075302640263065406530643015492541 (.X 37 0xc4c000c34000c2c000c54001550001340000c48001240001438001038000f38000a5c000c54000a58000c4c000c4800155000134000124000113c00103c000038001038000f38000a24000c34000a20000c2c000a1c00091000080c00070c0006080005080004080003080001002 2 3 16 (.L 17 0xc4c000c3400134000063430060800103c00040800113c000910001744200a5c000a24000a20000a1c00080c00070c0003080 19 12) (.L 7 0xc34000c2c00063430060800052c3005080003080 13 12)) = true ∧
    ckA 9 130 3 5 0 false 31 0x641863106318531763175312641263165316431864006408540054486300532063005338530764075407630753026402630654065306430543015482540 (.X 43 0xd78000d70000d50000d40000d48000d30000b14000a48200a14000910000830200810000508000408000308000d78000f74000d70000f6c001a58001958001854001754001654000d50000f4c000d48000f44000d40000f38000d30000b14000a1400091000081000070c00060c00050c00040c0000080004080003080001002 3 4 16 (.L 21 0xf74000f6c000f4c001a74201a5800196c20195800074c30070c00165400050c001854000b14001e60200d7800142c300d50000d4000094020091000040c0 29 15) (.L 17 0xd78000d70001878301854001770301754001654001958001b64300f6c000f4c000f3800074c30070c00063830060c00040c0 30 13)) = true ∧
    ckA 9 130 3 5 0 true 30 0x64185410545863185317541654176317531264165316431543186400640863005320630053385307640763075302640263065406530643015492541 (.X 39 0xd68000d3c000d30000d70000d6400187020185c00164c00156420154c001744001344001244000b74000d70000b6c000d68000d6400185c00164c00154c001448001348000044001344001244000b40000d3c000b38000d30000b2800091000080c00070c0006080005080004080003080001002 2 3 16 (.L 21 0xd68000d3c00166820164c00063c300608001348000408001448000910001d50200b74001024300b40000b38000b2800083820080c00072820070c0003080 26 13) (.L 7 0xd3c000d3000063c3006080005303005080003080 15 13)) = true ∧
    ckA 8 2 3 6 0 false 24 0x74107317631274157312731743107400644063207307640063376305740274057302730743056405630643016482640 (.X 32 0x70c000b5c000b58000b28000328000308000b5c000b58000e54001354001444001344001244000e40000910000e3c000e3400070c000b30000930000430000b280007280003280009140008140007140006140004080000080003080001002 5 7 16 (.L 15 0xe54000e40001354000840300814001344000914001444000930001750200b5c000b30000b280007280007140 21 14) (.L 16 0xb5c000b5800145c301444001258301244001344001354000e54000e40000e340008403008140006343006140007140 23 11)) = true ∧
    ckA 8 2 3 6 0 true 23 0x7410645764176312741573174315641563164310740063207307640063376305740274057302730743016492641 (.X 30 0xb30000b28001138000b4c000e4c000e34000858000854001138000b50000f50000b4c00114c000e4c001240001140000f34000034000e34000b30000b2800082400062400081c00041c0006080005080004080003080001002 2 4 16 (.L 15 0xb4c000b3000114c00053030050800114000060800124000062400164820085800082400081c00041c0004080 19 11) (.L 7 0xb30000b280005303005080003283003080004080 12 11)) = true ∧
    ckA 9 2 3 6 0 false 30 0x74107318731863176312741573127317431074006440632073006338740864076408730863076305740274057302730743056405630643016482640 (.X 45 0x107400107000103c00103000102c000c28000b2800070c00032800030800107400126c001070001268001b64001764001a6400185400175400165400103c00125000103800091000124c00103000124400102c00070c000f34000934000e34000434000c28000728000b280003280009140008140007140006140004080000080003080001002 5 7 16 (.L 20 0x126c001268001250001b64001a64000850300814001764000914001754000934001854000f34001d6020107400103c001030000c280007280007140 27 18) (.L 17 0x1074001070001874301854001670301654001754001764001a640012680012500012440008503008140006443006140007140 29 16)) = true ∧
    ckA 9 2 3 6 0 true 29 0x7410645864176418731863176312741573174315641563164310740063207300633874076408730863076305740274057302730743016492641 (.X 41 0xe60000e3c000e34000e5c001858001758001444001158001140000c70000e68000c6c000e60000e5c001444001a6400126400185800145800175800115800154c00144c001240000040001140000c2c000e3c000c24000e34000c20000b2800062800091c00041c00081c0006080005080004080003080001002 2 4 16 (.L 20 0xe60000e3c00185800053c30050800145800060800144c00062800154c000b28001c54200c70000c2c000c24000c2000091c00081c00041c0004080 24 14) (.L 7 0xe3c000e3400053c3005080003343003080004080 15 14)) = true ∧
    ckA 10 258 3 6 0 false 36 0x74197310731963187318631763127415731273174319740074006449730063207300633963087409640864076408730863076305740274057302730743056405630643016482640 (.X 47 0x128c001284001260001254001244000c28000b44200b2800070c00032800030800128c001488001284001480001f74001b74001e74001c64001b64001a6400126000145c00123c00091000145800125400144c00124400070c001034000934000e3c200e34000434000c28000728000b280003280009140008140007140006140004080000080003080001002 5 7 16 (.L 24 0x148800148000145c001f88201f74001e80201e7400085c300814001b74000914001b64000934001c6400103400237020128c001840301260001254000c54200c280007280007140 34 20) (.L 18 0x128c001284001c8c301c64001a84301a64001b64001b74001e7400207830148000145c00144c00085c30081400064c3006140007140 35 18)) = true ∧
    ckA 10 258 3 6 0 true 38 0x7410645973107319631964186417641873186317631274157312731743156415631643197400740973006320730063396308740864076408730863076305740274057302730743016492641 (.X 48 0x108c00104800103c001084001d6c001c84201c6c00195400156c001550000e94001080000e9000108c000e88001084001954001f80201f78001678001d6c00196c001c6c00156c001a5c00195c00185c001650000050001550000e4c001048000c2c000e4400061000103c000e34000c28000628000b2800091c00041c00081c0006080005080004080003080001002 10 11 24 (.L 27 0xe94000e44000e34001a94301a5c00094420091c00083420081c00195c00041c00196c000408001d6c00030800237430108c000f0c20103c001048000548300508000308000610000608000628000b280 37 14) (.X 2 0x30b28100b280 35 16 21 (.L 22 0x104800103c00054830050800033c30030800040800041c00081c000d20300e34000e94000e88001a94301a5c00188830185c00195c00196c001d6c00237430108c0 18 16) (.L 17 0xe4c000e44000e34000c4c200c2800094420091c00083420081c00062800041c00060800040800050800121420104800108c0 19 14))) = true ∧
    ckA 9 34 3 7 0 false 29 0x8410831683187312841583128318431084007440732083068408740073368306730873058402840583028308430674057405730743017482740 (.X 34 0xd30000e70000e6c000e2c000c2c000330200308000e70000e6c001264001a6400185400175400165400125000101400124c001244000d30000e3c00103c00053c000e2c000d2c000c2c000a180009180008180007180004142004080000080003080001002 6 8 16 (.L 18 0x1264001250001a64000950300918001768201754000a1800185400102830103c001c60200e70000e3c000e2c000d2c0008342008180 25 18) (.L 17 0xe70000e6c00187030185400166c301654001754001a5c301a640012640012500012440009503009180007443007180008180 28 14)) = true ∧
    ckA 9 34 3 7 0 true 28 0x841074587416831673187312841583184316741574157317431084007320830684087400733683087305840284058302830843017492741 (.X 32 0xd38000d3000185c000d5800175800105c20103c00096c00096800185c000d64001264000d5800185800175800154c00144c00114820113c00003c00103c000d38000d30000928000b2800091c00081c0006080005080004080003080001002 2 4 16 (.L 18 0xd58000d3800185800053830050800146020144c00060800154c000b18300b28001b5420096c00092800091c00081c0004202004080 22 13) (.L 7 0xd38000d300005383005080003303003080004080 14 13)) = true ∧
    ckA 10 34 3 7 0 false 35 0x8410831983168319731873128415831283184310840074407320830073398406840974087409830683097306730873058402840583028308430674057405730743017482740 (.X 47 0x148800148400144c00143c001434000f2c000d2c000e30000c2c000330200308001488001680001484001678002074001f74001e74001c64001b64001a6400144c00166000144400121400165c00143c001654001434000e30001340001240001140000540000f2c000e2c000d2c000c2c000a180009180008180007180004142004080000080003080001002 6 8 16 (.L 23 0x1680001678001660002074001e74000960300918001f74000a18001b7c201b64001228301240001c6400134000227020148800144c00143c000f2c000e2c0008382008180 32 22) (.L 18 0x1488001484001c88301c64001a84301a64001b64001f6c301f74001e740016780016600016540009603009180007543007180008180 34 20)) = true ∧
    ckA 10 34 3 7 0 true 35 0x8419741874198316831973167318731284158318431674157415731743108400745073208300733984068409740874098306830973087305840284058302830843017492741 (.X 48 0x117c00114c001140001174001f6c001d6c001e70001c6c001570201550000f88001184000f4800117c001174001e70002180001780001f6c001e6c001d6c001c6c001a6000196000165c201650000050001550000f3800114c000f30001230000e30000f28000610001140000f20000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 12 18 0 (.X 3 0xf3003d2301012300 11 12 27 (.L 27 0xf88000f28000f20001a88301a60000a1c00081c00196000091c001e64301e6c000424200408001f6c00030800117c00100c20114000114c00054c300508000308000610000608000d18300d2c000c2c0 34 15) (.X 2 0x38c2c100c2c0 2 4 15 (.L 23 0x117c00114c001f6c00054c300508001e6c000608001978201960000d18300d2c001a60000e2c002268200f88000f38000f28000f20000a1c00081c00091c0004242004080 31 17) (.L 7 0x114c00114000054c3005080003403003080004080 19 17))) (.L 28 0xf88000f28000f20001a88301a60000a1c00081c00196000091c001e64301e6c000424200408001f6c00030800117c00100c20114000114c00054c300508000308000610000608000d18300d2c000c2c0012300 34 15)) = true ∧
    ckA 11 546 3 7 0 false 41 0x841a8310831a73198316831973187312841583128318431a84008400744a830073208300733a73098406840a740974087409830683097306730873058402840583028308430674057405730743017482740 (.X 49 0x16a0001698001670001664001654000f2c000d54200d2c000e30000c2c0003302003080016a000189c001698001894002484002384002284002074001f74001e7400167000186c00164800131400186800166400185c001654000e30001440001340001148201140000540000f2c000e2c000d2c000c2c000a180009180008180007180004142004080000080003080001002 6 8 16 (.L 27 0x189c00189400186c00249c20248400229420228400096c300918002384000a18001f8c201f740013283013400020740014400028802016a0001c50301670001664000f64200f2c000e2c0008382008180 39 24) (.L 19 0x16a00016980020a0302074001e98301e74001f7400237c30238400228400258830189400186c00185c00096c30091800075c3007180008180 40 22)) = true ∧
    ckA 11 546 3 7 0 true 41 0x8410745a831a731a74197418741983168319731673187312841583184316741574157317431a84018400840a830073208300733a73098406840874098306830973087305840284058302830843017492741 (.X 46 0x119800114c001140001194002174001f94201f74002078001e74001778201758000fa0001190000f9c001198001194002078002390202388001988002174002074001f74001e74001c68001b68001864201858000058001758000f5400114c00144c000f48001140000f38000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 19 20 3 (.L 23 0xfa0000f48000f38001ca0301c68000a48200a1c00083820081c001b6800091c00206c30207400042420040800217400030800268430119800100c20114000114c00144c0 40 15) (.L 18 0xf54000f48000f38000d54200d2c000a48200a1c00083820081c000c2c00091c00063020060800042420040800050800141420144c0 21 15)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a200m : ckA 7 2 3 5 0 false 19 0x641063126412631653164310640054405320630053326402630654065306430543015482540 (.X 26 0x848000844000814000810000508000408000308000848000844000a38001034000f34000e34000a30000a2c000a2400081400081000070c00060c00050c00040c0000080004080003080001002 3 4 16 (.L 12 0xa38000a30000e3400073030070c00103400050c00124020084800081400081000040c0 14 10) (.L 15 0x848000844001048301034000f44300f34000e34000a38000a30000a2400073030070c00062430060c00040c0 18 8)) = true := g_2.1
lemma c_a200p : ckA 7 2 3 5 0 true 18 0x64105456541264165316431543106400532063005332640263065406530643015492541 (.X 25 0x92800092000093c000934000f2c000d2c000c2c00074400074000093c000934000e30000d3000002c000d2c000c2c00092800092000071000070c0006080005080004080003080001002 2 3 16 (.L 12 0x934000928000d30000628300608000e3000040800113820074400071000070c0003080 13 9) (.L 7 0x9280009200006283006080005203005080003080 10 9)) = true := g_2.2.1
lemma c_a201m : ckA 8 2 3 5 0 false 25 0x641063176317531264126316531643106400544053206300533764075407630753026402630654065306430543015482540 (.X 41 0xc24000c60000c5c000c2c000b14000c28000a14000910000c20000810000508000408000308000c60000e58000c5c000e54001648001548001444001344001244000c2c000e40000c28000e3c000c24000e34000c20000b14000a1400091000081000070c00060c00050c00040c0000080004080003080001002 3 4 16 (.L 17 0xe58000e54000e4000164800154800074030070c00124400050c001444000b14001850200c60000c2c000c2400091000040c0 22 14) (.L 16 0xc60000c5c00146030144400135c301344001244001548000e54000e40000e3400074030070c00063430060c00040c0 24 12)) = true := g_2.2.2.1
lemma c_a201p : ckA 8 2 3 5 0 true 24 0x64105457541654176317531264165316431543106400532063005337640763075302640263065406530643015492541 (.X 37 0xc4c000c34000c2c000c54001550001340000c48001240001438001038000f38000a5c000c54000a58000c4c000c4800155000134000124000113c00103c000038001038000f38000a24000c34000a20000c2c000a1c00091000080c00070c0006080005080004080003080001002 2 3 16 (.L 17 0xc4c000c3400134000063430060800103c00040800113c000910001744200a5c000a24000a20000a1c00080c00070c0003080 19 12) (.L 7 0xc34000c2c00063430060800052c3005080003080 13 12)) = true := g_2.2.2.2.1
lemma c_a202m : ckA 9 130 3 5 0 false 31 0x641863106318531763175312641263165316431864006408540054486300532063005338530764075407630753026402630654065306430543015482540 (.X 43 0xd78000d70000d50000d40000d48000d30000b14000a48200a14000910000830200810000508000408000308000d78000f74000d70000f6c001a58001958001854001754001654000d50000f4c000d48000f44000d40000f38000d30000b14000a1400091000081000070c00060c00050c00040c0000080004080003080001002 3 4 16 (.L 21 0xf74000f6c000f4c001a74201a5800196c20195800074c30070c00165400050c001854000b14001e60200d7800142c300d50000d4000094020091000040c0 29 15) (.L 17 0xd78000d70001878301854001770301754001654001958001b64300f6c000f4c000f3800074c30070c00063830060c00040c0 30 13)) = true := g_2.2.2.2.2.1
lemma c_a202p : ckA 9 130 3 5 0 true 30 0x64185410545863185317541654176317531264165316431543186400640863005320630053385307640763075302640263065406530643015492541 (.X 39 0xd68000d3c000d30000d70000d6400187020185c00164c00156420154c001744001344001244000b74000d70000b6c000d68000d6400185c00164c00154c001448001348000044001344001244000b40000d3c000b38000d30000b2800091000080c00070c0006080005080004080003080001002 2 3 16 (.L 21 0xd68000d3c00166820164c00063c300608001348000408001448000910001d50200b74001024300b40000b38000b2800083820080c00072820070c0003080 26 13) (.L 7 0xd3c000d3000063c3006080005303005080003080 15 13)) = true := g_2.2.2.2.2.2.1
lemma c_a210m : ckA 8 2 3 6 0 false 24 0x74107317631274157312731743107400644063207307640063376305740274057302730743056405630643016482640 (.X 32 0x70c000b5c000b58000b28000328000308000b5c000b58000e54001354001444001344001244000e40000910000e3c000e3400070c000b30000930000430000b280007280003280009140008140007140006140004080000080003080001002 5 7 16 (.L 15 0xe54000e40001354000840300814001344000914001444000930001750200b5c000b30000b280007280007140 21 14) (.L 16 0xb5c000b5800145c301444001258301244001344001354000e54000e40000e340008403008140006343006140007140 23 11)) = true := g_2.2.2.2.2.2.2.1
lemma c_a210p : ckA 8 2 3 6 0 true 23 0x7410645764176312741573174315641563164310740063207307640063376305740274057302730743016492641 (.X 30 0xb30000b28001138000b4c000e4c000e34000858000854001138000b50000f50000b4c00114c000e4c001240001140000f34000034000e34000b30000b2800082400062400081c00041c0006080005080004080003080001002 2 4 16 (.L 15 0xb4c000b3000114c00053030050800114000060800124000062400164820085800082400081c00041c0004080 19 11) (.L 7 0xb30000b280005303005080003283003080004080 12 11)) = true := g_2.2.2.2.2.2.2.2.1
lemma c_a211m : ckA 9 2 3 6 0 false 30 0x74107318731863176312741573127317431074006440632073006338740864076408730863076305740274057302730743056405630643016482640 (.X 45 0x107400107000103c00103000102c000c28000b2800070c00032800030800107400126c001070001268001b64001764001a6400185400175400165400103c00125000103800091000124c00103000124400102c00070c000f34000934000e34000434000c28000728000b280003280009140008140007140006140004080000080003080001002 5 7 16 (.L 20 0x126c001268001250001b64001a64000850300814001764000914001754000934001854000f34001d6020107400103c001030000c280007280007140 27 18) (.L 17 0x1074001070001874301854001670301654001754001764001a640012680012500012440008503008140006443006140007140 29 16)) = true := g_2.2.2.2.2.2.2.2.2.1
lemma c_a211p : ckA 9 2 3 6 0 true 29 0x7410645864176418731863176312741573174315641563164310740063207300633874076408730863076305740274057302730743016492641 (.X 41 0xe60000e3c000e34000e5c001858001758001444001158001140000c70000e68000c6c000e60000e5c001444001a6400126400185800145800175800115800154c00144c001240000040001140000c2c000e3c000c24000e34000c20000b2800062800091c00041c00081c0006080005080004080003080001002 2 4 16 (.L 20 0xe60000e3c00185800053c30050800145800060800144c00062800154c000b28001c54200c70000c2c000c24000c2000091c00081c00041c0004080 24 14) (.L 7 0xe3c000e3400053c3005080003343003080004080 15 14)) = true := g_2.2.2.2.2.2.2.2.2.2.1
lemma c_a212m : ckA 10 258 3 6 0 false 36 0x74197310731963187318631763127415731273174319740074006449730063207300633963087409640864076408730863076305740274057302730743056405630643016482640 (.X 47 0x128c001284001260001254001244000c28000b44200b2800070c00032800030800128c001488001284001480001f74001b74001e74001c64001b64001a6400126000145c00123c00091000145800125400144c00124400070c001034000934000e3c200e34000434000c28000728000b280003280009140008140007140006140004080000080003080001002 5 7 16 (.L 24 0x148800148000145c001f88201f74001e80201e7400085c300814001b74000914001b64000934001c6400103400237020128c001840301260001254000c54200c280007280007140 34 20) (.L 18 0x128c001284001c8c301c64001a84301a64001b64001b74001e7400207830148000145c00144c00085c30081400064c3006140007140 35 18)) = true := g_2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a212p : ckA 10 258 3 6 0 true 38 0x7410645973107319631964186417641873186317631274157312731743156415631643197400740973006320730063396308740864076408730863076305740274057302730743016492641 (.X 48 0x108c00104800103c001084001d6c001c84201c6c00195400156c001550000e94001080000e9000108c000e88001084001954001f80201f78001678001d6c00196c001c6c00156c001a5c00195c00185c001650000050001550000e4c001048000c2c000e4400061000103c000e34000c28000628000b2800091c00041c00081c0006080005080004080003080001002 10 11 24 (.L 27 0xe94000e44000e34001a94301a5c00094420091c00083420081c00195c00041c00196c000408001d6c00030800237430108c000f0c20103c001048000548300508000308000610000608000628000b280 37 14) (.X 2 0x30b28100b280 35 16 21 (.L 22 0x104800103c00054830050800033c30030800040800041c00081c000d20300e34000e94000e88001a94301a5c00188830185c00195c00196c001d6c00237430108c0 18 16) (.L 17 0xe4c000e44000e34000c4c200c2800094420091c00083420081c00062800041c00060800040800050800121420104800108c0 19 14))) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a220m : ckA 9 34 3 7 0 false 29 0x8410831683187312841583128318431084007440732083068408740073368306730873058402840583028308430674057405730743017482740 (.X 34 0xd30000e70000e6c000e2c000c2c000330200308000e70000e6c001264001a6400185400175400165400125000101400124c001244000d30000e3c00103c00053c000e2c000d2c000c2c000a180009180008180007180004142004080000080003080001002 6 8 16 (.L 18 0x1264001250001a64000950300918001768201754000a1800185400102830103c001c60200e70000e3c000e2c000d2c0008342008180 25 18) (.L 17 0xe70000e6c00187030185400166c301654001754001a5c301a640012640012500012440009503009180007443007180008180 28 14)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a220p : ckA 9 34 3 7 0 true 28 0x841074587416831673187312841583184316741574157317431084007320830684087400733683087305840284058302830843017492741 (.X 32 0xd38000d3000185c000d5800175800105c20103c00096c00096800185c000d64001264000d5800185800175800154c00144c00114820113c00003c00103c000d38000d30000928000b2800091c00081c0006080005080004080003080001002 2 4 16 (.L 18 0xd58000d3800185800053830050800146020144c00060800154c000b18300b28001b5420096c00092800091c00081c0004202004080 22 13) (.L 7 0xd38000d300005383005080003303003080004080 14 13)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a221m : ckA 10 34 3 7 0 false 35 0x8410831983168319731873128415831283184310840074407320830073398406840974087409830683097306730873058402840583028308430674057405730743017482740 (.X 47 0x148800148400144c00143c001434000f2c000d2c000e30000c2c000330200308001488001680001484001678002074001f74001e74001c64001b64001a6400144c00166000144400121400165c00143c001654001434000e30001340001240001140000540000f2c000e2c000d2c000c2c000a180009180008180007180004142004080000080003080001002 6 8 16 (.L 23 0x1680001678001660002074001e74000960300918001f74000a18001b7c201b64001228301240001c6400134000227020148800144c00143c000f2c000e2c0008382008180 32 22) (.L 18 0x1488001484001c88301c64001a84301a64001b64001f6c301f74001e740016780016600016540009603009180007543007180008180 34 20)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a221p : ckA 10 34 3 7 0 true 35 0x8419741874198316831973167318731284158318431674157415731743108400745073208300733984068409740874098306830973087305840284058302830843017492741 (.X 48 0x117c00114c001140001174001f6c001d6c001e70001c6c001570201550000f88001184000f4800117c001174001e70002180001780001f6c001e6c001d6c001c6c001a6000196000165c201650000050001550000f3800114c000f30001230000e30000f28000610001140000f20000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 12 18 0 (.X 3 0xf3003d2301012300 11 12 27 (.L 27 0xf88000f28000f20001a88301a60000a1c00081c00196000091c001e64301e6c000424200408001f6c00030800117c00100c20114000114c00054c300508000308000610000608000d18300d2c000c2c0 34 15) (.X 2 0x38c2c100c2c0 2 4 15 (.L 23 0x117c00114c001f6c00054c300508001e6c000608001978201960000d18300d2c001a60000e2c002268200f88000f38000f28000f20000a1c00081c00091c0004242004080 31 17) (.L 7 0x114c00114000054c3005080003403003080004080 19 17))) (.L 28 0xf88000f28000f20001a88301a60000a1c00081c00196000091c001e64301e6c000424200408001f6c00030800117c00100c20114000114c00054c300508000308000610000608000d18300d2c000c2c0012300 34 15)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a222m : ckA 11 546 3 7 0 false 41 0x841a8310831a73198316831973187312841583128318431a84008400744a830073208300733a73098406840a740974087409830683097306730873058402840583028308430674057405730743017482740 (.X 49 0x16a0001698001670001664001654000f2c000d54200d2c000e30000c2c0003302003080016a000189c001698001894002484002384002284002074001f74001e7400167000186c00164800131400186800166400185c001654000e30001440001340001148201140000540000f2c000e2c000d2c000c2c000a180009180008180007180004142004080000080003080001002 6 8 16 (.L 27 0x189c00189400186c00249c20248400229420228400096c300918002384000a18001f8c201f740013283013400020740014400028802016a0001c50301670001664000f64200f2c000e2c0008382008180 39 24) (.L 19 0x16a00016980020a0302074001e98301e74001f7400237c30238400228400258830189400186c00185c00096c30091800075c3007180008180 40 22)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a222p : ckA 11 546 3 7 0 true 41 0x8410745a831a731a74197418741983168319731673187312841583184316741574157317431a84018400840a830073208300733a73098406840874098306830973087305840284058302830843017492741 (.X 46 0x119800114c001140001194002174001f94201f74002078001e74001778201758000fa0001190000f9c001198001194002078002390202388001988002174002074001f74001e74001c68001b68001864201858000058001758000f5400114c00144c000f48001140000f38000d2c000c2c000a1c00091c00081c0006080005080004080003080001002 19 20 3 (.L 23 0xfa0000f48000f38001ca0301c68000a48200a1c00083820081c001b6800091c00206c30207400042420040800217400030800268430119800100c20114000114c00144c0 40 15) (.L 18 0xf54000f48000f38000d54200d2c000a48200a1c00083820081c000c2c00091c00063020060800042420040800050800141420144c0 21 15)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_3 :
    ckA 8 5 4 6 1 false 20 0x7510741375137417641754107500642074006433750374076507640754065402658365016540650 (.X 27 0xa4c000a48000a1c000a18000710000610000510000a4c000a48000c3c001138001038000f38000c34000c00000c2c000a1c000a180009140008140007140006140002100006100005100003082001003 5 6 18 (.L 12 0xc3c000c34000f38000934300914001138000714001344200a4c000a1c000a180006140 15 12) (.L 15 0xa4c000a4800114c301138001048301038000f38000c3c000c34000c2c00093430091400082c3008140006140 19 10)) = true ∧
    ckA 8 5 4 6 1 true 19 0x751765137517641754165410750064207400643375037407650764075402659365116550651 (.X 26 0xb30000b28000b44000b3c001134000f34000e34000948000900000b44000b3c001038000f38000234000f34000e34000b30000b280009180009140008100007100006100005100003082001003 4 5 19 (.L 12 0xb3c000b30000f380008303008100010380006100012402009480009180009140005100 15 11) (.L 7 0xb30000b280008303008100007283007100005100 12 11)) = true ∧
    ckA 9 5 4 6 1 false 26 0x7510741874186413751374176417541075006420740064387508650874086403750374076507640754065402658365016540650 (.X 42 0xe2c000e64000e60000e34000d1c000e30000c1c000b18000e28000a18000710000610000510000e6400105c000e6000105800174c00164c001548001448001348000e34001044000e30001000000e2c00103c000e28000d1c000c1c000b18000a180009140008140007140006140002100006100005100003082001003 5 6 18 (.L 17 0x105c00105800104400174c00164c000944300914001348000714001548000d1c001954200e64000e34000e2c000b180006140 23 16) (.L 16 0xe64000e6000156430154800146030144800134800164c00105800104400103c00094430091400083c3008140006140 25 14)) = true ∧
    ckA 9 5 4 6 1 true 25 0x751865176518741864137517641754165410750064207400643875087408640375037407650764075402659365116550651 (.X 38 0xe54000e3c000e34000e5c001758001548000e50001448001640001240001140000c60000e5c000c00000e54000e50001758001548001448001344001244000240001240001140000c2c000e3c000c28000e34000c24000b18000a140009140008100007100006100005100003082001003 4 5 19 (.L 17 0xe54000e3c00154800083c300810001244000610001344000b1800184c200c60000c2c000c28000c24000a140009140005100 21 14) (.L 7 0xe3c000e3400083c3008100007343007100005100 15 14)) = true ∧
    ckA 10 261 4 6 1 false 32 0x7519741074196418741864137513741764175419750075096509740064207400643964087508650874086403750374076507640754065402658365016540650 (.X 44 0xf7c000f74000f54000f48000f4c000f38000d1c000c4c200c1c000b18000a38200a18000710000610000510000f7c001178000f74001170001b5c001a5c001958001858001758000f54001150000f4c001100000f48001140000f38000d1c000c1c000b18000a180009140008140007140006140002100006100005100003082001003 5 6 19 (.L 21 0x1178001170001150001b78201b5c001a70201a5c000950300914001758000714001958000d1c001f64200f7c001534300f54000f48000b48200b180006140 30 17) (.L 17 0xf7c000f7400197c301958001874301858001758001a5c001c683011700011500011400009503009140008403008140006140 31 15)) = true ∧
    ckA 10 261 4 6 1 true 31 0x751965197419641865176518741864137517641754165419750075097400642074006439640875087408640375037407650764075402659365116550651 (.X 40 0xf70000f44000f38000f74000f6c001a74201a6400185400176c20175400194c00154c00144c000d78000f74000d00000f70000f6c001a6400185400175400165000155000024c00154c00144c000d48000f44000d40000f38000d30000b18000a140009140008100007100006100005100003082001003 4 5 19 (.L 21 0xf70000f44001870201854000844300810001550000610001650000b18001e58200d7800122c300d48000d40000d30000a40200a140009302009140005100 28 15) (.L 7 0xf44000f380008443008100007383007100005100 17 15)) = true ∧
    ckA 9 5 4 7 1 false 25 0x851084187413851684138418541085007420840875007438740685038506840384085406750674075402758375017540750 (.X 33 0x914000d60000d5c000d30000530000510000d60000d5c001058001458001548001448001348001044000b1800100000103c000914000d38000b38000638000d30000930000530000b1c000a1c00091c00081c0006100002100005100003082001003 7 9 19 (.L 15 0x1058001044001458000a44300a1c001448000b1c001548000b38001854200d60000d38000d3000093000091c0 22 16) (.L 16 0xd60000d5c00156030154800135c30134800144800145800105800104400103c000a44300a1c00083c30081c00091c0 24 13)) = true ∧
    ckA 9 5 4 7 1 true 24 0x85187518741385168418541675167417541085007420840875007438740685038506840384085402759375117550751 (.X 31 0xd38000d30001340000d5400105400103c000a5c000a00001340000d58001158000d5400135400105400144800134800113c00023c00103c000d38000d30000a2c00082c000a240006240008100007100006100005100003082001003 4 6 19 (.L 15 0xd54000d3800135400073830071000134800081000144800082c001750200a5c000a2c000a240006240006100 21 13) (.L 7 0xd38000d300007383007100005303005100006100 14 13)) = true ∧
    ckA 10 5 4 7 1 false 31 0x851084198419741874138516841384185410850074208400743985097508750984097408740685038506840384085406750674075402758375017540750 (.X 46 0x1278001274001244001238001234000e30000d3000091400053000051000127800147000127400146c001c68001868001b68001958001858001758001244001454001240000b1800140000123800144c00123400091400113c000b3c00103c00063c000e30000930000d30000530000b1c000a1c00091c00081c0006100002100005100003082001003 7 9 19 (.L 20 0x147000146c001454001c68001b68000a54300a1c001868000b1c001858000b3c00195800113c001e64201278001244001238000e3000093000091c0 28 20) (.L 17 0x1278001274001978301958001774301758001858001868001b6800146c00145400144c000a54300a1c00084c30081c00091c0 30 18)) = true ∧
    ckA 10 5 4 7 1 true 30 0x85197518751984197418741385168418541675167417541085007420840074398508750984097408740685038506840384085402759375117550751 (.X 42 0x106800104400103c001064001a6000196000164c001360001348000e74001070000e0000106800106400164c001c6c00146c001a60001660001960001360001754001654001448000248001348000e34001044000e2c00103c000e28000d30000830000b24000624000a240008100007100006100005100003082001003 4 6 19 (.L 20 0x1068001044001a60000744300710001660000810001654000830001754000d30001d5c200e74000e34000e2c000e28000b24000a240006240006100 26 16) (.L 7 0x104400103c00074430071000053c3005100006100 17 16)) = true ∧
    ckA 11 517 4 7 1 false 37 0x851a8410841a7419841974187413851684138418541a8500850a840074208400743a7409850a75097508750984097408740685038506840384085406750674075402758375017540750 (.X 48 0x149000148800146400145c00144c000e30000d4c200d3000091400053000051000149000168c001488001684002078001c78001f78001d68001c68001b68001464001660001444000b1800160000145c00165400144c00091400123c000b3c00104420103c00063c000e30000930000d30000530000b1c000a1c00091c00081c0006100002100005100003082001003 7 9 19 (.L 24 0x168c00168400166000208c202078001f84201f78000a60300a1c001c78000b1c001c68000b3c001d6800123c00247420149000194830146400145c000e5c200e3000093000091c0 35 22) (.L 18 0x1490001488001d90301d68001b88301b68001c68001c78001f7800217c301684001660001654000a60300a1c00085430081c00091c0 36 20)) = true ∧
    ckA 11 517 4 7 1 true 36 0x851a841a741a75197518751984197418741385168418541675167417541a8500850a840074208400743a74098508750984097408740685038506840384085402759375117550751 (.X 44 0x118800114c001140001184001d6c001c84201c6c00195800166c001654000f8c001180000f00001188001184001958001f80201f78001778001d6c00196c001c6c00166c001a60001960001754000254001654000f5000114c000f48001140000f38000d30000830000b24000624000a240008100007100006100005100003082001003 4 6 18 (.L 24 0x118800114c001d88201d6c00074c30071000196c000810001960000830001a60000d30002368200f8c001434300f50000f48000f38000b48200b24000a38200a240006240006100 34 17) (.L 7 0x114c00114000074c3007100005403005100006100 19 17)) = true ∧
    ckA 10 69 4 8 1 false 30 0x95109417941984139516941394195410950084209407950985008437940784098406950395069403940954078506850684085402858385018540850 (.X 35 0xf38001074001070001034000e34000538200510001074001070001468001b6800195800185800175800145400121c00140000144c000f38001044001244000744001034000f34000e34000c20000b20000a2000092000061c2006100002100005100003082001003 8 10 19 (.L 18 0x1468001454001b68000b54300b2000186c201858000c20001958001230301244001d64201074001044001034000f34000a3c200a200 26 20) (.L 17 0x1074001070001974301958001770301758001858001b60301b6800146800145400144c000b54300b2000094c300920000a200 29 16)) = true ∧
    ckA 10 69 4 8 1 true 28 0x951795198517941784198416951395169419541785168516841854109500842094008437940984039506940394095402859385118550851 (.X 33 0xc34000c2c00185c000c58001758000f5c200f38000a6c001a44000a0000185c000c64001a64001164000c58001858001758001548001448001348001044201038000238000f38000c34000c2c000a200009200007100006100005100003082001003 25 12 24 (.L 15 0xa6c000a2000146c30144800092000134800062420061000184c301858000510000c58000b14200c2c000c640 27 10) (.L 17 0xc34000c2c00073430071000052c300510000610000918300920000a20000a6c00146c301448001548001a54301a64000c640 13 12)) = true ∧
    ckA 11 69 4 8 1 false 36 0x9510941a9417941a841984139516941394195410950084209400843a9507950a8509850a9407940a840784098406950395069403940954078506850684085402858385018540850 (.X 48 0x168c00168800165400164400163c001134000f34001038000e3400053820051000168c00188400168800187c002178002078001f78001d68001c68001b6800165400186400164c00141c00180000164400185c00163c001038001548001448001348000748001134001034000f34000e34000c20000b20000a2000092000061c2006100002100005100003082001003 8 10 19 (.L 23 0x188400187c001864002178001f78000b64300b20002078000c20001c80201c68001430301448001d6800154800237420168c001654001644001134001034000a40200a200 33 24) (.L 18 0x168c001688001d8c301d68001b88301b68001c68002070302078001f7800187c00186400185c000b64300b2000095c300920000a200 35 22)) = true ∧
    ckA 11 69 4 8 1 true 41 0x295119510951294119410941a8519851a9417941a84178419841395169413941954178516851684185410950084209400843a95079509850a9407940a8409840695039506940394095402859385118550851 (.X 48 0x128000124c001244001278002070001e70001f74001d7000157420155000289c00109800128800100000128000259000108c001278001f74002284001784002070001f70001e70001d70001b60001a6000196000165c20165000025000155000103c00124c001030001244001028000f34000e34000c24000b24000a240008100007100006100005100003082001003 39 40 7 (.L 23 0x103c001030001028000f34000c24000a24000e34000b2400083820081000062c20061000071000131c20124c001280002070001f70001a7c201a60001b6000286c20289c0 15 16) (.X 6 0x108c00103000102800109800279830289c0 36 37 7 (.L 18 0x1030001028000c24000a24000b2400062c20061000071000131c20124c001280002070001f70001a7c201a600019600025642025900 12 16) (.L 14 0x124c00124400074c300710000544300510000610000b18300b24000a2400102800108c00248c3025900 19 18))) = true ∧
    ckA 12 1093 4 8 1 false 42 0x951b9410941b841a9417941a84198413951694139419541b9500950b940084209400843b840a9507950b850a8509850a9407940a840784098406950395069403940954078506850684085402858385018540850 (.X 52 0x18a400189c00187400186c00185c001134000f5c200f34001038000e340005382005100018a4001aa000189c001a98002588002488002388002178002078001f78001874001a7000185000151c001a0000186c000c28001a6400185c00113c001038001648001548001350201348000748001134001034000f34000e34000c20000b20000a2000092000061c2006100002100005100003082001003 15 17 28 (.L 24 0x1aa0001a98001a700025a0202588002398202388000b70300b20002488000c200020902020780015303015480021780016480029842018a4001d5830187400186c00116c20113c0 40 26) (.X 2 0x34f4410113c0 29 24 36 (.X 14 0x1aa0001a98001a64001a70000b70300b20000920000c28000c20001530301548001648001d583018740 13 17 12 (.L 19 0x18a400189c0021a4302178001f9c301f7800207800248030248800238800268c301a98001a64000964300920000a200010283010340011340 41 24) (.L 15 0x1aa0001a980025a02025880023982023880024880020902020780021780029842018a400186c00116c2011340 40 26)) (.L 22 0x1a98001a70001a64002398202388000b70300b20000964300920002488000a20002090202078001028301034001f7800113400277c20189c001b4430186c0018740 38 26))) = true ∧
    ckA 12 1093 4 8 1 true 41 0x951b941b841b851a8519851a9417941a841784198413951694195417851685168418541b9500950b940084209400843b840a95079509850a9407940a8409840695039506940394095402859385118550851 (.X 47 0x139c00135400134800139800227800209820207800217c001f7800187c20185c0011a000139400110000139c00139800217c00249420248c001a8c002278002178002078001f78001d6c001c6c00196820195c00025c00185c001158001354001150001348001140000c28000f34000e34000c24000b24000a240008100007100006100005100003082001003 9 10 30 (.L 10 0x1354001348000754300710000548300510000610000b18300b24000a240 21 19) (.X 7 0x30a241011a0001158001150001140000a40200a240 30 34 3 (.L 18 0x1158001150000f58200f34000c50200c24000e34000b2400083820081000062c20061000071000151c20135400139c00229c2022780 22 17) (.X 1 0x22780 9 11 24 (.L 9 0x1354001348000754300710000548300510000610000b18300b240 21 19) (.L 22 0x139c00135400229c202278000754300710002178000810001c84201c6c000e20300e34001d6c000f340028742011a000163c301158001150000c50200c24000b240 39 19)))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_a300m : ckA 8 5 4 6 1 false 20 0x7510741375137417641754107500642074006433750374076507640754065402658365016540650 (.X 27 0xa4c000a48000a1c000a18000710000610000510000a4c000a48000c3c001138001038000f38000c34000c00000c2c000a1c000a180009140008140007140006140002100006100005100003082001003 5 6 18 (.L 12 0xc3c000c34000f38000934300914001138000714001344200a4c000a1c000a180006140 15 12) (.L 15 0xa4c000a4800114c301138001048301038000f38000c3c000c34000c2c00093430091400082c3008140006140 19 10)) = true := g_3.1
lemma c_a300p : ckA 8 5 4 6 1 true 19 0x751765137517641754165410750064207400643375037407650764075402659365116550651 (.X 26 0xb30000b28000b44000b3c001134000f34000e34000948000900000b44000b3c001038000f38000234000f34000e34000b30000b280009180009140008100007100006100005100003082001003 4 5 19 (.L 12 0xb3c000b30000f380008303008100010380006100012402009480009180009140005100 15 11) (.L 7 0xb30000b280008303008100007283007100005100 12 11)) = true := g_3.2.1
lemma c_a301m : ckA 9 5 4 6 1 false 26 0x7510741874186413751374176417541075006420740064387508650874086403750374076507640754065402658365016540650 (.X 42 0xe2c000e64000e60000e34000d1c000e30000c1c000b18000e28000a18000710000610000510000e6400105c000e6000105800174c00164c001548001448001348000e34001044000e30001000000e2c00103c000e28000d1c000c1c000b18000a180009140008140007140006140002100006100005100003082001003 5 6 18 (.L 17 0x105c00105800104400174c00164c000944300914001348000714001548000d1c001954200e64000e34000e2c000b180006140 23 16) (.L 16 0xe64000e6000156430154800146030144800134800164c00105800104400103c00094430091400083c3008140006140 25 14)) = true := g_3.2.2.1
lemma c_a301p : ckA 9 5 4 6 1 true 25 0x751865176518741864137517641754165410750064207400643875087408640375037407650764075402659365116550651 (.X 38 0xe54000e3c000e34000e5c001758001548000e50001448001640001240001140000c60000e5c000c00000e54000e50001758001548001448001344001244000240001240001140000c2c000e3c000c28000e34000c24000b18000a140009140008100007100006100005100003082001003 4 5 19 (.L 17 0xe54000e3c00154800083c300810001244000610001344000b1800184c200c60000c2c000c28000c24000a140009140005100 21 14) (.L 7 0xe3c000e3400083c3008100007343007100005100 15 14)) = true := g_3.2.2.2.1
lemma c_a302m : ckA 10 261 4 6 1 false 32 0x7519741074196418741864137513741764175419750075096509740064207400643964087508650874086403750374076507640754065402658365016540650 (.X 44 0xf7c000f74000f54000f48000f4c000f38000d1c000c4c200c1c000b18000a38200a18000710000610000510000f7c001178000f74001170001b5c001a5c001958001858001758000f54001150000f4c001100000f48001140000f38000d1c000c1c000b18000a180009140008140007140006140002100006100005100003082001003 5 6 19 (.L 21 0x1178001170001150001b78201b5c001a70201a5c000950300914001758000714001958000d1c001f64200f7c001534300f54000f48000b48200b180006140 30 17) (.L 17 0xf7c000f7400197c301958001874301858001758001a5c001c683011700011500011400009503009140008403008140006140 31 15)) = true := g_3.2.2.2.2.1
lemma c_a302p : ckA 10 261 4 6 1 true 31 0x751965197419641865176518741864137517641754165419750075097400642074006439640875087408640375037407650764075402659365116550651 (.X 40 0xf70000f44000f38000f74000f6c001a74201a6400185400176c20175400194c00154c00144c000d78000f74000d00000f70000f6c001a6400185400175400165000155000024c00154c00144c000d48000f44000d40000f38000d30000b18000a140009140008100007100006100005100003082001003 4 5 19 (.L 21 0xf70000f44001870201854000844300810001550000610001650000b18001e58200d7800122c300d48000d40000d30000a40200a140009302009140005100 28 15) (.L 7 0xf44000f380008443008100007383007100005100 17 15)) = true := g_3.2.2.2.2.2.1
lemma c_a310m : ckA 9 5 4 7 1 false 25 0x851084187413851684138418541085007420840875007438740685038506840384085406750674075402758375017540750 (.X 33 0x914000d60000d5c000d30000530000510000d60000d5c001058001458001548001448001348001044000b1800100000103c000914000d38000b38000638000d30000930000530000b1c000a1c00091c00081c0006100002100005100003082001003 7 9 19 (.L 15 0x1058001044001458000a44300a1c001448000b1c001548000b38001854200d60000d38000d3000093000091c0 22 16) (.L 16 0xd60000d5c00156030154800135c30134800144800145800105800104400103c000a44300a1c00083c30081c00091c0 24 13)) = true := g_3.2.2.2.2.2.2.1
lemma c_a310p : ckA 9 5 4 7 1 true 24 0x85187518741385168418541675167417541085007420840875007438740685038506840384085402759375117550751 (.X 31 0xd38000d30001340000d5400105400103c000a5c000a00001340000d58001158000d5400135400105400144800134800113c00023c00103c000d38000d30000a2c00082c000a240006240008100007100006100005100003082001003 4 6 19 (.L 15 0xd54000d3800135400073830071000134800081000144800082c001750200a5c000a2c000a240006240006100 21 13) (.L 7 0xd38000d300007383007100005303005100006100 14 13)) = true := g_3.2.2.2.2.2.2.2.1
lemma c_a311m : ckA 10 5 4 7 1 false 31 0x851084198419741874138516841384185410850074208400743985097508750984097408740685038506840384085406750674075402758375017540750 (.X 46 0x1278001274001244001238001234000e30000d3000091400053000051000127800147000127400146c001c68001868001b68001958001858001758001244001454001240000b1800140000123800144c00123400091400113c000b3c00103c00063c000e30000930000d30000530000b1c000a1c00091c00081c0006100002100005100003082001003 7 9 19 (.L 20 0x147000146c001454001c68001b68000a54300a1c001868000b1c001858000b3c00195800113c001e64201278001244001238000e3000093000091c0 28 20) (.L 17 0x1278001274001978301958001774301758001858001868001b6800146c00145400144c000a54300a1c00084c30081c00091c0 30 18)) = true := g_3.2.2.2.2.2.2.2.2.1
lemma c_a311p : ckA 10 5 4 7 1 true 30 0x85197518751984197418741385168418541675167417541085007420840074398508750984097408740685038506840384085402759375117550751 (.X 42 0x106800104400103c001064001a6000196000164c001360001348000e74001070000e0000106800106400164c001c6c00146c001a60001660001960001360001754001654001448000248001348000e34001044000e2c00103c000e28000d30000830000b24000624000a240008100007100006100005100003082001003 4 6 19 (.L 20 0x1068001044001a60000744300710001660000810001654000830001754000d30001d5c200e74000e34000e2c000e28000b24000a240006240006100 26 16) (.L 7 0x104400103c00074430071000053c3005100006100 17 16)) = true := g_3.2.2.2.2.2.2.2.2.2.1
lemma c_a312m : ckA 11 517 4 7 1 false 37 0x851a8410841a7419841974187413851684138418541a8500850a840074208400743a7409850a75097508750984097408740685038506840384085406750674075402758375017540750 (.X 48 0x149000148800146400145c00144c000e30000d4c200d3000091400053000051000149000168c001488001684002078001c78001f78001d68001c68001b68001464001660001444000b1800160000145c00165400144c00091400123c000b3c00104420103c00063c000e30000930000d30000530000b1c000a1c00091c00081c0006100002100005100003082001003 7 9 19 (.L 24 0x168c00168400166000208c202078001f84201f78000a60300a1c001c78000b1c001c68000b3c001d6800123c00247420149000194830146400145c000e5c200e3000093000091c0 35 22) (.L 18 0x1490001488001d90301d68001b88301b68001c68001c78001f7800217c301684001660001654000a60300a1c00085430081c00091c0 36 20)) = true := g_3.2.2.2.2.2.2.2.2.2.2.1
lemma c_a312p : ckA 11 517 4 7 1 true 36 0x851a841a741a75197518751984197418741385168418541675167417541a8500850a840074208400743a74098508750984097408740685038506840384085402759375117550751 (.X 44 0x118800114c001140001184001d6c001c84201c6c00195800166c001654000f8c001180000f00001188001184001958001f80201f78001778001d6c00196c001c6c00166c001a60001960001754000254001654000f5000114c000f48001140000f38000d30000830000b24000624000a240008100007100006100005100003082001003 4 6 18 (.L 24 0x118800114c001d88201d6c00074c30071000196c000810001960000830001a60000d30002368200f8c001434300f50000f48000f38000b48200b24000a38200a240006240006100 34 17) (.L 7 0x114c00114000074c3007100005403005100006100 19 17)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a320m : ckA 10 69 4 8 1 false 30 0x95109417941984139516941394195410950084209407950985008437940784098406950395069403940954078506850684085402858385018540850 (.X 35 0xf38001074001070001034000e34000538200510001074001070001468001b6800195800185800175800145400121c00140000144c000f38001044001244000744001034000f34000e34000c20000b20000a2000092000061c2006100002100005100003082001003 8 10 19 (.L 18 0x1468001454001b68000b54300b2000186c201858000c20001958001230301244001d64201074001044001034000f34000a3c200a200 26 20) (.L 17 0x1074001070001974301958001770301758001858001b60301b6800146800145400144c000b54300b2000094c300920000a200 29 16)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a320p : ckA 10 69 4 8 1 true 28 0x951795198517941784198416951395169419541785168516841854109500842094008437940984039506940394095402859385118550851 (.X 33 0xc34000c2c00185c000c58001758000f5c200f38000a6c001a44000a0000185c000c64001a64001164000c58001858001758001548001448001348001044201038000238000f38000c34000c2c000a200009200007100006100005100003082001003 25 12 24 (.L 15 0xa6c000a2000146c30144800092000134800062420061000184c301858000510000c58000b14200c2c000c640 27 10) (.L 17 0xc34000c2c00073430071000052c300510000610000918300920000a20000a6c00146c301448001548001a54301a64000c640 13 12)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a321m : ckA 11 69 4 8 1 false 36 0x9510941a9417941a841984139516941394195410950084209400843a9507950a8509850a9407940a840784098406950395069403940954078506850684085402858385018540850 (.X 48 0x168c00168800165400164400163c001134000f34001038000e3400053820051000168c00188400168800187c002178002078001f78001d68001c68001b6800165400186400164c00141c00180000164400185c00163c001038001548001448001348000748001134001034000f34000e34000c20000b20000a2000092000061c2006100002100005100003082001003 8 10 19 (.L 23 0x188400187c001864002178001f78000b64300b20002078000c20001c80201c68001430301448001d6800154800237420168c001654001644001134001034000a40200a200 33 24) (.L 18 0x168c001688001d8c301d68001b88301b68001c68002070302078001f7800187c00186400185c000b64300b2000095c300920000a200 35 22)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a321p : ckA 11 69 4 8 1 true 41 0x295119510951294119410941a8519851a9417941a84178419841395169413941954178516851684185410950084209400843a95079509850a9407940a8409840695039506940394095402859385118550851 (.X 48 0x128000124c001244001278002070001e70001f74001d7000157420155000289c00109800128800100000128000259000108c001278001f74002284001784002070001f70001e70001d70001b60001a6000196000165c20165000025000155000103c00124c001030001244001028000f34000e34000c24000b24000a240008100007100006100005100003082001003 39 40 7 (.L 23 0x103c001030001028000f34000c24000a24000e34000b2400083820081000062c20061000071000131c20124c001280002070001f70001a7c201a60001b6000286c20289c0 15 16) (.X 6 0x108c00103000102800109800279830289c0 36 37 7 (.L 18 0x1030001028000c24000a24000b2400062c20061000071000131c20124c001280002070001f70001a7c201a600019600025642025900 12 16) (.L 14 0x124c00124400074c300710000544300510000610000b18300b24000a2400102800108c00248c3025900 19 18))) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a322m : ckA 12 1093 4 8 1 false 42 0x951b9410941b841a9417941a84198413951694139419541b9500950b940084209400843b840a9507950b850a8509850a9407940a840784098406950395069403940954078506850684085402858385018540850 (.X 52 0x18a400189c00187400186c00185c001134000f5c200f34001038000e340005382005100018a4001aa000189c001a98002588002488002388002178002078001f78001874001a7000185000151c001a0000186c000c28001a6400185c00113c001038001648001548001350201348000748001134001034000f34000e34000c20000b20000a2000092000061c2006100002100005100003082001003 15 17 28 (.L 24 0x1aa0001a98001a700025a0202588002398202388000b70300b20002488000c200020902020780015303015480021780016480029842018a4001d5830187400186c00116c20113c0 40 26) (.X 2 0x34f4410113c0 29 24 36 (.X 14 0x1aa0001a98001a64001a70000b70300b20000920000c28000c20001530301548001648001d583018740 13 17 12 (.L 19 0x18a400189c0021a4302178001f9c301f7800207800248030248800238800268c301a98001a64000964300920000a200010283010340011340 41 24) (.L 15 0x1aa0001a980025a02025880023982023880024880020902020780021780029842018a400186c00116c2011340 40 26)) (.L 22 0x1a98001a70001a64002398202388000b70300b20000964300920002488000a20002090202078001028301034001f7800113400277c20189c001b4430186c0018740 38 26))) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_a322p : ckA 12 1093 4 8 1 true 41 0x951b941b841b851a8519851a9417941a841784198413951694195417851685168418541b9500950b940084209400843b840a95079509850a9407940a8409840695039506940394095402859385118550851 (.X 47 0x139c00135400134800139800227800209820207800217c001f7800187c20185c0011a000139400110000139c00139800217c00249420248c001a8c002278002178002078001f78001d6c001c6c00196820195c00025c00185c001158001354001150001348001140000c28000f34000e34000c24000b24000a240008100007100006100005100003082001003 9 10 30 (.L 10 0x1354001348000754300710000548300510000610000b18300b24000a240 21 19) (.X 7 0x30a241011a0001158001150001140000a40200a240 30 34 3 (.L 18 0x1158001150000f58200f34000c50200c24000e34000b2400083820081000062c20061000071000151c20135400139c00229c2022780 22 17) (.X 1 0x22780 9 11 24 (.L 9 0x1354001348000754300710000548300510000610000b18300b240 21 19) (.L 22 0x139c00135400229c202278000754300710002178000810001c84201c6c000e20300e34001d6c000f340028742011a000163c301158001150000c50200c24000b240 39 19)))) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_4 :
    ckA 6 0 0 4 2 false 18 0x350154012501510135103418541004033500340054002510250051000402241424004100 (.X 19 0x340001140000a38000f38000d30000920000204000a2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 6 (.L 19 0xa2c000a1c000d2c00091c000634200610000524200510000310000340001140000f44200f38000a38000a1c00092000081c0001202001000 11 10) (.L 18 0x340000310001140000610000f44200f38000d18300d2c000a38000a2c000a1c00091c0006100005242005100003100003000001000 16 3)) = true ∧
    ckA 6 0 0 4 2 true 20 0x34195411350154012501510124154101351054100403350034005400251025005100040224004100 (.X 19 0x248001348000240001140000938000f38000930000d3000081c000928000b2800091800081800071800020c00050c00040c0002000001000 0 1 7 (.L 19 0x928000918000b2800081800052c20050c00042020040c00020c000240001140000f44200f3800093800091800081c00071800011c2001000 10 9) (.L 18 0x24000020c00114000050c000f44200f38000b14300b2800093800092800091800081800050c00042020040c00020c0002000001000 16 2)) = true ∧
    ckA 7 0 0 4 2 false 24 0x650135016401540125015101040365103510641034185410650035006400340054002510250051000402241424004100 (.X 28 0x35c000354001750001650001550001148001348001140001138000f3400112c001124000a20000204001030000f30000e30000d30000b1c000a1c00091c00081c0003100006100005100003000002000001000 0 1 6 (.L 28 0x114000112c001030000b1c000f30000a1c00063c20061000052820051000031000035c00035400175000155000165000135820134800114800114000112c001124000b1c00091c000a2000081c0001202001000 16 17) (.L 24 0x35c000310001750000610001650000f18300f3000135820134800103000114800114000112c001124000b1c00091c000a1c00061000052820051000035c0003100003000001000 23 3)) = true ∧
    ckA 7 0 0 4 2 true 26 0x64113419541165013501640154012501510124154101040365103510541065003500640034005400251025005100040224004100 (.X 27 0x26400025800025000195c00185c00164c00154c00144c000e44001244000e3c00103c000e34000e28000e2000091c000d2c000c2c000a1800091800081800071800020c00050c00040c0002000001000 0 1 6 (.L 28 0xe34000e28000d2c000a18000c2c00091800053020050c00042420040c00020c00025800025000164c00144c00154c001254201244000e44000e34000e28000e20000a1800081800091c00071800011c2001000 13 14) (.L 24 0x25800020c00164c00050c00154c000c14300c2c001254201244000d2c000e44000e34000e28000e20000a1800081800091800050c00042420040c00025800020c0002000001000 22 2)) = true ∧
    ckA 8 64 0 4 2 false 30 0x750174016501350164015401250151017510750004037400651035107410641034185410650035006400340054002510250051000402241424004100 (.X 29 0x374000370001b60001a6000196000135800175800135400133c001034001350001348000a20000204001130001030000e3c200e30000d30000b1c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.L 33 0x1354001350001154201130000b50200b1c001030000a1c000640200610000528200510000310000374000370001b74201b60001970201960001a60001768201758001358001354001350001348000b1c00094820091c000a2000081c0001202001000 21 19) (.L 28 0x374000310001b74201b60000610001a60001018301030001768201758001130001358001544301354001350001348000b50200b1c00094820091c000a1c0006100005282005100003740003100003000001000 29 3)) = true ∧
    ckA 8 64 0 4 2 true 32 0x75017401741164113419541165013501640154012501510124154101751075000403740065103510541065003500640034005400251025005100040224004100 (.X 28 0x27400027c000278001c74201c68001b68001958001858001758000f50001550000f48001348000f44000f40000f3800091c000d2c000c2c000a1800091800081800071800020c00050c00040c0002000001000 0 1 7 (.L 33 0xf44000f40000d44200d2c000a40200a18000c2c00091800053020050c00042420040c00020c00027c00027800197c201958001778201758001858001560201550000f50000f44000f40000f38000a1800083820081800091c00071800011c2001000 17 15) (.L 28 0x27c00020c00197c20195800050c001858000c14300c2c001560201550000d2c000f50001134300f44000f40000f38000a40200a1800083820081800091800050c00042420040c00027c00020c0002000001000 31 2)) = true ∧
    ckA 7 0 1 5 3 false 24 0x461165110621361106116211051246204528652005134610451065103620062036100610621035240520351005105210 (.X 30 0x110c000300000100000d54000d4c00115800175800154800144800134800112000103c00110c001118000408001104000d38001038000f38000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 16 0x115800112000175800081400145c201448000914001548001024301038000d54000d38000d28000c280007302007140 22 17) (.L 19 0xd54000d4c000d28001548001348000b2800144800022c2002000017503017580001000011580011040011200011180008140006140007140 21 13)) = true ∧
    ckA 7 0 1 5 3 true 26 0x45296521461165110621361106116211352505215211051246206520051346104510651036200620361006106210351005105210 (.X 28 0xb4000103c000b54000b40000b4c000e60001960000e5800175800154800144800134800113c00103c000e18000e10000e04000b30000d30000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 10 (.L 16 0xe58000e1800175800060c00145c20144800070c001548000d1c300d30000b54000b30000b20000a2000052820050c0 22 14) (.L 19 0xb54000b4c000b20001548001348000920001448000224200200001750301758000100000e58000e04000e18000e1000060c00040c00050c0 21 11)) = true ∧
    ckA 8 0 1 5 3 false 30 0x761146117511651106213611061162110513051276204620752045286520761046107510451065103620062036100610621035240520351005105210 (.X 39 0x140c00030000010000156400147400155c00146c001d68001c68001b6800195800185800175800154c00142000154400124000140c00153800141800153000040800140400133c00123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 23 0x147400146c001420001d68001b68000814001c6800091400187020185800122430123c00195800133c00156400154c001538001530000e28000c28000d280007342007140 29 20) (.L 21 0x156400155c001530001958001758000c28001858000b28001c60301c6800022c200200001b6800010000146c0014040014200014180008140006140007140 25 21)) = true ∧
    ckA 8 0 1 5 3 true 32 0x75214529652176114611751165110621361106116211352505215211051305127620462065207610461075104510651036200620361006106210351005105210 (.X 36 0x114c00134800116000107c00114c001070001158001068001f74001e74001c64001b64001a6400185400175400165400144800134800113c001018001130001010001128001004000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 10 (.L 23 0x1070001068001018001c64001a6400060c001b6400070c00176c201754000e1c300e34001854000f3400116000113c001130001128000c20000a20000b2000052c20050c0 28 16) (.L 21 0x1160001158001128001854001654000a20001754000920001b5c301b64000224200200001a6400010000106800100400101800101000060c00040c00050c0 24 17)) = true ∧
    ckA 9 128 1 5 3 false 36 0x861185117611461175116511062136110611621186208610051385100512762046208520752045286520761046107510451065103620062036100610621035240520351005105210 (.X 40 0x150c00030000010000177400158c00176c001588002178002078001f78001d68001c68001b6800176400152000174800134000150c00176000151800175800040800150400143c00133c00114820113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 28 0x158c00158800152000218c202178001f88201f78000814002078000914001c80201c6800132430133c001d6800143c001774001950301764001760001758000e60200e28000c58200c28000d280007342007140 35 21) (.L 23 0x177400176c001758001d68001b68000c58200c28001c68000b2800207030207800022c200200001f7800010000227c3015880015040015200015180008140006140007140 29 23)) = true ∧
    ckA 9 128 1 5 3 true 38 0x86118511852175214529652176114611751165110621361106116211352505215211862086100513851005127620462065207610461075104510651036200620361006106210351005105210 (.X 37 0x125800165400126c00108c00125800109400126400109000228c202280002180001f70001e70001d70001b60001a6000196000175400165400125000101800124c001010001244001004000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 10 (.L 28 0x1094001090001018001f94201f70001d90201d7000060c001e7000070c001a78201a60000e1c300e34001b60000f3400126c00143c30125000124c001244000c4c200c20000a44200a20000b2000052c20050c0 37 16) (.L 23 0x126c001264001244001b60001960000a44200a20001a60000920001e68301e70000224200200001d7000010000247430109000100400101800101000060c00040c00050c0 27 18)) = true ∧
    ckA 8 1 2 6 4 false 30 0x73107215721762117314721172173210730063007200622062057305638763006235720562076204730173047201720732046341630462016206320 (.X 31 0x1250000350300300000100000d74000d70001268001b6800195800185800175800125400103c00125000124c000408001244000d38001038000f38000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 13 (.L 18 0x1268001254001b6800085430081400186c201858000914001958001024301038001d64200d74000d38000d28000c280007302007140 26 18) (.L 24 0xd74000d70000d28001974301958001770301758000b2800185800022c200200001b60301b6800010000126800110420124400125400124c00085430081400064c3006140007140 29 13)) = true ∧
    ckA 8 1 2 6 4 true 32 0x7310631072156397631572176211731472117217321463516316321073007200622062057307630062357205620762047301730472017207320462016206320 (.X 29 0xb78001378301348000b7c000b78000b74000f6c001c6c000f64001a64001854001754001654001448001348000f44000f40000f38000b30000d30000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 18 0xf64000f44001a6400064430060c00176820175400070c001854000d1c300d30001f60200b7c000b30000b20000a2000052820050c0 25 15) (.L 24 0xb7c000b74000b2000187c301854001674301654000920001754000224200200001a5c301a64000100000f64000e04200f38000f44000f4000064430060c00044030040c00050c0 31 11)) = true ∧
    ckA 9 1 2 6 4 false 36 0x73107218721572186217621173147211721732107300630072006230622062087305730863056387630872057208620562076204730173047201720732046341630462016206320 (.X 40 0x156000036030030000010000168c00158400168800157c002178002078001f78001d68001c68001b6800164c00156400164400124000156000163800155c00163000040800155000133c00123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 13 (.L 25 0x158400157c001564002178001f78000864300814002078000914001c80201c6800122430123c001d6800133c00237420168c00164c001638001630000e28000c28000d280007342007140 33 21) (.L 26 0x168c001688001630001d8c301d68001b88301b68000c28001c68000b2800207030207800022c200200001f7800010000157c00140420155000156400155c00086430081400065c3006140007140 35 22)) = true ∧
    ckA 9 1 2 6 4 true 38 0x7310631072186315639763187215721862176211731472117217321463516316321073007200623062206208730573076308720572086205620762047301730472017207320462016206320 (.X 37 0x129000169030165400129400118800129000117c00128c001174002280002180001f70001e70001d70001b60001a6000196000175400165400123c00115000123000114c001228001140000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 25 0x117c001174001150001f70001d7000065030060c001e7000070c001a78201a60000e1c300e34001b60000f3400256c20129400123c001230001228000c20000a20000b2000052c20050c0 31 17) (.L 26 0x129400128c001228001b94301b6000198c301960000a20001a60000920001e68301e70000224200200001d7000010000117400100420114000115000114c00065030060c00044c30040c00050c0 37 18)) = true ∧
    ckA 10 257 2 6 4 false 42 0x73197210721962187215721862176211731472117217321973007300630972007200623962006220620873057309630863056387630872057208620562076204730173047201720732046341630462016206320 (.X 41 0x166c00036c3003000001000018a40016a000189c001698002588002488002388002178002078001f7800187400167000184800134000166c00186800166400185c00040800165400143c00133c00114820113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 13 (.L 30 0x16a00016980016700025a020258800239820238800087030081400248800091400209020207800132430133c00217800143c0029842018a4001d5030187400186800185c000e68200e28000c5c200c28000d280007342007140 40 22) (.L 28 0x18a400189c00185c0021a4302178001f9c301f78000c5c200c28002078000b2800248030248800022c20020000238800010000268c3016980015042016540016700016640008703008140006643006140007140 41 24)) = true ∧
    ckA 10 257 2 6 4 true 44 0x7310631972107219621963186315639763187215721862176211731472117217321463516316321973007309720072006239620062206208730573076308720572086205620762047301730472017207320462016206320 (.X 38 0x13a80019a83019600013ac0011980013a80011a40013a000119c00259820258c00248c00227c00217c00207c001e6c001d6c001c6c001a6000196000135c001158001354001150001348001140000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 30 0x11a400119c0011580022a420227c00209c20207c00065830060c00217c00070c001d84201d6c000e1c300e34001e6c000f34002b782013ac00173c30135c001354001348000c54200c20000a48200a20000b2000052c20050c0 41 17) (.L 28 0x13ac0013a0001348001eac301e6c001ca0301c6c000a48200a20001d6c00092000217430217c00022420020000207c00010000278030119c00100420114000115800115000065830060c00045030040c00050c0 43 19)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b000m : ckA 6 0 0 4 2 false 18 0x350154012501510135103418541004033500340054002510250051000402241424004100 (.X 19 0x340001140000a38000f38000d30000920000204000a2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 6 (.L 19 0xa2c000a1c000d2c00091c000634200610000524200510000310000340001140000f44200f38000a38000a1c00092000081c0001202001000 11 10) (.L 18 0x340000310001140000610000f44200f38000d18300d2c000a38000a2c000a1c00091c0006100005242005100003100003000001000 16 3)) = true := g_4.1
lemma c_b000p : ckA 6 0 0 4 2 true 20 0x34195411350154012501510124154101351054100403350034005400251025005100040224004100 (.X 19 0x248001348000240001140000938000f38000930000d3000081c000928000b2800091800081800071800020c00050c00040c0002000001000 0 1 7 (.L 19 0x928000918000b2800081800052c20050c00042020040c00020c000240001140000f44200f3800093800091800081c00071800011c2001000 10 9) (.L 18 0x24000020c00114000050c000f44200f38000b14300b2800093800092800091800081800050c00042020040c00020c0002000001000 16 2)) = true := g_4.2.1
lemma c_b001m : ckA 7 0 0 4 2 false 24 0x650135016401540125015101040365103510641034185410650035006400340054002510250051000402241424004100 (.X 28 0x35c000354001750001650001550001148001348001140001138000f3400112c001124000a20000204001030000f30000e30000d30000b1c000a1c00091c00081c0003100006100005100003000002000001000 0 1 6 (.L 28 0x114000112c001030000b1c000f30000a1c00063c20061000052820051000031000035c00035400175000155000165000135820134800114800114000112c001124000b1c00091c000a2000081c0001202001000 16 17) (.L 24 0x35c000310001750000610001650000f18300f3000135820134800103000114800114000112c001124000b1c00091c000a1c00061000052820051000035c0003100003000001000 23 3)) = true := g_4.2.2.1
lemma c_b001p : ckA 7 0 0 4 2 true 26 0x64113419541165013501640154012501510124154101040365103510541065003500640034005400251025005100040224004100 (.X 27 0x26400025800025000195c00185c00164c00154c00144c000e44001244000e3c00103c000e34000e28000e2000091c000d2c000c2c000a1800091800081800071800020c00050c00040c0002000001000 0 1 6 (.L 28 0xe34000e28000d2c000a18000c2c00091800053020050c00042420040c00020c00025800025000164c00144c00154c001254201244000e44000e34000e28000e20000a1800081800091c00071800011c2001000 13 14) (.L 24 0x25800020c00164c00050c00154c000c14300c2c001254201244000d2c000e44000e34000e28000e20000a1800081800091800050c00042420040c00025800020c0002000001000 22 2)) = true := g_4.2.2.2.1
lemma c_b002m : ckA 8 64 0 4 2 false 30 0x750174016501350164015401250151017510750004037400651035107410641034185410650035006400340054002510250051000402241424004100 (.X 29 0x374000370001b60001a6000196000135800175800135400133c001034001350001348000a20000204001130001030000e3c200e30000d30000b1c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.L 33 0x1354001350001154201130000b50200b1c001030000a1c000640200610000528200510000310000374000370001b74201b60001970201960001a60001768201758001358001354001350001348000b1c00094820091c000a2000081c0001202001000 21 19) (.L 28 0x374000310001b74201b60000610001a60001018301030001768201758001130001358001544301354001350001348000b50200b1c00094820091c000a1c0006100005282005100003740003100003000001000 29 3)) = true := g_4.2.2.2.2.1
lemma c_b002p : ckA 8 64 0 4 2 true 32 0x75017401741164113419541165013501640154012501510124154101751075000403740065103510541065003500640034005400251025005100040224004100 (.X 28 0x27400027c000278001c74201c68001b68001958001858001758000f50001550000f48001348000f44000f40000f3800091c000d2c000c2c000a1800091800081800071800020c00050c00040c0002000001000 0 1 7 (.L 33 0xf44000f40000d44200d2c000a40200a18000c2c00091800053020050c00042420040c00020c00027c00027800197c201958001778201758001858001560201550000f50000f44000f40000f38000a1800083820081800091c00071800011c2001000 17 15) (.L 28 0x27c00020c00197c20195800050c001858000c14300c2c001560201550000d2c000f50001134300f44000f40000f38000a40200a1800083820081800091800050c00042420040c00027c00020c0002000001000 31 2)) = true := g_4.2.2.2.2.2.1
lemma c_b010m : ckA 7 0 1 5 3 false 24 0x461165110621361106116211051246204528652005134610451065103620062036100610621035240520351005105210 (.X 30 0x110c000300000100000d54000d4c00115800175800154800144800134800112000103c00110c001118000408001104000d38001038000f38000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 16 0x115800112000175800081400145c201448000914001548001024301038000d54000d38000d28000c280007302007140 22 17) (.L 19 0xd54000d4c000d28001548001348000b2800144800022c2002000017503017580001000011580011040011200011180008140006140007140 21 13)) = true := g_4.2.2.2.2.2.2.1
lemma c_b010p : ckA 7 0 1 5 3 true 26 0x45296521461165110621361106116211352505215211051246206520051346104510651036200620361006106210351005105210 (.X 28 0xb4000103c000b54000b40000b4c000e60001960000e5800175800154800144800134800113c00103c000e18000e10000e04000b30000d30000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 10 (.L 16 0xe58000e1800175800060c00145c20144800070c001548000d1c300d30000b54000b30000b20000a2000052820050c0 22 14) (.L 19 0xb54000b4c000b20001548001348000920001448000224200200001750301758000100000e58000e04000e18000e1000060c00040c00050c0 21 11)) = true := g_4.2.2.2.2.2.2.2.1
lemma c_b011m : ckA 8 0 1 5 3 false 30 0x761146117511651106213611061162110513051276204620752045286520761046107510451065103620062036100610621035240520351005105210 (.X 39 0x140c00030000010000156400147400155c00146c001d68001c68001b6800195800185800175800154c00142000154400124000140c00153800141800153000040800140400133c00123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 23 0x147400146c001420001d68001b68000814001c6800091400187020185800122430123c00195800133c00156400154c001538001530000e28000c28000d280007342007140 29 20) (.L 21 0x156400155c001530001958001758000c28001858000b28001c60301c6800022c200200001b6800010000146c0014040014200014180008140006140007140 25 21)) = true := g_4.2.2.2.2.2.2.2.2.1
lemma c_b011p : ckA 8 0 1 5 3 true 32 0x75214529652176114611751165110621361106116211352505215211051305127620462065207610461075104510651036200620361006106210351005105210 (.X 36 0x114c00134800116000107c00114c001070001158001068001f74001e74001c64001b64001a6400185400175400165400144800134800113c001018001130001010001128001004000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 10 (.L 23 0x1070001068001018001c64001a6400060c001b6400070c00176c201754000e1c300e34001854000f3400116000113c001130001128000c20000a20000b2000052c20050c0 28 16) (.L 21 0x1160001158001128001854001654000a20001754000920001b5c301b64000224200200001a6400010000106800100400101800101000060c00040c00050c0 24 17)) = true := g_4.2.2.2.2.2.2.2.2.2.1
lemma c_b012m : ckA 9 128 1 5 3 false 36 0x861185117611461175116511062136110611621186208610051385100512762046208520752045286520761046107510451065103620062036100610621035240520351005105210 (.X 40 0x150c00030000010000177400158c00176c001588002178002078001f78001d68001c68001b6800176400152000174800134000150c00176000151800175800040800150400143c00133c00114820113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 28 0x158c00158800152000218c202178001f88201f78000814002078000914001c80201c6800132430133c001d6800143c001774001950301764001760001758000e60200e28000c58200c28000d280007342007140 35 21) (.L 23 0x177400176c001758001d68001b68000c58200c28001c68000b2800207030207800022c200200001f7800010000227c3015880015040015200015180008140006140007140 29 23)) = true := g_4.2.2.2.2.2.2.2.2.2.2.1
lemma c_b012p : ckA 9 128 1 5 3 true 38 0x86118511852175214529652176114611751165110621361106116211352505215211862086100513851005127620462065207610461075104510651036200620361006106210351005105210 (.X 37 0x125800165400126c00108c00125800109400126400109000228c202280002180001f70001e70001d70001b60001a6000196000175400165400125000101800124c001010001244001004000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 10 (.L 28 0x1094001090001018001f94201f70001d90201d7000060c001e7000070c001a78201a60000e1c300e34001b60000f3400126c00143c30125000124c001244000c4c200c20000a44200a20000b2000052c20050c0 37 16) (.L 23 0x126c001264001244001b60001960000a44200a20001a60000920001e68301e70000224200200001d7000010000247430109000100400101800101000060c00040c00050c0 27 18)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b020m : ckA 8 1 2 6 4 false 30 0x73107215721762117314721172173210730063007200622062057305638763006235720562076204730173047201720732046341630462016206320 (.X 31 0x1250000350300300000100000d74000d70001268001b6800195800185800175800125400103c00125000124c000408001244000d38001038000f38000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 13 (.L 18 0x1268001254001b6800085430081400186c201858000914001958001024301038001d64200d74000d38000d28000c280007302007140 26 18) (.L 24 0xd74000d70000d28001974301958001770301758000b2800185800022c200200001b60301b6800010000126800110420124400125400124c00085430081400064c3006140007140 29 13)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b020p : ckA 8 1 2 6 4 true 32 0x7310631072156397631572176211731472117217321463516316321073007200622062057307630062357205620762047301730472017207320462016206320 (.X 29 0xb78001378301348000b7c000b78000b74000f6c001c6c000f64001a64001854001754001654001448001348000f44000f40000f38000b30000d30000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 18 0xf64000f44001a6400064430060c00176820175400070c001854000d1c300d30001f60200b7c000b30000b20000a2000052820050c0 25 15) (.L 24 0xb7c000b74000b2000187c301854001674301654000920001754000224200200001a5c301a64000100000f64000e04200f38000f44000f4000064430060c00044030040c00050c0 31 11)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b021m : ckA 9 1 2 6 4 false 36 0x73107218721572186217621173147211721732107300630072006230622062087305730863056387630872057208620562076204730173047201720732046341630462016206320 (.X 40 0x156000036030030000010000168c00158400168800157c002178002078001f78001d68001c68001b6800164c00156400164400124000156000163800155c00163000040800155000133c00123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 13 (.L 25 0x158400157c001564002178001f78000864300814002078000914001c80201c6800122430123c001d6800133c00237420168c00164c001638001630000e28000c28000d280007342007140 33 21) (.L 26 0x168c001688001630001d8c301d68001b88301b68000c28001c68000b2800207030207800022c200200001f7800010000157c00140420155000156400155c00086430081400065c3006140007140 35 22)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b021p : ckA 9 1 2 6 4 true 38 0x7310631072186315639763187215721862176211731472117217321463516316321073007200623062206208730573076308720572086205620762047301730472017207320462016206320 (.X 37 0x129000169030165400129400118800129000117c00128c001174002280002180001f70001e70001d70001b60001a6000196000175400165400123c00115000123000114c001228001140000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 25 0x117c001174001150001f70001d7000065030060c001e7000070c001a78201a60000e1c300e34001b60000f3400256c20129400123c001230001228000c20000a20000b2000052c20050c0 31 17) (.L 26 0x129400128c001228001b94301b6000198c301960000a20001a60000920001e68301e70000224200200001d7000010000117400100420114000115000114c00065030060c00044c30040c00050c0 37 18)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b022m : ckA 10 257 2 6 4 false 42 0x73197210721962187215721862176211731472117217321973007300630972007200623962006220620873057309630863056387630872057208620562076204730173047201720732046341630462016206320 (.X 41 0x166c00036c3003000001000018a40016a000189c001698002588002488002388002178002078001f7800187400167000184800134000166c00186800166400185c00040800165400143c00133c00114820113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 13 (.L 30 0x16a00016980016700025a020258800239820238800087030081400248800091400209020207800132430133c00217800143c0029842018a4001d5030187400186800185c000e68200e28000c5c200c28000d280007342007140 40 22) (.L 28 0x18a400189c00185c0021a4302178001f9c301f78000c5c200c28002078000b2800248030248800022c20020000238800010000268c3016980015042016540016700016640008703008140006643006140007140 41 24)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b022p : ckA 10 257 2 6 4 true 44 0x7310631972107219621963186315639763187215721862176211731472117217321463516316321973007309720072006239620062206208730573076308720572086205620762047301730472017207320462016206320 (.X 38 0x13a80019a83019600013ac0011980013a80011a40013a000119c00259820258c00248c00227c00217c00207c001e6c001d6c001c6c001a6000196000135c001158001354001150001348001140000f34000e34000c20000b20000a2000092000070c00060c00050c00040c0002000001000 3 5 13 (.L 30 0x11a400119c0011580022a420227c00209c20207c00065830060c00217c00070c001d84201d6c000e1c300e34001e6c000f34002b782013ac00173c30135c001354001348000c54200c20000a48200a20000b2000052c20050c0 41 17) (.L 28 0x13ac0013a0001348001eac301e6c001ca0301c6c000a48200a20001d6c00092000217430217c00022420020000207c00010000278030119c00100420114000115800115000065830060c00045030040c00050c0 43 19)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_5 :
    ckA 7 4 0 5 3 false 19 0x4601650126016101461045186510050346004500650026102600610005022500510035142510 (.X 20 0x444001244000b3c00103c000e34000a2400000c000b30000e30000d30000b20000a200009200004140007140006140004080000080003080001003 2 3 7 (.L 19 0xb30000b20000e30000a2000073820071400062820061400041400044400124400104820103c000b3c000b20000a240009200003242003080 12 11) (.L 18 0x44400041400124400071400104820103c000e1c300e30000b3c000b30000b20000a200007140006282006140004140004080003080 17 4)) = true ∧
    ckA 7 4 0 5 3 true 21 0x451965114601650126016101510146106510050346004500650026102600610005022500510035152511 (.X 20 0x44c00144c000444001244000b3c00103c000b38000038000a24000b30000d30000b20000a200009200004140007140006140004080003080001003 2 3 7 (.L 19 0xb30000b20000d30000a2000073420071400062820061400041400044400124400104820103c000b3c000b20000a240009200003242003080 12 11) (.L 18 0x44400041400124400071400104820103c000d1c300d30000b3c000b30000b20000a200007140006282006140004140004080003080 17 4)) = true ∧
    ckA 8 4 0 5 3 false 25 0x7601460175016501260161010503761046107510451865107600460075004500650026102600610005022500510035142510 (.X 29 0x46000045800185400175400165400124c00144c00124400123c001038001230001228000b2400000c001134001034000f34000e34000c20000b20000a200009200004140007140006140004080000080003080001003 2 3 7 (.L 28 0x1244001230001134000c20001034000b2000074020071400062c20061400041400046000045800185400165400175400145c20144c00124c001244001230001228000c20000a20000b240009200003242003080 17 18) (.L 24 0x46000041400185400071400175400101c30103400145c20144c00113400124c001244001230001228000c20000a20000b2000071400062c2006140004600004140004080003080 24 4)) = true ∧
    ckA 8 4 0 5 3 true 27 0x751145196511760146017501650126016101510105037610461065107600460075004500650026102600610005022500510035152511 (.X 28 0x46800045c000454001a6000196000175000165000155000104800134800104400004400103c001030001028000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001003 2 3 7 (.L 28 0x103c001030000f34000c20000e34000b2000073820071400062c20061400041400045c00045400175000155000165000135820134800104800103c001030001028000c20000a20000b240009200003242003080 15 16) (.L 24 0x45c000414001750000714001650000e1c300e34001358201348000f3400104800103c001030001028000c20000a20000b2000071400062c20061400045c0004140004080003080 23 4)) = true ∧
    ckA 9 132 0 5 3 false 31 0x8601850176014601750165012601610186108600050385007610461085107510451865107600460075004500650026102600610005022500510035142510 (.X 30 0x478000474001c64001b64001a6400145c00185c00145800144000113800145400144c000b2400000c001234001134000f40200f34000e34000c20000b20000a200009200004140007140006140004080000080003080001003 2 3 7 (.L 33 0x1458001454001258201234000c54200c20001134000b2000074420071400062c200614000414000478000474001c78201c64001a74201a64001b6400186c20185c00145c00145800145400144c000c20000a4c200a20000b240009200003242003080 22 20) (.L 28 0x478000414001c78201c64000714001b6400111c30113400186c20185c00123400145c00164830145800145400144c000c54200c20000a4c200a20000b2000071400062c2006140004780004140004080003080 30 4)) = true ∧
    ckA 9 132 0 5 3 true 33 0x860185018511751145196511760146017501650126016101510186108600050385007610461065107600460075004500650026102600610005022500510035152511 (.X 29 0x47800048000047c001d78201d6c001c6c001a5c00195c00185c00115400165400115000005000114c001148001140000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001003 2 3 7 (.L 33 0x114c001148000f4c200f34000c48200c20000e34000b2000073820071400062c20061400041400048000047c001a80201a5c00187c20185c00195c00166420165400115400114c001148001140000c20000a40200a20000b240009200003242003080 19 17) (.L 28 0x480000414001a80201a5c00071400195c000e1c300e34001664201654000f3400115400133c30114c001148001140000c48200c20000a40200a20000b2000071400062c2006140004800004140004080003080 32 4)) = true ∧
    ckA 8 8 1 6 4 false 25 0x5711761107213711071172110612572056287620061357105610761037200720371007107210062036100610621046243620 (.X 31 0x1214000508000308000e58000e5000125c00185c00164c00154c00144c00122400114000121400121c00001000120c000e3c00113c00103c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 10 (.L 16 0x125c00122400185c00091800156020154c000a1800164c00112830113c000e58000e3c000e2c000d2c0008342008180 23 18) (.L 19 0xe58000e50000e2c00164c00144c000c2c00154c00043020040800185430185c00030800125c00120c00122400121c0009180007180008180 22 14)) = true ∧
    ckA 8 8 1 6 4 true 27 0x562976215711761107213711071172110621621106125720762006135710561076103720072037100710721036100610621046253621 (.X 29 0xd48001244000d58000d48000d50001064001a6400105c00185c00164c00154c00144c00004400124400102000101800100c000d38000f38000d28000c28000b280009140008140007140006140004080003080001003 5 7 10 (.L 16 0x105c00102000185c00081400156020154c00091400164c000f24300f38000d58000d38000d28000c280007302007140 23 16) (.L 19 0xd58000d50000d2800164c00144c000b2800154c00042c20040800185430185c00030800105c00100c0010200010180008140006140007140 22 13)) = true ∧
    ckA 9 8 1 6 4 false 31 0x8711571186117611072137110711721106130612872057208620562876208710571086105610761037200720371007107210062036100610621046243620 (.X 40 0x1514000508000308001668001578001660001570001e6c001d6c001c6c001a5c00195c00185c00165000152400164800134400151400163c00151c00163400001000150c001440001340001240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 10 (.L 23 0x1578001570001524001e6c001c6c000918001d6c000a1800197420195c001328301340001a5c00144000166800165000163c001634000f2c000d2c000e2c0008382008180 30 21) (.L 21 0x1668001660001634001a5c00185c000d2c00195c000c2c001d64301d6c000430200408001c6c00030800157000150c00152400151c0009180007180008180 26 22)) = true ∧
    ckA 9 8 1 6 4 true 33 0x862156297621871157118611761107213711071172110621621106130612872057207620871057108610561076103720072037100710721036100610621046253621 (.X 37 0x135400155000136400128000135400127400135c00126c002078001f78001d68001c68001b6800195800185800175800005000155000134400122000133800121800133000120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 10 (.L 23 0x127400126c001220001d68001b68000814001c6800091400187020185800102430103c00195800113c001364001344001338001330000e28000c28000d280007342007140 29 18) (.L 21 0x136400135c001330001958001758000c28001858000b28001c60301c6800042c200408001b6800030800126c00120c0012200012180008140006140007140 25 19)) = true ∧
    ckA 10 264 1 6 4 false 37 0x9711961187115711861176110721371107117211972097100613961006128720572096208620562876208710571086105610761037200720371007107210062036100610621046243620 (.X 41 0x161400050800030800187800169000187000168c00227c00217c00207c001e6c001d6c001c6c00186800162400184c00144400161400186400161c00185c00001000160c00154000144000124c201240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 10 (.L 28 0x169000168c00162400229020227c00208c20207c00091800217c000a18001d84201d6c001428301440001e6c001540001878001a5430186800186400185c000f64200f2c000d5c200d2c000e2c0008382008180 36 22) (.L 23 0x187800187000185c001e6c001c6c000d5c200d2c001d6c000c2c00217430217c00043020040800207c00030800238030168c00160c00162400161c0009180007180008180 30 24)) = true ∧
    ckA 10 264 1 6 4 true 39 0x971196119621862156297621871157118611761107213711071172110621621197209710061396100612872057207620871057108610561076103720072037100710721036100610621046253621 (.X 38 0x146000185c001470001290001460001298001468001294002390202384002284002074001f74001e74001c64001b64001a6400005c00185c00145800122000145400121800144c00120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 10 (.L 28 0x1298001294001220002098202074001e94201e74000814001f74000914001b7c201b6400102430103c001c6400113c00147000164430145800145400144c000e54200e28000c4c200c28000d280007342007140 38 18) (.L 23 0x147000146800144c001c64001a64000c4c200c28001b64000b28001f6c301f7400042c200408001e7400030800257830129400120c0012200012180008140006140007140 28 20)) = true ∧
    ckA 9 17 2 7 5 false 31 0x831082168218721183148211821832108300730082007220720683067388730072368206720872048301830482018208320173047201720732057344730 (.X 32 0x1354000554300508000308000e78000e7400136c001c6c001a5c00195c00185c001358001140001354001350000010001348000e3c00113c00103c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 13 (.L 18 0x136c001358001c6c00095830091800197020195c000a18001a5c00112830113c001e68200e78000e3c000e2c000d2c0008342008180 27 19) (.L 24 0xe78000e74000e2c001a78301a5c00187430185c000c2c00195c000430200408001c64301c6c00030800136c00120c2013480013580013500009583009180007503007180008180 30 14)) = true ∧
    ckA 9 17 2 7 5 true 33 0x83107310821673987316821872118314821182183211731732108300820072207206830873007236820672087204830183048201820832047201720732057354731 (.X 30 0xd7c00157c301550000d80000d7c000d78001170001d70001168001b6800195800185800175800005000155000114c001148001140000d38000f38000d28000c28000b280009140008140007140006140004080003080001003 5 7 13 (.L 18 0x116800114c001b6800084c30081400186c201858000914001958000f24300f38002064200d80000d38000d28000c280007302007140 26 17) (.L 24 0xd80000d78000d28001980301958001778301758000b2800185800042c200408001b60301b6800030800116800100c20114000114c00114800084c3008140006483006140007140 32 13)) = true ∧
    ckA 10 17 2 7 5 false 37 0x831082198216821972187211831482118218321083007300820072307220720983068309730673887309820682097206720872048301830482018208320173047201720732057344730 (.X 41 0x166400056430050800030800179000168800178c00168000227c00217c00207c001e6c001d6c001c6c00175000166800174800134400166400173c001660001734000010001654001440001340001240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 13 (.L 25 0x168800168000166800227c00207c00096830091800217c000a18001d84201d6c001328301340001e6c00144000247820179000175000173c001734000f2c000d2c000e2c0008382008180 34 22) (.L 26 0x179000178c001734001e90301e6c001c8c301c6c000d2c001d6c000c2c00217430217c00043020040800207c00030800168000150c2016540016680016600009683009180007603007180008180 36 23)) = true ∧
    ckA 10 17 2 7 5 true 39 0x83107310821973167398731982168219721872118314821182183211731732108300820072307220720983068308730982068209720672087204830183048201820832047201720732057354731 (.X 38 0x149400189430185c00149800138c001494001380001490001378002384002284002074001f74001e74001c64001b64001a6400005c00185c00144400135800143800135400143000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 13 (.L 25 0x1380001378001358002074001e74000858300814001f74000914001b7c201b6400102430103c001c6400113c002670201498001444001438001430000e28000c28000d280007342007140 32 19) (.L 26 0x1498001490001430001c98301c64001a90301a64000c28001b64000b28001f6c301f7400042c200408001e7400030800137800120c2013480013580013540008583008140006543006140007140 38 20)) = true ∧
    ckA 11 529 2 7 5 false 43 0x831a8210821a72198216821972187211831482118218321a83008300730a82008200723a7200722072098306830a7309730673887309820682097206720872048301830482018208320173047201720732057344730 (.X 42 0x17700005703005080003080019a80017a40019a000179c00268c00258c00248c00227c00217c00207c00197800177400194c00144400177000196c00176800196000001000175800154000144000124c201240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 13 (.L 30 0x17a400179c0017740026a420268c00249c20248c00097430091800258c000a1800219420217c00142830144000227c001540002a882019a8001e5430197800196c001960000f6c200f2c000d60200d2c000e2c0008382008180 41 23) (.L 28 0x19a80019a00019600022a830227c0020a030207c000d60200d2c00217c000c2c00258430258c00043020040800248c00030800279030179c00160c2017580017740017680009743009180007683007180008180 42 25)) = true ∧
    ckA 11 529 2 7 5 true 45 0x8310731a8210821a721a7319731673987319821682197218721183148211821832117317321a8300830a82008200723a72007220720983068308730982068209720672087204830183048201820832047201720732057354731 (.X 39 0x15ac001bac301b680015b000139c0015ac0013a80015a40013a000269c202690002590002380002280002180001f70001e70001d70000068001b6800156400136000155c00135800155000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 13 (.L 30 0x13a80013a00013600023a82023800021a0202180000860300814002280000914001e88201e7000102430103c001f7000113c002c7c2015b000194430156400155c001550000e5c200e28000c50200c28000d280007342007140 42 19) (.L 28 0x15b00015a4001550001fb0301f70001da4301d70000c50200c28001e70000b2800227830228000042c2004080021800003080028843013a000120c2013480013600013580008603008140006583006140007140 44 21)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b100m : ckA 7 4 0 5 3 false 19 0x4601650126016101461045186510050346004500650026102600610005022500510035142510 (.X 20 0x444001244000b3c00103c000e34000a2400000c000b30000e30000d30000b20000a200009200004140007140006140004080000080003080001003 2 3 7 (.L 19 0xb30000b20000e30000a2000073820071400062820061400041400044400124400104820103c000b3c000b20000a240009200003242003080 12 11) (.L 18 0x44400041400124400071400104820103c000e1c300e30000b3c000b30000b20000a200007140006282006140004140004080003080 17 4)) = true := g_5.1
lemma c_b100p : ckA 7 4 0 5 3 true 21 0x451965114601650126016101510146106510050346004500650026102600610005022500510035152511 (.X 20 0x44c00144c000444001244000b3c00103c000b38000038000a24000b30000d30000b20000a200009200004140007140006140004080003080001003 2 3 7 (.L 19 0xb30000b20000d30000a2000073420071400062820061400041400044400124400104820103c000b3c000b20000a240009200003242003080 12 11) (.L 18 0x44400041400124400071400104820103c000d1c300d30000b3c000b30000b20000a200007140006282006140004140004080003080 17 4)) = true := g_5.2.1
lemma c_b101m : ckA 8 4 0 5 3 false 25 0x7601460175016501260161010503761046107510451865107600460075004500650026102600610005022500510035142510 (.X 29 0x46000045800185400175400165400124c00144c00124400123c001038001230001228000b2400000c001134001034000f34000e34000c20000b20000a200009200004140007140006140004080000080003080001003 2 3 7 (.L 28 0x1244001230001134000c20001034000b2000074020071400062c20061400041400046000045800185400165400175400145c20144c00124c001244001230001228000c20000a20000b240009200003242003080 17 18) (.L 24 0x46000041400185400071400175400101c30103400145c20144c00113400124c001244001230001228000c20000a20000b2000071400062c2006140004600004140004080003080 24 4)) = true := g_5.2.2.1
lemma c_b101p : ckA 8 4 0 5 3 true 27 0x751145196511760146017501650126016101510105037610461065107600460075004500650026102600610005022500510035152511 (.X 28 0x46800045c000454001a6000196000175000165000155000104800134800104400004400103c001030001028000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001003 2 3 7 (.L 28 0x103c001030000f34000c20000e34000b2000073820071400062c20061400041400045c00045400175000155000165000135820134800104800103c001030001028000c20000a20000b240009200003242003080 15 16) (.L 24 0x45c000414001750000714001650000e1c300e34001358201348000f3400104800103c001030001028000c20000a20000b2000071400062c20061400045c0004140004080003080 23 4)) = true := g_5.2.2.2.1
lemma c_b102m : ckA 9 132 0 5 3 false 31 0x8601850176014601750165012601610186108600050385007610461085107510451865107600460075004500650026102600610005022500510035142510 (.X 30 0x478000474001c64001b64001a6400145c00185c00145800144000113800145400144c000b2400000c001234001134000f40200f34000e34000c20000b20000a200009200004140007140006140004080000080003080001003 2 3 7 (.L 33 0x1458001454001258201234000c54200c20001134000b2000074420071400062c200614000414000478000474001c78201c64001a74201a64001b6400186c20185c00145c00145800145400144c000c20000a4c200a20000b240009200003242003080 22 20) (.L 28 0x478000414001c78201c64000714001b6400111c30113400186c20185c00123400145c00164830145800145400144c000c54200c20000a4c200a20000b2000071400062c2006140004780004140004080003080 30 4)) = true := g_5.2.2.2.2.1
lemma c_b102p : ckA 9 132 0 5 3 true 33 0x860185018511751145196511760146017501650126016101510186108600050385007610461065107600460075004500650026102600610005022500510035152511 (.X 29 0x47800048000047c001d78201d6c001c6c001a5c00195c00185c00115400165400115000005000114c001148001140000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001003 2 3 7 (.L 33 0x114c001148000f4c200f34000c48200c20000e34000b2000073820071400062c20061400041400048000047c001a80201a5c00187c20185c00195c00166420165400115400114c001148001140000c20000a40200a20000b240009200003242003080 19 17) (.L 28 0x480000414001a80201a5c00071400195c000e1c300e34001664201654000f3400115400133c30114c001148001140000c48200c20000a40200a20000b2000071400062c2006140004800004140004080003080 32 4)) = true := g_5.2.2.2.2.2.1
lemma c_b110m : ckA 8 8 1 6 4 false 25 0x5711761107213711071172110612572056287620061357105610761037200720371007107210062036100610621046243620 (.X 31 0x1214000508000308000e58000e5000125c00185c00164c00154c00144c00122400114000121400121c00001000120c000e3c00113c00103c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 10 (.L 16 0x125c00122400185c00091800156020154c000a1800164c00112830113c000e58000e3c000e2c000d2c0008342008180 23 18) (.L 19 0xe58000e50000e2c00164c00144c000c2c00154c00043020040800185430185c00030800125c00120c00122400121c0009180007180008180 22 14)) = true := g_5.2.2.2.2.2.2.1
lemma c_b110p : ckA 8 8 1 6 4 true 27 0x562976215711761107213711071172110621621106125720762006135710561076103720072037100710721036100610621046253621 (.X 29 0xd48001244000d58000d48000d50001064001a6400105c00185c00164c00154c00144c00004400124400102000101800100c000d38000f38000d28000c28000b280009140008140007140006140004080003080001003 5 7 10 (.L 16 0x105c00102000185c00081400156020154c00091400164c000f24300f38000d58000d38000d28000c280007302007140 23 16) (.L 19 0xd58000d50000d2800164c00144c000b2800154c00042c20040800185430185c00030800105c00100c0010200010180008140006140007140 22 13)) = true := g_5.2.2.2.2.2.2.2.1
lemma c_b111m : ckA 9 8 1 6 4 false 31 0x8711571186117611072137110711721106130612872057208620562876208710571086105610761037200720371007107210062036100610621046243620 (.X 40 0x1514000508000308001668001578001660001570001e6c001d6c001c6c001a5c00195c00185c00165000152400164800134400151400163c00151c00163400001000150c001440001340001240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 10 (.L 23 0x1578001570001524001e6c001c6c000918001d6c000a1800197420195c001328301340001a5c00144000166800165000163c001634000f2c000d2c000e2c0008382008180 30 21) (.L 21 0x1668001660001634001a5c00185c000d2c00195c000c2c001d64301d6c000430200408001c6c00030800157000150c00152400151c0009180007180008180 26 22)) = true := g_5.2.2.2.2.2.2.2.2.1
lemma c_b111p : ckA 9 8 1 6 4 true 33 0x862156297621871157118611761107213711071172110621621106130612872057207620871057108610561076103720072037100710721036100610621046253621 (.X 37 0x135400155000136400128000135400127400135c00126c002078001f78001d68001c68001b6800195800185800175800005000155000134400122000133800121800133000120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 10 (.L 23 0x127400126c001220001d68001b68000814001c6800091400187020185800102430103c00195800113c001364001344001338001330000e28000c28000d280007342007140 29 18) (.L 21 0x136400135c001330001958001758000c28001858000b28001c60301c6800042c200408001b6800030800126c00120c0012200012180008140006140007140 25 19)) = true := g_5.2.2.2.2.2.2.2.2.2.1
lemma c_b112m : ckA 10 264 1 6 4 false 37 0x9711961187115711861176110721371107117211972097100613961006128720572096208620562876208710571086105610761037200720371007107210062036100610621046243620 (.X 41 0x161400050800030800187800169000187000168c00227c00217c00207c001e6c001d6c001c6c00186800162400184c00144400161400186400161c00185c00001000160c00154000144000124c201240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 10 (.L 28 0x169000168c00162400229020227c00208c20207c00091800217c000a18001d84201d6c001428301440001e6c001540001878001a5430186800186400185c000f64200f2c000d5c200d2c000e2c0008382008180 36 22) (.L 23 0x187800187000185c001e6c001c6c000d5c200d2c001d6c000c2c00217430217c00043020040800207c00030800238030168c00160c00162400161c0009180007180008180 30 24)) = true := g_5.2.2.2.2.2.2.2.2.2.2.1
lemma c_b112p : ckA 10 264 1 6 4 true 39 0x971196119621862156297621871157118611761107213711071172110621621197209710061396100612872057207620871057108610561076103720072037100710721036100610621046253621 (.X 38 0x146000185c001470001290001460001298001468001294002390202384002284002074001f74001e74001c64001b64001a6400005c00185c00145800122000145400121800144c00120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 10 (.L 28 0x1298001294001220002098202074001e94201e74000814001f74000914001b7c201b6400102430103c001c6400113c00147000164430145800145400144c000e54200e28000c4c200c28000d280007342007140 38 18) (.L 23 0x147000146800144c001c64001a64000c4c200c28001b64000b28001f6c301f7400042c200408001e7400030800257830129400120c0012200012180008140006140007140 28 20)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b120m : ckA 9 17 2 7 5 false 31 0x831082168218721183148211821832108300730082007220720683067388730072368206720872048301830482018208320173047201720732057344730 (.X 32 0x1354000554300508000308000e78000e7400136c001c6c001a5c00195c00185c001358001140001354001350000010001348000e3c00113c00103c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 13 (.L 18 0x136c001358001c6c00095830091800197020195c000a18001a5c00112830113c001e68200e78000e3c000e2c000d2c0008342008180 27 19) (.L 24 0xe78000e74000e2c001a78301a5c00187430185c000c2c00195c000430200408001c64301c6c00030800136c00120c2013480013580013500009583009180007503007180008180 30 14)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b120p : ckA 9 17 2 7 5 true 33 0x83107310821673987316821872118314821182183211731732108300820072207206830873007236820672087204830183048201820832047201720732057354731 (.X 30 0xd7c00157c301550000d80000d7c000d78001170001d70001168001b6800195800185800175800005000155000114c001148001140000d38000f38000d28000c28000b280009140008140007140006140004080003080001003 5 7 13 (.L 18 0x116800114c001b6800084c30081400186c201858000914001958000f24300f38002064200d80000d38000d28000c280007302007140 26 17) (.L 24 0xd80000d78000d28001980301958001778301758000b2800185800042c200408001b60301b6800030800116800100c20114000114c00114800084c3008140006483006140007140 32 13)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b121m : ckA 10 17 2 7 5 false 37 0x831082198216821972187211831482118218321083007300820072307220720983068309730673887309820682097206720872048301830482018208320173047201720732057344730 (.X 41 0x166400056430050800030800179000168800178c00168000227c00217c00207c001e6c001d6c001c6c00175000166800174800134400166400173c001660001734000010001654001440001340001240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 13 (.L 25 0x168800168000166800227c00207c00096830091800217c000a18001d84201d6c001328301340001e6c00144000247820179000175000173c001734000f2c000d2c000e2c0008382008180 34 22) (.L 26 0x179000178c001734001e90301e6c001c8c301c6c000d2c001d6c000c2c00217430217c00043020040800207c00030800168000150c2016540016680016600009683009180007603007180008180 36 23)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b121p : ckA 10 17 2 7 5 true 39 0x83107310821973167398731982168219721872118314821182183211731732108300820072307220720983068308730982068209720672087204830183048201820832047201720732057354731 (.X 38 0x149400189430185c00149800138c001494001380001490001378002384002284002074001f74001e74001c64001b64001a6400005c00185c00144400135800143800135400143000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 13 (.L 25 0x1380001378001358002074001e74000858300814001f74000914001b7c201b6400102430103c001c6400113c002670201498001444001438001430000e28000c28000d280007342007140 32 19) (.L 26 0x1498001490001430001c98301c64001a90301a64000c28001b64000b28001f6c301f7400042c200408001e7400030800137800120c2013480013580013540008583008140006543006140007140 38 20)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b122m : ckA 11 529 2 7 5 false 43 0x831a8210821a72198216821972187211831482118218321a83008300730a82008200723a7200722072098306830a7309730673887309820682097206720872048301830482018208320173047201720732057344730 (.X 42 0x17700005703005080003080019a80017a40019a000179c00268c00258c00248c00227c00217c00207c00197800177400194c00144400177000196c00176800196000001000175800154000144000124c201240001140000f2c000e2c000d2c000c2c000a180009180008180007180000080005080004080003080001003 6 8 13 (.L 30 0x17a400179c0017740026a420268c00249c20248c00097430091800258c000a1800219420217c00142830144000227c001540002a882019a8001e5430197800196c001960000f6c200f2c000d60200d2c000e2c0008382008180 41 23) (.L 28 0x19a80019a00019600022a830227c0020a030207c000d60200d2c00217c000c2c00258430258c00043020040800248c00030800279030179c00160c2017580017740017680009743009180007683007180008180 42 25)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b122p : ckA 11 529 2 7 5 true 45 0x8310731a8210821a721a7319731673987319821682197218721183148211821832117317321a8300830a82008200723a72007220720983068308730982068209720672087204830183048201820832047201720732057354731 (.X 39 0x15ac001bac301b680015b000139c0015ac0013a80015a40013a000269c202690002590002380002280002180001f70001e70001d70000068001b6800156400136000155c00135800155000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001003 5 7 13 (.L 30 0x13a80013a00013600023a82023800021a0202180000860300814002280000914001e88201e7000102430103c001f7000113c002c7c2015b000194430156400155c001550000e5c200e28000c50200c28000d280007342007140 42 19) (.L 28 0x15b00015a4001550001fb0301f70001da4301d70000c50200c28001e70000b2800227830228000042c2004080021800003080028843013a000120c2013480013600013580008603008140006583006140007140 44 21)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_6 :
    ckA 7 8 0 5 2 false 19 0x4601650126016101461065100503460045006500261026006100050225142500510035184510 (.X 20 0x544001244000c3c00103c000e00000b2800040c000c34000e34000034000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 19 0xc34000c24000e34000b2400083820081800072c20071800051800054400124400104820103c000c3c000c24000b28000a240003282003080 13 12) (.L 18 0x54400051800124400081800104820103c000e20300e34000c3c000c34000c24000b2400081800072c2007180005180005080003080 17 5)) = true ∧
    ckA 7 8 0 5 2 true 21 0x651146016501260161012515510146106510050346004500650026102600610005022500510035194511 (.X 20 0x450000050000448001348000b40001140000b38000f38000a24000b30000d30000b20000a200009200004140007140006140004080003080001002 2 3 7 (.L 19 0xb30000b20000d30000a2000073420071400062820061400041400044800134800114c201140000b40000b20000a240009200003242003080 12 11) (.L 18 0x44800041400134800071400114c201140000d1c300d30000b40000b30000b20000a200007140006282006140004140004080003080 18 4)) = true ∧
    ckA 8 8 0 5 2 false 25 0x7601460175016501260161010503761046107510651076004600750045006500261026006100050225142500510035184510 (.X 29 0x56000055800185400175400165400124c00144c00124400123c00100000123400122c000c2800040c001138001038000f38000038000d24000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 28 0x1244001234001138000d24001038000c2400084020081800073020071800051800056000055800185400165400175400145c20144c00124c00124400123400122c000d24000b24000c28000a240003282003080 17 18) (.L 24 0x56000051800185400081800175400102030103800145c20144c00113800124c00124400123400122c000d24000b24000c240008180007302007180005600005180005080003080 24 5)) = true ∧
    ckA 8 8 0 5 2 true 27 0x751165117601460175016501260161012515510105037610461065107600460075004500650026102600610005022500510035194511 (.X 28 0x468000460000458001a6400006400185400175400165400104c00144c00104400124400103c001030001028000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001002 2 3 7 (.L 28 0x103c001030000f34000c20000e34000b2000073820071400062c20061400041400046000045800185400165400175400145c20144c00104c00103c001030001028000c20000a20000b240009200003242003080 15 16) (.L 24 0x460000414001854000714001754000e1c300e3400145c20144c000f3400104c00103c001030001028000c20000a20000b2000071400062c2006140004600004140004080003080 24 4)) = true ∧
    ckA 9 136 0 5 2 false 31 0x8601850176014601750165012601610186108600050385007610461085107510651076004600750045006500261026006100050225142500510035184510 (.X 30 0x578000574001c64001b64001a6400145c00185c00145800144000110000145400144c000c2800040c001238001138000f40200f38000038000d24000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 33 0x1458001454001258201238000d54200d24001138000c24000844200818000730200718000518000578000574001c78201c64001a74201a64001b6400186c20185c00145c00145800145400144c000d24000b4c200b24000c28000a240003282003080 22 20) (.L 28 0x578000518001c78201c64000818001b6400112030113800186c20185c00123800145c00164830145800145400144c000d54200d24000b4c200b24000c240008180007302007180005780005180005080003080 30 5)) = true ∧
    ckA 9 136 0 5 2 true 33 0x860185018511751165117601460175016501260161012515510186108600050385007610461065107600460075004500650026102600610005022500510035194511 (.X 29 0x47800048000047c001d78201d70000070001b60001a6000196000115800175800115000155000114c001148001140000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001002 2 3 7 (.L 33 0x114c001148000f4c200f34000c48200c20000e34000b2000073820071400062c20061400041400048000047c001b80201b6000197c201960001a6000176820175800115800114c001148001140000c20000a40200a20000b240009200003242003080 19 17) (.L 28 0x480000414001b80201b60000714001a60000e1c300e34001768201758000f3400115800133c30114c001148001140000c48200c20000a40200a20000b2000071400062c2006140004800004140004080003080 32 4)) = true ∧
    ckA 8 16 1 6 3 false 25 0x5711761107213711071172110612572076200613571056107610372007203710071072103624062036100610621046285620 (.X 31 0x1214000508000308000f58000f5000125c00185c00164c00154c00144c00122800110000121400122000061000120c000f40001140000040000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 16 0x125c00122800185c000a1c00156020154c000b1c00164c00112c301140000f58000f40000f30000e3000093820091c0 23 18) (.L 19 0xf58000f50000f3000164c00144c000d3000154c00043420040800185430185c00030800125c00120c001228001220000a1c00081c00091c0 22 15)) = true ∧
    ckA 8 16 1 6 3 true 27 0x762157117611072137110711721136250621621106125720762006135710561076103720072037100710721036100610621046295621 (.X 29 0xd48001244000d5c000d48000d5400106800006800106000196000175000165000155000134400124400102000101800100c000d38000f38000d28000c28000b280009140008140007140006140004080003080001002 5 7 10 (.L 16 0x1060001020001960000814001664201650000914001750000f24300f38000d5c000d38000d28000c280007302007140 24 16) (.L 19 0xd5c000d54000d28001750001550000b2800165000042c20040800195830196000030800106000100c0010200010180008140006140007140 23 13)) = true ∧
    ckA 9 16 1 6 3 false 31 0x8711571186117611072137110711721106130612872057208620762087105710861056107610372007203710071072103624062036100610621046285620 (.X 40 0x1514000508000308001668001578001660001570001e6c001d6c001c6c001a5c00195c00185c00165000152800164800130000151400164000152000163800061000150c001444001344001244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 23 0x1578001570001528001e6c001c6c000a1c001d6c000b1c00197420195c00132c301344001a5c001444001668001650001640001638001030000e30000f3000093c20091c0 30 21) (.L 21 0x1668001660001638001a5c00185c000e3000195c000d30001d64301d6c000434200408001c6c00030800157000150c001528001520000a1c00081c00091c0 26 22)) = true ∧
    ckA 9 16 1 6 3 true 33 0x862176218711571186117611072137110711721136250621621106130612872057207620871057108610561076103720072037100710721036100610621046295621 (.X 37 0x135400155000136800128000135400127800136000127000207c00007c001e6c001d6c001c6c001a5c00195c00185c00165000155000134400122000133800121800133000120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 10 (.L 23 0x1278001270001220001e6c001c6c000814001d6c00091400197420195c00102430103c001a5c00113c001368001344001338001330000e28000c28000d280007342007140 30 18) (.L 21 0x1368001360001330001a5c00185c000c2800195c000b28001d64301d6c00042c200408001c6c00030800127000120c0012200012180008140006140007140 26 19)) = true ∧
    ckA 10 272 1 6 3 false 37 0x9711961187115711861176110721371107117211972097100613961006128720572096208620762087105710861056107610372007203710071072103624062036100610621046285620 (.X 41 0x161400050800030800187800169000187000168c00227c00217c00207c001e6c001d6c001c6c00186800162800184c00140000161400186400162000185c00061000160c00154400144400124c201244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 28 0x169000168c00162800229020227c00208c20207c000a1c00217c000b1c001d84201d6c00142c301444001e6c001544001878001a5430186800186400185c001064201030000e5c200e30000f3000093c20091c0 36 22) (.L 23 0x187800187000185c001e6c001c6c000e5c200e30001d6c000d3000217430217c00043420040800207c00030800238030168c00160c001628001620000a1c00081c00091c0 30 24)) = true ∧
    ckA 10 272 1 6 3 true 39 0x971196119621862176218711571186117611072137110711721136250621621197209710061396100612872057207620871057108610561076103720072037100710721036100610621046295621 (.X 38 0x146000185c00147400129000146000129800146c001294002390202388000088002178002078001f78001d68001c68001b6800195c00185c00145800122000145400121800144c00120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 10 (.L 28 0x1298001294001220002198202178001f94201f78000814002078000914001c80201c6800102430103c001d6800113c00147400164430145800145400144c000e54200e28000c4c200c28000d280007342007140 38 18) (.L 23 0x147400146c00144c001d68001b68000c4c200c28001c68000b2800207030207800042c200408001f7800030800257c30129400120c0012200012180008140006140007140 29 20)) = true ∧
    ckA 9 33 2 7 4 false 31 0x831082168218721183148211821832108300730082007220720683087300723682067208720483018304820182083204734173047201720732057386730 (.X 32 0x1354000554300508000308000f78000f7400136c001c6c001a5c00195c00185c001358001100001354001350000610001348000f40001140000040000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 18 0x136c001358001c6c000a58300a1c00197020195c000b1c001a5c00112c301140001e68200f78000f40000f30000e3000093820091c0 27 19) (.L 24 0xf78000f74000f30001a78301a5c00187430185c000d3000195c000434200408001c64301c6c00030800136c00120c201348001358001350000a58300a1c00085030081c00091c0 30 15)) = true ∧
    ckA 9 33 2 7 4 true 33 0x83107310821873168218721183148211821832147351731732108300820072207206830873007236820672087204830183048201820832047201720732057396731 (.X 30 0xd7c00157c301550000d80000d7c000d7800117400007400116c001c6c001a5c00195c00185c00165000155000114c001148001140000d38000f38000d28000c28000b280009140008140007140006140004080003080001002 5 7 13 (.L 18 0x116c00114c001c6c00084c30081400197020195c000914001a5c000f24300f38002068200d80000d38000d28000c280007302007140 27 17) (.L 24 0xd80000d78000d28001a80301a5c00187830185c000b2800195c00042c200408001c64301c6c00030800116c00100c20114000114c00114800084c3008140006483006140007140 32 13)) = true ∧
    ckA 10 33 2 7 4 false 37 0x831082198216821972187211831482118218321083007300820072307220720983068309730873098206820972067208720483018304820182083204734173047201720732057386730 (.X 41 0x166400056430050800030800179000168800178c00168000227c00217c00207c001e6c001d6c001c6c001750001668001748001300001664001740001660001738000610001654001444001344001244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 25 0x168800168000166800227c00207c000a68300a1c00217c000b1c001d84201d6c00132c301344001e6c001444002478201790001750001740001738001030000e30000f3000093c20091c0 34 22) (.L 26 0x179000178c001738001e90301e6c001c8c301c6c000e30001d6c000d3000217430217c00043420040800207c00030800168000150c201654001668001660000a68300a1c00086030081c00091c0 36 23)) = true ∧
    ckA 10 33 2 7 4 true 39 0x83107310821973187319821682197218721183148211821832147351731732108300820072307220720983068308730982068209720672087204830183048201820832047201720732057396731 (.X 38 0x149400189430185c00149800138c00149400138400149000137c002388000088002178002078001f78001d68001c68001b6800195c00185c00144400135800143800135400143000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 13 (.L 25 0x138400137c001358002178001f78000858300814002078000914001c80201c6800102430103c001d6800113c002674201498001444001438001430000e28000c28000d280007342007140 33 19) (.L 26 0x1498001490001430001d98301d68001b90301b68000c28001c68000b2800207030207800042c200408001f7800030800137c00120c2013480013580013540008583008140006543006140007140 38 20)) = true ∧
    ckA 11 545 2 7 4 false 43 0x831a8210821a72198216821972187211831482118218321a83008300730a82008200723a7200722072098306830a7309730873098206820972067208720483018304820182083204734173047201720732057386730 (.X 42 0x17700005703005080003080019a80017a40019a000179c00268c00258c00248c00227c00217c00207c00197800177400194c00140000177000196c00176800196000061000175800154400144400124c201244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 30 0x17a400179c0017740026a420268c00249c20248c000a74300a1c00258c000b1c00219420217c00142c30144400227c001544002a882019a8001e5430197800196c00196000106c201030000e60200e30000f3000093c20091c0 41 23) (.L 28 0x19a80019a00019600022a830227c0020a030207c000e60200e3000217c000d3000258430258c00043420040800248c00030800279030179c00160c201758001774001768000a74300a1c00086830081c00091c0 42 25)) = true ∧
    ckA 11 545 2 7 4 true 45 0x8310731a8210821a721a7319731873198216821972187211831482118218321473517317321a8300830a82008200723a72007220720983068308730982068209720672087204830183048201820832047201720732057396731 (.X 39 0x15ac001bac301b680015b000139c0015ac0013a80015a40013a000269c202694000094002484002384002284002074001f74001e74001c68001b6800156400136000155c00135800155000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 13 (.L 30 0x13a80013a00013600024a82024840022a0202284000860300814002384000914001f8c201f7400102430103c00207400113c002c802015b000194430156400155c001550000e5c200e28000c50200c28000d280007342007140 42 19) (.L 28 0x15b00015a40015500020b0302074001ea4301e74000c50200c28001f74000b2800237c30238400042c2004080022840003080028883013a000120c2013480013600013580008603008140006583006140007140 44 21)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b200m : ckA 7 8 0 5 2 false 19 0x4601650126016101461065100503460045006500261026006100050225142500510035184510 (.X 20 0x544001244000c3c00103c000e00000b2800040c000c34000e34000034000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 19 0xc34000c24000e34000b2400083820081800072c20071800051800054400124400104820103c000c3c000c24000b28000a240003282003080 13 12) (.L 18 0x54400051800124400081800104820103c000e20300e34000c3c000c34000c24000b2400081800072c2007180005180005080003080 17 5)) = true := g_6.1
lemma c_b200p : ckA 7 8 0 5 2 true 21 0x651146016501260161012515510146106510050346004500650026102600610005022500510035194511 (.X 20 0x450000050000448001348000b40001140000b38000f38000a24000b30000d30000b20000a200009200004140007140006140004080003080001002 2 3 7 (.L 19 0xb30000b20000d30000a2000073420071400062820061400041400044800134800114c201140000b40000b20000a240009200003242003080 12 11) (.L 18 0x44800041400134800071400114c201140000d1c300d30000b40000b30000b20000a200007140006282006140004140004080003080 18 4)) = true := g_6.2.1
lemma c_b201m : ckA 8 8 0 5 2 false 25 0x7601460175016501260161010503761046107510651076004600750045006500261026006100050225142500510035184510 (.X 29 0x56000055800185400175400165400124c00144c00124400123c00100000123400122c000c2800040c001138001038000f38000038000d24000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 28 0x1244001234001138000d24001038000c2400084020081800073020071800051800056000055800185400165400175400145c20144c00124c00124400123400122c000d24000b24000c28000a240003282003080 17 18) (.L 24 0x56000051800185400081800175400102030103800145c20144c00113800124c00124400123400122c000d24000b24000c240008180007302007180005600005180005080003080 24 5)) = true := g_6.2.2.1
lemma c_b201p : ckA 8 8 0 5 2 true 27 0x751165117601460175016501260161012515510105037610461065107600460075004500650026102600610005022500510035194511 (.X 28 0x468000460000458001a6400006400185400175400165400104c00144c00104400124400103c001030001028000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001002 2 3 7 (.L 28 0x103c001030000f34000c20000e34000b2000073820071400062c20061400041400046000045800185400165400175400145c20144c00104c00103c001030001028000c20000a20000b240009200003242003080 15 16) (.L 24 0x460000414001854000714001754000e1c300e3400145c20144c000f3400104c00103c001030001028000c20000a20000b2000071400062c2006140004600004140004080003080 24 4)) = true := g_6.2.2.2.1
lemma c_b202m : ckA 9 136 0 5 2 false 31 0x8601850176014601750165012601610186108600050385007610461085107510651076004600750045006500261026006100050225142500510035184510 (.X 30 0x578000574001c64001b64001a6400145c00185c00145800144000110000145400144c000c2800040c001238001138000f40200f38000038000d24000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 33 0x1458001454001258201238000d54200d24001138000c24000844200818000730200718000518000578000574001c78201c64001a74201a64001b6400186c20185c00145c00145800145400144c000d24000b4c200b24000c28000a240003282003080 22 20) (.L 28 0x578000518001c78201c64000818001b6400112030113800186c20185c00123800145c00164830145800145400144c000d54200d24000b4c200b24000c240008180007302007180005780005180005080003080 30 5)) = true := g_6.2.2.2.2.1
lemma c_b202p : ckA 9 136 0 5 2 true 33 0x860185018511751165117601460175016501260161012515510186108600050385007610461065107600460075004500650026102600610005022500510035194511 (.X 29 0x47800048000047c001d78201d70000070001b60001a6000196000115800175800115000155000114c001148001140000b24000f34000e34000c20000b20000a200009200004140007140006140004080003080001002 2 3 7 (.L 33 0x114c001148000f4c200f34000c48200c20000e34000b2000073820071400062c20061400041400048000047c001b80201b6000197c201960001a6000176820175800115800114c001148001140000c20000a40200a20000b240009200003242003080 19 17) (.L 28 0x480000414001b80201b60000714001a60000e1c300e34001768201758000f3400115800133c30114c001148001140000c48200c20000a40200a20000b2000071400062c2006140004800004140004080003080 32 4)) = true := g_6.2.2.2.2.2.1
lemma c_b210m : ckA 8 16 1 6 3 false 25 0x5711761107213711071172110612572076200613571056107610372007203710071072103624062036100610621046285620 (.X 31 0x1214000508000308000f58000f5000125c00185c00164c00154c00144c00122800110000121400122000061000120c000f40001140000040000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 16 0x125c00122800185c000a1c00156020154c000b1c00164c00112c301140000f58000f40000f30000e3000093820091c0 23 18) (.L 19 0xf58000f50000f3000164c00144c000d3000154c00043420040800185430185c00030800125c00120c001228001220000a1c00081c00091c0 22 15)) = true := g_6.2.2.2.2.2.2.1
lemma c_b210p : ckA 8 16 1 6 3 true 27 0x762157117611072137110711721136250621621106125720762006135710561076103720072037100710721036100610621046295621 (.X 29 0xd48001244000d5c000d48000d5400106800006800106000196000175000165000155000134400124400102000101800100c000d38000f38000d28000c28000b280009140008140007140006140004080003080001002 5 7 10 (.L 16 0x1060001020001960000814001664201650000914001750000f24300f38000d5c000d38000d28000c280007302007140 24 16) (.L 19 0xd5c000d54000d28001750001550000b2800165000042c20040800195830196000030800106000100c0010200010180008140006140007140 23 13)) = true := g_6.2.2.2.2.2.2.2.1
lemma c_b211m : ckA 9 16 1 6 3 false 31 0x8711571186117611072137110711721106130612872057208620762087105710861056107610372007203710071072103624062036100610621046285620 (.X 40 0x1514000508000308001668001578001660001570001e6c001d6c001c6c001a5c00195c00185c00165000152800164800130000151400164000152000163800061000150c001444001344001244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 23 0x1578001570001528001e6c001c6c000a1c001d6c000b1c00197420195c00132c301344001a5c001444001668001650001640001638001030000e30000f3000093c20091c0 30 21) (.L 21 0x1668001660001638001a5c00185c000e3000195c000d30001d64301d6c000434200408001c6c00030800157000150c001528001520000a1c00081c00091c0 26 22)) = true := g_6.2.2.2.2.2.2.2.2.1
lemma c_b211p : ckA 9 16 1 6 3 true 33 0x862176218711571186117611072137110711721136250621621106130612872057207620871057108610561076103720072037100710721036100610621046295621 (.X 37 0x135400155000136800128000135400127800136000127000207c00007c001e6c001d6c001c6c001a5c00195c00185c00165000155000134400122000133800121800133000120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 10 (.L 23 0x1278001270001220001e6c001c6c000814001d6c00091400197420195c00102430103c001a5c00113c001368001344001338001330000e28000c28000d280007342007140 30 18) (.L 21 0x1368001360001330001a5c00185c000c2800195c000b28001d64301d6c00042c200408001c6c00030800127000120c0012200012180008140006140007140 26 19)) = true := g_6.2.2.2.2.2.2.2.2.2.1
lemma c_b212m : ckA 10 272 1 6 3 false 37 0x9711961187115711861176110721371107117211972097100613961006128720572096208620762087105710861056107610372007203710071072103624062036100610621046285620 (.X 41 0x161400050800030800187800169000187000168c00227c00217c00207c001e6c001d6c001c6c00186800162800184c00140000161400186400162000185c00061000160c00154400144400124c201244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 28 0x169000168c00162800229020227c00208c20207c000a1c00217c000b1c001d84201d6c00142c301444001e6c001544001878001a5430186800186400185c001064201030000e5c200e30000f3000093c20091c0 36 22) (.L 23 0x187800187000185c001e6c001c6c000e5c200e30001d6c000d3000217430217c00043420040800207c00030800238030168c00160c001628001620000a1c00081c00091c0 30 24)) = true := g_6.2.2.2.2.2.2.2.2.2.2.1
lemma c_b212p : ckA 10 272 1 6 3 true 39 0x971196119621862176218711571186117611072137110711721136250621621197209710061396100612872057207620871057108610561076103720072037100710721036100610621046295621 (.X 38 0x146000185c00147400129000146000129800146c001294002390202388000088002178002078001f78001d68001c68001b6800195c00185c00145800122000145400121800144c00120c00113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 10 (.L 28 0x1298001294001220002198202178001f94201f78000814002078000914001c80201c6800102430103c001d6800113c00147400164430145800145400144c000e54200e28000c4c200c28000d280007342007140 38 18) (.L 23 0x147400146c00144c001d68001b68000c4c200c28001c68000b2800207030207800042c200408001f7800030800257c30129400120c0012200012180008140006140007140 29 20)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b220m : ckA 9 33 2 7 4 false 31 0x831082168218721183148211821832108300730082007220720683087300723682067208720483018304820182083204734173047201720732057386730 (.X 32 0x1354000554300508000308000f78000f7400136c001c6c001a5c00195c00185c001358001100001354001350000610001348000f40001140000040000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 18 0x136c001358001c6c000a58300a1c00197020195c000b1c001a5c00112c301140001e68200f78000f40000f30000e3000093820091c0 27 19) (.L 24 0xf78000f74000f30001a78301a5c00187430185c000d3000195c000434200408001c64301c6c00030800136c00120c201348001358001350000a58300a1c00085030081c00091c0 30 15)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b220p : ckA 9 33 2 7 4 true 33 0x83107310821873168218721183148211821832147351731732108300820072207206830873007236820672087204830183048201820832047201720732057396731 (.X 30 0xd7c00157c301550000d80000d7c000d7800117400007400116c001c6c001a5c00195c00185c00165000155000114c001148001140000d38000f38000d28000c28000b280009140008140007140006140004080003080001002 5 7 13 (.L 18 0x116c00114c001c6c00084c30081400197020195c000914001a5c000f24300f38002068200d80000d38000d28000c280007302007140 27 17) (.L 24 0xd80000d78000d28001a80301a5c00187830185c000b2800195c00042c200408001c64301c6c00030800116c00100c20114000114c00114800084c3008140006483006140007140 32 13)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b221m : ckA 10 33 2 7 4 false 37 0x831082198216821972187211831482118218321083007300820072307220720983068309730873098206820972067208720483018304820182083204734173047201720732057386730 (.X 41 0x166400056430050800030800179000168800178c00168000227c00217c00207c001e6c001d6c001c6c001750001668001748001300001664001740001660001738000610001654001444001344001244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 25 0x168800168000166800227c00207c000a68300a1c00217c000b1c001d84201d6c00132c301344001e6c001444002478201790001750001740001738001030000e30000f3000093c20091c0 34 22) (.L 26 0x179000178c001738001e90301e6c001c8c301c6c000e30001d6c000d3000217430217c00043420040800207c00030800168000150c201654001668001660000a68300a1c00086030081c00091c0 36 23)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b221p : ckA 10 33 2 7 4 true 39 0x83107310821973187319821682197218721183148211821832147351731732108300820072307220720983068308730982068209720672087204830183048201820832047201720732057396731 (.X 38 0x149400189430185c00149800138c00149400138400149000137c002388000088002178002078001f78001d68001c68001b6800195c00185c00144400135800143800135400143000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 13 (.L 25 0x138400137c001358002178001f78000858300814002078000914001c80201c6800102430103c001d6800113c002674201498001444001438001430000e28000c28000d280007342007140 33 19) (.L 26 0x1498001490001430001d98301d68001b90301b68000c28001c68000b2800207030207800042c200408001f7800030800137c00120c2013480013580013540008583008140006543006140007140 38 20)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b222m : ckA 11 545 2 7 4 false 43 0x831a8210821a72198216821972187211831482118218321a83008300730a82008200723a7200722072098306830a7309730873098206820972067208720483018304820182083204734173047201720732057386730 (.X 42 0x17700005703005080003080019a80017a40019a000179c00268c00258c00248c00227c00217c00207c00197800177400194c00140000177000196c00176800196000061000175800154400144400124c201244000044001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 30 0x17a400179c0017740026a420268c00249c20248c000a74300a1c00258c000b1c00219420217c00142c30144400227c001544002a882019a8001e5430197800196c00196000106c201030000e60200e30000f3000093c20091c0 41 23) (.L 28 0x19a80019a00019600022a830227c0020a030207c000e60200e3000217c000d3000258430258c00043420040800248c00030800279030179c00160c201758001774001768000a74300a1c00086830081c00091c0 42 25)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b222p : ckA 11 545 2 7 4 true 45 0x8310731a8210821a721a7319731873198216821972187211831482118218321473517317321a8300830a82008200723a72007220720983068308730982068209720672087204830183048201820832047201720732057396731 (.X 39 0x15ac001bac301b680015b000139c0015ac0013a80015a40013a000269c202694000094002484002384002284002074001f74001e74001c68001b6800156400136000155c00135800155000134800113c00103c000e28000d28000c28000b280009140008140007140006140004080003080001002 5 7 13 (.L 30 0x13a80013a00013600024a82024840022a0202284000860300814002384000914001f8c201f7400102430103c00207400113c002c802015b000194430156400155c001550000e5c200e28000c50200c28000d280007342007140 42 19) (.L 28 0x15b00015a40015500020b0302074001ea4301e74000c50200c28001f74000b2800237c30238400042c2004080022840003080028883013a000120c2013480013600013580008603008140006583006140007140 44 21)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_7 :
    ckA 8 20 0 6 3 false 20 0x57017601270171015710761006035700560076002710270071000602260061004618561036142610 (.X 21 0x648001348000d40001140000f08000c2c000014000d38000f38000238000d28000c28000b2800061c00091c00081c0006100000100005100003082001003 4 5 7 (.L 19 0xd38000d28000f38000c2800093c20091c00083020081c00061c00064800134800114c201140000d40000d28000c2c000b2800052c2005100 14 13) (.L 18 0x64800061c00134800091c00114c201140000f24300f38000d40000d38000d28000c2800091c00083020081c00061c0006100005100 18 6)) = true ∧
    ckA 8 20 0 6 3 true 22 0x7611570176012701710161015710761006035700560076002710270071000602260061004619561136152611 (.X 21 0x65400025400064c00144c000d44001244000d40000040000c2c000d38000f38000d28000c28000b2800061c00091c00081c0006100005100003082001003 4 5 7 (.L 19 0xd38000d28000f38000c2800093c20091c00083020081c00061c00064c00144c001250201244000d44000d28000c2c000b2800052c2005100 14 13) (.L 18 0x64c00061c00144c00091c001250201244000f24300f38000d44000d38000d28000c2800091c00083020081c00061c0006100005100 19 6)) = true ∧
    ckA 9 20 0 6 3 false 26 0x87015701860176012701710106038710571086107610870057008600560076002710270071000602260061004618561036142610 (.X 30 0x66400065c001958001858001758001350001550001348001340001108001338001330000d2c00001400123c00113c00103c00023c000e28000d28000c28000b2800061c00091c00081c0006100000100005100003082001003 4 5 7 (.L 28 0x134800133800123c000e2800113c000d2800094420091c00083420081c00061c00066400065c001958001758001858001560201550001350001348001338001330000e28000c28000d2c000b2800052c2005100 18 19) (.L 24 0x66400061c00195800091c00185800112430113c00156020155000123c001350001348001338001330000e28000c28000d2800091c00083420081c00066400061c0006100005100 25 6)) = true ∧
    ckA 9 20 0 6 3 true 28 0x8611761187015701860176012701710161010603871057107610870057008600560076002710270071000602260061004619561136152611 (.X 29 0x66c00066400065c001b6800026800195800185800175800125000155000124c00004c001244001238001230000d2c00113c00103c000e28000d28000c28000b2800061c00091c00081c0006100005100003082001003 4 5 7 (.L 28 0x124400123800113c000e2800103c000d2800094020091c00083420081c00061c00066400065c001958001758001858001560201550001250001244001238001230000e28000c28000d2c000b2800052c2005100 17 18) (.L 24 0x66400061c00195800091c00185800102430103c00156020155000113c001250001244001238001230000e28000c28000d2800091c00083420081c00066400061c0006100005100 25 6)) = true ∧
    ckA 10 276 0 6 3 false 32 0x97019601870157018601760127017101971097000603960087105710961086107610870057008600560076002710270071000602260061004618561036142610 (.X 31 0x67c000678001d68001c68001b6800156000196000155c001544001208001558001550000d2c00001400133c00123c00104420103c00023c000e28000d28000c28000b2800061c00091c00081c0006100000100005100003082001003 4 5 7 (.L 33 0x155c00155800135c20133c000e58200e2800123c000d2800094820091c00083420081c00061c00067c000678001d7c201d68001b78201b68001c6800197020196000156000155c001558001550000e28000c50200c28000d2c000b2800052c2005100 23 21) (.L 28 0x67c00061c001d7c201d6800091c001c6800122430123c00197020196000133c00156000174c30155c001558001550000e58200e28000c50200c28000d2800091c00083420081c00067c00061c0006100005100 31 6)) = true ∧
    ckA 10 276 0 6 3 true 34 0x9701960196118611761187015701860176012701710161019710970006039600871057107610870057008600560076002710270071000602260061004619561136152611 (.X 30 0x67c000684000680001e7c201e74000274001c64001b64001a6400135c00185c001358000058001354001350001348000d2c00113c00103c000e28000d28000c28000b2800061c00091c00081c0006100005100003082001003 4 5 7 (.L 33 0x135400135000115420113c000e50200e2800103c000d2800094020091c00083420081c00061c000684000680001c84201c64001a80201a64001b6400186c20185c00135c001354001350001348000e28000c48200c28000d2c000b2800052c2005100 21 19) (.L 28 0x68400061c001c84201c6400091c001b6400102430103c00186c20185c00113c00135c001544301354001350001348000e50200e28000c48200c28000d2800091c00083420081c00068400061c0006100005100 33 6)) = true ∧
    ckA 9 40 1 7 4 false 26 0x68118711082138110811821107126820872007136810671087103820082038100810821007203710071072105728672047243720 (.X 32 0x131c00071000051000105c00105400136000196000175000165000155000132c00120800131c001324000018001314001044001244000244001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 10 (.L 16 0x136000132c001960000b20001664201650000c2000175000123030124400105c001044001034000f34000a3c200a200 24 19) (.L 19 0x105c001054001034001750001550000e3400165000063820061000195830196000051000136000131400132c001324000b20000920000a200 23 16)) = true ∧
    ckA 9 40 1 7 4 true 28 0x8721681187110821381108118211072172110712682087200713681067108710382008203810081082103710071072105729672147253721 (.X 30 0xf5000144c000f60000f50000f5800126c00026c001264001a6400185400175400165400004c00144c001228001220001214000f40001140000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 7 9 10 (.L 16 0x1264001228001a64000a1c001768201754000b1c00185400112c301140000f60000f40000f30000e3000093820091c0 25 18) (.L 19 0xf60000f58000f30001854001654000d30001754000634200610001a5c301a64000510001264001214001228001220000a1c00081c00091c0 24 15)) = true ∧
    ckA 10 40 1 7 4 false 32 0x98116811971187110821381108118211071307129820682097208720981068109710671087103820082038100810821007203710071072105728672047243720 (.X 41 0x161c00071000051000176c00167c001764001674001f70001e70001d70001b60001a6000196000175400162c00174c00140800161c00174400162400173c000018001614001548001448001348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 10 (.L 23 0x167c00167400162c001f70001d70000b20001e70000c20001a78201a60001430301448001b6000154800176c00175400174400173c001134000f34001034000a40200a200 31 22) (.L 21 0x176c00176400173c001b60001960000f34001a60000e34001e68301e70000638200610001d7000051000167400161400162c001624000b20000920000a200 27 23)) = true ∧
    ckA 10 40 1 7 4 true 34 0x9721872198116811971187110821381108118211072172110713071298206820872098106810971067108710382008203810081082103710071072105729672147253721 (.X 38 0x155c00175800156c00148400155c00147c001564001474002180000280001f70001e70001d70001b60001a6000196000005800175800154c001428001540001420001538001414001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 7 9 10 (.L 23 0x147c001474001428001f70001d70000a1c001e70000b1c001a78201a6000122c301244001b6000134400156c00154c001540001538001030000e30000f3000093c20091c0 31 20) (.L 21 0x156c001564001538001b60001960000e30001a60000d30001e68301e70000634200610001d70000510001474001414001428001420000a1c00081c00091c0 27 21)) = true ∧
    ckA 11 552 1 7 4 false 38 0xa811a71198116811971187110821381108118211a820a8100713a710071298206820a72097208720981068109710671087103820082038100810821007203710071072105728672047243720 (.X 42 0x171c00071000051000197c001794001974001790002380002280002180001f70001e70001d7000196c00172c00195000150800171c001968001724001960000018001714001648001548001350201348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 10 (.L 28 0x179400179000172c002394202380002190202180000b20002280000c20001e88201e70001530301548001f7000164800197c001b5830196c001968001960001168201134000f60200f34001034000a40200a200 37 23) (.L 23 0x197c001974001960001f70001d70000f60200f34001e70000e3400227830228000063820061000218000051000248430179000171400172c001724000b20000920000a200 31 25)) = true ∧
    ckA 11 552 1 7 4 true 40 0xa811a711a721972187219811681197118711082138110811821107217211a820a8100713a710071298206820872098106810971067108710382008203810081082103710071072105729672147253721 (.X 39 0x1668001a6400167800149400166800149c00167000149800249420248c00028c00227c00217c00207c001e6c001d6c001c6c000064001a6400166000142800165c001420001654001414001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 7 9 10 (.L 28 0x149c00149800142800229c20227c00209820207c000a1c00217c000b1c001d84201d6c00122c301244001e6c00134400167800184c30166000165c00165400105c201030000e54200e30000f3000093c20091c0 39 20) (.L 23 0x1678001670001654001e6c001c6c000e54200e30001d6c000d3000217430217c00063420061000207c000510002680301498001414001428001420000a1c00081c00091c0 30 22)) = true ∧
    ckA 10 81 2 8 5 false 32 0x9310921792198211931492119219321093008300920082208207930983008237920782098204930193049201920932018304820182083206838783058344830 (.X 33 0x145800075830071000051000107c001078001470001d70001b60001a6000196000145c00120800145800145400001800144c001044001244000244001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 18 0x147000145c001d70000b5c300b20001a74201a60000c20001b60001230301244001f6c20107c001044001034000f34000a3c200a200 28 20) (.L 24 0x107c001078001034001b7c301b60001978301960000e34001a60000638200610001d68301d7000051000147000131420144c00145c001454000b5c300b20000954300920000a200 31 16)) = true ∧
    ckA 10 81 2 8 5 true 34 0x931083109219831792198211931492119219321183183210930092008220820793098300823792078209820493019304920192093204820182083206839783158354831 (.X 31 0xf80001780301758000f84000f80000f7c001378000278001370001d70001b60001a60001960000058001758001354001350001348000f40001140000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 7 9 13 (.L 18 0x1370001354001d70000a54300a1c001a74201a60000b1c001b6000112c30114000216c200f84000f40000f30000e3000093820091c0 28 19) (.L 24 0xf84000f7c000f30001b84301b6000197c301960000d30001a60000634200610001d68301d70000510001370001214201348001354001350000a54300a1c00085030081c00091c0 33 15)) = true ∧
    ckA 11 81 2 8 5 false 38 0x9310921a9217921a82198211931492119219321093008300920082308220820a9307930a8309830a9207920a820782098204930193049201920932018304820182083206838783058344830 (.X 42 0x176800076830071000051000189400178c001890001784002380002280002180001f70001e70001d7000185400176c00184c00140800176800184400176400183c000018001758001548001448001348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 25 0x178c00178400176c002380002180000b6c300b20002280000c20001e88201e70001430301448001f7000154800257c20189400185400184400183c001134000f34001034000a40200a200 35 23) (.L 26 0x189400189000183c001f94301f70001d90301d70000f34001e70000e3400227830228000063820061000218000051000178400161420175800176c001764000b6c300b20000964300920000a200 37 24)) = true ∧
    ckA 11 81 2 8 5 true 40 0x93108310921a8319831a9217921a821982119314921192193211831832109300920082308220820a93079309830a9207920a82078209820493019304920192093204820182083206839783158354831 (.X 39 0x1698001a98301a6400169c00159000169800158800169400158000248c00028c00227c00217c00207c001e6c001d6c001c6c000064001a6400164c00156000164000155c001638001550001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 7 9 13 (.L 25 0x158800158000156000227c00207c000a60300a1c00217c000b1c001d84201d6c00122c301244001e6c00134400277820169c00164c001640001638001030000e30000f3000093c20091c0 34 21) (.L 26 0x169c001694001638001e9c301e6c001c94301c6c000e30001d6c000d3000217430217c00063420061000207c00051000158000141420155000156000155c000a60300a1c00085c30081c00091c0 39 22)) = true ∧
    ckA 12 1105 2 8 5 false 44 0x931b9210921b821a9217921a82198211931492119219321b93009300830b92009200823b82008220820a9307930b830a8309830a9207920a820782098204930193049201920932018304820182083206838783058344830 (.X 43 0x1874000774300710000510001aac0018a8001aa40018a0002790002690002590002380002280002180001a7c001878001a50001508001874001a7000186c001a6400001800185c001648001548001350201348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 30 0x18a80018a00018780027a82027900025a0202590000b78300b20002690000c20002298202280001530301548002380001648002b8c201aac001f58301a7c001a70001a64001170201134000f64200f34001034000a40200a200 42 24) (.L 28 0x1aac001aa4001a640023ac3023800021a4302180000f64200f34002280000e340026883026900006382006100025900005100028943018a000171420185c00187800186c000b78300b2000096c300920000a200 43 26)) = true ∧
    ckA 12 1105 2 8 5 true 46 0x9310831b9210921b821b831a8319831a9217921a8219821193149211921932118318321b9300930b92009200823b82008220820a93079309830a9207920a82078209820493019304920192093204820182083206839783158354831 (.X 41 0x17b0001db0301d700017b40015a00017b00015ac0017a80015a40027a0202798000298002588002488002388002178002078001f78000070001d7000176c001568001764001560001758000f34001550001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 45 23 15 (.L 30 0x176c00176400175800136c201344001064201030000e58200e30001244000f30000b48200b1c00093c20091c000a1c001a282015680015ac0015a40025ac2025880023a4202388002488002090202078002178002d842017b40 27 23) (.X 4 0x17a80017640017580017b40 4 6 13 (.L 29 0x15a40015680015600023a4202388000a68300a1c00086030081c00248800091c002090202078000f24300f30001f78001030002a7c2017a8001940301764001758001030000e58200e30000f34000d300006342006100 41 21) (.X 6 0x15680015600015500005503005100006100 7 9 12 (.L 9 0x1764001758001064201030000e58200e30000f3000093c20091c0 25 23) (.L 7 0x1568001560000a68300a1c00086030081c00091c0 26 21)))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_b300m : ckA 8 20 0 6 3 false 20 0x57017601270171015710761006035700560076002710270071000602260061004618561036142610 (.X 21 0x648001348000d40001140000f08000c2c000014000d38000f38000238000d28000c28000b2800061c00091c00081c0006100000100005100003082001003 4 5 7 (.L 19 0xd38000d28000f38000c2800093c20091c00083020081c00061c00064800134800114c201140000d40000d28000c2c000b2800052c2005100 14 13) (.L 18 0x64800061c00134800091c00114c201140000f24300f38000d40000d38000d28000c2800091c00083020081c00061c0006100005100 18 6)) = true := g_7.1
lemma c_b300p : ckA 8 20 0 6 3 true 22 0x7611570176012701710161015710761006035700560076002710270071000602260061004619561136152611 (.X 21 0x65400025400064c00144c000d44001244000d40000040000c2c000d38000f38000d28000c28000b2800061c00091c00081c0006100005100003082001003 4 5 7 (.L 19 0xd38000d28000f38000c2800093c20091c00083020081c00061c00064c00144c001250201244000d44000d28000c2c000b2800052c2005100 14 13) (.L 18 0x64c00061c00144c00091c001250201244000f24300f38000d44000d38000d28000c2800091c00083020081c00061c0006100005100 19 6)) = true := g_7.2.1
lemma c_b301m : ckA 9 20 0 6 3 false 26 0x87015701860176012701710106038710571086107610870057008600560076002710270071000602260061004618561036142610 (.X 30 0x66400065c001958001858001758001350001550001348001340001108001338001330000d2c00001400123c00113c00103c00023c000e28000d28000c28000b2800061c00091c00081c0006100000100005100003082001003 4 5 7 (.L 28 0x134800133800123c000e2800113c000d2800094420091c00083420081c00061c00066400065c001958001758001858001560201550001350001348001338001330000e28000c28000d2c000b2800052c2005100 18 19) (.L 24 0x66400061c00195800091c00185800112430113c00156020155000123c001350001348001338001330000e28000c28000d2800091c00083420081c00066400061c0006100005100 25 6)) = true := g_7.2.2.1
lemma c_b301p : ckA 9 20 0 6 3 true 28 0x8611761187015701860176012701710161010603871057107610870057008600560076002710270071000602260061004619561136152611 (.X 29 0x66c00066400065c001b6800026800195800185800175800125000155000124c00004c001244001238001230000d2c00113c00103c000e28000d28000c28000b2800061c00091c00081c0006100005100003082001003 4 5 7 (.L 28 0x124400123800113c000e2800103c000d2800094020091c00083420081c00061c00066400065c001958001758001858001560201550001250001244001238001230000e28000c28000d2c000b2800052c2005100 17 18) (.L 24 0x66400061c00195800091c00185800102430103c00156020155000113c001250001244001238001230000e28000c28000d2800091c00083420081c00066400061c0006100005100 25 6)) = true := g_7.2.2.2.1
lemma c_b302m : ckA 10 276 0 6 3 false 32 0x97019601870157018601760127017101971097000603960087105710961086107610870057008600560076002710270071000602260061004618561036142610 (.X 31 0x67c000678001d68001c68001b6800156000196000155c001544001208001558001550000d2c00001400133c00123c00104420103c00023c000e28000d28000c28000b2800061c00091c00081c0006100000100005100003082001003 4 5 7 (.L 33 0x155c00155800135c20133c000e58200e2800123c000d2800094820091c00083420081c00061c00067c000678001d7c201d68001b78201b68001c6800197020196000156000155c001558001550000e28000c50200c28000d2c000b2800052c2005100 23 21) (.L 28 0x67c00061c001d7c201d6800091c001c6800122430123c00197020196000133c00156000174c30155c001558001550000e58200e28000c50200c28000d2800091c00083420081c00067c00061c0006100005100 31 6)) = true := g_7.2.2.2.2.1
lemma c_b302p : ckA 10 276 0 6 3 true 34 0x9701960196118611761187015701860176012701710161019710970006039600871057107610870057008600560076002710270071000602260061004619561136152611 (.X 30 0x67c000684000680001e7c201e74000274001c64001b64001a6400135c00185c001358000058001354001350001348000d2c00113c00103c000e28000d28000c28000b2800061c00091c00081c0006100005100003082001003 4 5 7 (.L 33 0x135400135000115420113c000e50200e2800103c000d2800094020091c00083420081c00061c000684000680001c84201c64001a80201a64001b6400186c20185c00135c001354001350001348000e28000c48200c28000d2c000b2800052c2005100 21 19) (.L 28 0x68400061c001c84201c6400091c001b6400102430103c00186c20185c00113c00135c001544301354001350001348000e50200e28000c48200c28000d2800091c00083420081c00068400061c0006100005100 33 6)) = true := g_7.2.2.2.2.2.1
lemma c_b310m : ckA 9 40 1 7 4 false 26 0x68118711082138110811821107126820872007136810671087103820082038100810821007203710071072105728672047243720 (.X 32 0x131c00071000051000105c00105400136000196000175000165000155000132c00120800131c001324000018001314001044001244000244001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 10 (.L 16 0x136000132c001960000b20001664201650000c2000175000123030124400105c001044001034000f34000a3c200a200 24 19) (.L 19 0x105c001054001034001750001550000e3400165000063820061000195830196000051000136000131400132c001324000b20000920000a200 23 16)) = true := g_7.2.2.2.2.2.2.1
lemma c_b310p : ckA 9 40 1 7 4 true 28 0x8721681187110821381108118211072172110712682087200713681067108710382008203810081082103710071072105729672147253721 (.X 30 0xf5000144c000f60000f50000f5800126c00026c001264001a6400185400175400165400004c00144c001228001220001214000f40001140000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 7 9 10 (.L 16 0x1264001228001a64000a1c001768201754000b1c00185400112c301140000f60000f40000f30000e3000093820091c0 25 18) (.L 19 0xf60000f58000f30001854001654000d30001754000634200610001a5c301a64000510001264001214001228001220000a1c00081c00091c0 24 15)) = true := g_7.2.2.2.2.2.2.2.1
lemma c_b311m : ckA 10 40 1 7 4 false 32 0x98116811971187110821381108118211071307129820682097208720981068109710671087103820082038100810821007203710071072105728672047243720 (.X 41 0x161c00071000051000176c00167c001764001674001f70001e70001d70001b60001a6000196000175400162c00174c00140800161c00174400162400173c000018001614001548001448001348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 10 (.L 23 0x167c00167400162c001f70001d70000b20001e70000c20001a78201a60001430301448001b6000154800176c00175400174400173c001134000f34001034000a40200a200 31 22) (.L 21 0x176c00176400173c001b60001960000f34001a60000e34001e68301e70000638200610001d7000051000167400161400162c001624000b20000920000a200 27 23)) = true := g_7.2.2.2.2.2.2.2.2.1
lemma c_b311p : ckA 10 40 1 7 4 true 34 0x9721872198116811971187110821381108118211072172110713071298206820872098106810971067108710382008203810081082103710071072105729672147253721 (.X 38 0x155c00175800156c00148400155c00147c001564001474002180000280001f70001e70001d70001b60001a6000196000005800175800154c001428001540001420001538001414001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 7 9 10 (.L 23 0x147c001474001428001f70001d70000a1c001e70000b1c001a78201a6000122c301244001b6000134400156c00154c001540001538001030000e30000f3000093c20091c0 31 20) (.L 21 0x156c001564001538001b60001960000e30001a60000d30001e68301e70000634200610001d70000510001474001414001428001420000a1c00081c00091c0 27 21)) = true := g_7.2.2.2.2.2.2.2.2.2.1
lemma c_b312m : ckA 11 552 1 7 4 false 38 0xa811a71198116811971187110821381108118211a820a8100713a710071298206820a72097208720981068109710671087103820082038100810821007203710071072105728672047243720 (.X 42 0x171c00071000051000197c001794001974001790002380002280002180001f70001e70001d7000196c00172c00195000150800171c001968001724001960000018001714001648001548001350201348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 10 (.L 28 0x179400179000172c002394202380002190202180000b20002280000c20001e88201e70001530301548001f7000164800197c001b5830196c001968001960001168201134000f60200f34001034000a40200a200 37 23) (.L 23 0x197c001974001960001f70001d70000f60200f34001e70000e3400227830228000063820061000218000051000248430179000171400172c001724000b20000920000a200 31 25)) = true := g_7.2.2.2.2.2.2.2.2.2.2.1
lemma c_b312p : ckA 11 552 1 7 4 true 40 0xa811a711a721972187219811681197118711082138110811821107217211a820a8100713a710071298206820872098106810971067108710382008203810081082103710071072105729672147253721 (.X 39 0x1668001a6400167800149400166800149c00167000149800249420248c00028c00227c00217c00207c001e6c001d6c001c6c000064001a6400166000142800165c001420001654001414001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 7 9 10 (.L 28 0x149c00149800142800229c20227c00209820207c000a1c00217c000b1c001d84201d6c00122c301244001e6c00134400167800184c30166000165c00165400105c201030000e54200e30000f3000093c20091c0 39 20) (.L 23 0x1678001670001654001e6c001c6c000e54200e30001d6c000d3000217430217c00063420061000207c000510002680301498001414001428001420000a1c00081c00091c0 30 22)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b320m : ckA 10 81 2 8 5 false 32 0x9310921792198211931492119219321093008300920082208207930983008237920782098204930193049201920932018304820182083206838783058344830 (.X 33 0x145800075830071000051000107c001078001470001d70001b60001a6000196000145c00120800145800145400001800144c001044001244000244001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 18 0x147000145c001d70000b5c300b20001a74201a60000c20001b60001230301244001f6c20107c001044001034000f34000a3c200a200 28 20) (.L 24 0x107c001078001034001b7c301b60001978301960000e34001a60000638200610001d68301d7000051000147000131420144c00145c001454000b5c300b20000954300920000a200 31 16)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b320p : ckA 10 81 2 8 5 true 34 0x931083109219831792198211931492119219321183183210930092008220820793098300823792078209820493019304920192093204820182083206839783158354831 (.X 31 0xf80001780301758000f84000f80000f7c001378000278001370001d70001b60001a60001960000058001758001354001350001348000f40001140000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 7 9 13 (.L 18 0x1370001354001d70000a54300a1c001a74201a60000b1c001b6000112c30114000216c200f84000f40000f30000e3000093820091c0 28 19) (.L 24 0xf84000f7c000f30001b84301b6000197c301960000d30001a60000634200610001d68301d70000510001370001214201348001354001350000a54300a1c00085030081c00091c0 33 15)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b321m : ckA 11 81 2 8 5 false 38 0x9310921a9217921a82198211931492119219321093008300920082308220820a9307930a8309830a9207920a820782098204930193049201920932018304820182083206838783058344830 (.X 42 0x176800076830071000051000189400178c001890001784002380002280002180001f70001e70001d7000185400176c00184c00140800176800184400176400183c000018001758001548001448001348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 25 0x178c00178400176c002380002180000b6c300b20002280000c20001e88201e70001430301448001f7000154800257c20189400185400184400183c001134000f34001034000a40200a200 35 23) (.L 26 0x189400189000183c001f94301f70001d90301d70000f34001e70000e3400227830228000063820061000218000051000178400161420175800176c001764000b6c300b20000964300920000a200 37 24)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b321p : ckA 11 81 2 8 5 true 40 0x93108310921a8319831a9217921a821982119314921192193211831832109300920082308220820a93079309830a9207920a82078209820493019304920192093204820182083206839783158354831 (.X 39 0x1698001a98301a6400169c00159000169800158800169400158000248c00028c00227c00217c00207c001e6c001d6c001c6c000064001a6400164c00156000164000155c001638001550001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 7 9 13 (.L 25 0x158800158000156000227c00207c000a60300a1c00217c000b1c001d84201d6c00122c301244001e6c00134400277820169c00164c001640001638001030000e30000f3000093c20091c0 34 21) (.L 26 0x169c001694001638001e9c301e6c001c94301c6c000e30001d6c000d3000217430217c00063420061000207c00051000158000141420155000156000155c000a60300a1c00085c30081c00091c0 39 22)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b322m : ckA 12 1105 2 8 5 false 44 0x931b9210921b821a9217921a82198211931492119219321b93009300830b92009200823b82008220820a9307930b830a8309830a9207920a820782098204930193049201920932018304820182083206838783058344830 (.X 43 0x1874000774300710000510001aac0018a8001aa40018a0002790002690002590002380002280002180001a7c001878001a50001508001874001a7000186c001a6400001800185c001648001548001350201348000248001134001034000f34000e34000c20000b20000a200009200000100007100006100005100003082001003 8 10 13 (.L 30 0x18a80018a00018780027a82027900025a0202590000b78300b20002690000c20002298202280001530301548002380001648002b8c201aac001f58301a7c001a70001a64001170201134000f64200f34001034000a40200a200 42 24) (.L 28 0x1aac001aa4001a640023ac3023800021a4302180000f64200f34002280000e340026883026900006382006100025900005100028943018a000171420185c00187800186c000b78300b2000096c300920000a200 43 26)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_b322p : ckA 12 1105 2 8 5 true 46 0x9310831b9210921b821b831a8319831a9217921a8219821193149211921932118318321b9300930b92009200823b82008220820a93079309830a9207920a82078209820493019304920192093204820182083206839783158354831 (.X 41 0x17b0001db0301d700017b40015a00017b00015ac0017a80015a40027a0202798000298002588002488002388002178002078001f78000070001d7000176c001568001764001560001758000f34001550001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006100005100003082001003 45 23 15 (.L 30 0x176c00176400175800136c201344001064201030000e58200e30001244000f30000b48200b1c00093c20091c000a1c001a282015680015ac0015a40025ac2025880023a4202388002488002090202078002178002d842017b40 27 23) (.X 4 0x17a80017640017580017b40 4 6 13 (.L 29 0x15a40015680015600023a4202388000a68300a1c00086030081c00248800091c002090202078000f24300f30001f78001030002a7c2017a8001940301764001758001030000e58200e30000f34000d300006342006100 41 21) (.X 6 0x15680015600015500005503005100006100 7 9 12 (.L 9 0x1764001758001064201030000e58200e30000f3000093c20091c0 25 23) (.L 7 0x1568001560000a68300a1c00086030081c00091c0 26 21)))) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_8 :
    ckA 6 0 0 2 4 false 18 0x530152014301420132013101521853000203520042144300420032103100020232002100 (.X 25 0x24400024000040400020c00040c000200000400000244000240000f34000e34000930000d3000092c00092800092000071000060400050400040400020c00040c00010c0002000001000 3 1 7 (.L 15 0x244000240000f44200f34000e40200e34000d3000093000092800092000062820060400052020050400010c0 17 2) (.L 12 0x930000920000d30000520200504000e3400010000103830024000020000020c00010c0 12 9)) = true ∧
    ckA 6 0 0 2 4 true 17 0x52195201421542013211320131012101530002035200430042003100020232002100 (.X 24 0x720000718000c2c000728000c28000724000c2400024000023c000e30000d2c000c2c000728000c28000b2800072400072000071800050400040400020c00010c0002000001000 3 1 7 (.L 7 0x72000071800052020050400041820040400010c0 8 7) (.L 12 0x728000718000b28000418200404000d2c000100000f3430023c00020000020c00010c0 10 7)) = true ∧
    ckA 7 0 0 3 5 false 23 0x64016301540153014301240141016318640003036300531443105400530043002410240041000302231023003100 (.X 33 0x358000354000300000204000200000228000310000610000358000354001448001148001348000d40001140000d3c000d38000614000d30000204000628000b2800022800091c00051c00081c00011c0003100006100005100003000002000001000 0 1 6 (.L 14 0x358000354001458201448001354201348001148001140000d40000d3000083020081c00011c0001000 22 3) (.L 17 0xd40000d38000d3000114000093820091c00083020081c00114800051c0014480005100016503003580003100003000001000 16 13)) = true ∧
    ckA 7 0 0 3 5 true 22 0x6319630153154311530143012411240141012311310164000303630054005300430024004100030223003100 (.X 31 0x92800092000092c000c2c000c48000934000f34000254000f38000250000f48001348000c48000e40001140000934000f34000e3400092c000c2c00092800092000040400071400041400061400011400020c00040c0002000001000 0 1 6 (.L 19 0x25000020c00115020114000040c000e40000414000e34000714000934000a1c3009280009200007140006202006140004040001140001000 20 2) (.L 11 0x92800092000072820071400062020061400041400040c00020c0002000001000 10 9)) = true ∧
    ckA 8 4 0 4 6 false 28 0x7501740165013501640154012501510174187500040374003510641434105410650035006400340054002510250051000402241024004100 (.X 35 0x36c000368000300000204000200000d08300d3000031000061000036c00036800195800185800175800115000155000114c001148000614001140000204000f18300f30000e30000d30000b1c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.L 16 0x36c00036800196c20195800176820175800185800156020155000115000114000094020091c00081c0001202001000 27 3) (.L 19 0x1150001148001140001550000b48200b1c00094020091c001854301858000a1c001958000528200510001b6430036c0003100003000001000 20 17)) = true ∧
    ckA 8 4 0 4 6 true 27 0x741974013511641534115411350164015401251125015101241141017500040374006500350064003400540025005100040224004100 (.X 33 0xb30000b28000b34000e34001638301654000b3c00113c000268001140000264001844301854001754001654001448001348000b3c00113c00103c000b34000e34000b30000b2800081800091400081400071400061400020c00040c0002000001000 0 1 7 (.L 22 0x26400020c00136420134800040c00144800081030081400105020103c000914000b3c000c24300b30000b280009140007282007140008180006140001182001000 25 2) (.L 12 0xb30000b2800093020091400072820071400081400042020040c00020c0002000001000 12 11)) = true ∧
    ckA 7 0 1 3 5 false 24 0x641163115411531104210411431142116328641003136310031253245410531004200410432042100320031043103210 (.X 40 0xb18000b08000b5c000b58000b1c000710000b0c000300000610000200000504000510000500000d4c000b5c000d48000b58001544001444001340001240001140000b1c000d3c000b0c000d38000b18000d30000b08000a140009040008040005040007100006100005100001100003000002000001000 4 1 10 (.L 16 0xb5c000b5800155c201544001458201444001140001340000d4c000d38000d300009382009040008302008040001100 23 11) (.L 17 0xd4c000d48000d30001340001240000830200804001140000100001444000200001650300b58000b08000b180006100001100 19 13)) = true ∧
    ckA 7 0 1 3 5 true 23 0x63296311532553110421041143214311421103213211641003136310031254105310042004104210031043103210 (.X 36 0xa44000a2c000a24000a48001238000a34000d3000113800103c001038001030000a48000858000a34000a4400085400144000133c00103c001238001138001038000f38000d30000814000a2c000810000a2400080800070400060400050c00040c00010c0002000001000 3 1 9 (.L 7 0xa2c000a2400072c20070400062420060400010c0 11 10) (.L 17 0xa44000a24001138000624200604000f3800010000133c00020000154c30085400080800081400081000050c00040c00010c0 17 10)) = true ∧
    ckA 8 0 1 4 6 false 29 0x75117411651164115411052135110511521174287510041374100412642454206510641054103520052035100510521034200420341004104210 (.X 48 0xf70000f6c000f18000f04000f0c000300000100000408000400000f2000081400061400091400043400115c000f70001154000f6c001a60001660001960001750001650001550000f2000114c000f0c00114800091c000f18001140000408000f04000934000e34000434000c28000728000b280002280009140008140007140006140004000003000002000001000 5 7 10 (.L 18 0xf70000f6c001a70201a6000196c20196000166000165000175000115c001148001140000c48200c28000b40200b280007280007140 28 15) (.L 19 0x115c001154001140001750001550000b40200b28001650000228001660000200001960000100001b64300f6c000f04000f180006140007140 23 17)) = true ∧
    ckA 8 0 1 4 6 true 28 0x7429741164255421641154113521052135110511521134210421421175100413741004126510641054100520351005105210341004104210 (.X 42 0xc48000c34000c2c000c3c000f38001038000c50001444001244001544001060000c50000a6c000c3c00154c000c48000a68001560001960001060001358001758001544001444001344001244001038000f38000a18000c34000a10000c2c000a0400091c00051c00081c00021c00060c00050c00040c0002000001000 3 5 10 (.L 8 0xc34000c2c00093420091c00082c20081c00051c00050c0 13 12) (.L 19 0xc48000c2c00124400082c20081c00134400021c001358000200001758000100001a5c300a68000a04000a18000a1000060c00040c00050c0 18 12)) = true ∧
    ckA 9 8 1 5 7 false 34 0x8611851176114611751165110621361106116211852886100513851005124620752445206520761046107510451065103620062036100610621035200520351005105210 (.X 50 0x138400138000131800130400130c00030000010000040800040000132000081400061400091400101030103c00156c001384001564001380001f70001e70001d70001b60001a6000196000132000155c00130c00155800091c00131800155000040800130400122430123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 20 0x1384001380001f84201f70001d80201d70001e70001a78201a60001b6000156c001558001550000e58200e28000c50200c28000d280007342007140 33 19) (.L 21 0x156c001564001550001b60001960000c50200c28001a60000b28001e68301e7000022c200200001d700001000020743013800013040013180006140007140 27 21)) = true ∧
    ckA 9 8 1 5 7 true 33 0x852985114621752545216521461175116511362106213611061162113521052152118610051385100512761046107510451065100620361006106210351005105210 (.X 44 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001c48301c6c000e58000c80000e44001754000e50000c7c001e5c301e6c001d6c001c6c001a6000196000174c00164c00154c00144c001240001140000c18000e3c000c10000e34000c04000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 10 (.L 9 0xe3c000e34000b3c200b1c00093420091c000a1c00052820050c0 15 14) (.L 21 0xe50000e3400144c00093420091c00154c00081c001a54301a60000220200200001960000100001f64300c7c000c04000c18000c1000060c00040c00050c0 20 14)) = true ∧
    ckA 8 1 2 4 6 false 30 0x53175210521742165216421153115215421532105307438043075200520042374200422042064346520642015301520543053201430142054204320 (.X 42 0xc70000c68000c3c000c2c000c4c000c4400074c300710000610000344300300000200000504000510000500000e74000c70000e6c000c68001954001854001750001650001550000c4c000e48000c44000e40000c3c000e34000c2c000a140009040008040005040007100006100005100001100003000002000001000 4 1 13 (.L 17 0xc70000c68001970201954001868201854001550001750001d5c200e74000e40000e340009402009040008342008040001100 28 12) (.L 21 0xe74000e6c000e3400177430175000166c301650000834200804001550000100001854000200001a60300c68000b08200c2c000c3c00063c3006100001100 29 14)) = true ∧
    ckA 8 1 2 4 6 true 29 0x5317439043105217421643564211531152154315421532114314321053075200520042374200422042065206420153015205320142054204320 (.X 38 0xb64000b34000b28000b70000b6800157030154400144400106830103c00134800134400133c000b7000096c000b68000b6400096000174c00164800134800154400144400134400124400103c000938000b34000930000b2800092000070400060400050c00040c00010c0002000001000 3 1 13 (.L 7 0xb34000b2800073420070400062820060400010c0 13 11) (.L 21 0xb64000b2800146430144400062820060400124400010000164800020000185830096000080820092000093800093000053830050c00043030040c00010c0 25 11)) = true ∧
    ckA 9 1 2 5 7 false 35 0x6318621062185217621752165211631462116216321063085380530862006200523852005220520753465307620752065204630163046201620632045301530452015205320 (.X 50 0x108400107c00104c00103c00105400105c00035430030000010000085c30081400061400040800040000091400043400128800108400128000107c001e70001a70001d70001b60001a6000196000105c00125800105400125000091c00104c00124400040800103c000934000e34000434000c28000728000b280002280009140008140007140006140004000003000002000001000 5 7 13 (.L 19 0x108400107c001e84201e70001d7c201d70001a70001a60001b6000226c201288001250001244000c50200c28000b44200b280007280007140 33 16) (.L 23 0x1288001280001244001b88301b60001980301960000b44200b28001a60000228001a70000200001d70000100001f7430107c000f0420103c00104c00064c3006140007140 34 18)) = true ∧
    ckA 9 1 2 5 7 true 34 0x631853905310621852175356531752165214631163146211621632145311531532106308620062005238520052205207620752065201630462016206320452015205320 (.X 44 0xd78000d3c000d30000d7c000d8400127c30124400178430175000155000134400185000136c000d84000b80000d7c001858000d78000b7400186c001c6c00136c001664001a64001850001750001650001550001344001244000b40000d3c000b38000d30000b2800091c00051c00081c00021c00060c00050c00040c0002000001000 3 5 13 (.L 8 0xd3c000d3000093c20091c00083020081c00051c00050c0 15 13) (.L 23 0xd78000d3000157830155000083020081c00165000021c001664000200001a64000100001d68300b74000a04200b28000b40000b3800064030060c00043830040c00050c0 30 13)) = true ∧
    ckA 10 17 2 6 8 false 40 0x731972107219621872157218621762117314721172173210730963806309720072006239620062206205730863456307630872057208620562076204730173047201720732046301630462016206320 (.X 52 0x149800149000145c00144c00146400146c00036430030000010000086c30081400061400040800040000091400101030103c00169c001498001694001490002380002280002180001f70001e70001d7000146c00166800146400166000091c00145c00165400040800144c00122430123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 13 (.L 21 0x1498001490002398202380002190202180002280001e88201e70001f7000277c20169c001660001654000e60200e28000c54200c28000d280007342007140 38 20) (.L 25 0x169c001694001654001f9c301f70001d94301d70000c54200c28001e70000b2800227830228000022c20020000218000010000248430149000130420144c00145c00065c3006140007140 39 22)) = true ∧
    ckA 10 17 2 6 8 true 39 0x73196390631072196215731863556317631572186217621473117314721172173214631163163210730972007200623962006220620872057208620562076201730472017207320462016206320 (.X 47 0xf8c000f44000f38000f90000f9800149030144c00199830195800175800154c001a58001f54301f78000f98000d94000f90001a60000f8c000d88002168302178002078001f78001d6c001c6c001a5800195800185800175800154c00144c000d48000f44000d40000f38000a20000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 0 2 13 (.L 29 0xd88000d48000d40001c88201c6c00064830060c00044030040c001d6c00050c001874201858000a14300a1c001758000b1c00235c200f8c00112c300f44000f38000b1c00093820091c000a2000081c0002202002000 34 13) (.X 6 0xd48000d40000d300001303001000002000 3 5 12 (.L 9 0xf44000f38000b44200b1c00093820091c000a1c00052820050c0 17 15) (.L 7 0xd48000d4000064830060c00044030040c00050c0 18 13))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c000m : ckA 6 0 0 2 4 false 18 0x530152014301420132013101521853000203520042144300420032103100020232002100 (.X 25 0x24400024000040400020c00040c000200000400000244000240000f34000e34000930000d3000092c00092800092000071000060400050400040400020c00040c00010c0002000001000 3 1 7 (.L 15 0x244000240000f44200f34000e40200e34000d3000093000092800092000062820060400052020050400010c0 17 2) (.L 12 0x930000920000d30000520200504000e3400010000103830024000020000020c00010c0 12 9)) = true := g_8.1
lemma c_c000p : ckA 6 0 0 2 4 true 17 0x52195201421542013211320131012101530002035200430042003100020232002100 (.X 24 0x720000718000c2c000728000c28000724000c2400024000023c000e30000d2c000c2c000728000c28000b2800072400072000071800050400040400020c00010c0002000001000 3 1 7 (.L 7 0x72000071800052020050400041820040400010c0 8 7) (.L 12 0x728000718000b28000418200404000d2c000100000f3430023c00020000020c00010c0 10 7)) = true := g_8.2.1
lemma c_c001m : ckA 7 0 0 3 5 false 23 0x64016301540153014301240141016318640003036300531443105400530043002410240041000302231023003100 (.X 33 0x358000354000300000204000200000228000310000610000358000354001448001148001348000d40001140000d3c000d38000614000d30000204000628000b2800022800091c00051c00081c00011c0003100006100005100003000002000001000 0 1 6 (.L 14 0x358000354001458201448001354201348001148001140000d40000d3000083020081c00011c0001000 22 3) (.L 17 0xd40000d38000d3000114000093820091c00083020081c00114800051c0014480005100016503003580003100003000001000 16 13)) = true := g_8.2.2.1
lemma c_c001p : ckA 7 0 0 3 5 true 22 0x6319630153154311530143012411240141012311310164000303630054005300430024004100030223003100 (.X 31 0x92800092000092c000c2c000c48000934000f34000254000f38000250000f48001348000c48000e40001140000934000f34000e3400092c000c2c00092800092000040400071400041400061400011400020c00040c0002000001000 0 1 6 (.L 19 0x25000020c00115020114000040c000e40000414000e34000714000934000a1c3009280009200007140006202006140004040001140001000 20 2) (.L 11 0x92800092000072820071400062020061400041400040c00020c0002000001000 10 9)) = true := g_8.2.2.2.1
lemma c_c002m : ckA 8 4 0 4 6 false 28 0x7501740165013501640154012501510174187500040374003510641434105410650035006400340054002510250051000402241024004100 (.X 35 0x36c000368000300000204000200000d08300d3000031000061000036c00036800195800185800175800115000155000114c001148000614001140000204000f18300f30000e30000d30000b1c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.L 16 0x36c00036800196c20195800176820175800185800156020155000115000114000094020091c00081c0001202001000 27 3) (.L 19 0x1150001148001140001550000b48200b1c00094020091c001854301858000a1c001958000528200510001b6430036c0003100003000001000 20 17)) = true := g_8.2.2.2.2.1
lemma c_c002p : ckA 8 4 0 4 6 true 27 0x741974013511641534115411350164015401251125015101241141017500040374006500350064003400540025005100040224004100 (.X 33 0xb30000b28000b34000e34001638301654000b3c00113c000268001140000264001844301854001754001654001448001348000b3c00113c00103c000b34000e34000b30000b2800081800091400081400071400061400020c00040c0002000001000 0 1 7 (.L 22 0x26400020c00136420134800040c00144800081030081400105020103c000914000b3c000c24300b30000b280009140007282007140008180006140001182001000 25 2) (.L 12 0xb30000b2800093020091400072820071400081400042020040c00020c0002000001000 12 11)) = true := g_8.2.2.2.2.2.1
lemma c_c010m : ckA 7 0 1 3 5 false 24 0x641163115411531104210411431142116328641003136310031253245410531004200410432042100320031043103210 (.X 40 0xb18000b08000b5c000b58000b1c000710000b0c000300000610000200000504000510000500000d4c000b5c000d48000b58001544001444001340001240001140000b1c000d3c000b0c000d38000b18000d30000b08000a140009040008040005040007100006100005100001100003000002000001000 4 1 10 (.L 16 0xb5c000b5800155c201544001458201444001140001340000d4c000d38000d300009382009040008302008040001100 23 11) (.L 17 0xd4c000d48000d30001340001240000830200804001140000100001444000200001650300b58000b08000b180006100001100 19 13)) = true := g_8.2.2.2.2.2.2.1
lemma c_c010p : ckA 7 0 1 3 5 true 23 0x63296311532553110421041143214311421103213211641003136310031254105310042004104210031043103210 (.X 36 0xa44000a2c000a24000a48001238000a34000d3000113800103c001038001030000a48000858000a34000a4400085400144000133c00103c001238001138001038000f38000d30000814000a2c000810000a2400080800070400060400050c00040c00010c0002000001000 3 1 9 (.L 7 0xa2c000a2400072c20070400062420060400010c0 11 10) (.L 17 0xa44000a24001138000624200604000f3800010000133c00020000154c30085400080800081400081000050c00040c00010c0 17 10)) = true := g_8.2.2.2.2.2.2.2.1
lemma c_c011m : ckA 8 0 1 4 6 false 29 0x75117411651164115411052135110511521174287510041374100412642454206510641054103520052035100510521034200420341004104210 (.X 48 0xf70000f6c000f18000f04000f0c000300000100000408000400000f2000081400061400091400043400115c000f70001154000f6c001a60001660001960001750001650001550000f2000114c000f0c00114800091c000f18001140000408000f04000934000e34000434000c28000728000b280002280009140008140007140006140004000003000002000001000 5 7 10 (.L 18 0xf70000f6c001a70201a6000196c20196000166000165000175000115c001148001140000c48200c28000b40200b280007280007140 28 15) (.L 19 0x115c001154001140001750001550000b40200b28001650000228001660000200001960000100001b64300f6c000f04000f180006140007140 23 17)) = true := g_8.2.2.2.2.2.2.2.2.1
lemma c_c011p : ckA 8 0 1 4 6 true 28 0x7429741164255421641154113521052135110511521134210421421175100413741004126510641054100520351005105210341004104210 (.X 42 0xc48000c34000c2c000c3c000f38001038000c50001444001244001544001060000c50000a6c000c3c00154c000c48000a68001560001960001060001358001758001544001444001344001244001038000f38000a18000c34000a10000c2c000a0400091c00051c00081c00021c00060c00050c00040c0002000001000 3 5 10 (.L 8 0xc34000c2c00093420091c00082c20081c00051c00050c0 13 12) (.L 19 0xc48000c2c00124400082c20081c00134400021c001358000200001758000100001a5c300a68000a04000a18000a1000060c00040c00050c0 18 12)) = true := g_8.2.2.2.2.2.2.2.2.2.1
lemma c_c012m : ckA 9 8 1 5 7 false 34 0x8611851176114611751165110621361106116211852886100513851005124620752445206520761046107510451065103620062036100610621035200520351005105210 (.X 50 0x138400138000131800130400130c00030000010000040800040000132000081400061400091400101030103c00156c001384001564001380001f70001e70001d70001b60001a6000196000132000155c00130c00155800091c00131800155000040800130400122430123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 10 (.L 20 0x1384001380001f84201f70001d80201d70001e70001a78201a60001b6000156c001558001550000e58200e28000c50200c28000d280007342007140 33 19) (.L 21 0x156c001564001550001b60001960000c50200c28001a60000b28001e68301e7000022c200200001d700001000020743013800013040013180006140007140 27 21)) = true := g_8.2.2.2.2.2.2.2.2.2.2.1
lemma c_c012p : ckA 9 8 1 5 7 true 33 0x852985114621752545216521461175116511362106213611061162113521052152118610051385100512761046107510451065100620361006106210351005105210 (.X 44 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001c48301c6c000e58000c80000e44001754000e50000c7c001e5c301e6c001d6c001c6c001a6000196000174c00164c00154c00144c001240001140000c18000e3c000c10000e34000c04000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 10 (.L 9 0xe3c000e34000b3c200b1c00093420091c000a1c00052820050c0 15 14) (.L 21 0xe50000e3400144c00093420091c00154c00081c001a54301a60000220200200001960000100001f64300c7c000c04000c18000c1000060c00040c00050c0 20 14)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c020m : ckA 8 1 2 4 6 false 30 0x53175210521742165216421153115215421532105307438043075200520042374200422042064346520642015301520543053201430142054204320 (.X 42 0xc70000c68000c3c000c2c000c4c000c4400074c300710000610000344300300000200000504000510000500000e74000c70000e6c000c68001954001854001750001650001550000c4c000e48000c44000e40000c3c000e34000c2c000a140009040008040005040007100006100005100001100003000002000001000 4 1 13 (.L 17 0xc70000c68001970201954001868201854001550001750001d5c200e74000e40000e340009402009040008342008040001100 28 12) (.L 21 0xe74000e6c000e3400177430175000166c301650000834200804001550000100001854000200001a60300c68000b08200c2c000c3c00063c3006100001100 29 14)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c020p : ckA 8 1 2 4 6 true 29 0x5317439043105217421643564211531152154315421532114314321053075200520042374200422042065206420153015205320142054204320 (.X 38 0xb64000b34000b28000b70000b6800157030154400144400106830103c00134800134400133c000b7000096c000b68000b6400096000174c00164800134800154400144400134400124400103c000938000b34000930000b2800092000070400060400050c00040c00010c0002000001000 3 1 13 (.L 7 0xb34000b2800073420070400062820060400010c0 13 11) (.L 21 0xb64000b2800146430144400062820060400124400010000164800020000185830096000080820092000093800093000053830050c00043030040c00010c0 25 11)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c021m : ckA 9 1 2 5 7 false 35 0x6318621062185217621752165211631462116216321063085380530862006200523852005220520753465307620752065204630163046201620632045301530452015205320 (.X 50 0x108400107c00104c00103c00105400105c00035430030000010000085c30081400061400040800040000091400043400128800108400128000107c001e70001a70001d70001b60001a6000196000105c00125800105400125000091c00104c00124400040800103c000934000e34000434000c28000728000b280002280009140008140007140006140004000003000002000001000 5 7 13 (.L 19 0x108400107c001e84201e70001d7c201d70001a70001a60001b6000226c201288001250001244000c50200c28000b44200b280007280007140 33 16) (.L 23 0x1288001280001244001b88301b60001980301960000b44200b28001a60000228001a70000200001d70000100001f7430107c000f0420103c00104c00064c3006140007140 34 18)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c021p : ckA 9 1 2 5 7 true 34 0x631853905310621852175356531752165214631163146211621632145311531532106308620062005238520052205207620752065201630462016206320452015205320 (.X 44 0xd78000d3c000d30000d7c000d8400127c30124400178430175000155000134400185000136c000d84000b80000d7c001858000d78000b7400186c001c6c00136c001664001a64001850001750001650001550001344001244000b40000d3c000b38000d30000b2800091c00051c00081c00021c00060c00050c00040c0002000001000 3 5 13 (.L 8 0xd3c000d3000093c20091c00083020081c00051c00050c0 15 13) (.L 23 0xd78000d3000157830155000083020081c00165000021c001664000200001a64000100001d68300b74000a04200b28000b40000b3800064030060c00043830040c00050c0 30 13)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c022m : ckA 10 17 2 6 8 false 40 0x731972107219621872157218621762117314721172173210730963806309720072006239620062206205730863456307630872057208620562076204730173047201720732046301630462016206320 (.X 52 0x149800149000145c00144c00146400146c00036430030000010000086c30081400061400040800040000091400101030103c00169c001498001694001490002380002280002180001f70001e70001d7000146c00166800146400166000091c00145c00165400040800144c00122430123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 5 7 13 (.L 21 0x1498001490002398202380002190202180002280001e88201e70001f7000277c20169c001660001654000e60200e28000c54200c28000d280007342007140 38 20) (.L 25 0x169c001694001654001f9c301f70001d94301d70000c54200c28001e70000b2800227830228000022c20020000218000010000248430149000130420144c00145c00065c3006140007140 39 22)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c022p : ckA 10 17 2 6 8 true 39 0x73196390631072196215731863556317631572186217621473117314721172173214631163163210730972007200623962006220620872057208620562076201730472017207320462016206320 (.X 47 0xf8c000f44000f38000f90000f9800149030144c00199830195800175800154c001a58001f54301f78000f98000d94000f90001a60000f8c000d88002168302178002078001f78001d6c001c6c001a5800195800185800175800154c00144c000d48000f44000d40000f38000a20000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 0 2 13 (.L 29 0xd88000d48000d40001c88201c6c00064830060c00044030040c001d6c00050c001874201858000a14300a1c001758000b1c00235c200f8c00112c300f44000f38000b1c00093820091c000a2000081c0002202002000 34 13) (.X 6 0xd48000d40000d300001303001000002000 3 5 12 (.L 9 0xf44000f38000b44200b1c00093820091c000a1c00052820050c0 17 15) (.L 7 0xd48000d4000064830060c00044030040c00050c0 18 13))) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_9 :
    ckA 7 16 0 2 5 false 19 0x6301620143014201320131016218630002036200430042003210310002023200210052144210 (.X 26 0x44800044400060c000414000614000408000608000448000444001038000f38000a34000e34000a30000a2c000a2400001800080c00070c00060c0004140006140003140004080003080001003 5 3 6 (.L 15 0x448000444001048201038000f44200f38000e34000a34000a2c000a2400082c20080c00072420070c0003140 18 4) (.L 12 0xa34000a24000e3400072420070c000f3800030800113c3004440004080004140003140 13 10)) = true ∧
    ckA 7 16 0 2 5 true 18 0x621962014201321132013101210163000203620043004200310002023200210052154211 (.X 25 0x928000920000e34000930000e3000092c000e2c000444000440000038000f34000e34000930000e30000d3000092c00092800092000070c00060c0004140003140004080003080001003 5 3 6 (.L 7 0x92800092000072820070c00062020060c0003140 10 9) (.L 12 0x930000920000d3000062020060c000f3400030800103c3004400004080004140003140 12 9)) = true ∧
    ckA 8 32 0 3 6 false 24 0x740173015401530143012401410173187400030373004310540053004300241024004100030223102300310063145310 (.X 34 0x55c00055800050800040c00040800043000051800081800055c00055800154c00124c00144c000e44001244000e40000e3c00081c000e3400040c000830000030000430000b24000724000a240003240005180008180007180005080004080003080001003 2 3 7 (.L 14 0x55c00055800155c20154c00145820144c00124c001244000e44000e34000a34200a240003240003080 23 5) (.L 17 0xe44000e3c000e34001244000b3c200b24000a34200a2400124c00072400154c00071800175430055c0005180005080003080 17 14)) = true ∧
    ckA 8 32 0 3 6 true 23 0x73197301431153014301241124014101231131017400030373005400530043002400410003022300310063155311 (.X 32 0xb30000b28000b34000e34000e50000b3c00113c000458001140000454001150000050000e50001048001348000b3c00113c00103c000b34000e34000b30000b2800060c00091c00061c00081c00031c0004140006140004080003080001003 2 3 7 (.L 19 0x45400041400135420134800061400104800061c00103c00091c000b3c000c24300b30000b2800091c00082820081c00060c00031c0003080 21 4) (.L 11 0xb30000b2800093020091c00082820081c00061c0006140004140004080003080 12 11)) = true ∧
    ckA 9 68 0 4 7 false 29 0x85018401650135016401540125015101841885000403840035103410541065003500640034005400251025005100040224102400410074146410 (.X 36 0x57000056c00050800040c000408000f10300f3800051800081800057000056c001a5c00195c00185c00125400165400125000124c00081c00124400040c001020301038000038000f38000d24000c24000b24000a240005180008180007180005080004080003080001003 2 3 7 (.L 16 0x57000056c001a70201a5c00186c20185c00195c001664201654001254001244000b44200b24000a240003282003080 28 5) (.L 19 0x125400124c001244001654000d4c200d24000b44200b2400195830195c000c24001a5c000730200718001c683005700005180005080003080 21 18)) = true ∧
    ckA 9 68 0 4 7 true 28 0x8419840135113411541135016401540125112501510124114101850004038400650035006400340054002500510004022400410074156411 (.X 34 0xd38000d30000d3c00103c00184030185c000d4400134400046c00134800046800194c30195c00005c00185c001650001550000d44001344001244000d3c00103c000d38000d30000a20000b1c000a1c00091c00081c0004140006140004080003080001003 2 3 7 (.L 22 0x468000414001568201550000614001650000a18300a1c001258201244000b1c000d44000e2c300d38000d30000b1c00093020091c000a2000081c0003202003080 26 4) (.L 12 0xd38000d30000b38200b1c00093020091c000a1c0006282006140004140004080003080 14 13)) = true ∧
    ckA 8 32 1 3 6 false 25 0x7411731154115311042104114311421173287410031373100312541053100420041043204210032003104310321063245320 (.X 41 0xc20000c10000c60000c5c000c24000918000c1400050800081800040800070c000718000708000e50000c60000e4c000c5c001648001548001444001344001244000c24000e40000c14000e3c000c20000e34000c1000001c000b0c000a0c00070c0009180008180007180003180005080004080003080001003 6 3 9 (.L 16 0xc60000c5c00166020164800155c201548001244001444000e50000e3c000e34000b3c200b0c000a34200a0c0003180 24 12) (.L 17 0xe50000e4c000e34001444001344000a34200a0c001244000308001548000408001754300c5c000c10000c200008180003180 20 14)) = true ∧
    ckA 8 32 1 3 6 true 24 0x732973115311042104114321431142110321321174100313731003125410531004200410421003104310321063255321 (.X 37 0xc4c000c34000c2c000c50001440000c3c000f38001340001244001240001238000c50000a5c000c3c000c4c000a58000048001544001244001440001340001240001140000f38000a1c000c34000a18000c2c000a1000090c00080c0007140006140003140004080003080001003 5 3 10 (.L 7 0xc34000c2c00093420090c00082c20080c0003140 13 12) (.L 17 0xc4c000c2c00134000082c20080c001140000308001544000408001654300a58000a10000a1c000a180007140006140003140 19 12)) = true ∧
    ckA 9 64 1 4 7 false 30 0x851184116511641154110521351105115211842885100413841004125420651064105410352005203510051052103420042034100410421074246420 (.X 49 0x107400107000102000100c001014000508000308000610000608001028000a1c00081c000b1c00063c001260001074001258001070001b64001764001a6400185400175400165400102800125000101400124c000b2400102000124400061000100c000b3c00003c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001003 7 9 10 (.L 18 0x1074001070001b74201b64001a70201a6400176400175400185400126000124c001244000e4c200e30000d44200d3000093000091c0 29 16) (.L 19 0x1260001258001244001854001654000d44200d30001754000430001764000408001a64000308001c6830107000100c00102000081c00091c0 24 18)) = true ∧
    ckA 9 64 1 4 7 true 29 0x84298411542164115411352105213511051152113421042142118510041384100412651064105410052035100510521034100410421074256421 (.X 43 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001268000e58000c70000e44001754000e50000c6c00176800006800126800156000196000174c00164c00154c00144c001240001140000c20000e3c000c18000e34000c0c000b24000724000a240004240008140007140006140004080003080001003 5 7 10 (.L 8 0xe3c000e34000b3c200b24000a34200a240007240007140 15 14) (.L 19 0xe50000e3400144c000a34200a2400154c000424001560000408001960000308001b64300c6c000c0c000c20000c180008140006140007140 20 14)) = true ∧
    ckA 10 136 1 5 8 false 35 0x96119511761146117511651106213611061162119528961005139510051246204520652076104610751045106510362006203610061062103520052035100510521085247520 (.X 51 0x148800148400142000140c001414000508000308000610000608001428000a1c00081c000b1c001218301244001670001488001668001484002074001f74001e74001c64001b64001a6400142800166000141400165c000b2400142000165400061000140c00132c301344000044001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001003 7 9 10 (.L 20 0x1488001484002088202074001e84201e74001f74001b7c201b64001c6400167000165c00165400105c201030000e54200e30000f3000093c20091c0 34 20) (.L 21 0x1670001668001654001c64001a64000e54200e30001b64000d30001f6c301f74000434200408001e7400030800217830148400140c00142000081c00091c0 28 22)) = true ∧
    ckA 10 136 1 5 8 true 34 0x9529951146214521652146117511651136210621361106116211352105215211961005139510051276104610751045106510062036100610621035100510521085257521 (.X 45 0x105800104400103c00104c001348001448001060001854001654001954001e50301e74001060000e8400104c00195c001058000e80001f64301f74000074001e74001c68001b68001954001854001754001654001448001348000e20001044000e1800103c000e0c000d24000c24000b24000a240008140007140006140004080003080001003 5 7 10 (.L 9 0x104400103c000d44200d24000b3c200b24000c240007302007140 17 16) (.L 21 0x105800103c001654000b3c200b24001754000a24001c5c301c68000428200408001b6800030800206c300e80000e0c000e20000e180008140006140007140 22 16)) = true ∧
    ckA 9 65 2 4 7 false 31 0x531852105218421652164211531152154215321053084380430852005200423842004220420652064201530152054305320143014205420432074346430 (.X 43 0xd74000d6c000d40000d30000d50000d4800095030091800081800054830050800040800070c000718000708000f78000d74000f70000d6c001a58001958001854001754001654000d50000f4c000d48000f44000d40000f38000d3000001c000b0c000a0c00070c0009180008180007180003180005080004080003080001003 6 3 13 (.L 17 0xd74000d6c001a74201a5800196c201958001654001854001e60200f78000f44000f38000b44200b0c000a38200a0c0003180 29 13) (.L 21 0xf78000f70000f38001878301854001770301754000a38200a0c001654000308001958000408001b64300d6c000c10200d30000d400008403008180003180 30 15)) = true ∧
    ckA 9 65 2 4 7 true 30 0x53184390431052184216421153115215431542153211431432105308520052004238420042204206520642015301520532014205420432074356431 (.X 39 0xd68000d3c000d30000d74000d6c00177430174c00164c00126c30124400155000154c001544000d74000b70000d6c000d68000b6400005400185000155000174c00164c00154c00144c001244000b40000d3c000b38000d30000b2800090c00080c0007140006140003140004080003080001003 5 3 13 (.L 7 0xd3c000d3000093c20090c00083020080c0003140 15 13) (.L 21 0xd68000d3000166830164c00083020080c00144c000308001850000408001960300b64000a10200b28000b40000b380007403007140006383006140003140 26 13)) = true ∧
    ckA 10 129 2 5 8 false 36 0x63196210621952176217521652116314621162163210630953805309620062005239520052205206530762075206520463016304620162063204530153045201520532085347530 (.X 51 0x1188001180001150001140001158001160000558300508000308000a60300a1c00081c000610000608000b1c00063c00138c001188001384001180001f74001b74001e74001c64001b64001a6400116000135c001158001354000b24001150001348000610001140000b3c00003c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001003 7 9 13 (.L 19 0x1188001180001f88201f74001e80201e74001b74001b64001c6400237020138c001354001348000e54200e30000d48200d3000093000091c0 34 17) (.L 23 0x138c001384001348001c8c301c64001a84301a64000d48200d30001b64000430001b74000408001e7400030800207830118000100c20114000115000085030081c00091c0 35 19)) = true ∧
    ckA 10 129 2 5 8 true 35 0x6319539053106219521653175216521463116314621162163214531153153210630962006200523952005220520762075206520163046201620632045201520532085357531 (.X 45 0xf7c000f44000f38000f80000f8800148030144c00198830195800175800154c001a58001574000f88000d84000f80001a60000f7c000d78001a7400007400157400186c001c6c001a5800195800185800175800154c00144c000d48000f44000d40000f38000d30000b24000724000a240004240008140007140006140004080003080001003 5 7 13 (.L 8 0xf44000f38000b44200b24000a38200a240007240007140 17 15) (.L 23 0xf7c000f3800177c301758000a38200a2400185800042400186c000408001c6c000308001e70300d78000c0c200d30000d48000d400008483008140006403006140007140 31 15)) = true ∧
    ckA 11 273 2 6 9 false 41 0x731a7210721a621872157218621762117314721172173210730a6380630a72007200623a6200622062057305630763087205720862056207620473017304720172073204630163046201620632096348630 (.X 55 0x159c001594001560001550001568001570000568300508000308000a70300a1c00081c000610000608000b1c0012183012440017a000159c002078001798001594002488002484002384002284002074001f74001e7400157000176c001568001764000b2400156000175800061000155000132c301344000044001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001003 2 4 13 (.X 8 0x17a0001798001758000e58200e30000d300004342004080 30 32 9 (.L 15 0x159c00159400249c202484002294202284002384001f8c201f740020740028802017a0001798001e983020780 39 21) (.X 2 0x760781020780 34 36 22 (.X 2 0x862901024880 33 35 18 (.L 7 0x159c00159400249c2024840022942022840023840 39 21) (.L 9 0x17a00017980020a0302074001e98301e74001f7400237c3023840 40 23)) (.L 15 0x17a00017980020a0302074001e98301e74001f7400237c30238400228400258830159400159c00249c2024880 40 23))) (.L 25 0x17a00017640017580020a0302074001064201030000e58200e30001f74000f3000237c30238400093c20091c00248400081c00279030159c0018202015600015500003503003080004080 40 23)) = true ∧
    ckA 11 273 2 6 9 true 40 0x731a63906310721a621573156317631572186217621473117314721172173214631163163210730a72007200623a6200622062087205720862056207620173047201720732046201620632096358631 (.X 48 0x119000114c00114000119400119c001694301654001b9c301b60001960001754001c6000215c30218000119c000f98001194001c68001190000f8c002270302280000080002180001f74001e74001c60001b60001a60001960001754001654000f5000114c000f48001140000c28000f38000d24000c24000b24000a240008140007140006140004080003080001003 2 4 13 (.L 29 0xf8c000f50000f48001e8c201e74000850300814000648300614001f74000714001a7c201a60000c1c300c24001960000d2400246420119000133430114c001140000d24000b40200b24000c28000a240004282004080 35 15) (.X 6 0xf50000f48000f380003383003080004080 16 17 0 (.L 13 0xf50000f48000850300814000648300614000714000c1c300c24000d2400133430114c0011400 20 15) (.L 12 0xf50000f48000850300814000648300614000714000c1c300c24000b2400102c3011400 20 15))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c100m : ckA 7 16 0 2 5 false 19 0x6301620143014201320131016218630002036200430042003210310002023200210052144210 (.X 26 0x44800044400060c000414000614000408000608000448000444001038000f38000a34000e34000a30000a2c000a2400001800080c00070c00060c0004140006140003140004080003080001003 5 3 6 (.L 15 0x448000444001048201038000f44200f38000e34000a34000a2c000a2400082c20080c00072420070c0003140 18 4) (.L 12 0xa34000a24000e3400072420070c000f3800030800113c3004440004080004140003140 13 10)) = true := g_9.1
lemma c_c100p : ckA 7 16 0 2 5 true 18 0x621962014201321132013101210163000203620043004200310002023200210052154211 (.X 25 0x928000920000e34000930000e3000092c000e2c000444000440000038000f34000e34000930000e30000d3000092c00092800092000070c00060c0004140003140004080003080001003 5 3 6 (.L 7 0x92800092000072820070c00062020060c0003140 10 9) (.L 12 0x930000920000d3000062020060c000f3400030800103c3004400004080004140003140 12 9)) = true := g_9.2.1
lemma c_c101m : ckA 8 32 0 3 6 false 24 0x740173015401530143012401410173187400030373004310540053004300241024004100030223102300310063145310 (.X 34 0x55c00055800050800040c00040800043000051800081800055c00055800154c00124c00144c000e44001244000e40000e3c00081c000e3400040c000830000030000430000b24000724000a240003240005180008180007180005080004080003080001003 2 3 7 (.L 14 0x55c00055800155c20154c00145820144c00124c001244000e44000e34000a34200a240003240003080 23 5) (.L 17 0xe44000e3c000e34001244000b3c200b24000a34200a2400124c00072400154c00071800175430055c0005180005080003080 17 14)) = true := g_9.2.2.1
lemma c_c101p : ckA 8 32 0 3 6 true 23 0x73197301431153014301241124014101231131017400030373005400530043002400410003022300310063155311 (.X 32 0xb30000b28000b34000e34000e50000b3c00113c000458001140000454001150000050000e50001048001348000b3c00113c00103c000b34000e34000b30000b2800060c00091c00061c00081c00031c0004140006140004080003080001003 2 3 7 (.L 19 0x45400041400135420134800061400104800061c00103c00091c000b3c000c24300b30000b2800091c00082820081c00060c00031c0003080 21 4) (.L 11 0xb30000b2800093020091c00082820081c00061c0006140004140004080003080 12 11)) = true := g_9.2.2.2.1
lemma c_c102m : ckA 9 68 0 4 7 false 29 0x85018401650135016401540125015101841885000403840035103410541065003500640034005400251025005100040224102400410074146410 (.X 36 0x57000056c00050800040c000408000f10300f3800051800081800057000056c001a5c00195c00185c00125400165400125000124c00081c00124400040c001020301038000038000f38000d24000c24000b24000a240005180008180007180005080004080003080001003 2 3 7 (.L 16 0x57000056c001a70201a5c00186c20185c00195c001664201654001254001244000b44200b24000a240003282003080 28 5) (.L 19 0x125400124c001244001654000d4c200d24000b44200b2400195830195c000c24001a5c000730200718001c683005700005180005080003080 21 18)) = true := g_9.2.2.2.2.1
lemma c_c102p : ckA 9 68 0 4 7 true 28 0x8419840135113411541135016401540125112501510124114101850004038400650035006400340054002500510004022400410074156411 (.X 34 0xd38000d30000d3c00103c00184030185c000d4400134400046c00134800046800194c30195c00005c00185c001650001550000d44001344001244000d3c00103c000d38000d30000a20000b1c000a1c00091c00081c0004140006140004080003080001003 2 3 7 (.L 22 0x468000414001568201550000614001650000a18300a1c001258201244000b1c000d44000e2c300d38000d30000b1c00093020091c000a2000081c0003202003080 26 4) (.L 12 0xd38000d30000b38200b1c00093020091c000a1c0006282006140004140004080003080 14 13)) = true := g_9.2.2.2.2.2.1
lemma c_c110m : ckA 8 32 1 3 6 false 25 0x7411731154115311042104114311421173287410031373100312541053100420041043204210032003104310321063245320 (.X 41 0xc20000c10000c60000c5c000c24000918000c1400050800081800040800070c000718000708000e50000c60000e4c000c5c001648001548001444001344001244000c24000e40000c14000e3c000c20000e34000c1000001c000b0c000a0c00070c0009180008180007180003180005080004080003080001003 6 3 9 (.L 16 0xc60000c5c00166020164800155c201548001244001444000e50000e3c000e34000b3c200b0c000a34200a0c0003180 24 12) (.L 17 0xe50000e4c000e34001444001344000a34200a0c001244000308001548000408001754300c5c000c10000c200008180003180 20 14)) = true := g_9.2.2.2.2.2.2.1
lemma c_c110p : ckA 8 32 1 3 6 true 24 0x732973115311042104114321431142110321321174100313731003125410531004200410421003104310321063255321 (.X 37 0xc4c000c34000c2c000c50001440000c3c000f38001340001244001240001238000c50000a5c000c3c000c4c000a58000048001544001244001440001340001240001140000f38000a1c000c34000a18000c2c000a1000090c00080c0007140006140003140004080003080001003 5 3 10 (.L 7 0xc34000c2c00093420090c00082c20080c0003140 13 12) (.L 17 0xc4c000c2c00134000082c20080c001140000308001544000408001654300a58000a10000a1c000a180007140006140003140 19 12)) = true := g_9.2.2.2.2.2.2.2.1
lemma c_c111m : ckA 9 64 1 4 7 false 30 0x851184116511641154110521351105115211842885100413841004125420651064105410352005203510051052103420042034100410421074246420 (.X 49 0x107400107000102000100c001014000508000308000610000608001028000a1c00081c000b1c00063c001260001074001258001070001b64001764001a6400185400175400165400102800125000101400124c000b2400102000124400061000100c000b3c00003c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001003 7 9 10 (.L 18 0x1074001070001b74201b64001a70201a6400176400175400185400126000124c001244000e4c200e30000d44200d3000093000091c0 29 16) (.L 19 0x1260001258001244001854001654000d44200d30001754000430001764000408001a64000308001c6830107000100c00102000081c00091c0 24 18)) = true := g_9.2.2.2.2.2.2.2.2.1
lemma c_c111p : ckA 9 64 1 4 7 true 29 0x84298411542164115411352105213511051152113421042142118510041384100412651064105410052035100510521034100410421074256421 (.X 43 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001268000e58000c70000e44001754000e50000c6c00176800006800126800156000196000174c00164c00154c00144c001240001140000c20000e3c000c18000e34000c0c000b24000724000a240004240008140007140006140004080003080001003 5 7 10 (.L 8 0xe3c000e34000b3c200b24000a34200a240007240007140 15 14) (.L 19 0xe50000e3400144c000a34200a2400154c000424001560000408001960000308001b64300c6c000c0c000c20000c180008140006140007140 20 14)) = true := g_9.2.2.2.2.2.2.2.2.2.1
lemma c_c112m : ckA 10 136 1 5 8 false 35 0x96119511761146117511651106213611061162119528961005139510051246204520652076104610751045106510362006203610061062103520052035100510521085247520 (.X 51 0x148800148400142000140c001414000508000308000610000608001428000a1c00081c000b1c001218301244001670001488001668001484002074001f74001e74001c64001b64001a6400142800166000141400165c000b2400142000165400061000140c00132c301344000044001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001003 7 9 10 (.L 20 0x1488001484002088202074001e84201e74001f74001b7c201b64001c6400167000165c00165400105c201030000e54200e30000f3000093c20091c0 34 20) (.L 21 0x1670001668001654001c64001a64000e54200e30001b64000d30001f6c301f74000434200408001e7400030800217830148400140c00142000081c00091c0 28 22)) = true := g_9.2.2.2.2.2.2.2.2.2.2.1
lemma c_c112p : ckA 10 136 1 5 8 true 34 0x9529951146214521652146117511651136210621361106116211352105215211961005139510051276104610751045106510062036100610621035100510521085257521 (.X 45 0x105800104400103c00104c001348001448001060001854001654001954001e50301e74001060000e8400104c00195c001058000e80001f64301f74000074001e74001c68001b68001954001854001754001654001448001348000e20001044000e1800103c000e0c000d24000c24000b24000a240008140007140006140004080003080001003 5 7 10 (.L 9 0x104400103c000d44200d24000b3c200b24000c240007302007140 17 16) (.L 21 0x105800103c001654000b3c200b24001754000a24001c5c301c68000428200408001b6800030800206c300e80000e0c000e20000e180008140006140007140 22 16)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c120m : ckA 9 65 2 4 7 false 31 0x531852105218421652164211531152154215321053084380430852005200423842004220420652064201530152054305320143014205420432074346430 (.X 43 0xd74000d6c000d40000d30000d50000d4800095030091800081800054830050800040800070c000718000708000f78000d74000f70000d6c001a58001958001854001754001654000d50000f4c000d48000f44000d40000f38000d3000001c000b0c000a0c00070c0009180008180007180003180005080004080003080001003 6 3 13 (.L 17 0xd74000d6c001a74201a5800196c201958001654001854001e60200f78000f44000f38000b44200b0c000a38200a0c0003180 29 13) (.L 21 0xf78000f70000f38001878301854001770301754000a38200a0c001654000308001958000408001b64300d6c000c10200d30000d400008403008180003180 30 15)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c120p : ckA 9 65 2 4 7 true 30 0x53184390431052184216421153115215431542153211431432105308520052004238420042204206520642015301520532014205420432074356431 (.X 39 0xd68000d3c000d30000d74000d6c00177430174c00164c00126c30124400155000154c001544000d74000b70000d6c000d68000b6400005400185000155000174c00164c00154c00144c001244000b40000d3c000b38000d30000b2800090c00080c0007140006140003140004080003080001003 5 3 13 (.L 7 0xd3c000d3000093c20090c00083020080c0003140 15 13) (.L 21 0xd68000d3000166830164c00083020080c00144c000308001850000408001960300b64000a10200b28000b40000b380007403007140006383006140003140 26 13)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c121m : ckA 10 129 2 5 8 false 36 0x63196210621952176217521652116314621162163210630953805309620062005239520052205206530762075206520463016304620162063204530153045201520532085347530 (.X 51 0x1188001180001150001140001158001160000558300508000308000a60300a1c00081c000610000608000b1c00063c00138c001188001384001180001f74001b74001e74001c64001b64001a6400116000135c001158001354000b24001150001348000610001140000b3c00003c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001003 7 9 13 (.L 19 0x1188001180001f88201f74001e80201e74001b74001b64001c6400237020138c001354001348000e54200e30000d48200d3000093000091c0 34 17) (.L 23 0x138c001384001348001c8c301c64001a84301a64000d48200d30001b64000430001b74000408001e7400030800207830118000100c20114000115000085030081c00091c0 35 19)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c121p : ckA 10 129 2 5 8 true 35 0x6319539053106219521653175216521463116314621162163214531153153210630962006200523952005220520762075206520163046201620632045201520532085357531 (.X 45 0xf7c000f44000f38000f80000f8800148030144c00198830195800175800154c001a58001574000f88000d84000f80001a60000f7c000d78001a7400007400157400186c001c6c001a5800195800185800175800154c00144c000d48000f44000d40000f38000d30000b24000724000a240004240008140007140006140004080003080001003 5 7 13 (.L 8 0xf44000f38000b44200b24000a38200a240007240007140 17 15) (.L 23 0xf7c000f3800177c301758000a38200a2400185800042400186c000408001c6c000308001e70300d78000c0c200d30000d48000d400008483008140006403006140007140 31 15)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c122m : ckA 11 273 2 6 9 false 41 0x731a7210721a621872157218621762117314721172173210730a6380630a72007200623a6200622062057305630763087205720862056207620473017304720172073204630163046201620632096348630 (.X 55 0x159c001594001560001550001568001570000568300508000308000a70300a1c00081c000610000608000b1c0012183012440017a000159c002078001798001594002488002484002384002284002074001f74001e7400157000176c001568001764000b2400156000175800061000155000132c301344000044001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001003 2 4 13 (.X 8 0x17a0001798001758000e58200e30000d300004342004080 30 32 9 (.L 15 0x159c00159400249c202484002294202284002384001f8c201f740020740028802017a0001798001e983020780 39 21) (.X 2 0x760781020780 34 36 22 (.X 2 0x862901024880 33 35 18 (.L 7 0x159c00159400249c2024840022942022840023840 39 21) (.L 9 0x17a00017980020a0302074001e98301e74001f7400237c3023840 40 23)) (.L 15 0x17a00017980020a0302074001e98301e74001f7400237c30238400228400258830159400159c00249c2024880 40 23))) (.L 25 0x17a00017640017580020a0302074001064201030000e58200e30001f74000f3000237c30238400093c20091c00248400081c00279030159c0018202015600015500003503003080004080 40 23)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c122p : ckA 11 273 2 6 9 true 40 0x731a63906310721a621573156317631572186217621473117314721172173214631163163210730a72007200623a6200622062087205720862056207620173047201720732046201620632096358631 (.X 48 0x119000114c00114000119400119c001694301654001b9c301b60001960001754001c6000215c30218000119c000f98001194001c68001190000f8c002270302280000080002180001f74001e74001c60001b60001a60001960001754001654000f5000114c000f48001140000c28000f38000d24000c24000b24000a240008140007140006140004080003080001003 2 4 13 (.L 29 0xf8c000f50000f48001e8c201e74000850300814000648300614001f74000714001a7c201a60000c1c300c24001960000d2400246420119000133430114c001140000d24000b40200b24000c28000a240004282004080 35 15) (.X 6 0xf50000f48000f380003383003080004080 16 17 0 (.L 13 0xf50000f48000850300814000648300614000714000c1c300c24000d2400133430114c0011400 20 15) (.L 12 0xf50000f48000850300814000648300614000714000c1c300c24000b2400102c3011400 20 15))) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_10 :
    ckA 7 32 0 2 4 false 19 0x6301620143014201320131016300020362004214430042003210310002023200210052186210 (.X 26 0x44800044400060c000414000614000408000608000448000444001038000f38000b34000e34000b00000b30000b2800091800080c00070c00060c0004140006140003140004080003080001002 5 3 6 (.L 15 0x448000444001048201038000f44200f38000e34000b34000b30000b2800083020080c00072820070c0003140 18 4) (.L 12 0xb34000b28000e3400072820070c000f3800030800113c3004440004080004140003140 13 11)) = true ∧
    ckA 7 32 0 2 4 true 18 0x620142154201321132013101210163000203620043004200310002023200210052196211 (.X 25 0x928000920000e34000930000e3000092c000e2c000400000444001038000f34000e34000930000e30000d3000092c00092800092000070c00060c0004140003140004080003080001002 5 3 6 (.L 7 0x92800092000072820070c00062020060c0003140 10 9) (.L 12 0x930000920000d3000062020060c000f3400030800113c3004440004080004140003140 12 9)) = true ∧
    ckA 8 64 0 3 5 false 24 0x740173015401530143012401410174000303730053144310540053004300241024004100030223102300310063187310 (.X 34 0x55c00055800050800040c00040800043000051800081800055c00055800154c00124c00144c000f44001244000f00000f4000081c000f3800040c000830000d30000430000b24000724000a240003240005180008180007180005080004080003080001002 2 3 7 (.L 14 0x55c00055800155c20154c00145820144c00124c001244000f44000f38000a38200a240003240003080 23 5) (.L 17 0xf44000f40000f38001244000b40200b24000a38200a2400124c00072400154c00071800175430055c0005180005080003080 17 15)) = true ∧
    ckA 8 64 0 3 5 true 23 0x73015315431153014301241124014101231131017400030373005400530043002400410003022300310063197311 (.X 32 0xb30000b28000b34000e34000e50000b3c00113c000400001140000458001150001550000e50001048001348000b3c00113c00103c000b34000e34000b30000b2800060c00091c00061c00081c00031c0004140006140004080003080001002 2 3 7 (.L 19 0x45800041400135820134800061400104800061c00103c00091c000b3c000c24300b30000b2800091c00082820081c00060c00031c0003080 22 4) (.L 11 0xb30000b2800093020091c00082820081c00061c0006140004140004080003080 12 11)) = true ∧
    ckA 9 132 0 4 6 false 29 0x85018401650135016401540125015101850004038400351064143410541065003500640034005400251025005100040224102400410074188410 (.X 36 0x57000056c00050800040c000408000f10300f3800051800081800057000056c001a5c00195c00185c00135400165400130000135000081c00134800040c001120301138001038000f38000d24000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 16 0x57000056c001a70201a5c00186c20185c00195c001664201654001354001348000b48200b24000a240003282003080 28 5) (.L 19 0x1354001350001348001654000d50200d24000b48200b2400195830195c000c24001a5c000730200718001c683005700005180005080003080 21 19)) = true ∧
    ckA 9 132 0 4 6 true 28 0x8401351164153411541135016401540125112501510124114101850004038400650035006400340054002500510004022400410074198411 (.X 34 0xd38000d30000d3c00103c00184030185c000d4400134400040000134800046c001a4c301a5c00195c00185c001650001550000d44001344001244000d3c00103c000d38000d30000a20000b1c000a1c00091c00081c0004140006140004080003080001002 2 3 7 (.L 22 0x46c00041400156c201550000614001650000a18300a1c001258201244000b1c000d44000e2c300d38000d30000b1c00093020091c000a2000081c0003202003080 27 4) (.L 12 0xd38000d30000b38200b1c00093020091c000a1c0006282006140004140004080003080 14 13)) = true ∧
    ckA 8 64 1 3 5 false 25 0x7411731154115311042104114311421174100313731003125324541053100420041043204210032003104310321063287320 (.X 41 0xd20000d10000d60000d5c000d24000918000d1400050800081800040800070c000718000708000f50000d60000f4c000d5c001648001548001444001344001244000d24000f00000d14000f40000d20000f38000d10000c1c000b0c000a0c00070c0009180008180007180003180005080004080003080001002 6 3 9 (.L 16 0xd60000d5c00166020164800155c201548001244001444000f50000f40000f38000b40200b0c000a38200a0c0003180 24 13) (.L 17 0xf50000f4c000f38001444001344000a38200a0c001244000308001548000408001754300d5c000d10000d200008180003180 20 15)) = true ∧
    ckA 8 64 1 3 5 true 24 0x731153255311042104114321431142110321321174100313731003125410531004200410421003104310321063297321 (.X 37 0xc4c000c34000c2c000c50001440000c3c000f38001340001244001240001238000c50000a00000c3c000c4c000a5c001648001544001244001440001340001240001140000f38000a1c000c34000a18000c2c000a1000090c00080c0007140006140003140004080003080001002 5 3 10 (.L 7 0xc34000c2c00093420090c00082c20080c0003140 13 12) (.L 17 0xc4c000c2c00134000082c20080c001140000308001544000408001754300a5c000a10000a1c000a180007140006140003140 19 12)) = true ∧
    ckA 9 128 1 4 6 false 30 0x851184116511641154110521351105115211851004138410041264245420651064105410352005203510051052103420042034100410421074288420 (.X 49 0x117400117000112000110c001114000508000308000610000608001128000a1c00081c000b1c00063c001360001174001358001170001b64001764001a64001854001754001654001128001300001114001350000b2400112000134800061000110c000b3c00103c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 18 0x1174001170001b74201b64001a70201a64001764001754001854001360001350001348000e50200e30000d48200d3000093000091c0 29 17) (.L 19 0x1360001358001348001854001654000d48200d30001754000430001764000408001a64000308001c6830117000110c00112000081c00091c0 24 19)) = true ∧
    ckA 9 128 1 4 6 true 29 0x84116425542164115411352105213511051152113421042142118510041384100412651064105410052035100510521034100410421074298421 (.X 43 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001268000e58000c00000e44001754000e50000c70001768001b6800126800156000196000174c00164c00154c00144c001240001140000c20000e3c000c18000e34000c0c000b24000724000a240004240008140007140006140004080003080001002 5 7 10 (.L 8 0xe3c000e34000b3c200b24000a34200a240007240007140 15 14) (.L 19 0xe50000e3400144c000a34200a2400154c000424001560000408001960000308001c64300c70000c0c000c20000c180008140006140007140 20 14)) = true ∧
    ckA 10 264 1 5 7 false 35 0x96119511761146117511651106213611061162119610051395100512462075244520652076104610751045106510362006203610061062103520052035100510521085289520 (.X 51 0x158800158400152000150c001514000508000308000610000608001528000a1c00081c000b1c001218301244001770001588001768001584002074001f74001e74001c64001b64001a64001528001700001514001760000b2400152000175800061000150c00142c301444001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 20 0x1588001584002088202074001e84201e74001f74001b7c201b64001c64001770001760001758001060201030000e58200e30000f3000093c20091c0 34 21) (.L 21 0x1770001768001758001c64001a64000e58200e30001b64000d30001f6c301f74000434200408001e7400030800217830158400150c00152000081c00091c0 28 23)) = true ∧
    ckA 10 264 1 5 7 true 34 0x9511462175254521652146117511651136210621361106116211352105215211961005139510051276104610751045106510062036100610621035100510521085299521 (.X 45 0x105800104400103c00104c001348001448001060001854001654001954001e50301e74001060000e0000104c00195c001058000e84002064302074001f74001e74001c68001b68001954001854001754001654001448001348000e20001044000e1800103c000e0c000d24000c24000b24000a240008140007140006140004080003080001002 5 7 10 (.L 9 0x104400103c000d44200d24000b3c200b24000c240007302007140 17 16) (.L 21 0x105800103c001654000b3c200b24001754000a24001c5c301c68000428200408001b6800030800216c300e84000e0c000e20000e180008140006140007140 22 16)) = true ∧
    ckA 9 129 2 4 6 false 31 0x531852105218421652164211531152154215321053004308520052004238420042204206434652064201530152054305320143014205420432074388430 (.X 43 0xe74000e6c000e44000e34000e50000e4c00095030091800081800054c30050800040800070c000718000708001078000e74001070000e6c001a58001958001854001754001654000e50001000000e4c001048000e4400103c000e34000c1c000b0c000a0c00070c0009180008180007180003180005080004080003080001002 6 3 13 (.L 17 0xe74000e6c001a74201a5800196c201958001654001854001e6020107800104800103c000b48200b0c000a3c200a0c0003180 29 14) (.L 21 0x107800107000103c001878301854001770301754000a3c200a0c001654000308001958000408001b64300e6c000d10200e34000e440008443008180003180 30 16)) = true ∧
    ckA 9 129 2 4 6 true 30 0x53104310521842164356421153115215431542153211431432105308520052004238420042204206520642015301520532014205420432074398431 (.X 39 0xd6c000d3c000d30000d74000d7000177430174c00164c00127030124400155000154c001544000d74000b00000d70000d6c000b6800195400185000155000174c00164c00154c00144c001244000b40000d3c000b38000d30000b2800090c00080c0007140006140003140004080003080001002 5 3 13 (.L 7 0xd3c000d3000093c20090c00083020080c0003140 15 13) (.L 21 0xd6c000d3000166c30164c00083020080c00144c000308001850000408001a60300b68000a10200b28000b40000b380007403007140006383006140003140 27 13)) = true ∧
    ckA 10 257 2 5 7 false 36 0x63196210621952176217521652116314621162163210630053096200620052395200522052075346530762075206520463016304620162063204530153045201520532085389530 (.X 51 0x128800128000125400124400125c00126000055c300508000308000a60300a1c00081c000610000608000b1c00063c00148c001288001484001280001f74001b74001e74001c64001b64001a6400126000140000125c001458000b2400125400144c000610001244000b3c00103c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 19 0x1288001280001f88201f74001e80201e74001b74001b64001c6400237020148c00145800144c000e58200e30000d4c200d3000093000091c0 34 18) (.L 23 0x148c00148400144c001c8c301c64001a84301a64000d4c200d30001b64000430001b74000408001e7400030800207830128000110c20124400125400085430081c00091c0 35 20)) = true ∧
    ckA 10 257 2 5 7 true 35 0x6310531062195217535653175216521463116314621162163214531153153210630962006200523952005220520762075206520163046201620632045201520532085399531 (.X 45 0xf80000f44000f38000f84000f8800148430144c00198830195800175800154c001a58001574000f88000d00000f84001a60000f80000d7c001a74001e7400157400186c001c6c001a5800195800185800175800154c00144c000d48000f44000d40000f38000d30000b24000724000a240004240008140007140006140004080003080001002 5 7 13 (.L 8 0xf44000f38000b44200b24000a38200a240007240007140 17 15) (.L 23 0xf80000f38001780301758000a38200a2400185800042400186c000408001c6c000308001f70300d7c000c0c200d30000d48000d400008483008140006403006140007140 32 15)) = true ∧
    ckA 11 529 2 6 8 false 41 0x731a7210721a6218721572186217621173147211721732107300630a72007200623a6200622062057308634563076308720572086205620762047301730472017207320463016304620162063209638a630 (.X 56 0x169c00169400166400165400166c00167000056c300508000308000a70300a1c00081c000610000608000b1c0012183012440018a000169c00207c002078001898001694002484002384002284002074001f74001e7400167000180000166c001868000b2400166400185c000f3400061000165400142c301444001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 2 4 13 (.X 11 0x18a000189800186800185c001030000e5c200e30000f34000d300004342004080 30 32 9 (.L 15 0x169c00169400249c202484002294202284002384001f8c201f740020740028802018a0001898001e983020780 39 22) (.X 3 0x7607810207c0020780 26 24 17 (.L 14 0x169c00169400249c202484002294202284002384001f8c201f7400207c0020740028802018a00018680 39 22) (.L 21 0x18a00018980020a0302074001e98301e74001f7400237c30238400228400258830169400166400086430081c00091c000f24300f30001030001a403018680 40 24))) (.L 25 0x18a000186800185c0020a0302074001068201030000e5c200e30001f74000f3000237c30238400093c20091c00248400081c00279030169c0019202016640016540003543003080004080 40 24)) = true ∧
    ckA 11 529 2 6 8 true 40 0x73106310721a6215731863556317631572186217621473117314721172173214631163163210730a72007200623a620062206208720572086205620762017304720172073204620162063209639a631 (.X 48 0x119400114c00114000119800119c001698301654001b9c301b60001960001754001c6000215c30218000119c000f00001198001c68001194000f90002370302380002280002180001f74001e74001c60001b60001a60001960001754001654000f5000114c000f48001140000c28000f38000d24000c24000b24000a240008140007140006140004080003080001002 2 4 13 (.L 29 0xf90000f50000f48001e90201e74000850300814000648300614001f74000714001a7c201a60000c1c300c24001960000d2400256420119400133430114c001140000d24000b40200b24000c28000a240004282004080 36 15) (.X 6 0xf50000f48000f380003383003080004080 16 17 0 (.L 13 0xf50000f48000850300814000648300614000714000c1c300c24000d2400133430114c0011400 20 15) (.L 12 0xf50000f48000850300814000648300614000714000c1c300c24000b2400102c3011400 20 15))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c200m : ckA 7 32 0 2 4 false 19 0x6301620143014201320131016300020362004214430042003210310002023200210052186210 (.X 26 0x44800044400060c000414000614000408000608000448000444001038000f38000b34000e34000b00000b30000b2800091800080c00070c00060c0004140006140003140004080003080001002 5 3 6 (.L 15 0x448000444001048201038000f44200f38000e34000b34000b30000b2800083020080c00072820070c0003140 18 4) (.L 12 0xb34000b28000e3400072820070c000f3800030800113c3004440004080004140003140 13 11)) = true := g_10.1
lemma c_c200p : ckA 7 32 0 2 4 true 18 0x620142154201321132013101210163000203620043004200310002023200210052196211 (.X 25 0x928000920000e34000930000e3000092c000e2c000400000444001038000f34000e34000930000e30000d3000092c00092800092000070c00060c0004140003140004080003080001002 5 3 6 (.L 7 0x92800092000072820070c00062020060c0003140 10 9) (.L 12 0x930000920000d3000062020060c000f3400030800113c3004440004080004140003140 12 9)) = true := g_10.2.1
lemma c_c201m : ckA 8 64 0 3 5 false 24 0x740173015401530143012401410174000303730053144310540053004300241024004100030223102300310063187310 (.X 34 0x55c00055800050800040c00040800043000051800081800055c00055800154c00124c00144c000f44001244000f00000f4000081c000f3800040c000830000d30000430000b24000724000a240003240005180008180007180005080004080003080001002 2 3 7 (.L 14 0x55c00055800155c20154c00145820144c00124c001244000f44000f38000a38200a240003240003080 23 5) (.L 17 0xf44000f40000f38001244000b40200b24000a38200a2400124c00072400154c00071800175430055c0005180005080003080 17 15)) = true := g_10.2.2.1
lemma c_c201p : ckA 8 64 0 3 5 true 23 0x73015315431153014301241124014101231131017400030373005400530043002400410003022300310063197311 (.X 32 0xb30000b28000b34000e34000e50000b3c00113c000400001140000458001150001550000e50001048001348000b3c00113c00103c000b34000e34000b30000b2800060c00091c00061c00081c00031c0004140006140004080003080001002 2 3 7 (.L 19 0x45800041400135820134800061400104800061c00103c00091c000b3c000c24300b30000b2800091c00082820081c00060c00031c0003080 22 4) (.L 11 0xb30000b2800093020091c00082820081c00061c0006140004140004080003080 12 11)) = true := g_10.2.2.2.1
lemma c_c202m : ckA 9 132 0 4 6 false 29 0x85018401650135016401540125015101850004038400351064143410541065003500640034005400251025005100040224102400410074188410 (.X 36 0x57000056c00050800040c000408000f10300f3800051800081800057000056c001a5c00195c00185c00135400165400130000135000081c00134800040c001120301138001038000f38000d24000c24000b24000a240005180008180007180005080004080003080001002 2 3 7 (.L 16 0x57000056c001a70201a5c00186c20185c00195c001664201654001354001348000b48200b24000a240003282003080 28 5) (.L 19 0x1354001350001348001654000d50200d24000b48200b2400195830195c000c24001a5c000730200718001c683005700005180005080003080 21 19)) = true := g_10.2.2.2.2.1
lemma c_c202p : ckA 9 132 0 4 6 true 28 0x8401351164153411541135016401540125112501510124114101850004038400650035006400340054002500510004022400410074198411 (.X 34 0xd38000d30000d3c00103c00184030185c000d4400134400040000134800046c001a4c301a5c00195c00185c001650001550000d44001344001244000d3c00103c000d38000d30000a20000b1c000a1c00091c00081c0004140006140004080003080001002 2 3 7 (.L 22 0x46c00041400156c201550000614001650000a18300a1c001258201244000b1c000d44000e2c300d38000d30000b1c00093020091c000a2000081c0003202003080 27 4) (.L 12 0xd38000d30000b38200b1c00093020091c000a1c0006282006140004140004080003080 14 13)) = true := g_10.2.2.2.2.2.1
lemma c_c210m : ckA 8 64 1 3 5 false 25 0x7411731154115311042104114311421174100313731003125324541053100420041043204210032003104310321063287320 (.X 41 0xd20000d10000d60000d5c000d24000918000d1400050800081800040800070c000718000708000f50000d60000f4c000d5c001648001548001444001344001244000d24000f00000d14000f40000d20000f38000d10000c1c000b0c000a0c00070c0009180008180007180003180005080004080003080001002 6 3 9 (.L 16 0xd60000d5c00166020164800155c201548001244001444000f50000f40000f38000b40200b0c000a38200a0c0003180 24 13) (.L 17 0xf50000f4c000f38001444001344000a38200a0c001244000308001548000408001754300d5c000d10000d200008180003180 20 15)) = true := g_10.2.2.2.2.2.2.1
lemma c_c210p : ckA 8 64 1 3 5 true 24 0x731153255311042104114321431142110321321174100313731003125410531004200410421003104310321063297321 (.X 37 0xc4c000c34000c2c000c50001440000c3c000f38001340001244001240001238000c50000a00000c3c000c4c000a5c001648001544001244001440001340001240001140000f38000a1c000c34000a18000c2c000a1000090c00080c0007140006140003140004080003080001002 5 3 10 (.L 7 0xc34000c2c00093420090c00082c20080c0003140 13 12) (.L 17 0xc4c000c2c00134000082c20080c001140000308001544000408001754300a5c000a10000a1c000a180007140006140003140 19 12)) = true := g_10.2.2.2.2.2.2.2.1
lemma c_c211m : ckA 9 128 1 4 6 false 30 0x851184116511641154110521351105115211851004138410041264245420651064105410352005203510051052103420042034100410421074288420 (.X 49 0x117400117000112000110c001114000508000308000610000608001128000a1c00081c000b1c00063c001360001174001358001170001b64001764001a64001854001754001654001128001300001114001350000b2400112000134800061000110c000b3c00103c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 18 0x1174001170001b74201b64001a70201a64001764001754001854001360001350001348000e50200e30000d48200d3000093000091c0 29 17) (.L 19 0x1360001358001348001854001654000d48200d30001754000430001764000408001a64000308001c6830117000110c00112000081c00091c0 24 19)) = true := g_10.2.2.2.2.2.2.2.2.1
lemma c_c211p : ckA 9 128 1 4 6 true 29 0x84116425542164115411352105213511051152113421042142118510041384100412651064105410052035100510521034100410421074298421 (.X 43 0xe50000e3c000e34000e44001140001240000e5800164c00144c00174c001268000e58000c00000e44001754000e50000c70001768001b6800126800156000196000174c00164c00154c00144c001240001140000c20000e3c000c18000e34000c0c000b24000724000a240004240008140007140006140004080003080001002 5 7 10 (.L 8 0xe3c000e34000b3c200b24000a34200a240007240007140 15 14) (.L 19 0xe50000e3400144c000a34200a2400154c000424001560000408001960000308001c64300c70000c0c000c20000c180008140006140007140 20 14)) = true := g_10.2.2.2.2.2.2.2.2.2.1
lemma c_c212m : ckA 10 264 1 5 7 false 35 0x96119511761146117511651106213611061162119610051395100512462075244520652076104610751045106510362006203610061062103520052035100510521085289520 (.X 51 0x158800158400152000150c001514000508000308000610000608001528000a1c00081c000b1c001218301244001770001588001768001584002074001f74001e74001c64001b64001a64001528001700001514001760000b2400152000175800061000150c00142c301444001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 10 (.L 20 0x1588001584002088202074001e84201e74001f74001b7c201b64001c64001770001760001758001060201030000e58200e30000f3000093c20091c0 34 21) (.L 21 0x1770001768001758001c64001a64000e58200e30001b64000d30001f6c301f74000434200408001e7400030800217830158400150c00152000081c00091c0 28 23)) = true := g_10.2.2.2.2.2.2.2.2.2.2.1
lemma c_c212p : ckA 10 264 1 5 7 true 34 0x9511462175254521652146117511651136210621361106116211352105215211961005139510051276104610751045106510062036100610621035100510521085299521 (.X 45 0x105800104400103c00104c001348001448001060001854001654001954001e50301e74001060000e0000104c00195c001058000e84002064302074001f74001e74001c68001b68001954001854001754001654001448001348000e20001044000e1800103c000e0c000d24000c24000b24000a240008140007140006140004080003080001002 5 7 10 (.L 9 0x104400103c000d44200d24000b3c200b24000c240007302007140 17 16) (.L 21 0x105800103c001654000b3c200b24001754000a24001c5c301c68000428200408001b6800030800216c300e84000e0c000e20000e180008140006140007140 22 16)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c220m : ckA 9 129 2 4 6 false 31 0x531852105218421652164211531152154215321053004308520052004238420042204206434652064201530152054305320143014205420432074388430 (.X 43 0xe74000e6c000e44000e34000e50000e4c00095030091800081800054c30050800040800070c000718000708001078000e74001070000e6c001a58001958001854001754001654000e50001000000e4c001048000e4400103c000e34000c1c000b0c000a0c00070c0009180008180007180003180005080004080003080001002 6 3 13 (.L 17 0xe74000e6c001a74201a5800196c201958001654001854001e6020107800104800103c000b48200b0c000a3c200a0c0003180 29 14) (.L 21 0x107800107000103c001878301854001770301754000a3c200a0c001654000308001958000408001b64300e6c000d10200e34000e440008443008180003180 30 16)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c220p : ckA 9 129 2 4 6 true 30 0x53104310521842164356421153115215431542153211431432105308520052004238420042204206520642015301520532014205420432074398431 (.X 39 0xd6c000d3c000d30000d74000d7000177430174c00164c00127030124400155000154c001544000d74000b00000d70000d6c000b6800195400185000155000174c00164c00154c00144c001244000b40000d3c000b38000d30000b2800090c00080c0007140006140003140004080003080001002 5 3 13 (.L 7 0xd3c000d3000093c20090c00083020080c0003140 15 13) (.L 21 0xd6c000d3000166c30164c00083020080c00144c000308001850000408001a60300b68000a10200b28000b40000b380007403007140006383006140003140 27 13)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c221m : ckA 10 257 2 5 7 false 36 0x63196210621952176217521652116314621162163210630053096200620052395200522052075346530762075206520463016304620162063204530153045201520532085389530 (.X 51 0x128800128000125400124400125c00126000055c300508000308000a60300a1c00081c000610000608000b1c00063c00148c001288001484001280001f74001b74001e74001c64001b64001a6400126000140000125c001458000b2400125400144c000610001244000b3c00103c00063c000e30000930000d30000430000b1c000a1c00091c00081c0006080005080004080003080001002 7 9 13 (.L 19 0x1288001280001f88201f74001e80201e74001b74001b64001c6400237020148c00145800144c000e58200e30000d4c200d3000093000091c0 34 18) (.L 23 0x148c00148400144c001c8c301c64001a84301a64000d4c200d30001b64000430001b74000408001e7400030800207830128000110c20124400125400085430081c00091c0 35 20)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c221p : ckA 10 257 2 5 7 true 35 0x6310531062195217535653175216521463116314621162163214531153153210630962006200523952005220520762075206520163046201620632045201520532085399531 (.X 45 0xf80000f44000f38000f84000f8800148430144c00198830195800175800154c001a58001574000f88000d00000f84001a60000f80000d7c001a74001e7400157400186c001c6c001a5800195800185800175800154c00144c000d48000f44000d40000f38000d30000b24000724000a240004240008140007140006140004080003080001002 5 7 13 (.L 8 0xf44000f38000b44200b24000a38200a240007240007140 17 15) (.L 23 0xf80000f38001780301758000a38200a2400185800042400186c000408001c6c000308001f70300d7c000c0c200d30000d48000d400008483008140006403006140007140 32 15)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c222m : ckA 11 529 2 6 8 false 41 0x731a7210721a6218721572186217621173147211721732107300630a72007200623a6200622062057308634563076308720572086205620762047301730472017207320463016304620162063209638a630 (.X 56 0x169c00169400166400165400166c00167000056c300508000308000a70300a1c00081c000610000608000b1c0012183012440018a000169c00207c002078001898001694002484002384002284002074001f74001e7400167000180000166c001868000b2400166400185c000f3400061000165400142c301444001344001244001030000f30000e30000d30000b1c000a1c00091c00081c0006080005080004080003080001002 2 4 13 (.X 11 0x18a000189800186800185c001030000e5c200e30000f34000d300004342004080 30 32 9 (.L 15 0x169c00169400249c202484002294202284002384001f8c201f740020740028802018a0001898001e983020780 39 22) (.X 3 0x7607810207c0020780 26 24 17 (.L 14 0x169c00169400249c202484002294202284002384001f8c201f7400207c0020740028802018a00018680 39 22) (.L 21 0x18a00018980020a0302074001e98301e74001f7400237c30238400228400258830169400166400086430081c00091c000f24300f30001030001a403018680 40 24))) (.L 25 0x18a000186800185c0020a0302074001068201030000e5c200e30001f74000f3000237c30238400093c20091c00248400081c00279030169c0019202016640016540003543003080004080 40 24)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c222p : ckA 11 529 2 6 8 true 40 0x73106310721a6215731863556317631572186217621473117314721172173214631163163210730a72007200623a620062206208720572086205620762017304720172073204620162063209639a631 (.X 48 0x119400114c00114000119800119c001698301654001b9c301b60001960001754001c6000215c30218000119c000f00001198001c68001194000f90002370302380002280002180001f74001e74001c60001b60001a60001960001754001654000f5000114c000f48001140000c28000f38000d24000c24000b24000a240008140007140006140004080003080001002 2 4 13 (.L 29 0xf90000f50000f48001e90201e74000850300814000648300614001f74000714001a7c201a60000c1c300c24001960000d2400256420119400133430114c001140000d24000b40200b24000c28000a240004282004080 36 15) (.X 6 0xf50000f48000f380003383003080004080 16 17 0 (.L 13 0xf50000f48000850300814000648300614000714000c1c300c24000d2400133430114c0011400 20 15) (.L 12 0xf50000f48000850300814000648300614000714000c1c300c24000b2400102c3011400 20 15))) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_11 :
    ckA 8 80 0 2 5 false 20 0x73017201430142013201310173000203720043004200321031000202320021006218721052144210 (.X 27 0x64c00064800081400061c00081c00061000081000064c00064800113c00103c000c38000f38000c08000c34000c2c000020000a1400091400081400061c00081c00051c0006100005100003082001003 7 5 7 (.L 15 0x64c00064800114c20113c00104820103c000f38000c38000c34000c2c000a34200a1400092c20091400051c0 19 6) (.L 12 0xc38000c2c000f3800092c20091400103c00051000124030064800061000061c00051c0 14 12)) = true ∧
    ckA 8 80 0 2 5 true 19 0x7201420132113201310121017300020372004300420031000202320021006219721152154211 (.X 26 0xb30000b2800103c000b38001038000b3400103400060800064800004000113c00103c000b38001038000f38000b34000b30000b2800091400081400061c00051c0006100005100003082001003 7 5 7 (.L 7 0xb30000b2800093020091400082820081400051c0 12 11) (.L 12 0xb38000b28000f3800082820081400113c00051000124430064800061000061c00051c0 14 11)) = true ∧
    ckA 9 160 0 3 6 false 25 0x8401830154015301430124014101840003038300431054005300430024102400410003022310230031007318831063145310 (.X 35 0x76000075c000710000614000610000638000720000a2000076000075c001650001350001550001048001348001008001044000a2400103c000614000a38000038000638000d2c00092c000c2c00052c000720000a200009200007100006100005100003082001003 4 5 7 (.L 14 0x76000075c00166020165000155c20155000135000134800104800103c000c3c200c2c00052c0005100 24 7) (.L 17 0x104800104400103c001348000d44200d2c000c3c200c2c00135000092c0016500009200018583007600007200007100005100 18 16)) = true ∧
    ckA 9 160 0 3 6 true 24 0x830143115301430124112401410123113101840003038300540053004300240041000302230031007319831163155311 (.X 33 0xd38000d30000d3c00103c001058000d4400134400060800134800065c001358000058001058001250001550000d44001344001244000d3c00103c000d38000d30000814000b24000824000a2400052400061c00081c0006100005100003082001003 4 5 7 (.L 19 0x65c00061c00155c20155000081c001250000824001244000b24000d44000e2c300d38000d30000b24000a30200a240008140005240005100 23 6) (.L 11 0xd38000d30000b38200b24000a30200a2400082400081c00061c0006100005100 14 13)) = true ∧
    ckA 10 324 0 4 7 false 30 0x950194016501350164015401250151019500040394003510341054106500350064003400540025102500510004022410240041008418941074146410 (.X 37 0x774000770000710000614000610001118301140000720000a20000774000770001b60001a60001960001458001758001408001454000a2400144c000614001228301240000040001140000f2c000e2c000d2c000c2c000720000a200009200007100006100005100003082001003 4 5 7 (.L 16 0x774000770001b74201b60001970201960001a6000176820175800145800144c000d4c200d2c000c2c0005302005100 29 7) (.L 19 0x145800145400144c001758000f54200f2c000d4c200d2c001a5c301a60000e2c001b60000938200920001d6c3007740007200007100005100 22 20)) = true ∧
    ckA 10 324 0 4 7 true 29 0x94013511341154113501640154012511250151012411410195000403940065003500640034005400250051000402240041008419941174156411 (.X 35 0xf40000f38000f44001244001a48301a64000f4c00154c000608001550000670001b54301b64000064001a64001858001758000f4c00154c00144c000f44001244000f40000f38000c28000d24000c24000b24000a2400061c00081c0006100005100003082001003 4 5 7 (.L 22 0x67000061c00177020175800081c001858000c20300c2400146020144c000d24000f4c001034300f40000f38000d24000b38200b24000c28000a240005282005100 28 6) (.L 12 0xf40000f38000d40200d24000b38200b24000c2400083020081c00061c0006100005100 16 15)) = true ∧
    ckA 9 160 1 3 6 false 26 0x84118311541153110421041143114211841003138310031254105310042004104320421003200310431032107328832063245320 (.X 42 0xe28000e18000e64000e60000e2c000b20000e1c000710000a20000610000914000920000910001054000e64001050000e6000174c00164c001548001448001348000e2c001008000e1c001044000e2800103c000e18000024000d14000c14000914000b20000a200009200005200007100006100005100003082001003 8 5 10 (.L 16 0xe64000e6000176420174c00166020164c00134800154800105400104400103c000d44200d14000c3c200c140005200 25 14) (.L 17 0x105400105000103c001548001448000c3c200c1400134800051000164c000610001858300e60000e18000e28000a200005200 21 16)) = true ∧
    ckA 9 160 1 3 6 true 25 0x8311531104210411432143114211032132118410031383100312541053100420041042100310431032107329832163255321 (.X 38 0xe54000e3c000e34000e58001648000e4400114000154800144c001448001440000e58000c08000e44000e54000c6000005000174c00144c001648001548001448001348001140000c24000e3c000c20000e34000c18000b14000a1400091c00081c00051c0006100005100003082001003 7 5 10 (.L 7 0xe3c000e34000b3c200b14000a34200a1400051c0 15 14) (.L 17 0xe54000e34001548000a34200a1400134800051000174c00061000185c300c60000c18000c24000c2000091c00081c00051c0 21 14)) = true ∧
    ckA 10 320 1 4 7 false 31 0x9511941165116411541105213511051152119510041394100412542065106410541035200520351005105210342004203410041042108428942074246420 (.X 50 0x127800127400122800121400121c000710000510000818000810001230000c24000a24000d2400084400146400127800145c001274001c68001868001b6800195800185800175800123000140800121c001454000d2c00122800144c000818001214000d44000044000844001038000b38000f38000638000d24000c24000b24000a240008100007100006100005100003082001003 9 11 10 (.L 18 0x1278001274001c78201c68001b74201b6800186800185800195800146400145400144c001054201038000f4c200f38000b38000b240 30 18) (.L 19 0x146400145c00144c001958001758000f4c200f38001858000638001868000610001b68000510001d6c301274001214001228000a24000b240 25 20)) = true ∧
    ckA 10 320 1 4 7 true 30 0x941154216411541135210521351105115211342104214211951004139410041265106410541005203510051052103410041042108429942174256421 (.X 44 0x105800104400103c00104c001348001448001060001854001654001954001470001060000e0800104c00195c001058000e74001970000070001470001768001b68001954001854001754001654001448001348000e28001044000e2000103c000e14000d2c00092c000c2c00062c000a1c00091c00081c0006100005100003082001003 7 9 10 (.L 8 0x104400103c000d44200d2c000c3c200c2c00092c00091c0 17 16) (.L 19 0x105800103c001654000c3c200c2c00175400062c001768000610001b68000510001d6c300e74000e14000e28000e20000a1c00081c00091c0 22 16)) = true ∧
    ckA 11 648 1 5 8 false 36 0xa611a51176114611751165110621361106116211a6100513a51005124620452065207610461075104510651036200620361006106210352005203510051052109528a52085247520 (.X 52 0x168c00168800162800161400161c000710000510000818000810001630000c24000a24000d2400142030144c00187400168c00186c001688002178002078001f78001d68001c68001b6800163000180800161c001864000d2c00162800185c00081800161400153430154c00004c00144c001238001138001038000f38000d24000c24000b24000a240008100007100006100005100003082001003 9 11 10 (.L 20 0x168c00168800218c202178001f88201f78002078001c80201c68001d6800187400186400185c00126420123800105c201038001138000b44200b240 35 22) (.L 21 0x187400186c00185c001d68001b6800105c201038001c68000f3800207030207800063c200610001f7800051000227c301688001614001628000a24000b240 29 24)) = true ∧
    ckA 11 648 1 5 8 true 35 0xa51146214521652146117511651136210621361106116211352105215211a6100513a51005127610461075104510651006203610061062103510051052109529a52185257521 (.X 47 0x126000124c001244001254001550001650001268001a5c00185c001b5c00205830207c001268001008001254001b6400126000108800216c30217c00007c00207c001e70001d70001b5c001a5c00195c00185c00165000155000102800124c001020001244000e30001014000f2c000e2c000d2c000c2c000a1c00091c00081c0006100005100003082001003 4 6 10 (.L 26 0x1088001028001020001d88201d70000a1c00081c001e7000091c00197820195c000e24300e2c00185c000f2c00126000133c30124c001244000f2c000d44200d2c000e30000c2c0006302006100 34 16) (.X 5 0x10280010200010140005100006100 7 9 10 (.L 9 0x124c001244000f4c200f2c000d44200d2c000e2c00093820091c0 19 18) (.L 5 0x1028001020000a1c00081c00091c0 10 16))) = true ∧
    ckA 10 321 2 4 7 false 32 0x5319521052194216521642115311521542153210530043095200520042394200422042065206420153015205430532014301420542043208438943074346430 (.X 44 0xf78000f70000f48000f38000f54000f50000b54300b20000a2000075030071000061000091400092000091000117c000f78001174000f70001b5c001a5c001958001858001758000f54001108000f5000114c000f48001140000f38000024000d14000c14000914000b20000a200009200005200007100006100005100003082001003 8 5 13 (.L 17 0xf78000f70001b78201b5c001a70201a5c001758001958001f6420117c00114c001140000d4c200d14000c40200c140005200 30 15) (.L 21 0x117c00117400114000197c301958001874301858000c40200c14001758000510001a5c000610001c68300f70000e18200f38000f48000a48300a200005200 31 17)) = true ∧
    ckA 10 321 2 4 7 true 31 0x531043105219421642115311521543154215321143143210530952005200423942004220420652064201530152053201420542043208439943174356431 (.X 40 0xf70000f44000f38000f78000f7400197830195400185400147430144c00175800175400174c000f78000d08000f74000f70000d6c00005c001a5800175800195400185400175400165400144c000d48000f44000d40000f38000d30000b14000a1400091c00081c00051c0006100005100003082001003 7 5 13 (.L 7 0xf44000f38000b44200b14000a38200a1400051c0 17 15) (.L 21 0xf70000f38001870301854000a38200a14001654000510001a58000610001b68300d6c000c18200d30000d48000d4000094830091c00084030081c00051c0 28 15)) = true ∧
    ckA 11 641 2 5 8 false 37 0x631a6210621a521762175216521163146211621632106300530a62006200523a52005220520653076207520652046301630462016206320453015304520152053209538a53085347530 (.X 52 0x138c001384001358001348001360001364000760300710000510000c64300c24000a24000818000810000d2400084400159000138c001588001384002078001c78001f78001d68001c68001b6800136400150800136000155c000d2c001358001550000818001348000d44000044000844001038000b38000f38000638000d24000c24000b24000a240008100007100006100005100003082001003 9 11 13 (.L 19 0x138c00138400208c202078001f84201f78001c78001c68001d6800247420159000155c00155000105c201038000f50200f38000b38000b240 35 19) (.L 23 0x1590001588001550001d90301d68001b88301b68000f50200f38001c68000638001c78000610001f7800051000217c301384001214201348001358000a58300a24000b240 36 21)) = true ∧
    ckA 11 641 2 5 8 true 36 0x63105310621a521653175216521463116314621162163214531153153210630a62006200523a5200522052076207520652016304620162063204520152053209539a53185357531 (.X 47 0x118400114c00114000118800118c001688301654001b8c301b60001960001754001c6000177c00118c000f08001188001c68001184000f80001c7c00007c00177c001a74001e74001c60001b60001a60001960001754001654000f5000114c000f48001140000918000f38000d2c00092c000c2c00062c000a1c00091c00081c0006100005100003082001003 4 6 13 (.L 26 0xf80000f50000f48001e80201e74000a50300a1c00084830081c001a7400091c001a6000092c001960000d2c00216420118400133430114c001140000d2c000c40200c2c00091800062c0006100 32 15) (.X 6 0xf50000f48000f380005383005100006100 7 9 12 (.L 8 0x114c001140000d4c200d2c000c40200c2c00092c00091c0 19 17) (.L 7 0xf50000f48000a50300a1c00084830081c00091c0 20 15))) = true ∧
    ckA 12 1297 2 6 9 false 42 0x731b7210721b6218721572186217621173147211721732107300630b72007200623b62006220620573056307630872057208620562076204730173047201720732046301630462016206320a638b63096348630 (.X 55 0x17a0001798001768001758001770001774000770300710000510000c74300c24000a24000818000810000d2400142030144c0019a40017a000199c001798002588002488002388002178002078001f7800177400190800177000196c000d2c00176800196000113c00081800175800153430154c00004c00144c001238001138001038000f38000d24000c24000b24000a240008100007100006100005100003082001003 4 6 13 (.X 11 0x19a400199c00196c00196000123800106020103800113c000f3800063c2006100 30 33 6 (.L 21 0x1798001768002398202388000a68300a24002488000b2400209020207800112c301138001f7800123800277c20199c001b4830196c0019a40021a43021780 38 23) (.L 10 0x17a00017980025a02025880023982023880024880020902020780021780 40 23)) (.L 25 0x19a400196c0019600021a430217800126c201238001060201038002078001138002480302488000b44200b24002588000a240028943017a0001a282017680017580005583005100006100 41 25)) = true ∧
    ckA 12 1297 2 6 9 true 43 0x73106310721b621573156317631572186217621473117314721172173214631163163210730b72007200623b620a620962006220620872057208620562076201730472017207320462016206320a639b63196358631 (.X 50 0x15a000155c0015500015a40015a8001aa4301a64001fa8301f70001d70001b6400207000256c3025900015a80011080015a40020780015a000119c002680302690000090002590002384002284002070001f70001e70001d70001b64001a6400116000155c001158001550001348000e30001140000f2c000e2c000d2c000c2c000a1c00091c00081c0006100005100003082001003 4 6 13 (.L 29 0x119c00116000115800229c202284000a60300a1c00085830081c00238400091c001e8c201e70000e24300e2c001d70000f2c0028742015a000173c30155c001550000f2c000d50200d2c000e30000c2c0006302006100 39 17) (.X 6 0x11600011580011400005403005100006100 18 19 31 (.L 12 0x1160001158000a60300a1c00085830081c00091c000e24300e2c000d2c0012343013480 24 17) (.L 15 0x1160001158000a60300a1c00085830081c00091c000e24300e2c000f2c00173c30155c0015500013502013480 24 17))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_c300m : ckA 8 80 0 2 5 false 20 0x73017201430142013201310173000203720043004200321031000202320021006218721052144210 (.X 27 0x64c00064800081400061c00081c00061000081000064c00064800113c00103c000c38000f38000c08000c34000c2c000020000a1400091400081400061c00081c00051c0006100005100003082001003 7 5 7 (.L 15 0x64c00064800114c20113c00104820103c000f38000c38000c34000c2c000a34200a1400092c20091400051c0 19 6) (.L 12 0xc38000c2c000f3800092c20091400103c00051000124030064800061000061c00051c0 14 12)) = true := g_11.1
lemma c_c300p : ckA 8 80 0 2 5 true 19 0x7201420132113201310121017300020372004300420031000202320021006219721152154211 (.X 26 0xb30000b2800103c000b38001038000b3400103400060800064800004000113c00103c000b38001038000f38000b34000b30000b2800091400081400061c00051c0006100005100003082001003 7 5 7 (.L 7 0xb30000b2800093020091400082820081400051c0 12 11) (.L 12 0xb38000b28000f3800082820081400113c00051000124430064800061000061c00051c0 14 11)) = true := g_11.2.1
lemma c_c301m : ckA 9 160 0 3 6 false 25 0x8401830154015301430124014101840003038300431054005300430024102400410003022310230031007318831063145310 (.X 35 0x76000075c000710000614000610000638000720000a2000076000075c001650001350001550001048001348001008001044000a2400103c000614000a38000038000638000d2c00092c000c2c00052c000720000a200009200007100006100005100003082001003 4 5 7 (.L 14 0x76000075c00166020165000155c20155000135000134800104800103c000c3c200c2c00052c0005100 24 7) (.L 17 0x104800104400103c001348000d44200d2c000c3c200c2c00135000092c0016500009200018583007600007200007100005100 18 16)) = true := g_11.2.2.1
lemma c_c301p : ckA 9 160 0 3 6 true 24 0x830143115301430124112401410123113101840003038300540053004300240041000302230031007319831163155311 (.X 33 0xd38000d30000d3c00103c001058000d4400134400060800134800065c001358000058001058001250001550000d44001344001244000d3c00103c000d38000d30000814000b24000824000a2400052400061c00081c0006100005100003082001003 4 5 7 (.L 19 0x65c00061c00155c20155000081c001250000824001244000b24000d44000e2c300d38000d30000b24000a30200a240008140005240005100 23 6) (.L 11 0xd38000d30000b38200b24000a30200a2400082400081c00061c0006100005100 14 13)) = true := g_11.2.2.2.1
lemma c_c302m : ckA 10 324 0 4 7 false 30 0x950194016501350164015401250151019500040394003510341054106500350064003400540025102500510004022410240041008418941074146410 (.X 37 0x774000770000710000614000610001118301140000720000a20000774000770001b60001a60001960001458001758001408001454000a2400144c000614001228301240000040001140000f2c000e2c000d2c000c2c000720000a200009200007100006100005100003082001003 4 5 7 (.L 16 0x774000770001b74201b60001970201960001a6000176820175800145800144c000d4c200d2c000c2c0005302005100 29 7) (.L 19 0x145800145400144c001758000f54200f2c000d4c200d2c001a5c301a60000e2c001b60000938200920001d6c3007740007200007100005100 22 20)) = true := g_11.2.2.2.2.1
lemma c_c302p : ckA 10 324 0 4 7 true 29 0x94013511341154113501640154012511250151012411410195000403940065003500640034005400250051000402240041008419941174156411 (.X 35 0xf40000f38000f44001244001a48301a64000f4c00154c000608001550000670001b54301b64000064001a64001858001758000f4c00154c00144c000f44001244000f40000f38000c28000d24000c24000b24000a2400061c00081c0006100005100003082001003 4 5 7 (.L 22 0x67000061c00177020175800081c001858000c20300c2400146020144c000d24000f4c001034300f40000f38000d24000b38200b24000c28000a240005282005100 28 6) (.L 12 0xf40000f38000d40200d24000b38200b24000c2400083020081c00061c0006100005100 16 15)) = true := g_11.2.2.2.2.2.1
lemma c_c310m : ckA 9 160 1 3 6 false 26 0x84118311541153110421041143114211841003138310031254105310042004104320421003200310431032107328832063245320 (.X 42 0xe28000e18000e64000e60000e2c000b20000e1c000710000a20000610000914000920000910001054000e64001050000e6000174c00164c001548001448001348000e2c001008000e1c001044000e2800103c000e18000024000d14000c14000914000b20000a200009200005200007100006100005100003082001003 8 5 10 (.L 16 0xe64000e6000176420174c00166020164c00134800154800105400104400103c000d44200d14000c3c200c140005200 25 14) (.L 17 0x105400105000103c001548001448000c3c200c1400134800051000164c000610001858300e60000e18000e28000a200005200 21 16)) = true := g_11.2.2.2.2.2.2.1
lemma c_c310p : ckA 9 160 1 3 6 true 25 0x8311531104210411432143114211032132118410031383100312541053100420041042100310431032107329832163255321 (.X 38 0xe54000e3c000e34000e58001648000e4400114000154800144c001448001440000e58000c08000e44000e54000c6000005000174c00144c001648001548001448001348001140000c24000e3c000c20000e34000c18000b14000a1400091c00081c00051c0006100005100003082001003 7 5 10 (.L 7 0xe3c000e34000b3c200b14000a34200a1400051c0 15 14) (.L 17 0xe54000e34001548000a34200a1400134800051000174c00061000185c300c60000c18000c24000c2000091c00081c00051c0 21 14)) = true := g_11.2.2.2.2.2.2.2.1
lemma c_c311m : ckA 10 320 1 4 7 false 31 0x9511941165116411541105213511051152119510041394100412542065106410541035200520351005105210342004203410041042108428942074246420 (.X 50 0x127800127400122800121400121c000710000510000818000810001230000c24000a24000d2400084400146400127800145c001274001c68001868001b6800195800185800175800123000140800121c001454000d2c00122800144c000818001214000d44000044000844001038000b38000f38000638000d24000c24000b24000a240008100007100006100005100003082001003 9 11 10 (.L 18 0x1278001274001c78201c68001b74201b6800186800185800195800146400145400144c001054201038000f4c200f38000b38000b240 30 18) (.L 19 0x146400145c00144c001958001758000f4c200f38001858000638001868000610001b68000510001d6c301274001214001228000a24000b240 25 20)) = true := g_11.2.2.2.2.2.2.2.2.1
lemma c_c311p : ckA 10 320 1 4 7 true 30 0x941154216411541135210521351105115211342104214211951004139410041265106410541005203510051052103410041042108429942174256421 (.X 44 0x105800104400103c00104c001348001448001060001854001654001954001470001060000e0800104c00195c001058000e74001970000070001470001768001b68001954001854001754001654001448001348000e28001044000e2000103c000e14000d2c00092c000c2c00062c000a1c00091c00081c0006100005100003082001003 7 9 10 (.L 8 0x104400103c000d44200d2c000c3c200c2c00092c00091c0 17 16) (.L 19 0x105800103c001654000c3c200c2c00175400062c001768000610001b68000510001d6c300e74000e14000e28000e20000a1c00081c00091c0 22 16)) = true := g_11.2.2.2.2.2.2.2.2.2.1
lemma c_c312m : ckA 11 648 1 5 8 false 36 0xa611a51176114611751165110621361106116211a6100513a51005124620452065207610461075104510651036200620361006106210352005203510051052109528a52085247520 (.X 52 0x168c00168800162800161400161c000710000510000818000810001630000c24000a24000d2400142030144c00187400168c00186c001688002178002078001f78001d68001c68001b6800163000180800161c001864000d2c00162800185c00081800161400153430154c00004c00144c001238001138001038000f38000d24000c24000b24000a240008100007100006100005100003082001003 9 11 10 (.L 20 0x168c00168800218c202178001f88201f78002078001c80201c68001d6800187400186400185c00126420123800105c201038001138000b44200b240 35 22) (.L 21 0x187400186c00185c001d68001b6800105c201038001c68000f3800207030207800063c200610001f7800051000227c301688001614001628000a24000b240 29 24)) = true := g_11.2.2.2.2.2.2.2.2.2.2.1
lemma c_c312p : ckA 11 648 1 5 8 true 35 0xa51146214521652146117511651136210621361106116211352105215211a6100513a51005127610461075104510651006203610061062103510051052109529a52185257521 (.X 47 0x126000124c001244001254001550001650001268001a5c00185c001b5c00205830207c001268001008001254001b6400126000108800216c30217c00007c00207c001e70001d70001b5c001a5c00195c00185c00165000155000102800124c001020001244000e30001014000f2c000e2c000d2c000c2c000a1c00091c00081c0006100005100003082001003 4 6 10 (.L 26 0x1088001028001020001d88201d70000a1c00081c001e7000091c00197820195c000e24300e2c00185c000f2c00126000133c30124c001244000f2c000d44200d2c000e30000c2c0006302006100 34 16) (.X 5 0x10280010200010140005100006100 7 9 10 (.L 9 0x124c001244000f4c200f2c000d44200d2c000e2c00093820091c0 19 18) (.L 5 0x1028001020000a1c00081c00091c0 10 16))) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c320m : ckA 10 321 2 4 7 false 32 0x5319521052194216521642115311521542153210530043095200520042394200422042065206420153015205430532014301420542043208438943074346430 (.X 44 0xf78000f70000f48000f38000f54000f50000b54300b20000a2000075030071000061000091400092000091000117c000f78001174000f70001b5c001a5c001958001858001758000f54001108000f5000114c000f48001140000f38000024000d14000c14000914000b20000a200009200005200007100006100005100003082001003 8 5 13 (.L 17 0xf78000f70001b78201b5c001a70201a5c001758001958001f6420117c00114c001140000d4c200d14000c40200c140005200 30 15) (.L 21 0x117c00117400114000197c301958001874301858000c40200c14001758000510001a5c000610001c68300f70000e18200f38000f48000a48300a200005200 31 17)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c320p : ckA 10 321 2 4 7 true 31 0x531043105219421642115311521543154215321143143210530952005200423942004220420652064201530152053201420542043208439943174356431 (.X 40 0xf70000f44000f38000f78000f7400197830195400185400147430144c00175800175400174c000f78000d08000f74000f70000d6c00005c001a5800175800195400185400175400165400144c000d48000f44000d40000f38000d30000b14000a1400091c00081c00051c0006100005100003082001003 7 5 13 (.L 7 0xf44000f38000b44200b14000a38200a1400051c0 17 15) (.L 21 0xf70000f38001870301854000a38200a14001654000510001a58000610001b68300d6c000c18200d30000d48000d4000094830091c00084030081c00051c0 28 15)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c321m : ckA 11 641 2 5 8 false 37 0x631a6210621a521762175216521163146211621632106300530a62006200523a52005220520653076207520652046301630462016206320453015304520152053209538a53085347530 (.X 52 0x138c001384001358001348001360001364000760300710000510000c64300c24000a24000818000810000d2400084400159000138c001588001384002078001c78001f78001d68001c68001b6800136400150800136000155c000d2c001358001550000818001348000d44000044000844001038000b38000f38000638000d24000c24000b24000a240008100007100006100005100003082001003 9 11 13 (.L 19 0x138c00138400208c202078001f84201f78001c78001c68001d6800247420159000155c00155000105c201038000f50200f38000b38000b240 35 19) (.L 23 0x1590001588001550001d90301d68001b88301b68000f50200f38001c68000638001c78000610001f7800051000217c301384001214201348001358000a58300a24000b240 36 21)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c321p : ckA 11 641 2 5 8 true 36 0x63105310621a521653175216521463116314621162163214531153153210630a62006200523a5200522052076207520652016304620162063204520152053209539a53185357531 (.X 47 0x118400114c00114000118800118c001688301654001b8c301b60001960001754001c6000177c00118c000f08001188001c68001184000f80001c7c00007c00177c001a74001e74001c60001b60001a60001960001754001654000f5000114c000f48001140000918000f38000d2c00092c000c2c00062c000a1c00091c00081c0006100005100003082001003 4 6 13 (.L 26 0xf80000f50000f48001e80201e74000a50300a1c00084830081c001a7400091c001a6000092c001960000d2c00216420118400133430114c001140000d2c000c40200c2c00091800062c0006100 32 15) (.X 6 0xf50000f48000f380005383005100006100 7 9 12 (.L 8 0x114c001140000d4c200d2c000c40200c2c00092c00091c0 19 17) (.L 7 0xf50000f48000a50300a1c00084830081c00091c0 20 15))) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c322m : ckA 12 1297 2 6 9 false 42 0x731b7210721b6218721572186217621173147211721732107300630b72007200623b62006220620573056307630872057208620562076204730173047201720732046301630462016206320a638b63096348630 (.X 55 0x17a0001798001768001758001770001774000770300710000510000c74300c24000a24000818000810000d2400142030144c0019a40017a000199c001798002588002488002388002178002078001f7800177400190800177000196c000d2c00176800196000113c00081800175800153430154c00004c00144c001238001138001038000f38000d24000c24000b24000a240008100007100006100005100003082001003 4 6 13 (.X 11 0x19a400199c00196c00196000123800106020103800113c000f3800063c2006100 30 33 6 (.L 21 0x1798001768002398202388000a68300a24002488000b2400209020207800112c301138001f7800123800277c20199c001b4830196c0019a40021a43021780 38 23) (.L 10 0x17a00017980025a02025880023982023880024880020902020780021780 40 23)) (.L 25 0x19a400196c0019600021a430217800126c201238001060201038002078001138002480302488000b44200b24002588000a240028943017a0001a282017680017580005583005100006100 41 25)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_c322p : ckA 12 1297 2 6 9 true 43 0x73106310721b621573156317631572186217621473117314721172173214631163163210730b72007200623b620a620962006220620872057208620562076201730472017207320462016206320a639b63196358631 (.X 50 0x15a000155c0015500015a40015a8001aa4301a64001fa8301f70001d70001b6400207000256c3025900015a80011080015a40020780015a000119c002680302690000090002590002384002284002070001f70001e70001d70001b64001a6400116000155c001158001550001348000e30001140000f2c000e2c000d2c000c2c000a1c00091c00081c0006100005100003082001003 4 6 13 (.L 29 0x119c00116000115800229c202284000a60300a1c00085830081c00238400091c001e8c201e70000e24300e2c001d70000f2c0028742015a000173c30155c001550000f2c000d50200d2c000e30000c2c0006302006100 39 17) (.X 6 0x11600011580011400005403005100006100 18 19 31 (.L 12 0x1160001158000a60300a1c00085830081c00091c000e24300e2c000d2c0012343013480 24 17) (.L 15 0x1160001158000a60300a1c00085830081c00091c000e24300e2c000f2c00173c30155c0015500013502013480 24 17))) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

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

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := by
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

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H2 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2.sol
