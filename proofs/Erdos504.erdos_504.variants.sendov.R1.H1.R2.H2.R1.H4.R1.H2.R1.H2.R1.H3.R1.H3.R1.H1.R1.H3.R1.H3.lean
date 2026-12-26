import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
import Mathlib

/-!
# Families that jump over a gap have one common pattern

The proof is uniform in `n`.  It is a port of the sibling proof; only classes with two cells in `i, i+1, j, j+1`
need a point (`wn`), and the bad classes `Bx` with the sign true can be empty (`nx`).  The certificates are new.
1. Only the points with two cells in `i, i+1, j, j+1` and a third cell among these and the first and the last cell of each gap
   are used.  The ranges between these cells are contracted to one slot (`Lay`, `ps`).
2. A direction `d x y` is read as the order of `x` and `y` at each tick (`Zo`): the order is transitive, it flips once in a
   half turn, and it flips only in a slot where one word is constant true and the other is constant false.
3. By hypothesis each class (gap, family, sign) is early or late, with the value `V`.  For each of the 26 layouts, the wrong
   pairs of values (272 cases) are excluded by short propagation certificates (`Tr`).  The rules are the order rules, the chain
   rule for late changes, and the equal values in one class.  The kernel checks the certificates (`ck`, `ck_ok`).
4. The values that are left are the pattern of the statement (`gp_use`, `lk_use`).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1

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

/-- The code `q` belongs to one of the two families that jump over a gap: cells `A, B+1` or `A+1, B`. -/
def isF (Z A B q : ℕ) : Bool :=
  !b1 q 1 && (((Nat.beq (ei q 4) A && Nat.beq (ei q 8) (B + 1)) || (!b1 q 0 && (Nat.beq (ei q 4) (A + 1) && Nat.beq (ei q 8) B))) &&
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

/-- The classes that can be empty. -/
def Bx (i j : ℕ) (s : Bool) (u v k : ℕ) : Prop := s = true ∧ u = i + 1 ∧ v = j ∧ i + 1 < k ∧ k < j

/-- If two classes of a chain are not in this list, then no class between them is in it. -/
lemma bx_mid {i j u v k k' m : ℕ} {s : Bool} (h1 : ¬ Bx i j s u v k) (hu : u < k ∨ k' < u) (hv : v < k ∨ k' < v) (a : k ≤ m) (c : m < k') :
    ¬ Bx i j s u v m := by
  rintro ⟨hs, e, e', g1, g2⟩
  exact h1 ⟨hs, e, e', by omega, by omega⟩

/-- The test for a code. -/
def nx (A B q : ℕ) : Bool :=
  !(b1 q 0 && (Nat.beq (ei q 4) (A + 1) && (Nat.beq (ei q 8) B && (Nat.blt (A + 1) (ei q 12) && Nat.blt (ei q 12) B))))

/-- Cells of the window. -/
def wn (i j e : ℕ) : Bool := (Nat.beq e i || Nat.beq e (i + 1)) || (Nat.beq e j || Nat.beq e (j + 1))

def okc (Z i j x1 v1 x2 v2 : ℕ) (q : ℕ) : Bool :=
  bif b1 q 1 then Nat.beq (ei q 4) i && Nat.beq (ei q 8) j else
  bif Nat.beq (fg q) 0 then Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) && (wn i j (ei q 4) && (wn i j (ei q 8) && nx i j q)))))) else
  isF Z i j q && ((Nat.beq (gi i j q) x1 && Nat.beq (fg q) (v1 + 1)) || (Nat.beq (gi i j q) x2 && Nat.beq (fg q) (v2 + 1)))

def ckA (Z f i j x1 v1 x2 v2 : ℕ) (P Q : ℕ) (T : Tr) : Bool :=
  Nat.ble P 64 && (allb P (fun p => okc Z i j x1 v1 x2 v2 (cd Q p)) &&
  frc (SL Z f) fun S => frc (tab (fun k => us S (wd (cd Q (k / 8)) (k % 8))) (8 * P)) fun U =>
  frc (tab (fun k => us S (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)) fun D =>
  frc (bits (fun k => bad S (cd Q (k / 8)) (k % 8)) (8 * P)) fun rm => ck P U D (df Q) (im Z i j Q) T 0 rm)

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
  rintro ⟨hs, e, e', g1, g2⟩
  unfold nx at h
  rw [hs, Bool.true_and, Bool.not_eq_true'] at h
  refine Bool.eq_false_iff.mp h ?_
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]
  exact ⟨iq h4 hA (e.trans kA.2.symm), iq h8 (by omega) (e'.trans kB.1.symm), lq hA h12 (by rw [kA.2]; exact g1),
    lq h12 (by omega) (by rw [kB.1]; exact g2)⟩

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
    {i j : ℕ} (hij : i + 1 < j) (hj : j < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ¬ Bx i j s u v k → ∃ x, Wc n (b x) s u v k) {x y : Fin N} {V : ℕ → ℕ}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))
    (hV : ∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (Wc n (b p) s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        V (4 * (if k < i then 0 else if k < j then 1 else 2) + 0 + (if s = true then 1 else 0)) = 1)) ∧
      (s = false → Wc n (b p) s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        V (4 * (if k < i then 0 else if k < j then 1 else 2) + 2 + (if s = true then 1 else 0)) = 1)))
    {A B : ℕ} (hA : A + 1 < Z) (hB : B + 1 < Z)
    (kA : κ A = i ∧ κ (A + 1) = i + 1) (kB : κ B = j ∧ κ (B + 1) = j + 1) (AB : A + 1 < B)
    {x1 v1 x2 v2 : ℕ} (V1 : V x1 = v1) (V2 : V x2 = v2)
    {P Q : ℕ} {T : Tr} (h : ckA Z f A B x1 v1 x2 v2 P Q T = true) : False := by
  have isF_ok : ∀ r, isF Z A B r = true → b1 r 1 = false ∧ ei r 4 < ei r 8 ∧ ei r 8 < Z ∧ ei r 12 < Z ∧
      ei r 12 ≠ ei r 4 ∧ ei r 12 ≠ ei r 8 ∧ ∀ z, Wc n (b z) (b1 r 0) (κ (ei r 4)) (κ (ei r 8)) (κ (ei r 12)) →
        (b z (2 * κ (ei r 12) + 2) = b z (2 * κ (ei r 12) + 1) ↔ V (gi A B r) = 1) := by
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
    rcases h1 with ⟨e1, e2⟩ | ⟨e0, e1, e2⟩
    · refine ⟨h0, by omega, by omega, h2, by omega, by omega, fun z hz => ?_⟩
      rw [e1, e2, kA.1, kB.2] at hz
      have := (hV _ _ z (by omega) n1 n2 n3 n4).1 hz
      simp only [c1, c2] at this
      rw [this, gi, if_pos e1]
    · refine ⟨h0, by omega, by omega, h2, by omega, by omega, fun z hz => ?_⟩
      rw [e1, e2, kA.2, kB.1] at hz
      have := (hV _ _ z (by omega) n1 n2 n3 n4).2 e0 hz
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
    simp only [isF, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hr
    rcases hr.2.1 with ⟨a1, a2⟩ | ⟨a0, a1, a2⟩
    · rw [a1, a2]; exact ⟨Or.inl kA.1, Or.inr (Or.inr (Or.inr kB.2)), fun h => by have h := h.2; rw [kA.1, kB.2] at h; omega⟩
    · rw [a1, a2]; exact ⟨Or.inr (Or.inl kA.2), Or.inr (Or.inr (Or.inl kB.1)), fun h => by have a := h.1; rw [a0] at a; exact absurd a (by decide)⟩
  have ex : ∀ r, okc Z A B x1 v1 x2 v2 r = true → ∃ z m, Mm n Z (SL Z f) κ r (b z) m := by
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
        rw [t2, cond_false, Bool.and_eq_true] at hr
        obtain ⟨h0, h3⟩ := hr
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h3
        obtain ⟨-, g1, g2, g3, g4, g5, g6⟩ := isF_ok r h0
        have T1 := Y.top g2
        have T2 := Y.top g3
        obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj g1 g2) (by omega) (by omega) (Y.ne g3 (by omega) g4) (Y.ne g3 g2 g5) (wfix r h0).1 (wfix r h0).2.1 (wfix r h0).2.2
        have g6 := g6 z hz
        refine ⟨z, mm_std Y t1 (by omega) g2 g3 (by omega) g4 g5 hz (isl z) (fun e => ?_) (fun e => ?_)⟩
        · intro hh
          have := g6.mp hh
          rcases h3 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a] at this <;> omega
        · refine g6.mpr ?_
          rcases h3 with ⟨a, a'⟩ | ⟨a, a'⟩ <;> rw [a] <;> omega
  rw [ckA, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨hP, hQ, h⟩ := h
  have hQ := allb_spec hQ
  have wok : ∀ r, okc Z A B x1 v1 x2 v2 r = true → b1 r 1 = false → (κ (ei r 4) = i ∨ κ (ei r 4) = i + 1 ∨ κ (ei r 4) = j ∨ κ (ei r 4) = j + 1) ∧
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
      have o1 : κ (ei (cd Q u) 4) < κ (ei (cd Q u) 12) ∨ κ (ei (cd Q u) 12) + r < κ (ei (cd Q u) 4) := by
        rw [← hr]
        rcases i8 with i8 | i8
        · exact Or.inl (Y.inj i8 (by omega))
        · exact Or.inr (Y.inj i8 (by omega))
      have o2 : κ (ei (cd Q u) 8) < κ (ei (cd Q u) 12) ∨ κ (ei (cd Q u) 12) + r < κ (ei (cd Q u) 8) := by
        rw [← hr]
        rcases i9 with i9 | i9
        · exact Or.inl (Y.inj i9 (by omega))
        · exact Or.inr (Y.inj i9 (by omega))
      refine chain bd rev anti isl fit (fun k g1 g2 h1 h2 h3 => full _ _ _ k (Y.inj i10 i11) (by omega) h1 h2 h3 W.1 W.2.1 (bx_mid W.2.2 o1 o2 g1 g2)) (Y.inj i10 i11) (by omega) w1 h4 r _ le_rfl (by omega) ?_ ?_ w2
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
    ckA 5 0 0 2 9 0 8 0 14 0x43054201310132012101020342103210430442003100020232002100 (.L 37 0x200000230000600000c28000718000a2400081c00081000040400010000082400081c00081000023000020000082c000a2c000a2400020c00010c000100000d30000d28000c2800082c000a2c000824000a2400081c00051000071800050400040400020c00010c0002000001000 0 2) = true ∧
    ckA 5 0 0 2 9 1 8 1 17 0x43094211420132113101320121014308020343104210420032103100020232002100 (.X 22 0x23c000240000238000f34000e2c000830000d30000b30000828000b2800081c00081800082400081400071000061000050400020c00040c00010c0002000001000 1 5 12 (.L 5 0x20c00020000010c0001000005040 3 2) (.X 6 0x83000082800081c0008180008140005040 4 6 13 (.L 11 0x830000828000b30000b28000e2c00023800020c00020000040c0004000006100 12 8) (.L 13 0x23c00023800020c000f34000e2c00040c000d30000b3000071000083000081c0008180006100 15 2))) = true ∧
    ckA 5 0 0 2 8 0 10 0 12 0x20243043200020331014201210132012100310042143210 (.L 19 0x72000052000071000051000061000062c00032c00022c00062c000224000a240007200005200007100006100005100003000002000001000 8 7) = true ∧
    ckA 5 0 0 2 8 1 10 1 16 0x4201430802024301420021003200421842113201020332113101310043103210 (.X 21 0x234000f34000a34000d1c000f18000e14000b14000114000d30000630000224000b24000a2400012000052000071000060c00050c00040c0002000001000 8 1 10 (.L 8 0x234000a34000224000a24000b24000b140001140001200 13 2) (.L 15 0x234000f34000d30000d1c000200000f1800063000071000010000060c00040c00011400050c0005200001200 13 2)) = true ∧
    ckA 6 16 0 2 9 0 8 0 17 0x52014305420131013201210152100203520042103210430442003100020232002100 (.L 42 0x600000718000200000a1c300928000240000920000e40200e30000420200404000c2c00010000092c000928000920000200000240000934000c34000c2c00020c00010c000100000240000f38000f30000e30000934000c3400092c000c2c00092800092000051000071800050400040400020c00010c0002000001000 0 6) = true ∧
    ckA 6 16 0 2 9 1 8 1 22 0x5211530952014211420132113101320121015310521053080203520043104210420032103100020232002100 (.X 22 0x25400025000024c00124000113800093c00103c000e3c000934000e3400093000092c00092800092000071000061000050400020c00040c00010c0002000001000 1 5 13 (.L 5 0x20c00020000010c0001000005040 3 2) (.X 7 0x93c00093400093000092c0009200005202005040 4 6 12 (.L 12 0x93c000934000e3c000e3400113800134430024c00020c00020000040c0004000006100 15 9) (.L 17 0x25400024c00020c00125420124000114c20113800040c00103c000e3c00071000093c000c1c30093000092c00062c2006100 21 2))) = true ∧
    ckA 6 16 0 2 8 0 10 0 13 0x5201420131010203320121014214321043043200310002022100 (.L 22 0x92800091c00082800081c000b20000c2c300130000108000308000100000500000130000b2000092800082800091c00081c00061400040c0001080003080001000 10 9) = true ∧
    ckA 6 16 0 2 8 1 10 1 21 0x320042002100520131005301321043105308020252115310321142114301310142013201020352005218 (.X 21 0x1250001440000e4000144c00122c00112c00102c000520000b3c000e34000c08000508000b2800022400081c00020400060c00050c00040c0002000001000 0 1 4 (.L 9 0x122c00102c00125000144000144c00014c3002040002000001000 11 18) (.L 20 0xb28000b3c00112c00102c00072820081c00063c20060c00044420040c000e4000052000050c000e340005080009343002240002040080041001000 10 11)) = true ∧
    ckA 5 0 0 3 5 0 4 0 14 0x3022404410024050303410143002300430131012301431031002310 (.L 29 0xd0400010000053400020000050c00022400040c000724000718000224000910000118000100000920000534000724000224000910000d04000d2c000c2c000a2000092000071800011800050c00040c0002000001000 1 13) = true ∧
    ckA 5 0 0 3 5 1 4 1 14 0x43112409430124114101431003032408430024104100030223103100 (.L 28 0x120000720000100000724000200000a2400020c00040c000a3400042000012000020c000200000234000a3400022c000c2c000724000a2400072000042000012000071400061400020c00040c0002000001000 8 1) = true ∧
    ckA 5 0 0 3 4 0 6 0 11 0x43012401410103032301310124044100030223143100 (.L 17 0x72000071400092000061400092800062800022800092800062800072000092000071400061400020c00040c0002000001000 8 7) = true ∧
    ckA 5 0 0 3 4 1 6 1 11 0x43110302430124112401410123184310030324084300 (.L 17 0x92800072800092000062000071400061400092800072800092000062000021400071400061400020c00040c0002000001000 10 9) = true ∧
    ckA 6 0 0 3 5 0 4 0 17 0x53014301240541012301310103035310431053004300240441000302231023003100 (.L 36 0x220000200000920000300000a24000340000a1c00103c000718000c3c000118000c2c000200000100000a2c000a24000a1c00030000034000103c000c3c000a34000e34000a2c000c2c000a24000a1c0009200002200007180001180003100005100003000002000001000 8 2) = true ∧
    ckA 6 0 0 3 5 1 4 1 21 0x531143115401240953014301241141010303541053104310540024085300430024104100030223103100 (.X 35 0x20c00020000025000024000103c000c34000c2c000c28000c18000614000250000248000240000e4c00144c00123c00113c00103c000c34000e34000c2c000c28000c20000c18000b24000424000a2400012400081400071400061400020c00040c0002000001000 9 10 15 (.L 7 0x20c00020000040c000100000424000124000a240 3 2) (.L 12 0x25000020c00144c00040c000e4c000424000e34000b24000c34000c2c000c28000a240 20 2)) = true ∧
    ckA 6 0 0 3 4 0 6 0 12 0x530143012401410103032301310124044100030223143100 (.L 19 0x720000714000920000614000928000628000b2800022c000928000b2800062800072000092000071400061400020c00040c0002000001000 8 7) = true ∧
    ckA 6 0 0 3 4 1 6 1 20 0x53114311540153014301241124014101030354105310231843105400240853004300030224104100 (.L 43 0x24c00024400024000020000134800113c00103c000100000e48000d3c00011c000e30000d30000a1c000b30000b28000b1000040c00024c000244000240000e4800134800113c000d3c00103c000b30000e30000d30000b28000b24000120000b18000b10000a1c00011c00091c00081c00060c00050c00040c0002000001000 19 2) = true ∧
    ckA 6 0 0 3 9 0 8 0 19 0x3101030354045300240041012301240143015405231053104310430023005301310041000302 (.L 46 0x71800081800074400080800113c000200000f14000300000510000328000808000210000c28000300000200000c4800010000074400114800113c000e04000510000d44000744000c4800114800103c00113c000808000e14001014000f14000e04000d2c000c28000328000b28000324000a240008180007180002100005100003000002000001000 6 7) = true ∧
    ckA 6 0 0 3 9 1 8 1 24 0x540953114311530143012411240141012301310154080303541053104310530043002410240041000302231023003100 (.X 31 0x35800035c00035000125400165400114c00144c000f4c000c40001240001140000c38000f38000c2c000c28000608000c34000c20000b24000624000a2400022400051c00081c00011c0003100006100005100003000002000001000 9 6 9 (.X 15 0x8624100c40000c38000c28000c2000081c00011c0002000001000003580003500003000003100006100006240 9 10 16 (.L 12 0xc40000c38001140000f3800114c000f4c00144c000350000300000200000224000a240 16 12) (.L 11 0x35800035000165400144c00125400114c001240001140000c40000c28000a240 22 3)) (.L 13 0x31000030000051000010000051c00011c00081c000c20000c2c000c28000b24000a240006240 4 3)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_001_9e_8e : ckA 5 0 0 2 9 0 8 0 14 0x43054201310132012101020342103210430442003100020232002100 (.L 37 0x200000230000600000c28000718000a2400081c00081000040400010000082400081c00081000023000020000082c000a2c000a2400020c00010c000100000d30000d28000c2800082c000a2c000824000a2400081c00051000071800050400040400020c00010c0002000001000 0 2) = true := g_0.1
lemma c_001_9l_8l : ckA 5 0 0 2 9 1 8 1 17 0x43094211420132113101320121014308020343104210420032103100020232002100 (.X 22 0x23c000240000238000f34000e2c000830000d30000b30000828000b2800081c00081800082400081400071000061000050400020c00040c00010c0002000001000 1 5 12 (.L 5 0x20c00020000010c0001000005040 3 2) (.X 6 0x83000082800081c0008180008140005040 4 6 13 (.L 11 0x830000828000b30000b28000e2c00023800020c00020000040c0004000006100 12 8) (.L 13 0x23c00023800020c000f34000e2c00040c000d30000b3000071000083000081c0008180006100 15 2))) = true := g_0.2.1
lemma c_001_8e_10e : ckA 5 0 0 2 8 0 10 0 12 0x20243043200020331014201210132012100310042143210 (.L 19 0x72000052000071000051000061000062c00032c00022c00062c000224000a240007200005200007100006100005100003000002000001000 8 7) = true := g_0.2.2.1
lemma c_001_8l_10l : ckA 5 0 0 2 8 1 10 1 16 0x4201430802024301420021003200421842113201020332113101310043103210 (.X 21 0x234000f34000a34000d1c000f18000e14000b14000114000d30000630000224000b24000a2400012000052000071000060c00050c00040c0002000001000 8 1 10 (.L 8 0x234000a34000224000a24000b24000b140001140001200 13 2) (.L 15 0x234000f34000d30000d1c000200000f1800063000071000010000060c00040c00011400050c0005200001200 13 2)) = true := g_0.2.2.2.1
lemma c_002_9e_8e : ckA 6 16 0 2 9 0 8 0 17 0x52014305420131013201210152100203520042103210430442003100020232002100 (.L 42 0x600000718000200000a1c300928000240000920000e40200e30000420200404000c2c00010000092c000928000920000200000240000934000c34000c2c00020c00010c000100000240000f38000f30000e30000934000c3400092c000c2c00092800092000051000071800050400040400020c00010c0002000001000 0 6) = true := g_0.2.2.2.2.1
lemma c_002_9l_8l : ckA 6 16 0 2 9 1 8 1 22 0x5211530952014211420132113101320121015310521053080203520043104210420032103100020232002100 (.X 22 0x25400025000024c00124000113800093c00103c000e3c000934000e3400093000092c00092800092000071000061000050400020c00040c00010c0002000001000 1 5 13 (.L 5 0x20c00020000010c0001000005040 3 2) (.X 7 0x93c00093400093000092c0009200005202005040 4 6 12 (.L 12 0x93c000934000e3c000e3400113800134430024c00020c00020000040c0004000006100 15 9) (.L 17 0x25400024c00020c00125420124000114c20113800040c00103c000e3c00071000093c000c1c30093000092c00062c2006100 21 2))) = true := g_0.2.2.2.2.2.1
lemma c_002_8e_10e : ckA 6 16 0 2 8 0 10 0 13 0x5201420131010203320121014214321043043200310002022100 (.L 22 0x92800091c00082800081c000b20000c2c300130000108000308000100000500000130000b2000092800082800091c00081c00061400040c0001080003080001000 10 9) = true := g_0.2.2.2.2.2.2.1
lemma c_002_8l_10l : ckA 6 16 0 2 8 1 10 1 21 0x320042002100520131005301321043105308020252115310321142114301310142013201020352005218 (.X 21 0x1250001440000e4000144c00122c00112c00102c000520000b3c000e34000c08000508000b2800022400081c00020400060c00050c00040c0002000001000 0 1 4 (.L 9 0x122c00102c00125000144000144c00014c3002040002000001000 11 18) (.L 20 0xb28000b3c00112c00102c00072820081c00063c20060c00044420040c000e4000052000050c000e340005080009343002240002040080041001000 10 11)) = true := g_0.2.2.2.2.2.2.2.1
lemma c_010_5e_4e : ckA 5 0 0 3 5 0 4 0 14 0x3022404410024050303410143002300430131012301431031002310 (.L 29 0xd0400010000053400020000050c00022400040c000724000718000224000910000118000100000920000534000724000224000910000d04000d2c000c2c000a2000092000071800011800050c00040c0002000001000 1 13) = true := g_0.2.2.2.2.2.2.2.2.1
lemma c_010_5l_4l : ckA 5 0 0 3 5 1 4 1 14 0x43112409430124114101431003032408430024104100030223103100 (.L 28 0x120000720000100000724000200000a2400020c00040c000a3400042000012000020c000200000234000a3400022c000c2c000724000a2400072000042000012000071400061400020c00040c0002000001000 8 1) = true := g_0.2.2.2.2.2.2.2.2.2.1
lemma c_010_4e_6e : ckA 5 0 0 3 4 0 6 0 11 0x43012401410103032301310124044100030223143100 (.L 17 0x72000071400092000061400092800062800022800092800062800072000092000071400061400020c00040c0002000001000 8 7) = true := g_0.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_4l_6l : ckA 5 0 0 3 4 1 6 1 11 0x43110302430124112401410123184310030324084300 (.L 17 0x92800072800092000062000071400061400092800072800092000062000021400071400061400020c00040c0002000001000 10 9) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_5e_4e : ckA 6 0 0 3 5 0 4 0 17 0x53014301240541012301310103035310431053004300240441000302231023003100 (.L 36 0x220000200000920000300000a24000340000a1c00103c000718000c3c000118000c2c000200000100000a2c000a24000a1c00030000034000103c000c3c000a34000e34000a2c000c2c000a24000a1c0009200002200007180001180003100005100003000002000001000 8 2) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_5l_4l : ckA 6 0 0 3 5 1 4 1 21 0x531143115401240953014301241141010303541053104310540024085300430024104100030223103100 (.X 35 0x20c00020000025000024000103c000c34000c2c000c28000c18000614000250000248000240000e4c00144c00123c00113c00103c000c34000e34000c2c000c28000c20000c18000b24000424000a2400012400081400071400061400020c00040c0002000001000 9 10 15 (.L 7 0x20c00020000040c000100000424000124000a240 3 2) (.L 12 0x25000020c00144c00040c000e4c000424000e34000b24000c34000c2c000c28000a240 20 2)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_4e_6e : ckA 6 0 0 3 4 0 6 0 12 0x530143012401410103032301310124044100030223143100 (.L 19 0x720000714000920000614000928000628000b2800022c000928000b2800062800072000092000071400061400020c00040c0002000001000 8 7) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_4l_6l : ckA 6 0 0 3 4 1 6 1 20 0x53114311540153014301241124014101030354105310231843105400240853004300030224104100 (.L 43 0x24c00024400024000020000134800113c00103c000100000e48000d3c00011c000e30000d30000a1c000b30000b28000b1000040c00024c000244000240000e4800134800113c000d3c00103c000b30000e30000d30000b28000b24000120000b18000b10000a1c00011c00091c00081c00060c00050c00040c0002000001000 19 2) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_9e_8e : ckA 6 0 0 3 9 0 8 0 19 0x3101030354045300240041012301240143015405231053104310430023005301310041000302 (.L 46 0x71800081800074400080800113c000200000f14000300000510000328000808000210000c28000300000200000c4800010000074400114800113c000e04000510000d44000744000c4800114800103c00113c000808000e14001014000f14000e04000d2c000c28000328000b28000324000a240008180007180002100005100003000002000001000 6 7) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_9l_8l : ckA 6 0 0 3 9 1 8 1 24 0x540953114311530143012411240141012301310154080303541053104310530043002410240041000302231023003100 (.X 31 0x35800035c00035000125400165400114c00144c000f4c000c40001240001140000c38000f38000c2c000c28000608000c34000c20000b24000624000a2400022400051c00081c00011c0003100006100005100003000002000001000 9 6 9 (.X 15 0x8624100c40000c38000c28000c2000081c00011c0002000001000003580003500003000003100006100006240 9 10 16 (.L 12 0xc40000c38001140000f3800114c000f4c00144c000350000300000200000224000a240 16 12) (.L 11 0x35800035000165400144c00125400114c001240001140000c40000c28000a240 22 3)) (.L 13 0x31000030000051000010000051c00011c00081c000c20000c2c000c28000b24000a240006240 4 3)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_1 :
    ckA 6 0 0 3 8 0 10 0 17 0x24004100030253012401430124104300540431002310230143105314410131010303 (.L 28 0x200000100000c08000504000c2c00052c000d2c000d38000f3800103c001028000f28000c08001024000d38000f38000738000d2c000c2c00052c000a1000092000071800041800050400040c0002000001000 0 2) = true ∧
    ckA 6 0 0 3 8 1 10 1 21 0x240023003100530143015401541053184310410024100302431153114300530024012411410103035408 (.X 25 0x141800142c00124c00064c001224001124000b24000c3800114000044000093c00103c000e04000d0400080c000c28000b2800091c00081c0006140001140004080001080003080001000 5 6 16 (.L 18 0xb2400112400093c00091c000b2800114000103c00081c000c2800044000080c000c38000408000308000e040001080001140006140 9 11) (.L 7 0xb2400122400142c00124c00141800064c0006140 9 11)) = true ∧
    ckA 6 0 0 3 5 0 9 1 19 0x2400230023014301540953010302410024103101531043005300240503034101431031002310 (.X 32 0xb30000130000d30000f34000f4000094000091000081000041800040c00121c00122c000744001104000940000f40000220000f34000b30000130000e30000d30000228000b2800091000081000071800041800050c00040c0002000001000 6 7 16 (.L 10 0xb30000130000b280001000002280002000002200008100004180007180 12 11) (.L 7 0xb3000013000122c00110400121c0007440007180 12 11)) = true ∧
    ckA 6 0 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true ∧
    ckA 7 32 0 3 5 0 4 0 20 0x23102300431053104300530043015301230131013100240441000302630141012405631003036300 (.L 36 0x100000108000e00200f3800100820114000123c00134400094800094c000918000614000c14200d3000091800061c00010800010000094800094c00134400123c001140000b34000f38000d30000b28000a0400040400091800081c00061c00061400040c0001080001000 0 1) = true ∧
    ckA 7 32 0 3 5 1 4 1 28 0x5301531163105300640054002310241141010303630064016311310064112409430154012410410043115411030263014310531043002408 (.X 39 0xf14000e14000d1400052000194800124c001244001014000a40200b28000510001b10200b6c00141c00076800194800174800184420180400165c201604000e5400035400144c00124c001244001014000f14000e14000d14000324000b30000b280005200009200007180005100003080001000 2 3 15 (.L 12 0xf14000d14001a3c20076800063420071800141c00144c00124c0019480002642003080 5 15) (.L 7 0xe14000520000e540009200003540003240003080 5 14)) = true ∧
    ckA 7 32 0 3 4 0 6 0 13 0x6301530143012401410103032301310124044100030223143100 (.L 20 0x720000714000920000614000928000628000b28000c2c300230000928000b2800062800072000092000071400061400020c00040c0002000001000 8 7) = true ∧
    ckA 7 32 0 3 4 1 6 1 27 0x631164016301531143115401530143012411240141016410030363005410631053102318431064005400240853004300030224104100 (.L 50 0x26800026400026000020000176820175800156420154c00146020144c00010000125800114c000120001240001140000c20000e40000f30300e3c000e3400043420040c00026800026400026000125800175800154c00114c00144c000e40001240001140000e3c000e2c000124000e1c000e34000c20000120000a2c200a2000092000061c20060c00050c00040c0002000001000 26 2) = true ∧
    ckA 7 32 0 3 9 0 8 0 22 0x6301540553014301240141012301310163100303630053104310540453004300240041000302231023003100 (.L 54 0x224000200000a24000300000d28300c34000354000c2c00135420134800072c200718000f48000118000f38000200000100000c38000c34000c2c000354000300000c40000310001140000510001148000f4800051800011800035400144c001448001148001348000f48000c40001140000c38000f38000c34000c2c00081c000a240002240008180005180007180001180003100005100003000002000001000 9 2) = true ∧
    ckA 7 32 0 3 9 1 8 1 29 0x63116409630153114311530143012411240141012301310164106310640803036300541053104310530043002410240041000302231023003100 (.X 31 0x37000036c000368001560001960001458001758001258000d4c00154c00144c000d44001244000d40000d3c000d38000d30000204000b24000624000a2400022400051c00081c00011c0003100006100005100003000002000001000 0 1 7 (.X 10 0x8100100d4c000d44000d40000d3c000d3000083020081c00011c0001000 9 10 15 (.L 16 0xd4c000d4400144c001244001458001258001758001a5c300368000310000300000610000200000624000224000a240 19 13) (.L 20 0x37000036800031000197020196000176820175800061000156000145800062400154c00144c000b24000d4c00102c300d40000d3c000a3c200a240 28 3)) (.L 16 0xd40000d3c000d30000b40200b24000a3c200a2400083020081c00062400051c0006100005100003100003000001000 16 13)) = true ∧
    ckA 7 32 0 3 8 0 10 0 20 0x53142301530163003101030343014101240131004310230023100302630154045300430041002400 (.L 43 0xf38000c3800123c000c2c001038000d48000d2c00034020020c000d44000220000a2000054430061400081c000a18000a1c00011800010000091c000200000d48000a20000220000a1800011800094c00123c000d44000210001038000f38000c38000d2c000c2c000a1c00091c00081c00061400020c00040c0002000001000 14 15) = true ∧
    ckA 7 32 0 3 8 1 10 1 26 0x63116401630153114311540153014301241124014101641063186408030363005410431053004300241024004100030223003100 (.X 25 0x26400026000025c001154001654001448001048001348000b3c00113c00103c000b38000b34000b30000b2800092000052000041800071800011800020c00050c00040c0002000001000 0 1 6 (.L 25 0x26400026000025c00020c00166420165400146020144800135c20134800050c00115400104800052000113c00103c000920000b3c000e24300b38000b280007282007180001180001000 25 2) (.L 22 0x26000020c00146020144800050c00104800052000103c000920000b3c000e24300b38000b2800072820071800041800050c00040c00026000020c0002000001000 24 2)) = true ∧
    ckA 7 32 0 3 5 0 9 1 22 0x6409630153014301240541012301310163100303630053104310530043002410240041000302231023003100 (.X 32 0x310000300000350001350201348000f48000f38000c38000c34000c2c000354000350001348000f48000c40001140000c38000f38000c34000c2c000624000a2400022400051c00081c00011c0003100006100005100003000002000001000 0 1 6 (.L 14 0x310000300000610000200000624000224000a24000d28300c34000c2c00082c20081c00011c0001000 4 3) (.L 13 0xc34000c2c000a34200a2400082c20081c00062400051c0006100005100003100003000001000 13 12)) = true ∧
    ckA 7 32 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true ∧
    ckA 6 4 0 4 5 0 4 0 17 0x34015401250551012401410134105410040334005400250451000402241024004100 (.L 33 0x30000033c00020000103c000a08300a24000c40200c2c00082400081800071800020000011c20010000082c00082400081800030000033c00103c000834000e3400082c000c2c000824000a240008180007180003100005100003000002000001000 0 3) = true ∧
    ckA 6 4 0 4 5 1 4 1 17 0x35115411350954012511510135103410541004033508540025105100040224104100 (.L 31 0x92000072000012420010000072c000200000c2c00020c00040c00103030103c000a10300a2000092000020c00020000023c00103c000234000e3400072c000c2c000720000a2000092000071400061400020c00040c0002000001000 8 9) = true ∧
    ckA 6 4 0 4 4 0 6 0 13 0x3501410024142401540134014101040351012501040225045100 (.L 18 0x62400061400072430081c00041400040c000c0c300c2000022000022c000b2800062400081c00041400061400040c0002000001000 9 6) = true ∧
    ckA 6 4 0 4 4 1 6 1 13 0x3511541104023501540125112501510134185410040335085400 (.L 19 0xa2c000c2c000a20000920000730200714000624200614000a2c000c2c000a2000092000021400071400061400020c00040c0002000001000 11 10) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_011_8e_10e : ckA 6 0 0 3 8 0 10 0 17 0x24004100030253012401430124104300540431002310230143105314410131010303 (.L 28 0x200000100000c08000504000c2c00052c000d2c000d38000f3800103c001028000f28000c08001024000d38000f38000738000d2c000c2c00052c000a1000092000071800041800050400040c0002000001000 0 2) = true := g_1.1
lemma c_011_8l_10l : ckA 6 0 0 3 8 1 10 1 21 0x240023003100530143015401541053184310410024100302431153114300530024012411410103035408 (.X 25 0x141800142c00124c00064c001224001124000b24000c3800114000044000093c00103c000e04000d0400080c000c28000b2800091c00081c0006140001140004080001080003080001000 5 6 16 (.L 18 0xb2400112400093c00091c000b2800114000103c00081c000c2800044000080c000c38000408000308000e040001080001140006140 9 11) (.L 7 0xb2400122400142c00124c00141800064c0006140 9 11)) = true := g_1.2.1
lemma c_011_5e_9l : ckA 6 0 0 3 5 0 9 1 19 0x2400230023014301540953010302410024103101531043005300240503034101431031002310 (.X 32 0xb30000130000d30000f34000f4000094000091000081000041800040c00121c00122c000744001104000940000f40000220000f34000b30000130000e30000d30000228000b2800091000081000071800041800050c00040c0002000001000 6 7 16 (.L 10 0xb30000130000b280001000002280002000002200008100004180007180 12 11) (.L 7 0xb3000013000122c00110400121c0007440007180 12 11)) = true := g_1.2.2.1
lemma c_011_5l_9e : ckA 6 0 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true := g_1.2.2.2.1
lemma c_012_5e_4e : ckA 7 32 0 3 5 0 4 0 20 0x23102300431053104300530043015301230131013100240441000302630141012405631003036300 (.L 36 0x100000108000e00200f3800100820114000123c00134400094800094c000918000614000c14200d3000091800061c00010800010000094800094c00134400123c001140000b34000f38000d30000b28000a0400040400091800081c00061c00061400040c0001080001000 0 1) = true := g_1.2.2.2.2.1
lemma c_012_5l_4l : ckA 7 32 0 3 5 1 4 1 28 0x5301531163105300640054002310241141010303630064016311310064112409430154012410410043115411030263014310531043002408 (.X 39 0xf14000e14000d1400052000194800124c001244001014000a40200b28000510001b10200b6c00141c00076800194800174800184420180400165c201604000e5400035400144c00124c001244001014000f14000e14000d14000324000b30000b280005200009200007180005100003080001000 2 3 15 (.L 12 0xf14000d14001a3c20076800063420071800141c00144c00124c0019480002642003080 5 15) (.L 7 0xe14000520000e540009200003540003240003080 5 14)) = true := g_1.2.2.2.2.2.1
lemma c_012_4e_6e : ckA 7 32 0 3 4 0 6 0 13 0x6301530143012401410103032301310124044100030223143100 (.L 20 0x720000714000920000614000928000628000b28000c2c300230000928000b2800062800072000092000071400061400020c00040c0002000001000 8 7) = true := g_1.2.2.2.2.2.2.1
lemma c_012_4l_6l : ckA 7 32 0 3 4 1 6 1 27 0x631164016301531143115401530143012411240141016410030363005410631053102318431064005400240853004300030224104100 (.L 50 0x26800026400026000020000176820175800156420154c00146020144c00010000125800114c000120001240001140000c20000e40000f30300e3c000e3400043420040c00026800026400026000125800175800154c00114c00144c000e40001240001140000e3c000e2c000124000e1c000e34000c20000120000a2c200a2000092000061c20060c00050c00040c0002000001000 26 2) = true := g_1.2.2.2.2.2.2.2.1
lemma c_012_9e_8e : ckA 7 32 0 3 9 0 8 0 22 0x6301540553014301240141012301310163100303630053104310540453004300240041000302231023003100 (.L 54 0x224000200000a24000300000d28300c34000354000c2c00135420134800072c200718000f48000118000f38000200000100000c38000c34000c2c000354000300000c40000310001140000510001148000f4800051800011800035400144c001448001148001348000f48000c40001140000c38000f38000c34000c2c00081c000a240002240008180005180007180001180003100005100003000002000001000 9 2) = true := g_1.2.2.2.2.2.2.2.2.1
lemma c_012_9l_8l : ckA 7 32 0 3 9 1 8 1 29 0x63116409630153114311530143012411240141012301310164106310640803036300541053104310530043002410240041000302231023003100 (.X 31 0x37000036c000368001560001960001458001758001258000d4c00154c00144c000d44001244000d40000d3c000d38000d30000204000b24000624000a2400022400051c00081c00011c0003100006100005100003000002000001000 0 1 7 (.X 10 0x8100100d4c000d44000d40000d3c000d3000083020081c00011c0001000 9 10 15 (.L 16 0xd4c000d4400144c001244001458001258001758001a5c300368000310000300000610000200000624000224000a240 19 13) (.L 20 0x37000036800031000197020196000176820175800061000156000145800062400154c00144c000b24000d4c00102c300d40000d3c000a3c200a240 28 3)) (.L 16 0xd40000d3c000d30000b40200b24000a3c200a2400083020081c00062400051c0006100005100003100003000001000 16 13)) = true := g_1.2.2.2.2.2.2.2.2.2.1
lemma c_012_8e_10e : ckA 7 32 0 3 8 0 10 0 20 0x53142301530163003101030343014101240131004310230023100302630154045300430041002400 (.L 43 0xf38000c3800123c000c2c001038000d48000d2c00034020020c000d44000220000a2000054430061400081c000a18000a1c00011800010000091c000200000d48000a20000220000a1800011800094c00123c000d44000210001038000f38000c38000d2c000c2c000a1c00091c00081c00061400020c00040c0002000001000 14 15) = true := g_1.2.2.2.2.2.2.2.2.2.2.1
lemma c_012_8l_10l : ckA 7 32 0 3 8 1 10 1 26 0x63116401630153114311540153014301241124014101641063186408030363005410431053004300241024004100030223003100 (.X 25 0x26400026000025c001154001654001448001048001348000b3c00113c00103c000b38000b34000b30000b2800092000052000041800071800011800020c00050c00040c0002000001000 0 1 6 (.L 25 0x26400026000025c00020c00166420165400146020144800135c20134800050c00115400104800052000113c00103c000920000b3c000e24300b38000b280007282007180001180001000 25 2) (.L 22 0x26000020c00146020144800050c00104800052000103c000920000b3c000e24300b38000b2800072820071800041800050c00040c00026000020c0002000001000 24 2)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_012_5e_9l : ckA 7 32 0 3 5 0 9 1 22 0x6409630153014301240541012301310163100303630053104310530043002410240041000302231023003100 (.X 32 0x310000300000350001350201348000f48000f38000c38000c34000c2c000354000350001348000f48000c40001140000c38000f38000c34000c2c000624000a2400022400051c00081c00011c0003100006100005100003000002000001000 0 1 6 (.L 14 0x310000300000610000200000624000224000a24000d28300c34000c2c00082c20081c00011c0001000 4 3) (.L 13 0xc34000c2c000a34200a2400082c20081c00062400051c0006100005100003100003000001000 13 12)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_012_5l_9e : ckA 7 32 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_5e_4e : ckA 6 4 0 4 5 0 4 0 17 0x34015401250551012401410134105410040334005400250451000402241024004100 (.L 33 0x30000033c00020000103c000a08300a24000c40200c2c00082400081800071800020000011c20010000082c00082400081800030000033c00103c000834000e3400082c000c2c000824000a240008180007180003100005100003000002000001000 0 3) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_5l_4l : ckA 6 4 0 4 5 1 4 1 17 0x35115411350954012511510135103410541004033508540025105100040224104100 (.L 31 0x92000072000012420010000072c000200000c2c00020c00040c00103030103c000a10300a2000092000020c00020000023c00103c000234000e3400072c000c2c000720000a2000092000071400061400020c00040c0002000001000 8 9) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_4e_6e : ckA 6 4 0 4 4 0 6 0 13 0x3501410024142401540134014101040351012501040225045100 (.L 18 0x62400061400072430081c00041400040c000c0c300c2000022000022c000b2800062400081c00041400061400040c0002000001000 9 6) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_4l_6l : ckA 6 4 0 4 4 1 6 1 13 0x3511541104023501540125112501510134185410040335085400 (.L 19 0xa2c000c2c000a20000920000730200714000624200614000a2c000c2c000a2000092000021400071400061400020c00040c0002000001000 11 10) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_2 :
    ckA 7 4 0 4 5 0 4 0 20 0x24002410341034003401240141014100250451005401040264015101250554106410540004036400 (.L 36 0x10000010c00020000040c000240000444001340200c4c001244200c48000c2000081c00091c000c2000082800010c000100000c4c000c4800044400024000093c000e3c200e34000d04000604000c20000b2800082800091c00081c00061400040c00010c0002000001000 0 1) = true ∧
    ckA 7 4 0 4 5 1 4 1 24 0x351164115411650135096401540125115101040365103510641034105410650035086400540025105100040224104100 (.X 35 0x20c000200000258000248001244000e3c000e34000e2c000e18000614000258000250000248001754001654001444001344001244000e3c00103c000e34000e2c000e20000e18000d24000c24000b24000a2400081400071400061400020c00040c0002000001000 9 11 18 (.L 9 0x20c00020000040c000100000c10300c24000a04300a24000b240 3 2) (.L 14 0x25800020c00165400040c001754000c10300c2400105c20103c000d24000e3c000e34000e2c000b240 22 2)) = true ∧
    ckA 7 4 0 4 4 0 6 0 14 0x35016401340154012501510104032401410125045100040224144100 (.L 21 0x720000714000920000614000d24300d28000b18300b28000c28000230000d28000c28000b2800072000092000071400061400020c00040c0002000001000 8 7) = true ∧
    ckA 7 4 0 4 4 1 6 1 23 0x35116411541165013501640154012511250151010403651035106410341854106500350864005400040225105100 (.L 46 0x25400024c000244000200001550001340001140000100001650001240000a04300a1c000f58200f34000e48200e34000b1c000c34000c2c000c1000040c00025400024c000244001650001550001340001240001140000c34000f34000e34000c2c000c24000a20000c18000c10000b1c000a1c00091c00081c00060c00050c00040c0002000001000 21 2) = true ∧
    ckA 7 4 0 4 9 0 8 0 24 0x650535016401340154012501510124014101040364103410541065043500640034005400250051000402241024004100 (.L 54 0xc2c000230200200000d2c000300000e34000354000e2000154c00081800144c00071800105020103c00020000011c200100000e3c000e34000e20000354000300000e4400031000124400051000164830164c00144c00091430091800071800175400174c00164c00154c00144c000e44001244000e3c00103c000e34000a20000d2c000c2c000a180009180008180007180003100005100003000002000001000 11 12) = true ∧
    ckA 7 4 0 4 9 1 8 1 31 0x6509351164115411350164013401540125112501510124014101650804036510351064103410541035006400340054002510250051000402241024004100 (.X 31 0x370000378000364001d6c001c6c001a5c00195c00185c00105000165000155000104800134800103c001034000e30001044001024000f2c000e2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 11 14 13 (.X 17 0x30e2c10105000104800103400102400091c00081c000200000120200100000370000364000300000310000610000e18300e2c0 11 13 19 (.L 15 0x1050001048001550001348001a54301a5c00184c30185c00195c000364000300000200000c08300c2c000d2c0 20 16) (.L 13 0x370000364001c6c00195c001d6c001a5c001674201650001568201550001050001034000d2c0 28 3)) (.L 15 0x310000300000510000100000a14300a1c00080430081c00091c00102400103c001034000f2c000d2c000e2c0 4 3)) = true ∧
    ckA 7 4 0 4 8 0 10 0 23 0x35006504640004032400241064145101250141000402410124016401340135015401540034005410341051002500 (.L 46 0x132c000f4c000b28000f38000828300818000738300718001350000918001414000930000510000d30001210200d48000d44000930000510000244300308000d30000130000100000f4c00155000135000160030161400151400141400132c000d48000d44000340000f38000d30000130000930000b280009180008180007180005100003080001000 11 19) = true ∧
    ckA 7 4 0 4 8 1 10 1 26 0x35116411541165013501640154012511250151016418650804036510351054103500640034005400251025005100040224004100 (.X 25 0x26000025800025000195c00185c00164c00154c00144c000d40001240001140000d30000d3c000d38000d20000c28000b2800091800081800071800020c00050c00040c0002000001000 0 1 6 (.L 24 0x26000025800025000020c00185c00164c00144c00050c00195c00154c000b14300b28001264201240001154201140000c28000d40000d30000d2000081800071800011c2001000 24 2) (.L 22 0x25800020c00164c00050c00154c000b14300b28001154201140000c28000d40000d30000d2000081800091800050c00042420040c00025800020c0002000001000 22 2)) = true ∧
    ckA 7 4 0 4 5 0 9 1 24 0x240064103500241035103400410065095101250525000402251051003401640154014101240154103410040354006400 (.X 32 0x1130000c28000c2000081c00091c000524200614001608000218000200000f0800160800174400161000021800150400115000044c000148001130001030000f38000c20000d28000c28000b2800091c00081c00061400040c0002000001000 0 1 18 (.L 12 0xc28001130000b2800115000132c30044c00035030040c0016100016080002000001000 10 12) (.L 9 0xc28001130000d2800174400153430150400125c3001480001000 10 12)) = true ∧
    ckA 7 4 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 68 0 4 5 0 4 0 23 0x74016401340154012505510124014101741004037400641034105410640034005400250451000402241024004100 (.L 42 0xa24000228200200000b24000300000e2c300d38000358000d3000155820154c00083020081800144c00071800105020103c00020000011c200100000d3c000d38000d3000030000035800154c00144c000d44001244000d3c00103c000d38000d30000b24000a240008180007180003100005100003000002000001000 9 10) = true ∧
    ckA 8 68 0 4 5 1 4 1 31 0x2510650051007501650135087401640154006400351164115411540135097410751074006510351034100402741175005410641041002410251104035101 (.X 37 0xf04000e04000100000d0400153420165400091000092000011c001c78001d1c201d58001c2400182400096c001a6c20116800166400176020115c000910001654001448001348001140000f04000e04000d04000c18000b18000a1800092000011c00061400040c0002000001000 5 6 19 (.L 17 0x1c24000920001c78001320201348000b78300b18001448000c18000250200200000e30300e04000100000f0400053c2006140 9 28) (.L 9 0x1c24000910001c7800040c000b78300b18000a0c300a180006140 9 28)) = true ∧
    ckA 8 68 0 4 4 0 6 0 15 0x740135016401340154012501510104032401410125045100040224144100 (.L 22 0x720000714000920000614000d24300d28000b18300b28000c28000e30300238000d28000c28000b2800072000092000071400061400020c00040c0002000001000 8 7) = true ∧
    ckA 8 68 0 4 4 1 6 1 30 0x741175017401351164115411650135016401540125112501510175100403740065103510741064103418541075006500350864005400040225105100 (.L 53 0x27400027000026c00020000197420196000177020175000156c201550000100001a60001650000c04300c20001368201344001258201244000d20000f44001034300f40000f3800043820040c00027400027000026c001a60001960001750001650001550000f44001344001244000f40000f2c000c24000f1c000f38000d20000c20000a2c200a2000092000061c20060c00050c00040c0002000001000 29 2) = true ∧
    ckA 8 68 0 4 9 0 8 0 27 0x740165053501640134015401250151012401410174100403740064103410541065043500640034005400250051000402241024004100 (.L 59 0xc2c000230200200000d2c000300001034300f40000368000f3800176820175400083820081800165400071800125820124400020000011c200100000f44000f40000f38000368000300000f4c00031000144c00051000185030185400165400091430091800071800036800195c001954001854001754001654000f4c00144c000f44001244000f40000f38000a20000d2c000c2c000a180009180008180007180003100005100003000002000001000 11 12) = true ∧
    ckA 8 68 0 4 9 1 8 1 38 0x75117411750974016511351164115411350164013401540125112501510124014101751074107508040374006510351064103410541035006400340054002510250051000402241024004100 (.X 33 0x39400039000038c000388002178002078001f78001d68001c68001b6800115c00195c00185c00115400165400115000114c001148001140000204000f2c000e2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.X 10 0x810010115c00115400114c00114000094020091c00081c0001202001000 30 32 12 (.L 18 0x115c00115400185c001654001d60301d68001b58301b68001c68002270300388000394000390002194202178001f90201f780020780 23 17) (.L 22 0x388000310000300001c88201c68000610000200001b68000e18300e2c000c08300c2c00166c201654000d2c00115400133430114c00115c00195c0020643020780 34 3)) (.L 18 0x115000114c001140000f50200f2c000d4c200d2c00094020091c000e2c000a1c0006382006100005282005100003100003000001000 20 17)) = true ∧
    ckA 8 68 0 4 8 0 10 0 27 0x740135016401340154012501510124014101040374003510641434105410650435006400340054002510250051000402241024004100 (.L 55 0x115000114800114000155000134800094020091c00195430195800174c30175800081c001858000120200100001a60300368000300000204000200000310000510000d08300d30000a14300a1c00081c000310000610000368001958001858001758001150001550001148001348000614001140000b24000204000f18300f30000e30000d30000b1c000a1c00091c00081c0003100006100005100003000002000001000 20 17) = true ∧
    ckA 8 68 0 4 8 1 10 1 31 0x2510351175012511250164007401340041002400541164117400751051017508351065105410040274115100250004037418540035006501640135015401 (.X 25 0x978001d5000092c000b70001b40001a40000564000b60000b5800055c00165400144c00121c00111c00101c000f1c000e30000d30000b280009200007180005100003000002000001000 4 5 12 (.L 27 0x92c000b28000b70000b6000097800132820144c000370200300000260200200000e78300e30001d50000100000d30001b74201b40001a04201a4000113430111c00101c00121c0019482005640005100 11 9) (.L 26 0xb28000b6000132820144c000260200200001d50000100001b74201b40001a04201a4000101c00121c00194820056400055c00155c201654000b60000b58000b2800092c0009200004203005100 10 11)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_021_5e_4e : ckA 7 4 0 4 5 0 4 0 20 0x24002410341034003401240141014100250451005401040264015101250554106410540004036400 (.L 36 0x10000010c00020000040c000240000444001340200c4c001244200c48000c2000081c00091c000c2000082800010c000100000c4c000c4800044400024000093c000e3c200e34000d04000604000c20000b2800082800091c00081c00061400040c00010c0002000001000 0 1) = true := g_2.1
lemma c_021_5l_4l : ckA 7 4 0 4 5 1 4 1 24 0x351164115411650135096401540125115101040365103510641034105410650035086400540025105100040224104100 (.X 35 0x20c000200000258000248001244000e3c000e34000e2c000e18000614000258000250000248001754001654001444001344001244000e3c00103c000e34000e2c000e20000e18000d24000c24000b24000a2400081400071400061400020c00040c0002000001000 9 11 18 (.L 9 0x20c00020000040c000100000c10300c24000a04300a24000b240 3 2) (.L 14 0x25800020c00165400040c001754000c10300c2400105c20103c000d24000e3c000e34000e2c000b240 22 2)) = true := g_2.2.1
lemma c_021_4e_6e : ckA 7 4 0 4 4 0 6 0 14 0x35016401340154012501510104032401410125045100040224144100 (.L 21 0x720000714000920000614000d24300d28000b18300b28000c28000230000d28000c28000b2800072000092000071400061400020c00040c0002000001000 8 7) = true := g_2.2.2.1
lemma c_021_4l_6l : ckA 7 4 0 4 4 1 6 1 23 0x35116411541165013501640154012511250151010403651035106410341854106500350864005400040225105100 (.L 46 0x25400024c000244000200001550001340001140000100001650001240000a04300a1c000f58200f34000e48200e34000b1c000c34000c2c000c1000040c00025400024c000244001650001550001340001240001140000c34000f34000e34000c2c000c24000a20000c18000c10000b1c000a1c00091c00081c00060c00050c00040c0002000001000 21 2) = true := g_2.2.2.2.1
lemma c_021_9e_8e : ckA 7 4 0 4 9 0 8 0 24 0x650535016401340154012501510124014101040364103410541065043500640034005400250051000402241024004100 (.L 54 0xc2c000230200200000d2c000300000e34000354000e2000154c00081800144c00071800105020103c00020000011c200100000e3c000e34000e20000354000300000e4400031000124400051000164830164c00144c00091430091800071800175400174c00164c00154c00144c000e44001244000e3c00103c000e34000a20000d2c000c2c000a180009180008180007180003100005100003000002000001000 11 12) = true := g_2.2.2.2.2.1
lemma c_021_9l_8l : ckA 7 4 0 4 9 1 8 1 31 0x6509351164115411350164013401540125112501510124014101650804036510351064103410541035006400340054002510250051000402241024004100 (.X 31 0x370000378000364001d6c001c6c001a5c00195c00185c00105000165000155000104800134800103c001034000e30001044001024000f2c000e2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 11 14 13 (.X 17 0x30e2c10105000104800103400102400091c00081c000200000120200100000370000364000300000310000610000e18300e2c0 11 13 19 (.L 15 0x1050001048001550001348001a54301a5c00184c30185c00195c000364000300000200000c08300c2c000d2c0 20 16) (.L 13 0x370000364001c6c00195c001d6c001a5c001674201650001568201550001050001034000d2c0 28 3)) (.L 15 0x310000300000510000100000a14300a1c00080430081c00091c00102400103c001034000f2c000d2c000e2c0 4 3)) = true := g_2.2.2.2.2.2.1
lemma c_021_8e_10e : ckA 7 4 0 4 8 0 10 0 23 0x35006504640004032400241064145101250141000402410124016401340135015401540034005410341051002500 (.L 46 0x132c000f4c000b28000f38000828300818000738300718001350000918001414000930000510000d30001210200d48000d44000930000510000244300308000d30000130000100000f4c00155000135000160030161400151400141400132c000d48000d44000340000f38000d30000130000930000b280009180008180007180005100003080001000 11 19) = true := g_2.2.2.2.2.2.2.1
lemma c_021_8l_10l : ckA 7 4 0 4 8 1 10 1 26 0x35116411541165013501640154012511250151016418650804036510351054103500640034005400251025005100040224004100 (.X 25 0x26000025800025000195c00185c00164c00154c00144c000d40001240001140000d30000d3c000d38000d20000c28000b2800091800081800071800020c00050c00040c0002000001000 0 1 6 (.L 24 0x26000025800025000020c00185c00164c00144c00050c00195c00154c000b14300b28001264201240001154201140000c28000d40000d30000d2000081800071800011c2001000 24 2) (.L 22 0x25800020c00164c00050c00154c000b14300b28001154201140000c28000d40000d30000d2000081800091800050c00042420040c00025800020c0002000001000 22 2)) = true := g_2.2.2.2.2.2.2.2.1
lemma c_021_5e_9l : ckA 7 4 0 4 5 0 9 1 24 0x240064103500241035103400410065095101250525000402251051003401640154014101240154103410040354006400 (.X 32 0x1130000c28000c2000081c00091c000524200614001608000218000200000f0800160800174400161000021800150400115000044c000148001130001030000f38000c20000d28000c28000b2800091c00081c00061400040c0002000001000 0 1 18 (.L 12 0xc28001130000b2800115000132c30044c00035030040c0016100016080002000001000 10 12) (.L 9 0xc28001130000d2800174400153430150400125c3001480001000 10 12)) = true := g_2.2.2.2.2.2.2.2.2.1
lemma c_021_5l_9e : ckA 7 4 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true := g_2.2.2.2.2.2.2.2.2.2.1
lemma c_022_5e_4e : ckA 8 68 0 4 5 0 4 0 23 0x74016401340154012505510124014101741004037400641034105410640034005400250451000402241024004100 (.L 42 0xa24000228200200000b24000300000e2c300d38000358000d3000155820154c00083020081800144c00071800105020103c00020000011c200100000d3c000d38000d3000030000035800154c00144c000d44001244000d3c00103c000d38000d30000b24000a240008180007180003100005100003000002000001000 9 10) = true := g_2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_5l_4l : ckA 8 68 0 4 5 1 4 1 31 0x2510650051007501650135087401640154006400351164115411540135097410751074006510351034100402741175005410641041002410251104035101 (.X 37 0xf04000e04000100000d0400153420165400091000092000011c001c78001d1c201d58001c2400182400096c001a6c20116800166400176020115c000910001654001448001348001140000f04000e04000d04000c18000b18000a1800092000011c00061400040c0002000001000 5 6 19 (.L 17 0x1c24000920001c78001320201348000b78300b18001448000c18000250200200000e30300e04000100000f0400053c2006140 9 28) (.L 9 0x1c24000910001c7800040c000b78300b18000a0c300a180006140 9 28)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_4e_6e : ckA 8 68 0 4 4 0 6 0 15 0x740135016401340154012501510104032401410125045100040224144100 (.L 22 0x720000714000920000614000d24300d28000b18300b28000c28000e30300238000d28000c28000b2800072000092000071400061400020c00040c0002000001000 8 7) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_4l_6l : ckA 8 68 0 4 4 1 6 1 30 0x741175017401351164115411650135016401540125112501510175100403740065103510741064103418541075006500350864005400040225105100 (.L 53 0x27400027000026c00020000197420196000177020175000156c201550000100001a60001650000c04300c20001368201344001258201244000d20000f44001034300f40000f3800043820040c00027400027000026c001a60001960001750001650001550000f44001344001244000f40000f2c000c24000f1c000f38000d20000c20000a2c200a2000092000061c20060c00050c00040c0002000001000 29 2) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_9e_8e : ckA 8 68 0 4 9 0 8 0 27 0x740165053501640134015401250151012401410174100403740064103410541065043500640034005400250051000402241024004100 (.L 59 0xc2c000230200200000d2c000300001034300f40000368000f3800176820175400083820081800165400071800125820124400020000011c200100000f44000f40000f38000368000300000f4c00031000144c00051000185030185400165400091430091800071800036800195c001954001854001754001654000f4c00144c000f44001244000f40000f38000a20000d2c000c2c000a180009180008180007180003100005100003000002000001000 11 12) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_9l_8l : ckA 8 68 0 4 9 1 8 1 38 0x75117411750974016511351164115411350164013401540125112501510124014101751074107508040374006510351064103410541035006400340054002510250051000402241024004100 (.X 33 0x39400039000038c000388002178002078001f78001d68001c68001b6800115c00195c00185c00115400165400115000114c001148001140000204000f2c000e2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 7 (.X 10 0x810010115c00115400114c00114000094020091c00081c0001202001000 30 32 12 (.L 18 0x115c00115400185c001654001d60301d68001b58301b68001c68002270300388000394000390002194202178001f90201f780020780 23 17) (.L 22 0x388000310000300001c88201c68000610000200001b68000e18300e2c000c08300c2c00166c201654000d2c00115400133430114c00115c00195c0020643020780 34 3)) (.L 18 0x115000114c001140000f50200f2c000d4c200d2c00094020091c000e2c000a1c0006382006100005282005100003100003000001000 20 17)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_8e_10e : ckA 8 68 0 4 8 0 10 0 27 0x740135016401340154012501510124014101040374003510641434105410650435006400340054002510250051000402241024004100 (.L 55 0x115000114800114000155000134800094020091c00195430195800174c30175800081c001858000120200100001a60300368000300000204000200000310000510000d08300d30000a14300a1c00081c000310000610000368001958001858001758001150001550001148001348000614001140000b24000204000f18300f30000e30000d30000b1c000a1c00091c00081c0003100006100005100003000002000001000 20 17) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_8l_10l : ckA 8 68 0 4 8 1 10 1 31 0x2510351175012511250164007401340041002400541164117400751051017508351065105410040274115100250004037418540035006501640135015401 (.X 25 0x978001d5000092c000b70001b40001a40000564000b60000b5800055c00165400144c00121c00111c00101c000f1c000e30000d30000b280009200007180005100003000002000001000 4 5 12 (.L 27 0x92c000b28000b70000b6000097800132820144c000370200300000260200200000e78300e30001d50000100000d30001b74201b40001a04201a4000113430111c00101c00121c0019482005640005100 11 9) (.L 26 0xb28000b6000132820144c000260200200001d50000100001b74201b40001a04201a4000101c00121c00194820056400055c00155c201654000b60000b58000b2800092c0009200004203005100 10 11)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_3 :
    ckA 8 68 0 4 5 0 9 1 27 0x750974016401340154012505510124014101741004037400351064103410541035006400340054002510250051000402241024004100 (.X 33 0x31000030000036400186420185800175800135c20134800104800104400103c00036800036400185800175800105000155000104800134800104400103c000e2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 6 (.L 17 0x310000300000610000200000e18300e2c000c08300c2c000d2c00113430104400103c00093c20091c00081c0001202001000 4 3) (.L 15 0x104400103c000d44200d2c00093c20091c000e2c000a1c0006382006100005282005100003100003000001000 17 16)) = true ∧
    ckA 8 68 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true ∧
    ckA 5 0 1 3 1 0 0 0 17 0x4150421432142110321431132110414031203130420432042100320031043103210 (.X 22 0x73c00073000074000083800082c000f34000e34000b34000c28000b2800081800080c0008240008080007140007040006100005100001100003000002000001000 4 6 3 (.L 5 0x7140007040005100001100006100 5 7) (.X 6 0x83800082c00080c0008080008180006100 0 3 4 (.L 11 0x83800082c000e34000b34000f3400073c0007140007040005000001000003000 14 8) (.L 13 0x73c000730000704000f34000c28000100000b34000b2800020000082c00080800080c0003000 15 7))) = true ∧
    ckA 5 0 1 3 1 1 0 1 14 0x3134321032032104310432003124311042142110419421004180420 (.L 29 0xb2800072c000828000700000834000200000534000510000808000c10000534000834000700000c1c00072c000934000834000c10000510000b2800090800080800071800041800020400050c00040c0002000001000 10 11) = true ∧
    ckA 5 0 1 3 0 0 2 0 16 0x414031004110421321043100420032403124211032143113211421003134320 (.X 21 0x224000e2c000f1c000e1c00091c000d18000c18000d04000c04000114000228000b2800012800092000072000071000061000050c00040c0002000001000 8 9 12 (.L 8 0x12800010000022800020000022400091c0007200009200 10 1) (.L 16 0x128000d04000c04000114000b28000d18000c1800050c000e2c00061000040c000e1c00071000091c01c8241009200 10 1)) = true ∧
    ckA 5 0 1 3 0 1 2 1 12 0x31343100312431104214321421142100418432003283210 (.L 18 0x824000624000814000614000714000b1c000b08000b1c000b28000a1000082400062400081400071400061400040c0002000001000 9 8) = true ∧
    ckA 6 0 1 3 1 0 0 0 22 0x415532153110421432142110321431132110414031303125420532053100420432042100320031043103210 (.X 28 0xb48000a50000b3c000b54000a4c001444001338001240001140000e40000f34000e34000b24000a18000b20000a0c000a30000b1c000a080009140008140007040006100005100001100003000002000001000 1 7 16 (.L 9 0xa18000a0c000a080006100003000002000001100001000007040 6 10) (.X 6 0xb48000b3c000b24000b20000b1c0007040 5 8 16 (.L 15 0xb48000b3c001240000f34000e40000e34001338000a4c000a18000a0c0006100003000005100005000008140 18 11) (.L 15 0xa50000a4c000a18001444001338000610001140000e40000510001240000914000b48000b24000b200008140 20 10))) = true ∧
    ckA 6 0 1 3 1 1 0 1 21 0x431053115411432054105310542053200313532142100420041804194311432104214211321003120320 (.X 43 0xe30000d30000c1000012400012c000100000f3000143c00130400131800014800064800103000060c00050c00105000022800142800112800143c001304001138001318000148000648001134001030000f30000e30000d30000710000c10000a2400012c00052c000a2000092000070c00060c00050c00040c0002000001000 0 2 3 (.L 9 0xe30000d30001138001134001128000a240001240001000002000 12 14) (.L 16 0x12400012c000a2400052c00112800050c00113800040c000e30000c10000d300011380011340002440002280002000 9 1)) = true ∧
    ckA 6 0 1 3 0 0 2 0 21 0x531104210411421103214311321103240414031303125420532054105310042043204210031043103210 (.X 27 0xb4c000b40000b48000a5000143c001344001244000f44001038000f38000b24000a14000b20000a34000b1c000a30000b18000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 11 0xb24000b20000b1c000b1800091000081000070400060400040c00010c00050c0 9 11) (.L 17 0xb4c000b48000b40000b18001344001244001038000604000f44000f3800010000143c000200000a50000a08000a1400050c0 19 11)) = true ∧
    ckA 6 0 1 3 0 1 2 1 20 0x3284311531053205311541132100420041842104321031253214211042143205420431003135410 (.L 52 0x81c000f20000e20000c2000091c000f48000e48000c2800091800064800042800061400040c00011400010c00100400101000040c00100400011400010c000100000d10000d28001104000200000d4c001010001108000c2c000918000f48000e48000648001104001004000f20000c20000e20000d28000428000228000c28000b2800091c00081c00061400011400040c00010c0002000001000 7 8) = true ∧
    ckA 6 0 1 3 9 0 8 0 21 0x41003104210042053115415321003120320041142110421432053200313431103213211431053105414 (.X 39 0xd3000061c000610000604001034001334000d44000624001244001434000a2400050c000b18000e08001448000248000e4c001434001334001244000d44000b2800103c001014000a14000f14000e30000d30000b18000a2400062400081c00061c00061000020400050c00040c0002000001000 3 4 4 (.L 9 0x1334000d30000e4c000e30000e0800020400060400061000040c0 13 19) (.L 12 0x60400061c00020400081c000e08000e20000e30000d3000103400101400050c00040c0 1 6)) = true ∧
    ckA 6 0 1 3 9 1 8 1 22 0x5419532153110421432142110321031143113211031254180313542053205310042043200320431042103210 (.X 29 0x948000b5000093c000b54000b4c000938001444001334001240001140000d40000f30000e30000d30000920000b1400091c000b0c0009280009180008100007100006080005040004040002040003000002000001000 13 19 16 (.X 5 0xb50000b14000b0c000b4c0013340 0 3 4 (.L 19 0xb50000b1400144400050400114000040400124000081000094800092000091c0009180008100007100006080004000002000001000003000 20 11) (.L 12 0x92000091c000918000810000710000608000404000204000504000b14000b0c0003000 8 9)) (.L 9 0x94800093c000938001240000f30000e30000d40000d300013340 18 9)) = true ∧
    ckA 6 0 1 3 8 0 10 0 19 0x313531104210411421103210311431132110312532443205414042004104310421003203210 (.L 41 0x124000123c001234001230001038000f38000d28000c28000b38000b2800112c00094400091400050800090400010000091000040800070000030800124000123400123c00094400123000112c001038000f38000b38000d28000c28000b2800091400090400091000081c00060c0005080004080003080001000 16 18) = true ∧
    ckA 6 0 1 3 8 1 10 1 21 0x532154115311042143214311421153285418031303125420531004200410432042100320031043103210 (.X 27 0xb44000a50000a4c000a4800144000133c00123c001138001038000f38000b24000a1c000b34000a0c000b30000a18000b20000a080009140008040007100006100005100001100003000002000001000 1 8 16 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 17 0xa50000a4c000a48000a1c00144000133c00123c000710001038000f38000510001138000914000b44000b24000b200008040 20 10)) = true ∧
    ckA 6 0 1 3 1 0 9 1 22 0x5419041553215311042143214211032143113211031303125420532053100420432042100320031043103210 (.X 28 0xb44000a4c000b38000a54000b50000a4800134000123400113c00103c000d3c000e30000d30000b24000a18000b20000a0c000b1c000a080009140008140007040006100005100001100003000002000001000 1 7 16 (.L 9 0xa18000a0c000a080006100003000002000001100001000007040 6 10) (.X 6 0xb44000b38000b24000b20000b1c0007040 5 8 16 (.L 15 0xb44000b3800113c000e30000d3c000d30001234000a48000a18000a0c0006100003000005100005000008140 17 11) (.L 15 0xa4c000a48000a1800134000123400061000103c000d3c00051000113c000914000b44000b24000b200008140 19 10))) = true ∧
    ckA 6 0 1 3 1 1 9 0 4 0x4211041943115415 (.L 3 0x10c0003080001000 3 1) = true ∧
    ckA 7 32 1 3 1 0 0 0 27 0x632104156311532153110421432142110321431132116420632004140313631003125420532053100420432042100320031043103210 (.X 28 0xc54000a68000c48000c64000a6000175000164400154c00144c00114c001240001140000c3c000a18000c38000a0c000a34000c2c000a080009140008140007040006100005100001100003000002000001000 1 7 16 (.L 9 0xa18000a0c000a080006100003000002000001100001000007040 6 10) (.X 7 0xc54000c48000c3c000c38000c2c00072c2007040 5 8 16 (.L 16 0xc54000c4800154c00124000114c001140001644001858300a60000a18000a0c0006100003000005100005000008140 21 12) (.L 19 0xa68000a60000a1800176820175000166020164400061000144c00114c00051000154c000914000c54000f24300c3c000c380008382008140 26 10))) = true ∧
    ckA 7 32 1 3 1 1 0 1 28 0x5411642063205310641054103210542063100419031304216411032043115311631143100312632153214211432143205320042042100418 (.X 44 0xe24000908000920000f2400092c001b3c200d6c000c2c200d30001140000d18000614001a4400194400114c001218000d18000d6c001a4400194400174400184c20182800165c20162800153800045000114c001240000640001140000f24000e24000d3000092c000404000a0400020400092000071400061400040c0002000001000 3 4 16 (.L 15 0x908000920000204000720200714000404000614000450000640001a50301a4400114000194400036420040c0 2 9) (.L 7 0xe2400090800153800020400151000040400040c0 9 14)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_022_5e_9l : ckA 8 68 0 4 5 0 9 1 27 0x750974016401340154012505510124014101741004037400351064103410541035006400340054002510250051000402241024004100 (.X 33 0x31000030000036400186420185800175800135c20134800104800104400103c00036800036400185800175800105000155000104800134800104400103c000e2c000d2c000c2c000a1c00091c00081c0003100006100005100003000002000001000 0 1 6 (.L 17 0x310000300000610000200000e18300e2c000c08300c2c000d2c00113430104400103c00093c20091c00081c0001202001000 4 3) (.L 15 0x104400103c000d44200d2c00093c20091c000e2c000a1c0006382006100005282005100003100003000001000 17 16)) = true := g_3.1
lemma c_022_5l_9e : ckA 8 68 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true := g_3.2.1
lemma c_100_1e_0e : ckA 5 0 1 3 1 0 0 0 17 0x4150421432142110321431132110414031203130420432042100320031043103210 (.X 22 0x73c00073000074000083800082c000f34000e34000b34000c28000b2800081800080c0008240008080007140007040006100005100001100003000002000001000 4 6 3 (.L 5 0x7140007040005100001100006100 5 7) (.X 6 0x83800082c00080c0008080008180006100 0 3 4 (.L 11 0x83800082c000e34000b34000f3400073c0007140007040005000001000003000 14 8) (.L 13 0x73c000730000704000f34000c28000100000b34000b2800020000082c00080800080c0003000 15 7))) = true := g_3.2.2.1
lemma c_100_1l_0l : ckA 5 0 1 3 1 1 0 1 14 0x3134321032032104310432003124311042142110419421004180420 (.L 29 0xb2800072c000828000700000834000200000534000510000808000c10000534000834000700000c1c00072c000934000834000c10000510000b2800090800080800071800041800020400050c00040c0002000001000 10 11) = true := g_3.2.2.2.1
lemma c_100_0e_2e : ckA 5 0 1 3 0 0 2 0 16 0x414031004110421321043100420032403124211032143113211421003134320 (.X 21 0x224000e2c000f1c000e1c00091c000d18000c18000d04000c04000114000228000b2800012800092000072000071000061000050c00040c0002000001000 8 9 12 (.L 8 0x12800010000022800020000022400091c0007200009200 10 1) (.L 16 0x128000d04000c04000114000b28000d18000c1800050c000e2c00061000040c000e1c00071000091c01c8241009200 10 1)) = true := g_3.2.2.2.2.1
lemma c_100_0l_2l : ckA 5 0 1 3 0 1 2 1 12 0x31343100312431104214321421142100418432003283210 (.L 18 0x824000624000814000614000714000b1c000b08000b1c000b28000a1000082400062400081400071400061400040c0002000001000 9 8) = true := g_3.2.2.2.2.2.1
lemma c_101_1e_0e : ckA 6 0 1 3 1 0 0 0 22 0x415532153110421432142110321431132110414031303125420532053100420432042100320031043103210 (.X 28 0xb48000a50000b3c000b54000a4c001444001338001240001140000e40000f34000e34000b24000a18000b20000a0c000a30000b1c000a080009140008140007040006100005100001100003000002000001000 1 7 16 (.L 9 0xa18000a0c000a080006100003000002000001100001000007040 6 10) (.X 6 0xb48000b3c000b24000b20000b1c0007040 5 8 16 (.L 15 0xb48000b3c001240000f34000e40000e34001338000a4c000a18000a0c0006100003000005100005000008140 18 11) (.L 15 0xa50000a4c000a18001444001338000610001140000e40000510001240000914000b48000b24000b200008140 20 10))) = true := g_3.2.2.2.2.2.2.1
lemma c_101_1l_0l : ckA 6 0 1 3 1 1 0 1 21 0x431053115411432054105310542053200313532142100420041804194311432104214211321003120320 (.X 43 0xe30000d30000c1000012400012c000100000f3000143c00130400131800014800064800103000060c00050c00105000022800142800112800143c001304001138001318000148000648001134001030000f30000e30000d30000710000c10000a2400012c00052c000a2000092000070c00060c00050c00040c0002000001000 0 2 3 (.L 9 0xe30000d30001138001134001128000a240001240001000002000 12 14) (.L 16 0x12400012c000a2400052c00112800050c00113800040c000e30000c10000d300011380011340002440002280002000 9 1)) = true := g_3.2.2.2.2.2.2.2.1
lemma c_101_0e_2e : ckA 6 0 1 3 0 0 2 0 21 0x531104210411421103214311321103240414031303125420532054105310042043204210031043103210 (.X 27 0xb4c000b40000b48000a5000143c001344001244000f44001038000f38000b24000a14000b20000a34000b1c000a30000b18000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 11 0xb24000b20000b1c000b1800091000081000070400060400040c00010c00050c0 9 11) (.L 17 0xb4c000b48000b40000b18001344001244001038000604000f44000f3800010000143c000200000a50000a08000a1400050c0 19 11)) = true := g_3.2.2.2.2.2.2.2.2.1
lemma c_101_0l_2l : ckA 6 0 1 3 0 1 2 1 20 0x3284311531053205311541132100420041842104321031253214211042143205420431003135410 (.L 52 0x81c000f20000e20000c2000091c000f48000e48000c2800091800064800042800061400040c00011400010c00100400101000040c00100400011400010c000100000d10000d28001104000200000d4c001010001108000c2c000918000f48000e48000648001104001004000f20000c20000e20000d28000428000228000c28000b2800091c00081c00061400011400040c00010c0002000001000 7 8) = true := g_3.2.2.2.2.2.2.2.2.2.1
lemma c_101_9e_8e : ckA 6 0 1 3 9 0 8 0 21 0x41003104210042053115415321003120320041142110421432053200313431103213211431053105414 (.X 39 0xd3000061c000610000604001034001334000d44000624001244001434000a2400050c000b18000e08001448000248000e4c001434001334001244000d44000b2800103c001014000a14000f14000e30000d30000b18000a2400062400081c00061c00061000020400050c00040c0002000001000 3 4 4 (.L 9 0x1334000d30000e4c000e30000e0800020400060400061000040c0 13 19) (.L 12 0x60400061c00020400081c000e08000e20000e30000d3000103400101400050c00040c0 1 6)) = true := g_3.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_9l_8l : ckA 6 0 1 3 9 1 8 1 22 0x5419532153110421432142110321031143113211031254180313542053205310042043200320431042103210 (.X 29 0x948000b5000093c000b54000b4c000938001444001334001240001140000d40000f30000e30000d30000920000b1400091c000b0c0009280009180008100007100006080005040004040002040003000002000001000 13 19 16 (.X 5 0xb50000b14000b0c000b4c0013340 0 3 4 (.L 19 0xb50000b1400144400050400114000040400124000081000094800092000091c0009180008100007100006080004000002000001000003000 20 11) (.L 12 0x92000091c000918000810000710000608000404000204000504000b14000b0c0003000 8 9)) (.L 9 0x94800093c000938001240000f30000e30000d40000d300013340 18 9)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_8e_10e : ckA 6 0 1 3 8 0 10 0 19 0x313531104210411421103210311431132110312532443205414042004104310421003203210 (.L 41 0x124000123c001234001230001038000f38000d28000c28000b38000b2800112c00094400091400050800090400010000091000040800070000030800124000123400123c00094400123000112c001038000f38000b38000d28000c28000b2800091400090400091000081c00060c0005080004080003080001000 16 18) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_8l_10l : ckA 6 0 1 3 8 1 10 1 21 0x532154115311042143214311421153285418031303125420531004200410432042100320031043103210 (.X 27 0xb44000a50000a4c000a4800144000133c00123c001138001038000f38000b24000a1c000b34000a0c000b30000a18000b20000a080009140008040007100006100005100001100003000002000001000 1 8 16 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 17 0xa50000a4c000a48000a1c00144000133c00123c000710001038000f38000510001138000914000b44000b24000b200008040 20 10)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_1e_9l : ckA 6 0 1 3 1 0 9 1 22 0x5419041553215311042143214211032143113211031303125420532053100420432042100320031043103210 (.X 28 0xb44000a4c000b38000a54000b50000a4800134000123400113c00103c000d3c000e30000d30000b24000a18000b20000a0c000b1c000a080009140008140007040006100005100001100003000002000001000 1 7 16 (.L 9 0xa18000a0c000a080006100003000002000001100001000007040 6 10) (.X 6 0xb44000b38000b24000b20000b1c0007040 5 8 16 (.L 15 0xb44000b3800113c000e30000d3c000d30001234000a48000a18000a0c0006100003000005100005000008140 17 11) (.L 15 0xa4c000a48000a1800134000123400061000103c000d3c00051000113c000914000b44000b24000b200008140 19 10))) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_1l_9e : ckA 6 0 1 3 1 1 9 0 4 0x4211041943115415 (.L 3 0x10c0003080001000 3 1) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_1e_0e : ckA 7 32 1 3 1 0 0 0 27 0x632104156311532153110421432142110321431132116420632004140313631003125420532053100420432042100320031043103210 (.X 28 0xc54000a68000c48000c64000a6000175000164400154c00144c00114c001240001140000c3c000a18000c38000a0c000a34000c2c000a080009140008140007040006100005100001100003000002000001000 1 7 16 (.L 9 0xa18000a0c000a080006100003000002000001100001000007040 6 10) (.X 7 0xc54000c48000c3c000c38000c2c00072c2007040 5 8 16 (.L 16 0xc54000c4800154c00124000114c001140001644001858300a60000a18000a0c0006100003000005100005000008140 21 12) (.L 19 0xa68000a60000a1800176820175000166020164400061000144c00114c00051000154c000914000c54000f24300c3c000c380008382008140 26 10))) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_1l_0l : ckA 7 32 1 3 1 1 0 1 28 0x5411642063205310641054103210542063100419031304216411032043115311631143100312632153214211432143205320042042100418 (.X 44 0xe24000908000920000f2400092c001b3c200d6c000c2c200d30001140000d18000614001a4400194400114c001218000d18000d6c001a4400194400174400184c20182800165c20162800153800045000114c001240000640001140000f24000e24000d3000092c000404000a0400020400092000071400061400040c0002000001000 3 4 16 (.L 15 0x908000920000204000720200714000404000614000450000640001a50301a4400114000194400036420040c0 2 9) (.L 7 0xe2400090800153800020400151000040400040c0 9 14)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_4 :
    ckA 7 32 1 3 0 0 2 0 26 0x63115311042104114211032143113211642063200324641004140313631003125420532054105310042043204210031043103210 (.X 27 0xc5c000c50000c58000a6400184c001754001654001354001448001348000c44000a14000c40000a3c000c38000a34000c2c000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 15 0xc44000c40000c38000c2c00094420091000084020081000073820070400062c20060400040c00010c00050c0 17 12) (.L 19 0xc5c000c58000c50000c2c00175400165400144800062c20060400135400134800010000184c000200001960300a64000a08000a1400050c0 23 12)) = true ∧
    ckA 7 32 1 3 0 1 2 1 15 0x32853103210041842105320432054206410642063100313632043105410 (.L 39 0xc1c03011c100c04004830100c1c03081c10481c100c2000012000011c00081c00051c30050c00030800031000060c00090820082400081c000d10200d04000018200100000c04000c20000128000e30000d04000c04000120000b2800012800082400081c00060c00050c0003100003080001000 7 12) = true ∧
    ckA 7 32 1 3 9 0 8 0 24 0x631154155311042104114211032143113211632003136310031253204320541453100420041042100320031043103210 (.X 46 0xd44000d38000d30000b0c000b08000d50001448000d4c001348000b5c00104800103c000b18000610000b14000510000110000100000d50000d44000d4c000b5c00165400164000154000144800134800104800113c00103c000b18000d38000b0c000b14000d3000081c000b08000a240008040007040006100005100001100003000002000001000 0 3 3 (.L 9 0xd38000d30000a38200a240007302007040009000001000003000 14 13) (.L 14 0xd44000d3000113c00073020070400103c000100001540000200001754300b5c000b08000b0c0003000 17 13)) = true ∧
    ckA 7 32 1 3 9 1 8 1 27 0x632164196311532153110421432142110321431132116420632064180313631003125420532004205310432003200310431042103210 (.X 30 0xc54000a68000c48000a64000a6000175000164400154c00144c00114c001240001140000c3c000a1c000c38000a10000c34000c2c000a0c0009140008140006080007040006040005040002040004000003000002000001000 0 1 12 (.L 18 0xc3c000c38000c2c00093c20091400083820081400062c200608000504000204000704000a1c000a10000a0c0004000003000001000 15 12) (.X 3 0x81001006040001000 1 7 3 (.L 14 0xc3c000c38000c2c00093c20091400083820081400062c2006080008040006040005040002040007040 15 12) (.X 6 0xa68000a60000a10000a0c000a1c0007040 0 4 4 (.L 19 0xa68000a6000176820175000166020164400144c00114c00154c000c54000c38000c2c00083820081400062c2006080005000002000004000 26 10) (.L 17 0xc54000c48000c2c00154c00124000062c20060800114c001140000200001644000300001858300a60000a0c000a100004000 21 12)))) = true ∧
    ckA 7 32 1 3 8 0 10 0 20 0x63110313531104210411421103210311431132110312532443205414042004104310421003203210 (.L 42 0x124000123c001234001230001038000f38000d28000c28000b38000b2800112c00134430094c00091400050800090400010000091000040800070000030800124000123400123c00094c00123000112c001038000f38000b38000d28000c28000b2800091400090400091000081c00060c0005080004080003080001000 16 18) = true ∧
    ckA 7 32 1 3 8 1 10 1 26 0x63216411631153215411531104214321431142116420632864180313631003125420531004200410432003200310431042103210 (.X 29 0xc4c000a64000a60000a5c001648001544001444001244001340001240001140000c3c000a1c000c38000a10000c34000a18000c2c000a0c0009140008080007040006040005040002040004000003000002000001000 16 17 10 (.L 16 0xa1c000a18000a10000a0c000704000604000400000300000204000200000808000b20300c2c000c4c0013400011400 7 10) (.X 11 0x49140100a64000a1c000a10000a60000a5c00156020154400145c2014440011400 0 4 3 (.L 20 0xa64000a1c001664201648000704001240000504001340000914000c4c000f24300c3c000c2c00091400082c2008080005000002000001000004000 25 10) (.L 12 0xc3c000c2c00093c20091400082c200808000504000204000704000a1c000a100004000 15 12))) = true ∧
    ckA 7 32 1 3 1 0 9 1 27 0x632164190415631153215311042143214211032143113211642063200313631003125420532053100420432042100320031043103210 (.X 28 0xc50000a68000c44000a64000c60000a5c00164c00154000144800134800104800113c00103c000c38000a18000c34000a0c000c2c000a080009140008140007040006100005100001100003000002000001000 1 7 16 (.L 9 0xa18000a0c000a080006100003000002000001100001000007040 6 10) (.X 7 0xc50000c44000c38000c34000c2c00072c2007040 4 6 3 (.L 8 0xc38000c340009382009140008342008140005100006100 14 12) (.X 5 0xa68000a5c000a0c000a180006100 0 3 4 (.L 15 0xa68000a5c00166820164c00155c201540001348001048001448000c50000c340008342008140005000003000 26 10) (.L 11 0xc50000c4400144800113c00104800103c001540001754300a5c000a0c0003000 20 12)))) = true ∧
    ckA 7 32 1 3 1 1 9 0 4 0x4211041943115415 (.L 3 0x10c0003080001000 3 1) = true ∧
    ckA 6 0 1 4 1 0 0 0 24 0x542034203521421054103410542104100420052152113511042135203510541142113411041305155210052004120514 (.X 30 0x105000115400143c000a5c00055c00054c00094c001458001758001534001448001348001104001004000f04000804000538000d38000830000d3000052c00072c000a0c00090c0008180007180005100001080003080001000 2 3 3 (.X 6 0x1104001004000f040008040001080003080 15 20 4 (.L 16 0x54c00053800052c001348000d3800072c001448000d30000718001050000830000818001004000804000f0400143c0 19 5) (.L 15 0x1104000804001154000830001534000d30000d3800053800055c00054c00175800134800145800144800143c0 1 17)) (.L 7 0x55c00054c000a5c00094c000a0c00090c0003080 23 5)) = true ∧
    ckA 6 0 1 4 1 1 0 1 19 0x5421541135210521351105195211041254200413541035200520351005185210342004204210 (.L 39 0x22800092800020000093c000100000f30000b04001030000b1800060c00070c001048000b18000b0400072800022800093c000f34000b48001048000b44000e44001030000f30000e30000d30000b0400061000092800072800022800092000052000070c00060c00050c00040c0002000001000 10 2) = true ∧
    ckA 6 0 1 4 0 0 2 0 21 0x541105213511051152110421341142110424051404125420041354103520052035105210341004104210 (.X 25 0x84c00083c000844000a50001250000e50001340001240001140000f34000e34000a14000a30000a2c000a0400082400062400081c00041c00021c00060c00050c00040c0002000001000 3 4 9 (.L 19 0x84c00083c001340000f34001240000e34001250000e50000a50000a1400050c00060c00062400084c00083c00082400081c00041c00040c0 19 8) (.L 19 0x84c00084400083c00081c001340001140000f3400021c001240000e34000200001250000e50000100000a50000a04000a1400050c00040c0 19 8)) = true ∧
    ckA 6 0 1 4 0 1 2 1 16 0x5210051834205411041254213510421004283521351152115420052154100413 (.L 27 0xb28000c2c000628000c14000610000510000210000200000100000904000300000f24000f38000334000d20000c14000c2c000628000b2800090400081c0006100005100002100003000002000001000 10 11) = true ∧
    ckA 6 0 1 4 5 0 4 0 21 0x541105213515051152110421341142110412542004135410052035140510521034200420341004104210 (.X 35 0xa2c000a24000c04000a3c000a44000c50001140000c0c000c18000614000a4c000a3c000a44000c50000e50001340001240001140000f34000e34000c20000c0c000c18000c04000a2c00042c000a240002240008140007140006140004000003000002000001000 0 2 9 (.L 13 0xc50000c0c000e50000300000e34000400000f3400042c000a3c000a2c000a240002240002000 20 12) (.L 5 0xc0c000c040003000001000002000 3 12)) = true ∧
    ckA 6 0 1 4 5 1 4 1 17 0x54213519541135210521521104125420041335185410352005205210342004204210 (.L 34 0x224000824000200000830000100000c2c000a04000d2c000a1000040c00050c000d40000a10000a04000524000224000830000a40000d40000a38000f38000d2c000c2c000a10000a0400082400052400022400081800071800050c00040c0002000001000 9 2) = true ∧
    ckA 6 0 1 4 4 0 6 0 18 0x41354110521351105115211042134110411421104120520351405105210342404204210 (.L 38 0x113c00113400112c001124000f30000d30000b20000920000e30000a20000e40000a4000074000070400071000040c00010000113c00112c001134001124000740000e40000a40000f30000e30000d30000b20000a2000092000071800070400071000060c00050c00040c0002000001000 15 17) = true ∧
    ckA 6 0 1 4 4 1 6 1 12 0x351854105411041254213428542004133511352105215211 (.L 22 0x92000081c00032400021c000300000200000100000404000a10000414000a2c000a1000032400092000021c00081c0006140004140004040003000002000001000 8 9) = true ∧
    ckA 6 0 1 4 1 0 5 1 19 0x515542135195411352105215211041254200413541035200520351052103420042034104210 (.X 30 0x928000920000934000d30000e30000e44000b18000b08000934000948000b44000e44000b3c00103c000e30000d30000b18000b080009280007280003280009200005200001200007100006100005100003000002000001000 0 1 9 (.L 12 0xb18000b080006100002000007100003000007280003280009280009200001200001000 6 11) (.L 11 0x928000920000728000520000710000510000610000b18000b080002000001000 10 9)) = true ∧
    ckA 6 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_102_0e_2e : ckA 7 32 1 3 0 0 2 0 26 0x63115311042104114211032143113211642063200324641004140313631003125420532054105310042043204210031043103210 (.X 27 0xc5c000c50000c58000a6400184c001754001654001354001448001348000c44000a14000c40000a3c000c38000a34000c2c000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 15 0xc44000c40000c38000c2c00094420091000084020081000073820070400062c20060400040c00010c00050c0 17 12) (.L 19 0xc5c000c58000c50000c2c00175400165400144800062c20060400135400134800010000184c000200001960300a64000a08000a1400050c0 23 12)) = true := g_4.1
lemma c_102_0l_2l : ckA 7 32 1 3 0 1 2 1 15 0x32853103210041842105320432054206410642063100313632043105410 (.L 39 0xc1c03011c100c04004830100c1c03081c10481c100c2000012000011c00081c00051c30050c00030800031000060c00090820082400081c000d10200d04000018200100000c04000c20000128000e30000d04000c04000120000b2800012800082400081c00060c00050c0003100003080001000 7 12) = true := g_4.2.1
lemma c_102_9e_8e : ckA 7 32 1 3 9 0 8 0 24 0x631154155311042104114211032143113211632003136310031253204320541453100420041042100320031043103210 (.X 46 0xd44000d38000d30000b0c000b08000d50001448000d4c001348000b5c00104800103c000b18000610000b14000510000110000100000d50000d44000d4c000b5c00165400164000154000144800134800104800113c00103c000b18000d38000b0c000b14000d3000081c000b08000a240008040007040006100005100001100003000002000001000 0 3 3 (.L 9 0xd38000d30000a38200a240007302007040009000001000003000 14 13) (.L 14 0xd44000d3000113c00073020070400103c000100001540000200001754300b5c000b08000b0c0003000 17 13)) = true := g_4.2.2.1
lemma c_102_9l_8l : ckA 7 32 1 3 9 1 8 1 27 0x632164196311532153110421432142110321431132116420632064180313631003125420532004205310432003200310431042103210 (.X 30 0xc54000a68000c48000a64000a6000175000164400154c00144c00114c001240001140000c3c000a1c000c38000a10000c34000c2c000a0c0009140008140006080007040006040005040002040004000003000002000001000 0 1 12 (.L 18 0xc3c000c38000c2c00093c20091400083820081400062c200608000504000204000704000a1c000a10000a0c0004000003000001000 15 12) (.X 3 0x81001006040001000 1 7 3 (.L 14 0xc3c000c38000c2c00093c20091400083820081400062c2006080008040006040005040002040007040 15 12) (.X 6 0xa68000a60000a10000a0c000a1c0007040 0 4 4 (.L 19 0xa68000a6000176820175000166020164400144c00114c00154c000c54000c38000c2c00083820081400062c2006080005000002000004000 26 10) (.L 17 0xc54000c48000c2c00154c00124000062c20060800114c001140000200001644000300001858300a60000a0c000a100004000 21 12)))) = true := g_4.2.2.2.1
lemma c_102_8e_10e : ckA 7 32 1 3 8 0 10 0 20 0x63110313531104210411421103210311431132110312532443205414042004104310421003203210 (.L 42 0x124000123c001234001230001038000f38000d28000c28000b38000b2800112c00134430094c00091400050800090400010000091000040800070000030800124000123400123c00094c00123000112c001038000f38000b38000d28000c28000b2800091400090400091000081c00060c0005080004080003080001000 16 18) = true := g_4.2.2.2.2.1
lemma c_102_8l_10l : ckA 7 32 1 3 8 1 10 1 26 0x63216411631153215411531104214321431142116420632864180313631003125420531004200410432003200310431042103210 (.X 29 0xc4c000a64000a60000a5c001648001544001444001244001340001240001140000c3c000a1c000c38000a10000c34000a18000c2c000a0c0009140008080007040006040005040002040004000003000002000001000 16 17 10 (.L 16 0xa1c000a18000a10000a0c000704000604000400000300000204000200000808000b20300c2c000c4c0013400011400 7 10) (.X 11 0x49140100a64000a1c000a10000a60000a5c00156020154400145c2014440011400 0 4 3 (.L 20 0xa64000a1c001664201648000704001240000504001340000914000c4c000f24300c3c000c2c00091400082c2008080005000002000001000004000 25 10) (.L 12 0xc3c000c2c00093c20091400082c200808000504000204000704000a1c000a100004000 15 12))) = true := g_4.2.2.2.2.2.1
lemma c_102_1e_9l : ckA 7 32 1 3 1 0 9 1 27 0x632164190415631153215311042143214211032143113211642063200313631003125420532053100420432042100320031043103210 (.X 28 0xc50000a68000c44000a64000c60000a5c00164c00154000144800134800104800113c00103c000c38000a18000c34000a0c000c2c000a080009140008140007040006100005100001100003000002000001000 1 7 16 (.L 9 0xa18000a0c000a080006100003000002000001100001000007040 6 10) (.X 7 0xc50000c44000c38000c34000c2c00072c2007040 4 6 3 (.L 8 0xc38000c340009382009140008342008140005100006100 14 12) (.X 5 0xa68000a5c000a0c000a180006100 0 3 4 (.L 15 0xa68000a5c00166820164c00155c201540001348001048001448000c50000c340008342008140005000003000 26 10) (.L 11 0xc50000c4400144800113c00104800103c001540001754300a5c000a0c0003000 20 12)))) = true := g_4.2.2.2.2.2.2.1
lemma c_102_1l_9e : ckA 7 32 1 3 1 1 9 0 4 0x4211041943115415 (.L 3 0x10c0003080001000 3 1) = true := g_4.2.2.2.2.2.2.2.1
lemma c_110_1e_0e : ckA 6 0 1 4 1 0 0 0 24 0x542034203521421054103410542104100420052152113511042135203510541142113411041305155210052004120514 (.X 30 0x105000115400143c000a5c00055c00054c00094c001458001758001534001448001348001104001004000f04000804000538000d38000830000d3000052c00072c000a0c00090c0008180007180005100001080003080001000 2 3 3 (.X 6 0x1104001004000f040008040001080003080 15 20 4 (.L 16 0x54c00053800052c001348000d3800072c001448000d30000718001050000830000818001004000804000f0400143c0 19 5) (.L 15 0x1104000804001154000830001534000d30000d3800053800055c00054c00175800134800145800144800143c0 1 17)) (.L 7 0x55c00054c000a5c00094c000a0c00090c0003080 23 5)) = true := g_4.2.2.2.2.2.2.2.2.1
lemma c_110_1l_0l : ckA 6 0 1 4 1 1 0 1 19 0x5421541135210521351105195211041254200413541035200520351005185210342004204210 (.L 39 0x22800092800020000093c000100000f30000b04001030000b1800060c00070c001048000b18000b0400072800022800093c000f34000b48001048000b44000e44001030000f30000e30000d30000b0400061000092800072800022800092000052000070c00060c00050c00040c0002000001000 10 2) = true := g_4.2.2.2.2.2.2.2.2.2.1
lemma c_110_0e_2e : ckA 6 0 1 4 0 0 2 0 21 0x541105213511051152110421341142110424051404125420041354103520052035105210341004104210 (.X 25 0x84c00083c000844000a50001250000e50001340001240001140000f34000e34000a14000a30000a2c000a0400082400062400081c00041c00021c00060c00050c00040c0002000001000 3 4 9 (.L 19 0x84c00083c001340000f34001240000e34001250000e50000a50000a1400050c00060c00062400084c00083c00082400081c00041c00040c0 19 8) (.L 19 0x84c00084400083c00081c001340001140000f3400021c001240000e34000200001250000e50000100000a50000a04000a1400050c00040c0 19 8)) = true := g_4.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_0l_2l : ckA 6 0 1 4 0 1 2 1 16 0x5210051834205411041254213510421004283521351152115420052154100413 (.L 27 0xb28000c2c000628000c14000610000510000210000200000100000904000300000f24000f38000334000d20000c14000c2c000628000b2800090400081c0006100005100002100003000002000001000 10 11) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_5e_4e : ckA 6 0 1 4 5 0 4 0 21 0x541105213515051152110421341142110412542004135410052035140510521034200420341004104210 (.X 35 0xa2c000a24000c04000a3c000a44000c50001140000c0c000c18000614000a4c000a3c000a44000c50000e50001340001240001140000f34000e34000c20000c0c000c18000c04000a2c00042c000a240002240008140007140006140004000003000002000001000 0 2 9 (.L 13 0xc50000c0c000e50000300000e34000400000f3400042c000a3c000a2c000a240002240002000 20 12) (.L 5 0xc0c000c040003000001000002000 3 12)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_5l_4l : ckA 6 0 1 4 5 1 4 1 17 0x54213519541135210521521104125420041335185410352005205210342004204210 (.L 34 0x224000824000200000830000100000c2c000a04000d2c000a1000040c00050c000d40000a10000a04000524000224000830000a40000d40000a38000f38000d2c000c2c000a10000a0400082400052400022400081800071800050c00040c0002000001000 9 2) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_4e_6e : ckA 6 0 1 4 4 0 6 0 18 0x41354110521351105115211042134110411421104120520351405105210342404204210 (.L 38 0x113c00113400112c001124000f30000d30000b20000920000e30000a20000e40000a4000074000070400071000040c00010000113c00112c001134001124000740000e40000a40000f30000e30000d30000b20000a2000092000071800070400071000060c00050c00040c0002000001000 15 17) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_4l_6l : ckA 6 0 1 4 4 1 6 1 12 0x351854105411041254213428542004133511352105215211 (.L 22 0x92000081c00032400021c000300000200000100000404000a10000414000a2c000a1000032400092000021c00081c0006140004140004040003000002000001000 8 9) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_1e_5l : ckA 6 0 1 4 1 0 5 1 19 0x515542135195411352105215211041254200413541035200520351052103420042034104210 (.X 30 0x928000920000934000d30000e30000e44000b18000b08000934000948000b44000e44000b3c00103c000e30000d30000b18000b080009280007280003280009200005200001200007100006100005100003000002000001000 0 1 9 (.L 12 0xb18000b080006100002000007100003000007280003280009280009200001200001000 6 11) (.L 11 0x928000920000728000520000710000510000610000b18000b080002000001000 10 9)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_1l_5e : ckA 6 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_5 :
    ckA 7 0 1 4 1 0 0 0 29 0x4100420351004216520641064110520051552103520421134113521642154215411351152110521421054103420341054200413642004120514 (.X 37 0x1a4c001c0400016c001c20001b20001a1c00171c00181000194400190c00180c00170c000a3c000c58000158000818000418001354000154000350001348000448000138000c40001140000f34000e34000c2c000a2c000a240003240008140007140006140004080003080001000 5 8 10 (.L 17 0x170c00180c00030800171c001810000408001a1c000448001a4c001348001354000154001c0400016c001c20001b200008140 3 23) (.X 9 0x1852010190c00180c00032400030800170c00171c0007140008140 2 4 19 (.L 18 0x154000138000158001354000e34000c58001348000f34000c2c000448000a3c000a2c001810000a2400180c0003240003080004080 21 1) (.L 19 0x190c000324001944000a24001140000a2c000c40000c2c000c5800015800016c000154001b200013540008180013480004180004480004080 3 25))) = true ∧
    ckA 7 0 1 4 1 1 0 1 26 0x64215421651164115411352105213511051952110412041365206420542065106410541035200520351005185210342004204210 (.X 43 0xf04000e4c000f64000f18000f58001654000e34000e30000e24000920000f64000f5c001344000f58001460001960001754001254001654001440001340001240001140000e34000e30000708000f04000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 0 1 3 (.L 19 0xf64000f1800196000060c00146000070c00144000072c001340000d2c000e4c000e34000e30000d2c000c2c00070800022c0002000001000 25 15) (.L 10 0xe34000e30000d2c000c2c00072c00070c00060c000f18000f040001000 13 14)) = true ∧
    ckA 7 0 1 4 0 0 2 0 26 0x64115411052135110511521104213411421104240514041304126520642054206510641054103520052035105210341004104210 (.X 32 0xe5c000e4c000e54000d64001660001960001260001750001650001550001344001244000e30000d14000e2c000d40000e24000d3c000e20000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 3 (.L 13 0xe30000e2c000e24000e20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 14) (.L 20 0xe5c000e54000e4c000e2000175000155000134400081c00165000124400021c001660001260000200001960000100000d64000d04000d1400050c0 23 14)) = true ∧
    ckA 7 0 1 4 0 1 2 1 25 0x412642154216511641154113521052135115211041365206420542065106410541035200520351005185210342004284210 (.L 51 0x185c00185400185000181800175800154c00144c00060c00125800104c00070c00123c00103c00072c00113c000d2c000e44000e34000e24000920000e4400185c00185400185000125800175800154c00104c00144c00123c00113c00103c000e34000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 23 24) = true ∧
    ckA 7 0 1 4 5 0 4 0 24 0x642005213410041004200421051152113515051035140520521042113411541104126411421054203420041354106410 (.X 35 0x71800141c00131c000248000730000c2c00020000170800141400025800171000164000054c00055400015400141c000e1c00131c000248000a4800073000024400104400103c000e2c000d2c000c2c000824000a2400081800071800050c00040c0002000001000 0 1 18 (.L 14 0x131c00071800054c00081800050c00082400040c000a24001710000a480017080002480002000001000 7 19) (.L 7 0x141c00131c00141400054c0005540001540001000 7 20)) = true ∧
    ckA 7 0 1 4 5 1 4 1 24 0x421034206410642035213518042052110521542065206511542164213520641154113519041252100520041354106510 (.X 38 0x52800050c00025000111400023c000234000530000520000200000100001508001744000b4c001758000938001638001504000250000e5000134000014800111400023c00103c000234000e34000730000530000b2800052800091000072000052000071800050c00040c0002000001000 3 4 3 (.L 14 0x25000023c000e5000103c001638001340001758000b4c001744000b2800111400052800050c00040c0 20 2) (.L 7 0x250000234000e50000e3400093800091000040c0 20 2)) = true ∧
    ckA 7 0 1 4 4 0 6 0 19 0x3514521052110520051004200412641135110521051104134210342454110421041134114211 (.L 39 0x91c00081c00031c00021c000940000840000300000200001028000100000a10000404000b10000b30000f30000e30000d30000f44000e44001244000d18000940000840001028000f30000e30000d30000b30000b10000a1000031c00021c00091c00081c0006140004040003000002000001000 7 9) = true ∧
    ckA 7 0 1 4 4 1 6 1 22 0x6421542165116411541135210521351152110412041365206420342854206510351864105410352005205210 (.L 47 0xc54000c4c000c48000c04001550001344001244000100001050000e44000200001034000e3400021c000f34000a1c000b3c000b28000b1000040c000b3c000c54000c4c000c48001050001550001344000e44001244001034000f34000e34000b28000c04000b24000220000b18000b10000a1c00021c00091c00081c00060c00050c00040c0002000001000 21 12) = true ∧
    ckA 7 0 1 4 9 0 8 0 26 0x65156411541105213511051152110421341142110413041264205420651464105410052035100510521034200420341004104210 (.X 52 0xf48000f34000f28000e60000e0c000e04000f58000f50000e20000e1800164c00144c00081400061400154c00071400155c00115c000724000224000f58000f48000f5000196000195c00155c00185c00115c00164c00154c00144c001240001140000e20000f34000e0c000e18000b28000e04000d30000430000b24000724000a240002240008140007140006140004000003000002000001000 0 2 9 (.L 16 0xe60000e0c00185c00030000115c000400001140000430001240000d30000f48000f34000f28000a240002240002000 24 14) (.L 5 0xe0c000e040003000001000002000 3 14)) = true ∧
    ckA 7 0 1 4 9 1 8 1 29 0x54203520052065196521521035103420042034100410421054216421642004214211341104126411541064105411041365183521052135115211 (.X 36 0xe70001c54000340001c6c001060001b5c001a5c001a2800192800142800182800084c000a48000858001758001544001444001344001244000d3000103c000a3c000e14000d14000214000c2c00062c000a2400062400081c00051c0006040005100003000002000001000 7 8 19 (.X 5 0xe14000d1400021400051c00081c0 0 2 4 (.L 18 0x1428001a28000a24001444001a5c000624001544001b5c00062c001c54001c6c000c2c000e70000d30000e14000d140002140002000 10 20) (.L 11 0x1828000a3c000a2400106000103c0006240003400006040003000001000002000 10 24)) (.L 11 0x1428000a48001a28001444001244001a5c00134400175800084c00085800081c0 10 20)) = true ∧
    ckA 7 0 1 4 8 0 10 0 26 0x4136411541105213511051152110421341142110412642454206514641054103520052035100510521034200420341004104210 (.L 72 0x195800195000194800192c00164c00144c001240000b2800154c00114000022800155c00115c00020000185c000100000f60000f04000f0c000f60000f04000300000100000f0c000f18000614000408000400000f2000081400081c000714000614000914000434000728000228001958001948001950000f6000155c00185c00115c00164c00154c00144c001240001140000f20000f0c00091c00081c000f18000c2c000408000f04000934000e34000434000c28000728000b280002280009140008140007140006140004000003000002000001000 22 25) = true ∧
    ckA 7 0 1 4 8 1 10 1 28 0x3511651834104210652054106410641165110420542004114211541134110520351035205211052164213521542104136428041252100510 (.X 34 0x1438000e4c001960000e6c00096c001a10001958000b5800184800115c00045c000454001654000918001408000708000c08001308001208001128000f40000440000f34000e34000c04000b04000a0400092000042000071400061400040c0002000001000 8 9 4 (.L 21 0x45400045c00165400115c000b58001128000b04000a04000c04000c08001408001308000708001438000e4c000714000e6c00061400096c0009180009200 21 4) (.L 20 0x1208000c08000200001408001848000c04000100001438001960000b04000e34001958000b58000f34001654000f400004540004400004200009200 2 18)) = true ∧
    ckA 7 0 1 4 1 0 5 1 25 0x515642154216511351964115411352105215211041204136520642054206410541035200520351052103420042034104210 (.X 36 0xe18000e08000e5c000e4c001348000d40000e5c000e54000d60000e4c00115800175800154800144800134800113c00103c000d30000e18000d2c00070c000e08000d24000c28000728000b280003280005200009200001200007100006100005100003000002000001000 0 2 3 (.L 23 0xe5c000e1800175800061000115800071000113c00072800103c000c28000d40000d30000d2c000d24000c28000b2800092000070c0003280001200003000001000002000 23 14) (.L 14 0xd30000d2c000d24000c28000b28000920000728000520000710000510000610000e18000e080002000 12 13)) = true ∧
    ckA 7 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 7 0 1 4 5 0 9 1 25 0x6519641154110521351505115211042134114211041304126420542064105410352005203510521034200420341004104210 (.X 35 0xe30000e28000e44000e4c001348000e54000e44000d60000e4c000d5c00175800105800154800144800134800113c00103c000d1c000e30000d0c000e28000d0400082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 9 (.L 20 0xd5c000d1c000d0c00175800071400030000105800081400040000103c00082c00042c00113c000c2c000e44000e30000e28000a240002240002000 23 13) (.L 15 0xe30000e28000c2c000a2400082c000624000814000614000714000d1c000d0c000d040003000001000002000 12 14)) = true ∧
    ckA 7 0 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 64 1 4 1 0 0 0 34 0x6411041004207410642154210514642065203420542054117420421034100515341104214211352135110521521105203520351052107411041375200412742154106410 (.X 37 0x2050001f50001684001460000960000a0c00200c001f0c001644000578000e70001d7000036c001a5c00195c00095c00185c00163400012000055400144c00014c00054800054000053000113c00103c000e2c000d2c000c2c000a1c00091c00081c0003180005100003080001000 0 1 19 (.X 7 0x5540005400005300005100005780000782001000 23 9 13 (.X 8 0x6095c101f0c000318000308000a0c000a1c00091c00095c0 11 13 10 (.L 17 0x1f0c000318001f5000211820168400146000164400185c00113c001a5c00103c001568300554000540000530000c2c000d2c0 3 31) (.L 19 0x554000530001a54201a5c000c2c00185c000e2c001460000e70001f50001d70001f0c000274300308000318002118201684001634000d2c0 21 5)) (.L 7 0x554000510001a54201a5c00191020195c00095c0 21 5)) (.L 11 0xa0c00200c001f0c000a1c002050001f5000081c00144c00012000014c0001000 3 10)) = true ∧
    ckA 8 64 1 4 1 1 0 1 33 0x742174116421542175116511641154113521052135110519521175207420041204137410652064205420751065106410541035200520351005185210342004204210 (.X 47 0x110400105c00118000111800117c001a7c201a6400104c00104800103c00093c20092000118000117000175400117c001874001e74001b70201b64001664001a6400185000175000165000155000104c00104800070800110400102c00061000103c000e30000730000d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 1 17 17 (.L 11 0x104c001048000e4c200e30000d48200d3000073000070c00060c0011180011040 19 16) (.L 23 0x1180001118001e80201e7400060c00187400070c001850000730001750000e3000105c00133830104c001048000e30000d48200d300007080002300002000001000011040 32 17)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_111_1e_0e : ckA 7 0 1 4 1 0 0 0 29 0x4100420351004216520641064110520051552103520421134113521642154215411351152110521421054103420341054200413642004120514 (.X 37 0x1a4c001c0400016c001c20001b20001a1c00171c00181000194400190c00180c00170c000a3c000c58000158000818000418001354000154000350001348000448000138000c40001140000f34000e34000c2c000a2c000a240003240008140007140006140004080003080001000 5 8 10 (.L 17 0x170c00180c00030800171c001810000408001a1c000448001a4c001348001354000154001c0400016c001c20001b200008140 3 23) (.X 9 0x1852010190c00180c00032400030800170c00171c0007140008140 2 4 19 (.L 18 0x154000138000158001354000e34000c58001348000f34000c2c000448000a3c000a2c001810000a2400180c0003240003080004080 21 1) (.L 19 0x190c000324001944000a24001140000a2c000c40000c2c000c5800015800016c000154001b200013540008180013480004180004480004080 3 25))) = true := g_5.1
lemma c_111_1l_0l : ckA 7 0 1 4 1 1 0 1 26 0x64215421651164115411352105213511051952110412041365206420542065106410541035200520351005185210342004204210 (.X 43 0xf04000e4c000f64000f18000f58001654000e34000e30000e24000920000f64000f5c001344000f58001460001960001754001254001654001440001340001240001140000e34000e30000708000f04000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 0 1 3 (.L 19 0xf64000f1800196000060c00146000070c00144000072c001340000d2c000e4c000e34000e30000d2c000c2c00070800022c0002000001000 25 15) (.L 10 0xe34000e30000d2c000c2c00072c00070c00060c000f18000f040001000 13 14)) = true := g_5.2.1
lemma c_111_0e_2e : ckA 7 0 1 4 0 0 2 0 26 0x64115411052135110511521104213411421104240514041304126520642054206510641054103520052035105210341004104210 (.X 32 0xe5c000e4c000e54000d64001660001960001260001750001650001550001344001244000e30000d14000e2c000d40000e24000d3c000e20000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 3 (.L 13 0xe30000e2c000e24000e20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 14) (.L 20 0xe5c000e54000e4c000e2000175000155000134400081c00165000124400021c001660001260000200001960000100000d64000d04000d1400050c0 23 14)) = true := g_5.2.2.1
lemma c_111_0l_2l : ckA 7 0 1 4 0 1 2 1 25 0x412642154216511641154113521052135115211041365206420542065106410541035200520351005185210342004284210 (.L 51 0x185c00185400185000181800175800154c00144c00060c00125800104c00070c00123c00103c00072c00113c000d2c000e44000e34000e24000920000e4400185c00185400185000125800175800154c00104c00144c00123c00113c00103c000e34000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 23 24) = true := g_5.2.2.2.1
lemma c_111_5e_4e : ckA 7 0 1 4 5 0 4 0 24 0x642005213410041004200421051152113515051035140520521042113411541104126411421054203420041354106410 (.X 35 0x71800141c00131c000248000730000c2c00020000170800141400025800171000164000054c00055400015400141c000e1c00131c000248000a4800073000024400104400103c000e2c000d2c000c2c000824000a2400081800071800050c00040c0002000001000 0 1 18 (.L 14 0x131c00071800054c00081800050c00082400040c000a24001710000a480017080002480002000001000 7 19) (.L 7 0x141c00131c00141400054c0005540001540001000 7 20)) = true := g_5.2.2.2.2.1
lemma c_111_5l_4l : ckA 7 0 1 4 5 1 4 1 24 0x421034206410642035213518042052110521542065206511542164213520641154113519041252100520041354106510 (.X 38 0x52800050c00025000111400023c000234000530000520000200000100001508001744000b4c001758000938001638001504000250000e5000134000014800111400023c00103c000234000e34000730000530000b2800052800091000072000052000071800050c00040c0002000001000 3 4 3 (.L 14 0x25000023c000e5000103c001638001340001758000b4c001744000b2800111400052800050c00040c0 20 2) (.L 7 0x250000234000e50000e3400093800091000040c0 20 2)) = true := g_5.2.2.2.2.2.1
lemma c_111_4e_6e : ckA 7 0 1 4 4 0 6 0 19 0x3514521052110520051004200412641135110521051104134210342454110421041134114211 (.L 39 0x91c00081c00031c00021c000940000840000300000200001028000100000a10000404000b10000b30000f30000e30000d30000f44000e44001244000d18000940000840001028000f30000e30000d30000b30000b10000a1000031c00021c00091c00081c0006140004040003000002000001000 7 9) = true := g_5.2.2.2.2.2.2.1
lemma c_111_4l_6l : ckA 7 0 1 4 4 1 6 1 22 0x6421542165116411541135210521351152110412041365206420342854206510351864105410352005205210 (.L 47 0xc54000c4c000c48000c04001550001344001244000100001050000e44000200001034000e3400021c000f34000a1c000b3c000b28000b1000040c000b3c000c54000c4c000c48001050001550001344000e44001244001034000f34000e34000b28000c04000b24000220000b18000b10000a1c00021c00091c00081c00060c00050c00040c0002000001000 21 12) = true := g_5.2.2.2.2.2.2.2.1
lemma c_111_9e_8e : ckA 7 0 1 4 9 0 8 0 26 0x65156411541105213511051152110421341142110413041264205420651464105410052035100510521034200420341004104210 (.X 52 0xf48000f34000f28000e60000e0c000e04000f58000f50000e20000e1800164c00144c00081400061400154c00071400155c00115c000724000224000f58000f48000f5000196000195c00155c00185c00115c00164c00154c00144c001240001140000e20000f34000e0c000e18000b28000e04000d30000430000b24000724000a240002240008140007140006140004000003000002000001000 0 2 9 (.L 16 0xe60000e0c00185c00030000115c000400001140000430001240000d30000f48000f34000f28000a240002240002000 24 14) (.L 5 0xe0c000e040003000001000002000 3 14)) = true := g_5.2.2.2.2.2.2.2.2.1
lemma c_111_9l_8l : ckA 7 0 1 4 9 1 8 1 29 0x54203520052065196521521035103420042034100410421054216421642004214211341104126411541064105411041365183521052135115211 (.X 36 0xe70001c54000340001c6c001060001b5c001a5c001a2800192800142800182800084c000a48000858001758001544001444001344001244000d3000103c000a3c000e14000d14000214000c2c00062c000a2400062400081c00051c0006040005100003000002000001000 7 8 19 (.X 5 0xe14000d1400021400051c00081c0 0 2 4 (.L 18 0x1428001a28000a24001444001a5c000624001544001b5c00062c001c54001c6c000c2c000e70000d30000e14000d140002140002000 10 20) (.L 11 0x1828000a3c000a2400106000103c0006240003400006040003000001000002000 10 24)) (.L 11 0x1428000a48001a28001444001244001a5c00134400175800084c00085800081c0 10 20)) = true := g_5.2.2.2.2.2.2.2.2.2.1
lemma c_111_8e_10e : ckA 7 0 1 4 8 0 10 0 26 0x4136411541105213511051152110421341142110412642454206514641054103520052035100510521034200420341004104210 (.L 72 0x195800195000194800192c00164c00144c001240000b2800154c00114000022800155c00115c00020000185c000100000f60000f04000f0c000f60000f04000300000100000f0c000f18000614000408000400000f2000081400081c000714000614000914000434000728000228001958001948001950000f6000155c00185c00115c00164c00154c00144c001240001140000f20000f0c00091c00081c000f18000c2c000408000f04000934000e34000434000c28000728000b280002280009140008140007140006140004000003000002000001000 22 25) = true := g_5.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_8l_10l : ckA 7 0 1 4 8 1 10 1 28 0x3511651834104210652054106410641165110420542004114211541134110520351035205211052164213521542104136428041252100510 (.X 34 0x1438000e4c001960000e6c00096c001a10001958000b5800184800115c00045c000454001654000918001408000708000c08001308001208001128000f40000440000f34000e34000c04000b04000a0400092000042000071400061400040c0002000001000 8 9 4 (.L 21 0x45400045c00165400115c000b58001128000b04000a04000c04000c08001408001308000708001438000e4c000714000e6c00061400096c0009180009200 21 4) (.L 20 0x1208000c08000200001408001848000c04000100001438001960000b04000e34001958000b58000f34001654000f400004540004400004200009200 2 18)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_1e_5l : ckA 7 0 1 4 1 0 5 1 25 0x515642154216511351964115411352105215211041204136520642054206410541035200520351052103420042034104210 (.X 36 0xe18000e08000e5c000e4c001348000d40000e5c000e54000d60000e4c00115800175800154800144800134800113c00103c000d30000e18000d2c00070c000e08000d24000c28000728000b280003280005200009200001200007100006100005100003000002000001000 0 2 3 (.L 23 0xe5c000e1800175800061000115800071000113c00072800103c000c28000d40000d30000d2c000d24000c28000b2800092000070c0003280001200003000001000002000 23 14) (.L 14 0xd30000d2c000d24000c28000b28000920000728000520000710000510000610000e18000e080002000 12 13)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_1l_5e : ckA 7 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_5e_9l : ckA 7 0 1 4 5 0 9 1 25 0x6519641154110521351505115211042134114211041304126420542064105410352005203510521034200420341004104210 (.X 35 0xe30000e28000e44000e4c001348000e54000e44000d60000e4c000d5c00175800105800154800144800134800113c00103c000d1c000e30000d0c000e28000d0400082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 9 (.L 20 0xd5c000d1c000d0c00175800071400030000105800081400040000103c00082c00042c00113c000c2c000e44000e30000e28000a240002240002000 23 13) (.L 15 0xe30000e28000c2c000a2400082c000624000814000614000714000d1c000d0c000d040003000001000002000 12 14)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_5l_9e : ckA 7 0 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_1e_0e : ckA 8 64 1 4 1 0 0 0 34 0x6411041004207410642154210514642065203420542054117420421034100515341104214211352135110521521105203520351052107411041375200412742154106410 (.X 37 0x2050001f50001684001460000960000a0c00200c001f0c001644000578000e70001d7000036c001a5c00195c00095c00185c00163400012000055400144c00014c00054800054000053000113c00103c000e2c000d2c000c2c000a1c00091c00081c0003180005100003080001000 0 1 19 (.X 7 0x5540005400005300005100005780000782001000 23 9 13 (.X 8 0x6095c101f0c000318000308000a0c000a1c00091c00095c0 11 13 10 (.L 17 0x1f0c000318001f5000211820168400146000164400185c00113c001a5c00103c001568300554000540000530000c2c000d2c0 3 31) (.L 19 0x554000530001a54201a5c000c2c00185c000e2c001460000e70001f50001d70001f0c000274300308000318002118201684001634000d2c0 21 5)) (.L 7 0x554000510001a54201a5c00191020195c00095c0 21 5)) (.L 11 0xa0c00200c001f0c000a1c002050001f5000081c00144c00012000014c0001000 3 10)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_1l_0l : ckA 8 64 1 4 1 1 0 1 33 0x742174116421542175116511641154113521052135110519521175207420041204137410652064205420751065106410541035200520351005185210342004204210 (.X 47 0x110400105c00118000111800117c001a7c201a6400104c00104800103c00093c20092000118000117000175400117c001874001e74001b70201b64001664001a6400185000175000165000155000104c00104800070800110400102c00061000103c000e30000730000d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 1 17 17 (.L 11 0x104c001048000e4c200e30000d48200d3000073000070c00060c0011180011040 19 16) (.L 23 0x1180001118001e80201e7400060c00187400070c001850000730001750000e3000105c00133830104c001048000e30000d48200d300007080002300002000001000011040 32 17)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_6 :
    ckA 8 64 1 4 0 0 2 0 31 0x7411641154110521351105115211042134114211752074200424751005140413741004126520642054206510641054103520052035105210341004104210 (.X 32 0xf6c000f5c000f64000d78001a70001d70001670001b60001a60001960001754001654000f50000d14000f4c000d48000f44000d40000f38000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 3 (.L 17 0xf50000f4c000f44000f38000c50200c28000b4c200b2800094420091c00083820081c00062800041c00060c00040c00050c0 20 15) (.L 22 0xf6c000f64000f5c000f38001b6000196000175400083820081c001a6000165400021c001a70001670000200001d70000100001e74300d78000d04000d1400050c0 27 15)) = true ∧
    ckA 8 64 1 4 0 1 2 1 32 0x74217511041274116421542165116411541135210521351152117520041374106520742064205420751065106410541035200520351005185210342004284210 (.L 58 0x1d7c001d78001d70001d18001b7c201b6800197820195c00187020185c00060c00166800145c00070c00164c00144c00073000154c000f3000115400123c301148001140000940200920001154001d7c001d78001d70001668001b6800195c00145c00185c00164c00154c00144c00114800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 31 29) = true ∧
    ckA 8 64 1 4 5 0 4 0 27 0x741164115411052135150511521104213411421174200413741004126420542064105410052035140510521034200420341004104210 (.X 38 0xf40000f38000d04000f4c000f54000d68001550000d0c000d18000614000f5c000f4c000f54000d68001960001260001750001650001550001344001244000d20000f40000d0c000d18000f38000d04000c2c00042c000a240002240008140007140006140004000003000002000001000 0 2 10 (.L 19 0xd68000d0c00196820196000030000126000040000124400042c001344000c2c000f4c001030300f40000f38000a38200a240002240002000 26 13) (.L 5 0xd0c000d040003000001000002000 3 13)) = true ∧
    ckA 8 64 1 4 5 1 4 1 31 0x6510052075116511521035187411641154106410642154215411351974207520741065203520342074210413751054206420041242100420052135215211 (.X 40 0x224001024000f24000e2400153820165400052800092000050c001a74001e20201e58001d14001814000570001b7020126c001a3000166400176020125c00165400042c00014c00144c001244000224001024000f24000e24000d1c000c1c000b1c00052800092000071800050c00040c0002000001000 0 2 4 (.L 13 0x1d1400050c001a7400040c001a3000042c000c1c000b1c0007180010183010240002240002000 5 29) (.L 16 0xf24001024000d3c200d1c000640200718000c1c001a30001a74001d1400052800142820144c00014c0001000002000 9 15)) = true ∧
    ckA 8 64 1 4 4 0 6 0 20 0x74110413641154110521351105115211042134110411421104120520351405105210342404204210 (.L 41 0x123c00123400122c001224000f30000d30000b20000920000e30000a20000e40000a4000114000134430074c00070400071000040c00010000123c00122c00123400074c001224000e40001140000a40000f30000e30000d30000b20000a2000092000071800070400071000060c00050c00040c0002000001000 15 18) = true ∧
    ckA 8 64 1 4 4 1 6 1 29 0x74217511741164215421651164115411352105213511521175200412041374106520742064203428542075106510351864105410352005205210 (.L 54 0xf70000f6c000f68000f0400197020196000176c201754001668201654000100001460001254000200001444001244000220001344000c20000e4c001030300e40000e3400043420040c000e4c000f70000f6c000f68001460001960001754001254001654001444001344001244000e40000f04000e2c000224000e1c000e34000c20000220000a2c200a2000092000061c20060c00050c00040c0002000001000 28 15) = true ∧
    ckA 8 64 1 4 9 0 8 0 29 0x5100410351052100520742005216410651434207411542064203511641165153411541152110511421104215410341004124210042004137410 (.X 49 0x170400011c000100001b10000448000408000460000158000124001c10001960000a58000a24000614000c2c001c64001c10001b10001968000a3c001b0c001a18001518001960000460001704000a5800015800155000065000034c00114c000448001140000e34000830000f2c000e2c000d2c000c2c000a2400012400081c00011c0003140006140004080003080001000 2 3 3 (.L 16 0x10000011c00150020151800081c000614000830000314000c2c001b0c000e2c001b100012383004480004080003080 0 1) (.L 11 0x170400010000105c20114000150020151800114c00061400034c0003140003080 1 23)) = true ∧
    ckA 8 64 1 4 9 1 8 1 34 0x6411041004207410642154216420652054207519751874204210342034105411341104214211352135110521521105203520351052107411041375200412742154106410 (.X 38 0x2054001f54001284001550000950000a0c00200c001f0c001244000578000e70001d70001b64001a6400096400146400036000080400055c00055800154c00144c00014c00123400054000053000113c00103c000e2c000d2c000c2c000a1c00091c00081c0003180005100003080001000 25 9 13 (.X 9 0x5096410200c001f0c000318000308000a0c000a1c00091c0009640 19 21 10 (.L 5 0x200c001f0c002054001f5400154c0 3 32) (.X 9 0x5135410055800054000053000057800007820010000014c00154c0 11 13 10 (.L 17 0x1f0c000318001f5400211820128400155000124400146400113c001b6400103c00166c300558000540000530000c2c000d2c0 3 31) (.L 19 0x558000530001b58201b64000c2c001464000e2c001550000e70001f54001d70001f0c000274300308000318002118201284001234000d2c0 22 5))) (.L 20 0xa0c00200c001f0c000a1c002054001f5400081c00154c00080400014c000100001e00300578000558000510001b58201b64001a10201a640009640 3 10)) = true ∧
    ckA 8 64 1 4 8 0 10 0 27 0x741064240420041074110412421054203410342064115411341105200510351052104211041304213511051105215211541065146410 (.L 63 0x1a2000052000081000081c00006820020000050c00040c00091c00024800060c00093800144800063c000f3800175000103c001754001640301654001854000d54000c54001850001750000d28000c28001444001244000b28001344001850001750000520001a2000022c001364001448000248000810000d54001854001754001654000c5400144400134400124400103c00063c000938000f38000d28000c28000b2800091c00081c00060c00050c00040c0002040002000001000 8 26) = true ∧
    ckA 8 64 1 4 8 1 10 1 31 0x520741175116511641064113410041064215421541174107428752075180413652035205420742105100412421004205210541035100521352135115211 (.X 32 0x678001e24001d2400097000146c00063400056800146400056000086000095c00085c00025400165400140400133c00033c00123c00113c00103c000e30000d3000092c00062800092800091c00081c0006100005100003000002000001000 0 3 3 (.L 17 0x95c00091c001e2400092800085c00081c00067800062800086000061000056000051000056800136830133c00033c0003000 23 9) (.L 26 0x113c00133c000e44200e30001a4c200568000d30000510000634000610000678001e2400092c000970001d2400162c201654001b7020146c0019742014640002540014040002000001000003000 15 17)) = true ∧
    ckA 8 64 1 4 1 0 5 1 31 0x5210351005203521521164105410341054216421052105157520741065206420742104120420041374203520421054203420751165117411641135195411 (.X 35 0xd38000d30001d78001e24001e70001d60001b58001c34000d14001468001b68000d0c00186400185c00085c00165400142c00132c00122c00112c00091c00101c000f1c000d38000d30000830000b2800091800081800071800041420040000020c2002000001000 12 8 3 (.L 17 0x112c00122c000b2800194420186400104820101c000f28200f1c001d6000091c001d78001e24001e70001c34000d300008300 11 17) (.L 27 0xd38001c34001538201654001e70001b58001e24001b6800091c00146800101c00142c00124030122c00112c000b2800194420186400101c000f28200f1c00185c00091800071800085c0008180008300 14 13)) = true ∧
    ckA 8 64 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 64 1 4 5 0 9 1 28 0x3515642074100511341052110521741175190410042004127420352035100520521042110413042134116411541142105420342054106410 (.X 37 0x192400093c00092000182400095400166000165400166c001210001660000e0c001a0c001924001824000d0400044400045c00015c001654000954001440001340001240001140000c4000093c000a1c000e2c000d2c000c2c000a200009200007140006140004080003080001000 0 1 18 (.L 21 0xc40001140001440000c2c000444000650200614000e2c000408000714000e0c000308000a1c001a0c000a20000f6830093c0009200019240000642001000 16 12) (.L 11 0xc40001240001140000c2c001210000444000d2c00045c000d0400015c0001000 16 12)) = true ∧
    ckA 8 64 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true ∧
    ckA 7 8 1 5 1 0 0 0 31 0x615462165214611451165113621062136116211052135115211061405124620452065200513461045106510362006203610621035200520351005105210 (.X 31 0xc5c000c50000c78001070001d70001064001b64001a6400185400175400165400144800134800101c00100c001044000408001004000c34000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 9 (.X 17 0x1020010107000106400100c00101c000714000814000f20300f34000e34000c5c000c50000c34000c24000a240002282002000 0 3 3 (.L 15 0x1070001064001d70001b6400187420185400166c201654001754000c5c000c34000e340004382004000003000 28 16) (.L 13 0xc5c000c50001754001448001654001348001b58301b64001a4c301a6400106400100c0003000 23 12)) (.L 15 0xc34000c24000f34000b2400083c20081400062c20061400071400101c00100c0010040003000001000002000 13 12)) = true ∧
    ckA 7 8 1 5 1 1 0 1 24 0x462165216511362106214611361106196211051246204520652005136510362006204610361006186210352005205210 (.L 44 0xc2c000a2c000230200200000a4c00010000133c000e0400143c000e1c00070c00080c001750301758000e1c000e04000d20300d2c000c2c000a4c001340000e58001758000e5400125400143c00133c00114820113c00103c000e04000710000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 11 12) = true ∧
    ckA 7 8 1 5 0 0 2 0 26 0x46114511651106213611061162110521351152110524061405124620652005134610451065103620062036106210351005105210 (.X 25 0xa58000a48000a50000d5c00195c00185c00164c00154c00144c001240001140000d14000d3c000d38000d04000a2c000c2c000a1c00091c00081c00060c00050c00040c0002000001000 3 4 10 (.L 23 0xa58000a4800164c00124000154c00114000195430195c00184430185c000d5c000d1400050c00060c000c18300c2c000a58000a48000a2c000a1c00091c00042420040c0 22 10) (.L 22 0xa58000a50000a48000a1c00164c00144c00124000081c00154c00114000022020020000195430195c00184430185c000100000d5c000d04000d1400050c00040c0 22 10)) = true ∧
    ckA 7 8 1 5 0 1 2 1 23 0x46216521051246116511362106213611621146206520051365103620062046103610061862104520352005285210 (.L 37 0x1454001448001420001654001348000810001158201138000f4c200f38000910001038000d24300d30000b40001454001654001448001348001138001038000f38000d0c000814000b30000d30000330000b2800072800091000081000061c20061000051000020c2002000001000 21 20) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_112_0e_2e : ckA 8 64 1 4 0 0 2 0 31 0x7411641154110521351105115211042134114211752074200424751005140413741004126520642054206510641054103520052035105210341004104210 (.X 32 0xf6c000f5c000f64000d78001a70001d70001670001b60001a60001960001754001654000f50000d14000f4c000d48000f44000d40000f38000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 3 (.L 17 0xf50000f4c000f44000f38000c50200c28000b4c200b2800094420091c00083820081c00062800041c00060c00040c00050c0 20 15) (.L 22 0xf6c000f64000f5c000f38001b6000196000175400083820081c001a6000165400021c001a70001670000200001d70000100001e74300d78000d04000d1400050c0 27 15)) = true := g_6.1
lemma c_112_0l_2l : ckA 8 64 1 4 0 1 2 1 32 0x74217511041274116421542165116411541135210521351152117520041374106520742064205420751065106410541035200520351005185210342004284210 (.L 58 0x1d7c001d78001d70001d18001b7c201b6800197820195c00187020185c00060c00166800145c00070c00164c00144c00073000154c000f3000115400123c301148001140000940200920001154001d7c001d78001d70001668001b6800195c00145c00185c00164c00154c00144c00114800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 31 29) = true := g_6.2.1
lemma c_112_5e_4e : ckA 8 64 1 4 5 0 4 0 27 0x741164115411052135150511521104213411421174200413741004126420542064105410052035140510521034200420341004104210 (.X 38 0xf40000f38000d04000f4c000f54000d68001550000d0c000d18000614000f5c000f4c000f54000d68001960001260001750001650001550001344001244000d20000f40000d0c000d18000f38000d04000c2c00042c000a240002240008140007140006140004000003000002000001000 0 2 10 (.L 19 0xd68000d0c00196820196000030000126000040000124400042c001344000c2c000f4c001030300f40000f38000a38200a240002240002000 26 13) (.L 5 0xd0c000d040003000001000002000 3 13)) = true := g_6.2.2.1
lemma c_112_5l_4l : ckA 8 64 1 4 5 1 4 1 31 0x6510052075116511521035187411641154106410642154215411351974207520741065203520342074210413751054206420041242100420052135215211 (.X 40 0x224001024000f24000e2400153820165400052800092000050c001a74001e20201e58001d14001814000570001b7020126c001a3000166400176020125c00165400042c00014c00144c001244000224001024000f24000e24000d1c000c1c000b1c00052800092000071800050c00040c0002000001000 0 2 4 (.L 13 0x1d1400050c001a7400040c001a3000042c000c1c000b1c0007180010183010240002240002000 5 29) (.L 16 0xf24001024000d3c200d1c000640200718000c1c001a30001a74001d1400052800142820144c00014c0001000002000 9 15)) = true := g_6.2.2.2.1
lemma c_112_4e_6e : ckA 8 64 1 4 4 0 6 0 20 0x74110413641154110521351105115211042134110411421104120520351405105210342404204210 (.L 41 0x123c00123400122c001224000f30000d30000b20000920000e30000a20000e40000a4000114000134430074c00070400071000040c00010000123c00122c00123400074c001224000e40001140000a40000f30000e30000d30000b20000a2000092000071800070400071000060c00050c00040c0002000001000 15 18) = true := g_6.2.2.2.2.1
lemma c_112_4l_6l : ckA 8 64 1 4 4 1 6 1 29 0x74217511741164215421651164115411352105213511521175200412041374106520742064203428542075106510351864105410352005205210 (.L 54 0xf70000f6c000f68000f0400197020196000176c201754001668201654000100001460001254000200001444001244000220001344000c20000e4c001030300e40000e3400043420040c000e4c000f70000f6c000f68001460001960001754001254001654001444001344001244000e40000f04000e2c000224000e1c000e34000c20000220000a2c200a2000092000061c20060c00050c00040c0002000001000 28 15) = true := g_6.2.2.2.2.2.1
lemma c_112_9e_8e : ckA 8 64 1 4 9 0 8 0 29 0x5100410351052100520742005216410651434207411542064203511641165153411541152110511421104215410341004124210042004137410 (.X 49 0x170400011c000100001b10000448000408000460000158000124001c10001960000a58000a24000614000c2c001c64001c10001b10001968000a3c001b0c001a18001518001960000460001704000a5800015800155000065000034c00114c000448001140000e34000830000f2c000e2c000d2c000c2c000a2400012400081c00011c0003140006140004080003080001000 2 3 3 (.L 16 0x10000011c00150020151800081c000614000830000314000c2c001b0c000e2c001b100012383004480004080003080 0 1) (.L 11 0x170400010000105c20114000150020151800114c00061400034c0003140003080 1 23)) = true := g_6.2.2.2.2.2.2.1
lemma c_112_9l_8l : ckA 8 64 1 4 9 1 8 1 34 0x6411041004207410642154216420652054207519751874204210342034105411341104214211352135110521521105203520351052107411041375200412742154106410 (.X 38 0x2054001f54001284001550000950000a0c00200c001f0c001244000578000e70001d70001b64001a6400096400146400036000080400055c00055800154c00144c00014c00123400054000053000113c00103c000e2c000d2c000c2c000a1c00091c00081c0003180005100003080001000 25 9 13 (.X 9 0x5096410200c001f0c000318000308000a0c000a1c00091c0009640 19 21 10 (.L 5 0x200c001f0c002054001f5400154c0 3 32) (.X 9 0x5135410055800054000053000057800007820010000014c00154c0 11 13 10 (.L 17 0x1f0c000318001f5400211820128400155000124400146400113c001b6400103c00166c300558000540000530000c2c000d2c0 3 31) (.L 19 0x558000530001b58201b64000c2c001464000e2c001550000e70001f54001d70001f0c000274300308000318002118201284001234000d2c0 22 5))) (.L 20 0xa0c00200c001f0c000a1c002054001f5400081c00154c00080400014c000100001e00300578000558000510001b58201b64001a10201a640009640 3 10)) = true := g_6.2.2.2.2.2.2.2.1
lemma c_112_8e_10e : ckA 8 64 1 4 8 0 10 0 27 0x741064240420041074110412421054203410342064115411341105200510351052104211041304213511051105215211541065146410 (.L 63 0x1a2000052000081000081c00006820020000050c00040c00091c00024800060c00093800144800063c000f3800175000103c001754001640301654001854000d54000c54001850001750000d28000c28001444001244000b28001344001850001750000520001a2000022c001364001448000248000810000d54001854001754001654000c5400144400134400124400103c00063c000938000f38000d28000c28000b2800091c00081c00060c00050c00040c0002040002000001000 8 26) = true := g_6.2.2.2.2.2.2.2.2.1
lemma c_112_8l_10l : ckA 8 64 1 4 8 1 10 1 31 0x520741175116511641064113410041064215421541174107428752075180413652035205420742105100412421004205210541035100521352135115211 (.X 32 0x678001e24001d2400097000146c00063400056800146400056000086000095c00085c00025400165400140400133c00033c00123c00113c00103c000e30000d3000092c00062800092800091c00081c0006100005100003000002000001000 0 3 3 (.L 17 0x95c00091c001e2400092800085c00081c00067800062800086000061000056000051000056800136830133c00033c0003000 23 9) (.L 26 0x113c00133c000e44200e30001a4c200568000d30000510000634000610000678001e2400092c000970001d2400162c201654001b7020146c0019742014640002540014040002000001000003000 15 17)) = true := g_6.2.2.2.2.2.2.2.2.2.1
lemma c_112_1e_5l : ckA 8 64 1 4 1 0 5 1 31 0x5210351005203521521164105410341054216421052105157520741065206420742104120420041374203520421054203420751165117411641135195411 (.X 35 0xd38000d30001d78001e24001e70001d60001b58001c34000d14001468001b68000d0c00186400185c00085c00165400142c00132c00122c00112c00091c00101c000f1c000d38000d30000830000b2800091800081800071800041420040000020c2002000001000 12 8 3 (.L 17 0x112c00122c000b2800194420186400104820101c000f28200f1c001d6000091c001d78001e24001e70001c34000d300008300 11 17) (.L 27 0xd38001c34001538201654001e70001b58001e24001b6800091c00146800101c00142c00124030122c00112c000b2800194420186400101c000f28200f1c00185c00091800071800085c0008180008300 14 13)) = true := g_6.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_1l_5e : ckA 8 64 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_5e_9l : ckA 8 64 1 4 5 0 9 1 28 0x3515642074100511341052110521741175190410042004127420352035100520521042110413042134116411541142105420342054106410 (.X 37 0x192400093c00092000182400095400166000165400166c001210001660000e0c001a0c001924001824000d0400044400045c00015c001654000954001440001340001240001140000c4000093c000a1c000e2c000d2c000c2c000a200009200007140006140004080003080001000 0 1 18 (.L 21 0xc40001140001440000c2c000444000650200614000e2c000408000714000e0c000308000a1c001a0c000a20000f6830093c0009200019240000642001000 16 12) (.L 11 0xc40001240001140000c2c001210000444000d2c00045c000d0400015c0001000 16 12)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_5l_9e : ckA 8 64 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_1e_0e : ckA 7 8 1 5 1 0 0 0 31 0x615462165214611451165113621062136116211052135115211061405124620452065200513461045106510362006203610621035200520351005105210 (.X 31 0xc5c000c50000c78001070001d70001064001b64001a6400185400175400165400144800134800101c00100c001044000408001004000c34000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 9 (.X 17 0x1020010107000106400100c00101c000714000814000f20300f34000e34000c5c000c50000c34000c24000a240002282002000 0 3 3 (.L 15 0x1070001064001d70001b6400187420185400166c201654001754000c5c000c34000e340004382004000003000 28 16) (.L 13 0xc5c000c50001754001448001654001348001b58301b64001a4c301a6400106400100c0003000 23 12)) (.L 15 0xc34000c24000f34000b2400083c20081400062c20061400071400101c00100c0010040003000001000002000 13 12)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_1l_0l : ckA 7 8 1 5 1 1 0 1 24 0x462165216511362106214611361106196211051246204520652005136510362006204610361006186210352005205210 (.L 44 0xc2c000a2c000230200200000a4c00010000133c000e0400143c000e1c00070c00080c001750301758000e1c000e04000d20300d2c000c2c000a4c001340000e58001758000e5400125400143c00133c00114820113c00103c000e04000710000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 11 12) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_0e_2e : ckA 7 8 1 5 0 0 2 0 26 0x46114511651106213611061162110521351152110524061405124620652005134610451065103620062036106210351005105210 (.X 25 0xa58000a48000a50000d5c00195c00185c00164c00154c00144c001240001140000d14000d3c000d38000d04000a2c000c2c000a1c00091c00081c00060c00050c00040c0002000001000 3 4 10 (.L 23 0xa58000a4800164c00124000154c00114000195430195c00184430185c000d5c000d1400050c00060c000c18300c2c000a58000a48000a2c000a1c00091c00042420040c0 22 10) (.L 22 0xa58000a50000a48000a1c00164c00144c00124000081c00154c00114000022020020000195430195c00184430185c000100000d5c000d04000d1400050c00040c0 22 10)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_0l_2l : ckA 7 8 1 5 0 1 2 1 23 0x46216521051246116511362106213611621146206520051365103620062046103610061862104520352005285210 (.L 37 0x1454001448001420001654001348000810001158201138000f4c200f38000910001038000d24300d30000b40001454001654001448001348001138001038000f38000d0c000814000b30000d30000330000b2800072800091000081000061c20061000051000020c2002000001000 21 20) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_7 :
    ckA 7 8 1 5 5 0 4 0 24 0x451165110621361506116211052135115211051245206520051345106510062036140610621035200520351005105210 (.X 35 0xb30000b24000e04000b44000b4c000e58001348000e0c000e18000614000b54000b44000b4c000e5800175800154800144800134800113c00103c000e20000e0c000e18000e04000b30000d30000b24000a240008140007140006140004000003000002000001000 0 2 9 (.L 16 0xe58000e0c00175800030000105c20103c00040000113c000d10300d30000b44000b30000b24000a240002282002000 22 14) (.L 5 0xe0c000e040003000001000002000 3 14)) = true ∧
    ckA 7 8 1 5 5 1 4 1 20 0x46216521461965113621062162110512462045206520051346186510362006206210352005205210 (.L 37 0xa24000824000228200200000838000100000e34000c04000f34000c1000040c00050c00133c301348000c10000c04000b14300b24000a24000838000c48001348000c40001140000f34000e34000c10000c04000824000b24000a2400081800071800050c00040c0002000001000 9 10) = true ∧
    ckA 7 8 1 5 4 0 6 0 20 0x5134611451165110621361106116211052135110511521105120620361406106210352405205210 (.L 40 0x133c00133400132c001324000f30000d30000b20000920000e30000a2000123830124000112830114000074000070400071000040c00010000133c00132c001334001324000740001240001140000f30000e30000d30000b20000a2000092000071800070400071000060c00050c00040c0002000001000 15 19) = true ∧
    ckA 7 8 1 5 4 1 6 1 18 0x462165214611651136210621361162110512462045286520051346186510362006206210 (.L 31 0x940000938000904001140000f38000100000d44200d28000b3c200b28000200000c28000808300818000530000940001140000938000f38000d28000c28000b2800090400081c00051800081800071800050c00040c0002000001000 16 9) = true ∧
    ckA 7 8 1 5 1 0 5 1 24 0x61546216521461965113621062162110512462045206520051346104510651036200620361062103520052035105210 (.X 31 0xb30000b20000b44001140001240001648301654000f18000f08000b44000b5c000f54001654000f4c00144c001240001140000f18000f08000b30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 9 (.L 15 0xf18000f08000610000200000710000300000e1c300e30000d0c300d30000b30000b200009200001242001000 6 15) (.L 13 0xb30000b20000e30000a20000738200710000528200510000610000f18000f080002000001000 12 11)) = true ∧
    ckA 7 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 8 1 5 1 0 0 0 37 0x615762146217521652146117511451165113621062136116211052135115211061405130512762046207520452065204610751045106510362006203610621035200520351005105210 (.X 39 0x128c00136800128400135c001390001278002380002280002180001f70001e70001d70001b60001a6000196000175400165400134400121c00133c00120c00125000132c000408001204001134001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 10 (.X 9 0x1020010136800135c00133c00132c000b24000a240002282002000 24 26 4 (.L 21 0x127800121c00120c001e70000714000300001d70000814000400001674201654001020301034000e10300e34001754000f3400135c00133c001368001a600 30 18) (.L 13 0x128c001284001278002380002180001e70002280001f70001b88201b6000197c201960001a600 35 18)) (.L 19 0x134400133c00132c001134000f34000b24001034000c2400084020081400063020061400071400121c00120c0012040003000001000002000 17 19)) = true ∧
    ckA 8 8 1 5 1 1 0 1 31 0x4621752165217611751165113621062146113611061962110512051376204620752045206520761075106510362006204610361006186210352005205210 (.X 45 0x120400115c00127400121c001268001a64001140001138001128000a2400127400126c001750001268001e70001d70001b64001664001a6400184c00174c00155820154c00144c001140001138000f3400120400112c000710001128001030000f30000e30000d30000b24000624000a2400080c00070c00051820050c00040c0002000001000 0 1 3 (.L 22 0x127400121c001d7000070c001e7000080c00187820184c000f20300f3000174c00103000115c001140001138001030000e30000f34000d300002342002000001000 29 18) (.L 11 0x1140001138001030000e30000f3000083c20080c00070c00121c0012040001000 16 17)) = true ∧
    ckA 8 8 1 5 0 0 2 0 31 0x4611751145116511062136110611621105213511521105240614051305127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x1168001158001160001074001e6c001d6c001c6c001a5c00195c00185c00165000155000113c00101400113400104c00112c001048001124001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 4 (.L 15 0x113c00113400112c001124000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 17) (.L 23 0x1168001160001158001124001a5c00185c00165000091c00195c00155000081c001e64301e6c001c54301c6c000220200200001d6c00010000107400100400101400050c0 26 17)) = true ∧
    ckA 8 8 1 5 0 1 2 1 30 0x51246217521652176114611751165113621062136116211051376204620752065207610751065103620062046103610061862104520352005285210 (.L 56 0x1d6c001d64001d5c001d20001b68001958001758000810001c68001858000910001570201548001360201348000f24300f3400144800103400115000114000112c000b28001150001d6c001d64001d5c001c68001b68001958001858001758001548001448001348001140001138000f0c00113000081400112c001034000f34000e34000334000c28000728000b2800091000081000061c20061000051000020c2002000001000 27 29) = true ∧
    ckA 8 8 1 5 5 0 4 0 27 0x751145116511062136150611621105213511521105130512752045206520751045106510062036140610621035200520351005105210 (.X 38 0x103800102c000f0400104c001054000f68001550000f0c000f1800061400105c00104c001054000f68001a60001960001750001650001550001344001244000f20001038000f0c000f1800102c000f04000e30000d30000b24000a240008140007140006140004000003000002000001000 0 2 9 (.L 19 0xf68000f0c001a60000300001960000400001264201244000d10300d30001344000e3000104c00103800102c000b24000a240002282002000 26 15) (.L 5 0xf0c000f040003000001000002000 3 15)) = true ∧
    ckA 8 8 1 5 5 1 4 1 27 0x462175216521761146197511651136210621621105120513762046207520452065207610461875106510362006206210352005205210 (.X 39 0x1010001004000f48001064001054001550000f38000f30000f1c000718000f4800106400105c001054001a60001960001750001650001550001344001244000f38001010000f30000d2c001004000f24000f1c000e28000d28000c28000b2800091800081800071800050c00040c0002000001000 0 1 3 (.L 22 0x106400101000196000040c001a6000050c001368201344000d14300d28001244000e28000f48000f38000f30000e28000c28000d2c000b2800022c2002000001000 25 16) (.L 11 0xf38000f30000e28000c28000d2800053420050c00040c0010100010040001000 14 15)) = true ∧
    ckA 8 8 1 5 4 0 6 0 21 0x361462100620061005200512361106116211062145114611751165110513521035240511052135115211 (.L 41 0x318000608000d1800062c000300000200000d30000c2c000100000e30000a04300a1c00093830091c00081c000f2000123c00113c00103c00124c00114c00144c00054000123c00113c00103c000f20000d30000e30000d18000318000c2c00062c000a1c00091c00081c0006080005100003000002000001000 6 3) = true ∧
    ckA 8 8 1 5 4 1 6 1 25 0x4621752165217611461175116511362106213611621105120513762046207520452865207610461875106510362006206210 (.L 50 0xd5c000d54000d4c000d04001758001548001348000100001858001448000200001160201138000f50200f38000a08300a1c001038000b1c000c40000c2c000c1000040c000c40000d5c000d54000d4c001858001758001548001448001348001138001038000f38000c2c000d04000c24000a20000c18000c10000b1c000a1c00091c00081c00060c00050c00040c0002000001000 23 13) = true ∧
    ckA 8 8 1 5 9 0 8 0 31 0x6211062045103520052035105210051046104511361146110621061105137520452065206511751176150512061075106510761462103610052135115211 (.X 48 0x1a2400095c00092c000974000920000240000f40000474000420000740001140001e4400040c001240000718001278001a24001e50001e44000474000974000670001b60001a6000186400095c00185c00160c300658001530001350301330000c2c000240001240001140000f40000f34000e34000c28000b2800042000092000071400061400040c0002000001000 0 1 10 (.L 12 0x1a2400095c001a6000185c001864001c643006700007180007400002400002000001000 9 26) (.L 17 0xf40000740000f34000718000e34000670001b38201b60001970201864001a60001a2400092c000c2c0015300001542001000 16 15)) = true ∧
    ckA 8 8 1 5 9 1 8 1 36 0x761835200621362105100520462176197520621136117510461052103510751146110512652175217620351136200620361062106511451165204520462005135211052165104510 (.X 37 0x2110001b1000048c001f58002258002168001a80001f48001230001678001278001d44001270000460001b1c001a6400180400015c00071800165400125000095000094c00124000114000043c00073c000e0c000d28000c28000b280009200007140006140004080003080001000 5 7 15 (.L 19 0x1230001f48001278000c28001f58001678000b2800165400172c30015c000054300100001804000460001b1000043c001b1c00073c0007140 12 18) (.X 10 0x1851c101f48001278001250001240001230000c28000d280005343007140 2 3 4 (.L 25 0x1b10000460002110001b1c001804002168000718000100001a80002218202258001500201654001d80301d44001678001140001278001240001250000950000920000e20200e0c0003080 4 27) (.X 2 0x4080003080 26 33 4 (.L 11 0x1f48001278001f580016780016540000543001000018040004600021100021680 18 31) (.L 11 0x1240001250001140000950001d4400094c002074201a8000194c201a640021680 16 18)))) = true ∧
    ckA 8 8 1 5 8 0 10 0 32 0x45204620461076147510052035203510051052106520752436200513351105215211361106110621621165104510451146117511651106103610051262100620 (.L 75 0x126c001240000d48001230000a6c00103c000d2c000c2c000a2400113c000e2c00182420185800084430081400073830071400175800061400025c000218001a08000210000200001a5800175800011000010000030400030000196000195800034c00014c001d0c301d28000a24001f6430157c001e4c301578001c28001d28000d48001a0800030400123000196000025c001c6c000a6c00126c001a5800195800185800175800155000021800034c00014c00124000113c00103c000e2c000d2c000c2c000a240008140007140006140002100001100003000002000001000 27 18) = true ∧
    ckA 8 8 1 5 8 1 10 1 31 0x3621362006204510462105203510521005106510461065217521751176114611651136117510752846206211062105120610761862103610051365207620 (.X 32 0xc54001e2400111c00191c00074000047400047000077000156c001a4c00195c001760000758001758001550000748001348001138001038000f38000934000c08000b08000a0400092000022000041800071800021400040c0002000001000 8 9 3 (.L 25 0x200000c08000100000c54000a04001550001d2820047400035020040c00047000077000074800111c000740001348001138001038001a4c000f38001e68201e24000d3c2009340009200 0 2) (.L 18 0x191c00075800077000071800195c00175800047000041800176000040c001b6030156c00140c301550000c54000c080002200009200 7 25)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_120_5e_4e : ckA 7 8 1 5 5 0 4 0 24 0x451165110621361506116211052135115211051245206520051345106510062036140610621035200520351005105210 (.X 35 0xb30000b24000e04000b44000b4c000e58001348000e0c000e18000614000b54000b44000b4c000e5800175800154800144800134800113c00103c000e20000e0c000e18000e04000b30000d30000b24000a240008140007140006140004000003000002000001000 0 2 9 (.L 16 0xe58000e0c00175800030000105c20103c00040000113c000d10300d30000b44000b30000b24000a240002282002000 22 14) (.L 5 0xe0c000e040003000001000002000 3 14)) = true := g_7.1
lemma c_120_5l_4l : ckA 7 8 1 5 5 1 4 1 20 0x46216521461965113621062162110512462045206520051346186510362006206210352005205210 (.L 37 0xa24000824000228200200000838000100000e34000c04000f34000c1000040c00050c00133c301348000c10000c04000b14300b24000a24000838000c48001348000c40001140000f34000e34000c10000c04000824000b24000a2400081800071800050c00040c0002000001000 9 10) = true := g_7.2.1
lemma c_120_4e_6e : ckA 7 8 1 5 4 0 6 0 20 0x5134611451165110621361106116211052135110511521105120620361406106210352405205210 (.L 40 0x133c00133400132c001324000f30000d30000b20000920000e30000a2000123830124000112830114000074000070400071000040c00010000133c00132c001334001324000740001240001140000f30000e30000d30000b20000a2000092000071800070400071000060c00050c00040c0002000001000 15 19) = true := g_7.2.2.1
lemma c_120_4l_6l : ckA 7 8 1 5 4 1 6 1 18 0x462165214611651136210621361162110512462045286520051346186510362006206210 (.L 31 0x940000938000904001140000f38000100000d44200d28000b3c200b28000200000c28000808300818000530000940001140000938000f38000d28000c28000b2800090400081c00051800081800071800050c00040c0002000001000 16 9) = true := g_7.2.2.2.1
lemma c_120_1e_5l : ckA 7 8 1 5 1 0 5 1 24 0x61546216521461965113621062162110512462045206520051346104510651036200620361062103520052035105210 (.X 31 0xb30000b20000b44001140001240001648301654000f18000f08000b44000b5c000f54001654000f4c00144c001240001140000f18000f08000b30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 9 (.L 15 0xf18000f08000610000200000710000300000e1c300e30000d0c300d30000b30000b200009200001242001000 6 15) (.L 13 0xb30000b20000e30000a20000738200710000528200510000610000f18000f080002000001000 12 11)) = true := g_7.2.2.2.2.1
lemma c_120_1l_5e : ckA 7 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true := g_7.2.2.2.2.2.1
lemma c_121_1e_0e : ckA 8 8 1 5 1 0 0 0 37 0x615762146217521652146117511451165113621062136116211052135115211061405130512762046207520452065204610751045106510362006203610621035200520351005105210 (.X 39 0x128c00136800128400135c001390001278002380002280002180001f70001e70001d70001b60001a6000196000175400165400134400121c00133c00120c00125000132c000408001204001134001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 10 (.X 9 0x1020010136800135c00133c00132c000b24000a240002282002000 24 26 4 (.L 21 0x127800121c00120c001e70000714000300001d70000814000400001674201654001020301034000e10300e34001754000f3400135c00133c001368001a600 30 18) (.L 13 0x128c001284001278002380002180001e70002280001f70001b88201b6000197c201960001a600 35 18)) (.L 19 0x134400133c00132c001134000f34000b24001034000c2400084020081400063020061400071400121c00120c0012040003000001000002000 17 19)) = true := g_7.2.2.2.2.2.2.1
lemma c_121_1l_0l : ckA 8 8 1 5 1 1 0 1 31 0x4621752165217611751165113621062146113611061962110512051376204620752045206520761075106510362006204610361006186210352005205210 (.X 45 0x120400115c00127400121c001268001a64001140001138001128000a2400127400126c001750001268001e70001d70001b64001664001a6400184c00174c00155820154c00144c001140001138000f3400120400112c000710001128001030000f30000e30000d30000b24000624000a2400080c00070c00051820050c00040c0002000001000 0 1 3 (.L 22 0x127400121c001d7000070c001e7000080c00187820184c000f20300f3000174c00103000115c001140001138001030000e30000f34000d300002342002000001000 29 18) (.L 11 0x1140001138001030000e30000f3000083c20080c00070c00121c0012040001000 16 17)) = true := g_7.2.2.2.2.2.2.2.1
lemma c_121_0e_2e : ckA 8 8 1 5 0 0 2 0 31 0x4611751145116511062136110611621105213511521105240614051305127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x1168001158001160001074001e6c001d6c001c6c001a5c00195c00185c00165000155000113c00101400113400104c00112c001048001124001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 4 (.L 15 0x113c00113400112c001124000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 17) (.L 23 0x1168001160001158001124001a5c00185c00165000091c00195c00155000081c001e64301e6c001c54301c6c000220200200001d6c00010000107400100400101400050c0 26 17)) = true := g_7.2.2.2.2.2.2.2.2.1
lemma c_121_0l_2l : ckA 8 8 1 5 0 1 2 1 30 0x51246217521652176114611751165113621062136116211051376204620752065207610751065103620062046103610061862104520352005285210 (.L 56 0x1d6c001d64001d5c001d20001b68001958001758000810001c68001858000910001570201548001360201348000f24300f3400144800103400115000114000112c000b28001150001d6c001d64001d5c001c68001b68001958001858001758001548001448001348001140001138000f0c00113000081400112c001034000f34000e34000334000c28000728000b2800091000081000061c20061000051000020c2002000001000 27 29) = true := g_7.2.2.2.2.2.2.2.2.2.1
lemma c_121_5e_4e : ckA 8 8 1 5 5 0 4 0 27 0x751145116511062136150611621105213511521105130512752045206520751045106510062036140610621035200520351005105210 (.X 38 0x103800102c000f0400104c001054000f68001550000f0c000f1800061400105c00104c001054000f68001a60001960001750001650001550001344001244000f20001038000f0c000f1800102c000f04000e30000d30000b24000a240008140007140006140004000003000002000001000 0 2 9 (.L 19 0xf68000f0c001a60000300001960000400001264201244000d10300d30001344000e3000104c00103800102c000b24000a240002282002000 26 15) (.L 5 0xf0c000f040003000001000002000 3 15)) = true := g_7.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_5l_4l : ckA 8 8 1 5 5 1 4 1 27 0x462175216521761146197511651136210621621105120513762046207520452065207610461875106510362006206210352005205210 (.X 39 0x1010001004000f48001064001054001550000f38000f30000f1c000718000f4800106400105c001054001a60001960001750001650001550001344001244000f38001010000f30000d2c001004000f24000f1c000e28000d28000c28000b2800091800081800071800050c00040c0002000001000 0 1 3 (.L 22 0x106400101000196000040c001a6000050c001368201344000d14300d28001244000e28000f48000f38000f30000e28000c28000d2c000b2800022c2002000001000 25 16) (.L 11 0xf38000f30000e28000c28000d2800053420050c00040c0010100010040001000 14 15)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_4e_6e : ckA 8 8 1 5 4 0 6 0 21 0x361462100620061005200512361106116211062145114611751165110513521035240511052135115211 (.L 41 0x318000608000d1800062c000300000200000d30000c2c000100000e30000a04300a1c00093830091c00081c000f2000123c00113c00103c00124c00114c00144c00054000123c00113c00103c000f20000d30000e30000d18000318000c2c00062c000a1c00091c00081c0006080005100003000002000001000 6 3) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_4l_6l : ckA 8 8 1 5 4 1 6 1 25 0x4621752165217611461175116511362106213611621105120513762046207520452865207610461875106510362006206210 (.L 50 0xd5c000d54000d4c000d04001758001548001348000100001858001448000200001160201138000f50200f38000a08300a1c001038000b1c000c40000c2c000c1000040c000c40000d5c000d54000d4c001858001758001548001448001348001138001038000f38000c2c000d04000c24000a20000c18000c10000b1c000a1c00091c00081c00060c00050c00040c0002000001000 23 13) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_9e_8e : ckA 8 8 1 5 9 0 8 0 31 0x6211062045103520052035105210051046104511361146110621061105137520452065206511751176150512061075106510761462103610052135115211 (.X 48 0x1a2400095c00092c000974000920000240000f40000474000420000740001140001e4400040c001240000718001278001a24001e50001e44000474000974000670001b60001a6000186400095c00185c00160c300658001530001350301330000c2c000240001240001140000f40000f34000e34000c28000b2800042000092000071400061400040c0002000001000 0 1 10 (.L 12 0x1a2400095c001a6000185c001864001c643006700007180007400002400002000001000 9 26) (.L 17 0xf40000740000f34000718000e34000670001b38201b60001970201864001a60001a2400092c000c2c0015300001542001000 16 15)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_9l_8l : ckA 8 8 1 5 9 1 8 1 36 0x761835200621362105100520462176197520621136117510461052103510751146110512652175217620351136200620361062106511451165204520462005135211052165104510 (.X 37 0x2110001b1000048c001f58002258002168001a80001f48001230001678001278001d44001270000460001b1c001a6400180400015c00071800165400125000095000094c00124000114000043c00073c000e0c000d28000c28000b280009200007140006140004080003080001000 5 7 15 (.L 19 0x1230001f48001278000c28001f58001678000b2800165400172c30015c000054300100001804000460001b1000043c001b1c00073c0007140 12 18) (.X 10 0x1851c101f48001278001250001240001230000c28000d280005343007140 2 3 4 (.L 25 0x1b10000460002110001b1c001804002168000718000100001a80002218202258001500201654001d80301d44001678001140001278001240001250000950000920000e20200e0c0003080 4 27) (.X 2 0x4080003080 26 33 4 (.L 11 0x1f48001278001f580016780016540000543001000018040004600021100021680 18 31) (.L 11 0x1240001250001140000950001d4400094c002074201a8000194c201a640021680 16 18)))) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_8e_10e : ckA 8 8 1 5 8 0 10 0 32 0x45204620461076147510052035203510051052106520752436200513351105215211361106110621621165104510451146117511651106103610051262100620 (.L 75 0x126c001240000d48001230000a6c00103c000d2c000c2c000a2400113c000e2c00182420185800084430081400073830071400175800061400025c000218001a08000210000200001a5800175800011000010000030400030000196000195800034c00014c001d0c301d28000a24001f6430157c001e4c301578001c28001d28000d48001a0800030400123000196000025c001c6c000a6c00126c001a5800195800185800175800155000021800034c00014c00124000113c00103c000e2c000d2c000c2c000a240008140007140006140002100001100003000002000001000 27 18) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_8l_10l : ckA 8 8 1 5 8 1 10 1 31 0x3621362006204510462105203510521005106510461065217521751176114611651136117510752846206211062105120610761862103610051365207620 (.X 32 0xc54001e2400111c00191c00074000047400047000077000156c001a4c00195c001760000758001758001550000748001348001138001038000f38000934000c08000b08000a0400092000022000041800071800021400040c0002000001000 8 9 3 (.L 25 0x200000c08000100000c54000a04001550001d2820047400035020040c00047000077000074800111c000740001348001138001038001a4c000f38001e68201e24000d3c2009340009200 0 2) (.L 18 0x191c00075800077000071800195c00175800047000041800176000040c001b6030156c00140c301550000c54000c080002200009200 7 25)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_8 :
    ckA 8 8 1 5 1 0 5 1 30 0x452046193620761106204510621036103520052035105210462036216211062175204621752165216511051275117510061565104610652005137620 (.X 36 0x192000142000082c00081c00091c001a20001d08000968000234000970001b5c00195c001a2000192000142000046000175800154800144800134800024400082c00103c000e3c000e04000d04000c28000b2800091c00081c00041800011800011400040c0002000001000 8 25 10 (.L 14 0xd0400010000011800023400020000041800024400040c001b44201b5c00160c20175800195c0019200 1 13) (.L 20 0xd04000118000e04000234000418000e3c001d0800046000103c001574201548001360201348000c40300c28001448000b2800142000082c0019200 1 13)) = true ∧
    ckA 8 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 8 1 5 5 0 9 1 30 0x761975114511651106213615061162110521351152110513051246207520452065204610751045106510362006203610621035200520351005105210 (.X 35 0x123c00122c00125400125c00175800126400125400117400125c001170001c68001b6800195800185800175800154c00144c00111c00123c00110c00122c001104001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 10 (.L 24 0x117000111c00110c001c68000714000300001b6800081400040000146c20144c001020301034000e10300e3400154c000f3400125400123c00122c000b24000a240002282002000 28 17) (.L 17 0x123c00122c000f34000b24001034000c2400084020081400063020061400071400111c00110c0011040003000001000002000 15 18)) = true ∧
    ckA 8 8 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 136 1 5 1 0 0 0 41 0x36203611451185110621862075114610751062113621061585218520651045103520052035105210051036107521052165114611752045207620462065205211351105138510652146210614621005120620 (.X 36 0x2a0001f9c002640002504001f9000241c00078c00015c001088002168002068001f7800077400074400017000076c001a6400185400175400155800015000155000024c00121400112400103c000e28000d28000c28000b2800092000071800051000010c0002000001000 0 2 3 (.X 6 0x250400015c0001700001500001000002000 1 37 6 (.L 23 0x76c00071800241c000e6c200e28002018202068001f90000d28001a64001f7800183420185400166420155800047830051000175400121400015c001c483001700025040 27 7) (.L 23 0x15c000150001754001550001558001958301a6400206800068030071800074400241c001124001f90000920001f9c002620302640000f9c30103c0010880025883025040 23 1)) (.L 16 0x76c00078c000718000e6c200e28000c8c200c28002018202068000b2800216800282c2002a000138420024c0002000 27 7)) = true ∧
    ckA 9 136 1 5 1 1 0 1 38 0x85218511462175216521861176117511651136210621461136110619621186208520051205138510762046207520452065208610761075106510362006204610361006186210352005205210 (.X 49 0x140400136c00149400141c001490001e90201e74001358001354001348000a48200a24001494001480001b60001490002384002284001f80201f74001a74001e74001c5c001b5c00196820195c00185c001358001354001038001404001330000710001348001134001034000f34000e34000b30200b24000624000a2400080c00070c00051820050c00040c0002000001000 1 20 35 (.L 12 0x1358001354001158201134000f54200f3400103400084020080c00070c00141c0014040 22 19) (.L 26 0x149400141c00229420228400070c00238400080c001c8c201c5c001020301034001b5c00113400136c001644301358001354001134000f54200f34001038000e340002382002000001000014040 37 20)) = true ∧
    ckA 9 136 1 5 0 0 2 0 36 0x851146117511451165110621361106116211052135115211862085200524861006140513851005127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x127800126800127000108c00227c00217c00207c001e6c001d6c001c6c001a6000196000125c00101400125800105400125000104c001244001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 3 (.L 19 0x125c001258001250001244000f5c200f30000d58200d30000b50200b1c00094420091c000e30000a1c00063820060c00042820040c00050c0 23 18) (.L 25 0x1278001270001268001244001e6c001c6c001a6000094420091c001d6c00196000081c00227430227c00206430207c00022020020000217c00010000238430108c00100400101400050c0 30 18)) = true ∧
    ckA 9 136 1 5 0 1 2 1 37 0x8521861105128511462175216521761146117511651136210621361162118620051385107620462085207520652086107610751065103620062046103610061862104520352005285210 (.L 63 0x229000228c002284002220001f90201f78001d8c201d68001b84201b68000810002078001c6800091000198020195800177020175800112430113800185800123800146000154830145400144c000b4c200b2800146000229000228c002284002078001f78001d68001c68001b6800195800185800175800145400144000110c00143400081400144c001238001138000f40200f38000338000c34200c28000728000b2800091000081000061c20061000051000020c2002000001000 36 34) = true ∧
    ckA 9 136 1 5 5 0 4 0 30 0x851175114511651106213615061162110521351152118520051385100512752045206520751045106510062036140610621035200520351005105210 (.X 38 0x1148001140000f0400115400115c000f74001758000f0c000f1800061400116400115400115c000f74001c68001b6800195800185800175800154c00144c000f20001148000f0c000f18001140000f04000e30000d30000b24000a240008140007140006140004000003000002000001000 0 2 9 (.L 22 0xf74000f0c001c74201c68000300001b6800040000146c20144c000d10300d3000154c000e30001154001238301148001140000b40200b24000a240002282002000 29 15) (.L 5 0xf0c000f040003000001000002000 3 15)) = true ∧
    ckA 9 136 1 5 5 1 4 1 34 0x7520452086208520851075107610352052106210362005208611062085117620051285213621062162114619761175116511651046184621752165210513861065204620 (.X 43 0x1444001140001f0c001e0c000338001644001544001344000b54200b24000a4c200a24000308002104002004001f0c001e0c001460000338000374001c74200870001b0820086c001664001a6400185c001644001544001444001344000148001140000f34000e34000c24000b24000a2400081c0006100005100003080001000 0 1 15 (.L 7 0x1e0c001f0c00217820210400127c2001480001000 3 30) (.L 21 0x1e0c000338002178202104000e34002004000f34001a80201a6400063c30061000166400051000164400101430114000144400146000185c00005c3001000 3 30)) = true ∧
    ckA 9 136 1 5 4 0 6 0 22 0x8511051346117511451165110621361106116211052135110511521105120620361406106210352405205210 (.L 43 0x143c00143400142c001424000f30000d30000b20000920000e30000a2000133830134000112830114000124000154830075400070400071000040c00010000143c00142c001434000754001424001340001240001140000f30000e30000d30000b20000a2000092000071800070400071000060c00050c00040c0002000001000 15 20) = true ∧
    ckA 9 136 1 5 4 1 6 1 32 0x85218611851146217521652176114611751165113621062136116211862005120513851076204620852075204528652086107610461875106510362006206210 (.L 57 0x107c001078001074001004001b7c201b68001978201958001774201758000100001c68001858000200001570201548001360201348000c08300c20001448000d20000f50001134300f44000f3800043820040c000f5000107c001078001074001c68001b68001958001858001758001548001448001348000f44001004000f2c000c24000f1c000f38000d20000c20000a2c200a2000092000061c20060c00050c00040c0002000001000 31 16) = true ∧
    ckA 9 136 1 5 9 0 8 0 34 0x8511761546117511451165110621361106116211052135115211852005138510051275204520652076144610751045106510062036100610621035200520351005105210 (.X 56 0x135c00135000134800118400110c00110400136c001364001120001118001b60001960000814000614001a60000714001f68301f70001d70000c1c300c24000a2400136c00135c001364001184002078002070001f70001e70001d70001b60001a6000196000175400165400112000135000110c001118001348000d2c001104001038000f38000d24000c24000b24000a240008140007140006140004000003000002000001000 0 2 9 (.L 22 0x118400110c001e84201e70000300001d70000400001674201654000f10300f3800175400103800135c001440301350001348000b48200b24000a240002282002000 33 17) (.L 5 0x110c0011040003000001000002000 3 17)) = true ∧
    ckA 9 136 1 5 9 1 8 1 41 0x36204511461185118618062186206511751175103621621136118521852045100520352035105210051065104610752105218619752045207620462065205211351105138510652146213610621005120620 (.X 38 0x2a0002784002684002504001d8c00241c00231c000788000160002180001f4c001d78001d7000074000016c000768001364000e3000175400185400175800155800015000155000134800111400102400013c000e28000d28000c28000b2800092000071800051000020c0002000001000 10 14 22 (.L 34 0x74000231c000718001024001d8c001f18201f4c000920001d700013640027203027840026703026840016642015580021800015500025803025040001500001600001000018540015500002000017540017580002a0000d5c300d28000ba0300b28000e280 16 7) (.X 4 0x30e28100768000e68200e280 4 5 15 (.L 20 0x16000015000010000185400155000020000155800020c00195830136400120c301348001f4c00067c30071800231c001d8c001d780004783005100 24 1) (.X 4 0x16c00116c2011140005100 0 2 3 (.L 18 0x231c000718001d8c001f18201f4c001d700013640026703026840016642015580021800015500025803025040001500001000002000 7 35) (.L 13 0x788000718000c88200c28001f18201f4c000b2800134800282c2002a000034820020c0002000 34 7)))) = true ∧
    ckA 9 136 1 5 8 0 10 0 34 0x4610451175113610651146117614751035105210352045200610851105200510621005120620362046203511052152116510451006210611361162110513851065207524 (.L 74 0x32c00031c000318000308000b28000710000610001a08200968000c28000510000920002030302074001c14301d70001920201960001f7400126000147c301440001240001540001544001540001440001240001e4400103c00134000217830098400092000113c00136000126000096c000984001e3800032c002074001f7400031c000318001544001e44000e44001d70001764000968001b6800176000136000196000126000165c30015800154000144000134000124000113c00103c000d38300134000c28000b280009200007100006100005100003080001000 11 3) = true ∧
    ckA 9 136 1 5 8 1 10 1 36 0x852186118511462175216521761146117511651136210621361162118620852886180513851005127620462065204610751045106510362006203610061062100520351005105210 (.X 32 0x126000108c001088001084002078001f78001d68001c68001b6800195800185800175800125400101c00125000100c00124c001014001244001004000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 20 18 8 (.L 26 0x108c00108800108400101c001f8c201f78001d88201d68001b84201b68000710002078001c68000810001980201958001770201758000e20300e34001858000f3400126000153c3012540012500 35 16) (.L 18 0x101c00101400100c001004000710000510000300000100000610000200000c18300c24000a08300a24000b2400112c3012440012500 7 16)) = true ∧
    ckA 9 136 1 5 1 0 5 1 36 0x852035100621621136210520521035204621861185107511452046194610752045100615651176118521762005138620362006203610621005128511652046206521752165107510 (.X 38 0x73c001e1c000728000768001068201140000718002134002334002274001e7400218000207c001e1c000728001d70001b0c000768000d6400181820184400171400115800015400055000014c000d4800114000073c000538000d30000b20000a200009200007180005100003080001000 4 5 15 (.L 20 0x728001e1c000a20001e7400092000227400152430015400138830014c000100001900300d64002334000d3000148c200550000e302005380005100 10 7) (.L 27 0xd6400233400213400006420010000148c20055000218000014c00171400207c00224c202274001c5c201d70001b7c301b0c001e74000308001e1c000f0830073c000728000a20000b2000042c3005100 25 13)) = true ∧
    ckA 9 136 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_121_1e_5l : ckA 8 8 1 5 1 0 5 1 30 0x452046193620761106204510621036103520052035105210462036216211062175204621752165216511051275117510061565104610652005137620 (.X 36 0x192000142000082c00081c00091c001a20001d08000968000234000970001b5c00195c001a2000192000142000046000175800154800144800134800024400082c00103c000e3c000e04000d04000c28000b2800091c00081c00041800011800011400040c0002000001000 8 25 10 (.L 14 0xd0400010000011800023400020000041800024400040c001b44201b5c00160c20175800195c0019200 1 13) (.L 20 0xd04000118000e04000234000418000e3c001d0800046000103c001574201548001360201348000c40300c28001448000b2800142000082c0019200 1 13)) = true := g_8.1
lemma c_121_1l_5e : ckA 8 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true := g_8.2.1
lemma c_121_5e_9l : ckA 8 8 1 5 5 0 9 1 30 0x761975114511651106213615061162110521351152110513051246207520452065204610751045106510362006203610621035200520351005105210 (.X 35 0x123c00122c00125400125c00175800126400125400117400125c001170001c68001b6800195800185800175800154c00144c00111c00123c00110c00122c001104001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 10 (.L 24 0x117000111c00110c001c68000714000300001b6800081400040000146c20144c001020301034000e10300e3400154c000f3400125400123c00122c000b24000a240002282002000 28 17) (.L 17 0x123c00122c000f34000b24001034000c2400084020081400063020061400071400111c00110c0011040003000001000002000 15 18)) = true := g_8.2.2.1
lemma c_121_5l_9e : ckA 8 8 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true := g_8.2.2.2.1
lemma c_122_1e_0e : ckA 9 136 1 5 1 0 0 0 41 0x36203611451185110621862075114610751062113621061585218520651045103520052035105210051036107521052165114611752045207620462065205211351105138510652146210614621005120620 (.X 36 0x2a0001f9c002640002504001f9000241c00078c00015c001088002168002068001f7800077400074400017000076c001a6400185400175400155800015000155000024c00121400112400103c000e28000d28000c28000b2800092000071800051000010c0002000001000 0 2 3 (.X 6 0x250400015c0001700001500001000002000 1 37 6 (.L 23 0x76c00071800241c000e6c200e28002018202068001f90000d28001a64001f7800183420185400166420155800047830051000175400121400015c001c483001700025040 27 7) (.L 23 0x15c000150001754001550001558001958301a6400206800068030071800074400241c001124001f90000920001f9c002620302640000f9c30103c0010880025883025040 23 1)) (.L 16 0x76c00078c000718000e6c200e28000c8c200c28002018202068000b2800216800282c2002a000138420024c0002000 27 7)) = true := g_8.2.2.2.2.1
lemma c_122_1l_0l : ckA 9 136 1 5 1 1 0 1 38 0x85218511462175216521861176117511651136210621461136110619621186208520051205138510762046207520452065208610761075106510362006204610361006186210352005205210 (.X 49 0x140400136c00149400141c001490001e90201e74001358001354001348000a48200a24001494001480001b60001490002384002284001f80201f74001a74001e74001c5c001b5c00196820195c00185c001358001354001038001404001330000710001348001134001034000f34000e34000b30200b24000624000a2400080c00070c00051820050c00040c0002000001000 1 20 35 (.L 12 0x1358001354001158201134000f54200f3400103400084020080c00070c00141c0014040 22 19) (.L 26 0x149400141c00229420228400070c00238400080c001c8c201c5c001020301034001b5c00113400136c001644301358001354001134000f54200f34001038000e340002382002000001000014040 37 20)) = true := g_8.2.2.2.2.2.1
lemma c_122_0e_2e : ckA 9 136 1 5 0 0 2 0 36 0x851146117511451165110621361106116211052135115211862085200524861006140513851005127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x127800126800127000108c00227c00217c00207c001e6c001d6c001c6c001a6000196000125c00101400125800105400125000104c001244001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 3 (.L 19 0x125c001258001250001244000f5c200f30000d58200d30000b50200b1c00094420091c000e30000a1c00063820060c00042820040c00050c0 23 18) (.L 25 0x1278001270001268001244001e6c001c6c001a6000094420091c001d6c00196000081c00227430227c00206430207c00022020020000217c00010000238430108c00100400101400050c0 30 18)) = true := g_8.2.2.2.2.2.2.1
lemma c_122_0l_2l : ckA 9 136 1 5 0 1 2 1 37 0x8521861105128511462175216521761146117511651136210621361162118620051385107620462085207520652086107610751065103620062046103610061862104520352005285210 (.L 63 0x229000228c002284002220001f90201f78001d8c201d68001b84201b68000810002078001c6800091000198020195800177020175800112430113800185800123800146000154830145400144c000b4c200b2800146000229000228c002284002078001f78001d68001c68001b6800195800185800175800145400144000110c00143400081400144c001238001138000f40200f38000338000c34200c28000728000b2800091000081000061c20061000051000020c2002000001000 36 34) = true := g_8.2.2.2.2.2.2.2.1
lemma c_122_5e_4e : ckA 9 136 1 5 5 0 4 0 30 0x851175114511651106213615061162110521351152118520051385100512752045206520751045106510062036140610621035200520351005105210 (.X 38 0x1148001140000f0400115400115c000f74001758000f0c000f1800061400116400115400115c000f74001c68001b6800195800185800175800154c00144c000f20001148000f0c000f18001140000f04000e30000d30000b24000a240008140007140006140004000003000002000001000 0 2 9 (.L 22 0xf74000f0c001c74201c68000300001b6800040000146c20144c000d10300d3000154c000e30001154001238301148001140000b40200b24000a240002282002000 29 15) (.L 5 0xf0c000f040003000001000002000 3 15)) = true := g_8.2.2.2.2.2.2.2.2.1
lemma c_122_5l_4l : ckA 9 136 1 5 5 1 4 1 34 0x7520452086208520851075107610352052106210362005208611062085117620051285213621062162114619761175116511651046184621752165210513861065204620 (.X 43 0x1444001140001f0c001e0c000338001644001544001344000b54200b24000a4c200a24000308002104002004001f0c001e0c001460000338000374001c74200870001b0820086c001664001a6400185c001644001544001444001344000148001140000f34000e34000c24000b24000a2400081c0006100005100003080001000 0 1 15 (.L 7 0x1e0c001f0c00217820210400127c2001480001000 3 30) (.L 21 0x1e0c000338002178202104000e34002004000f34001a80201a6400063c30061000166400051000164400101430114000144400146000185c00005c3001000 3 30)) = true := g_8.2.2.2.2.2.2.2.2.2.1
lemma c_122_4e_6e : ckA 9 136 1 5 4 0 6 0 22 0x8511051346117511451165110621361106116211052135110511521105120620361406106210352405205210 (.L 43 0x143c00143400142c001424000f30000d30000b20000920000e30000a2000133830134000112830114000124000154830075400070400071000040c00010000143c00142c001434000754001424001340001240001140000f30000e30000d30000b20000a2000092000071800070400071000060c00050c00040c0002000001000 15 20) = true := g_8.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_4l_6l : ckA 9 136 1 5 4 1 6 1 32 0x85218611851146217521652176114611751165113621062136116211862005120513851076204620852075204528652086107610461875106510362006206210 (.L 57 0x107c001078001074001004001b7c201b68001978201958001774201758000100001c68001858000200001570201548001360201348000c08300c20001448000d20000f50001134300f44000f3800043820040c000f5000107c001078001074001c68001b68001958001858001758001548001448001348000f44001004000f2c000c24000f1c000f38000d20000c20000a2c200a2000092000061c20060c00050c00040c0002000001000 31 16) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_9e_8e : ckA 9 136 1 5 9 0 8 0 34 0x8511761546117511451165110621361106116211052135115211852005138510051275204520652076144610751045106510062036100610621035200520351005105210 (.X 56 0x135c00135000134800118400110c00110400136c001364001120001118001b60001960000814000614001a60000714001f68301f70001d70000c1c300c24000a2400136c00135c001364001184002078002070001f70001e70001d70001b60001a6000196000175400165400112000135000110c001118001348000d2c001104001038000f38000d24000c24000b24000a240008140007140006140004000003000002000001000 0 2 9 (.L 22 0x118400110c001e84201e70000300001d70000400001674201654000f10300f3800175400103800135c001440301350001348000b48200b24000a240002282002000 33 17) (.L 5 0x110c0011040003000001000002000 3 17)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_9l_8l : ckA 9 136 1 5 9 1 8 1 41 0x36204511461185118618062186206511751175103621621136118521852045100520352035105210051065104610752105218619752045207620462065205211351105138510652146213610621005120620 (.X 38 0x2a0002784002684002504001d8c00241c00231c000788000160002180001f4c001d78001d7000074000016c000768001364000e3000175400185400175800155800015000155000134800111400102400013c000e28000d28000c28000b2800092000071800051000020c0002000001000 10 14 22 (.L 34 0x74000231c000718001024001d8c001f18201f4c000920001d700013640027203027840026703026840016642015580021800015500025803025040001500001600001000018540015500002000017540017580002a0000d5c300d28000ba0300b28000e280 16 7) (.X 4 0x30e28100768000e68200e280 4 5 15 (.L 20 0x16000015000010000185400155000020000155800020c00195830136400120c301348001f4c00067c30071800231c001d8c001d780004783005100 24 1) (.X 4 0x16c00116c2011140005100 0 2 3 (.L 18 0x231c000718001d8c001f18201f4c001d700013640026703026840016642015580021800015500025803025040001500001000002000 7 35) (.L 13 0x788000718000c88200c28001f18201f4c000b2800134800282c2002a000034820020c0002000 34 7)))) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_8e_10e : ckA 9 136 1 5 8 0 10 0 34 0x4610451175113610651146117614751035105210352045200610851105200510621005120620362046203511052152116510451006210611361162110513851065207524 (.L 74 0x32c00031c000318000308000b28000710000610001a08200968000c28000510000920002030302074001c14301d70001920201960001f7400126000147c301440001240001540001544001540001440001240001e4400103c00134000217830098400092000113c00136000126000096c000984001e3800032c002074001f7400031c000318001544001e44000e44001d70001764000968001b6800176000136000196000126000165c30015800154000144000134000124000113c00103c000d38300134000c28000b280009200007100006100005100003080001000 11 3) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_8l_10l : ckA 9 136 1 5 8 1 10 1 36 0x852186118511462175216521761146117511651136210621361162118620852886180513851005127620462065204610751045106510362006203610061062100520351005105210 (.X 32 0x126000108c001088001084002078001f78001d68001c68001b6800195800185800175800125400101c00125000100c00124c001014001244001004000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 20 18 8 (.L 26 0x108c00108800108400101c001f8c201f78001d88201d68001b84201b68000710002078001c68000810001980201958001770201758000e20300e34001858000f3400126000153c3012540012500 35 16) (.L 18 0x101c00101400100c001004000710000510000300000100000610000200000c18300c24000a08300a24000b2400112c3012440012500 7 16)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_1e_5l : ckA 9 136 1 5 1 0 5 1 36 0x852035100621621136210520521035204621861185107511452046194610752045100615651176118521762005138620362006203610621005128511652046206521752165107510 (.X 38 0x73c001e1c000728000768001068201140000718002134002334002274001e7400218000207c001e1c000728001d70001b0c000768000d6400181820184400171400115800015400055000014c000d4800114000073c000538000d30000b20000a200009200007180005100003080001000 4 5 15 (.L 20 0x728001e1c000a20001e7400092000227400152430015400138830014c000100001900300d64002334000d3000148c200550000e302005380005100 10 7) (.L 27 0xd6400233400213400006420010000148c20055000218000014c00171400207c00224c202274001c5c201d70001b7c301b0c001e74000308001e1c000f0830073c000728000a20000b2000042c3005100 25 13)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_1l_5e : ckA 9 136 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_9 :
    ckA 9 136 1 5 5 0 9 1 33 0x861985117511451165110621361506116211052135115211852005138510051246207520452065204610751045106510362006203610621035200520351005105210 (.X 35 0x135000134800135c00136400196000136c00135c00118000136400117c001e70001d70001b60001a6000196000175400165400111c00135000110c001348001104001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 10 (.L 27 0x117c00111c00110c001e7c201e70000714000300001d70000814000400001674201654001020301034000e10300e34001754000f3400135c00143c301350001348000b48200b24000a240002282002000 31 17) (.L 19 0x1350001348000f50200f34000b48200b24001034000c2400084020081400063020061400071400111c00110c0011040003000001000002000 20 19)) = true ∧
    ckA 9 136 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true ∧
    ckA 6 1 2 4 1 0 0 0 22 0x531043105251531543153211431542143210530043005240422042004231530543014301420542053204320 (.X 23 0x75400075000074c000944000938001240001140000e40000f34000e3400093000092c0009280009200007140007080006040005040002040004000003000002000001000 0 1 15 (.L 14 0x714000708000504000204000604000c1820093000092c00092000042c3004000003203003000001000 5 7) (.X 2 0x81001001000 1 6 6 (.L 5 0x7140007080005040002040006040 5 7) (.X 7 0x94400093800092c0009200009300006303006040 0 4 7 (.L 12 0x944000938001140000e400012400015482007540007140007080005000002000004000 17 9) (.L 17 0x754000750000708001254301240000f50300f34000200000e40000e3400030000093800080c20092000092c00042c3004000 21 7)))) = true ∧
    ckA 6 1 2 4 1 1 0 1 14 0x5305421042204301430432053211529153053201528542054300423 (.L 36 0x800020200100808020108100800000100000804000800000920000a24200b28000d2c000534300510000204000404000b28000100000d2c000b30000200000d2c000730000b30000b2800092000080800051000021000071800020400040400050c00040c0002000001000 0 8) = true ∧
    ckA 6 1 2 4 0 0 2 0 21 0x52404204321143154205430043105215320153004230531432014201521542115315321042205300434 (.X 21 0x840001030000f30001408001308000214001214001244000204001028000f28000e28000d28000c2c000a2400081c00060c00050c00040c0002000001000 0 1 16 (.L 9 0x1028000f28001030000f30000c2c00012c2002040002000001000 10 16) (.L 20 0x1028000e28000d28000a2400084000113830124400063430060c00042430040c00081c00121400050c00131c2013080002140002040080041001000 10 16)) = true ∧
    ckA 6 1 2 4 0 1 2 1 15 0x53115315431542153210422053004231530152854301438542053204320 (.L 35 0x93000092c000920000c28000b28000620300604000d28000404000e3420073800071000070800040400020400040000020000010000073800093000092c000d28000c28000b280009200006140007100007080006040005040004040002040003000002000001000 12 9) = true ∧
    ckA 7 1 2 4 1 0 0 0 27 0x53104310525643164211531543153211431542143210530043005240423042204206530643064201530543053201430142054204320 (.X 28 0xc68000b5c000c64000c60000b5800175000164400154c00144c00114c001240001140000c24000b3c000c20000b38000b34000c1c000b280009140008140007040006100005100001100003000002000001000 1 7 18 (.L 12 0xb3c000b38000b2800063c3006100003383003000002283002000001100001000007040 15 11) (.X 6 0xc68000c64000c24000c20000c1c0007040 4 6 6 (.L 6 0xc24000c200009140008140005100006100 9 12) (.X 6 0xb5c000b58000b38000b3c00063c3006100 0 3 7 (.L 13 0xb5c000b5800175000164400144c00114c00154c001a54200c68000c200008140005000003000 23 11) (.L 13 0xc68000c6400156830154c00126430124000114c001140001644000b58000b380003383003000 26 12)))) = true ∧
    ckA 7 1 2 4 1 1 0 1 24 0x432014306420643004300531653065215431643115305430152853205421642115315321152904220530042354206520 (.X 40 0x131000043800040c000440000420000250000940000920000248000244000200000100001508001758001504000250000c50000f18000718000918000d2c001310000248000244000c44000940000440000f38000438000d28000c28000128000b2800092000042000071400061400040c0002000001000 10 13 6 (.L 6 0x250000244000c50000c44000c28000d280 20 2) (.L 15 0x250000248000c50000748300718001730000f18001758000f3800135820131000043800040c000d0c300d280 20 2)) = true ∧
    ckA 7 1 2 4 0 0 2 0 26 0x5310431052164211531152153211431542143210530043405240423042204206530643065206420153054305320142054204320 (.X 27 0xc64000c60000c5c000b5800164400154c00144c00114c001240001140000c24000b3c000c20000b38000c1c000b34000c18000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 11 0xc24000c20000c1c000c1800091000081000070400060400040c00010c00050c0 9 12) (.L 22 0xc64000c5c000c60000c1800156430154c00145c30144c00126030124000060400114c001140000100001644000200000b58000a08200b28000b3c00053c30050c0 25 12)) = true ∧
    ckA 7 1 2 4 0 1 2 1 22 0x531643165216421153154315421532104220530042365306430652015301528642054301438542053204320 (.L 58 0xd50000d4c000d48000d3000144000133c00123c000730300704001038000f38000404001138000a10001544200b54000b28000a10000b24000910000b20000808000b14000508000504000404000204000400000200000100000b54000d50000d4c000d4800144000133c00123c001138001038000f38000b28000d30000b24000b20000718000b14000a100009100008080005080007040006040005040004040002040003000002000001000 20 13) = true ∧
    ckA 7 1 2 4 9 0 8 0 28 0x1521143114300431432014201531042005200530543064300521153015205320042305315321432165256421542104220430542065246420 (.X 44 0x141000041800040c001210001310000e48300e30000d4c300d30000b0000182c000230000b40000b3c000b28001b3c301b24001a2000195c00182c001708000204001758001528300954001410001310001210001140000b40000718000418000b3c000e30000d30000230000b2800091400081400071400061400040c0002000001000 0 2 18 (.L 14 0x41800040c00061400190c30195c000814001744001a2000114000186820182c000b40000b000002000 6 4) (.L 8 0x40c00141000190c30195c0016503017580017080002000 3 4)) = true ∧
    ckA 7 1 2 4 9 1 8 1 27 0x53104316529643164211531543153211431542143210530043065280423042204206530643064201530543053201430142054204320 (.X 28 0xc68000b5c000c64000b60000b5800175000164400154c00144c00114c001240001140000c24000b3c000c20000b38000c34000c1c000b280009140008140007040006100005100001100003000002000001000 1 7 18 (.L 12 0xb3c000b38000b2800063c3006100003383003000002283002000001100001000007040 15 11) (.X 6 0xc68000c64000c24000c20000c1c0007040 4 6 6 (.L 6 0xc24000c200009140008140005100006100 9 12) (.X 6 0xb5c000b58000b38000b3c00063c3006100 0 3 6 (.L 13 0xb5c000b5800175000164400144c00114c00154c001a54200c68000c200008140005000003000 23 11) (.L 13 0xc68000c6400156830154c00126430124000114c001140001644000b58000b380003383003000 26 12)))) = true ∧
    ckA 7 1 2 4 8 0 10 0 15 0x652415201530542004200430543064340530432053201420143004220520 (.L 44 0x40800881010081000040802031010831010080c02050c11050c10052000051000080800050c00040c000308000a0c200a04000100000124000d00300d1000050c000224300508000b10000118000e2c000520000b20000d10000510000c18300c10000b10000810000a0400012400081c00011800050c0005080004080003080001000 2 4) = true ∧
    ckA 7 1 2 4 8 1 10 1 26 0x5316431652164211531543154215321053064380430652805200423042204206530642015301520543053201430142054204320 (.X 27 0xc64000b60000b5c000b5800185000174c00164c001548001448001348000c24000b44000c40000b3c000c38000b34000c20000b280009140008040007100006100005100001100003000002000001000 1 8 18 (.L 15 0xb44000b34000b3c000b2800074430071000063430061000033c3003000002283002000001100001000008040 17 11) (.L 19 0xb60000b5c000b58000b4400185000174c00164c000744300710001448001348000510001548000914001954200c64000c24000c200008040 24 11)) = true ∧
    ckA 7 1 2 4 1 0 9 1 27 0x53104316529052564316421153154315321143154214321053004300423042204206530643064201530543053201430142054204320 (.X 28 0xc68000b58000c64000b60000c5c000b5400164c00154000144800134800104800113c00103c000c24000b38000c20000b34000c1c000b280009140008140007040006100005100001100003000002000001000 1 7 19 (.L 12 0xb38000b34000b280006383006100003343003000002283002000001100001000007040 14 11) (.X 6 0xc68000c64000c24000c20000c1c0007040 4 6 6 (.L 6 0xc24000c200009140008140005100006100 9 12) (.X 6 0xb58000b54000b34000b380006383006100 0 3 6 (.L 13 0xb58000b5400164c001540001348001048001448001a50200c68000c200008140005000003000 22 11) (.L 13 0xc68000c6400146830144800116430113c00104800103c001540000b54000b340003343003000 26 12)))) = true ∧
    ckA 7 1 2 4 1 1 9 0 4 0x5321152954216525 (.L 3 0x10c0003080001000 3 1) = true ∧
    ckA 8 65 2 4 1 0 0 0 32 0x5317431043105257421643164211531543153211431542143217530053074300430052404237420042204206530643064201530543053201430142054204320 (.X 28 0xd7c000b78000d74000d70000b6c001a5c00195000185800175800145800154c00144c000d48000b44000d40000b3c000b38000d30000b280009140008140007040006100005100001100003000002000001000 1 7 19 (.L 12 0xb44000b3c000b2800064430061000033c3003000002283002000001100001000007040 17 11) (.X 7 0xd7c000d74000d48000d40000d300007302007040 4 6 6 (.L 8 0xd48000d400009482009140008402008140005100006100 18 13) (.X 6 0xb78000b6c000b3c000b440006443006100 0 3 7 (.L 16 0xb78000b6c001a78201a5c00196c201950001758001458001858001f60200d7c000d400008402008140005000003000 30 11) (.L 14 0xd7c000d7400187c30185800157430154c00145800144c001950001b64300b6c000b3c00033c3003000 31 13)))) = true ∧
    ckA 8 65 2 4 1 1 0 1 31 0x7531053174317521742165316431652164211531152954315421532105307430042204307520042374206430652064201530152854305420532014304320 (.X 50 0xe78000e70000e40000e34000b74000b3c000e6c000e68000b30000b2800176c20174800166820164800083020080c00072820070c001344001244000408000308000e78000b74000e70000e6c001550000e6800194c00184c001748001648001544001444001344001244000e40000b3c000e34000b30000614000b2800091000080c00070c0006080005080004080003080001000 17 21 7 (.L 14 0xe40000e34000640300608000134300100000408000400000910000f24300b3c000b740015743015440 16 14) (.L 8 0xe78000e7000197820194c00187020184c0013440015440 30 14)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_122_5e_9l : ckA 9 136 1 5 5 0 9 1 33 0x861985117511451165110621361506116211052135115211852005138510051246207520452065204610751045106510362006203610621035200520351005105210 (.X 35 0x135000134800135c00136400196000136c00135c00118000136400117c001e70001d70001b60001a6000196000175400165400111c00135000110c001348001104001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 10 (.L 27 0x117c00111c00110c001e7c201e70000714000300001d70000814000400001674201654001020301034000e10300e34001754000f3400135c00143c301350001348000b48200b24000a240002282002000 31 17) (.L 19 0x1350001348000f50200f34000b48200b24001034000c2400084020081400063020061400071400111c00110c0011040003000001000002000 20 19)) = true := g_9.1
lemma c_122_5l_9e : ckA 9 136 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true := g_9.2.1
lemma c_200_1e_0e : ckA 6 1 2 4 1 0 0 0 22 0x531043105251531543153211431542143210530043005240422042004231530543014301420542053204320 (.X 23 0x75400075000074c000944000938001240001140000e40000f34000e3400093000092c0009280009200007140007080006040005040002040004000003000002000001000 0 1 15 (.L 14 0x714000708000504000204000604000c1820093000092c00092000042c3004000003203003000001000 5 7) (.X 2 0x81001001000 1 6 6 (.L 5 0x7140007080005040002040006040 5 7) (.X 7 0x94400093800092c0009200009300006303006040 0 4 7 (.L 12 0x944000938001140000e400012400015482007540007140007080005000002000004000 17 9) (.L 17 0x754000750000708001254301240000f50300f34000200000e40000e3400030000093800080c20092000092c00042c3004000 21 7)))) = true := g_9.2.2.1
lemma c_200_1l_0l : ckA 6 1 2 4 1 1 0 1 14 0x5305421042204301430432053211529153053201528542054300423 (.L 36 0x800020200100808020108100800000100000804000800000920000a24200b28000d2c000534300510000204000404000b28000100000d2c000b30000200000d2c000730000b30000b2800092000080800051000021000071800020400040400050c00040c0002000001000 0 8) = true := g_9.2.2.2.1
lemma c_200_0e_2e : ckA 6 1 2 4 0 0 2 0 21 0x52404204321143154205430043105215320153004230531432014201521542115315321042205300434 (.X 21 0x840001030000f30001408001308000214001214001244000204001028000f28000e28000d28000c2c000a2400081c00060c00050c00040c0002000001000 0 1 16 (.L 9 0x1028000f28001030000f30000c2c00012c2002040002000001000 10 16) (.L 20 0x1028000e28000d28000a2400084000113830124400063430060c00042430040c00081c00121400050c00131c2013080002140002040080041001000 10 16)) = true := g_9.2.2.2.2.1
lemma c_200_0l_2l : ckA 6 1 2 4 0 1 2 1 15 0x53115315431542153210422053004231530152854301438542053204320 (.L 35 0x93000092c000920000c28000b28000620300604000d28000404000e3420073800071000070800040400020400040000020000010000073800093000092c000d28000c28000b280009200006140007100007080006040005040004040002040003000002000001000 12 9) = true := g_9.2.2.2.2.2.1
lemma c_201_1e_0e : ckA 7 1 2 4 1 0 0 0 27 0x53104310525643164211531543153211431542143210530043005240423042204206530643064201530543053201430142054204320 (.X 28 0xc68000b5c000c64000c60000b5800175000164400154c00144c00114c001240001140000c24000b3c000c20000b38000b34000c1c000b280009140008140007040006100005100001100003000002000001000 1 7 18 (.L 12 0xb3c000b38000b2800063c3006100003383003000002283002000001100001000007040 15 11) (.X 6 0xc68000c64000c24000c20000c1c0007040 4 6 6 (.L 6 0xc24000c200009140008140005100006100 9 12) (.X 6 0xb5c000b58000b38000b3c00063c3006100 0 3 7 (.L 13 0xb5c000b5800175000164400144c00114c00154c001a54200c68000c200008140005000003000 23 11) (.L 13 0xc68000c6400156830154c00126430124000114c001140001644000b58000b380003383003000 26 12)))) = true := g_9.2.2.2.2.2.2.1
lemma c_201_1l_0l : ckA 7 1 2 4 1 1 0 1 24 0x432014306420643004300531653065215431643115305430152853205421642115315321152904220530042354206520 (.X 40 0x131000043800040c000440000420000250000940000920000248000244000200000100001508001758001504000250000c50000f18000718000918000d2c001310000248000244000c44000940000440000f38000438000d28000c28000128000b2800092000042000071400061400040c0002000001000 10 13 6 (.L 6 0x250000244000c50000c44000c28000d280 20 2) (.L 15 0x250000248000c50000748300718001730000f18001758000f3800135820131000043800040c000d0c300d280 20 2)) = true := g_9.2.2.2.2.2.2.2.1
lemma c_201_0e_2e : ckA 7 1 2 4 0 0 2 0 26 0x5310431052164211531152153211431542143210530043405240423042204206530643065206420153054305320142054204320 (.X 27 0xc64000c60000c5c000b5800164400154c00144c00114c001240001140000c24000b3c000c20000b38000c1c000b34000c18000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 11 0xc24000c20000c1c000c1800091000081000070400060400040c00010c00050c0 9 12) (.L 22 0xc64000c5c000c60000c1800156430154c00145c30144c00126030124000060400114c001140000100001644000200000b58000a08200b28000b3c00053c30050c0 25 12)) = true := g_9.2.2.2.2.2.2.2.2.1
lemma c_201_0l_2l : ckA 7 1 2 4 0 1 2 1 22 0x531643165216421153154315421532104220530042365306430652015301528642054301438542053204320 (.L 58 0xd50000d4c000d48000d3000144000133c00123c000730300704001038000f38000404001138000a10001544200b54000b28000a10000b24000910000b20000808000b14000508000504000404000204000400000200000100000b54000d50000d4c000d4800144000133c00123c001138001038000f38000b28000d30000b24000b20000718000b14000a100009100008080005080007040006040005040004040002040003000002000001000 20 13) = true := g_9.2.2.2.2.2.2.2.2.2.1
lemma c_201_9e_8e : ckA 7 1 2 4 9 0 8 0 28 0x1521143114300431432014201531042005200530543064300521153015205320042305315321432165256421542104220430542065246420 (.X 44 0x141000041800040c001210001310000e48300e30000d4c300d30000b0000182c000230000b40000b3c000b28001b3c301b24001a2000195c00182c001708000204001758001528300954001410001310001210001140000b40000718000418000b3c000e30000d30000230000b2800091400081400071400061400040c0002000001000 0 2 18 (.L 14 0x41800040c00061400190c30195c000814001744001a2000114000186820182c000b40000b000002000 6 4) (.L 8 0x40c00141000190c30195c0016503017580017080002000 3 4)) = true := g_9.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_9l_8l : ckA 7 1 2 4 9 1 8 1 27 0x53104316529643164211531543153211431542143210530043065280423042204206530643064201530543053201430142054204320 (.X 28 0xc68000b5c000c64000b60000b5800175000164400154c00144c00114c001240001140000c24000b3c000c20000b38000c34000c1c000b280009140008140007040006100005100001100003000002000001000 1 7 18 (.L 12 0xb3c000b38000b2800063c3006100003383003000002283002000001100001000007040 15 11) (.X 6 0xc68000c64000c24000c20000c1c0007040 4 6 6 (.L 6 0xc24000c200009140008140005100006100 9 12) (.X 6 0xb5c000b58000b38000b3c00063c3006100 0 3 6 (.L 13 0xb5c000b5800175000164400144c00114c00154c001a54200c68000c200008140005000003000 23 11) (.L 13 0xc68000c6400156830154c00126430124000114c001140001644000b58000b380003383003000 26 12)))) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_8e_10e : ckA 7 1 2 4 8 0 10 0 15 0x652415201530542004200430543064340530432053201420143004220520 (.L 44 0x40800881010081000040802031010831010080c02050c11050c10052000051000080800050c00040c000308000a0c200a04000100000124000d00300d1000050c000224300508000b10000118000e2c000520000b20000d10000510000c18300c10000b10000810000a0400012400081c00011800050c0005080004080003080001000 2 4) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_8l_10l : ckA 7 1 2 4 8 1 10 1 26 0x5316431652164211531543154215321053064380430652805200423042204206530642015301520543053201430142054204320 (.X 27 0xc64000b60000b5c000b5800185000174c00164c001548001448001348000c24000b44000c40000b3c000c38000b34000c20000b280009140008040007100006100005100001100003000002000001000 1 8 18 (.L 15 0xb44000b34000b3c000b2800074430071000063430061000033c3003000002283002000001100001000008040 17 11) (.L 19 0xb60000b5c000b58000b4400185000174c00164c000744300710001448001348000510001548000914001954200c64000c24000c200008040 24 11)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_1e_9l : ckA 7 1 2 4 1 0 9 1 27 0x53104316529052564316421153154315321143154214321053004300423042204206530643064201530543053201430142054204320 (.X 28 0xc68000b58000c64000b60000c5c000b5400164c00154000144800134800104800113c00103c000c24000b38000c20000b34000c1c000b280009140008140007040006100005100001100003000002000001000 1 7 19 (.L 12 0xb38000b34000b280006383006100003343003000002283002000001100001000007040 14 11) (.X 6 0xc68000c64000c24000c20000c1c0007040 4 6 6 (.L 6 0xc24000c200009140008140005100006100 9 12) (.X 6 0xb58000b54000b34000b380006383006100 0 3 6 (.L 13 0xb58000b5400164c001540001348001048001448001a50200c68000c200008140005000003000 22 11) (.L 13 0xc68000c6400146830144800116430113c00104800103c001540000b54000b340003343003000 26 12)))) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_1l_9e : ckA 7 1 2 4 1 1 9 0 4 0x5321152954216525 (.L 3 0x10c0003080001000 3 1) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_202_1e_0e : ckA 8 65 2 4 1 0 0 0 32 0x5317431043105257421643164211531543153211431542143217530053074300430052404237420042204206530643064201530543053201430142054204320 (.X 28 0xd7c000b78000d74000d70000b6c001a5c00195000185800175800145800154c00144c000d48000b44000d40000b3c000b38000d30000b280009140008140007040006100005100001100003000002000001000 1 7 19 (.L 12 0xb44000b3c000b2800064430061000033c3003000002283002000001100001000007040 17 11) (.X 7 0xd7c000d74000d48000d40000d300007302007040 4 6 6 (.L 8 0xd48000d400009482009140008402008140005100006100 18 13) (.X 6 0xb78000b6c000b3c000b440006443006100 0 3 7 (.L 16 0xb78000b6c001a78201a5c00196c201950001758001458001858001f60200d7c000d400008402008140005000003000 30 11) (.L 14 0xd7c000d7400187c30185800157430154c00145800144c001950001b64300b6c000b3c00033c3003000 31 13)))) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_202_1l_0l : ckA 8 65 2 4 1 1 0 1 31 0x7531053174317521742165316431652164211531152954315421532105307430042204307520042374206430652064201530152854305420532014304320 (.X 50 0xe78000e70000e40000e34000b74000b3c000e6c000e68000b30000b2800176c20174800166820164800083020080c00072820070c001344001244000408000308000e78000b74000e70000e6c001550000e6800194c00184c001748001648001544001444001344001244000e40000b3c000e34000b30000614000b2800091000080c00070c0006080005080004080003080001000 17 21 7 (.L 14 0xe40000e34000640300608000134300100000408000400000910000f24300b3c000b740015743015440 16 14) (.L 8 0xe78000e7000197820194c00187020184c0013440015440 30 14)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_10 :
    ckA 8 65 2 4 0 0 2 0 31 0x531043105217421642115311521532114315421432175300530743004347520052404237420042204206530643065206420153054305320142054204320 (.X 27 0xd78000d74000d70000b6c001a5400195c00185c00155c001650001550000d4c000b48000d44000b40000d3c000b38000d30000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 15 0xd4c000d44000d3c000d3000094c20091000084420081000073c20070400063020060400040c00010c00050c0 19 13) (.L 24 0xd78000d70000d74000d3000197830195c00187030185c00167430165000063020060400155c001550000100001a54000200001b68300b6c000a08200b28000b4800054830050c0 30 13)) = true ∧
    ckA 8 65 2 4 0 1 2 1 29 0x14384320642065307520753015317421543064300530652153201528153074315421642153216431543104227521053174200423743054206520 (.L 61 0x748000718000754000734000e48301038001118200c44000b54200c2c000934200920001050000c28000a20001950000a5800176430170c00055820031400030800180c00031000195000130820144c000060200100001a10201a04001b50001004001050001068000c2800106c001c6c00103c001004001a0400105000195000180c00170c000a5800075400144c000748000c44001038000f38000734000c2c000a200009200007180003140003100003080001000 18 7) = true ∧
    ckA 8 65 2 4 9 0 8 0 31 0x1531742115210530153014304320142004205420642065245321652564217420053174300431052104236430543005200422043053201520542114314321 (.X 45 0x1d1800065800061400066c00061c000d28000c28001a6c30046800031c30040c000200000f28000e28000b28000454001e38301e48001d18001c2c30127000066c00046800155000114000196000156000185c00065800154c00144c001208001108001008000f28000e28000d28000c28000b2800092000061c00061400040c0002000001000 0 1 6 (.L 13 0x61400065800191430196000175830185c001560001550000f50300f28000c280001303001000 5 6) (.L 16 0xf28000d2800143c201550000934200920001560001820001960000564200614001d180010742010080002000001000 10 15)) = true ∧
    ckA 8 65 2 4 9 1 8 1 32 0x74300430752905307421743115305320153104220420742014301420432064305430653004311431053143216431532154315420642054216421752804237530 (.X 29 0x103c001f04001e58001d58001c58001b58001668000f6000196000066000085c001654000150001344000644001244001038000f38000134000c2800012c000810000a1000091c00081c00061400040c0001080001000 3 4 19 (.L 23 0x1c58001e5800165400197030196000137830134400125430124400066000064400061400141430015000012c00013400172c30085c000c34300c28000810000a1000040c0 22 28) (.X 6 0x1e58001c58001668001b5800036c20040c0 15 16 18 (.L 9 0x1c58001e58001970301960001378301344000f60000f4400103c0 22 28) (.X 4 0x3903c101f0400107c20103c0 5 6 19 (.L 17 0x1668001c5800096820091c00197030196000081c000f6000085c000f38000b5c20012c0000383001000001500005502006140 26 22) (.L 9 0x1c58001e580019703019600013783013440006600006440006140 22 28)))) = true ∧
    ckA 8 65 2 4 8 0 10 0 29 0x4200520152005305320153004311531742164205420652414300521543064341431432164215421532115210531432014200422043004237420 (.L 60 0x10000011800013c00160400130020134800151830085400073c30081c000c58300b30000548000824000b24000510000a24001c10201c0c001428300350000308001c0c00036400176430185c00100830054000051000125c001b0c001c0c001a6c30186800036400184800054800134800183800053800123800185c00125c00160400085400035000134400124400054000013c000e34000b30000824000b24000a2400081c0001180005100003080001000 0 1) = true ∧
    ckA 8 65 2 4 8 1 10 1 31 0x531743175217421643165216421153154315421532175300530743804307528052004237420042204206530642015301520543014301420542053204320 (.X 28 0xd78000b74000b70000b6c001a58001954001854001750001650001550000d4c000b48000d44000b40000d3c000b38000d30000b280009140008080007040006040005040002040004000003000002000001000 1 2 12 (.L 25 0xb74000b70000b6c000b48001a74201a5800197020195400186c201854000748300704001650001550000504001750000914001e5c200d78001324300d4c000d300008302008080002040 29 11) (.X 12 0x108100b74000b6c000b40000b28000b48000b380007483007040006383006040002040 0 4 7 (.L 16 0xb74000b6c001a74201a5800186c201854001650001550001750001e5c200d78000d300008302008080002000004000 29 11) (.L 17 0xd78000d30001778301750000830200808001550000200001854000300001b60300b6c000a0c200b28000b400004403004000 30 13))) = true ∧
    ckA 8 65 2 4 1 0 9 1 32 0x65306430743005250530752974315430153053200420742014301420432075300431153104230531643153215431642154206420742104220430542114314321 (.X 28 0x187c001878001d34000d70001b10001a10000464001858001758000758000454000d50001344000744001244000d40000d3c000228000e28000d30000b24000a2400022000071800041400040c0002000001000 6 7 19 (.X 7 0x1d34000d40000d3c000d30000d500006502007180 0 1 7 (.L 21 0x1b1000041400046400176c301758000814200220000b64200b24001858000228000a2400187c000e2800107c300d40000c38200d30000d3c00013c3001000 4 27) (.L 19 0xd40001d34001f4020187c001e74201878001858001758001b5c201b10000414000464000814200220000b64200b240002000009000001000 16 13)) (.L 12 0x1b1000040c00045400176c30175800130c3013440012543012440007580007440007180 4 27)) = true ∧
    ckA 8 65 2 4 1 1 9 0 4 0x5321152954216525 (.L 3 0x10c0003080001000 3 1) = true ∧
    ckA 7 1 2 5 1 0 0 0 29 0x5200530462045204630153165200625153006304621632016300631652153214521463165310523053163211631152053206530453005220624 (.X 30 0x1a44001c04000e0400016c001160000464001a5800195800180c00173400162400032400072c00095400045000014c000e4800074800114000093c000e30000d30000128000b280009200007180004140004080003080001000 6 7 7 (.L 7 0x128000e04000b28000e4800072c0007480007180 10 1) (.X 6 0x162400032400092000093c00063c3007180 9 22 10 (.L 14 0x14c00016c001c0400104c30114000146c300450000570300414001a44000464001a580019580016240 19 1) (.L 18 0x14c00016c000e0400104c30114000146c300450000e30001160000408000d3000180c00030800173400032400085c2009200016240 19 1))) = true ∧
    ckA 7 1 2 5 1 1 0 1 22 0x631653165214631163146211629632106300522053065300523652046301630462016286320453015305320 (.L 43 0x200000228000100000928000b04200c2c000954000c3400115430113800063430060c00123800070c001250000c34000c2c00072800022800095400113c000c50001250000c4c00104c001238001138001038000f38000c34000c2c00061000092800072800022800092000052000070c00060c00050c00040c0002000001000 0 2) = true ∧
    ckA 7 1 2 5 0 0 2 0 26 0x6310531062165211631462116216321153145215321063005340624052205206530052365204630163046206320452015205320 (.X 25 0x86400086000085c000b5800145800105800154800144800134800113c00103c000b38000b34000b30000b2800082400062400081c00041c00021c00060c00050c00040c0002000001000 3 4 13 (.L 22 0x86400086000156430154800116030113c00144800103c001458001058000b58000b3800053830050c00060c00062400086400086000082400081c00041c00040c0 25 8) (.L 24 0x86400085c00086000081c00156430154800135c30134800116030113c00021c00144800103c000200001458001058000100000b58000a04200b28000b3800053830050c00040c0 25 8)) = true ∧
    ckA 7 1 2 5 0 1 2 1 17 0x45304621653065200631052365210522162846206320163165316321463153201538 (.L 30 0xa24000424000f28000408000f0c000308000314000c14200c2c000d2c000e2c000d1c001038000718000140001038000d1c000f0c000f28000e2c000d2c000c2c000424000a240008180007180003140004080003080001000 9 10) = true ∧
    ckA 7 1 2 5 5 0 4 0 28 0x1621153115304625053115206321163105206530453053210621063016300620162046246320052306314521652105220530532065204520 (.X 37 0x172000122000080400081c00141c30155000083c00041400040c001b3c301b54001a40001908001560001720001220000804000258001550001310000c10000e1000024400124400101800083c000d38300d24000b30300b24000a2400081c00041400061400040c0002000001000 0 2 13 (.L 7 0x40c00131000190c30190800164c3002580002000 3 4) (.L 15 0x41400040c00061400190c301908001018000244001a400012440017682017200012200008040001000002000 5 4)) = true ∧
    ckA 7 1 2 5 5 1 4 1 20 0x6316531462965214631163163210630052205306530052346286520463016306320453015305320 (.L 37 0x200000224000100000824000a04200b2800084c000b30000e4c300e3400043030040c000f3400050c000f48000b30000b2800052400022400084c000b48000f48000b40001140000f34000e34000b30000b2800082400052400022400081800071800050c00040c0002000001000 0 2) = true ∧
    ckA 7 1 2 5 4 0 6 0 25 0x621153016301620632046241521153153214521063105210630062005230531652105220530462116311621632153204534 (.L 44 0xa34000a24000a38001828001234301240001124301140000438300408000360300308000f40000508000f2000081400081c000c1c000b1c00071800182800171830015c00163030165000152c30155000144c001240000f40001140000f20000a38000a34000c1c000b1c00081c000a240008140007180005080004080003080001000 13 10) = true ∧
    ckA 7 1 2 5 4 1 6 1 17 0x6316531652146311631462163210522063045386530052346286520463016306320 (.L 30 0x93c000938000d3c000b38000920000d28000b28000120300100000c2800020000021800103020054000093c000d3c000938000b38000d28000c28000b2800092000021c00051800021800071800050c00040c0002000001000 15 9) = true ∧
    ckA 7 1 2 5 1 0 5 1 22 0x631062565314629652146311631632106300522053065300523652046301630462063204530153045205320 (.X 31 0x928000920000954000f54300f3800103800104c000c34000c2c000954000950000c4c00104c000c44001244001038000f38000c34000c2c0009280007280003280009200005200001200007100006100005100003000002000001000 0 1 12 (.L 14 0xc34000c2c00063430061000022c3002000007100003000007280003280009280009200001200001000 13 12) (.L 13 0x928000920000728000520000710000510000610000d18200c34000c2c00022c3002000001000 10 9)) = true ∧
    ckA 7 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_202_0e_2e : ckA 8 65 2 4 0 0 2 0 31 0x531043105217421642115311521532114315421432175300530743004347520052404237420042204206530643065206420153054305320142054204320 (.X 27 0xd78000d74000d70000b6c001a5400195c00185c00155c001650001550000d4c000b48000d44000b40000d3c000b38000d30000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 15 0xd4c000d44000d3c000d3000094c20091000084420081000073c20070400063020060400040c00010c00050c0 19 13) (.L 24 0xd78000d70000d74000d3000197830195c00187030185c00167430165000063020060400155c001550000100001a54000200001b68300b6c000a08200b28000b4800054830050c0 30 13)) = true := g_10.1
lemma c_202_0l_2l : ckA 8 65 2 4 0 1 2 1 29 0x14384320642065307520753015317421543064300530652153201528153074315421642153216431543104227521053174200423743054206520 (.L 61 0x748000718000754000734000e48301038001118200c44000b54200c2c000934200920001050000c28000a20001950000a5800176430170c00055820031400030800180c00031000195000130820144c000060200100001a10201a04001b50001004001050001068000c2800106c001c6c00103c001004001a0400105000195000180c00170c000a5800075400144c000748000c44001038000f38000734000c2c000a200009200007180003140003100003080001000 18 7) = true := g_10.2.1
lemma c_202_9e_8e : ckA 8 65 2 4 9 0 8 0 31 0x1531742115210530153014304320142004205420642065245321652564217420053174300431052104236430543005200422043053201520542114314321 (.X 45 0x1d1800065800061400066c00061c000d28000c28001a6c30046800031c30040c000200000f28000e28000b28000454001e38301e48001d18001c2c30127000066c00046800155000114000196000156000185c00065800154c00144c001208001108001008000f28000e28000d28000c28000b2800092000061c00061400040c0002000001000 0 1 6 (.L 13 0x61400065800191430196000175830185c001560001550000f50300f28000c280001303001000 5 6) (.L 16 0xf28000d2800143c201550000934200920001560001820001960000564200614001d180010742010080002000001000 10 15)) = true := g_10.2.2.1
lemma c_202_9l_8l : ckA 8 65 2 4 9 1 8 1 32 0x74300430752905307421743115305320153104220420742014301420432064305430653004311431053143216431532154315420642054216421752804237530 (.X 29 0x103c001f04001e58001d58001c58001b58001668000f6000196000066000085c001654000150001344000644001244001038000f38000134000c2800012c000810000a1000091c00081c00061400040c0001080001000 3 4 19 (.L 23 0x1c58001e5800165400197030196000137830134400125430124400066000064400061400141430015000012c00013400172c30085c000c34300c28000810000a1000040c0 22 28) (.X 6 0x1e58001c58001668001b5800036c20040c0 15 16 18 (.L 9 0x1c58001e58001970301960001378301344000f60000f4400103c0 22 28) (.X 4 0x3903c101f0400107c20103c0 5 6 19 (.L 17 0x1668001c5800096820091c00197030196000081c000f6000085c000f38000b5c20012c0000383001000001500005502006140 26 22) (.L 9 0x1c58001e580019703019600013783013440006600006440006140 22 28)))) = true := g_10.2.2.2.1
lemma c_202_8e_10e : ckA 8 65 2 4 8 0 10 0 29 0x4200520152005305320153004311531742164205420652414300521543064341431432164215421532115210531432014200422043004237420 (.L 60 0x10000011800013c00160400130020134800151830085400073c30081c000c58300b30000548000824000b24000510000a24001c10201c0c001428300350000308001c0c00036400176430185c00100830054000051000125c001b0c001c0c001a6c30186800036400184800054800134800183800053800123800185c00125c00160400085400035000134400124400054000013c000e34000b30000824000b24000a2400081c0001180005100003080001000 0 1) = true := g_10.2.2.2.2.1
lemma c_202_8l_10l : ckA 8 65 2 4 8 1 10 1 31 0x531743175217421643165216421153154315421532175300530743804307528052004237420042204206530642015301520543014301420542053204320 (.X 28 0xd78000b74000b70000b6c001a58001954001854001750001650001550000d4c000b48000d44000b40000d3c000b38000d30000b280009140008080007040006040005040002040004000003000002000001000 1 2 12 (.L 25 0xb74000b70000b6c000b48001a74201a5800197020195400186c201854000748300704001650001550000504001750000914001e5c200d78001324300d4c000d300008302008080002040 29 11) (.X 12 0x108100b74000b6c000b40000b28000b48000b380007483007040006383006040002040 0 4 7 (.L 16 0xb74000b6c001a74201a5800186c201854001650001550001750001e5c200d78000d300008302008080002000004000 29 11) (.L 17 0xd78000d30001778301750000830200808001550000200001854000300001b60300b6c000a0c200b28000b400004403004000 30 13))) = true := g_10.2.2.2.2.2.1
lemma c_202_1e_9l : ckA 8 65 2 4 1 0 9 1 32 0x65306430743005250530752974315430153053200420742014301420432075300431153104230531643153215431642154206420742104220430542114314321 (.X 28 0x187c001878001d34000d70001b10001a10000464001858001758000758000454000d50001344000744001244000d40000d3c000228000e28000d30000b24000a2400022000071800041400040c0002000001000 6 7 19 (.X 7 0x1d34000d40000d3c000d30000d500006502007180 0 1 7 (.L 21 0x1b1000041400046400176c301758000814200220000b64200b24001858000228000a2400187c000e2800107c300d40000c38200d30000d3c00013c3001000 4 27) (.L 19 0xd40001d34001f4020187c001e74201878001858001758001b5c201b10000414000464000814200220000b64200b240002000009000001000 16 13)) (.L 12 0x1b1000040c00045400176c30175800130c3013440012543012440007580007440007180 4 27)) = true := g_10.2.2.2.2.2.2.1
lemma c_202_1l_9e : ckA 8 65 2 4 1 1 9 0 4 0x5321152954216525 (.L 3 0x10c0003080001000 3 1) = true := g_10.2.2.2.2.2.2.2.1
lemma c_210_1e_0e : ckA 7 1 2 5 1 0 0 0 29 0x5200530462045204630153165200625153006304621632016300631652153214521463165310523053163211631152053206530453005220624 (.X 30 0x1a44001c04000e0400016c001160000464001a5800195800180c00173400162400032400072c00095400045000014c000e4800074800114000093c000e30000d30000128000b280009200007180004140004080003080001000 6 7 7 (.L 7 0x128000e04000b28000e4800072c0007480007180 10 1) (.X 6 0x162400032400092000093c00063c3007180 9 22 10 (.L 14 0x14c00016c001c0400104c30114000146c300450000570300414001a44000464001a580019580016240 19 1) (.L 18 0x14c00016c000e0400104c30114000146c300450000e30001160000408000d3000180c00030800173400032400085c2009200016240 19 1))) = true := g_10.2.2.2.2.2.2.2.2.1
lemma c_210_1l_0l : ckA 7 1 2 5 1 1 0 1 22 0x631653165214631163146211629632106300522053065300523652046301630462016286320453015305320 (.L 43 0x200000228000100000928000b04200c2c000954000c3400115430113800063430060c00123800070c001250000c34000c2c00072800022800095400113c000c50001250000c4c00104c001238001138001038000f38000c34000c2c00061000092800072800022800092000052000070c00060c00050c00040c0002000001000 0 2) = true := g_10.2.2.2.2.2.2.2.2.2.1
lemma c_210_0e_2e : ckA 7 1 2 5 0 0 2 0 26 0x6310531062165211631462116216321153145215321063005340624052205206530052365204630163046206320452015205320 (.X 25 0x86400086000085c000b5800145800105800154800144800134800113c00103c000b38000b34000b30000b2800082400062400081c00041c00021c00060c00050c00040c0002000001000 3 4 13 (.L 22 0x86400086000156430154800116030113c00144800103c001458001058000b58000b3800053830050c00060c00062400086400086000082400081c00041c00040c0 25 8) (.L 24 0x86400085c00086000081c00156430154800135c30134800116030113c00021c00144800103c000200001458001058000100000b58000a04200b28000b3800053830050c00040c0 25 8)) = true := g_10.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_0l_2l : ckA 7 1 2 5 0 1 2 1 17 0x45304621653065200631052365210522162846206320163165316321463153201538 (.L 30 0xa24000424000f28000408000f0c000308000314000c14200c2c000d2c000e2c000d1c001038000718000140001038000d1c000f0c000f28000e2c000d2c000c2c000424000a240008180007180003140004080003080001000 9 10) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_5e_4e : ckA 7 1 2 5 5 0 4 0 28 0x1621153115304625053115206321163105206530453053210621063016300620162046246320052306314521652105220530532065204520 (.X 37 0x172000122000080400081c00141c30155000083c00041400040c001b3c301b54001a40001908001560001720001220000804000258001550001310000c10000e1000024400124400101800083c000d38300d24000b30300b24000a2400081c00041400061400040c0002000001000 0 2 13 (.L 7 0x40c00131000190c30190800164c3002580002000 3 4) (.L 15 0x41400040c00061400190c301908001018000244001a400012440017682017200012200008040001000002000 5 4)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_5l_4l : ckA 7 1 2 5 5 1 4 1 20 0x6316531462965214631163163210630052205306530052346286520463016306320453015305320 (.L 37 0x200000224000100000824000a04200b2800084c000b30000e4c300e3400043030040c000f3400050c000f48000b30000b2800052400022400084c000b48000f48000b40001140000f34000e34000b30000b2800082400052400022400081800071800050c00040c0002000001000 0 2) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_4e_6e : ckA 7 1 2 5 4 0 6 0 25 0x621153016301620632046241521153153214521063105210630062005230531652105220530462116311621632153204534 (.L 44 0xa34000a24000a38001828001234301240001124301140000438300408000360300308000f40000508000f2000081400081c000c1c000b1c00071800182800171830015c00163030165000152c30155000144c001240000f40001140000f20000a38000a34000c1c000b1c00081c000a240008140007180005080004080003080001000 13 10) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_4l_6l : ckA 7 1 2 5 4 1 6 1 17 0x6316531652146311631462163210522063045386530052346286520463016306320 (.L 30 0x93c000938000d3c000b38000920000d28000b28000120300100000c2800020000021800103020054000093c000d3c000938000b38000d28000c28000b2800092000021c00051800021800071800050c00040c0002000001000 15 9) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_1e_5l : ckA 7 1 2 5 1 0 5 1 22 0x631062565314629652146311631632106300522053065300523652046301630462063204530153045205320 (.X 31 0x928000920000954000f54300f3800103800104c000c34000c2c000954000950000c4c00104c000c44001244001038000f38000c34000c2c0009280007280003280009200005200001200007100006100005100003000002000001000 0 1 12 (.L 14 0xc34000c2c00063430061000022c3002000007100003000007280003280009280009200001200001000 13 12) (.L 13 0x928000920000728000520000710000510000610000d18200c34000c2c00022c3002000001000 10 9)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_1l_5e : ckA 7 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_11 :
    ckA 8 1 2 5 1 0 0 0 34 0x1530063005200530752175316531052206240531752075301520652145211531532146314621163163214630163046206320062565307630052306314530532065204520 (.X 37 0x308001474000284002068001f68001e68001d6800144c001a7000055c00106c001c6c001a6400031c000c1c00056000170400012800055800075800025400143c001344001244001034000f34000e34000c24000b24000a240005200005180007180005100003000002000001000 0 2 13 (.L 20 0x55800051800055c000758000718001704000c1c000128000c24000a24000b2400202c202068001e68001f6800217830028400157c3002540002000 22 5) (.X 9 0xc00810056000055800051800051000055c0017040001000002000 13 14 7 (.L 22 0x1d68001e68002068001474002178300284000b80300b2400144c000308000c2400134400031c000c1c001244000758001848200560000558000510000e10300e340 26 29) (.L 18 0x558000518000758000718000c1c000c24000b2400202c202068001a70001d68001c6c00147400106c00143c001034000f34000e340 22 5))) = true ∧
    ckA 8 1 2 5 1 1 0 1 29 0x6317531653176217521652146311631462116296321063005220530052376307530653076207520652046301630462016286320453015305320 (.X 45 0x104400103c000e7000106c00106000185c000e34000e30000e24000920000e7000106c00106400154c001060001668001b6800195c00145c00185c001648001548001448001348000e34001044000e3000070800103c000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 0 1 6 (.L 21 0x106c001044001b6800064430060c00166800070c00164800072c001548000d2c001c54200e70000e34000e30000d2c000c2c00070800022c0002000001000 27 16) (.L 12 0xe34000e30000d2c000c2c00072c00070c00060c00111820104400103c00013c3001000 13 14)) = true ∧
    ckA 8 1 2 5 0 0 2 0 31 0x631053106217521652116314621162163211531452153210630053406240523052205207630753065307620752065204630163046206320452015205320 (.X 32 0xf78000f74000f70000e6c001868001b6800146800195800185800175800154c00144c000f30000e48000f2c000e44000f24000e40000f20000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 6 (.L 13 0xf30000f2c000f24000f20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 15) (.L 25 0xf78000f70000f74000f2000197830195800177030175800157430154c00081c00185800144c00021c001868001468000200001b68000100000e6c000d04200e34000e4800054830050c0 30 15)) = true ∧
    ckA 8 1 2 5 0 1 2 1 27 0x63175316531762175216521463116314621632105220630052376307530653076207520652046301630462016286320453015385320 (.L 54 0x106400105c00105800103c00196000175400165400063c30060c00146000125400070c00144400124400072c001344000d2c001a4c200e68000e34000e24000920000e6800106400105c001058001460001960001754001254001654001444001344001244000e3400103c000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 25 16) = true ∧
    ckA 8 1 2 5 5 0 4 0 31 0x531062175216521063116314625162163211531452153210530062005230522052075306530752065200630163046241620632045301530452015205320 (.X 42 0x103400102c000f38001078001074000f70001774301758000f48000f44000644300614001068001078001074000f70001c6c00146c00196830195800185800175800154c00144c000f24001034000f48000f4400102c000f38000d30000430000b280002280008243008140007140006140004000003000002000001000 0 2 12 (.L 18 0xf70000f48001c6c00034830030000146c00040000144c00043000154c000d30001e5420107800103400102c000b280002280002000 28 15) (.L 7 0xf48000f380003483003000001383001000002000 18 15)) = true ∧
    ckA 8 1 2 5 5 1 4 1 27 0x63175316531762146297521652146311631632106300522053005237630753065307620462875206520463016306320453015305320 (.X 39 0xf40000f38000d68000f64000f54001550000d30000d2c000d1c000718000d68000f64000f5c000f54001360001960001750001650001550001344001244000d30000f40000d2c000508000f38000d24000d1c000c28000528000b2800022800091800081800071800050c00040c0002000001000 0 1 6 (.L 21 0xf64000f4000196000044030040c00136000050c001344000528001244000c28001a48200d68000d30000d2c000c28000b280005080002280002000001000 25 15) (.L 12 0xd30000d2c000c28000b2800052800050c00040c001010200f40000f380001383001000 12 13)) = true ∧
    ckA 8 1 2 5 4 0 6 0 26 0x6310531062105230521752165211631462116216321153145211521532105300522062006301630462416206320453415305320 (.L 47 0x166400165c00166000165400126430123c00105c30103c000e60300e2c000c54300c2c00113c000d2c00114c000d4c00144c00095000092800092000042030040c00012830010000166400166000165c00095000165400114c00144c000d4c00123c00113c00103c000e2c000d2c000c2c00091c00092800092000061c30060c00050c00040c0002000001000 25 22) = true ∧
    ckA 8 1 2 5 4 1 6 1 24 0x63175316531762175216521463116314621632105220630052376307530453865307620462875206520463016306320 (.L 49 0xd58000d50000d4c000d30001654001448001348000130300100001154000f48000200001138000f3800021c001038000a1c001740200b5c000b28000b1000040c000b5c000d58000d50000d4c001154001654001448000f48001348001138001038000f38000b28000d30000b24000220000b18000b10000a1c00021c00091c00081c00060c00050c00040c0002000001000 22 13) = true ∧
    ckA 8 1 2 5 9 0 8 0 33 0x63105310621762575216521163146211621632115314521532106300523053006200522052075306530762475206520163046201620632045301530452015205320 (.X 56 0x127c001234001228000f70000f44000f38001280001278000f4c000f40001a80301a5c00187830185c00084c30081400064030061400195c00071400196c00156c00072400022400128000127c001278001d70001d6c00196c001c6c00156c001a5c00195c00185c001650001550000f4c001234000f44000f40000b28000f38000d30000430000b24000724000a240002240008140007140006140004000003000002000001000 0 2 13 (.L 18 0xf70000f44001c6c00034430030000156c000400001550000430001650000d30001f5820127c001234001228000a240002240002000 28 15) (.L 7 0xf44000f380003443003000001383001000002000 17 15)) = true ∧
    ckA 8 1 2 5 9 1 8 1 34 0x631053176297531653175216521463116314621632115314521532106300530762805230522052076307530653075206520463016304620632045301530452015205320 (.X 37 0x1084000f78001080000f7c000f70001a74001e7400186c001c6c00156c001a5c00195c00185c001650001550001034000f4c001030000f48001044001028000408000f38000d2c00082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 12 (.X 9 0x10200101084001080001034001030001028000a240002240002000 5 7 7 (.L 7 0x1034001030000d2c000c2c00082c0008140007140 13 16) (.X 6 0xf78000f70000f48000f4c00074c3007140 0 3 7 (.L 16 0xf78000f70001e74001c6c001a7400186c001a5c00185c00195c002164201084001030000c2c00042c0004000003000 30 15) (.L 15 0x108400108000198430195c00168030165000185c00155000186c00156c001c6c000f70000f480003483003000 33 16))) (.L 20 0x1034001030001028000d2c000c2c000a2400082c00062400081400061400071400131c200f4c000f48000f380003483003000001383001000002000 13 16)) = true ∧
    ckA 8 1 2 5 8 0 10 0 33 0x63106210531052316311530452053201520162115315321452105307521063005204630753445306530652163214621052206207520652076241620632046201630 (.L 72 0x674001e74002074001f74000614001678301654001c80301c2800177c300a5c000568001550000a24001a64000b50000b24001960000b48001220001060201020001320001220001020001b4c301b6400196000081c001120000d68000d6400031c30020c000044300200000100000d30000614002074001f74001e74000b48000568000d68001c28001b64000d64001a64001960000204000504000f04000a5c001654000b50001550001320001220001120001020000f30000e30000d30000b24000a2400081c00061000051000020c0002000001000 29 6) = true ∧
    ckA 8 1 2 5 8 1 10 1 31 0x530063016307621153045205320152005206520462065317531163146314621632165217521752075387630063105220620052376281620632065304630 (.X 32 0x1340000b54001e1c00076c000774000270001564001b34000f34001a6000196000185c000758000250001550001348000748001138001038000f38000730000d30000b14000914000a1400090400052000071800051000020c0002000001000 14 17 7 (.L 21 0x1e1c000758000774000718001a78301a6000175830185c001c7430027000031830020c001960000250001564001550000b54000b140005200011203011380 7 30) (.L 22 0xb14000914000b54000904001550000100000250000200000270001d7020077400074800076c000730001348001b34000d30001340000f34001038000f380011380 5 11)) = true ∧
    ckA 8 1 2 5 1 0 5 1 28 0x631062575316531762146297521652146311631632106300522053005237630753065307520652046301630462063204530153045205320 (.X 36 0xf40000f38000f64000f54001550000d6c000f64000f5c000d68000f54001360001960001750001650001550001344001244000d30000f40000d2c00070c000f38000d24000c28000728000b280003280005200009200001200007100006100005100003000002000001000 0 2 6 (.L 25 0xf64000f40001960000640300610001360000710001344000728001244000c28001b48200d6c000d30000d2c000d24000c28000b2800092000070c0003280001200003000001000002000 25 15) (.L 16 0xd30000d2c000d24000c28000b28000920000728000520000710000510000610001018200f40000f380002383002000 12 13)) = true ∧
    ckA 8 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 1 2 5 5 0 9 1 31 0x531762906217521652106311631462516216321153145215321063005300523052205207530653075206520463016304620632045301530452015205320 (.X 37 0xf30000f28000f78000f70001670301654000f64000f78000e74000f70000e6c001b68001368001864301854001754001654001448001348000e44000f30000e40000f28000e3400082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 13 (.L 23 0xe6c000e44000e40001b6800074430071400034030030000136800081400040000134800082c00042c001448000c2c001e50200f78000f30000f28000a240002240002000 27 14) (.L 18 0xf30000f28000c2c000a2400082c00062400081400061400071400111c200e44000e40000e340003403003000001343001000002000 12 15)) = true ∧
    ckA 8 1 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 129 2 5 1 0 0 0 39 0x63185310531062585217531653175216521463116314621632115314521532186300630853005300624052385200522052076307530653075206520463016304620632045301530452015205320 (.X 37 0x1198000f9400119000118c000f88001d80002180001b78001f78001878001d68001c68001b6800195c00185c001158000f54001150000f4c000f48001140000408000f38000d2c00082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 13 (.X 10 0x10200101198001190001158001150001140000a40200a240002240002000 5 7 7 (.L 9 0x1158001150000d58200d2c000c50200c2c00082c0008140007140 22 17) (.X 6 0xf94000f88000f4c000f540007543007140 0 3 7 (.L 19 0xf94000f88002194202180001f88201f78001d80001b78001d68001b68001c68002670201198001150000c50200c2c00042c0004000003000 37 15) (.L 16 0x1198001190001c98301c6800199030195c001b6800185c001b78001878001f7800227c300f88000f4c00034c3003000 38 17))) (.L 23 0x1158001150001140000d58200d2c000c50200c2c000a40200a2400082c00062400081400061400071400151c200f54000f4c000f3800034c3003000001383001000002000 22 17)) = true ∧
    ckA 9 129 2 5 1 1 0 1 36 0x63185318521753165318621762175216521463116314621162963218630063085300522053005238520763075306530862076207520652046301630462016286320453015305320 (.X 48 0x125000124400108c001288001284001c84201c6c00105400104c00103c00093c20092000108c00128800127800195c001284001a7c00207c001d78201d6c00186c001c6c001a5800195800185800175800105400125000104c00124400102c00061000103c000e30000730000d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 19 16 13 (.L 17 0x128800125000208820207c00065030060c001a7c00070c001a58000730001958000e3000236420108c00153830105400104c0 34 18) (.L 13 0x125000124400065030060c00014430010000070c000200000730000230000d3000133430104c0 20 18)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_211_1e_0e : ckA 8 1 2 5 1 0 0 0 34 0x1530063005200530752175316531052206240531752075301520652145211531532146314621163163214630163046206320062565307630052306314530532065204520 (.X 37 0x308001474000284002068001f68001e68001d6800144c001a7000055c00106c001c6c001a6400031c000c1c00056000170400012800055800075800025400143c001344001244001034000f34000e34000c24000b24000a240005200005180007180005100003000002000001000 0 2 13 (.L 20 0x55800051800055c000758000718001704000c1c000128000c24000a24000b2400202c202068001e68001f6800217830028400157c3002540002000 22 5) (.X 9 0xc00810056000055800051800051000055c0017040001000002000 13 14 7 (.L 22 0x1d68001e68002068001474002178300284000b80300b2400144c000308000c2400134400031c000c1c001244000758001848200560000558000510000e10300e340 26 29) (.L 18 0x558000518000758000718000c1c000c24000b2400202c202068001a70001d68001c6c00147400106c00143c001034000f34000e340 22 5))) = true := g_11.1
lemma c_211_1l_0l : ckA 8 1 2 5 1 1 0 1 29 0x6317531653176217521652146311631462116296321063005220530052376307530653076207520652046301630462016286320453015305320 (.X 45 0x104400103c000e7000106c00106000185c000e34000e30000e24000920000e7000106c00106400154c001060001668001b6800195c00145c00185c001648001548001448001348000e34001044000e3000070800103c000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 0 1 6 (.L 21 0x106c001044001b6800064430060c00166800070c00164800072c001548000d2c001c54200e70000e34000e30000d2c000c2c00070800022c0002000001000 27 16) (.L 12 0xe34000e30000d2c000c2c00072c00070c00060c00111820104400103c00013c3001000 13 14)) = true := g_11.2.1
lemma c_211_0e_2e : ckA 8 1 2 5 0 0 2 0 31 0x631053106217521652116314621162163211531452153210630053406240523052205207630753065307620752065204630163046206320452015205320 (.X 32 0xf78000f74000f70000e6c001868001b6800146800195800185800175800154c00144c000f30000e48000f2c000e44000f24000e40000f20000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 6 (.L 13 0xf30000f2c000f24000f20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 15) (.L 25 0xf78000f70000f74000f2000197830195800177030175800157430154c00081c00185800144c00021c001868001468000200001b68000100000e6c000d04200e34000e4800054830050c0 30 15)) = true := g_11.2.2.1
lemma c_211_0l_2l : ckA 8 1 2 5 0 1 2 1 27 0x63175316531762175216521463116314621632105220630052376307530653076207520652046301630462016286320453015385320 (.L 54 0x106400105c00105800103c00196000175400165400063c30060c00146000125400070c00144400124400072c001344000d2c001a4c200e68000e34000e24000920000e6800106400105c001058001460001960001754001254001654001444001344001244000e3400103c000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 25 16) = true := g_11.2.2.2.1
lemma c_211_5e_4e : ckA 8 1 2 5 5 0 4 0 31 0x531062175216521063116314625162163211531452153210530062005230522052075306530752065200630163046241620632045301530452015205320 (.X 42 0x103400102c000f38001078001074000f70001774301758000f48000f44000644300614001068001078001074000f70001c6c00146c00196830195800185800175800154c00144c000f24001034000f48000f4400102c000f38000d30000430000b280002280008243008140007140006140004000003000002000001000 0 2 12 (.L 18 0xf70000f48001c6c00034830030000146c00040000144c00043000154c000d30001e5420107800103400102c000b280002280002000 28 15) (.L 7 0xf48000f380003483003000001383001000002000 18 15)) = true := g_11.2.2.2.2.1
lemma c_211_5l_4l : ckA 8 1 2 5 5 1 4 1 27 0x63175316531762146297521652146311631632106300522053005237630753065307620462875206520463016306320453015305320 (.X 39 0xf40000f38000d68000f64000f54001550000d30000d2c000d1c000718000d68000f64000f5c000f54001360001960001750001650001550001344001244000d30000f40000d2c000508000f38000d24000d1c000c28000528000b2800022800091800081800071800050c00040c0002000001000 0 1 6 (.L 21 0xf64000f4000196000044030040c00136000050c001344000528001244000c28001a48200d68000d30000d2c000c28000b280005080002280002000001000 25 15) (.L 12 0xd30000d2c000c28000b2800052800050c00040c001010200f40000f380001383001000 12 13)) = true := g_11.2.2.2.2.2.1
lemma c_211_4e_6e : ckA 8 1 2 5 4 0 6 0 26 0x6310531062105230521752165211631462116216321153145211521532105300522062006301630462416206320453415305320 (.L 47 0x166400165c00166000165400126430123c00105c30103c000e60300e2c000c54300c2c00113c000d2c00114c000d4c00144c00095000092800092000042030040c00012830010000166400166000165c00095000165400114c00144c000d4c00123c00113c00103c000e2c000d2c000c2c00091c00092800092000061c30060c00050c00040c0002000001000 25 22) = true := g_11.2.2.2.2.2.2.1
lemma c_211_4l_6l : ckA 8 1 2 5 4 1 6 1 24 0x63175316531762175216521463116314621632105220630052376307530453865307620462875206520463016306320 (.L 49 0xd58000d50000d4c000d30001654001448001348000130300100001154000f48000200001138000f3800021c001038000a1c001740200b5c000b28000b1000040c000b5c000d58000d50000d4c001154001654001448000f48001348001138001038000f38000b28000d30000b24000220000b18000b10000a1c00021c00091c00081c00060c00050c00040c0002000001000 22 13) = true := g_11.2.2.2.2.2.2.2.1
lemma c_211_9e_8e : ckA 8 1 2 5 9 0 8 0 33 0x63105310621762575216521163146211621632115314521532106300523053006200522052075306530762475206520163046201620632045301530452015205320 (.X 56 0x127c001234001228000f70000f44000f38001280001278000f4c000f40001a80301a5c00187830185c00084c30081400064030061400195c00071400196c00156c00072400022400128000127c001278001d70001d6c00196c001c6c00156c001a5c00195c00185c001650001550000f4c001234000f44000f40000b28000f38000d30000430000b24000724000a240002240008140007140006140004000003000002000001000 0 2 13 (.L 18 0xf70000f44001c6c00034430030000156c000400001550000430001650000d30001f5820127c001234001228000a240002240002000 28 15) (.L 7 0xf44000f380003443003000001383001000002000 17 15)) = true := g_11.2.2.2.2.2.2.2.2.1
lemma c_211_9l_8l : ckA 8 1 2 5 9 1 8 1 34 0x631053176297531653175216521463116314621632115314521532106300530762805230522052076307530653075206520463016304620632045301530452015205320 (.X 37 0x1084000f78001080000f7c000f70001a74001e7400186c001c6c00156c001a5c00195c00185c001650001550001034000f4c001030000f48001044001028000408000f38000d2c00082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 12 (.X 9 0x10200101084001080001034001030001028000a240002240002000 5 7 7 (.L 7 0x1034001030000d2c000c2c00082c0008140007140 13 16) (.X 6 0xf78000f70000f48000f4c00074c3007140 0 3 7 (.L 16 0xf78000f70001e74001c6c001a7400186c001a5c00185c00195c002164201084001030000c2c00042c0004000003000 30 15) (.L 15 0x108400108000198430195c00168030165000185c00155000186c00156c001c6c000f70000f480003483003000 33 16))) (.L 20 0x1034001030001028000d2c000c2c000a2400082c00062400081400061400071400131c200f4c000f48000f380003483003000001383001000002000 13 16)) = true := g_11.2.2.2.2.2.2.2.2.2.1
lemma c_211_8e_10e : ckA 8 1 2 5 8 0 10 0 33 0x63106210531052316311530452053201520162115315321452105307521063005204630753445306530652163214621052206207520652076241620632046201630 (.L 72 0x674001e74002074001f74000614001678301654001c80301c2800177c300a5c000568001550000a24001a64000b50000b24001960000b48001220001060201020001320001220001020001b4c301b6400196000081c001120000d68000d6400031c30020c000044300200000100000d30000614002074001f74001e74000b48000568000d68001c28001b64000d64001a64001960000204000504000f04000a5c001654000b50001550001320001220001120001020000f30000e30000d30000b24000a2400081c00061000051000020c0002000001000 29 6) = true := g_11.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_8l_10l : ckA 8 1 2 5 8 1 10 1 31 0x530063016307621153045205320152005206520462065317531163146314621632165217521752075387630063105220620052376281620632065304630 (.X 32 0x1340000b54001e1c00076c000774000270001564001b34000f34001a6000196000185c000758000250001550001348000748001138001038000f38000730000d30000b14000914000a1400090400052000071800051000020c0002000001000 14 17 7 (.L 21 0x1e1c000758000774000718001a78301a6000175830185c001c7430027000031830020c001960000250001564001550000b54000b140005200011203011380 7 30) (.L 22 0xb14000914000b54000904001550000100000250000200000270001d7020077400074800076c000730001348001b34000d30001340000f34001038000f380011380 5 11)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_1e_5l : ckA 8 1 2 5 1 0 5 1 28 0x631062575316531762146297521652146311631632106300522053005237630753065307520652046301630462063204530153045205320 (.X 36 0xf40000f38000f64000f54001550000d6c000f64000f5c000d68000f54001360001960001750001650001550001344001244000d30000f40000d2c00070c000f38000d24000c28000728000b280003280005200009200001200007100006100005100003000002000001000 0 2 6 (.L 25 0xf64000f40001960000640300610001360000710001344000728001244000c28001b48200d6c000d30000d2c000d24000c28000b2800092000070c0003280001200003000001000002000 25 15) (.L 16 0xd30000d2c000d24000c28000b28000920000728000520000710000510000610001018200f40000f380002383002000 12 13)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_1l_5e : ckA 8 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5e_9l : ckA 8 1 2 5 5 0 9 1 31 0x531762906217521652106311631462516216321153145215321063005300523052205207530653075206520463016304620632045301530452015205320 (.X 37 0xf30000f28000f78000f70001670301654000f64000f78000e74000f70000e6c001b68001368001864301854001754001654001448001348000e44000f30000e40000f28000e3400082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 13 (.L 23 0xe6c000e44000e40001b6800074430071400034030030000136800081400040000134800082c00042c001448000c2c001e50200f78000f30000f28000a240002240002000 27 14) (.L 18 0xf30000f28000c2c000a2400082c00062400081400061400071400111c200e44000e40000e340003403003000001343001000002000 12 15)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5l_9e : ckA 8 1 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1e_0e : ckA 9 129 2 5 1 0 0 0 39 0x63185310531062585217531653175216521463116314621632115314521532186300630853005300624052385200522052076307530653075206520463016304620632045301530452015205320 (.X 37 0x1198000f9400119000118c000f88001d80002180001b78001f78001878001d68001c68001b6800195c00185c001158000f54001150000f4c000f48001140000408000f38000d2c00082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 13 (.X 10 0x10200101198001190001158001150001140000a40200a240002240002000 5 7 7 (.L 9 0x1158001150000d58200d2c000c50200c2c00082c0008140007140 22 17) (.X 6 0xf94000f88000f4c000f540007543007140 0 3 7 (.L 19 0xf94000f88002194202180001f88201f78001d80001b78001d68001b68001c68002670201198001150000c50200c2c00042c0004000003000 37 15) (.L 16 0x1198001190001c98301c6800199030195c001b6800185c001b78001878001f7800227c300f88000f4c00034c3003000 38 17))) (.L 23 0x1158001150001140000d58200d2c000c50200c2c000a40200a2400082c00062400081400061400071400151c200f54000f4c000f3800034c3003000001383001000002000 22 17)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1l_0l : ckA 9 129 2 5 1 1 0 1 36 0x63185318521753165318621762175216521463116314621162963218630063085300522053005238520763075306530862076207520652046301630462016286320453015305320 (.X 48 0x125000124400108c001288001284001c84201c6c00105400104c00103c00093c20092000108c00128800127800195c001284001a7c00207c001d78201d6c00186c001c6c001a5800195800185800175800105400125000104c00124400102c00061000103c000e30000730000d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 19 16 13 (.L 17 0x128800125000208820207c00065030060c001a7c00070c001a58000730001958000e3000236420108c00153830105400104c0 34 18) (.L 13 0x125000124400065030060c00014430010000070c000200000730000230000d3000133430104c0 20 18)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_12 :
    ckA 9 129 2 5 0 0 2 0 36 0x63105310621852175216521163146211621632115314521532186300630853005348620062405238520052205207630753065307620752065204630163046206320452015205320 (.X 32 0x108c001088001084000e80001c78001f78001878001d68001c68001b6800195c00185c001058000e54001050000e4c001048000e4400103c000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 17 0x105800105000104800103c000c58200c28000b50200b2800094820091c00083c20081c00062800041c00060c00040c00050c0 22 16) (.L 27 0x108c00108400108800103c001d8c301d68001b84301b6800198830195c00083c20081c001c6800185c00021c001c78001878000200001f7800010000207c300e80000d04200e34000e5400055430050c0 35 16)) = true ∧
    ckA 9 129 2 5 0 1 2 1 34 0x631853186218521753165317621752165214631163146216321863005220630052385207630853075306530862076207520652046301630462016286320453015385320 (.L 61 0x138000137c001378001348001d80201d70001b7c201b64001a78201a6400064830060c00187000166400070c001854001654000730001754000f3000215c20118400143c30115000114000094020092000118400138000137c001378001870001d70001b64001664001a6400185400175400165400115000134800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 32 19) = true ∧
    ckA 9 129 2 5 5 0 4 0 34 0x531062185217521652106311631462516216321153145215321853005300620052385200522052075306530752065200630163046241620632045301530452015205320 (.X 42 0x1150001140000f38001184001180000f7c001980301960000f4c000f48000648300614001170001184001180000f7c001e74001674001b70301b60001a60001960001754001654000f24001150000f4c000f48001140000f38000d30000430000b280002280008243008140007140006140004000003000002000001000 0 2 13 (.L 21 0xf7c000f4c001e7c201e7400034c300300001674000400001654000430001754000d3000215c201184001434301150001140000b40200b280002280002000 31 15) (.L 7 0xf4c000f3800034c3003000001383001000002000 19 15)) = true ∧
    ckA 9 129 2 5 5 1 4 1 34 0x7530863085300631852075207620453015305320163005308621063085217630052285311631632146297621752165216520462846317531653105238620653063204630 (.X 43 0x1444001140002010001f10000478001644001544001344000c54200c28000b4c200b2800040c002108001a08002010001f10000478000474001c74200970001b0c20096c001a6000196000015c001644001544001444001344000248001140000f38000738000d28000c28000b2800092000071400061400040c0002000001000 0 2 15 (.L 7 0x1f1000201000217c2021080012802002480002000 4 31) (.L 21 0x1f1000047800217c202108000f78300f38001a08000738001a6000071400196000061400166420164400101830114000144400175030015c0001000002000 4 31)) = true ∧
    ckA 9 129 2 5 4 0 6 0 27 0x63105310621852105230521752165211631462116216321153145211521532105300522062006301630462416206320453415305320 (.L 48 0x166800166000166400165400126830123c00106030103c000e64300e2c000c54300c2c00113c000d2c00114c000d4c00144c00175030095c00092800092000042030040c00012830010000166800166400166000095c00165400114c00144c000d4c00123c00113c00103c000e2c000d2c000c2c00091c00092800092000061c30060c00050c00040c0002000001000 26 22) = true ∧
    ckA 9 129 2 5 4 1 6 1 31 0x631853186218521753165317621752165214631163146216321863005220630052385207630853075304538653086207620462875206520463016306320 (.L 56 0x107400107000106c00103c001a74201a6400187020185800176c20175800013c300100001564001358000200001548001348000220001448000c20001e50200e78001130300e44000e3400043420040c000e7800107400107000106c001564001a64001858001358001758001548001448001348000e4400103c000e2c000224000e1c000e34000c20000220000a2c200a2000092000061c20060c00050c00040c0002000001000 29 16) = true ∧
    ckA 9 129 2 5 9 0 8 0 36 0x153015315321063105204521163146218520753045306530062176247520062005301520852163211621053105220630162046201630632005238530652175217625532065204520 (.X 56 0x1f34000d4c000d4400076c000738000718000d50000d3000078000075c000b50300b20000930300920001d80301d40000f5c30103c000a20001c40000a04000100002308001e84002284000780001f34000264001e14000570001654001d40001c4000076c001a6000196000075c001604000a04001504000d50000d4c000248000d4400103c000738000d30000b20000a2000092000051000071800050c00040c0002000001000 0 2 12 (.L 7 0xd4c001f3400234c30230800127c3002480002000 19 13) (.L 21 0xd44000d4c00044420051000234c302308001e14000264001e84001960002284001a60000e8820073800066830071800076c00156c2015040001000002000 17 13)) = true ∧
    ckA 9 129 2 5 9 1 8 1 39 0x63185310531862985217531653175216521463116314621632115314521532186300630853005308628052385200522052076307530653075206520463016304620632045301530452015205320 (.X 40 0x1198000f94001190000f8c000f88001d80002180001b78001f78001878001d68001c68001b6800195c00185c001158000f54001150000810000f4c001148000818001140000408000608000f38000d2c00082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 13 (.X 11 0x10200101198001190001158001150001140000a40200a240006080002240002000 0 3 6 (.L 29 0xf94000f88000f54002194202180001f88201f78000754300714001d80001b78000814001d68001b6800082c001c68000d2c002670201198001634301158001150000d2c000c50200c2c00081000042c0004000003000 37 15) (.X 3 0xf4c00034c3003000 5 6 12 (.X 2 0x206141006140 5 7 6 (.L 9 0x1158001150000d58200d2c000c50200c2c00082c0008140007140 22 17) (.L 16 0x1198001190001c98301c6800199030195c001b6800185c001b78001878001f7800227c300f88000f540007543007140 38 17)) (.L 17 0x1198001190001c98301c6800199030195c001b6800185c001b78001878001f7800227c300f88000f540007543007140006140 38 17))) (.L 23 0x1158001150001140000d58200d2c000c50200c2c000a40200a2400082c00062400081400061400071400151c200f54000f4c000f3800034c3003000001383001000002000 22 17)) = true ∧
    ckA 9 129 2 5 8 0 10 0 35 0x6208521063005301621163163210531063106218520052316201531153015205321452053206320462016306520752076244630753445306530052205204621752145216521 (.L 76 0x185c00195c001a5c001b5c000b60200c2c001e64301e70001d68301d7000156c30125400113000037000120400114000030000010000134000020000044c20051000210830211400057c00051000147c30144000134000221400058000111c00101c001688300f58000d80300f34000f38000e3400071800113000093c002214002114000580000c38000938000f38000c2c00057c000370001e70001d70001b5c001a5c00195c00185c000f5800125400114000144000134000120400111c00101c000f34000e34000c28000b280009180008180007180005100003000002000001000 23 24) = true ∧
    ckA 9 129 2 5 8 1 10 1 36 0x63185318621852175316531762175216521463116314621632186300630853805308628062005238520052205207630653075206520463016304620162063201530452015205320 (.X 32 0x108c000e88000e84000e80001a78001f78001d6c00186c001c6c001a5c00195c00185c001058000e54001050000e4c001048000e4400103c000e34000c2c00082c000624000a240002240008100007100006100005100003000002000001000 4 6 12 (.L 29 0xe88000e84000e80000e54001f88201f78001d84201d6c001c80201c6c000754300710001a7800186c000810001a5c00185c00082c00195c000c2c00236420108c00163030105800103c000a3c200a240006240006100 34 14) (.X 11 0xe88000e80000e4c000e34000e54000e440007543007100005443005100006100 0 2 13 (.L 18 0xe88000e80001f88201f78001c80201c6c001a7800186c001a5c00185c00195c00236420108c00103c000a3c200a240002240002000 34 14) (.L 7 0xe4c000e3400034c3003000001343001000002000 19 14))) = true ∧
    ckA 9 129 2 5 1 0 5 1 34 0x631853106258521753165318621762146297521652146311631632186300630853005220530052385207630753065307520652046301630462063204530153045205320 (.X 38 0x104800103c00108000107800187820185c000e8400108000106c000e7c001078001670001d70001a6c201a5c00195c00185c001650001550000e4c001048000e4400070c00103c000e34000c28000728000b280003280005200009200001200007100006100005100003000002000001000 0 2 6 (.L 29 0x1080001048001d80201d70000648300610001670000710001650000728001550000c28002154200e84001330300e4c000e44000e34000c28000b44200b2800093420092000070c0003280001200003000001000002000 32 16) (.L 19 0xe4c000e44000e34000c4c200c28000b44200b2800093420092000072800052000071000051000061000121820104800103c00023c3002000 19 14)) = true ∧
    ckA 9 129 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 129 2 5 5 0 9 1 34 0x531862906218521752165210631163146251621632115314521532106308530053005238520052205207530653075206520463016304620632045301530452015205320 (.X 37 0x104800103c00108400107c00187c30185c00106c001084000e8000107c000e78001d70001570001a6c301a5c00195c00185c001650001550000e4c001048000e4400103c000e3400082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 13 (.L 26 0xe78000e4c000e44001d78201d7000074c30071400034430030000157000081400040000155000082c00042c001650000c2c00215820108400123030104800103c000a3c200a240002240002000 30 14) (.L 20 0x104800103c000c48200c2c000a3c200a2400082c00062400081400061400071400131c200e4c000e44000e340003443003000001343001000002000 18 16)) = true ∧
    ckA 9 129 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 17 2 6 1 0 0 0 36 0x73106310725573176315721562176214731173147217321163146216321073006300724062206205730563076300623572056207620473017304720732046301630462016206320 (.X 31 0xc8c000c88000c8400117c00207c001170001e70001d70001b60001a6000196000175400165400115000114c001148000408001140000c34000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 12 (.X 18 0x1020010117c00117000114c001150000750300714000814000f20300f34000e34000c8c000c88000c34000c24000a240002282002000 0 3 6 (.L 16 0x117c00117000207c001e70001b80201b60001978201960001a60002368200c8c000c34000e340004382004000003000 31 17) (.L 16 0xc8c000c88001a8c301a60001788301754001960001654001e64301e70001d58301d7000117000114c00034c3003000 35 12)) (.L 18 0xc34000c24000f34000b2400083c20081400062c20061400071400141c20115000114c00114000034c3003000001403001000002000 13 12)) = true ∧
    ckA 8 17 2 6 1 1 0 1 27 0x73157317631762147311731572147211729732107300622063057305630763006237620473017305720472017287320463016306320 (.L 48 0x200000c08300c2c000100000a2c000e04200f38000a68000f4000156830154400074030070c00164400080c001958301960000f40000f38000d20300d2c000c2c000a68001548000f60001960000f5c00145c001644001544001350201344001244000f40000f38000710000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 0 2) = true ∧
    ckA 8 17 2 6 0 0 2 0 31 0x731063107215721562176211731472117217321163146216321073006340724062206205730763006235720562076204730173047207320462016206320 (.X 25 0xa78000a74000a70000e64001b64001a64001854001754001654001448001348000e44000e40000e3c000e34000a2c000c2c000a1c00091c00081c00060c00050c00040c0002000001000 3 4 12 (.L 26 0xa78000a74001878301854001474301448001754001348001b5c301b64001a4c301a64000e64000e4400054430050c00060c000c18300c2c000a78000a74000a2c000a1c00091c00042420040c0 30 10) (.L 27 0xa78000a70000a74000a1c00187830185400167030165400147430144800081c001754001348000220200200001b5c301b64001a4c301a64000100000e64000d04200e34000e4400054430050c00040c0 30 10)) = true ∧
    ckA 8 17 2 6 0 1 2 1 25 0x731573176315721762147311731472173210622073057307630062376204730173057204720172873205630463016386320 (.L 40 0xf58000f50000f3800175800155000083830081000135c201340001154201140000910001240000d24300d30001848200b60000f58001758000f50001550001340001240001140000f38000d0c000814000b30000d30000330000b2800072800091000081000061c20061000051000020c2002000001000 22 15) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_212_0e_2e : ckA 9 129 2 5 0 0 2 0 36 0x63105310621852175216521163146211621632115314521532186300630853005348620062405238520052205207630753065307620752065204630163046206320452015205320 (.X 32 0x108c001088001084000e80001c78001f78001878001d68001c68001b6800195c00185c001058000e54001050000e4c001048000e4400103c000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 17 0x105800105000104800103c000c58200c28000b50200b2800094820091c00083c20081c00062800041c00060c00040c00050c0 22 16) (.L 27 0x108c00108400108800103c001d8c301d68001b84301b6800198830195c00083c20081c001c6800185c00021c001c78001878000200001f7800010000207c300e80000d04200e34000e5400055430050c0 35 16)) = true := g_12.1
lemma c_212_0l_2l : ckA 9 129 2 5 0 1 2 1 34 0x631853186218521753165317621752165214631163146216321863005220630052385207630853075306530862076207520652046301630462016286320453015385320 (.L 61 0x138000137c001378001348001d80201d70001b7c201b64001a78201a6400064830060c00187000166400070c001854001654000730001754000f3000215c20118400143c30115000114000094020092000118400138000137c001378001870001d70001b64001664001a6400185400175400165400115000134800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 32 19) = true := g_12.2.1
lemma c_212_5e_4e : ckA 9 129 2 5 5 0 4 0 34 0x531062185217521652106311631462516216321153145215321853005300620052385200522052075306530752065200630163046241620632045301530452015205320 (.X 42 0x1150001140000f38001184001180000f7c001980301960000f4c000f48000648300614001170001184001180000f7c001e74001674001b70301b60001a60001960001754001654000f24001150000f4c000f48001140000f38000d30000430000b280002280008243008140007140006140004000003000002000001000 0 2 13 (.L 21 0xf7c000f4c001e7c201e7400034c300300001674000400001654000430001754000d3000215c201184001434301150001140000b40200b280002280002000 31 15) (.L 7 0xf4c000f3800034c3003000001383001000002000 19 15)) = true := g_12.2.2.1
lemma c_212_5l_4l : ckA 9 129 2 5 5 1 4 1 34 0x7530863085300631852075207620453015305320163005308621063085217630052285311631632146297621752165216520462846317531653105238620653063204630 (.X 43 0x1444001140002010001f10000478001644001544001344000c54200c28000b4c200b2800040c002108001a08002010001f10000478000474001c74200970001b0c20096c001a6000196000015c001644001544001444001344000248001140000f38000738000d28000c28000b2800092000071400061400040c0002000001000 0 2 15 (.L 7 0x1f1000201000217c2021080012802002480002000 4 31) (.L 21 0x1f1000047800217c202108000f78300f38001a08000738001a6000071400196000061400166420164400101830114000144400175030015c0001000002000 4 31)) = true := g_12.2.2.2.1
lemma c_212_4e_6e : ckA 9 129 2 5 4 0 6 0 27 0x63105310621852105230521752165211631462116216321153145211521532105300522062006301630462416206320453415305320 (.L 48 0x166800166000166400165400126830123c00106030103c000e64300e2c000c54300c2c00113c000d2c00114c000d4c00144c00175030095c00092800092000042030040c00012830010000166800166400166000095c00165400114c00144c000d4c00123c00113c00103c000e2c000d2c000c2c00091c00092800092000061c30060c00050c00040c0002000001000 26 22) = true := g_12.2.2.2.2.1
lemma c_212_4l_6l : ckA 9 129 2 5 4 1 6 1 31 0x631853186218521753165317621752165214631163146216321863005220630052385207630853075304538653086207620462875206520463016306320 (.L 56 0x107400107000106c00103c001a74201a6400187020185800176c20175800013c300100001564001358000200001548001348000220001448000c20001e50200e78001130300e44000e3400043420040c000e7800107400107000106c001564001a64001858001358001758001548001448001348000e4400103c000e2c000224000e1c000e34000c20000220000a2c200a2000092000061c20060c00050c00040c0002000001000 29 16) = true := g_12.2.2.2.2.2.1
lemma c_212_9e_8e : ckA 9 129 2 5 9 0 8 0 36 0x153015315321063105204521163146218520753045306530062176247520062005301520852163211621053105220630162046201630632005238530652175217625532065204520 (.X 56 0x1f34000d4c000d4400076c000738000718000d50000d3000078000075c000b50300b20000930300920001d80301d40000f5c30103c000a20001c40000a04000100002308001e84002284000780001f34000264001e14000570001654001d40001c4000076c001a6000196000075c001604000a04001504000d50000d4c000248000d4400103c000738000d30000b20000a2000092000051000071800050c00040c0002000001000 0 2 12 (.L 7 0xd4c001f3400234c30230800127c3002480002000 19 13) (.L 21 0xd44000d4c00044420051000234c302308001e14000264001e84001960002284001a60000e8820073800066830071800076c00156c2015040001000002000 17 13)) = true := g_12.2.2.2.2.2.2.1
lemma c_212_9l_8l : ckA 9 129 2 5 9 1 8 1 39 0x63185310531862985217531653175216521463116314621632115314521532186300630853005308628052385200522052076307530653075206520463016304620632045301530452015205320 (.X 40 0x1198000f94001190000f8c000f88001d80002180001b78001f78001878001d68001c68001b6800195c00185c001158000f54001150000810000f4c001148000818001140000408000608000f38000d2c00082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 13 (.X 11 0x10200101198001190001158001150001140000a40200a240006080002240002000 0 3 6 (.L 29 0xf94000f88000f54002194202180001f88201f78000754300714001d80001b78000814001d68001b6800082c001c68000d2c002670201198001634301158001150000d2c000c50200c2c00081000042c0004000003000 37 15) (.X 3 0xf4c00034c3003000 5 6 12 (.X 2 0x206141006140 5 7 6 (.L 9 0x1158001150000d58200d2c000c50200c2c00082c0008140007140 22 17) (.L 16 0x1198001190001c98301c6800199030195c001b6800185c001b78001878001f7800227c300f88000f540007543007140 38 17)) (.L 17 0x1198001190001c98301c6800199030195c001b6800185c001b78001878001f7800227c300f88000f540007543007140006140 38 17))) (.L 23 0x1158001150001140000d58200d2c000c50200c2c000a40200a2400082c00062400081400061400071400151c200f54000f4c000f3800034c3003000001383001000002000 22 17)) = true := g_12.2.2.2.2.2.2.2.1
lemma c_212_8e_10e : ckA 9 129 2 5 8 0 10 0 35 0x6208521063005301621163163210531063106218520052316201531153015205321452053206320462016306520752076244630753445306530052205204621752145216521 (.L 76 0x185c00195c001a5c001b5c000b60200c2c001e64301e70001d68301d7000156c30125400113000037000120400114000030000010000134000020000044c20051000210830211400057c00051000147c30144000134000221400058000111c00101c001688300f58000d80300f34000f38000e3400071800113000093c002214002114000580000c38000938000f38000c2c00057c000370001e70001d70001b5c001a5c00195c00185c000f5800125400114000144000134000120400111c00101c000f34000e34000c28000b280009180008180007180005100003000002000001000 23 24) = true := g_12.2.2.2.2.2.2.2.2.1
lemma c_212_8l_10l : ckA 9 129 2 5 8 1 10 1 36 0x63185318621852175316531762175216521463116314621632186300630853805308628062005238520052205207630653075206520463016304620162063201530452015205320 (.X 32 0x108c000e88000e84000e80001a78001f78001d6c00186c001c6c001a5c00195c00185c001058000e54001050000e4c001048000e4400103c000e34000c2c00082c000624000a240002240008100007100006100005100003000002000001000 4 6 12 (.L 29 0xe88000e84000e80000e54001f88201f78001d84201d6c001c80201c6c000754300710001a7800186c000810001a5c00185c00082c00195c000c2c00236420108c00163030105800103c000a3c200a240006240006100 34 14) (.X 11 0xe88000e80000e4c000e34000e54000e440007543007100005443005100006100 0 2 13 (.L 18 0xe88000e80001f88201f78001c80201c6c001a7800186c001a5c00185c00195c00236420108c00103c000a3c200a240002240002000 34 14) (.L 7 0xe4c000e3400034c3003000001343001000002000 19 14))) = true := g_12.2.2.2.2.2.2.2.2.2.1
lemma c_212_1e_5l : ckA 9 129 2 5 1 0 5 1 34 0x631853106258521753165318621762146297521652146311631632186300630853005220530052385207630753065307520652046301630462063204530153045205320 (.X 38 0x104800103c00108000107800187820185c000e8400108000106c000e7c001078001670001d70001a6c201a5c00195c00185c001650001550000e4c001048000e4400070c00103c000e34000c28000728000b280003280005200009200001200007100006100005100003000002000001000 0 2 6 (.L 29 0x1080001048001d80201d70000648300610001670000710001650000728001550000c28002154200e84001330300e4c000e44000e34000c28000b44200b2800093420092000070c0003280001200003000001000002000 32 16) (.L 19 0xe4c000e44000e34000c4c200c28000b44200b2800093420092000072800052000071000051000061000121820104800103c00023c3002000 19 14)) = true := g_12.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1l_5e : ckA 9 129 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_5e_9l : ckA 9 129 2 5 5 0 9 1 34 0x531862906218521752165210631163146251621632115314521532106308530053005238520052205207530653075206520463016304620632045301530452015205320 (.X 37 0x104800103c00108400107c00187c30185c00106c001084000e8000107c000e78001d70001570001a6c301a5c00195c00185c001650001550000e4c001048000e4400103c000e3400082c000c2c00042c000624000a240002240008140007140006140004000003000002000001000 0 2 13 (.L 26 0xe78000e4c000e44001d78201d7000074c30071400034430030000157000081400040000155000082c00042c001650000c2c00215820108400123030104800103c000a3c200a240002240002000 30 14) (.L 20 0x104800103c000c48200c2c000a3c200a2400082c00062400081400061400071400131c200e4c000e44000e340003443003000001343001000002000 18 16)) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_5l_9e : ckA 9 129 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_220_1e_0e : ckA 8 17 2 6 1 0 0 0 36 0x73106310725573176315721562176214731173147217321163146216321073006300724062206205730563076300623572056207620473017304720732046301630462016206320 (.X 31 0xc8c000c88000c8400117c00207c001170001e70001d70001b60001a6000196000175400165400115000114c001148000408001140000c34000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 12 (.X 18 0x1020010117c00117000114c001150000750300714000814000f20300f34000e34000c8c000c88000c34000c24000a240002282002000 0 3 6 (.L 16 0x117c00117000207c001e70001b80201b60001978201960001a60002368200c8c000c34000e340004382004000003000 31 17) (.L 16 0xc8c000c88001a8c301a60001788301754001960001654001e64301e70001d58301d7000117000114c00034c3003000 35 12)) (.L 18 0xc34000c24000f34000b2400083c20081400062c20061400071400141c20115000114c00114000034c3003000001403001000002000 13 12)) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_220_1l_0l : ckA 8 17 2 6 1 1 0 1 27 0x73157317631762147311731572147211729732107300622063057305630763006237620473017305720472017287320463016306320 (.L 48 0x200000c08300c2c000100000a2c000e04200f38000a68000f4000156830154400074030070c00164400080c001958301960000f40000f38000d20300d2c000c2c000a68001548000f60001960000f5c00145c001644001544001350201344001244000f40000f38000710000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 0 2) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_220_0e_2e : ckA 8 17 2 6 0 0 2 0 31 0x731063107215721562176211731472117217321163146216321073006340724062206205730763006235720562076204730173047207320462016206320 (.X 25 0xa78000a74000a70000e64001b64001a64001854001754001654001448001348000e44000e40000e3c000e34000a2c000c2c000a1c00091c00081c00060c00050c00040c0002000001000 3 4 12 (.L 26 0xa78000a74001878301854001474301448001754001348001b5c301b64001a4c301a64000e64000e4400054430050c00060c000c18300c2c000a78000a74000a2c000a1c00091c00042420040c0 30 10) (.L 27 0xa78000a70000a74000a1c00187830185400167030165400147430144800081c001754001348000220200200001b5c301b64001a4c301a64000100000e64000d04200e34000e4400054430050c00040c0 30 10)) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_220_0l_2l : ckA 8 17 2 6 0 1 2 1 25 0x731573176315721762147311731472173210622073057307630062376204730173057204720172873205630463016386320 (.L 40 0xf58000f50000f3800175800155000083830081000135c201340001154201140000910001240000d24300d30001848200b60000f58001758000f50001550001340001240001140000f38000d0c000814000b30000d30000330000b2800072800091000081000061c20061000051000020c2002000001000 22 15) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_13 :
    ckA 8 17 2 6 5 0 4 0 31 0x631072156217621073117314725172173211631462163210630072006220620563076300623562076200730173047241720732046301630462016206320 (.X 39 0xc34000c2800103c000c78000c7400106c001774301758001048001044000644300614000c68000c78000c7400106c001c6c00196830195800185800175800154c00144c00102400104800104400103c000c34000e34000c28000b280008243008140007140006140004000003000002000001000 0 2 12 (.L 18 0x106c001048001c6c00034830030000147020144c00040000154c000e10300e34001e54200c78000c34000c28000b2800022c2002000 27 16) (.L 7 0x104800103c00034830030000013c3001000002000 18 16)) = true ∧
    ckA 8 17 2 6 5 1 4 1 23 0x7315731763157297621473117317321073006220630573056307630062357287620473017307320463016306320 (.L 40 0x200000a08300a24000100000824000c04200d30000858000d3800105830103c00043830040c00113c00050c001544301550000d38000d30000b14300b24000a24000858000d50001550000d4800134800113c00103c000d38000d30000824000b24000a2400081800071800050c00040c0002000001000 0 2) = true ∧
    ckA 8 17 2 6 4 0 6 0 27 0x73106310721062306215721562176211731472117217321163146211621632106300622072007301730472417207320463416306320 (.L 47 0x176800176000176400175800126830123c00106030103c000e64300e2c000c58300c2c00113c000d2c00154430154c00143430144c00094c00092800092000042030040c00012830010000176800176400176000175800094c00154c00144c00123c00113c00103c000e2c000d2c000c2c00091c00092800092000061c30060c00050c00040c0002000001000 26 23) = true ∧
    ckA 8 17 2 6 4 1 6 1 20 0x7315731763157217621473117314721732106220730573056387630062357287620473017307320 (.L 33 0xa44000a3c000a2400124400103c000124300100000e48200e2c000c40200c2c000200000d2c00080830081800133420054c000a44001244000a3c00103c000e2c000d2c000c2c000a2400081c00051800081800071800050c00040c0002000001000 17 10) = true ∧
    ckA 8 17 2 6 1 0 5 1 27 0x73107255731763157297621473117317321073006220630573056307630062357205620762047301730472073204630163046206320 (.X 32 0xb30000b20000b6800136830134800144800185030185c00104400103c000b68000b6400105c00185c00105400165400144800134800104400103c000b30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 12 (.L 17 0x104400103c00064430061000023c300200000710000300000e1c300e30000d0c300d30000b30000b200009200001242001000 17 16) (.L 15 0xb30000b20000e30000a2000073820071000052820051000061000111820104400103c00023c3002000001000 12 11)) = true ∧
    ckA 8 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 17 2 6 1 0 0 0 41 0x7310631072557318631763157218621562176214731173147217321163146216321073006300724062306220620873057308630563076305720862056207620473017304720732046301630462016206320 (.X 37 0x14a000139000149c00149800138400258c00248c00227c00217c00207c001e6c001d6c001c6c001a6000196000144400135c00143c00135800135400142c000408001348001134001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.X 10 0x102001014a000149c00144400143c00142c000b24000a240002282002000 5 7 7 (.L 8 0x144400143c001134000f340010340008402008140007140 17 20) (.X 6 0x139000138400135800135c00075c3007140 0 3 7 (.L 19 0x139000138400248c00217c00258c00227c001e94201e6c001c88201c6c001d6c0028742014a000143c000f34000e340004382004000003000 36 19) (.L 17 0x14a000149c001da0301d6c001a9c301a60001c6c00196000227030227c00206430207c00217c0013840013580003583003000 40 20))) (.L 22 0x144400143c00142c001134000f34000b24001034000c2400084020081400063020061400071400171c20135c0013580013480003583003000001483001000002000 17 20)) = true ∧
    ckA 9 17 2 6 1 1 0 1 34 0x731573186317631872186217621473117315721472117297321073006220630062387305730863056307630872086207620473017305720472017287320463016306320 (.X 47 0x135000134800118400137c001370001c6c001140001138001128000a2400118400137c001374001958001370002078001f78001d6c00186c001c6c001a5400195400176020175400165400114000135000113800103800134800112c000710001128001030000f30000e30000d30000b24000624000a2400080c00070c00051820050c00040c0002000001000 16 17 26 (.L 15 0x135000134800075030070c00014830010000080c000200000f20300f30000d08300d30000e300011380011400 20 19) (.L 26 0x1184001138001984301954000e30001a54000d30002068302078000234200200001f7800010000137c00120420134800135000075030070c00080c000f20300f30000d300010380010300011400 33 17)) = true ∧
    ckA 9 17 2 6 0 0 2 0 36 0x73106310721572186215621762117314721172173211631462163210730063407240623062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x128c00128800128400117c002074001f74001e74001c64001b64001a6400185800175800123c00115400123400115000122c00114c001224001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 15 0x123c00123400122c001224000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 18) (.L 28 0x128c001284001288001224001c8c301c64001a84301a6400188830185800091c001b6400175800081c00206c302074001e5c301e74000220200200001f7400010000117c00100420114000115400055430050c0 35 18)) = true ∧
    ckA 9 17 2 6 0 1 2 1 32 0x7315731863176318721572186217621473117314721732106220730062387305730863076308720862076204730173057204720172873205630463016386320 (.L 59 0x137400136c001364001348001d70001b60001960000848300810001e70001a60000910001778201750001568201550000f24300f34001650001034001f5820117c00114000112c000b2800117c00137400136c001364001e70001d70001b60001a60001960001750001650001550001140001348001138000f0c00113000081400112c001034000f34000e34000334000c28000728000b2800091000081000061c20061000051000020c2002000001000 29 19) = true ∧
    ckA 9 17 2 6 5 0 4 0 34 0x631072186215621762107311731472517217321163146216321063007200623062206208630563076308620562076200730173047241720732046301630462016206320 (.X 42 0x123c00123000114000128400128000117c00198030196000115000114c00064c30061400127000128400128000117c001f74001e74001b70301b60001a6000196000175400165400112400123c00115000114c001230001140000f34000e34000c28000b280008243008140007140006140004000003000002000001000 0 2 13 (.L 21 0x117c001150001f74000350300300001e74000400001678201654000e10300e34001754000f3400215c20128400123c001230000c28000b2800022c2002000 31 17) (.L 7 0x11500011400003503003000001403001000002000 20 17)) = true ∧
    ckA 9 17 2 6 5 1 4 1 30 0x73157318631763187215729862176214731173173210730062206300623873057308630563076308720572886207620473017307320463016306320 (.X 39 0x1148001140000f7400116c00115c001758000f38000f30000f1c000718000f7400116c00116400115c001c68001b6800195800185800175800154c00144c000f38001148000f30000d2c001140000f24000f1c000e28000d28000c28000b2800091800081800071800050c00040c0002000001000 0 1 7 (.L 24 0x116c001148001b6800044830040c001c6800050c00157020154c000d14300d2800144c000e28001d50200f74000f38000f30000e28000c28000d2c000b2800022c2002000001000 27 17) (.L 13 0xf38000f30000e28000c28000d2800053420050c00040c0012102011480011400001403001000 14 15)) = true ∧
    ckA 9 17 2 6 4 0 6 0 28 0x731063107210623062157218621562176211731472117217321163146211621632106300622072007301730472417207320463416306320 (.L 49 0x186c00186400186800185c00126c30123c00106430103c000e68300e2c000c5c300c2c00113c000d2c00164430164c00143430144c00154c00095400092800092000042030040c00012830010000186c00186800186400095400185c00164c00154c00144c00123c00113c00103c000e2c000d2c000c2c00091c00092800092000061c30060c00050c00040c0002000001000 27 24) = true ∧
    ckA 9 17 2 6 4 1 6 1 27 0x73157318631763187215721862176214731173147217321062207300623873057308630563876308720572886207620473017307320 (.L 52 0xe60000e58000e50000e3400185c00164c00144c00013430010000195c00154c00020000126420123c00105420103c000a08300a1c00113c000b1c001a44200c68000c2c000c1000040c000c68000e60000e58000e5000195c00185c00164c00154c00144c00123c00113c00103c000c2c000e34000c24000a20000c18000c10000b1c000a1c00091c00081c00060c00050c00040c0002000001000 24 14) = true ∧
    ckA 9 17 2 6 9 0 8 0 38 0x7310631072187255721862156217621173147211721732116314621632107300623063007200622062086305630763087245720862056207620173047201720732046301630462016206320 (.X 58 0x159000154000152c00128000125000124400159400158c00125800124c001d94301d68001b8c301b6800085830081400064c300614001c68000714002170302178001f78000c1c300c24000a2400159400159000158c002280002278002178002078001f78001d68001c68001b6800195c00185c00125800154000125000124c000d2c001244001038000f38000d24000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 21 0x1280001250002078000350300300001f7800040000187c20185c000f10300f3800195c00103800246420159000154000152c000b24000a240002282002000 32 18) (.L 7 0x12500012440003503003000001443001000002000 20 18)) = true ∧
    ckA 9 17 2 6 9 1 8 1 42 0x73106318729873157318631763157218621562176214731173147217321163146216321073006308728062306220620873057308630563076305720862056207620473017304720732046301630462016206320 (.X 39 0x13980014a40013900014a000139c00138400268c00258c00248c00227c00217c00207c001e6c001d6c001c6c001a6000196000144400135c00143c00135800145400142c000408001348001134001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.X 9 0x102001014a40014a000143c00142c000b24000a240002282002000 27 29 7 (.L 25 0x138400135c00135800217c00075c30071400035830030000207c000814000400001980201960001020301034000e10300e34001a60000f340028682014a000143c0014a4001da4301d6c0 33 19) (.L 13 0x139800139000138400268c00248c00217c00258c00227c001e94201e6c001c88201c6c001d6c0 38 19)) (.L 22 0x144400143c00142c001134000f34000b24001034000c2400084020081400063020061400071400171c20135c0013580013480003583003000001483001000002000 17 20)) = true ∧
    ckA 9 17 2 6 8 0 10 0 39 0x73106310623072157218621562176211731472117217321163146216321073006300720062206205730863456307630872457208620562076204730173047201720732046301630462016206320 (.L 81 0x249800248c002494002430001e98301e6c001c8c301c6c001a94301a60000c28001d6c001960000b2800227430227c00206430207c00022c20020000217c00010000148400130420144c00145800145c00145400035830030000010000085c30081400065430061400040800040000081c00071400091400101030103c000d1c300d28000b2800249800249400248c00148400227c00217c00207c001e6c001d6c001c6c001a6000196000145c00145800091c00081c001454000e3000040800144c00122430123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 38 36) = true ∧
    ckA 9 17 2 6 8 1 10 1 36 0x73157318631763187215721862176214731173147217321073086380630872807200623062206208730573076305720862056207620473017304720172073201630462016206320 (.X 32 0x128c00118400117c001174002280002180001f70001e70001d70001b60001a6000196000123c00115c00125800115400125000114c00122c001140000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 4 6 12 (.L 28 0x118400117c00117400115c002180001f70001d7000075c300710002280001e70000810001b88201b60001978201960000e20300e34001a60000f3400236820128c00123c00122c000b24000c240006302006100 33 17) (.X 11 0x118400117400115400114000115c00114c00075c30071000054c3005100006100 0 2 12 (.L 18 0x1184001174002180001d70002280001e70001b88201b60001978201960001a6000236820128c00122c000b24000a240002282002000 33 17) (.L 7 0x11540011400003543003000001403001000002000 21 17))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_220_5e_4e : ckA 8 17 2 6 5 0 4 0 31 0x631072156217621073117314725172173211631462163210630072006220620563076300623562076200730173047241720732046301630462016206320 (.X 39 0xc34000c2800103c000c78000c7400106c001774301758001048001044000644300614000c68000c78000c7400106c001c6c00196830195800185800175800154c00144c00102400104800104400103c000c34000e34000c28000b280008243008140007140006140004000003000002000001000 0 2 12 (.L 18 0x106c001048001c6c00034830030000147020144c00040000154c000e10300e34001e54200c78000c34000c28000b2800022c2002000 27 16) (.L 7 0x104800103c00034830030000013c3001000002000 18 16)) = true := g_13.1
lemma c_220_5l_4l : ckA 8 17 2 6 5 1 4 1 23 0x7315731763157297621473117317321073006220630573056307630062357287620473017307320463016306320 (.L 40 0x200000a08300a24000100000824000c04200d30000858000d3800105830103c00043830040c00113c00050c001544301550000d38000d30000b14300b24000a24000858000d50001550000d4800134800113c00103c000d38000d30000824000b24000a2400081800071800050c00040c0002000001000 0 2) = true := g_13.2.1
lemma c_220_4e_6e : ckA 8 17 2 6 4 0 6 0 27 0x73106310721062306215721562176211731472117217321163146211621632106300622072007301730472417207320463416306320 (.L 47 0x176800176000176400175800126830123c00106030103c000e64300e2c000c58300c2c00113c000d2c00154430154c00143430144c00094c00092800092000042030040c00012830010000176800176400176000175800094c00154c00144c00123c00113c00103c000e2c000d2c000c2c00091c00092800092000061c30060c00050c00040c0002000001000 26 23) = true := g_13.2.2.1
lemma c_220_4l_6l : ckA 8 17 2 6 4 1 6 1 20 0x7315731763157217621473117314721732106220730573056387630062357287620473017307320 (.L 33 0xa44000a3c000a2400124400103c000124300100000e48200e2c000c40200c2c000200000d2c00080830081800133420054c000a44001244000a3c00103c000e2c000d2c000c2c000a2400081c00051800081800071800050c00040c0002000001000 17 10) = true := g_13.2.2.2.1
lemma c_220_1e_5l : ckA 8 17 2 6 1 0 5 1 27 0x73107255731763157297621473117317321073006220630573056307630062357205620762047301730472073204630163046206320 (.X 32 0xb30000b20000b6800136830134800144800185030185c00104400103c000b68000b6400105c00185c00105400165400144800134800104400103c000b30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 1 12 (.L 17 0x104400103c00064430061000023c300200000710000300000e1c300e30000d0c300d30000b30000b200009200001242001000 17 16) (.L 15 0xb30000b20000e30000a2000073820071000052820051000061000111820104400103c00023c3002000001000 12 11)) = true := g_13.2.2.2.2.1
lemma c_220_1l_5e : ckA 8 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := g_13.2.2.2.2.2.1
lemma c_221_1e_0e : ckA 9 17 2 6 1 0 0 0 41 0x7310631072557318631763157218621562176214731173147217321163146216321073006300724062306220620873057308630563076305720862056207620473017304720732046301630462016206320 (.X 37 0x14a000139000149c00149800138400258c00248c00227c00217c00207c001e6c001d6c001c6c001a6000196000144400135c00143c00135800135400142c000408001348001134001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.X 10 0x102001014a000149c00144400143c00142c000b24000a240002282002000 5 7 7 (.L 8 0x144400143c001134000f340010340008402008140007140 17 20) (.X 6 0x139000138400135800135c00075c3007140 0 3 7 (.L 19 0x139000138400248c00217c00258c00227c001e94201e6c001c88201c6c001d6c0028742014a000143c000f34000e340004382004000003000 36 19) (.L 17 0x14a000149c001da0301d6c001a9c301a60001c6c00196000227030227c00206430207c00217c0013840013580003583003000 40 20))) (.L 22 0x144400143c00142c001134000f34000b24001034000c2400084020081400063020061400071400171c20135c0013580013480003583003000001483001000002000 17 20)) = true := g_13.2.2.2.2.2.2.1
lemma c_221_1l_0l : ckA 9 17 2 6 1 1 0 1 34 0x731573186317631872186217621473117315721472117297321073006220630062387305730863056307630872086207620473017305720472017287320463016306320 (.X 47 0x135000134800118400137c001370001c6c001140001138001128000a2400118400137c001374001958001370002078001f78001d6c00186c001c6c001a5400195400176020175400165400114000135000113800103800134800112c000710001128001030000f30000e30000d30000b24000624000a2400080c00070c00051820050c00040c0002000001000 16 17 26 (.L 15 0x135000134800075030070c00014830010000080c000200000f20300f30000d08300d30000e300011380011400 20 19) (.L 26 0x1184001138001984301954000e30001a54000d30002068302078000234200200001f7800010000137c00120420134800135000075030070c00080c000f20300f30000d300010380010300011400 33 17)) = true := g_13.2.2.2.2.2.2.2.1
lemma c_221_0e_2e : ckA 9 17 2 6 0 0 2 0 36 0x73106310721572186215621762117314721172173211631462163210730063407240623062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x128c00128800128400117c002074001f74001e74001c64001b64001a6400185800175800123c00115400123400115000122c00114c001224001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 15 0x123c00123400122c001224000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 18) (.L 28 0x128c001284001288001224001c8c301c64001a84301a6400188830185800091c001b6400175800081c00206c302074001e5c301e74000220200200001f7400010000117c00100420114000115400055430050c0 35 18)) = true := g_13.2.2.2.2.2.2.2.2.1
lemma c_221_0l_2l : ckA 9 17 2 6 0 1 2 1 32 0x7315731863176318721572186217621473117314721732106220730062387305730863076308720862076204730173057204720172873205630463016386320 (.L 59 0x137400136c001364001348001d70001b60001960000848300810001e70001a60000910001778201750001568201550000f24300f34001650001034001f5820117c00114000112c000b2800117c00137400136c001364001e70001d70001b60001a60001960001750001650001550001140001348001138000f0c00113000081400112c001034000f34000e34000334000c28000728000b2800091000081000061c20061000051000020c2002000001000 29 19) = true := g_13.2.2.2.2.2.2.2.2.2.1
lemma c_221_5e_4e : ckA 9 17 2 6 5 0 4 0 34 0x631072186215621762107311731472517217321163146216321063007200623062206208630563076308620562076200730173047241720732046301630462016206320 (.X 42 0x123c00123000114000128400128000117c00198030196000115000114c00064c30061400127000128400128000117c001f74001e74001b70301b60001a6000196000175400165400112400123c00115000114c001230001140000f34000e34000c28000b280008243008140007140006140004000003000002000001000 0 2 13 (.L 21 0x117c001150001f74000350300300001e74000400001678201654000e10300e34001754000f3400215c20128400123c001230000c28000b2800022c2002000 31 17) (.L 7 0x11500011400003503003000001403001000002000 20 17)) = true := g_13.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_5l_4l : ckA 9 17 2 6 5 1 4 1 30 0x73157318631763187215729862176214731173173210730062206300623873057308630563076308720572886207620473017307320463016306320 (.X 39 0x1148001140000f7400116c00115c001758000f38000f30000f1c000718000f7400116c00116400115c001c68001b6800195800185800175800154c00144c000f38001148000f30000d2c001140000f24000f1c000e28000d28000c28000b2800091800081800071800050c00040c0002000001000 0 1 7 (.L 24 0x116c001148001b6800044830040c001c6800050c00157020154c000d14300d2800144c000e28001d50200f74000f38000f30000e28000c28000d2c000b2800022c2002000001000 27 17) (.L 13 0xf38000f30000e28000c28000d2800053420050c00040c0012102011480011400001403001000 14 15)) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_4e_6e : ckA 9 17 2 6 4 0 6 0 28 0x731063107210623062157218621562176211731472117217321163146211621632106300622072007301730472417207320463416306320 (.L 49 0x186c00186400186800185c00126c30123c00106430103c000e68300e2c000c5c300c2c00113c000d2c00164430164c00143430144c00154c00095400092800092000042030040c00012830010000186c00186800186400095400185c00164c00154c00144c00123c00113c00103c000e2c000d2c000c2c00091c00092800092000061c30060c00050c00040c0002000001000 27 24) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_4l_6l : ckA 9 17 2 6 4 1 6 1 27 0x73157318631763187215721862176214731173147217321062207300623873057308630563876308720572886207620473017307320 (.L 52 0xe60000e58000e50000e3400185c00164c00144c00013430010000195c00154c00020000126420123c00105420103c000a08300a1c00113c000b1c001a44200c68000c2c000c1000040c000c68000e60000e58000e5000195c00185c00164c00154c00144c00123c00113c00103c000c2c000e34000c24000a20000c18000c10000b1c000a1c00091c00081c00060c00050c00040c0002000001000 24 14) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_9e_8e : ckA 9 17 2 6 9 0 8 0 38 0x7310631072187255721862156217621173147211721732116314621632107300623063007200622062086305630763087245720862056207620173047201720732046301630462016206320 (.X 58 0x159000154000152c00128000125000124400159400158c00125800124c001d94301d68001b8c301b6800085830081400064c300614001c68000714002170302178001f78000c1c300c24000a2400159400159000158c002280002278002178002078001f78001d68001c68001b6800195c00185c00125800154000125000124c000d2c001244001038000f38000d24000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 21 0x1280001250002078000350300300001f7800040000187c20185c000f10300f3800195c00103800246420159000154000152c000b24000a240002282002000 32 18) (.L 7 0x12500012440003503003000001443001000002000 20 18)) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_9l_8l : ckA 9 17 2 6 9 1 8 1 42 0x73106318729873157318631763157218621562176214731173147217321163146216321073006308728062306220620873057308630563076305720862056207620473017304720732046301630462016206320 (.X 39 0x13980014a40013900014a000139c00138400268c00258c00248c00227c00217c00207c001e6c001d6c001c6c001a6000196000144400135c00143c00135800145400142c000408001348001134001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.X 9 0x102001014a40014a000143c00142c000b24000a240002282002000 27 29 7 (.L 25 0x138400135c00135800217c00075c30071400035830030000207c000814000400001980201960001020301034000e10300e34001a60000f340028682014a000143c0014a4001da4301d6c0 33 19) (.L 13 0x139800139000138400268c00248c00217c00258c00227c001e94201e6c001c88201c6c001d6c0 38 19)) (.L 22 0x144400143c00142c001134000f34000b24001034000c2400084020081400063020061400071400171c20135c0013580013480003583003000001483001000002000 17 20)) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_8e_10e : ckA 9 17 2 6 8 0 10 0 39 0x73106310623072157218621562176211731472117217321163146216321073006300720062206205730863456307630872457208620562076204730173047201720732046301630462016206320 (.L 81 0x249800248c002494002430001e98301e6c001c8c301c6c001a94301a60000c28001d6c001960000b2800227430227c00206430207c00022c20020000217c00010000148400130420144c00145800145c00145400035830030000010000085c30081400065430061400040800040000081c00071400091400101030103c000d1c300d28000b2800249800249400248c00148400227c00217c00207c001e6c001d6c001c6c001a6000196000145c00145800091c00081c001454000e3000040800144c00122430123c00113c00103c000e28000d28000c28000b280009140008140007140006140004000003000002000001000 38 36) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_8l_10l : ckA 9 17 2 6 8 1 10 1 36 0x73157318631763187215721862176214731173147217321073086380630872807200623062206208730573076305720862056207620473017304720172073201630462016206320 (.X 32 0x128c00118400117c001174002280002180001f70001e70001d70001b60001a6000196000123c00115c00125800115400125000114c00122c001140000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 4 6 12 (.L 28 0x118400117c00117400115c002180001f70001d7000075c300710002280001e70000810001b88201b60001978201960000e20300e34001a60000f3400236820128c00123c00122c000b24000c240006302006100 33 17) (.X 11 0x118400117400115400114000115c00114c00075c30071000054c3005100006100 0 2 12 (.L 18 0x1184001174002180001d70002280001e70001b88201b60001978201960001a6000236820128c00122c000b24000a240002282002000 33 17) (.L 7 0x11540011400003543003000001403001000002000 21 17))) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_14 :
    ckA 9 17 2 6 1 0 5 1 33 0x73107255731863176318721572986217621473117317321073006220630062387305730863056307630572086205620762047301730472073204630163046206320 (.X 36 0x135000134800137400136400196000118000137400136c00117c001364001e70001d70001b60001a60001960001754001654001140001350001138000f34001348001128001030000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 2 7 (.L 29 0x1374001350001d70000650300610001e70000710001778201754000f1c300f30001654001030002058201180001140001138001128001030000e30000a20000f34000d300009200003342003000001242001000002000 29 19) (.L 18 0x1140001138001128001030000e30000a20000f30000b2000073c20071000052c2005100006100014182013500013480002483002000 16 17)) = true ∧
    ckA 9 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 17 2 6 5 0 9 1 36 0x63187290721862156217621073117314725172173211631462163210730063006230622062057308630563076305720862056207620473017304720732046301630462016206320 (.X 37 0x133c00132c00138c001384001a84301a6400137400138c001288001384001280002078001f78001c74301c64001b64001a6400185800175800125400133c00125000132c001244001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 27 0x1280001254001250002078000754300714000350300300001f7800081400040000177c201758001020301034000e10300e34001858000f3400236020138c00133c00132c000b24000a240002282002000 32 18) (.L 20 0x133c00132c000f34000b24001034000c2400084020081400063020061400071400151c2012540012500012440003503003000001443001000002000 15 19)) = true ∧
    ckA 9 17 2 6 5 1 9 0 3 0x872557297621 (.L 2 0x2000001000 0 2) = true ∧
    ckA 10 273 2 6 1 0 0 0 46 0x1731963186205720573007248730063047319621732147211631562186214720632146210620762056201630162076215721863057318631763106220730173063204630462073204730063107250731973096209630062376305630 (.X 37 0x23b4002c40002b68001aa80029040010a000019c001098002394001090002388001d84002058001f58001e28001d7000106c001a64001834001734000d3000165400015000134400124400103c000a38000d2c000c2c000a240008080007080006080005080004080003080001000 11 13 13 (.L 25 0x408000508000308002b10202b6800271420019c00140c200150001aa8002904001ea8201e280009a4200a24000a38000f3820103c00109800106c00189830183400176c301734000d2c0 2 4) (.X 11 0x30b34100808000608000508000308000408002b10202b68001a64000b64200d2c0 45 35 6 (.L 25 0x50800030800271420019c00140c2001500029040009a4200a24000a38000f3820103c002c400010900012b0201244001f90201f5800134400165400254c2023940022542023880023b40 2 5) (.L 27 0x109000103c001098001f90201f58000e3c300a38001898301834002058000a24000d30001c80201d70002924302904000030300100001d84000150000884200808000350300308000608002d183023b40 36 16))) = true ∧
    ckA 10 273 2 6 1 1 0 1 41 0x97310731963196218731573186317631972187218621762147311731572147211729732107309630062206300623962057308630563076309720872086207620473017305720472017287320463016306320 (.X 50 0x145800144c0014a000129c001498001494001e94201e74001254001244000a44200a240014a000129c001498001480001b60001494002484002384002284001f80201f74001a74001e74001c5c001b5c00196820195c00185c00145800125400144c001230000710001244001034000f34000e34000b30200b24000624000a2400080c00070c00051820050c00040c0002000001000 39 18 13 (.L 12 0x14a00014980024a0202484002298202284002384001c8c201c5c001b5c00276c20129c0 40 20) (.L 16 0x145800144c00075830070c00014c30010000080c000200001020301034000e08300e34000f3400153c30125400129c0 22 20)) = true ∧
    ckA 10 273 2 6 0 0 2 0 41 0x7310631072196215721862156217621173147211721732116314621632197300730963006349720072406239620062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x13a000139c001398001194002484002384002284002074001f74001e74001c68001b6800136400116000135c001158001354001150001348001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 19 0x136400135c001354001348000f64200f30000d5c200d30000b54200b1c00094820091c000e30000a1c00063820060c00042820040c00050c0 25 19) (.L 30 0x13a000139800139c0013480020a0302074001e98301e74001c9c301c6800094820091c001f74001b6800081c00247c30248400226c30228400022020020000238400010000258c30119400100420114000116000056030050c0 40 19)) = true ∧
    ckA 10 273 2 6 0 1 2 1 39 0x73196319721962157318631763187215721862176214731173147217321973006220730062396208730573096308630763097208720862076204730173057204720172873205630463016386320 (.L 66 0x169400169000168c001654002194202180001f90201f70001d8c201d70000854300810002280001e70000910001b88201b60001978201960001124301138001a6000123800266820149800174830145c00144c000b4c200b2800149800169400169000168c002280002180001f70001e70001d70001b60001a6000196000145c00165400144000110c00143400081400144c001238001138000f40200f38000338000c34200c28000728000b2800091000081000061c20061000051000020c2002000001000 37 22) = true ∧
    ckA 10 273 2 6 5 0 4 0 37 0x631072196218621562176210731173147251721732116314621632196300630072006239620062206208630563076308620562076200730173047241720732046301630462016206320 (.X 42 0x135800134800114000139000138c001188001b8c301b6800115400115000065030061400137800139000138c00118800217c00207c001d78301d68001c68001b6800195c00185c001124001358001154001150001348001140000f34000e34000c28000b280008243008140007140006140004000003000002000001000 0 2 13 (.L 24 0x118800115400218820217c00035430030000207c00040000188020185c000e10300e3400195c000f3400246420139000163c301358001348000c48200c28000b2800022c2002000 34 17) (.L 7 0x11540011400003543003000001403001000002000 21 17)) = true ∧
    ckA 10 273 2 6 5 1 4 1 37 0x731963196215731863176319721872157298621762147311731732197300730963006220630062396208730573086305630763097208720572886207620473017307320463016306320 (.X 42 0x135400134800119000138c001388001b88201b6800115800115000114000074020071800119000138c00137800138800217c00207c001d78201d68001c68001b6800195c00185c001158001354001150001348001128001140000f2c000e2c000d2c000c2c00092820091800081800071800050c00040c0002000001000 3 4 7 (.L 10 0x1158001150000f58200f2c000d50200d2c000e2c00053820050c00040c0 22 17) (.L 21 0x119000115000189030185c000d50200d2c00195c000c2c00216430217c00023020020000207c00010000238030138c00120420134800135400045430040c0 36 17)) = true ∧
    ckA 10 273 2 6 4 0 6 0 29 0x7310631072196210623062157218621562176211731472117217321163146211621632106300622072007301730472417207320463416306320 (.L 50 0x187000186800186c00185c00127030123c00106830103c000e6c300e2c000c5c300c2c00113c000d2c00164430164c00143430144c00154c00195430096400092800092000042030040c00012830010000187000186c00186800096400185c00164c00154c00144c00123c00113c00103c000e2c000d2c000c2c00091c00092800092000061c30060c00050c00040c0002000001000 28 24) = true ∧
    ckA 10 273 2 6 4 1 6 1 34 0x731963197219621573186317631872157218621762147311731472173219730062207300623962087305730963086305638763097208720572886207620473017307320 (.L 59 0x118000117c001178001140001c80201c6c001a7c201a5c00187820185c000140300100001d6c00195c00020000167420164c00146420144c000c08300c2000154c000d20002154200f84001234300f48000f3800043820040c000f8400118000117c001178001d6c001c6c001a5c00195c00185c00164c00154c00144c000f48001140000f2c000c24000f1c000f38000d20000c20000a2c200a2000092000061c20060c00050c00040c0002000001000 32 17) = true ∧
    ckA 10 273 2 6 9 0 8 0 41 0x7310631072196210621872557218621562176211731472117217321163146211621632107309630063006220720062396208630563076308724572086205620762017304720172073204630163046206320 (.X 60 0x119c0011900011540011400013940013500011a0001198001358001348001ea0301e6c001c98301c6c000758300710000548300510001d6c00061000227430227c00207c000b18300b200009200011a000119c00119800139400238400119000237c00227c00217c00207c001e6c001d6c001c6c001a5c00195c00185c001358001154001350001348001140000c28000f34000e34000c20000b20000a200009200007100006100005100003000002000001000 23 25 12 (.L 7 0x119c001190001a9c301a5c00189030185c00195c0 39 17) (.L 21 0x1154001140000f54200f34000a40200a20000e3400092000033820030000012420010000020000140820135000139400219420217c00207c00198020195c0 21 17)) = true ∧
    ckA 10 273 2 6 9 1 8 1 48 0x973107319631063197299621873157318631763157218621562176214731173147217321163146216321973007309630063097280623962006220620873057308630563076305720862056207620473017304720732046301630462016206320 (.X 40 0x13bc0015b80013b40015b00013ac0013a8002998002898002798002588002488002388002178002078001f78001d6c001c6c00156800136400156000103800135c001558001550000408001348001134001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.X 11 0x102001015b80015b0001568001560001550000b50200b24000a240002282002000 0 3 7 (.L 33 0x13b40013a80013640027b42027980024a82024880007643007140028980025880008140021a0202178001f94201f78001020301034002078001134002e802015b8001a44301568001560001134000f60200f34001038000e340004382004000003000 45 19) (.X 3 0x135c00035c3003000 46 21 17 (.L 15 0x13bc0013a80029bc2029980024a82024880028980025880021a0202178001f94201f78002078002e802015b80 47 19) (.L 19 0x13a80013640024a8202488000764300714002388000814001c8c201c6c001020301034001d6c000f34002c742015b000183c3015600015b80 42 19))) (.L 25 0x1568001560001550001168201134000f60200f34000b50200b24001034000c2400084020081400063020061400071400191c20136400135c00134800035c3003000001483001000002000 26 21)) = true ∧
    ckA 10 273 2 6 8 0 10 0 41 0x17204621632116310721173056205720073196210631063007301630162006200622072047217320472017215630473057308634763057218621562176217620872486207321173106239620462063204630 (.L 79 0x40c00241000048000047800070c20091c00139030064c000580300614002578302694002224001618002798000288200204000d58300d28000b9c300b28000168000c28001968201864001f3030187c001874001864001b74301b0400016800187c00187400187000185c00020000010000285c3015a000279800269400241000237030158c00155000235000222400215030212400048000187c000478001874000920001870001b0400020400016800186400185c00161800154400144400064c001200301238001044301038000f38000d28000c28000b2800091c00081c00061400040c0002000001000 3 4) = true ∧
    ckA 10 273 2 6 8 1 10 1 41 0x17204721963107301731973047209621562057207321473107310630972847301630462063201620062007208621872157217621732017300622972157308730763086317620862076315731962006239638 (.X 32 0xea0002778002630002530001e90002304000e88000c84002018001f18001e74000170000c6c000168000e64001858001758001654000c50000c4c00123c00113c00103c000e34000c2c000a2000092000071000061400040c0001080001000 5 6 24 (.L 30 0x2530000c84000c2c002630000d94300e3400128420123c00112c20113c000798200710000e6400103c00040c000a64300a20002740202778001d0c201e74000920001e90002324302304001c902001700001080005082006140 12 37) (.L 19 0xc6c000c50000c4c00253000186c30185800155030165400284c300ea0000d94300e34001758000e8800205c302018001f88301f180006140 27 12)) = true ∧
    ckA 10 273 2 6 1 0 5 1 39 0x73196310725962157318631763197218721572986217621473117317321973007309630062206300623962087305730863056307630572086205620762047301730472073204630163046206320 (.X 38 0x145800144c00149400148c001c8c201c6c00129800149400147c00129000148c002280002180001e7c201e6c001d6c001c6c001a6000196000125c001458001254000f3400144c001244001030000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 2 7 (.L 33 0x1494001458002194202180000658300610002280000710001a88201a60000f1c300f3000196000103000266420129800174030125c001254001244001030000e54200e30000a44200a20000f34000d300009200003342003000001242001000002000 37 20) (.L 21 0x125c00125400124400105c201030000e54200e30000a44200a20000f30000b2000073c20071000052c20051000061000161820145800144c00024c3002000 23 18)) = true ∧
    ckA 10 273 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_221_1e_5l : ckA 9 17 2 6 1 0 5 1 33 0x73107255731863176318721572986217621473117317321073006220630062387305730863056307630572086205620762047301730472073204630163046206320 (.X 36 0x135000134800137400136400196000118000137400136c00117c001364001e70001d70001b60001a60001960001754001654001140001350001138000f34001348001128001030000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 2 7 (.L 29 0x1374001350001d70000650300610001e70000710001778201754000f1c300f30001654001030002058201180001140001138001128001030000e30000a20000f34000d300009200003342003000001242001000002000 29 19) (.L 18 0x1140001138001128001030000e30000a20000f30000b2000073c20071000052c2005100006100014182013500013480002483002000 16 17)) = true := g_14.1
lemma c_221_1l_5e : ckA 9 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := g_14.2.1
lemma c_221_5e_9l : ckA 9 17 2 6 5 0 9 1 36 0x63187290721862156217621073117314725172173211631462163210730063006230622062057308630563076305720862056207620473017304720732046301630462016206320 (.X 37 0x133c00132c00138c001384001a84301a6400137400138c001288001384001280002078001f78001c74301c64001b64001a6400185800175800125400133c00125000132c001244001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 27 0x1280001254001250002078000754300714000350300300001f7800081400040000177c201758001020301034000e10300e34001858000f3400236020138c00133c00132c000b24000a240002282002000 32 18) (.L 20 0x133c00132c000f34000b24001034000c2400084020081400063020061400071400151c2012540012500012440003503003000001443001000002000 15 19)) = true := g_14.2.2.1
lemma c_221_5l_9e : ckA 9 17 2 6 5 1 9 0 3 0x872557297621 (.L 2 0x2000001000 0 2) = true := g_14.2.2.2.1
lemma c_222_1e_0e : ckA 10 273 2 6 1 0 0 0 46 0x1731963186205720573007248730063047319621732147211631562186214720632146210620762056201630162076215721863057318631763106220730173063204630462073204730063107250731973096209630062376305630 (.X 37 0x23b4002c40002b68001aa80029040010a000019c001098002394001090002388001d84002058001f58001e28001d7000106c001a64001834001734000d3000165400015000134400124400103c000a38000d2c000c2c000a240008080007080006080005080004080003080001000 11 13 13 (.L 25 0x408000508000308002b10202b6800271420019c00140c200150001aa8002904001ea8201e280009a4200a24000a38000f3820103c00109800106c00189830183400176c301734000d2c0 2 4) (.X 11 0x30b34100808000608000508000308000408002b10202b68001a64000b64200d2c0 45 35 6 (.L 25 0x50800030800271420019c00140c2001500029040009a4200a24000a38000f3820103c002c400010900012b0201244001f90201f5800134400165400254c2023940022542023880023b40 2 5) (.L 27 0x109000103c001098001f90201f58000e3c300a38001898301834002058000a24000d30001c80201d70002924302904000030300100001d84000150000884200808000350300308000608002d183023b40 36 16))) = true := g_14.2.2.2.2.1
lemma c_222_1l_0l : ckA 10 273 2 6 1 1 0 1 41 0x97310731963196218731573186317631972187218621762147311731572147211729732107309630062206300623962057308630563076309720872086207620473017305720472017287320463016306320 (.X 50 0x145800144c0014a000129c001498001494001e94201e74001254001244000a44200a240014a000129c001498001480001b60001494002484002384002284001f80201f74001a74001e74001c5c001b5c00196820195c00185c00145800125400144c001230000710001244001034000f34000e34000b30200b24000624000a2400080c00070c00051820050c00040c0002000001000 39 18 13 (.L 12 0x14a00014980024a0202484002298202284002384001c8c201c5c001b5c00276c20129c0 40 20) (.L 16 0x145800144c00075830070c00014c30010000080c000200001020301034000e08300e34000f3400153c30125400129c0 22 20)) = true := g_14.2.2.2.2.2.1
lemma c_222_0e_2e : ckA 10 273 2 6 0 0 2 0 41 0x7310631072196215721862156217621173147211721732116314621632197300730963006349720072406239620062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x13a000139c001398001194002484002384002284002074001f74001e74001c68001b6800136400116000135c001158001354001150001348001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 19 0x136400135c001354001348000f64200f30000d5c200d30000b54200b1c00094820091c000e30000a1c00063820060c00042820040c00050c0 25 19) (.L 30 0x13a000139800139c0013480020a0302074001e98301e74001c9c301c6800094820091c001f74001b6800081c00247c30248400226c30228400022020020000238400010000258c30119400100420114000116000056030050c0 40 19)) = true := g_14.2.2.2.2.2.2.1
lemma c_222_0l_2l : ckA 10 273 2 6 0 1 2 1 39 0x73196319721962157318631763187215721862176214731173147217321973006220730062396208730573096308630763097208720862076204730173057204720172873205630463016386320 (.L 66 0x169400169000168c001654002194202180001f90201f70001d8c201d70000854300810002280001e70000910001b88201b60001978201960001124301138001a6000123800266820149800174830145c00144c000b4c200b2800149800169400169000168c002280002180001f70001e70001d70001b60001a6000196000145c00165400144000110c00143400081400144c001238001138000f40200f38000338000c34200c28000728000b2800091000081000061c20061000051000020c2002000001000 37 22) = true := g_14.2.2.2.2.2.2.2.1
lemma c_222_5e_4e : ckA 10 273 2 6 5 0 4 0 37 0x631072196218621562176210731173147251721732116314621632196300630072006239620062206208630563076308620562076200730173047241720732046301630462016206320 (.X 42 0x135800134800114000139000138c001188001b8c301b6800115400115000065030061400137800139000138c00118800217c00207c001d78301d68001c68001b6800195c00185c001124001358001154001150001348001140000f34000e34000c28000b280008243008140007140006140004000003000002000001000 0 2 13 (.L 24 0x118800115400218820217c00035430030000207c00040000188020185c000e10300e3400195c000f3400246420139000163c301358001348000c48200c28000b2800022c2002000 34 17) (.L 7 0x11540011400003543003000001403001000002000 21 17)) = true := g_14.2.2.2.2.2.2.2.2.1
lemma c_222_5l_4l : ckA 10 273 2 6 5 1 4 1 37 0x731963196215731863176319721872157298621762147311731732197300730963006220630062396208730573086305630763097208720572886207620473017307320463016306320 (.X 42 0x135400134800119000138c001388001b88201b6800115800115000114000074020071800119000138c00137800138800217c00207c001d78201d68001c68001b6800195c00185c001158001354001150001348001128001140000f2c000e2c000d2c000c2c00092820091800081800071800050c00040c0002000001000 3 4 7 (.L 10 0x1158001150000f58200f2c000d50200d2c000e2c00053820050c00040c0 22 17) (.L 21 0x119000115000189030185c000d50200d2c00195c000c2c00216430217c00023020020000207c00010000238030138c00120420134800135400045430040c0 36 17)) = true := g_14.2.2.2.2.2.2.2.2.2.1
lemma c_222_4e_6e : ckA 10 273 2 6 4 0 6 0 29 0x7310631072196210623062157218621562176211731472117217321163146211621632106300622072007301730472417207320463416306320 (.L 50 0x187000186800186c00185c00127030123c00106830103c000e6c300e2c000c5c300c2c00113c000d2c00164430164c00143430144c00154c00195430096400092800092000042030040c00012830010000187000186c00186800096400185c00164c00154c00144c00123c00113c00103c000e2c000d2c000c2c00091c00092800092000061c30060c00050c00040c0002000001000 28 24) = true := g_14.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_4l_6l : ckA 10 273 2 6 4 1 6 1 34 0x731963197219621573186317631872157218621762147311731472173219730062207300623962087305730963086305638763097208720572886207620473017307320 (.L 59 0x118000117c001178001140001c80201c6c001a7c201a5c00187820185c000140300100001d6c00195c00020000167420164c00146420144c000c08300c2000154c000d20002154200f84001234300f48000f3800043820040c000f8400118000117c001178001d6c001c6c001a5c00195c00185c00164c00154c00144c000f48001140000f2c000c24000f1c000f38000d20000c20000a2c200a2000092000061c20060c00050c00040c0002000001000 32 17) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_9e_8e : ckA 10 273 2 6 9 0 8 0 41 0x7310631072196210621872557218621562176211731472117217321163146211621632107309630063006220720062396208630563076308724572086205620762017304720172073204630163046206320 (.X 60 0x119c0011900011540011400013940013500011a0001198001358001348001ea0301e6c001c98301c6c000758300710000548300510001d6c00061000227430227c00207c000b18300b200009200011a000119c00119800139400238400119000237c00227c00217c00207c001e6c001d6c001c6c001a5c00195c00185c001358001154001350001348001140000c28000f34000e34000c20000b20000a200009200007100006100005100003000002000001000 23 25 12 (.L 7 0x119c001190001a9c301a5c00189030185c00195c0 39 17) (.L 21 0x1154001140000f54200f34000a40200a20000e3400092000033820030000012420010000020000140820135000139400219420217c00207c00198020195c0 21 17)) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_9l_8l : ckA 10 273 2 6 9 1 8 1 48 0x973107319631063197299621873157318631763157218621562176214731173147217321163146216321973007309630063097280623962006220620873057308630563076305720862056207620473017304720732046301630462016206320 (.X 40 0x13bc0015b80013b40015b00013ac0013a8002998002898002798002588002488002388002178002078001f78001d6c001c6c00156800136400156000103800135c001558001550000408001348001134001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.X 11 0x102001015b80015b0001568001560001550000b50200b24000a240002282002000 0 3 7 (.L 33 0x13b40013a80013640027b42027980024a82024880007643007140028980025880008140021a0202178001f94201f78001020301034002078001134002e802015b8001a44301568001560001134000f60200f34001038000e340004382004000003000 45 19) (.X 3 0x135c00035c3003000 46 21 17 (.L 15 0x13bc0013a80029bc2029980024a82024880028980025880021a0202178001f94201f78002078002e802015b80 47 19) (.L 19 0x13a80013640024a8202488000764300714002388000814001c8c201c6c001020301034001d6c000f34002c742015b000183c3015600015b80 42 19))) (.L 25 0x1568001560001550001168201134000f60200f34000b50200b24001034000c2400084020081400063020061400071400191c20136400135c00134800035c3003000001483001000002000 26 21)) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_8e_10e : ckA 10 273 2 6 8 0 10 0 41 0x17204621632116310721173056205720073196210631063007301630162006200622072047217320472017215630473057308634763057218621562176217620872486207321173106239620462063204630 (.L 79 0x40c00241000048000047800070c20091c00139030064c000580300614002578302694002224001618002798000288200204000d58300d28000b9c300b28000168000c28001968201864001f3030187c001874001864001b74301b0400016800187c00187400187000185c00020000010000285c3015a000279800269400241000237030158c00155000235000222400215030212400048000187c000478001874000920001870001b0400020400016800186400185c00161800154400144400064c001200301238001044301038000f38000d28000c28000b2800091c00081c00061400040c0002000001000 3 4) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_8l_10l : ckA 10 273 2 6 8 1 10 1 41 0x17204721963107301731973047209621562057207321473107310630972847301630462063201620062007208621872157217621732017300622972157308730763086317620862076315731962006239638 (.X 32 0xea0002778002630002530001e90002304000e88000c84002018001f18001e74000170000c6c000168000e64001858001758001654000c50000c4c00123c00113c00103c000e34000c2c000a2000092000071000061400040c0001080001000 5 6 24 (.L 30 0x2530000c84000c2c002630000d94300e3400128420123c00112c20113c000798200710000e6400103c00040c000a64300a20002740202778001d0c201e74000920001e90002324302304001c902001700001080005082006140 12 37) (.L 19 0xc6c000c50000c4c00253000186c30185800155030165400284c300ea0000d94300e34001758000e8800205c302018001f88301f180006140 27 12)) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_1e_5l : ckA 10 273 2 6 1 0 5 1 39 0x73196310725962157318631763197218721572986217621473117317321973007309630062206300623962087305730863056307630572086205620762047301730472073204630163046206320 (.X 38 0x145800144c00149400148c001c8c201c6c00129800149400147c00129000148c002280002180001e7c201e6c001d6c001c6c001a6000196000125c001458001254000f3400144c001244001030000f30000e30000d30000b20000a200009200007100006100005100003000002000001000 0 2 7 (.L 33 0x1494001458002194202180000658300610002280000710001a88201a60000f1c300f3000196000103000266420129800174030125c001254001244001030000e54200e30000a44200a20000f34000d300009200003342003000001242001000002000 37 20) (.L 21 0x125c00125400124400105c201030000e54200e30000a44200a20000f30000b2000073c20071000052c20051000061000161820145800144c00024c3002000 23 18)) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_1l_5e : ckA 10 273 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_15 :
    ckA 10 273 2 6 5 0 9 1 39 0x63197290721962186215621762107311731472517217321163146216321073096300630062396200622062057308630563076305720862056207620473017304720732046301630462016206320 (.X 37 0x145800144c001498001490001c90301c6c00147c00149800129400149000128c002280002180001e7c301e6c001d6c001c6c001a6000196000125c00145800125400144c001244001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 30 0x128c00125c00125400228c20228000075c300714000354300300002180000814000400001984201960001020301034000e10300e34001a60000f3400266820149800163c30145800144c000b4c200b24000a240002282002000 35 18) (.L 22 0x145800144c000f58200f34000b4c200b24001034000c2400084020081400063020061400071400171c20125c0012540012440003543003000001443001000002000 22 20)) = true ∧
    ckA 10 273 2 6 5 1 9 0 3 0x872557297621 (.L 2 0x2000001000 0 2) = true := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

lemma c_222_5e_9l : ckA 10 273 2 6 5 0 9 1 39 0x63197290721962186215621762107311731472517217321163146216321073096300630062396200622062057308630563076305720862056207620473017304720732046301630462016206320 (.X 37 0x145800144c001498001490001c90301c6c00147c00149800129400149000128c002280002180001e7c301e6c001d6c001c6c001a6000196000125c00145800125400144c001244001034000f34000e34000c24000b24000a240008140007140006140004000003000002000001000 0 2 13 (.L 30 0x128c00125c00125400228c20228000075c300714000354300300002180000814000400001984201960001020301034000e10300e34001a60000f3400266820149800163c30145800144c000b4c200b24000a240002282002000 35 18) (.L 22 0x145800144c000f58200f34000b4c200b24001034000c2400084020081400063020061400071400171c20125c0012540012440003543003000001443001000002000 22 20)) = true := g_15.1
lemma c_222_5l_9e : ckA 10 273 2 6 5 1 9 0 3 0x872557297621 (.L 2 0x2000001000 0 2) = true := g_15.2

def Ok (Z f A B x1 v1 x2 v2 : ℕ) : Prop := ∃ P Q T, ckA Z f A B x1 v1 x2 v2 P Q T = true

/-- One gap: the three classes of the gap are linked. -/
def Gp (O : ℕ → ℕ → ℕ → ℕ → Prop) (g : ℕ) : Prop :=
  (O (4 * g + 1) 0 (4 * g + 0) 0 ∧ O (4 * g + 1) 1 (4 * g + 0) 1) ∧
  (O (4 * g + 0) 0 (4 * g + 2) 0 ∧ O (4 * g + 0) 1 (4 * g + 2) 1)

/-- Two gaps have the same pattern. -/
def Lk (O : ℕ → ℕ → ℕ → ℕ → Prop) (g h : ℕ) : Prop :=
  O (4 * g + 1) 0 (4 * h + 1) 1 ∧ O (4 * g + 1) 1 (4 * h + 1) 0

section use
variable {O : ℕ → ℕ → ℕ → ℕ → Prop} {V : ℕ → ℕ} (h2 : ∀ x, V x < 2)
  (no : ∀ x1 v1 x2 v2, O x1 v1 x2 v2 → V x1 = v1 → V x2 = v2 → False)
include h2 no

lemma lk_use {g h : ℕ} (L : Lk O g h) : V (4 * g + 1) = V (4 * h + 1) := by
  have a := h2 (4 * g + 1)
  have b := h2 (4 * h + 1)
  have c := no _ _ _ _ L.1
  have d := no _ _ _ _ L.2
  by_contra e
  rcases (show V (4 * g + 1) = 0 ∨ V (4 * g + 1) = 1 by omega) with u | u
  · exact c u (by omega)
  · exact d u (by omega)

lemma ne_use {x y : ℕ} (a : O x 0 y 0) (b : O x 1 y 1) : V x + V y = 1 := by
  have a1 := h2 x
  have b1 := h2 y
  have c := no _ _ _ _ a
  have d := no _ _ _ _ b
  by_contra e
  rcases (show V x = 0 ∨ V x = 1 by omega) with u | u
  · exact c u (by omega)
  · exact d u (by omega)

/-- The values of a gap when the first one is `c`. -/
def Qv (V : ℕ → ℕ) (g c : ℕ) : Prop :=
  V (4 * g + 0 + 1) = c ∧ V (4 * g + 0 + 0) + c = 1 ∧ V (4 * g + 2 + 0) = c

lemma gp_use {g c : ℕ} (G : Gp O g) (hc : V (4 * g + 1) = c) : Qv V g c := by
  subst hc
  obtain ⟨⟨a1, a2⟩, ⟨c1, c2⟩⟩ := G
  have a : V (4 * g + 1) + V (4 * g + 0) = 1 := ne_use h2 no a1 a2
  have c : V (4 * g + 0) + V (4 * g + 2) = 1 := ne_use h2 no c1 c2
  refine ⟨rfl, ?_, ?_⟩
  · show V (4 * g + 0) + V (4 * g + 1) = 1
    omega
  · show V (4 * g + 2) = V (4 * g + 1)
    omega
end use

lemma e_001 : Gp (Ok 5 0 0 2) 2 :=
  ⟨⟨⟨_, _, _, c_001_9e_8e⟩, ⟨_, _, _, c_001_9l_8l⟩⟩, ⟨⟨_, _, _, c_001_8e_10e⟩, ⟨_, _, _, c_001_8l_10l⟩⟩⟩

lemma e_002 : Gp (Ok 6 16 0 2) 2 :=
  ⟨⟨⟨_, _, _, c_002_9e_8e⟩, ⟨_, _, _, c_002_9l_8l⟩⟩, ⟨⟨_, _, _, c_002_8e_10e⟩, ⟨_, _, _, c_002_8l_10l⟩⟩⟩

lemma e_010 : Gp (Ok 5 0 0 3) 1 :=
  ⟨⟨⟨_, _, _, c_010_5e_4e⟩, ⟨_, _, _, c_010_5l_4l⟩⟩, ⟨⟨_, _, _, c_010_4e_6e⟩, ⟨_, _, _, c_010_4l_6l⟩⟩⟩

lemma e_011 : Gp (Ok 6 0 0 3) 1 ∧ Gp (Ok 6 0 0 3) 2 ∧ Lk (Ok 6 0 0 3) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_011_5e_4e⟩, ⟨_, _, _, c_011_5l_4l⟩⟩, ⟨⟨_, _, _, c_011_4e_6e⟩, ⟨_, _, _, c_011_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_011_9e_8e⟩, ⟨_, _, _, c_011_9l_8l⟩⟩, ⟨⟨_, _, _, c_011_8e_10e⟩, ⟨_, _, _, c_011_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_011_5e_9l⟩, ⟨_, _, _, c_011_5l_9e⟩⟩⟩

lemma e_012 : Gp (Ok 7 32 0 3) 1 ∧ Gp (Ok 7 32 0 3) 2 ∧ Lk (Ok 7 32 0 3) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_012_5e_4e⟩, ⟨_, _, _, c_012_5l_4l⟩⟩, ⟨⟨_, _, _, c_012_4e_6e⟩, ⟨_, _, _, c_012_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_012_9e_8e⟩, ⟨_, _, _, c_012_9l_8l⟩⟩, ⟨⟨_, _, _, c_012_8e_10e⟩, ⟨_, _, _, c_012_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_012_5e_9l⟩, ⟨_, _, _, c_012_5l_9e⟩⟩⟩

lemma e_020 : Gp (Ok 6 4 0 4) 1 :=
  ⟨⟨⟨_, _, _, c_020_5e_4e⟩, ⟨_, _, _, c_020_5l_4l⟩⟩, ⟨⟨_, _, _, c_020_4e_6e⟩, ⟨_, _, _, c_020_4l_6l⟩⟩⟩

lemma e_021 : Gp (Ok 7 4 0 4) 1 ∧ Gp (Ok 7 4 0 4) 2 ∧ Lk (Ok 7 4 0 4) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_021_5e_4e⟩, ⟨_, _, _, c_021_5l_4l⟩⟩, ⟨⟨_, _, _, c_021_4e_6e⟩, ⟨_, _, _, c_021_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_021_9e_8e⟩, ⟨_, _, _, c_021_9l_8l⟩⟩, ⟨⟨_, _, _, c_021_8e_10e⟩, ⟨_, _, _, c_021_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_021_5e_9l⟩, ⟨_, _, _, c_021_5l_9e⟩⟩⟩

lemma e_022 : Gp (Ok 8 68 0 4) 1 ∧ Gp (Ok 8 68 0 4) 2 ∧ Lk (Ok 8 68 0 4) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_022_5e_4e⟩, ⟨_, _, _, c_022_5l_4l⟩⟩, ⟨⟨_, _, _, c_022_4e_6e⟩, ⟨_, _, _, c_022_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_022_9e_8e⟩, ⟨_, _, _, c_022_9l_8l⟩⟩, ⟨⟨_, _, _, c_022_8e_10e⟩, ⟨_, _, _, c_022_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_022_5e_9l⟩, ⟨_, _, _, c_022_5l_9e⟩⟩⟩

lemma e_100 : Gp (Ok 5 0 1 3) 0 :=
  ⟨⟨⟨_, _, _, c_100_1e_0e⟩, ⟨_, _, _, c_100_1l_0l⟩⟩, ⟨⟨_, _, _, c_100_0e_2e⟩, ⟨_, _, _, c_100_0l_2l⟩⟩⟩

lemma e_101 : Gp (Ok 6 0 1 3) 0 ∧ Gp (Ok 6 0 1 3) 2 ∧ Lk (Ok 6 0 1 3) 0 2 :=
  ⟨⟨⟨⟨_, _, _, c_101_1e_0e⟩, ⟨_, _, _, c_101_1l_0l⟩⟩, ⟨⟨_, _, _, c_101_0e_2e⟩, ⟨_, _, _, c_101_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_101_9e_8e⟩, ⟨_, _, _, c_101_9l_8l⟩⟩, ⟨⟨_, _, _, c_101_8e_10e⟩, ⟨_, _, _, c_101_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_101_1e_9l⟩, ⟨_, _, _, c_101_1l_9e⟩⟩⟩

lemma e_102 : Gp (Ok 7 32 1 3) 0 ∧ Gp (Ok 7 32 1 3) 2 ∧ Lk (Ok 7 32 1 3) 0 2 :=
  ⟨⟨⟨⟨_, _, _, c_102_1e_0e⟩, ⟨_, _, _, c_102_1l_0l⟩⟩, ⟨⟨_, _, _, c_102_0e_2e⟩, ⟨_, _, _, c_102_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_102_9e_8e⟩, ⟨_, _, _, c_102_9l_8l⟩⟩, ⟨⟨_, _, _, c_102_8e_10e⟩, ⟨_, _, _, c_102_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_102_1e_9l⟩, ⟨_, _, _, c_102_1l_9e⟩⟩⟩

lemma e_110 : Gp (Ok 6 0 1 4) 0 ∧ Gp (Ok 6 0 1 4) 1 ∧ Lk (Ok 6 0 1 4) 0 1 :=
  ⟨⟨⟨⟨_, _, _, c_110_1e_0e⟩, ⟨_, _, _, c_110_1l_0l⟩⟩, ⟨⟨_, _, _, c_110_0e_2e⟩, ⟨_, _, _, c_110_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_110_5e_4e⟩, ⟨_, _, _, c_110_5l_4l⟩⟩, ⟨⟨_, _, _, c_110_4e_6e⟩, ⟨_, _, _, c_110_4l_6l⟩⟩⟩,
    ⟨⟨_, _, _, c_110_1e_5l⟩, ⟨_, _, _, c_110_1l_5e⟩⟩⟩

lemma e_111 : Gp (Ok 7 0 1 4) 0 ∧ Gp (Ok 7 0 1 4) 1 ∧ Gp (Ok 7 0 1 4) 2 ∧ Lk (Ok 7 0 1 4) 0 1 ∧ Lk (Ok 7 0 1 4) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_111_1e_0e⟩, ⟨_, _, _, c_111_1l_0l⟩⟩, ⟨⟨_, _, _, c_111_0e_2e⟩, ⟨_, _, _, c_111_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_111_5e_4e⟩, ⟨_, _, _, c_111_5l_4l⟩⟩, ⟨⟨_, _, _, c_111_4e_6e⟩, ⟨_, _, _, c_111_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_111_9e_8e⟩, ⟨_, _, _, c_111_9l_8l⟩⟩, ⟨⟨_, _, _, c_111_8e_10e⟩, ⟨_, _, _, c_111_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_111_1e_5l⟩, ⟨_, _, _, c_111_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_111_5e_9l⟩, ⟨_, _, _, c_111_5l_9e⟩⟩⟩

lemma e_112 : Gp (Ok 8 64 1 4) 0 ∧ Gp (Ok 8 64 1 4) 1 ∧ Gp (Ok 8 64 1 4) 2 ∧ Lk (Ok 8 64 1 4) 0 1 ∧ Lk (Ok 8 64 1 4) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_112_1e_0e⟩, ⟨_, _, _, c_112_1l_0l⟩⟩, ⟨⟨_, _, _, c_112_0e_2e⟩, ⟨_, _, _, c_112_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_112_5e_4e⟩, ⟨_, _, _, c_112_5l_4l⟩⟩, ⟨⟨_, _, _, c_112_4e_6e⟩, ⟨_, _, _, c_112_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_112_9e_8e⟩, ⟨_, _, _, c_112_9l_8l⟩⟩, ⟨⟨_, _, _, c_112_8e_10e⟩, ⟨_, _, _, c_112_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_112_1e_5l⟩, ⟨_, _, _, c_112_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_112_5e_9l⟩, ⟨_, _, _, c_112_5l_9e⟩⟩⟩

lemma e_120 : Gp (Ok 7 8 1 5) 0 ∧ Gp (Ok 7 8 1 5) 1 ∧ Lk (Ok 7 8 1 5) 0 1 :=
  ⟨⟨⟨⟨_, _, _, c_120_1e_0e⟩, ⟨_, _, _, c_120_1l_0l⟩⟩, ⟨⟨_, _, _, c_120_0e_2e⟩, ⟨_, _, _, c_120_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_120_5e_4e⟩, ⟨_, _, _, c_120_5l_4l⟩⟩, ⟨⟨_, _, _, c_120_4e_6e⟩, ⟨_, _, _, c_120_4l_6l⟩⟩⟩,
    ⟨⟨_, _, _, c_120_1e_5l⟩, ⟨_, _, _, c_120_1l_5e⟩⟩⟩

lemma e_121 : Gp (Ok 8 8 1 5) 0 ∧ Gp (Ok 8 8 1 5) 1 ∧ Gp (Ok 8 8 1 5) 2 ∧ Lk (Ok 8 8 1 5) 0 1 ∧ Lk (Ok 8 8 1 5) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_121_1e_0e⟩, ⟨_, _, _, c_121_1l_0l⟩⟩, ⟨⟨_, _, _, c_121_0e_2e⟩, ⟨_, _, _, c_121_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_121_5e_4e⟩, ⟨_, _, _, c_121_5l_4l⟩⟩, ⟨⟨_, _, _, c_121_4e_6e⟩, ⟨_, _, _, c_121_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_121_9e_8e⟩, ⟨_, _, _, c_121_9l_8l⟩⟩, ⟨⟨_, _, _, c_121_8e_10e⟩, ⟨_, _, _, c_121_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_121_1e_5l⟩, ⟨_, _, _, c_121_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_121_5e_9l⟩, ⟨_, _, _, c_121_5l_9e⟩⟩⟩

lemma e_122 : Gp (Ok 9 136 1 5) 0 ∧ Gp (Ok 9 136 1 5) 1 ∧ Gp (Ok 9 136 1 5) 2 ∧ Lk (Ok 9 136 1 5) 0 1 ∧ Lk (Ok 9 136 1 5) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_122_1e_0e⟩, ⟨_, _, _, c_122_1l_0l⟩⟩, ⟨⟨_, _, _, c_122_0e_2e⟩, ⟨_, _, _, c_122_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_122_5e_4e⟩, ⟨_, _, _, c_122_5l_4l⟩⟩, ⟨⟨_, _, _, c_122_4e_6e⟩, ⟨_, _, _, c_122_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_122_9e_8e⟩, ⟨_, _, _, c_122_9l_8l⟩⟩, ⟨⟨_, _, _, c_122_8e_10e⟩, ⟨_, _, _, c_122_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_122_1e_5l⟩, ⟨_, _, _, c_122_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_122_5e_9l⟩, ⟨_, _, _, c_122_5l_9e⟩⟩⟩

lemma e_200 : Gp (Ok 6 1 2 4) 0 :=
  ⟨⟨⟨_, _, _, c_200_1e_0e⟩, ⟨_, _, _, c_200_1l_0l⟩⟩, ⟨⟨_, _, _, c_200_0e_2e⟩, ⟨_, _, _, c_200_0l_2l⟩⟩⟩

lemma e_201 : Gp (Ok 7 1 2 4) 0 ∧ Gp (Ok 7 1 2 4) 2 ∧ Lk (Ok 7 1 2 4) 0 2 :=
  ⟨⟨⟨⟨_, _, _, c_201_1e_0e⟩, ⟨_, _, _, c_201_1l_0l⟩⟩, ⟨⟨_, _, _, c_201_0e_2e⟩, ⟨_, _, _, c_201_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_201_9e_8e⟩, ⟨_, _, _, c_201_9l_8l⟩⟩, ⟨⟨_, _, _, c_201_8e_10e⟩, ⟨_, _, _, c_201_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_201_1e_9l⟩, ⟨_, _, _, c_201_1l_9e⟩⟩⟩

lemma e_202 : Gp (Ok 8 65 2 4) 0 ∧ Gp (Ok 8 65 2 4) 2 ∧ Lk (Ok 8 65 2 4) 0 2 :=
  ⟨⟨⟨⟨_, _, _, c_202_1e_0e⟩, ⟨_, _, _, c_202_1l_0l⟩⟩, ⟨⟨_, _, _, c_202_0e_2e⟩, ⟨_, _, _, c_202_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_202_9e_8e⟩, ⟨_, _, _, c_202_9l_8l⟩⟩, ⟨⟨_, _, _, c_202_8e_10e⟩, ⟨_, _, _, c_202_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_202_1e_9l⟩, ⟨_, _, _, c_202_1l_9e⟩⟩⟩

lemma e_210 : Gp (Ok 7 1 2 5) 0 ∧ Gp (Ok 7 1 2 5) 1 ∧ Lk (Ok 7 1 2 5) 0 1 :=
  ⟨⟨⟨⟨_, _, _, c_210_1e_0e⟩, ⟨_, _, _, c_210_1l_0l⟩⟩, ⟨⟨_, _, _, c_210_0e_2e⟩, ⟨_, _, _, c_210_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_210_5e_4e⟩, ⟨_, _, _, c_210_5l_4l⟩⟩, ⟨⟨_, _, _, c_210_4e_6e⟩, ⟨_, _, _, c_210_4l_6l⟩⟩⟩,
    ⟨⟨_, _, _, c_210_1e_5l⟩, ⟨_, _, _, c_210_1l_5e⟩⟩⟩

lemma e_211 : Gp (Ok 8 1 2 5) 0 ∧ Gp (Ok 8 1 2 5) 1 ∧ Gp (Ok 8 1 2 5) 2 ∧ Lk (Ok 8 1 2 5) 0 1 ∧ Lk (Ok 8 1 2 5) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_211_1e_0e⟩, ⟨_, _, _, c_211_1l_0l⟩⟩, ⟨⟨_, _, _, c_211_0e_2e⟩, ⟨_, _, _, c_211_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_211_5e_4e⟩, ⟨_, _, _, c_211_5l_4l⟩⟩, ⟨⟨_, _, _, c_211_4e_6e⟩, ⟨_, _, _, c_211_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_211_9e_8e⟩, ⟨_, _, _, c_211_9l_8l⟩⟩, ⟨⟨_, _, _, c_211_8e_10e⟩, ⟨_, _, _, c_211_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_211_1e_5l⟩, ⟨_, _, _, c_211_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_211_5e_9l⟩, ⟨_, _, _, c_211_5l_9e⟩⟩⟩

lemma e_212 : Gp (Ok 9 129 2 5) 0 ∧ Gp (Ok 9 129 2 5) 1 ∧ Gp (Ok 9 129 2 5) 2 ∧ Lk (Ok 9 129 2 5) 0 1 ∧ Lk (Ok 9 129 2 5) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_212_1e_0e⟩, ⟨_, _, _, c_212_1l_0l⟩⟩, ⟨⟨_, _, _, c_212_0e_2e⟩, ⟨_, _, _, c_212_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_212_5e_4e⟩, ⟨_, _, _, c_212_5l_4l⟩⟩, ⟨⟨_, _, _, c_212_4e_6e⟩, ⟨_, _, _, c_212_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_212_9e_8e⟩, ⟨_, _, _, c_212_9l_8l⟩⟩, ⟨⟨_, _, _, c_212_8e_10e⟩, ⟨_, _, _, c_212_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_212_1e_5l⟩, ⟨_, _, _, c_212_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_212_5e_9l⟩, ⟨_, _, _, c_212_5l_9e⟩⟩⟩

lemma e_220 : Gp (Ok 8 17 2 6) 0 ∧ Gp (Ok 8 17 2 6) 1 ∧ Lk (Ok 8 17 2 6) 0 1 :=
  ⟨⟨⟨⟨_, _, _, c_220_1e_0e⟩, ⟨_, _, _, c_220_1l_0l⟩⟩, ⟨⟨_, _, _, c_220_0e_2e⟩, ⟨_, _, _, c_220_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_220_5e_4e⟩, ⟨_, _, _, c_220_5l_4l⟩⟩, ⟨⟨_, _, _, c_220_4e_6e⟩, ⟨_, _, _, c_220_4l_6l⟩⟩⟩,
    ⟨⟨_, _, _, c_220_1e_5l⟩, ⟨_, _, _, c_220_1l_5e⟩⟩⟩

lemma e_221 : Gp (Ok 9 17 2 6) 0 ∧ Gp (Ok 9 17 2 6) 1 ∧ Gp (Ok 9 17 2 6) 2 ∧ Lk (Ok 9 17 2 6) 0 1 ∧ Lk (Ok 9 17 2 6) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_221_1e_0e⟩, ⟨_, _, _, c_221_1l_0l⟩⟩, ⟨⟨_, _, _, c_221_0e_2e⟩, ⟨_, _, _, c_221_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_221_5e_4e⟩, ⟨_, _, _, c_221_5l_4l⟩⟩, ⟨⟨_, _, _, c_221_4e_6e⟩, ⟨_, _, _, c_221_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_221_9e_8e⟩, ⟨_, _, _, c_221_9l_8l⟩⟩, ⟨⟨_, _, _, c_221_8e_10e⟩, ⟨_, _, _, c_221_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_221_1e_5l⟩, ⟨_, _, _, c_221_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_221_5e_9l⟩, ⟨_, _, _, c_221_5l_9e⟩⟩⟩

lemma e_222 : Gp (Ok 10 273 2 6) 0 ∧ Gp (Ok 10 273 2 6) 1 ∧ Gp (Ok 10 273 2 6) 2 ∧ Lk (Ok 10 273 2 6) 0 1 ∧ Lk (Ok 10 273 2 6) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_222_1e_0e⟩, ⟨_, _, _, c_222_1l_0l⟩⟩, ⟨⟨_, _, _, c_222_0e_2e⟩, ⟨_, _, _, c_222_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_222_5e_4e⟩, ⟨_, _, _, c_222_5l_4l⟩⟩, ⟨⟨_, _, _, c_222_4e_6e⟩, ⟨_, _, _, c_222_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_222_9e_8e⟩, ⟨_, _, _, c_222_9l_8l⟩⟩, ⟨⟨_, _, _, c_222_8e_10e⟩, ⟨_, _, _, c_222_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_222_1e_5l⟩, ⟨_, _, _, c_222_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_222_5e_9l⟩, ⟨_, _, _, c_222_5l_9e⟩⟩⟩

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro n N hn d b K W bd rev tri anti isl fit i j hij hj full x y hxy c1 c2
  classical
  have ev : ∀ s : Bool, decide ((if s = true then 1 else 0) % 2 = 1) = s := by decide
  let rg : ℕ → ℕ := fun k => if k < i then 0 else if k < j then 1 else 2
  let F : ℕ → ℕ → Bool → Fin N → Prop := fun k r s p => if r = 0 then Wc n (b p) s i (j + 1) k else s = false ∧ Wc n (b p) s (i + 1) j k
  let V : ℕ → ℕ := fun x => if ∃ k p, (k < n - 1 ∧ k ≠ i ∧ k ≠ i + 1 ∧ k ≠ j ∧ k ≠ j + 1) ∧ rg k = x / 4 ∧
    F k (x / 2 % 2) (decide (x % 2 = 1)) p ∧ b p (2 * k + 2) = b p (2 * k + 1) then 1 else 0
  have V2 : ∀ x, V x < 2 := by
    intro x; show (if _ then 1 else 0) < 2; split_ifs <;> omega
  have same : ∀ r s k l p q, (k < n - 1 ∧ k ≠ i ∧ k ≠ i + 1 ∧ k ≠ j ∧ k ≠ j + 1) →
      (l < n - 1 ∧ l ≠ i ∧ l ≠ i + 1 ∧ l ≠ j ∧ l ≠ j + 1) → rg k = rg l → F k r s p → F l r s q →
      b p (2 * k + 2) = b p (2 * k + 1) → b q (2 * l + 2) = b q (2 * l + 1) := by
    intro r s k l p q hk hl e hp hq h
    have g : (k < i ∧ l < i) ∨ (i + 1 < k ∧ i + 1 < l ∧ k < j ∧ l < j) ∨ (j + 1 < k ∧ j + 1 < l) := by
      simp only [rg] at e
      split_ifs at e <;> omega
    by_cases r0 : r = 0
    · simp only [F, if_pos r0] at hp hq
      rcases le_total k l with m | m
      · exact (c1 s k l p q m (by omega) hp hq).mp h
      · exact (c1 s l k q p m (by omega) hq hp).mpr h
    · simp only [F, if_neg r0] at hp hq
      obtain ⟨rfl, hp⟩ := hp
      replace hq := hq.2
      rcases le_total k l with m | m
      · exact (c2 k l p q m (by omega) hp hq).mp h
      · exact (c2 l k q p m (by omega) hq hp).mpr h
  have val : ∀ r s k p, r < 2 → (k < n - 1 ∧ k ≠ i ∧ k ≠ i + 1 ∧ k ≠ j ∧ k ≠ j + 1) → F k r s p →
      (b p (2 * k + 2) = b p (2 * k + 1) ↔ V (4 * rg k + 2 * r + (if s = true then 1 else 0)) = 1) := by
    intro r s k p hr hk hp
    have w : (if s = true then 1 else 0) < 2 := by split_ifs <;> omega
    have e1 : (4 * rg k + 2 * r + (if s = true then 1 else 0)) / 4 = rg k := by omega
    have e2 : (4 * rg k + 2 * r + (if s = true then 1 else 0)) / 2 % 2 = r := by omega
    have e3 : decide ((4 * rg k + 2 * r + (if s = true then 1 else 0)) % 2 = 1) = s := by
      rw [← ev s]
      refine decide_eq_decide.mpr ?_
      rw [ev s]; omega
    show _ ↔ (if _ then 1 else 0) = 1
    rw [e1, e2, e3]
    constructor
    · intro h
      exact if_pos ⟨k, p, hk, rfl, hp, h⟩
    · intro h
      split_ifs at h with c
      · obtain ⟨l, q, hl, e, hq, h'⟩ := c
        exact same r s l k q p hl hk e hq hp h'
  have hV : ∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (Wc n (b p) s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        V (4 * (if k < i then 0 else if k < j then 1 else 2) + 0 + (if s = true then 1 else 0)) = 1)) ∧
      (s = false → Wc n (b p) s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        V (4 * (if k < i then 0 else if k < j then 1 else 2) + 2 + (if s = true then 1 else 0)) = 1)) := by
    intro s k p h1 h2 h3 h4 h5
    exact ⟨fun h => val 0 s k p (by omega) ⟨h1, h2, h3, h4, h5⟩ h, fun hs h => val 1 s k p (by omega) ⟨h1, h2, h3, h4, h5⟩ ⟨hs, h⟩⟩
  clear_value V
  clear val same
  have key : ∃ c < 2, (0 < i → Qv V 0 c) ∧ (i + 2 < j → Qv V 1 c) ∧ (j + 2 < n - 1 → Qv V 2 c) := by
    have go : ∀ (l : List ℕ) (f A B : ℕ), (0 < l.length ∧ l.length ≤ 12) →
        (A + 1 < l.length ∧ B + 1 < l.length ∧ A + 1 < B) → Gd l f → l.getD 0 0 = 0 →
        l.getD (l.length - 1) 0 + 2 = n → (l.getD A 0 = i ∧ l.getD (A + 1) 0 = i + 1) →
        (l.getD B 0 = j ∧ l.getD (B + 1) 0 = j + 1) →
        ∀ x1 v1 x2 v2, Ok l.length f A B x1 v1 x2 v2 → V x1 = v1 → V x2 = v2 → False := by
      intro l f A B g1 g2 g3 g4 g5 g6 g7 x1 v1 x2 v2 g9 w1 w2
      obtain ⟨P, Q, T, g9⟩ := g9
      exact close (lay_of g1 g3 g4 g5) bd rev tri anti isl fit hij hj full hxy hV g2.1 g2.2.1 g6 g7 g2.2.2 w1 w2 g9
    clear bd rev tri anti isl fit full hxy hV c1 c2
    have o1 := gapO (show 0 ≤ i by omega)
    have o2 := gapO (show i + 2 ≤ j by omega)
    have o3 := gapO (show j + 2 ≤ n - 1 by omega)
    rcases o1 with o1 | o1 | o1 <;> rcases o2 with o2 | o2 | o2 <;> rcases o3 with o3 | o3 | o3
    · exfalso; omega
    · have no := go [i, i + 1, j, j + 1, j + 2] 0 0 2 (show 0 < 5 ∧ 5 ≤ 12 by decide)
        (show 0 + 1 < 5 ∧ 2 + 1 < 5 ∧ 0 + 1 < 2 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_001
      have G2 := E
      exact ⟨V (4 * 2 + 1), V2 _, fun h => by exfalso; omega, fun h => by exfalso; omega, fun _ => gp_use V2 no G2 rfl⟩
    · have no := go [i, i + 1, j, j + 1, j + 2, n - 2] 16 0 2 (show 0 < 6 ∧ 6 ≤ 12 by decide)
        (show 0 + 1 < 6 ∧ 2 + 1 < 6 ∧ 0 + 1 < 2 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_002
      have G2 := E
      exact ⟨V (4 * 2 + 1), V2 _, fun h => by exfalso; omega, fun h => by exfalso; omega, fun _ => gp_use V2 no G2 rfl⟩
    · have no := go [i, i + 1, i + 2, j, j + 1] 0 0 3 (show 0 < 5 ∧ 5 ≤ 12 by decide)
        (show 0 + 1 < 5 ∧ 3 + 1 < 5 ∧ 0 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_010
      have G1 := E
      exact ⟨V (4 * 1 + 1), V2 _, fun h => by exfalso; omega, fun _ => gp_use V2 no G1 rfl, fun h => by exfalso; omega⟩
    · have no := go [i, i + 1, i + 2, j, j + 1, j + 2] 0 0 3 (show 0 < 6 ∧ 6 ≤ 12 by decide)
        (show 0 + 1 < 6 ∧ 3 + 1 < 6 ∧ 0 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_011
      obtain ⟨G1, G2, L0⟩ := E
      exact ⟨V (4 * 1 + 1), V2 _, fun h => by exfalso; omega, fun _ => gp_use V2 no G1 rfl, fun _ => gp_use V2 no G2 (lk_use V2 no L0).symm⟩
    · have no := go [i, i + 1, i + 2, j, j + 1, j + 2, n - 2] 32 0 3 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 0 + 1 < 7 ∧ 3 + 1 < 7 ∧ 0 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_012
      obtain ⟨G1, G2, L0⟩ := E
      exact ⟨V (4 * 1 + 1), V2 _, fun h => by exfalso; omega, fun _ => gp_use V2 no G1 rfl, fun _ => gp_use V2 no G2 (lk_use V2 no L0).symm⟩
    · have no := go [i, i + 1, i + 2, j - 1, j, j + 1] 4 0 4 (show 0 < 6 ∧ 6 ≤ 12 by decide)
        (show 0 + 1 < 6 ∧ 4 + 1 < 6 ∧ 0 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_020
      have G1 := E
      exact ⟨V (4 * 1 + 1), V2 _, fun h => by exfalso; omega, fun _ => gp_use V2 no G1 rfl, fun h => by exfalso; omega⟩
    · have no := go [i, i + 1, i + 2, j - 1, j, j + 1, j + 2] 4 0 4 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 0 + 1 < 7 ∧ 4 + 1 < 7 ∧ 0 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_021
      obtain ⟨G1, G2, L0⟩ := E
      exact ⟨V (4 * 1 + 1), V2 _, fun h => by exfalso; omega, fun _ => gp_use V2 no G1 rfl, fun _ => gp_use V2 no G2 (lk_use V2 no L0).symm⟩
    · have no := go [i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] 68 0 4 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 0 + 1 < 8 ∧ 4 + 1 < 8 ∧ 0 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show i = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_022
      obtain ⟨G1, G2, L0⟩ := E
      exact ⟨V (4 * 1 + 1), V2 _, fun h => by exfalso; omega, fun _ => gp_use V2 no G1 rfl, fun _ => gp_use V2 no G2 (lk_use V2 no L0).symm⟩
    · have no := go [0, i, i + 1, j, j + 1] 0 1 3 (show 0 < 5 ∧ 5 ≤ 12 by decide)
        (show 1 + 1 < 5 ∧ 3 + 1 < 5 ∧ 1 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_100
      have G0 := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun h => by exfalso; omega, fun h => by exfalso; omega⟩
    · have no := go [0, i, i + 1, j, j + 1, j + 2] 0 1 3 (show 0 < 6 ∧ 6 ≤ 12 by decide)
        (show 1 + 1 < 6 ∧ 3 + 1 < 6 ∧ 1 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_101
      obtain ⟨G0, G2, L0⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun h => by exfalso; omega, fun _ => gp_use V2 no G2 (lk_use V2 no L0).symm⟩
    · have no := go [0, i, i + 1, j, j + 1, j + 2, n - 2] 32 1 3 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 1 + 1 < 7 ∧ 3 + 1 < 7 ∧ 1 + 1 < 3 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_102
      obtain ⟨G0, G2, L0⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun h => by exfalso; omega, fun _ => gp_use V2 no G2 (lk_use V2 no L0).symm⟩
    · have no := go [0, i, i + 1, i + 2, j, j + 1] 0 1 4 (show 0 < 6 ∧ 6 ≤ 12 by decide)
        (show 1 + 1 < 6 ∧ 4 + 1 < 6 ∧ 1 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_110
      obtain ⟨G0, G1, L0⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun h => by exfalso; omega⟩
    · have no := go [0, i, i + 1, i + 2, j, j + 1, j + 2] 0 1 4 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 1 + 1 < 7 ∧ 4 + 1 < 7 ∧ 1 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_111
      obtain ⟨G0, G1, G2, L0, L1⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun _ => gp_use V2 no G2 ((lk_use V2 no L1).symm.trans (lk_use V2 no L0).symm)⟩
    · have no := go [0, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] 64 1 4 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 1 + 1 < 8 ∧ 4 + 1 < 8 ∧ 1 + 1 < 4 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_112
      obtain ⟨G0, G1, G2, L0, L1⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun _ => gp_use V2 no G2 ((lk_use V2 no L1).symm.trans (lk_use V2 no L0).symm)⟩
    · have no := go [0, i, i + 1, i + 2, j - 1, j, j + 1] 8 1 5 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 1 + 1 < 7 ∧ 5 + 1 < 7 ∧ 1 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_120
      obtain ⟨G0, G1, L0⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun h => by exfalso; omega⟩
    · have no := go [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] 8 1 5 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 1 + 1 < 8 ∧ 5 + 1 < 8 ∧ 1 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_121
      obtain ⟨G0, G1, G2, L0, L1⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun _ => gp_use V2 no G2 ((lk_use V2 no L1).symm.trans (lk_use V2 no L0).symm)⟩
    · have no := go [0, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] 136 1 5 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 1 + 1 < 9 ∧ 5 + 1 < 9 ∧ 1 + 1 < 5 by decide)
        (⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_122
      obtain ⟨G0, G1, G2, L0, L1⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun _ => gp_use V2 no G2 ((lk_use V2 no L1).symm.trans (lk_use V2 no L0).symm)⟩
    · have no := go [0, i - 1, i, i + 1, j, j + 1] 1 2 4 (show 0 < 6 ∧ 6 ≤ 12 by decide)
        (show 2 + 1 < 6 ∧ 4 + 1 < 6 ∧ 2 + 1 < 4 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_200
      have G0 := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun h => by exfalso; omega, fun h => by exfalso; omega⟩
    · have no := go [0, i - 1, i, i + 1, j, j + 1, j + 2] 1 2 4 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 2 + 1 < 7 ∧ 4 + 1 < 7 ∧ 2 + 1 < 4 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_201
      obtain ⟨G0, G2, L0⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun h => by exfalso; omega, fun _ => gp_use V2 no G2 (lk_use V2 no L0).symm⟩
    · have no := go [0, i - 1, i, i + 1, j, j + 1, j + 2, n - 2] 65 2 4 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 2 + 1 < 8 ∧ 4 + 1 < 8 ∧ 2 + 1 < 4 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_202
      obtain ⟨G0, G2, L0⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun h => by exfalso; omega, fun _ => gp_use V2 no G2 (lk_use V2 no L0).symm⟩
    · have no := go [0, i - 1, i, i + 1, i + 2, j, j + 1] 1 2 5 (show 0 < 7 ∧ 7 ≤ 12 by decide)
        (show 2 + 1 < 7 ∧ 5 + 1 < 7 ∧ 2 + 1 < 5 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_210
      obtain ⟨G0, G1, L0⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun h => by exfalso; omega⟩
    · have no := go [0, i - 1, i, i + 1, i + 2, j, j + 1, j + 2] 1 2 5 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 2 + 1 < 8 ∧ 5 + 1 < 8 ∧ 2 + 1 < 5 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_211
      obtain ⟨G0, G1, G2, L0, L1⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun _ => gp_use V2 no G2 ((lk_use V2 no L1).symm.trans (lk_use V2 no L0).symm)⟩
    · have no := go [0, i - 1, i, i + 1, i + 2, j, j + 1, j + 2, n - 2] 129 2 5 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 2 + 1 < 9 ∧ 5 + 1 < 9 ∧ 2 + 1 < 5 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_212
      obtain ⟨G0, G1, G2, L0, L1⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun _ => gp_use V2 no G2 ((lk_use V2 no L1).symm.trans (lk_use V2 no L0).symm)⟩
    · have no := go [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1] 17 2 6 (show 0 < 8 ∧ 8 ≤ 12 by decide)
        (show 2 + 1 < 8 ∧ 6 + 1 < 8 ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 1 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_220
      obtain ⟨G0, G1, L0⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun h => by exfalso; omega⟩
    · have no := go [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2] 17 2 6 (show 0 < 9 ∧ 9 ≤ 12 by decide)
        (show 2 + 1 < 9 ∧ 6 + 1 < 9 ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show j + 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_221
      obtain ⟨G0, G1, G2, L0, L1⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun _ => gp_use V2 no G2 ((lk_use V2 no L1).symm.trans (lk_use V2 no L0).symm)⟩
    · have no := go [0, i - 1, i, i + 1, i + 2, j - 1, j, j + 1, j + 2, n - 2] 273 2 6 (show 0 < 10 ∧ 10 ≤ 12 by decide)
        (show 2 + 1 < 10 ∧ 6 + 1 < 10 ∧ 2 + 1 < 6 by decide)
        (⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩)
        (show 0 = 0 by omega) (show n - 2 + 2 = n by omega) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      have E := e_222
      obtain ⟨G0, G1, G2, L0, L1⟩ := E
      exact ⟨V (4 * 0 + 1), V2 _, fun _ => gp_use V2 no G0 rfl, fun _ => gp_use V2 no G1 (lk_use V2 no L0).symm, fun _ => gp_use V2 no G2 ((lk_use V2 no L1).symm.trans (lk_use V2 no L0).symm)⟩
  obtain ⟨c, hc, q0, q1, q2⟩ := key
  have fin : ∀ g, Qv V g c → (∀ s : Bool, (V (4 * g + 0 + (if s = true then 1 else 0)) = 1 ↔ s = decide (c = 1))) ∧
      (V (4 * g + 2 + 0) = 1 ↔ decide (c = 1) = true) := by
    rintro g ⟨a1, a2, a4⟩
    refine ⟨fun s => ?_, ?_⟩
    · rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> cases s
      · show (V (4 * g + 0 + 0) = 1 ↔ _)
        exact iff_of_true (by omega) (by decide)
      · show (V (4 * g + 0 + 1) = 1 ↔ _)
        exact iff_of_false (by omega) (by decide)
      · show (V (4 * g + 0 + 0) = 1 ↔ _)
        exact iff_of_false (by omega) (by decide)
      · show (V (4 * g + 0 + 1) = 1 ↔ _)
        exact iff_of_true (by omega) (by decide)
    · rw [a4, decide_eq_true_iff]
  refine ⟨decide (c = 1), fun s k p h1 h2 h3 h4 h5 => ?_⟩
  have Q : Qv V (if k < i then 0 else if k < j then 1 else 2) c := by
    split_ifs with e1 e2
    · exact q0 (by omega)
    · exact q1 (by omega)
    · exact q2 (by omega)
  have f := fin _ Q
  exact ⟨fun h => ((hV s k p h1 h2 h3 h4 h5).1 h).trans (f.1 s), fun h => ((hV false k p h1 h2 h3 h4 h5).2 rfl h).trans f.2⟩

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3.sol
