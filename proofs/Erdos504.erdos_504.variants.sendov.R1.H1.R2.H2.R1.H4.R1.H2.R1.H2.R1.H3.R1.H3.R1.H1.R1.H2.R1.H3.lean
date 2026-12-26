import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
   pairs of values (380 cases) are excluded by short propagation certificates (`Tr`).  The rules are the order rules, the chain
   rule for late changes, and the equal values in one class.  The kernel checks the certificates (`ck`, `ck_ok`).
4. The values that are left are the pattern of the statement (`gp_use`, `lk_use`).
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3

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
    {i j : ℕ} (hij : i + 1 < j) (hj : j < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ¬ Bx i j s u v k → ∃ x, Wc n (b x) s u v k) {x y : Fin N} {V : ℕ → ℕ}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (i < m) ^^ decide (j < m)) ∧
        b y (2 * m + 2) = !(decide (i < m) ^^ decide (j < m)))
    (hV : ∀ s k p, k < n - 1 → k ≠ i → k ≠ i + 1 → k ≠ j → k ≠ j + 1 →
      (Wc n (b p) s i (j + 1) k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        V (4 * (if k < i then 0 else if k < j then 1 else 2) + 0 + (if s = true then 1 else 0)) = 1)) ∧
      (Wc n (b p) s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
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
    ckA 5 0 0 2 9 0 8 0 14 0x32104210020302022101310142013201430531002100420043043200 (.L 29 0xd0c000a0c000c34000728000c2c000718000b08000200000300000918000b08000a0c000c34000c2c00092c000728000a10000b20000a0c0009180007180008180002040007140006140004000003000002000001000 3 13) = true ∧
    ckA 5 0 0 2 9 1 8 1 17 0x42104308420143092100020231003101421132113201210132004200321002034310 (.X 22 0x100800091800100400090400063800013c000e2c000d2c00082c000c2c000c10000228000b2800042800091c00081c00061400011400010c00040c0002000001000 7 8 12 (.X 2 0x82c00081c0 14 6 12 (.L 5 0x9040001140009180006140006380 1 9) (.L 11 0x100400010000010c00100800020000040c000228000428000b28000e2c0006380 1 16)) (.L 11 0xc2c000b28000c1000042800040c00010c00090400011400091c00071400081c0 11 12)) = true ∧
    ckA 5 0 0 2 9 0 11 0 7 0x4215321121010203310143053201 (.L 14 0x50c01420c10050800841410050c00040c00041400061400040800050800040c00020c0002000001000 3 5) = true ∧
    ckA 5 0 0 2 9 1 11 1 15 0x430942193100320032100202420132014300420042103101210143100203 (.X 19 0xa10000e24000a3000093000093400062c00052c000c2c000a0400092000031c00021c00081c0006000005000004000003000002000001000 7 8 13 (.L 13 0x400000100000600000500000a10000a0400062c00052c000a30000c2c00093000092000081c0 0 4) (.L 5 0x30000020000031c00021c00081c0 0 3)) = true ∧
    ckA 5 0 0 2 8 0 10 0 7 0x4214321021000202310043043200 (.L 14 0x50800841410050801430810050c00040c00041400051800040800050800040c00020c0002000001000 2 5) = true ∧
    ckA 5 0 0 2 8 1 10 1 16 0x3210320031002100420142114301020232113201421843084310420031010203 (.X 20 0xd3c000728000d38000c38000f0c000e08000b18000918000d20000c20000b20000a200009200007040006040005000004000003000002000001000 2 14 12 (.L 15 0xd20000a20000b20000920000d3c000728000b18000918000f0c000704000604000300000100000200000e080 8 13) (.L 5 0xd20000c20000d38000c38000e080 8 13)) = true ∧
    ckA 6 16 0 2 9 0 8 0 14 0x52005210020221000203310132014305320042004304421031003210 (.L 32 0x100000b04100100000a04100b00000b28000b00000a00000200000c08300c24000d24000434200510000a14000a04000100000b28000a14000d24000c24000b04000a0400050400092000072000051000071800050c00040c0002000001000 0 1) = true ∧
    ckA 6 16 0 2 9 1 8 1 22 0x5201530932114211421042003100321043103200210052003101531052105308020252114201320102032101 (.X 22 0x1514001414000224001324001348000e44000e3c00053c001030000f30000e3400052c000c2c000a0400090400080400011c00011800051000020c0002000001000 15 5 7 (.X 10 0x904000100000a04001028201030000c2c00151400052c00051000053c0 3 2 13 (.L 5 0x90400010000022400020000020c0 1 9) (.L 10 0x90400010000132400130000134800044830051000151400035420020c0 1 9)) (.L 12 0x11c000804000a0400111c200e44000d20200e34001028201030000e3c000f3000053c0 7 1)) = true ∧
    ckA 6 16 0 2 9 0 11 0 7 0x4215321121010203310143053201 (.L 14 0x20c00c50810050800841410050c00040c00041400061400040800050800040c00020c0002000001000 3 2) = true ∧
    ckA 6 16 0 2 9 1 11 1 20 0x52195309520142013101320121015310521053000203520043104210430042000202321032003100 (.X 19 0x34c00034800034400103800093c000e3c000934000e3400093000092c0009280009200007080006080005040004040003000002000001000 14 16 12 (.L 18 0x93000092c00092800092000073020070800062c2006080005282005040004202004040002000001000003000003440010442010380 12 9) (.L 5 0x93c000934000e3c000e340010380 15 9)) = true ∧
    ckA 6 16 0 2 8 0 10 0 7 0x4214321021000202310043043200 (.L 14 0x20c00c50810050801440810050c00040c00041400061400040800050800040c00020c0002000001000 3 2) = true ∧
    ckA 6 16 0 2 8 1 10 1 21 0x521152015310530852185200020342113211431032100202530131004200210032004201310143013201 (.X 20 0x724001424001324001238001138001038000f38000e08000d30000230000914000728000b280009200007100006100005100003000002000001000 4 6 12 (.L 5 0x7240009140007100005100006100 9 7) (.L 20 0x724001424001324000920000728000d50200d3000034c200300000120200100000b2800023000020000122c301238000e08000f3800063c2006100 9 7)) = true ∧
    ckA 5 0 0 3 5 0 4 0 14 0x23104301030231002300431043002301310141002404030324054101 (.L 19 0x91c000708000a24000808000834000d28000a2c000b30000630000b10000a2400091c00080800070800061400021400040c0002000001000 7 9) = true ∧
    ckA 5 0 0 3 5 1 4 1 14 0x24114311410024102310310003024301240941014310030343002408 (.L 22 0x920000324000720000308000b1c000b28000408000434000d30000324000c1c000b1c000328000b280009200007200007180006140004080003080001080001000 8 9) = true ∧
    ckA 5 0 0 3 5 0 7 0 11 0x41002400430003033101231503022300310041012405 (.L 14 0x4280004080003080009280004280009200003200007200007180007040006140004080003080001000 10 4) = true ∧
    ckA 5 0 0 3 5 1 7 1 11 0x41004301240924102400431043000303030223194311 (.L 15 0x50c00040c000714000610000728000a18000a0800090800092000071400061000050c00040c0002000001000 3 5) = true ∧
    ckA 5 0 0 3 4 0 6 0 11 0x31014101030324012301430103022314310041002404 (.L 13 0xa20000920000628000724000a200009200007140006140004140004040004080003080001000 8 10) = true ∧
    ckA 5 0 0 3 4 1 6 1 11 0x43112411410103022401430124084300030323184310 (.L 13 0x714000614000728000a2400062000092000022000071400061400020c00040c0002000001000 5 7) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_001_9e_8e : ckA 5 0 0 2 9 0 8 0 14 0x32104210020302022101310142013201430531002100420043043200 (.L 29 0xd0c000a0c000c34000728000c2c000718000b08000200000300000918000b08000a0c000c34000c2c00092c000728000a10000b20000a0c0009180007180008180002040007140006140004000003000002000001000 3 13) = true := g_0.1
lemma c_001_9l_8l : ckA 5 0 0 2 9 1 8 1 17 0x42104308420143092100020231003101421132113201210132004200321002034310 (.X 22 0x100800091800100400090400063800013c000e2c000d2c00082c000c2c000c10000228000b2800042800091c00081c00061400011400010c00040c0002000001000 7 8 12 (.X 2 0x82c00081c0 14 6 12 (.L 5 0x9040001140009180006140006380 1 9) (.L 11 0x100400010000010c00100800020000040c000228000428000b28000e2c0006380 1 16)) (.L 11 0xc2c000b28000c1000042800040c00010c00090400011400091c00071400081c0 11 12)) = true := g_0.2.1
lemma c_001_9e_11e : ckA 5 0 0 2 9 0 11 0 7 0x4215321121010203310143053201 (.L 14 0x50c01420c10050800841410050c00040c00041400061400040800050800040c00020c0002000001000 3 5) = true := g_0.2.2.1
lemma c_001_9l_11l : ckA 5 0 0 2 9 1 11 1 15 0x430942193100320032100202420132014300420042103101210143100203 (.X 19 0xa10000e24000a3000093000093400062c00052c000c2c000a0400092000031c00021c00081c0006000005000004000003000002000001000 7 8 13 (.L 13 0x400000100000600000500000a10000a0400062c00052c000a30000c2c00093000092000081c0 0 4) (.L 5 0x30000020000031c00021c00081c0 0 3)) = true := g_0.2.2.2.1
lemma c_001_8e_10e : ckA 5 0 0 2 8 0 10 0 7 0x4214321021000202310043043200 (.L 14 0x50800841410050801430810050c00040c00041400051800040800050800040c00020c0002000001000 2 5) = true := g_0.2.2.2.2.1
lemma c_001_8l_10l : ckA 5 0 0 2 8 1 10 1 16 0x3210320031002100420142114301020232113201421843084310420031010203 (.X 20 0xd3c000728000d38000c38000f0c000e08000b18000918000d20000c20000b20000a200009200007040006040005000004000003000002000001000 2 14 12 (.L 15 0xd20000a20000b20000920000d3c000728000b18000918000f0c000704000604000300000100000200000e080 8 13) (.L 5 0xd20000c20000d38000c38000e080 8 13)) = true := g_0.2.2.2.2.2.1
lemma c_002_9e_8e : ckA 6 16 0 2 9 0 8 0 14 0x52005210020221000203310132014305320042004304421031003210 (.L 32 0x100000b04100100000a04100b00000b28000b00000a00000200000c08300c24000d24000434200510000a14000a04000100000b28000a14000d24000c24000b04000a0400050400092000072000051000071800050c00040c0002000001000 0 1) = true := g_0.2.2.2.2.2.2.1
lemma c_002_9l_8l : ckA 6 16 0 2 9 1 8 1 22 0x5201530932114211421042003100321043103200210052003101531052105308020252114201320102032101 (.X 22 0x1514001414000224001324001348000e44000e3c00053c001030000f30000e3400052c000c2c000a0400090400080400011c00011800051000020c0002000001000 15 5 7 (.X 10 0x904000100000a04001028201030000c2c00151400052c00051000053c0 3 2 13 (.L 5 0x90400010000022400020000020c0 1 9) (.L 10 0x90400010000132400130000134800044830051000151400035420020c0 1 9)) (.L 12 0x11c000804000a0400111c200e44000d20200e34001028201030000e3c000f3000053c0 7 1)) = true := g_0.2.2.2.2.2.2.2.1
lemma c_002_9e_11e : ckA 6 16 0 2 9 0 11 0 7 0x4215321121010203310143053201 (.L 14 0x20c00c50810050800841410050c00040c00041400061400040800050800040c00020c0002000001000 3 2) = true := g_0.2.2.2.2.2.2.2.2.1
lemma c_002_9l_11l : ckA 6 16 0 2 9 1 11 1 20 0x52195309520142013101320121015310521053000203520043104210430042000202321032003100 (.X 19 0x34c00034800034400103800093c000e3c000934000e3400093000092c0009280009200007080006080005040004040003000002000001000 14 16 12 (.L 18 0x93000092c00092800092000073020070800062c2006080005282005040004202004040002000001000003000003440010442010380 12 9) (.L 5 0x93c000934000e3c000e340010380 15 9)) = true := g_0.2.2.2.2.2.2.2.2.2.1
lemma c_002_8e_10e : ckA 6 16 0 2 8 0 10 0 7 0x4214321021000202310043043200 (.L 14 0x20c00c50810050801440810050c00040c00041400061400040800050800040c00020c0002000001000 3 2) = true := g_0.2.2.2.2.2.2.2.2.2.2.1
lemma c_002_8l_10l : ckA 6 16 0 2 8 1 10 1 21 0x521152015310530852185200020342113211431032100202530131004200210032004201310143013201 (.X 20 0x724001424001324001238001138001038000f38000e08000d30000230000914000728000b280009200007100006100005100003000002000001000 4 6 12 (.L 5 0x7240009140007100005100006100 9 7) (.L 20 0x724001424001324000920000728000d50200d3000034c200300000120200100000b2800023000020000122c301238000e08000f3800063c2006100 9 7)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_5e_4e : ckA 5 0 0 3 5 0 4 0 14 0x23104301030231002300431043002301310141002404030324054101 (.L 19 0x91c000708000a24000808000834000d28000a2c000b30000630000b10000a2400091c00080800070800061400021400040c0002000001000 7 9) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_5l_4l : ckA 5 0 0 3 5 1 4 1 14 0x24114311410024102310310003024301240941014310030343002408 (.L 22 0x920000324000720000308000b1c000b28000408000434000d30000324000c1c000b1c000328000b280009200007200007180006140004080003080001080001000 8 9) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_5e_7e : ckA 5 0 0 3 5 0 7 0 11 0x41002400430003033101231503022300310041012405 (.L 14 0x4280004080003080009280004280009200003200007200007180007040006140004080003080001000 10 4) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_5l_7l : ckA 5 0 0 3 5 1 7 1 11 0x41004301240924102400431043000303030223194311 (.L 15 0x50c00040c000714000610000728000a18000a0800090800092000071400061000050c00040c0002000001000 3 5) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_4e_6e : ckA 5 0 0 3 4 0 6 0 11 0x31014101030324012301430103022314310041002404 (.L 13 0xa20000920000628000724000a200009200007140006140004140004040004080003080001000 8 10) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_4l_6l : ckA 5 0 0 3 4 1 6 1 11 0x43112411410103022401430124084300030323184310 (.L 13 0x714000614000728000a2400062000092000022000071400061400020c00040c0002000001000 5 7) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_1 :
    ckA 6 0 0 3 5 0 4 0 17 0x53104310231053004300230031002301310143010302530141002404030341012405 (.L 31 0x100800023400103c000c34000f38000c2c000e28000a2c000a18000614000714000a1800061400091c00103c001008000f38000e28000234000c34000c2c000a2c000418000a1800092000022000071400061400040c0002040001000 2 16) = true ∧
    ckA 6 0 0 3 5 1 4 1 21 0x531054102310030353005400410143112411430024083100531103025401530124094301431041002410 (.X 28 0x11c00091c00081c00120800025000115000024c00114c00122400113800114000113c00083400102c000f2c000e30000d30000b2800061c00011c00051c00091c00081c00060c00050c00040c0002000001000 0 2 9 (.L 5 0x115000114c00025000024c0002000 20 17) (.L 13 0x1150001138000250000e30001208000d3000122400083400091c00081c00011c0001000002000 20 17)) = true ∧
    ckA 6 0 0 3 5 0 7 0 12 0x530023153101240043002300410031000302030324054101 (.L 17 0x40c00050c00041800081400071800072000072c00022c000224000a2400081400071800041800050c00040c0002000001000 3 4) = true ∧
    ckA 6 0 0 3 5 1 7 1 18 0x241041005310431054105301531124000302540154004301240943112319030343005300 (.L 32 0x21c000200000f0800023400011c000100000f38000e34000a04001138001028001044000f38001138001024000930001028000f08000e34000234000c1800092c00042c000a0400092000062000021c00011c00061400040c0002000001000 7 2) = true ∧
    ckA 6 0 0 3 4 0 6 0 12 0x530123013101030343014101240123143100030224044100 (.L 17 0x620000920000614000a2400071400072800072c00022c000a2400062000092000071400061400020c00040c0002000001000 8 6) = true ∧
    ckA 6 0 0 3 4 1 6 1 20 0x24015310541043015401530103022318410043102410531154000303530043002408410143112411 (.L 41 0xb34000f34000e34000834000b2400103c001038000804000a2400104c00010000112800130800020000111800060800103c00104c001218001118000718001308000608001228001128000c28001038000f34000b34000e34000834000c24000b24000a2400080400071000061400041400040c0002000001000 13 11) = true ∧
    ckA 6 0 0 3 9 0 8 0 19 0x5310431041003101231003023100030341015300240054042300430053012301240154054301 (.L 41 0x1244000b48000e4400092c000e30000914000d30000614000434000e30000c18000400000434000d3000030000103400033c00061400102000092c000b4800091c000e44001244001034000b3c00033c000e30000d30000c18000404000b280002280009140008140007140006140004000003000002000001000 17 18) = true ∧
    ckA 6 0 0 3 9 1 8 1 24 0x310154085300540923012401430041012411230031004311531103035310231054104310241024004100030243015301 (.X 31 0x172800174c000a58000a40001240000a54000a24000e44001544000520000250001304001204001110000c3c00103c000e3400023400083400022c000c2c000a1c00051800091800081800071800050c00020c00040c0002000001000 6 5 9 (.X 15 0x20518101728000a40000a24000a54001544000e44000e3400083400023400022c00020000020c00050c0005180 0 1 16 (.L 7 0x1728000a4000174c0012400013040012040001000 10 23) (.L 12 0xa24000a4000091800103c000818000c3c000834000c2c00023400022c0002000001000 9 10)) (.L 13 0x23400020c000e3400040c000e44001110001544000a54000a24000a1c0009180007180005180 13 2)) = true ∧
    ckA 6 0 0 3 9 0 11 0 16 0x3101030323113100030241004311531541015405240143012300530024004300 (.L 27 0xc2c000b28000330000128000300000100000200000e08000e1c000714000510000330000e1c000e3c000d3c000e08000d24000c2c000128000b280009200007140006100005100003000002000001000 11 12) = true ∧
    ckA 6 0 0 3 9 1 11 1 19 0x2400540953192301540031012401410154105310410043102410430003035300430103025301 (.X 23 0x53800084800054800080400110400100400023c000d3c000230000a10000e10000910000d10000c2c00042c000a1c00091c00081800071800050c00040c0002000001000 0 2 15 (.L 7 0xd1000042c000d3c000c2c00023c0002300002000 4 13) (.L 15 0xe1000040c000a1000091000053800050c000a1c00091c0005480007180008480008180008040001000002000 4 14)) = true ∧
    ckA 6 0 0 3 8 0 10 0 16 0x5301410024000302310023100303430054044310531441012401430131012301 (.L 22 0x91000090400040c00010000020c00020000023c000f30000c38000e34000904000d20000c2c000b28000a1800091000081c00061400020c00040c0002000001000 4 9) = true ∧
    ckA 6 0 0 3 8 1 10 1 21 0x230043002400531131000302431124115401240153014301410043102410541053005408410153180303 (.X 25 0x113800131000051c000b0800135000105000134800084800113c000c3c00083c00103c000f28000e34000234000c24000b24000a240008180007180005000004000003000002000001000 0 4 6 (.L 8 0x103c00083c0010500008480013500013480013100004000 15 16) (.L 17 0x83c000c3c000f2800113c000818000c24000a24001138000718000b24000e3400051c000b080002340005000002000004000 15 8)) = true ∧
    ckA 6 0 0 3 5 0 9 1 19 0x2400430124104100530123014300530031012310230031004310531003025409030324054101 (.X 25 0x41c000f10000e10000f48000b30001230000e44000d44000918000f40000640000f10000e10000d28000c20000b08000a0800091c00041c00081c00061400021400040c0002000001000 5 6 15 (.L 10 0xf1000041c000f4800081c001230000c20000b30000b080002140006140 4 15) (.L 7 0x41c000f1000091c000f400009180006400006140 7 4)) = true ∧
    ckA 6 0 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true ∧
    ckA 7 32 0 3 5 0 4 0 20 0x53105300430053014310240463014100230023100302310043012301630063103101030341012405 (.L 32 0x50800040800121420114800131020133c00112c000f28000b20000a20000920000d24000c2400133c00114800112c001034200740000f28000e30000d24000c24000b20000a2000092000071800060c0005080004080003080001080001000 2 5) = true ∧
    ckA 7 32 0 3 5 1 4 1 28 0x4101241154106311641043115311231031000302241041006401540163015301240943014310531063106300530054002408430003036400 (.X 35 0x16c00015c00124c00124000011c00010000142400060400016c001668001b68000964001848000f4800015c00165400144c00124c001234000944001240001140000e3c200e28000c34200c28000b2800092000011c0005182005080004002004080003080001000 17 9 9 (.L 7 0x15c00011c00195c20096400081c2009200009440 23 1) (.L 15 0x16c00011c001b6800081c20092000166800142400165400144c00185430184800124c0012400011400009440 27 1)) = true ∧
    ckA 7 32 0 3 5 0 7 0 13 0x2300310053006300030341012405310123150302430041002400 (.L 18 0x10000030400020000032c000c2c000c0800022800032c000c2c0009283009200005200007200007180005100003040002000001000 0 1) = true ∧
    ckA 7 32 0 3 5 1 7 1 25 0x2400410003022410531054104310530043005400631153112319431163006310640003036410640154016301530124094301 (.L 41 0xa1c00081c00091c000718001128201044000f2020103c00142420144800131820134800184000154800185c00155c00165c00184000160c00185c00155c00165c00161400163800154800144800134800104400103c000d38200d2c000c2c000a1c00091c00081c00071800041420040000020c2002000001000 7 10) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_011_5e_4e : ckA 6 0 0 3 5 0 4 0 17 0x53104310231053004300230031002301310143010302530141002404030341012405 (.L 31 0x100800023400103c000c34000f38000c2c000e28000a2c000a18000614000714000a1800061400091c00103c001008000f38000e28000234000c34000c2c000a2c000418000a1800092000022000071400061400040c0002040001000 2 16) = true := g_1.1
lemma c_011_5l_4l : ckA 6 0 0 3 5 1 4 1 21 0x531054102310030353005400410143112411430024083100531103025401530124094301431041002410 (.X 28 0x11c00091c00081c00120800025000115000024c00114c00122400113800114000113c00083400102c000f2c000e30000d30000b2800061c00011c00051c00091c00081c00060c00050c00040c0002000001000 0 2 9 (.L 5 0x115000114c00025000024c0002000 20 17) (.L 13 0x1150001138000250000e30001208000d3000122400083400091c00081c00011c0001000002000 20 17)) = true := g_1.2.1
lemma c_011_5e_7e : ckA 6 0 0 3 5 0 7 0 12 0x530023153101240043002300410031000302030324054101 (.L 17 0x40c00050c00041800081400071800072000072c00022c000224000a2400081400071800041800050c00040c0002000001000 3 4) = true := g_1.2.2.1
lemma c_011_5l_7l : ckA 6 0 0 3 5 1 7 1 18 0x241041005310431054105301531124000302540154004301240943112319030343005300 (.L 32 0x21c000200000f0800023400011c000100000f38000e34000a04001138001028001044000f38001138001024000930001028000f08000e34000234000c1800092c00042c000a0400092000062000021c00011c00061400040c0002000001000 7 2) = true := g_1.2.2.2.1
lemma c_011_4e_6e : ckA 6 0 0 3 4 0 6 0 12 0x530123013101030343014101240123143100030224044100 (.L 17 0x620000920000614000a2400071400072800072c00022c000a2400062000092000071400061400020c00040c0002000001000 8 6) = true := g_1.2.2.2.2.1
lemma c_011_4l_6l : ckA 6 0 0 3 4 1 6 1 20 0x24015310541043015401530103022318410043102410531154000303530043002408410143112411 (.L 41 0xb34000f34000e34000834000b2400103c001038000804000a2400104c00010000112800130800020000111800060800103c00104c001218001118000718001308000608001228001128000c28001038000f34000b34000e34000834000c24000b24000a2400080400071000061400041400040c0002000001000 13 11) = true := g_1.2.2.2.2.2.1
lemma c_011_9e_8e : ckA 6 0 0 3 9 0 8 0 19 0x5310431041003101231003023100030341015300240054042300430053012301240154054301 (.L 41 0x1244000b48000e4400092c000e30000914000d30000614000434000e30000c18000400000434000d3000030000103400033c00061400102000092c000b4800091c000e44001244001034000b3c00033c000e30000d30000c18000404000b280002280009140008140007140006140004000003000002000001000 17 18) = true := g_1.2.2.2.2.2.2.1
lemma c_011_9l_8l : ckA 6 0 0 3 9 1 8 1 24 0x310154085300540923012401430041012411230031004311531103035310231054104310241024004100030243015301 (.X 31 0x172800174c000a58000a40001240000a54000a24000e44001544000520000250001304001204001110000c3c00103c000e3400023400083400022c000c2c000a1c00051800091800081800071800050c00020c00040c0002000001000 6 5 9 (.X 15 0x20518101728000a40000a24000a54001544000e44000e3400083400023400022c00020000020c00050c0005180 0 1 16 (.L 7 0x1728000a4000174c0012400013040012040001000 10 23) (.L 12 0xa24000a4000091800103c000818000c3c000834000c2c00023400022c0002000001000 9 10)) (.L 13 0x23400020c000e3400040c000e44001110001544000a54000a24000a1c0009180007180005180 13 2)) = true := g_1.2.2.2.2.2.2.2.1
lemma c_011_9e_11e : ckA 6 0 0 3 9 0 11 0 16 0x3101030323113100030241004311531541015405240143012300530024004300 (.L 27 0xc2c000b28000330000128000300000100000200000e08000e1c000714000510000330000e1c000e3c000d3c000e08000d24000c2c000128000b280009200007140006100005100003000002000001000 11 12) = true := g_1.2.2.2.2.2.2.2.2.1
lemma c_011_9l_11l : ckA 6 0 0 3 9 1 11 1 19 0x2400540953192301540031012401410154105310410043102410430003035300430103025301 (.X 23 0x53800084800054800080400110400100400023c000d3c000230000a10000e10000910000d10000c2c00042c000a1c00091c00081800071800050c00040c0002000001000 0 2 15 (.L 7 0xd1000042c000d3c000c2c00023c0002300002000 4 13) (.L 15 0xe1000040c000a1000091000053800050c000a1c00091c0005480007180008480008180008040001000002000 4 14)) = true := g_1.2.2.2.2.2.2.2.2.2.1
lemma c_011_8e_10e : ckA 6 0 0 3 8 0 10 0 16 0x5301410024000302310023100303430054044310531441012401430131012301 (.L 22 0x91000090400040c00010000020c00020000023c000f30000c38000e34000904000d20000c2c000b28000a1800091000081c00061400020c00040c0002000001000 4 9) = true := g_1.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_8l_10l : ckA 6 0 0 3 8 1 10 1 21 0x230043002400531131000302431124115401240153014301410043102410541053005408410153180303 (.X 25 0x113800131000051c000b0800135000105000134800084800113c000c3c00083c00103c000f28000e34000234000c24000b24000a240008180007180005000004000003000002000001000 0 4 6 (.L 8 0x103c00083c0010500008480013500013480013100004000 15 16) (.L 17 0x83c000c3c000f2800113c000818000c24000a24001138000718000b24000e3400051c000b080002340005000002000004000 15 8)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_5e_9l : ckA 6 0 0 3 5 0 9 1 19 0x2400430124104100530123014300530031012310230031004310531003025409030324054101 (.X 25 0x41c000f10000e10000f48000b30001230000e44000d44000918000f40000640000f10000e10000d28000c20000b08000a0800091c00041c00081c00061400021400040c0002000001000 5 6 15 (.L 10 0xf1000041c000f4800081c001230000c20000b30000b080002140006140 4 15) (.L 7 0x41c000f1000091c000f400009180006400006140 7 4)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_5l_9e : ckA 6 0 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_012_5e_4e : ckA 7 32 0 3 5 0 4 0 20 0x53105300430053014310240463014100230023100302310043012301630063103101030341012405 (.L 32 0x50800040800121420114800131020133c00112c000f28000b20000a20000920000d24000c2400133c00114800112c001034200740000f28000e30000d24000c24000b20000a2000092000071800060c0005080004080003080001080001000 2 5) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_012_5l_4l : ckA 7 32 0 3 5 1 4 1 28 0x4101241154106311641043115311231031000302241041006401540163015301240943014310531063106300530054002408430003036400 (.X 35 0x16c00015c00124c00124000011c00010000142400060400016c001668001b68000964001848000f4800015c00165400144c00124c001234000944001240001140000e3c200e28000c34200c28000b2800092000011c0005182005080004002004080003080001000 17 9 9 (.L 7 0x15c00011c00195c20096400081c2009200009440 23 1) (.L 15 0x16c00011c001b6800081c20092000166800142400165400144c00185430184800124c0012400011400009440 27 1)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_012_5e_7e : ckA 7 32 0 3 5 0 7 0 13 0x2300310053006300030341012405310123150302430041002400 (.L 18 0x10000030400020000032c000c2c000c0800022800032c000c2c0009283009200005200007200007180005100003040002000001000 0 1) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_012_5l_7l : ckA 7 32 0 3 5 1 7 1 25 0x2400410003022410531054104310530043005400631153112319431163006310640003036410640154016301530124094301 (.L 41 0xa1c00081c00091c000718001128201044000f2020103c00142420144800131820134800184000154800185c00155c00165c00184000160c00185c00155c00165c00161400163800154800144800134800104400103c000d38200d2c000c2c000a1c00091c00081c00071800041420040000020c2002000001000 7 10) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_2 :
    ckA 7 32 0 3 4 0 6 0 13 0x2301240143015301630131014101030341002404030223143100 (.L 15 0x714000614000c1c000b18000c28000b2800092800082430080800040800071400061400040c0002000001000 5 7) = true ∧
    ckA 7 32 0 3 4 1 6 1 27 0x641054014301530163116401630053006400540041006310531054104311531124104310231824110303240141014300240803026301 (.L 47 0x158000154000100000140000b58200c2c00195420186400170020185c001028000730000560000a24000710000510000d24000610000730000140001a34301a18000f1800056000186400185c00015800065000015400135020130c000648001148200344001028000e3c200e24000d24000a24000c2c000a200009200007100006100005100003080001000 22 1) = true ∧
    ckA 7 32 0 3 9 0 8 0 22 0x6300531031004310231031014101410003026301230024002301240103036310530143015405530043005404 (.L 43 0x1344001244001334001448000d30000650300718000530200510000754000910000254200204000940000b04001344000740000d3000071800075400073c00132c001334000e34001448001344001244000740000940000f20000e28000d30000204000b04000a0400051000091000081000071800050c00040c0002000001000 17 19) = true ∧
    ckA 7 32 0 3 9 1 8 1 29 0x63116409630153114311530143012411240141012311230131016410631064080303630054105310431053004300241024004100030223003100 (.X 31 0x27000026c000268001244001560001960001260001458001758001158000c4c00154c00144c000c40001240001140000c3c000c38000c34000c2c000a2000052000092000041800071800011800020c00050c00040c0002000001000 16 17 6 (.L 19 0x27000026800020c00197020196000176820175800050c00156000145800052000154c00144c000a20000c4c000f28300c3c000c400011400 28 2) (.X 9 0x4914010027000020c0002000002680017682017580011580011400 24 25 16 (.L 17 0xc3c000c38000c2c000a3c200a2000093820092000072c20071800052000041800050c00040c00020c0002700019702019600 15 12) (.L 16 0x20c00020000040c000100000418000118000718000b1c300c2c000c4c000c4000154c0012400015600012600019600 3 2))) = true ∧
    ckA 7 32 0 3 9 0 11 0 11 0x3034101230131012401540543012411231153154311 (.L 28 0x32400ca2410032800032402870c12470c10031c00c81c10032002000c10080000031c00081c000a1c000324000a24000918000320000220000a1c00021c00091c00081c0006100005100003000002000001000 9 3) = true ∧
    ckA 7 32 0 3 9 1 11 1 24 0x631964096301530143012401410123013101641063106400030363005410531043105400530043000302241024004100 (.X 23 0x35c00035800035400124c00144c00104c000b44001244000b3c00103c000b38000b34000b30000b2800091c00021c00081c0006100001100005100003000002000001000 19 20 15 (.L 20 0xb38000b34000b30000b2800093820091c00083420081c00063020061000052820051000021c00011000020000010000030000035400145420144c0 14 11) (.L 7 0xb44000b3c00124400103c00124c00104c00144c0 17 11)) = true ∧
    ckA 7 32 0 3 8 0 10 0 17 0x31004100410123100302630124015301430123010303310124005404430043105314 (.L 25 0xe18000614000a38000714000a20000720000920000b24300c2c001030000c3c001034000f10000a38000e18000d04000c2c000a200009200007200007140006140004080003080001000 6 14) = true ∧
    ckA 7 32 0 3 8 1 10 1 26 0x54104310241023002400240154016401410063013100631103026318640864104300530003036300531143015301431141012411 (.X 25 0x186400185c00115c00162400141000163c00115400095400140400044c001234001134001034000f34000e34000c1c000b1c00011c00072800092000071800021400040c0002000001000 8 9 16 (.L 23 0x1234001034000e3400113400134820044c00034020040c00053820021400115c00141000020000185c00140400010000186400011c000a643007280007180008182009200 13 18) (.L 7 0xf3400113400163c0011540016240009540009200 13 15)) = true ∧
    ckA 7 32 0 3 5 0 9 1 22 0x6300231024006301531003026409230131016310030324054101310023004310410024104300530043015301 (.X 27 0x84000054000124000004820010000152c000e0400085000065000034c00054c00084000054000124000064400103c000e34000b34000b30000b24000a2400031c00081c0006100005100003080001000 2 3 15 (.L 12 0x840000540000850000510000650000610000644000c44300b3000152c0002542003080 16 8) (.L 7 0x54000084000054c00081c00034c00031c0003080 16 5)) = true ∧
    ckA 7 32 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true ∧
    ckA 6 4 0 4 5 0 4 0 17 0x24002504510041002410340004025401340124014101540004035410341051012505 (.L 24 0x510000310000b1400030800102c201034000c08200d30000a34001034000a38000f38000d30000b14000a2400082400072020061c0006100003100005100001100003080001000 4 5) = true ∧
    ckA 6 4 0 4 5 1 4 1 17 0x25113511541151003410251035100402350954015101541041002410040335085400 (.L 24 0xc1400033020040c000508000424000934000608000640000f40300e3c000e24000424000b34000934000c14000a2c300a1400091c00081c00060800050800040c0002000001000 5 12) = true ∧
    ckA 6 4 0 4 5 0 7 0 13 0x3500040241002400340051002500540004034101241551012505 (.L 14 0x718000c18300530000b1c000b280009280008243005200007180005100001100003100003080001000 6 7) = true ∧
    ckA 6 4 0 4 5 1 7 1 13 0x3500250025105100540004033419541104023509540154103510 (.L 17 0x10000011c000a00200a2400081c000830000b30200b24000424000a2400081c00011c0004140006140004080003080001000 0 1) = true ∧
    ckA 6 4 0 4 4 0 6 0 13 0x2501350124013401540151014101040324144100040251002504 (.L 15 0x714000614000730000628000b30300b2000092830092000022000071400061400020c00040c0002040001000 5 7) = true ∧
    ckA 6 4 0 4 4 1 6 1 13 0x3511251135012501510154115401040254103418040335085400 (.L 15 0x714000614000730000a18000b30200b2000092820092000022000071400061400021000040c0002000001000 5 7) = true ∧
    ckA 7 4 0 4 5 0 4 0 20 0x24014101040364005101250554006401340024002410410054013401040225045100641034105410 (.L 30 0x520000920000c14000124300100000c1c00020000071800110800092000131820124c001244000f44001044001108000c14001034000f38000d2c000c1c000a2c200a2000052000092000071800050c00040c0002000001000 8 5) = true ∧
    ckA 7 4 0 4 5 1 4 1 24 0x241051012511251065006411410051000403640004025411351134106410651054003508541035106401650135095401 (.X 28 0xf58000f24000f2000133c000f5800115c000f24000f2000165400123000105000131c001234001134001034000334000f38000738000d08000c2c000a140009140008140007180005100003000002000001000 4 5 12 (.L 5 0xf24000f200009140008140005100 9 15) (.L 16 0xf58000f24001654000914000b54300c2c000a1400123000172820115c0012340011340010340010500004503005100 22 15)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_012_4e_6e : ckA 7 32 0 3 4 0 6 0 13 0x2301240143015301630131014101030341002404030223143100 (.L 15 0x714000614000c1c000b18000c28000b2800092800082430080800040800071400061400040c0002000001000 5 7) = true := g_2.1
lemma c_012_4l_6l : ckA 7 32 0 3 4 1 6 1 27 0x641054014301530163116401630053006400540041006310531054104311531124104310231824110303240141014300240803026301 (.L 47 0x158000154000100000140000b58200c2c00195420186400170020185c001028000730000560000a24000710000510000d24000610000730000140001a34301a18000f1800056000186400185c00015800065000015400135020130c000648001148200344001028000e3c200e24000d24000a24000c2c000a200009200007100006100005100003080001000 22 1) = true := g_2.2.1
lemma c_012_9e_8e : ckA 7 32 0 3 9 0 8 0 22 0x6300531031004310231031014101410003026301230024002301240103036310530143015405530043005404 (.L 43 0x1344001244001334001448000d30000650300718000530200510000754000910000254200204000940000b04001344000740000d3000071800075400073c00132c001334000e34001448001344001244000740000940000f20000e28000d30000204000b04000a0400051000091000081000071800050c00040c0002000001000 17 19) = true := g_2.2.2.1
lemma c_012_9l_8l : ckA 7 32 0 3 9 1 8 1 29 0x63116409630153114311530143012411240141012311230131016410631064080303630054105310431053004300241024004100030223003100 (.X 31 0x27000026c000268001244001560001960001260001458001758001158000c4c00154c00144c000c40001240001140000c3c000c38000c34000c2c000a2000052000092000041800071800011800020c00050c00040c0002000001000 16 17 6 (.L 19 0x27000026800020c00197020196000176820175800050c00156000145800052000154c00144c000a20000c4c000f28300c3c000c400011400 28 2) (.X 9 0x4914010027000020c0002000002680017682017580011580011400 24 25 16 (.L 17 0xc3c000c38000c2c000a3c200a2000093820092000072c20071800052000041800050c00040c00020c0002700019702019600 15 12) (.L 16 0x20c00020000040c000100000418000118000718000b1c300c2c000c4c000c4000154c0012400015600012600019600 3 2))) = true := g_2.2.2.2.1
lemma c_012_9e_11e : ckA 7 32 0 3 9 0 11 0 11 0x3034101230131012401540543012411231153154311 (.L 28 0x32400ca2410032800032402870c12470c10031c00c81c10032002000c10080000031c00081c000a1c000324000a24000918000320000220000a1c00021c00091c00081c0006100005100003000002000001000 9 3) = true := g_2.2.2.2.2.1
lemma c_012_9l_11l : ckA 7 32 0 3 9 1 11 1 24 0x631964096301530143012401410123013101641063106400030363005410531043105400530043000302241024004100 (.X 23 0x35c00035800035400124c00144c00104c000b44001244000b3c00103c000b38000b34000b30000b2800091c00021c00081c0006100001100005100003000002000001000 19 20 15 (.L 20 0xb38000b34000b30000b2800093820091c00083420081c00063020061000052820051000021c00011000020000010000030000035400145420144c0 14 11) (.L 7 0xb44000b3c00124400103c00124c00104c00144c0 17 11)) = true := g_2.2.2.2.2.2.1
lemma c_012_8e_10e : ckA 7 32 0 3 8 0 10 0 17 0x31004100410123100302630124015301430123010303310124005404430043105314 (.L 25 0xe18000614000a38000714000a20000720000920000b24300c2c001030000c3c001034000f10000a38000e18000d04000c2c000a200009200007200007140006140004080003080001000 6 14) = true := g_2.2.2.2.2.2.2.1
lemma c_012_8l_10l : ckA 7 32 0 3 8 1 10 1 26 0x54104310241023002400240154016401410063013100631103026318640864104300530003036300531143015301431141012411 (.X 25 0x186400185c00115c00162400141000163c00115400095400140400044c001234001134001034000f34000e34000c1c000b1c00011c00072800092000071800021400040c0002000001000 8 9 16 (.L 23 0x1234001034000e3400113400134820044c00034020040c00053820021400115c00141000020000185c00140400010000186400011c000a643007280007180008182009200 13 18) (.L 7 0xf3400113400163c0011540016240009540009200 13 15)) = true := g_2.2.2.2.2.2.2.2.1
lemma c_012_5e_9l : ckA 7 32 0 3 5 0 9 1 22 0x6300231024006301531003026409230131016310030324054101310023004310410024104300530043015301 (.X 27 0x84000054000124000004820010000152c000e0400085000065000034c00054c00084000054000124000064400103c000e34000b34000b30000b24000a2400031c00081c0006100005100003080001000 2 3 15 (.L 12 0x840000540000850000510000650000610000644000c44300b3000152c0002542003080 16 8) (.L 7 0x54000084000054c00081c00034c00031c0003080 16 5)) = true := g_2.2.2.2.2.2.2.2.2.1
lemma c_012_5l_9e : ckA 7 32 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true := g_2.2.2.2.2.2.2.2.2.2.1
lemma c_020_5e_4e : ckA 6 4 0 4 5 0 4 0 17 0x24002504510041002410340004025401340124014101540004035410341051012505 (.L 24 0x510000310000b1400030800102c201034000c08200d30000a34001034000a38000f38000d30000b14000a2400082400072020061c0006100003100005100001100003080001000 4 5) = true := g_2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_5l_4l : ckA 6 4 0 4 5 1 4 1 17 0x25113511541151003410251035100402350954015101541041002410040335085400 (.L 24 0xc1400033020040c000508000424000934000608000640000f40300e3c000e24000424000b34000934000c14000a2c300a1400091c00081c00060800050800040c0002000001000 5 12) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_5e_7e : ckA 6 4 0 4 5 0 7 0 13 0x3500040241002400340051002500540004034101241551012505 (.L 14 0x718000c18300530000b1c000b280009280008243005200007180005100001100003100003080001000 6 7) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_5l_7l : ckA 6 4 0 4 5 1 7 1 13 0x3500250025105100540004033419541104023509540154103510 (.L 17 0x10000011c000a00200a2400081c000830000b30200b24000424000a2400081c00011c0004140006140004080003080001000 0 1) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_4e_6e : ckA 6 4 0 4 4 0 6 0 13 0x2501350124013401540151014101040324144100040251002504 (.L 15 0x714000614000730000628000b30300b2000092830092000022000071400061400020c00040c0002040001000 5 7) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_4l_6l : ckA 6 4 0 4 4 1 6 1 13 0x3511251135012501510154115401040254103418040335085400 (.L 15 0x714000614000730000a18000b30200b2000092820092000022000071400061400021000040c0002000001000 5 7) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_021_5e_4e : ckA 7 4 0 4 5 0 4 0 20 0x24014101040364005101250554006401340024002410410054013401040225045100641034105410 (.L 30 0x520000920000c14000124300100000c1c00020000071800110800092000131820124c001244000f44001044001108000c14001034000f38000d2c000c1c000a2c200a2000052000092000071800050c00040c0002000001000 8 5) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_021_5l_4l : ckA 7 4 0 4 5 1 4 1 24 0x241051012511251065006411410051000403640004025411351134106410651054003508541035106401650135095401 (.X 28 0xf58000f24000f2000133c000f5800115c000f24000f2000165400123000105000131c001234001134001034000334000f38000738000d08000c2c000a140009140008140007180005100003000002000001000 4 5 12 (.L 5 0xf24000f200009140008140005100 9 15) (.L 16 0xf58000f24001654000914000b54300c2c000a1400123000172820115c0012340011340010340010500004503005100 22 15)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_3 :
    ckA 7 4 0 4 5 0 7 0 14 0x34005100250035005400640004020403410124154100240051012505 (.L 16 0x70c000308000c1c000d08300d24000c2c000a2c30092800092000081800060400070c0006140005100003080001000 3 7) = true ∧
    ckA 7 4 0 4 5 1 7 1 20 0x35002500251051006400540065006411040204036501640154013509541134196410651035105410 (.L 35 0xa08000200000a0c000300000100000a08000a0c001104201140000a3c000e3c000a34000e34000a0c00133800124c201240000b40001140000b24000a3c000e3c000a34000e34000b30000530000b20000a0800091c00081c0007180005100003000002000001000 2 10) = true ∧
    ckA 7 4 0 4 4 0 6 0 14 0x34012401410164014100241404020403250151015100250454013501 (.L 19 0x61000062c000510000c2c000014300100000d30300d04000c2c00062c000128000a1c00091c00092000070c0006100005100003080001000 4 6) = true ∧
    ckA 7 4 0 4 4 1 6 1 23 0x35115411641164106510250104036400650034185410351054003508510125116401350165015401040225105100 (.L 44 0x20000021800021000025000010000060c00040c001550000b04300c2c00050c00165400123000111420112000075820081c001240001020001654001340001240000f40000e40000218001550000250001330001230000d30001120001020000f28000e28000d2c000c2c000a2400081c00021000060c00050c00040c0002000001000 0 2) = true ∧
    ckA 7 4 0 4 9 0 8 0 24 0x240124004101341024104100510004025410040364105101340025003500640065045400250135016401650534015401 (.L 43 0x838000e34000818000f34000b18000f5000162c20125800135020124c001240001140000340000300000e34000100001704201754001258001538000838001128000f5000081c000308000e3000124c001240001140000340000f34000e34000c14000b180009283009180008180007180004143004000003000002000001000 14 8) = true ∧
    ckA 7 4 0 4 9 1 8 1 31 0x3500251165086400351124014101341065103510240024104100250025105100040354106410510125015411641164013501340154010402650954003400 (.X 30 0x31c001e04001d2c00016c001638000b38001c38001b38001a24001960000e6000173400163400153400034800144800134800033c00113c00103c000e30000d30000b280003200009200007100006100005100003080001000 4 7 19 (.X 5 0x34800033c00032000031c0007100 15 3 15 (.L 18 0x1b38000e30000b3800016c000d30001d2c000100001734001a74301a2400140020144800135c20134800092000034800032000033c0 14 27) (.L 13 0x1b38001638000e3000016c001634000d30001e0400153400117820113c00105420103c00033c0 14 27)) (.L 9 0xb38000e60000b280019600006283006100005643005100007100 14 11)) = true ∧
    ckA 7 4 0 4 9 0 11 0 20 0x34002500510041012400040241005101040364005400350024113411641554112501350165055401 (.L 28 0xe34001138000f3400114800133c301324000848300920000928000b28001324001148000b30001138000b40000740000f34000e34000c0c000b2800092800092000061c30061000051000020c3002000001000 13 14) = true ∧
    ckA 7 4 0 4 9 1 11 1 23 0x64196509350164013401540125015101240141010403651035106410541065003500640054000402251025005100 (.X 23 0x35800035400034c001444001344001244000c3c00103c000c34000e34000c2c000c24000c1c000c14000b20000a200009200007100006100005100003000002000001000 17 19 18 (.L 17 0xc2c000c24000c1c000c14000b20000920000710000510000a2000061000022820020000011820010000030000034c0013440 11 12) (.L 9 0xc3c000c3400103c000e340014403014440012383012440013440 15 12)) = true ∧
    ckA 7 4 0 4 8 0 10 0 20 0x51005101250141002410341034013501541064142500350054006504040254016401240104034101 (.L 28 0x100000148000200001244000d08300d10000c44300c1000040c00050c00054c001324000148001244000540000f40000e3c300e2c000d10000c10000b2800082430072000071800050c00040c0002000001000 0 1) = true ∧
    ckA 7 4 0 4 8 1 10 1 26 0x25103500250124002500540135012511650151006401410065086418510165105410351034005400040364000402641154113511 (.X 25 0x115000106400143c00181800172c00163800105400092800144c000b4800110c00100c000f0c000e0c000d14000c14000b14000a1400092000061c0006100005100003080002040001000 4 6 19 (.L 21 0x110c000f0c00030800100c00115000143c00020400106400144c00010000086430092000174c20172c001200200b48000928000b14000a140005100006100 3 17) (.L 9 0x100c000e0c00105400163800185430181800075830061c0006100 3 16)) = true ∧
    ckA 7 4 0 4 5 0 9 1 24 0x650925103401240141016400340035005400241024004100040254016401510025003410351064105410040325055101 (.X 27 0xb20000b30000b24000a24000b20000b5c000a5400085800120800021000145420144c00024c00123c00113c00103c000b30000e30000d30000b24000a2400081c00060c00050c00040c0002000001000 3 4 18 (.L 9 0xb30000b20000e3000085800063830060c00055830050c00040c0 12 11) (.L 12 0xb30000b20000d3000081c00113430113c00101c30103c00123c00120800021000040c0 12 11)) = true ∧
    ckA 7 4 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 68 0 4 5 0 4 0 23 0x74016401540164003400540034012401410174005100250425055101040374100402240024104100641054103410 (.L 34 0x83400081c00133420134400021c20020400124400010000054820050c00040020040c00081c00060c000658001558201550001050001344001244000f40200f38000838000834000630000c2c000824000a2400081c00060c00050c00040c0002040001000 13 8) = true ∧
    ckA 8 68 0 4 5 1 4 1 31 0x7510741025102410351164115411510074114100750164013509040335103410641065105410040274015101251175006500740064003508540054016501 (.X 35 0x172c00162c00152c00142c000050200100000b28001e44001174001c5c001124001b54001a6000196000111c00172c00162c00152c00142c00132820014c000148001114001030000f30000e30000d30000b2800092000061c2006080004142004080003080001000 12 14 19 (.L 9 0x172c00152c001c5c001b54001070301030000f6c300f30000e300 11 23) (.L 17 0x172c00162c001c5c001958201960001070301030001a60000d30000868200920001e34301e44001124001174000e74200e300 11 23)) = true ∧
    ckA 8 68 0 4 5 0 7 0 15 0x250035003400540051000402640074004100240024154101040325055101 (.L 18 0x624000614000a24000e28000d38300d2c000c14300c2c00082c000624000a2400072030021c00061400020c00040c0002000001000 9 6) = true ∧
    ckA 8 68 0 4 5 1 7 1 27 0x750165016410651035105410740164015401350935006500540064000402251075007410751074000403741164113419541151002500 (.L 43 0x918000818000a18000718001824201854001720201754000f28200f38000d1c200e34001654001038000b5820012c000040200100000c04001a30001968201264000c5000185400175400165400135020124c000c14001244001038000f38000e34000c0400012c000a180009180008180007180004142004080003080001000 6 9) = true ∧
    ckA 8 68 0 4 4 0 6 0 15 0x350134015401240125016401740141002414410151010403040225045100 (.L 19 0x40c00050c000a1000052c000e28300e30000d2c300d3000093000052c000a1000082430080800070800071800050c00040c0002000001000 3 4) = true ∧
    ckA 8 68 0 4 4 1 6 1 30 0x650175103501641154113511740064002501251104035101651074106410750065007411740175013510541034185400350854016401251004025100 (.L 51 0x100000128000b04000c04000200001d28201d1000032c20040c001a3020196800090830092000046c00196000112000156c201548001460201448001c44301370001348001d10000e4c00137000046c00134000135c00196800196000165c201618001548001448001348000920001120000f40200f20000d38200634000c04000b0400012800091c00081c00061400040c0002000001000 0 1) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_021_5e_7e : ckA 7 4 0 4 5 0 7 0 14 0x34005100250035005400640004020403410124154100240051012505 (.L 16 0x70c000308000c1c000d08300d24000c2c000a2c30092800092000081800060400070c0006140005100003080001000 3 7) = true := g_3.1
lemma c_021_5l_7l : ckA 7 4 0 4 5 1 7 1 20 0x35002500251051006400540065006411040204036501640154013509541134196410651035105410 (.L 35 0xa08000200000a0c000300000100000a08000a0c001104201140000a3c000e3c000a34000e34000a0c00133800124c201240000b40001140000b24000a3c000e3c000a34000e34000b30000530000b20000a0800091c00081c0007180005100003000002000001000 2 10) = true := g_3.2.1
lemma c_021_4e_6e : ckA 7 4 0 4 4 0 6 0 14 0x34012401410164014100241404020403250151015100250454013501 (.L 19 0x61000062c000510000c2c000014300100000d30300d04000c2c00062c000128000a1c00091c00092000070c0006100005100003080001000 4 6) = true := g_3.2.2.1
lemma c_021_4l_6l : ckA 7 4 0 4 4 1 6 1 23 0x35115411641164106510250104036400650034185410351054003508510125116401350165015401040225105100 (.L 44 0x20000021800021000025000010000060c00040c001550000b04300c2c00050c00165400123000111420112000075820081c001240001020001654001340001240000f40000e40000218001550000250001330001230000d30001120001020000f28000e28000d2c000c2c000a2400081c00021000060c00050c00040c0002000001000 0 2) = true := g_3.2.2.2.1
lemma c_021_9e_8e : ckA 7 4 0 4 9 0 8 0 24 0x240124004101341024104100510004025410040364105101340025003500640065045400250135016401650534015401 (.L 43 0x838000e34000818000f34000b18000f5000162c20125800135020124c001240001140000340000300000e34000100001704201754001258001538000838001128000f5000081c000308000e3000124c001240001140000340000f34000e34000c14000b180009283009180008180007180004143004000003000002000001000 14 8) = true := g_3.2.2.2.2.1
lemma c_021_9l_8l : ckA 7 4 0 4 9 1 8 1 31 0x3500251165086400351124014101341065103510240024104100250025105100040354106410510125015411641164013501340154010402650954003400 (.X 30 0x31c001e04001d2c00016c001638000b38001c38001b38001a24001960000e6000173400163400153400034800144800134800033c00113c00103c000e30000d30000b280003200009200007100006100005100003080001000 4 7 19 (.X 5 0x34800033c00032000031c0007100 15 3 15 (.L 18 0x1b38000e30000b3800016c000d30001d2c000100001734001a74301a2400140020144800135c20134800092000034800032000033c0 14 27) (.L 13 0x1b38001638000e3000016c001634000d30001e0400153400117820113c00105420103c00033c0 14 27)) (.L 9 0xb38000e60000b280019600006283006100005643005100007100 14 11)) = true := g_3.2.2.2.2.2.1
lemma c_021_9e_11e : ckA 7 4 0 4 9 0 11 0 20 0x34002500510041012400040241005101040364005400350024113411641554112501350165055401 (.L 28 0xe34001138000f3400114800133c301324000848300920000928000b28001324001148000b30001138000b40000740000f34000e34000c0c000b2800092800092000061c30061000051000020c3002000001000 13 14) = true := g_3.2.2.2.2.2.2.1
lemma c_021_9l_11l : ckA 7 4 0 4 9 1 11 1 23 0x64196509350164013401540125015101240141010403651035106410541065003500640054000402251025005100 (.X 23 0x35800035400034c001444001344001244000c3c00103c000c34000e34000c2c000c24000c1c000c14000b20000a200009200007100006100005100003000002000001000 17 19 18 (.L 17 0xc2c000c24000c1c000c14000b20000920000710000510000a2000061000022820020000011820010000030000034c0013440 11 12) (.L 9 0xc3c000c3400103c000e340014403014440012383012440013440 15 12)) = true := g_3.2.2.2.2.2.2.2.1
lemma c_021_8e_10e : ckA 7 4 0 4 8 0 10 0 20 0x51005101250141002410341034013501541064142500350054006504040254016401240104034101 (.L 28 0x100000148000200001244000d08300d10000c44300c1000040c00050c00054c001324000148001244000540000f40000e3c300e2c000d10000c10000b2800082430072000071800050c00040c0002000001000 0 1) = true := g_3.2.2.2.2.2.2.2.2.1
lemma c_021_8l_10l : ckA 7 4 0 4 8 1 10 1 26 0x25103500250124002500540135012511650151006401410065086418510165105410351034005400040364000402641154113511 (.X 25 0x115000106400143c00181800172c00163800105400092800144c000b4800110c00100c000f0c000e0c000d14000c14000b14000a1400092000061c0006100005100003080002040001000 4 6 19 (.L 21 0x110c000f0c00030800100c00115000143c00020400106400144c00010000086430092000174c20172c001200200b48000928000b14000a140005100006100 3 17) (.L 9 0x100c000e0c00105400163800185430181800075830061c0006100 3 16)) = true := g_3.2.2.2.2.2.2.2.2.2.1
lemma c_021_5e_9l : ckA 7 4 0 4 5 0 9 1 24 0x650925103401240141016400340035005400241024004100040254016401510025003410351064105410040325055101 (.X 27 0xb20000b30000b24000a24000b20000b5c000a5400085800120800021000145420144c00024c00123c00113c00103c000b30000e30000d30000b24000a2400081c00060c00050c00040c0002000001000 3 4 18 (.L 9 0xb30000b20000e3000085800063830060c00055830050c00040c0 12 11) (.L 12 0xb30000b20000d3000081c00113430113c00101c30103c00123c00120800021000040c0 12 11)) = true := g_3.2.2.2.2.2.2.2.2.2.2.1
lemma c_021_5l_9e : ckA 7 4 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_5e_4e : ckA 8 68 0 4 5 0 4 0 23 0x74016401540164003400540034012401410174005100250425055101040374100402240024104100641054103410 (.L 34 0x83400081c00133420134400021c20020400124400010000054820050c00040020040c00081c00060c000658001558201550001050001344001244000f40200f38000838000834000630000c2c000824000a2400081c00060c00050c00040c0002040001000 13 8) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_5l_4l : ckA 8 68 0 4 5 1 4 1 31 0x7510741025102410351164115411510074114100750164013509040335103410641065105410040274015101251175006500740064003508540054016501 (.X 35 0x172c00162c00152c00142c000050200100000b28001e44001174001c5c001124001b54001a6000196000111c00172c00162c00152c00142c00132820014c000148001114001030000f30000e30000d30000b2800092000061c2006080004142004080003080001000 12 14 19 (.L 9 0x172c00152c001c5c001b54001070301030000f6c300f30000e300 11 23) (.L 17 0x172c00162c001c5c001958201960001070301030001a60000d30000868200920001e34301e44001124001174000e74200e300 11 23)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_5e_7e : ckA 8 68 0 4 5 0 7 0 15 0x250035003400540051000402640074004100240024154101040325055101 (.L 18 0x624000614000a24000e28000d38300d2c000c14300c2c00082c000624000a2400072030021c00061400020c00040c0002000001000 9 6) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_5l_7l : ckA 8 68 0 4 5 1 7 1 27 0x750165016410651035105410740164015401350935006500540064000402251075007410751074000403741164113419541151002500 (.L 43 0x918000818000a18000718001824201854001720201754000f28200f38000d1c200e34001654001038000b5820012c000040200100000c04001a30001968201264000c5000185400175400165400135020124c000c14001244001038000f38000e34000c0400012c000a180009180008180007180004142004080003080001000 6 9) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_4e_6e : ckA 8 68 0 4 4 0 6 0 15 0x350134015401240125016401740141002414410151010403040225045100 (.L 19 0x40c00050c000a1000052c000e28300e30000d2c300d3000093000052c000a1000082430080800070800071800050c00040c0002000001000 3 4) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_4l_6l : ckA 8 68 0 4 4 1 6 1 30 0x650175103501641154113511740064002501251104035101651074106410750065007411740175013510541034185400350854016401251004025100 (.L 51 0x100000128000b04000c04000200001d28201d1000032c20040c001a3020196800090830092000046c00196000112000156c201548001460201448001c44301370001348001d10000e4c00137000046c00134000135c00196800196000165c201618001548001448001348000920001120000f40200f20000d38200634000c04000b0400012800091c00081c00061400040c0002000001000 0 1) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_4 :
    ckA 8 68 0 4 9 0 8 0 27 0x340024002410410051004101240174107400040274010403341054106410510125003500540064006504250135013401540165056401 (.L 48 0xd38000d3000183820185c001330300f4c00115c000f4800114000074820081c000040200200001a2000030800196820195c00185c00140c20155000115c001140001644000f54001a2000115c00195c00185c001628001550000f4c000f4800081c001140000f2c000d38000d30000b140009283008240008180007180004143004080003080002040002000001000 14 13) = true ∧
    ckA 8 68 0 4 9 1 8 1 36 0x350025103401251124017401350134007411540164015400640051002500641175090402240024104100250154113511741041015101740075087510040364106510351054103410 (.X 31 0x1258002360001688001a84000980000a7c001278001a7400187000126c001a6400185c00165400143400124c00123c00113c00103c000938000d30000b14000a140009140008140007140006140004040003040002040002000001000 1 2 13 (.X 18 0x204100b14000a1400091400081400172020185c00187000117020113c00103c00127800126c00123c0012580016880002883002040 1 4 19 (.L 16 0xa14000914000a7c00093800217c301a84001d38301a74001a64001e6430127800123c00103c0000403001000004040 5 10) (.L 16 0x126c00127800146c201434001978201a64000d30001a74002030200980000e74200938000914000b1400042c2004040 27 18)) (.L 18 0x125800123c00165400113c002354302360001c4430187000185c00085c300814000b1400061400042c2004040003182003040002040 22 18)) = true ∧
    ckA 8 68 0 4 9 0 11 0 21 0x740051012500040341015100250135016505540135003400640054002400040241002411341154116415 (.L 30 0xf14000510000f48000610000a48300a1c00091830091c00081c001420301444001140001444001344001338000f48000340001140000f14000d38300d2c000c2c000a1c00091c00081c00061000051000020c3001080001000 5 15) = true ∧
    ckA 8 68 0 4 9 1 11 1 28 0x7419251075092401040274013510510025006410250165006400350054004101740074107510510154106510040375003501340164015401 (.X 23 0x145c001b5c001468001764000c6000175800075400144c000748001120001034000f34000e34000c14000b14000a140009140008140007180005100003000002000001000 0 1 19 (.L 22 0xa14000914000510000b14001228200748000624200718001010201034000f2c200f34000754000e34001a5420146800133820144c00145c0017580001582001000 5 10) (.L 9 0x814000c14001120000c600003443003000002603002000001000 5 8)) = true ∧
    ckA 8 68 0 4 8 0 10 0 21 0x240135003401350125014101510104035400650441002410341064145410540164017401040225005100 (.L 31 0xf34000e3400143c00103800125030121400114030054400051000031030020c00020000010000143c001304301330001214000544001038000f34000e34000c2c00022800092800082430081800071800051000020c0002000001000 13 15) = true ∧
    ckA 8 68 0 4 8 1 10 1 31 0x6501350135003400641125112501750174113510251025005100410024000402740154113511540164017400741875105101750804035400640054106510 (.X 25 0x1e2c000b74001c0c001b0c001a3400191800181800113c00173c000f58000154001448000f48001348001140000f38000d30000b280009100008100007100006100005100003080001000 2 3 18 (.L 26 0xf48000f5800173c000f38001448001a58201a34001e5c201e2c000a38200b28001550300154000d30000b740001000019302019180018742018180007003007100006100009100002242003080 18 15) (.L 9 0xf4800113c001348001140001c4c301c0c001b40301b0c0003080 18 15)) = true ∧
    ckA 8 68 0 4 5 0 9 1 27 0x350064007401641074103410250054103510740024102400410051002510040275096401240141015401340104032505510154003400 (.X 30 0xd2c000b3800182c00096020062400061400081420081c001a04000164000d2c00182c00135c000458001354000d50001348000444001038000f38000b38000d30000b2800062400041c00081c0006140004080003080001000 22 4 2 (.L 12 0xd2c000b38000d50000f38001a50301a0400003c3001000001640011643004440004580 11 13) (.L 11 0xb38000d2c001038000d3000154030135400123030134800135c00165c3004580 14 11)) = true ∧
    ckA 8 68 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true ∧
    ckA 5 0 1 3 1 0 0 0 17 0x42103211432003210420041443100320031232100310031304154321431104214211 (.X 22 0xd3c000e40000c40000a40000f08000e14000d14000a14000320000c20000b20000220000824000a1c00091c0008180007180005040005100003000002000001000 5 10 6 (.L 9 0xc20000824000818000c4000091c000718000a40000a1c000a140 8 12) (.X 9 0x320000220000c20000c40000e40000e14000d14000504000a140 0 1 4 (.L 8 0x32000022000033c000f08000d3c000d140005040001000 8 3) (.L 5 0x3200002200003000002000001000 8 3))) = true ∧
    ckA 5 0 1 3 1 1 0 1 14 0x32100320431003134320432103124311042042100418421104190421 (.L 29 0xd30000730000d24000714000a24000510000a00000424000200000a00000a24000220000714000a2c000730000d30000510000b10000a2400042400072000022000071800021800020400050c00040c0002000001000 12 13) = true ∧
    ckA 5 0 1 3 1 0 3 0 15 0x321003254310031304150310042003204311432104214211421003120410 (.X 19 0x938000c38000e1c000c2c000d2c00042c000c08000808000b2800090400060400080400070400050400060c00050c00040c0002000001000 3 4 4 (.L 13 0x904000704000804000100000938000e1c000808000200000c38000c08000c2c00042c00040c0 1 9) (.L 5 0x60400050400060c00050c00040c0 1 6)) = true ∧
    ckA 5 0 1 3 1 1 3 1 7 0x312432103293211431104194211 (.L 14 0x20c00850c10020c00c60810050c00060c00050800051800021800050c00040c00020c0002000001000 3 2) = true ∧
    ckA 5 0 1 3 0 0 2 0 16 0x3210031003240414321143110312042042104211431003210411432004210313 (.X 20 0x53c000e3c00042c000318000e24000d24000c24000b2800062800092800092000051c00021c00081c0006040005000004000003000002000001000 7 8 3 (.L 5 0x50000020000051c00021c00081c0 0 5) (.L 15 0x50000040000030000010000053c00042c000318000604000e3c000b28000628000e2400092800092000081c0 0 5)) = true ∧
    ckA 5 0 1 3 0 1 2 1 7 0x328321043200313431004184210 (.L 14 0x50c01420c10050800841410050c00040c00041400051800040800050800040c00020c0002000001000 3 5) = true ∧
    ckA 6 0 1 3 1 0 0 0 22 0x4311531104140420421054205310432053200421431003100312321003203211032103130415532142114321 (.X 28 0xe4000150400155000151800122400022400142400094c000b3c000e44001244000b44001010000f10000e34000434000130000430000b2000092800082800091c00081c00061400041400040c0002000001000 0 2 16 (.X 2 0x2240002000 17 18 3 (.L 9 0x1010000434000f10000e40000e34000b3c000e44000b440012440 4 16) (.L 15 0x430000414000f10000130000614000b3c001504001518000b200015500008280014240009280012240012440 12 4)) (.L 17 0x122400092800091c00124400082800081c000b44000b20000b3c000f100004300004140001300006140001000006000002000 9 18)) = true ∧
    ckA 6 0 1 3 1 1 0 1 21 0x32032105320031243215321541053105311541143114310432003135420042042100418421104210419 (.X 33 0x113c00144400111400112c000704000b28000718001220001444000c4400112c00024000144c00121c000e1c000d1c00113c00103c000204000e24000d24000c28000228000b2800081000091000051000081800071800050c00040c0002000001000 4 5 3 (.L 6 0x121c0007180012200008180008100005100 7 18) (.L 12 0x121c00070400122000020400084c00024000144c00103c00144400113c0011140005100 7 18)) = true ∧
    ckA 6 0 1 3 1 0 3 0 21 0x32504155321541153110421432143114211031303125420531004200410432042100320031043103210 (.X 27 0xb3c000a48000b50000a44000b4c000a40001238001134001034000f30000e30000d30000b24000a1c000a0c000a18000b20000a080009140008040007100006100005100001100003000002000001000 1 8 16 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 17 0xa48000a44000a40000a1c001238001134001034000710000e30000d30000510000f30000914000b3c000b24000b200008040 18 10)) = true ∧
    ckA 6 0 1 3 1 1 3 1 19 0x5311532143215320031254113211032954105310031354200420432043104210431104194211 (.L 33 0x83c00081c00082800082400053c00051c000a1000091000050c00040c00060c000828000e18000e48000248000e4400104400082400103000083c00053c000e34000234000c2c000a1000091000081c00051c00060c00050c00040c0002000001000 15 8) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_022_9e_8e : ckA 8 68 0 4 9 0 8 0 27 0x340024002410410051004101240174107400040274010403341054106410510125003500540064006504250135013401540165056401 (.L 48 0xd38000d3000183820185c001330300f4c00115c000f4800114000074820081c000040200200001a2000030800196820195c00185c00140c20155000115c001140001644000f54001a2000115c00195c00185c001628001550000f4c000f4800081c001140000f2c000d38000d30000b140009283008240008180007180004143004080003080002040002000001000 14 13) = true := g_4.1
lemma c_022_9l_8l : ckA 8 68 0 4 9 1 8 1 36 0x350025103401251124017401350134007411540164015400640051002500641175090402240024104100250154113511741041015101740075087510040364106510351054103410 (.X 31 0x1258002360001688001a84000980000a7c001278001a7400187000126c001a6400185c00165400143400124c00123c00113c00103c000938000d30000b14000a140009140008140007140006140004040003040002040002000001000 1 2 13 (.X 18 0x204100b14000a1400091400081400172020185c00187000117020113c00103c00127800126c00123c0012580016880002883002040 1 4 19 (.L 16 0xa14000914000a7c00093800217c301a84001d38301a74001a64001e6430127800123c00103c0000403001000004040 5 10) (.L 16 0x126c00127800146c201434001978201a64000d30001a74002030200980000e74200938000914000b1400042c2004040 27 18)) (.L 18 0x125800123c00165400113c002354302360001c4430187000185c00085c300814000b1400061400042c2004040003182003040002040 22 18)) = true := g_4.2.1
lemma c_022_9e_11e : ckA 8 68 0 4 9 0 11 0 21 0x740051012500040341015100250135016505540135003400640054002400040241002411341154116415 (.L 30 0xf14000510000f48000610000a48300a1c00091830091c00081c001420301444001140001444001344001338000f48000340001140000f14000d38300d2c000c2c000a1c00091c00081c00061000051000020c3001080001000 5 15) = true := g_4.2.2.1
lemma c_022_9l_11l : ckA 8 68 0 4 9 1 11 1 28 0x7419251075092401040274013510510025006410250165006400350054004101740074107510510154106510040375003501340164015401 (.X 23 0x145c001b5c001468001764000c6000175800075400144c000748001120001034000f34000e34000c14000b14000a140009140008140007180005100003000002000001000 0 1 19 (.L 22 0xa14000914000510000b14001228200748000624200718001010201034000f2c200f34000754000e34001a5420146800133820144c00145c0017580001582001000 5 10) (.L 9 0x814000c14001120000c600003443003000002603002000001000 5 8)) = true := g_4.2.2.2.1
lemma c_022_8e_10e : ckA 8 68 0 4 8 0 10 0 21 0x240135003401350125014101510104035400650441002410341064145410540164017401040225005100 (.L 31 0xf34000e3400143c00103800125030121400114030054400051000031030020c00020000010000143c001304301330001214000544001038000f34000e34000c2c00022800092800082430081800071800051000020c0002000001000 13 15) = true := g_4.2.2.2.2.1
lemma c_022_8l_10l : ckA 8 68 0 4 8 1 10 1 31 0x6501350135003400641125112501750174113510251025005100410024000402740154113511540164017400741875105101750804035400640054106510 (.X 25 0x1e2c000b74001c0c001b0c001a3400191800181800113c00173c000f58000154001448000f48001348001140000f38000d30000b280009100008100007100006100005100003080001000 2 3 18 (.L 26 0xf48000f5800173c000f38001448001a58201a34001e5c201e2c000a38200b28001550300154000d30000b740001000019302019180018742018180007003007100006100009100002242003080 18 15) (.L 9 0xf4800113c001348001140001c4c301c0c001b40301b0c0003080 18 15)) = true := g_4.2.2.2.2.2.1
lemma c_022_5e_9l : ckA 8 68 0 4 5 0 9 1 27 0x350064007401641074103410250054103510740024102400410051002510040275096401240141015401340104032505510154003400 (.X 30 0xd2c000b3800182c00096020062400061400081420081c001a04000164000d2c00182c00135c000458001354000d50001348000444001038000f38000b38000d30000b2800062400041c00081c0006140004080003080001000 22 4 2 (.L 12 0xd2c000b38000d50000f38001a50301a0400003c3001000001640011643004440004580 11 13) (.L 11 0xb38000d2c001038000d3000154030135400123030134800135c00165c3004580 14 11)) = true := g_4.2.2.2.2.2.2.1
lemma c_022_5l_9e : ckA 8 68 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true := g_4.2.2.2.2.2.2.2.1
lemma c_100_1e_0e : ckA 5 0 1 3 1 0 0 0 17 0x42103211432003210420041443100320031232100310031304154321431104214211 (.X 22 0xd3c000e40000c40000a40000f08000e14000d14000a14000320000c20000b20000220000824000a1c00091c0008180007180005040005100003000002000001000 5 10 6 (.L 9 0xc20000824000818000c4000091c000718000a40000a1c000a140 8 12) (.X 9 0x320000220000c20000c40000e40000e14000d14000504000a140 0 1 4 (.L 8 0x32000022000033c000f08000d3c000d140005040001000 8 3) (.L 5 0x3200002200003000002000001000 8 3))) = true := g_4.2.2.2.2.2.2.2.2.1
lemma c_100_1l_0l : ckA 5 0 1 3 1 1 0 1 14 0x32100320431003134320432103124311042042100418421104190421 (.L 29 0xd30000730000d24000714000a24000510000a00000424000200000a00000a24000220000714000a2c000730000d30000510000b10000a2400042400072000022000071800021800020400050c00040c0002000001000 12 13) = true := g_4.2.2.2.2.2.2.2.2.2.1
lemma c_100_1e_3e : ckA 5 0 1 3 1 0 3 0 15 0x321003254310031304150310042003204311432104214211421003120410 (.X 19 0x938000c38000e1c000c2c000d2c00042c000c08000808000b2800090400060400080400070400050400060c00050c00040c0002000001000 3 4 4 (.L 13 0x904000704000804000100000938000e1c000808000200000c38000c08000c2c00042c00040c0 1 9) (.L 5 0x60400050400060c00050c00040c0 1 6)) = true := g_4.2.2.2.2.2.2.2.2.2.2.1
lemma c_100_1l_3l : ckA 5 0 1 3 1 1 3 1 7 0x312432103293211431104194211 (.L 14 0x20c00850c10020c00c60810050c00060c00050800051800021800050c00040c00020c0002000001000 3 2) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_100_0e_2e : ckA 5 0 1 3 0 0 2 0 16 0x3210031003240414321143110312042042104211431003210411432004210313 (.X 20 0x53c000e3c00042c000318000e24000d24000c24000b2800062800092800092000051c00021c00081c0006040005000004000003000002000001000 7 8 3 (.L 5 0x50000020000051c00021c00081c0 0 5) (.L 15 0x50000040000030000010000053c00042c000318000604000e3c000b28000628000e2400092800092000081c0 0 5)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_100_0l_2l : ckA 5 0 1 3 0 1 2 1 7 0x328321043200313431004184210 (.L 14 0x50c01420c10050800841410050c00040c00041400051800040800050800040c00020c0002000001000 3 5) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_1e_0e : ckA 6 0 1 3 1 0 0 0 22 0x4311531104140420421054205310432053200421431003100312321003203211032103130415532142114321 (.X 28 0xe4000150400155000151800122400022400142400094c000b3c000e44001244000b44001010000f10000e34000434000130000430000b2000092800082800091c00081c00061400041400040c0002000001000 0 2 16 (.X 2 0x2240002000 17 18 3 (.L 9 0x1010000434000f10000e40000e34000b3c000e44000b440012440 4 16) (.L 15 0x430000414000f10000130000614000b3c001504001518000b200015500008280014240009280012240012440 12 4)) (.L 17 0x122400092800091c00124400082800081c000b44000b20000b3c000f100004300004140001300006140001000006000002000 9 18)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_1l_0l : ckA 6 0 1 3 1 1 0 1 21 0x32032105320031243215321541053105311541143114310432003135420042042100418421104210419 (.X 33 0x113c00144400111400112c000704000b28000718001220001444000c4400112c00024000144c00121c000e1c000d1c00113c00103c000204000e24000d24000c28000228000b2800081000091000051000081800071800050c00040c0002000001000 4 5 3 (.L 6 0x121c0007180012200008180008100005100 7 18) (.L 12 0x121c00070400122000020400084c00024000144c00103c00144400113c0011140005100 7 18)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_1e_3e : ckA 6 0 1 3 1 0 3 0 21 0x32504155321541153110421432143114211031303125420531004200410432042100320031043103210 (.X 27 0xb3c000a48000b50000a44000b4c000a40001238001134001034000f30000e30000d30000b24000a1c000a0c000a18000b20000a080009140008040007100006100005100001100003000002000001000 1 8 16 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 17 0xa48000a44000a40000a1c001238001134001034000710000e30000d30000510000f30000914000b3c000b24000b200008040 18 10)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_1l_3l : ckA 6 0 1 3 1 1 3 1 19 0x5311532143215320031254113211032954105310031354200420432043104210431104194211 (.L 33 0x83c00081c00082800082400053c00051c000a1000091000050c00040c00060c000828000e18000e48000248000e4400104400082400103000083c00053c000e34000234000c2c000a1000091000081c00051c00060c00050c00040c0002000001000 15 8) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_5 :
    ckA 6 0 1 3 0 0 2 0 21 0x531104210411421103214311321103240414031303125420532054105310042043204210031043103210 (.X 27 0xb4c000b40000b48000a5000143c001344001244000f44001038000f38000b24000a14000b20000a34000b1c000a30000b18000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 11 0xb24000b20000b1c000b1800091000081000070400060400040c00010c00050c0 9 11) (.L 17 0xb4c000b48000b40000b18001344001244001038000604000f44000f3800010000143c000200000a50000a08000a1400050c0 19 11)) = true ∧
    ckA 6 0 1 3 0 1 2 1 11 0x54105310532003135420432003283210431004184210 (.L 25 0x60c01820c10020c00060c00850c11850c10021400050c00021800051800071800072800022800072000072400022400021400081400071800051800020c00050c00040c0002000001000 3 6) = true ∧
    ckA 6 0 1 3 9 0 8 0 21 0x41142110421032004200410421003133211032132100312031053204320431054145310431153115415 (.X 35 0x734000d2c000d0c000d48001434001348000904001124000920000a44001350000734001434000a14001308001348000d48001024000f24001124000230000204001038000f38000538000d2c000c2c000a2000092000051000071800050c00040c0002000001000 3 5 16 (.L 12 0x1124000904000a44000204000a18000230000718000c2c000734000d2c000d0c00050c0 9 17) (.L 6 0x1124000920000a44000a20000a1400050c0 9 17)) = true ∧
    ckA 6 0 1 3 9 1 8 1 22 0x5419532153110421432142110321431132115418031303125420532053100420432042100320031043103210 (.X 28 0xb48000a50000b3c000a54000a4c001444001338001240001140000e40000f34000e34000b24000a18000b20000a0c000b30000b1c000a080009140008140007040006100005100001100003000002000001000 4 6 4 (.L 9 0xb24000b20000b1c0009140008140007040005100001100006100 9 11) (.X 6 0xa50000a4c000a0c000a08000a180006100 0 3 3 (.L 15 0xa50000a4c001444001338001140000e40001240000b48000b20000b1c0008140007040005000001000003000 20 10) (.L 15 0xb48000b3c000b1c001240000f34000704000e40000e34000100001338000200000a4c000a08000a0c0003000 18 11))) = true ∧
    ckA 6 0 1 3 9 0 11 0 19 0x3211431003100410321003205310032103134321532542100312042004110421421143115415 (.L 37 0x1018000634000f18000614000e40000e34000f1c000714000e4400111c000c44000c28000b2800122c000b28000e40000e44000c4400094800122c000f1c00111c001018000f18000e34000634000c28000428000328000b280009200007140006140004080003080001080001000 6 16) = true ∧
    ckA 6 0 1 3 9 1 11 1 21 0x532954195311042104114211032143113211031303125420532054105310042043204210031043103210 (.X 27 0xb44000a50000b38000a4c000b40000a4800123400113c00103c000d3c000e30000d30000b24000a14000b20000b1c000b18000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 11 0xb24000b20000b1c000b1800091000081000070400060400040c00010c00050c0 9 11) (.L 17 0xb44000b40000b38000b1800113c00103c000e30000604000d3c000d30000100001234000200000a48000a08000a1400050c0 17 11)) = true ∧
    ckA 6 0 1 3 8 0 10 0 11 0x4200312041003200310321043205324421054144310 (.L 25 0x610018210100210000610008510118510100214000414000218000614000918000a24000a0800091c00091800021000092000022000021400071400061400041400040c0002000001000 4 6) = true ∧
    ckA 6 0 1 3 8 1 10 1 21 0x532154115311042143214311421153285418031303125420531004200410432042100320031043103210 (.X 27 0xb44000a50000a4c000a4800144000133c00123c001138001038000f38000b24000a1c000b34000a0c000b30000a18000b20000a080009140008040007100006100005100001100003000002000001000 1 8 15 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 17 0xa50000a4c000a48000a1c00144000133c00123c000710001038000f38000510001138000914000b44000b24000b200008040 20 10)) = true ∧
    ckA 6 0 1 3 1 0 9 1 22 0x320541953114311532054200421531042114321532104204320431042103211032103130415031232100310 (.X 28 0x944000a0800150800150400094000024c000d3c000250000d48000648001348000e10001110001010000f10000e20000120000d3000022c000c2c000a1c00091c00081c00061400041400040c0002000001000 11 12 16 (.L 17 0x1508000200000a08001504000100000a1c00012000081c000e20000e10000f10000414000d3c000614000d30000630000c2c0 2 21) (.X 2 0x22c000c2c0 7 10 4 (.L 9 0x1110001010000e10000944000940000e2000091c00081c000a1c0 4 17) (.L 15 0xf10000414000e10000d3c000614000e20000d4800064800012000134800010000024c000200000a08000a1c0 4 15))) = true ∧
    ckA 6 0 1 3 1 1 9 0 4 0x419421154154311 (.L 3 0x20c0002000001000 3 2) = true ∧
    ckA 7 32 1 3 1 0 0 0 27 0x632143215321321104146311421153200321041504214311531163106420432054200312421004200320031032100313632043105310 (.X 28 0x96800195000196000173c00143c00174800095800095400144000132c000120000b2000120c00110c00100c000918000914000f38000334000330000b2800091c00081c0001100006100005100003080001000 0 1 15 (.X 7 0x120c00100c0003300003080003340000342001000 24 25 15 (.L 7 0x120c00100c0017480014400017640019500019600 3 18) (.X 3 0x9680018682019600 14 15 15 (.L 7 0x120c00100c00174800144000173c00143c000f380 3 18) (.L 12 0x30800033000130820132c000a30200b28000b2000081c00091c000954000e54200f380 2 3))) (.L 9 0x91c00091800091400081c0006100005100001200001100001000 7 9)) = true ∧
    ckA 7 32 1 3 1 1 0 1 28 0x6321542003126411541163115311631063206420532143114321032032105320541053104211041904210418432004204310421003136410 (.X 42 0x130400120400011c000100001404000b00200b0c000a50200a0c00191000196c00193800050800030800195800196c00193800056800061000196000176020174000155820154000140400130400120400113c001024000f24000e34000920000530000b0c000a0c00091c00081c0006080005080004080003080001000 2 4 4 (.L 8 0x1204001304001a48200568000c4c2005300005080004080 1 18) (.L 14 0x11c00130400091c000c4c200530000f2400053400113c000e34001b4430196c0019380019100004080 7 1)) = true ∧
    ckA 7 32 1 3 1 0 3 0 26 0x63210325641104156311532154115311042143214311421164200313631003125420531004200410432042100320031043103210 (.X 27 0xc44000a64000c60000a5c000c58000a5400144000133c00123c001138001038000f38000c34000a1c000a0c000a18000c2c000a080009140008040007100006100005100001100003000002000001000 1 8 16 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 22 0xa64000a5c000a54000a1c00146420144000135c20133c00125420123c000710001038000f38000510001138000914000c44000d24300c34000c2c00082c2008040 25 10)) = true ∧
    ckA 7 32 1 3 1 1 3 1 26 0x53210420632153204210432143205420642003123211032963206411541163105410631153110313641043105310431104194211 (.L 42 0x63400111800061400062800163420135800124420134800091420042400032820040c00154c00151000156000184000174000156000195c20195000184000174000154c00135800103000151000143c001348001118001020000f38000634000b3020022c00062800042400072020021c00061400040c0002000001000 13 6) = true ∧
    ckA 7 32 1 3 0 0 2 0 26 0x63115311042104114211032143113211642063200324641004140313631003125420532054105310042043204210031043103210 (.X 27 0xc5c000c50000c58000a6400184c001754001654001354001448001348000c44000a14000c40000a3c000c38000a34000c2c000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 4 (.L 15 0xc44000c40000c38000c2c00094420091000084020081000073820070400062c20060400040c00010c00050c0 17 12) (.L 19 0xc5c000c58000c50000c2c00175400165400144800062c20060400135400134800010000184c000200001960300a64000a08000a1400050c0 23 12)) = true ∧
    ckA 7 32 1 3 0 1 2 1 15 0x32863206420031354203210631053106410541043104210041843205320 (.L 32 0xa10028910100928000910028124110124100904000110000128000a10000c28300c2c000d2c000128000034200100000904000e24000d2c000c2c00082c00062c0001280009100001100007202007100005182005100003100003080001000 4 10) = true ∧
    ckA 7 32 1 3 9 0 8 0 20 0x53204320041004200421041163200312032003104210321053104310541442114311541503136310 (.X 29 0xc2c000134000c2800010000124c00113000103000122400112400102400013c000c2c000f10000138000438000134000c28000b28000920000b20000a2000071800091800081800071400061400040c0003080001000 6 7 16 (.L 6 0xc2c000c28000b20000a200008180007180 11 12) (.L 23 0x928029224101224024848101228048b28101220000920000928000b28000a20000c2800122c000c2c000b20000a2000122000124c000d4c3001340001000007002007180 10 9)) = true ∧
    ckA 7 32 1 3 9 1 8 1 27 0x641963116320631003210421031003205320642063213210531043100313641842113211531143110312421004204321532143205420 (.X 28 0x141800011400064c000668000664000958000a54000a0c00183000173000163000153000143c00133c000148000c44000640000534000f34000e34000c2c000a1c00091c00081c0006100005100003080001000 2 3 16 (.L 18 0x61000141800064c00051000143c00133c000534000f34000e34001738301730001530001630000a54000958000a0c00090c0003080 4 6) (.X 3 0x6400002402003080 4 5 3 (.L 17 0x1730001530001630000e5c200e34000a54000958000f34000a1c00091c00143c00081c0014180019203006640006100005100 12 23) (.L 12 0x1830000c44001730001260200148000044200100000e5c200e340001140005340005100 12 24))) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_101_0e_2e : ckA 6 0 1 3 0 0 2 0 21 0x531104210411421103214311321103240414031303125420532054105310042043204210031043103210 (.X 27 0xb4c000b40000b48000a5000143c001344001244000f44001038000f38000b24000a14000b20000a34000b1c000a30000b18000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 11 0xb24000b20000b1c000b1800091000081000070400060400040c00010c00050c0 9 11) (.L 17 0xb4c000b48000b40000b18001344001244001038000604000f44000f3800010000143c000200000a50000a08000a1400050c0 19 11)) = true := g_5.1
lemma c_101_0l_2l : ckA 6 0 1 3 0 1 2 1 11 0x54105310532003135420432003283210431004184210 (.L 25 0x60c01820c10020c00060c00850c11850c10021400050c00021800051800071800072800022800072000072400022400021400081400071800051800020c00050c00040c0002000001000 3 6) = true := g_5.2.1
lemma c_101_9e_8e : ckA 6 0 1 3 9 0 8 0 21 0x41142110421032004200410421003133211032132100312031053204320431054145310431153115415 (.X 35 0x734000d2c000d0c000d48001434001348000904001124000920000a44001350000734001434000a14001308001348000d48001024000f24001124000230000204001038000f38000538000d2c000c2c000a2000092000051000071800050c00040c0002000001000 3 5 16 (.L 12 0x1124000904000a44000204000a18000230000718000c2c000734000d2c000d0c00050c0 9 17) (.L 6 0x1124000920000a44000a20000a1400050c0 9 17)) = true := g_5.2.2.1
lemma c_101_9l_8l : ckA 6 0 1 3 9 1 8 1 22 0x5419532153110421432142110321431132115418031303125420532053100420432042100320031043103210 (.X 28 0xb48000a50000b3c000a54000a4c001444001338001240001140000e40000f34000e34000b24000a18000b20000a0c000b30000b1c000a080009140008140007040006100005100001100003000002000001000 4 6 4 (.L 9 0xb24000b20000b1c0009140008140007040005100001100006100 9 11) (.X 6 0xa50000a4c000a0c000a08000a180006100 0 3 3 (.L 15 0xa50000a4c001444001338001140000e40001240000b48000b20000b1c0008140007040005000001000003000 20 10) (.L 15 0xb48000b3c000b1c001240000f34000704000e40000e34000100001338000200000a4c000a08000a0c0003000 18 11))) = true := g_5.2.2.2.1
lemma c_101_9e_11e : ckA 6 0 1 3 9 0 11 0 19 0x3211431003100410321003205310032103134321532542100312042004110421421143115415 (.L 37 0x1018000634000f18000614000e40000e34000f1c000714000e4400111c000c44000c28000b2800122c000b28000e40000e44000c4400094800122c000f1c00111c001018000f18000e34000634000c28000428000328000b280009200007140006140004080003080001080001000 6 16) = true := g_5.2.2.2.2.1
lemma c_101_9l_11l : ckA 6 0 1 3 9 1 11 1 21 0x532954195311042104114211032143113211031303125420532054105310042043204210031043103210 (.X 27 0xb44000a50000b38000a4c000b40000a4800123400113c00103c000d3c000e30000d30000b24000a14000b20000b1c000b18000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 11 0xb24000b20000b1c000b1800091000081000070400060400040c00010c00050c0 9 11) (.L 17 0xb44000b40000b38000b1800113c00103c000e30000604000d3c000d30000100001234000200000a48000a08000a1400050c0 17 11)) = true := g_5.2.2.2.2.2.1
lemma c_101_8e_10e : ckA 6 0 1 3 8 0 10 0 11 0x4200312041003200310321043205324421054144310 (.L 25 0x610018210100210000610008510118510100214000414000218000614000918000a24000a0800091c00091800021000092000022000021400071400061400041400040c0002000001000 4 6) = true := g_5.2.2.2.2.2.2.1
lemma c_101_8l_10l : ckA 6 0 1 3 8 1 10 1 21 0x532154115311042143214311421153285418031303125420531004200410432042100320031043103210 (.X 27 0xb44000a50000a4c000a4800144000133c00123c001138001038000f38000b24000a1c000b34000a0c000b30000a18000b20000a080009140008040007100006100005100001100003000002000001000 1 8 15 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 17 0xa50000a4c000a48000a1c00144000133c00123c000710001038000f38000510001138000914000b44000b24000b200008040 20 10)) = true := g_5.2.2.2.2.2.2.2.1
lemma c_101_1e_9l : ckA 6 0 1 3 1 0 9 1 22 0x320541953114311532054200421531042114321532104204320431042103211032103130415031232100310 (.X 28 0x944000a0800150800150400094000024c000d3c000250000d48000648001348000e10001110001010000f10000e20000120000d3000022c000c2c000a1c00091c00081c00061400041400040c0002000001000 11 12 16 (.L 17 0x1508000200000a08001504000100000a1c00012000081c000e20000e10000f10000414000d3c000614000d30000630000c2c0 2 21) (.X 2 0x22c000c2c0 7 10 4 (.L 9 0x1110001010000e10000944000940000e2000091c00081c000a1c0 4 17) (.L 15 0xf10000414000e10000d3c000614000e20000d4800064800012000134800010000024c000200000a08000a1c0 4 15))) = true := g_5.2.2.2.2.2.2.2.2.1
lemma c_101_1l_9e : ckA 6 0 1 3 1 1 9 0 4 0x419421154154311 (.L 3 0x20c0002000001000 3 2) = true := g_5.2.2.2.2.2.2.2.2.2.1
lemma c_102_1e_0e : ckA 7 32 1 3 1 0 0 0 27 0x632143215321321104146311421153200321041504214311531163106420432054200312421004200320031032100313632043105310 (.X 28 0x96800195000196000173c00143c00174800095800095400144000132c000120000b2000120c00110c00100c000918000914000f38000334000330000b2800091c00081c0001100006100005100003080001000 0 1 15 (.X 7 0x120c00100c0003300003080003340000342001000 24 25 15 (.L 7 0x120c00100c0017480014400017640019500019600 3 18) (.X 3 0x9680018682019600 14 15 15 (.L 7 0x120c00100c00174800144000173c00143c000f380 3 18) (.L 12 0x30800033000130820132c000a30200b28000b2000081c00091c000954000e54200f380 2 3))) (.L 9 0x91c00091800091400081c0006100005100001200001100001000 7 9)) = true := g_5.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_1l_0l : ckA 7 32 1 3 1 1 0 1 28 0x6321542003126411541163115311631063206420532143114321032032105320541053104211041904210418432004204310421003136410 (.X 42 0x130400120400011c000100001404000b00200b0c000a50200a0c00191000196c00193800050800030800195800196c00193800056800061000196000176020174000155820154000140400130400120400113c001024000f24000e34000920000530000b0c000a0c00091c00081c0006080005080004080003080001000 2 4 4 (.L 8 0x1204001304001a48200568000c4c2005300005080004080 1 18) (.L 14 0x11c00130400091c000c4c200530000f2400053400113c000e34001b4430196c0019380019100004080 7 1)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_1e_3e : ckA 7 32 1 3 1 0 3 0 26 0x63210325641104156311532154115311042143214311421164200313631003125420531004200410432042100320031043103210 (.X 27 0xc44000a64000c60000a5c000c58000a5400144000133c00123c001138001038000f38000c34000a1c000a0c000a18000c2c000a080009140008040007100006100005100001100003000002000001000 1 8 16 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 22 0xa64000a5c000a54000a1c00146420144000135c20133c00125420123c000710001038000f38000510001138000914000c44000d24300c34000c2c00082c2008040 25 10)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_1l_3l : ckA 7 32 1 3 1 1 3 1 26 0x53210420632153204210432143205420642003123211032963206411541163105410631153110313641043105310431104194211 (.L 42 0x63400111800061400062800163420135800124420134800091420042400032820040c00154c00151000156000184000174000156000195c20195000184000174000154c00135800103000151000143c001348001118001020000f38000634000b3020022c00062800042400072020021c00061400040c0002000001000 13 6) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_0e_2e : ckA 7 32 1 3 0 0 2 0 26 0x63115311042104114211032143113211642063200324641004140313631003125420532054105310042043204210031043103210 (.X 27 0xc5c000c50000c58000a6400184c001754001654001354001448001348000c44000a14000c40000a3c000c38000a34000c2c000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 4 (.L 15 0xc44000c40000c38000c2c00094420091000084020081000073820070400062c20060400040c00010c00050c0 17 12) (.L 19 0xc5c000c58000c50000c2c00175400165400144800062c20060400135400134800010000184c000200001960300a64000a08000a1400050c0 23 12)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_0l_2l : ckA 7 32 1 3 0 1 2 1 15 0x32863206420031354203210631053106410541043104210041843205320 (.L 32 0xa10028910100928000910028124110124100904000110000128000a10000c28300c2c000d2c000128000034200100000904000e24000d2c000c2c00082c00062c0001280009100001100007202007100005182005100003100003080001000 4 10) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_9e_8e : ckA 7 32 1 3 9 0 8 0 20 0x53204320041004200421041163200312032003104210321053104310541442114311541503136310 (.X 29 0xc2c000134000c2800010000124c00113000103000122400112400102400013c000c2c000f10000138000438000134000c28000b28000920000b20000a2000071800091800081800071400061400040c0003080001000 6 7 16 (.L 6 0xc2c000c28000b20000a200008180007180 11 12) (.L 23 0x928029224101224024848101228048b28101220000920000928000b28000a20000c2800122c000c2c000b20000a2000122000124c000d4c3001340001000007002007180 10 9)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_9l_8l : ckA 7 32 1 3 9 1 8 1 27 0x641963116320631003210421031003205320642063213210531043100313641842113211531143110312421004204321532143205420 (.X 28 0x141800011400064c000668000664000958000a54000a0c00183000173000163000153000143c00133c000148000c44000640000534000f34000e34000c2c000a1c00091c00081c0006100005100003080001000 2 3 16 (.L 18 0x61000141800064c00051000143c00133c000534000f34000e34001738301730001530001630000a54000958000a0c00090c0003080 4 6) (.X 3 0x6400002402003080 4 5 3 (.L 17 0x1730001530001630000e5c200e34000a54000958000f34000a1c00091c00143c00081c0014180019203006640006100005100 12 23) (.L 12 0x1830000c44001730001260200148000044200100000e5c200e340001140005340005100 12 24))) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_6 :
    ckA 7 32 1 3 9 0 11 0 20 0x63100411042103130321321153254321321043105310042003100320421143115415421003120410 (.L 34 0x704000604000804000100000b1c000b18000808000200000b28000a08000a2400132430134000104800104400121400111400103c000e3c000b28000b1c000e30000d30000808000a08000b18000a2400080400070400060400051000040c0002000001000 1 7) = true ∧
    ckA 7 32 1 3 9 1 11 1 26 0x63296419631153110421041142110321431132116420632064100313631003125420532054105310042043204210031043103210 (.X 27 0xc54000a64000c48000a60000c50000a5c00164400154c00144c00114c001240001140000c3c000a14000c38000c34000c2c000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 15 0xc3c000c38000c34000c2c00093c20091000083820081000073420070400062c20060400040c00010c00050c0 15 12) (.L 19 0xc54000c50000c48000c2c00154c00144c00124000062c20060400114c001140000100001644000200001758300a5c000a08000a1400050c0 21 12)) = true ∧
    ckA 7 32 1 3 8 0 10 0 11 0x3100320031204200410541443103210421053244320 (.L 26 0xa00028200100a00000200028300108300100308000300000a0c000a08000a20000920000a0c00090c000720000a200009200008180007080003080006080002100005100003000002000001000 0 10) = true ∧
    ckA 7 32 1 3 8 1 10 1 26 0x53106411631103106420632804213210032064186321431004100313631003124210042043205420531142115411431143215321 (.X 27 0x11000123800193800044c001258001828001728001628001530001430001330001244000a44000c40000a3c000e24000724000a34000934000c2c000a200009200007180005080004080003080001000 14 25 16 (.L 11 0x1628000a44000a34000a20001258001244000934000920001238000e240019380 10 22) (.L 22 0xa20000a3c00172800182800092000003c20010000055c20050800036020030800072400011000040800071800044c001518301530001330000c2c00192c2019380 8 10)) = true ∧
    ckA 7 32 1 3 1 0 9 1 27 0x631004155310321064200320632103106419531163200312631103134211042154205320032143113211431004204320421043215321 (.X 28 0x1714001754000d68000130000d64000d2000056000174c000d5800153c00043c00143c00133c000f4800111c000c1c000d40000f38000d2c000c2c0003280003240008180007180005080004080003080001000 0 1 15 (.L 18 0x153c00133c00043c00175400174c000408001714000508000560001a60300d68000d2c000d20000c2c0008180001300001180001000 15 21) (.X 3 0x143c0000502001000 2 4 3 (.L 12 0xd68000d58000d40001868200560000a582003280009402003240005080003080004080 26 13) (.L 17 0xd68000d2c000d20001868200560000c2c000818001714000c1c00071800174c00111c00133c000e44300f3800043c0004080 26 13))) = true ∧
    ckA 7 32 1 3 1 1 9 0 4 0x419421154154311 (.L 3 0x20c0002000001000 3 2) = true ∧
    ckA 6 0 1 4 1 0 0 0 23 0x34100421542004105421051442100420351104120515352005204211352154113411041352110521541052103510 (.X 29 0x1340000954000b50000258001058000848000214001514001414001334001234000d28000d4400103c000d3c000e10000810000e1c000d1c000530000b04000a0400091800081800071800050c00040c0002000001000 5 2 8 (.L 11 0x1334000d3c000d2800134000103c000a040010580001000002580002000002140 13 19) (.X 10 0x1234000d1c000d28000a04000b04000b5000151400141400050c0002140 3 4 3 (.L 7 0xd1c001234000e1c000848000e1000081000040c0 7 13) (.L 15 0x918024818100818019220100920000848001218001234000d1c00071800091800095400151400050c00040c0 6 9))) = true ∧
    ckA 6 0 1 4 1 1 0 1 19 0x3520542104203510041254115210052005185410041354204210342005213521351105195211 (.L 37 0xb38001038000c2c000640000c4800061400074800071400072000042000040000092000030000093c000c2c00110c000c48000748000640001138000b38001038000c3c00093c000e34000d08000c28000b280007200009200004040007140006140004000003000002000001000 14 11) = true ∧
    ckA 6 0 1 4 1 0 3 0 19 0x425541154215410041034103510052005105210351105213521521104124210042004130515 (.X 23 0x704000e1000044000014800042c000844000444000428001018000d3c00013c000c3c000e0c000d0c000c24000b24000a240008140007140006140004080003080001000 5 7 4 (.L 15 0xe1000040800042c000428000e0c000308000b24000a24000d0c000c24000d3c000c3c00013c0007040007140 4 14) (.L 7 0x4440004400008440010180008140006140007140 17 4)) = true ∧
    ckA 6 0 1 4 1 1 3 1 16 0x5410041354115421351135105420352004125210052052110519342104294211 (.L 24 0xf38000938000f28000920000a18000620000614000714000d1c000f28000730000f38000938000d2c000c08000b10000a1800092000062000071400061400040c0002000001000 14 15) = true ∧
    ckA 6 0 1 4 0 0 2 0 21 0x51135110514521105210413541004103410421054203510052035205210042104120424541142113411 (.X 25 0x143c00053c000d1000040800024c000420001444001344000f28000448000f40001140000c38000f38000938000d2c000c2c000a1c00091800081800071800050400040c0002000001000 6 8 4 (.L 7 0xf38000f28000938000a1c0009180007180008180 14 15) (.L 18 0xf3800143c000f4000053c000c38001444001140000504000c2c001344000100000d2c00024c000200000d100004080004200008180 14 15)) = true ∧
    ckA 6 0 1 4 0 1 2 1 16 0x5410541104135420041254213521351105215211351005185210342004284210 (.L 24 0xb28000b38000928000838000918000818000718000d1c000d3c000f14000d1c000b38000838000d30000230000b2800092800091800081800071800050c00040c0002000001000 10 11) = true ∧
    ckA 6 0 1 4 5 0 4 0 21 0x52135150410042034205420541134114211042104135211051104120510052052103514421054103410 (.X 31 0xa04000e1c000a3c000a2c000a2000092000142800120800110800142400024000094c000a0400121c00111c00061c000e1c000a3c00103c000c34000e34000c2c000a2c000a2000092000071400061000051000040c0002000001000 0 2 9 (.L 5 0x121c00111c0012080011080002000 7 18) (.L 13 0x111c000e1c001108000e34000240000c3400103c000c2c000a3c000a2c000a040001000002000 7 17)) = true ∧
    ckA 6 0 1 4 5 1 4 1 17 0x52100520352054205421041234200420421004133518541005213521521154113519 (.L 29 0xa34000734000a2000041c000920000408000b24000308000b3c00103c00033000103800041c000b3c00103c000e34000a34000734000b30000330000b24000b04000a200009200007140006140004080003080001000 13 10) = true ∧
    ckA 6 0 1 4 5 0 7 0 18 0x541034104210041004203510052004130421041252100510421134250511052135155211 (.L 32 0xe20000d20000b20000818000e3c000f34000b1c000718000f40000c1c001140000c44000e3c001128000328000a08001140000f40000f34000e20000b20000d20000c1c000b1c000a240005240008180007180005100003000002000001000 8 14) = true ∧
    ckA 6 0 1 4 5 1 7 1 12 0x542035205210041335105410052054113519041234295421 (.L 15 0x71800091c00081800082c000a2c000a2400052400091c00081800071800050800040800040c0002000001000 6 7) = true ∧
    ckA 6 0 1 4 4 0 6 0 20 0x5210511351152110412051005200421541142113411042004103424421052103514041334105410 (.L 41 0x200001308000248000c08000100001340001240000c28000114001140000a24000714000b44000b24000f1c000f2c00083c001308000c08000f1c000f38000f2c000248000b44001340001240001140000f34000e10000d10000604000c28000b24000a2400081400071400061400011400040c0002000001000 0 2) = true ∧
    ckA 6 0 1 4 4 1 6 1 12 0x352135115211052154215411041254203428041335185410 (.L 15 0x61400062800071400072c00092c00092800062800092000022000021000071400061400040c0002000001000 5 6) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_102_9e_11e : ckA 7 32 1 3 9 0 11 0 20 0x63100411042103130321321153254321321043105310042003100320421143115415421003120410 (.L 34 0x704000604000804000100000b1c000b18000808000200000b28000a08000a2400132430134000104800104400121400111400103c000e3c000b28000b1c000e30000d30000808000a08000b18000a2400080400070400060400051000040c0002000001000 1 7) = true := g_6.1
lemma c_102_9l_11l : ckA 7 32 1 3 9 1 11 1 26 0x63296419631153110421041142110321431132116420632064100313631003125420532054105310042043204210031043103210 (.X 27 0xc54000a64000c48000a60000c50000a5c00164400154c00144c00114c001240001140000c3c000a14000c38000c34000c2c000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 15 0xc3c000c38000c34000c2c00093c20091000083820081000073420070400062c20060400040c00010c00050c0 15 12) (.L 19 0xc54000c50000c48000c2c00154c00144c00124000062c20060400114c001140000100001644000200001758300a5c000a08000a1400050c0 21 12)) = true := g_6.2.1
lemma c_102_8e_10e : ckA 7 32 1 3 8 0 10 0 11 0x3100320031204200410541443103210421053244320 (.L 26 0xa00028200100a00000200028300108300100308000300000a0c000a08000a20000920000a0c00090c000720000a200009200008180007080003080006080002100005100003000002000001000 0 10) = true := g_6.2.2.1
lemma c_102_8l_10l : ckA 7 32 1 3 8 1 10 1 26 0x53106411631103106420632804213210032064186321431004100313631003124210042043205420531142115411431143215321 (.X 27 0x11000123800193800044c001258001828001728001628001530001430001330001244000a44000c40000a3c000e24000724000a34000934000c2c000a200009200007180005080004080003080001000 14 25 16 (.L 11 0x1628000a44000a34000a20001258001244000934000920001238000e240019380 10 22) (.L 22 0xa20000a3c00172800182800092000003c20010000055c20050800036020030800072400011000040800071800044c001518301530001330000c2c00192c2019380 8 10)) = true := g_6.2.2.2.1
lemma c_102_1e_9l : ckA 7 32 1 3 1 0 9 1 27 0x631004155310321064200320632103106419531163200312631103134211042154205320032143113211431004204320421043215321 (.X 28 0x1714001754000d68000130000d64000d2000056000174c000d5800153c00043c00143c00133c000f4800111c000c1c000d40000f38000d2c000c2c0003280003240008180007180005080004080003080001000 0 1 15 (.L 18 0x153c00133c00043c00175400174c000408001714000508000560001a60300d68000d2c000d20000c2c0008180001300001180001000 15 21) (.X 3 0x143c0000502001000 2 4 3 (.L 12 0xd68000d58000d40001868200560000a582003280009402003240005080003080004080 26 13) (.L 17 0xd68000d2c000d20001868200560000c2c000818001714000c1c00071800174c00111c00133c000e44300f3800043c0004080 26 13))) = true := g_6.2.2.2.2.1
lemma c_102_1l_9e : ckA 7 32 1 3 1 1 9 0 4 0x419421154154311 (.L 3 0x20c0002000001000 3 2) = true := g_6.2.2.2.2.2.1
lemma c_110_1e_0e : ckA 6 0 1 4 1 0 0 0 23 0x34100421542004105421051442100420351104120515352005204211352154113411041352110521541052103510 (.X 29 0x1340000954000b50000258001058000848000214001514001414001334001234000d28000d4400103c000d3c000e10000810000e1c000d1c000530000b04000a0400091800081800071800050c00040c0002000001000 5 2 8 (.L 11 0x1334000d3c000d2800134000103c000a040010580001000002580002000002140 13 19) (.X 10 0x1234000d1c000d28000a04000b04000b5000151400141400050c0002140 3 4 3 (.L 7 0xd1c001234000e1c000848000e1000081000040c0 7 13) (.L 15 0x918024818100818019220100920000848001218001234000d1c00071800091800095400151400050c00040c0 6 9))) = true := g_6.2.2.2.2.2.2.1
lemma c_110_1l_0l : ckA 6 0 1 4 1 1 0 1 19 0x3520542104203510041254115210052005185410041354204210342005213521351105195211 (.L 37 0xb38001038000c2c000640000c4800061400074800071400072000042000040000092000030000093c000c2c00110c000c48000748000640001138000b38001038000c3c00093c000e34000d08000c28000b280007200009200004040007140006140004000003000002000001000 14 11) = true := g_6.2.2.2.2.2.2.2.1
lemma c_110_1e_3e : ckA 6 0 1 4 1 0 3 0 19 0x425541154215410041034103510052005105210351105213521521104124210042004130515 (.X 23 0x704000e1000044000014800042c000844000444000428001018000d3c00013c000c3c000e0c000d0c000c24000b24000a240008140007140006140004080003080001000 5 7 4 (.L 15 0xe1000040800042c000428000e0c000308000b24000a24000d0c000c24000d3c000c3c00013c0007040007140 4 14) (.L 7 0x4440004400008440010180008140006140007140 17 4)) = true := g_6.2.2.2.2.2.2.2.2.1
lemma c_110_1l_3l : ckA 6 0 1 4 1 1 3 1 16 0x5410041354115421351135105420352004125210052052110519342104294211 (.L 24 0xf38000938000f28000920000a18000620000614000714000d1c000f28000730000f38000938000d2c000c08000b10000a1800092000062000071400061400040c0002000001000 14 15) = true := g_6.2.2.2.2.2.2.2.2.2.1
lemma c_110_0e_2e : ckA 6 0 1 4 0 0 2 0 21 0x51135110514521105210413541004103410421054203510052035205210042104120424541142113411 (.X 25 0x143c00053c000d1000040800024c000420001444001344000f28000448000f40001140000c38000f38000938000d2c000c2c000a1c00091800081800071800050400040c0002000001000 6 8 4 (.L 7 0xf38000f28000938000a1c0009180007180008180 14 15) (.L 18 0xf3800143c000f4000053c000c38001444001140000504000c2c001344000100000d2c00024c000200000d100004080004200008180 14 15)) = true := g_6.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_0l_2l : ckA 6 0 1 4 0 1 2 1 16 0x5410541104135420041254213521351105215211351005185210342004284210 (.L 24 0xb28000b38000928000838000918000818000718000d1c000d3c000f14000d1c000b38000838000d30000230000b2800092800091800081800071800050c00040c0002000001000 10 11) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_5e_4e : ckA 6 0 1 4 5 0 4 0 21 0x52135150410042034205420541134114211042104135211051104120510052052103514421054103410 (.X 31 0xa04000e1c000a3c000a2c000a2000092000142800120800110800142400024000094c000a0400121c00111c00061c000e1c000a3c00103c000c34000e34000c2c000a2c000a2000092000071400061000051000040c0002000001000 0 2 9 (.L 5 0x121c00111c0012080011080002000 7 18) (.L 13 0x111c000e1c001108000e34000240000c3400103c000c2c000a3c000a2c000a040001000002000 7 17)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_5l_4l : ckA 6 0 1 4 5 1 4 1 17 0x52100520352054205421041234200420421004133518541005213521521154113519 (.L 29 0xa34000734000a2000041c000920000408000b24000308000b3c00103c00033000103800041c000b3c00103c000e34000a34000734000b30000330000b24000b04000a200009200007140006140004080003080001000 13 10) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_5e_7e : ckA 6 0 1 4 5 0 7 0 18 0x541034104210041004203510052004130421041252100510421134250511052135155211 (.L 32 0xe20000d20000b20000818000e3c000f34000b1c000718000f40000c1c001140000c44000e3c001128000328000a08001140000f40000f34000e20000b20000d20000c1c000b1c000a240005240008180007180005100003000002000001000 8 14) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_5l_7l : ckA 6 0 1 4 5 1 7 1 12 0x542035205210041335105410052054113519041234295421 (.L 15 0x71800091c00081800082c000a2c000a2400052400091c00081800071800050800040800040c0002000001000 6 7) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_4e_6e : ckA 6 0 1 4 4 0 6 0 20 0x5210511351152110412051005200421541142113411042004103424421052103514041334105410 (.L 41 0x200001308000248000c08000100001340001240000c28000114001140000a24000714000b44000b24000f1c000f2c00083c001308000c08000f1c000f38000f2c000248000b44001340001240001140000f34000e10000d10000604000c28000b24000a2400081400071400061400011400040c0002000001000 0 2) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_4l_6l : ckA 6 0 1 4 4 1 6 1 12 0x352135115211052154215411041254203428041335185410 (.L 15 0x61400062800071400072c00092c00092800062800092000022000021000071400061400040c0002000001000 5 6) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_7 :
    ckA 6 0 1 4 1 0 5 1 19 0x3520052034205211542005213521542134105210541035104210042004130515041235195411 (.X 26 0xe10000420000d10000f34000e48000948000244000944000640000e40000c3c000f34000e10000d10000c2c00022c000628000420000a2000091c00081c00061400021400040c0002000001000 5 6 4 (.L 10 0xe10000420000e4800081c00094800091c0009440002440002140006140 4 14) (.L 7 0xe10000420000e40000a200006400006280006140 4 14)) = true ∧
    ckA 6 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 7 0 1 4 1 0 0 0 29 0x52114211051404103521642154210420341054103411641135115411051505216410042164200413652035103520421054203420041252100520 (.X 36 0x126c001c60000550001c34000564001c40001b2c000428000418001708001a0800110800190800185800175800055400025400144c00074c000c4c00123c00113c00103c000e24000d24000c24000b24000a2400042000092000070400060400050c00040c0002000001000 0 1 3 (.X 6 0x17080011080019080002540002000001000 15 17 19 (.L 18 0xd24000c24000a24001c34000c4c000428001c6000144c00040c00185800055000050c00175800055400170800025400110800113c0 9 13) (.L 17 0x190800025400056400055400055000144c000c4c000c24000b24000d24001b2c001c3400126c001c4000123c00103c00113c0 2 25)) (.L 11 0xc24000a24000920000c4c00042800042000074c0004180007040006040001000 9 12)) = true ∧
    ckA 7 0 1 4 1 1 0 1 26 0x54216421542035113521541064106520651064200413342004204210052152110519641135103520052005185210541104126511 (.X 44 0x16000013400011400012000010000123c000b3c00103c00022000020000133c00113c000258000e5c001748001564001718000160001960001740000134001628001528000b2800135000115000075000133c00123c00113c00103c000e30000d30000510000b24000a2400022000012000070c00060c00050c00040c0002000001000 3 5 3 (.L 7 0x123c00103c00174800174000171800060c00050c0 15 18) (.L 14 0xb3c00103c000b28001740001528000e5c001564000e30001960000d3000016000013400011400050c0 15 11)) = true ∧
    ckA 7 0 1 4 1 0 3 0 26 0x4250515642154216511641154113521052135115211041304126520542064105410352005203510051052100420341004104210 (.X 32 0xe44000d5c000e64000d54000e60000d5000125800175800154c00104c00144c00123c00113c00103c000e30000d1c000d0c000d14000e28000d04000c2c00082c000624000a240002240008100007100006100005100003000002000001000 9 10 19 (.L 13 0xd1c000d14000d0c000d04000710000510000300000100000610000200000624000224000a240 7 13) (.L 20 0xd5c000d54000d50000d1c00175800154c00144c00071000125800104c00081000123c00103c00082c00113c000c2c000e44000e30000e28000a240 23 13)) = true ∧
    ckA 7 0 1 4 1 1 3 1 23 0x64215421651164115411351105195211342104294211041204136520642054206510641054103520052035105210 (.L 42 0xa24000a20000a18000a1400091c00081c00061000051000031c000110000300000100000200000b08000b4c001348000b58000b50000b4c001654000e5400144800114800134800113c00103c000e30000d30000a24000b08000a20000a18000a1400091c00031c00081c0006100001100005100003000002000001000 9 10) = true ∧
    ckA 7 0 1 4 0 0 2 0 26 0x64115411052135110511521104213411421104240514041304126520642054206510641054103520052035105210341004104210 (.X 32 0xe5c000e4c000e54000d64001660001960001260001750001650001550001344001244000e30000d14000e2c000d40000e24000d3c000e20000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 13 0xe30000e2c000e24000e20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 14) (.L 20 0xe5c000e54000e4c000e2000175000155000134400081c00165000124400021c001660001260000200001960000100000d64000d04000d1400050c0 23 14)) = true ∧
    ckA 7 0 1 4 0 1 2 1 25 0x412642154216511641154113521052135115211041365206420542065106410541035200520351005185210342004284210 (.L 51 0x185c00185400185000181800175800154c00144c00060c00125800104c00070c00123c00103c00072c00113c000d2c000e44000e34000e24000920000e4400185c00185400185000125800175800154c00104c00144c00123c00113c00103c000e34000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 23 24) = true ∧
    ckA 7 0 1 4 5 0 4 0 24 0x341154116411421154200410342005205410341005100412421004206410642004210413521035140521051135155211 (.X 29 0xc2800145c00165c00165400123000153000141c00084c00114c00122c00112c00093c000c40000540000b38000f38000c34000534000c28000b280009180008180007180003180002180005100003000002000001000 10 11 4 (.L 14 0x91800071800093c00141c000f3800145c000b3800165c00122c001654001230001530000c28000b280 6 9) (.L 9 0x81800091800084c00093c00114c000f3800112c000b38000b280 6 8)) = true ∧
    ckA 7 0 1 4 5 1 4 1 24 0x642054213521641065106421041234200420421054206520651164113519541152110413052154103518352005205210 (.X 33 0x1244000f4400110400063000061400103400164800065c000d5c000650000754001654000d0800141000064c00044c000b44001244000f44000a44001104001038000f38000630000d30000b20000a2000092000071400061400040c0002000001000 0 1 3 (.L 7 0x65c000630000d5c000d30000d080002000001000 23 6) (.L 14 0x61400065c000714000d5c000754001034001654001038001648000f38001244000f440011040001000 5 6)) = true ∧
    ckA 7 0 1 4 5 0 7 0 19 0x6410051104213425421104130521051034105410351052100520041052113515421004120420 (.L 35 0x114000100000b0400011800021400020000072c00071800022800072000092800092000122400072c001234001134001034001224001110001038000f38000d30000430000b0400022800092800072000092000071800011800021400011400040c0002000001000 5 1) = true ∧
    ckA 7 0 1 4 5 1 7 1 19 0x6511641164215411351904120520521035206510351054213429652054206420041354106410 (.L 36 0x90800020000021400020c00090400010000041400040c00080400042800082c000b28000c2c000d30001234000908000d4400123c00113c000d40000740000f38000d3000082c000c2c000428000b2800090400080400071800021400041400020c00040c0002000001000 2 9) = true ∧
    ckA 7 0 1 4 4 0 6 0 22 0x410042034110412541164110413421104214210342405100520351452100511351105215211641034105410 (.L 44 0x63c000f10000f34000f0800060c00040c000e3400020000050c001338000100000544001344000c0400114000153000124000125400063c001228000f08001224001250001338001530001430000544001344000c2c001240001140000f10000f34000e34000c04000b04000a1c00091c00081c00060c00050c00040c0002000001000 15 6) = true ∧
    ckA 7 0 1 4 4 1 6 1 22 0x6410652064200521521104136510351165116421352154215210052004125411641154203520342854103518 (.L 44 0x734000714000730000720000d18000614000c28000920000e18000b2800090c000e44000b4400040c00124400141000104800073000073400144000134000154000150400141000131000090c00040c001048000e44000b4400124400103c00013c000e18000d18000c28000b280007200009200007140006140004080003080001000 13 7) = true ∧
    ckA 7 0 1 4 9 0 8 0 26 0x5106420052104200410521004120520351154203420341142110421641154116515521104130511421035106410651434105410 (.X 46 0x181c00031c00073000171c00071800164c000b4c00135400134800172000081800144800194c00010000106000112000172000195000045000194c00164c00181c00171c001614001354000554001448001348001128000e28000b2800103c00053c000e34000308000730000d30000b24000a240008180007180005040004000003000002000001000 0 3 19 (.L 7 0x164c0013540016140005540005040001000003000 19 22) (.L 14 0x164c000b4c001614000b2800053c000e2800103c000e34001060000d3000181c00073000031c0003000 19 22)) = true ∧
    ckA 7 0 1 4 9 1 8 1 29 0x34104210521035106518042004100520651964110412642035203420652054203511642135215421521105215410641004130421541142113411 (.X 36 0x1a40000670001a5400176c00166c001c6c001b3c000664001a64001308000c08001110000e10001810001748001648000b48001548001448001348001134001034000f34000e34000a20000c20000b24000a2400041c00081c00061400041400040c00010c0002000001000 5 6 19 (.X 6 0x1110000e1000041c00040c0004140006140 7 8 4 (.L 17 0x1110000e10001134000e34001034001a40001a54001548000b48001348000b24001308000a24000c08000a20000c2000081c0 4 17) (.L 18 0x1548001748001348001a5400176c001308001a40001b3c000200001034000f3400010000113400010c00111000040c00041c00081c0 18 21)) (.L 11 0x174800164800154800176c00166c001a54001c6c001a640006700006640006140 18 23)) = true ∧
    ckA 7 0 1 4 9 0 11 0 23 0x42115410342164255421042105216410051104135211351104103410042042105411651505103510041252100520 (.L 43 0xa08000220000210000200000a1c00081c00040400010000091c00030400095400150c000f54000f34001134001034000e34001644000c40000c38001650000a08000f5400095400022000021000150c001448001348001134001034000f34000e34000c2c00062c000a1c00091c00081c0006140004040003040002000001000 2 10) = true ∧
    ckA 7 0 1 4 9 1 11 1 26 0x64296519641154110521351105115211042134114211041304126520642054206510641054103520052035105210341004104210 (.X 32 0xe54000d64000e44000d60000e4c000d5c00145800175800105800154800144800134800113c00103c000e30000d14000e2c000e24000e20000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 13 0xe30000e2c000e24000e20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 14) (.L 20 0xe54000e4c000e44000e2000154800134800113c00081c00144800103c00021c001458001058000200001758000100000d5c000d04000d1400050c0 21 14)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_110_1e_5l : ckA 6 0 1 4 1 0 5 1 19 0x3520052034205211542005213521542134105210541035104210042004130515041235195411 (.X 26 0xe10000420000d10000f34000e48000948000244000944000640000e40000c3c000f34000e10000d10000c2c00022c000628000420000a2000091c00081c00061400021400040c0002000001000 5 6 4 (.L 10 0xe10000420000e4800081c00094800091c0009440002440002140006140 4 14) (.L 7 0xe10000420000e40000a200006400006280006140 4 14)) = true := g_7.1
lemma c_110_1l_5e : ckA 6 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true := g_7.2.1
lemma c_111_1e_0e : ckA 7 0 1 4 1 0 0 0 29 0x52114211051404103521642154210420341054103411641135115411051505216410042164200413652035103520421054203420041252100520 (.X 36 0x126c001c60000550001c34000564001c40001b2c000428000418001708001a0800110800190800185800175800055400025400144c00074c000c4c00123c00113c00103c000e24000d24000c24000b24000a2400042000092000070400060400050c00040c0002000001000 0 1 3 (.X 6 0x17080011080019080002540002000001000 15 17 19 (.L 18 0xd24000c24000a24001c34000c4c000428001c6000144c00040c00185800055000050c00175800055400170800025400110800113c0 9 13) (.L 17 0x190800025400056400055400055000144c000c4c000c24000b24000d24001b2c001c3400126c001c4000123c00103c00113c0 2 25)) (.L 11 0xc24000a24000920000c4c00042800042000074c0004180007040006040001000 9 12)) = true := g_7.2.2.1
lemma c_111_1l_0l : ckA 7 0 1 4 1 1 0 1 26 0x54216421542035113521541064106520651064200413342004204210052152110519641135103520052005185210541104126511 (.X 44 0x16000013400011400012000010000123c000b3c00103c00022000020000133c00113c000258000e5c001748001564001718000160001960001740000134001628001528000b2800135000115000075000133c00123c00113c00103c000e30000d30000510000b24000a2400022000012000070c00060c00050c00040c0002000001000 3 5 3 (.L 7 0x123c00103c00174800174000171800060c00050c0 15 18) (.L 14 0xb3c00103c000b28001740001528000e5c001564000e30001960000d3000016000013400011400050c0 15 11)) = true := g_7.2.2.2.1
lemma c_111_1e_3e : ckA 7 0 1 4 1 0 3 0 26 0x4250515642154216511641154113521052135115211041304126520542064105410352005203510051052100420341004104210 (.X 32 0xe44000d5c000e64000d54000e60000d5000125800175800154c00104c00144c00123c00113c00103c000e30000d1c000d0c000d14000e28000d04000c2c00082c000624000a240002240008100007100006100005100003000002000001000 9 10 19 (.L 13 0xd1c000d14000d0c000d04000710000510000300000100000610000200000624000224000a240 7 13) (.L 20 0xd5c000d54000d50000d1c00175800154c00144c00071000125800104c00081000123c00103c00082c00113c000c2c000e44000e30000e28000a240 23 13)) = true := g_7.2.2.2.2.1
lemma c_111_1l_3l : ckA 7 0 1 4 1 1 3 1 23 0x64215421651164115411351105195211342104294211041204136520642054206510641054103520052035105210 (.L 42 0xa24000a20000a18000a1400091c00081c00061000051000031c000110000300000100000200000b08000b4c001348000b58000b50000b4c001654000e5400144800114800134800113c00103c000e30000d30000a24000b08000a20000a18000a1400091c00031c00081c0006100001100005100003000002000001000 9 10) = true := g_7.2.2.2.2.2.1
lemma c_111_0e_2e : ckA 7 0 1 4 0 0 2 0 26 0x64115411052135110511521104213411421104240514041304126520642054206510641054103520052035105210341004104210 (.X 32 0xe5c000e4c000e54000d64001660001960001260001750001650001550001344001244000e30000d14000e2c000d40000e24000d3c000e20000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 13 0xe30000e2c000e24000e20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 14) (.L 20 0xe5c000e54000e4c000e2000175000155000134400081c00165000124400021c001660001260000200001960000100000d64000d04000d1400050c0 23 14)) = true := g_7.2.2.2.2.2.2.1
lemma c_111_0l_2l : ckA 7 0 1 4 0 1 2 1 25 0x412642154216511641154113521052135115211041365206420542065106410541035200520351005185210342004284210 (.L 51 0x185c00185400185000181800175800154c00144c00060c00125800104c00070c00123c00103c00072c00113c000d2c000e44000e34000e24000920000e4400185c00185400185000125800175800154c00104c00144c00123c00113c00103c000e34000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 23 24) = true := g_7.2.2.2.2.2.2.2.1
lemma c_111_5e_4e : ckA 7 0 1 4 5 0 4 0 24 0x341154116411421154200410342005205410341005100412421004206410642004210413521035140521051135155211 (.X 29 0xc2800145c00165c00165400123000153000141c00084c00114c00122c00112c00093c000c40000540000b38000f38000c34000534000c28000b280009180008180007180003180002180005100003000002000001000 10 11 4 (.L 14 0x91800071800093c00141c000f3800145c000b3800165c00122c001654001230001530000c28000b280 6 9) (.L 9 0x81800091800084c00093c00114c000f3800112c000b38000b280 6 8)) = true := g_7.2.2.2.2.2.2.2.2.1
lemma c_111_5l_4l : ckA 7 0 1 4 5 1 4 1 24 0x642054213521641065106421041234200420421054206520651164113519541152110413052154103518352005205210 (.X 33 0x1244000f4400110400063000061400103400164800065c000d5c000650000754001654000d0800141000064c00044c000b44001244000f44000a44001104001038000f38000630000d30000b20000a2000092000071400061400040c0002000001000 0 1 3 (.L 7 0x65c000630000d5c000d30000d080002000001000 23 6) (.L 14 0x61400065c000714000d5c000754001034001654001038001648000f38001244000f440011040001000 5 6)) = true := g_7.2.2.2.2.2.2.2.2.2.1
lemma c_111_5e_7e : ckA 7 0 1 4 5 0 7 0 19 0x6410051104213425421104130521051034105410351052100520041052113515421004120420 (.L 35 0x114000100000b0400011800021400020000072c00071800022800072000092800092000122400072c001234001134001034001224001110001038000f38000d30000430000b0400022800092800072000092000071800011800021400011400040c0002000001000 5 1) = true := g_7.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_5l_7l : ckA 7 0 1 4 5 1 7 1 19 0x6511641164215411351904120520521035206510351054213429652054206420041354106410 (.L 36 0x90800020000021400020c00090400010000041400040c00080400042800082c000b28000c2c000d30001234000908000d4400123c00113c000d40000740000f38000d3000082c000c2c000428000b2800090400080400071800021400041400020c00040c0002000001000 2 9) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_4e_6e : ckA 7 0 1 4 4 0 6 0 22 0x410042034110412541164110413421104214210342405100520351452100511351105215211641034105410 (.L 44 0x63c000f10000f34000f0800060c00040c000e3400020000050c001338000100000544001344000c0400114000153000124000125400063c001228000f08001224001250001338001530001430000544001344000c2c001240001140000f10000f34000e34000c04000b04000a1c00091c00081c00060c00050c00040c0002000001000 15 6) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_4l_6l : ckA 7 0 1 4 4 1 6 1 22 0x6410652064200521521104136510351165116421352154215210052004125411641154203520342854103518 (.L 44 0x734000714000730000720000d18000614000c28000920000e18000b2800090c000e44000b4400040c00124400141000104800073000073400144000134000154000150400141000131000090c00040c001048000e44000b4400124400103c00013c000e18000d18000c28000b280007200009200007140006140004080003080001000 13 7) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_9e_8e : ckA 7 0 1 4 9 0 8 0 26 0x5106420052104200410521004120520351154203420341142110421641154116515521104130511421035106410651434105410 (.X 46 0x181c00031c00073000171c00071800164c000b4c00135400134800172000081800144800194c00010000106000112000172000195000045000194c00164c00181c00171c001614001354000554001448001348001128000e28000b2800103c00053c000e34000308000730000d30000b24000a240008180007180005040004000003000002000001000 0 3 19 (.L 7 0x164c0013540016140005540005040001000003000 19 22) (.L 14 0x164c000b4c001614000b2800053c000e2800103c000e34001060000d3000181c00073000031c0003000 19 22)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_9l_8l : ckA 7 0 1 4 9 1 8 1 29 0x34104210521035106518042004100520651964110412642035203420652054203511642135215421521105215410641004130421541142113411 (.X 36 0x1a40000670001a5400176c00166c001c6c001b3c000664001a64001308000c08001110000e10001810001748001648000b48001548001448001348001134001034000f34000e34000a20000c20000b24000a2400041c00081c00061400041400040c00010c0002000001000 5 6 19 (.X 6 0x1110000e1000041c00040c0004140006140 7 8 4 (.L 17 0x1110000e10001134000e34001034001a40001a54001548000b48001348000b24001308000a24000c08000a20000c2000081c0 4 17) (.L 18 0x1548001748001348001a5400176c001308001a40001b3c000200001034000f3400010000113400010c00111000040c00041c00081c0 18 21)) (.L 11 0x174800164800154800176c00166c001a54001c6c001a640006700006640006140 18 23)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_9e_11e : ckA 7 0 1 4 9 0 11 0 23 0x42115410342164255421042105216410051104135211351104103410042042105411651505103510041252100520 (.L 43 0xa08000220000210000200000a1c00081c00040400010000091c00030400095400150c000f54000f34001134001034000e34001644000c40000c38001650000a08000f5400095400022000021000150c001448001348001134001034000f34000e34000c2c00062c000a1c00091c00081c0006140004040003040002000001000 2 10) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_9l_11l : ckA 7 0 1 4 9 1 11 1 26 0x64296519641154110521351105115211042134114211041304126520642054206510641054103520052035105210341004104210 (.X 32 0xe54000d64000e44000d60000e4c000d5c00145800175800105800154800144800134800113c00103c000e30000d14000e2c000e24000e20000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 13 0xe30000e2c000e24000e20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 14) (.L 20 0xe54000e4c000e44000e2000154800134800113c00081c00144800103c00021c001458001058000200001758000100000d5c000d04000d1400050c0 21 14)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_8 :
    ckA 7 0 1 4 8 0 10 0 14 0x5200510041004206514541042103410342004125210642435105420 (.L 50 0x100004a00100a0002830010030000040c10040c000a0000ca10100428100a0c00cb28100100000604100118000600000718000b28000b0c000b1c000400000a04000b10000428000b1c000a1c000300000b10000d10000b28000428000d0c00040c000a0c00043000033000051c000b1c000a1c0003040001200009200005180007180001180005000004000003000002000001000 0 1) = true ∧
    ckA 7 0 1 4 8 1 10 1 26 0x64116511041035205411542035106518652005200420521005105421041264210521351135215211641004136428541042103410 (.X 32 0x156400192c001560000b60000b5c00170400165000163800152000144400024c000e4c001210000910001110000b40000e40000b3c00013c000c1c000b34000e34000c28000b2800091800081800071800021400041400040c0002000001000 5 2 18 (.L 20 0x192c000b60000b28000b40001564001560000c28000e40001520000c1c0016380008180007180016500009180014440009100011100004140002140 11 25) (.L 13 0xb40000b34000b5c000b3c000e40000e3400170400013c000e4c00010000024c0002000002140 16 11)) = true ∧
    ckA 7 0 1 4 1 0 5 1 25 0x6411651135195411652005153510352054106410042034103420421052100520542064200412542164213521041352110521 (.X 32 0x624000610000e1800066000031400065c00124000084400103400185400175400165400083000085000025000024c00122800112800103c00023c000e2c000d2c000c2c000624000a2400081c00021c0006100005100003040002000001000 9 10 4 (.L 18 0x23c00021c00020000103c00081c000100001034000830000304000d2c000c2c000314000e2c000510000e18000610000624000a240 15 2) (.L 11 0x23c00025000021c00103c00085000081c001240000844001228001128000a240 15 2)) = true ∧
    ckA 7 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 7 0 1 4 5 0 9 1 25 0x5420421104216420052035203411041334200420541164116519641034105210541035100511052135155211041242100410 (.X 31 0x112c00156000184000184c00165c00125c00140800164400154400064400054400142400132400123800112c00023c001004000a04000f04000234000e34000230000b20000a2000091c00081c00060c00050c00040c0002000001000 8 11 18 (.L 11 0x23c000200001408000f04000100001424000a0400091c000a2000081c000b200 15 2) (.L 18 0x23400023c001408000e34000f0400142400123800100400132400125c00184000184c00165c00156000164400154400112c000b200 13 2)) = true ∧
    ckA 7 0 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 64 1 4 1 0 0 0 34 0x5411641135213511542164217421042005147411741074207520652034205420642042100412041034113520052052104211042164103410351054105211052104130515 (.X 36 0x1e84001f74002134001068002180001f0c001e0c001d70001018001b3c001a3c00193c000f6000104c001704001604001504001448000c48001348000f2c001244001038000f38000d24000c28000b280005280001200009200007100006100005100003080001080001000 4 7 18 (.L 11 0x1a3c000f38000f2c001068001038000b280010180005280006100005100007100 15 26) (.X 7 0x160400150400012000010800170400075c2007100 2 3 4 (.L 21 0x1504001604001454201448001158201244000c48000c28000b28000f2c001b3c000f60001c6c201d70002060202180001f74001e84001f0c001e0c0003080 1 21) (.L 20 0xf2c001a3c000f60000b28001068002060202180000c2800104c002134000c48001348000d240012440009200016443016040001200001080003080 11 15))) = true ∧
    ckA 8 64 1 4 1 1 0 1 33 0x742174116421542175116511641154113521052135110519521175207420041204137410652064205420751065106410541035200520351005185210342004204210 (.X 46 0x110400105c00118000111800117c001a7c201a6400104c00104800103c00093c20092000118000117000175400117c001874001e74001b70201b64001664001a6400185000175000165000155000104c00104800110400102c00061000103c000e30000730000d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 12 7 13 (.L 18 0x105c001048001750000d48200d30001850000230001874000200001e7400010000207830118000110400111800060c00070c0007300 23 16) (.L 7 0x104c001048000e4c200e30000d48200d300007300 19 16)) = true ∧
    ckA 8 64 1 4 1 0 3 0 31 0x7421042575110515741164215421651164115411352105213511521175200413741004126520542064105410352005203510051052100420341004104210 (.X 32 0xf4c000d78000f74000d70000f6c000d68001460001960001754001254001654001444001344001244000f40000d1c000d0c000d14000f38000d04000c2c00082c000624000a240002240008100007100006100005100003000002000001000 9 10 18 (.L 13 0xd1c000d14000d0c000d04000710000510000300000100000610000200000624000224000a240 7 13) (.L 25 0xd78000d70000d68000d1c00197820196000177020175400166820165400071000146000125400081000144400124400082c001344000c2c000f4c001030300f40000f38000a38200a240 30 13)) = true ∧
    ckA 8 64 1 4 1 1 3 1 30 0x741174216421542175116511641154113511051952113421042942117520041274207510041374106520642054206510641054103520052035105210 (.L 49 0xb3c000b34000b30000b2800093c20091c00083420081c00063020061000052820051000031c000110000300000100000200000e08000e74001774201758000e70000e64000e74001b70201b6800126800186420185800155800175800154c00144c001240001140000b3c000e08000b34000b30000b2800091c00031c00081c0006100001100005100003000002000001000 15 11) = true ∧
    ckA 8 64 1 4 0 0 2 0 31 0x7411641154110521351105115211042134114211752074200424751005140413741004126520642054206510641054103520052035105210341004104210 (.X 32 0xf6c000f5c000f64000d78001a70001d70001670001b60001a60001960001754001654000f50000d14000f4c000d48000f44000d40000f38000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 17 0xf50000f4c000f44000f38000c50200c28000b4c200b2800094420091c00083820081c00062800041c00060c00040c00050c0 20 15) (.L 22 0xf6c000f64000f5c000f38001b6000196000175400083820081c001a6000165400021c001a70001670000200001d70000100001e74300d78000d04000d1400050c0 27 15)) = true ∧
    ckA 8 64 1 4 0 1 2 1 32 0x74217511041274116421542165116411541135210521351152117520041374106520742064205420751065106410541035200520351005185210342004284210 (.L 58 0x1d7c001d78001d70001d18001b7c201b6800197820195c00187020185c00060c00166800145c00070c00164c00144c00073000154c000f3000115400123c301148001140000940200920001154001d7c001d78001d70001668001b6800195c00145c00185c00164c00154c00144c00114800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 31 29) = true ∧
    ckA 8 64 1 4 5 0 4 0 27 0x41064113420421004205420642004217410742042115411341104130511052152113515641034105410051005203514521004127411 (.X 32 0x15800123400113400010000176800171c001340001a04000504000404000f64001760001560001758000158001550001334000c34001234001134001038000f38000d2c000c28000b28000a240008180007180005080004080003080001000 6 8 19 (.L 7 0x1a0400015800176800175800171c0007180008180 1 26) (.L 17 0x100000158001900200f64001758000f380017600010380015600013400015500013340011503011340012340008482008180 0 1)) = true ∧
    ckA 8 64 1 4 5 1 4 1 31 0x6410521035187520742075107410541065103520041305215211642035210421342142115420652054216421052074210412751165117411641135195411 (.X 39 0xf50001b50001a5000144c001950001664201758001850000874001e60201778001d54001770000f50001b50001a5000195000185000175800153000144c001348001240000c44000e28001028000f34000e34000c2c000a2400081800071800031800051800041420040000020c2002000001000 9 10 18 (.L 9 0xf5000144c000f34001348000e34001240000e28001028000a240 20 15) (.L 13 0x1a50001b50001168200c44000b6c200c2c001530001d5400087400081800071800091c200a240 20 26)) = true ∧
    ckA 8 64 1 4 5 0 7 0 20 0x74100420041042100413042105210511521135154211342505203510341064105410521004120510 (.L 36 0x11c00010000120400014400021c00020000104800104400060800101400060c00050c00040c001048001310300f4c000f38000608001204001044000144000f34001014000f30000e24000d2c000c2c000b2800092000021c00011c00060c00050c00040c0002000001000 7 1) = true ∧
    ckA 8 64 1 4 5 1 7 1 26 0x74216421651064107520741074200413751054106520751165117411641154213429542064200412352035100520521054113519 (.L 43 0x125400124c001244001250000f5420083c00074c20081c00174420174000165020105800052000101000050800040800030800060c00066400186420182800063000174000105800125400125000052000063800124c00124400101000083c000d38200d04000b3020012c000a2400081c00060c0005080004080003080001000 21 18) = true ∧
    ckA 8 64 1 4 4 0 6 0 24 0x741105100420052004216411521035140412041042103424341005113511052152115410641004137410541142113411 (.L 47 0x40c000a1000042000044c00050c200614000a1c00081c00130400062c00091c000100000d2c000908000200000d38000248000f38000d38000a10001748300f5c000420000f58001158000f54000d54000908000f5000115000044c001304000d30000248001140000f38000d38000d2c000c2c00062c000a1c00091c00081c00061400040c0002000001000 3 4) = true ∧
    ckA 8 64 1 4 4 1 6 1 29 0x35210521542164217520521165206420741175115420342874213520041374207510651074106410351854100412521005206411651135115411 (.L 53 0x640001418001318000610001940201a6400035020030000024c200200000510001a70000100000f14001770001704000f48001b5c001648001b38001858300e60000e34001b5c001a70001770001b38000e28001a64000e60001704001648000f48001534201548001418001318000f44001244000640000f14000e30000e34000b30200b1c00092820091c00081c0006100005100003000002000001000 16 6) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_111_8e_10e : ckA 7 0 1 4 8 0 10 0 14 0x5200510041004206514541042103410342004125210642435105420 (.L 50 0x100004a00100a0002830010030000040c10040c000a0000ca10100428100a0c00cb28100100000604100118000600000718000b28000b0c000b1c000400000a04000b10000428000b1c000a1c000300000b10000d10000b28000428000d0c00040c000a0c00043000033000051c000b1c000a1c0003040001200009200005180007180001180005000004000003000002000001000 0 1) = true := g_8.1
lemma c_111_8l_10l : ckA 7 0 1 4 8 1 10 1 26 0x64116511041035205411542035106518652005200420521005105421041264210521351135215211641004136428541042103410 (.X 32 0x156400192c001560000b60000b5c00170400165000163800152000144400024c000e4c001210000910001110000b40000e40000b3c00013c000c1c000b34000e34000c28000b2800091800081800071800021400041400040c0002000001000 5 2 18 (.L 20 0x192c000b60000b28000b40001564001560000c28000e40001520000c1c0016380008180007180016500009180014440009100011100004140002140 11 25) (.L 13 0xb40000b34000b5c000b3c000e40000e3400170400013c000e4c00010000024c0002000002140 16 11)) = true := g_8.2.1
lemma c_111_1e_5l : ckA 7 0 1 4 1 0 5 1 25 0x6411651135195411652005153510352054106410042034103420421052100520542064200412542164213521041352110521 (.X 32 0x624000610000e1800066000031400065c00124000084400103400185400175400165400083000085000025000024c00122800112800103c00023c000e2c000d2c000c2c000624000a2400081c00021c0006100005100003040002000001000 9 10 4 (.L 18 0x23c00021c00020000103c00081c000100001034000830000304000d2c000c2c000314000e2c000510000e18000610000624000a240 15 2) (.L 11 0x23c00025000021c00103c00085000081c001240000844001228001128000a240 15 2)) = true := g_8.2.2.1
lemma c_111_1l_5e : ckA 7 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true := g_8.2.2.2.1
lemma c_111_5e_9l : ckA 7 0 1 4 5 0 9 1 25 0x5420421104216420052035203411041334200420541164116519641034105210541035100511052135155211041242100410 (.X 31 0x112c00156000184000184c00165c00125c00140800164400154400064400054400142400132400123800112c00023c001004000a04000f04000234000e34000230000b20000a2000091c00081c00060c00050c00040c0002000001000 8 11 18 (.L 11 0x23c000200001408000f04000100001424000a0400091c000a2000081c000b200 15 2) (.L 18 0x23400023c001408000e34000f0400142400123800100400132400125c00184000184c00165c00156000164400154400112c000b200 13 2)) = true := g_8.2.2.2.2.1
lemma c_111_5l_9e : ckA 7 0 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true := g_8.2.2.2.2.2.1
lemma c_112_1e_0e : ckA 8 64 1 4 1 0 0 0 34 0x5411641135213511542164217421042005147411741074207520652034205420642042100412041034113520052052104211042164103410351054105211052104130515 (.X 36 0x1e84001f74002134001068002180001f0c001e0c001d70001018001b3c001a3c00193c000f6000104c001704001604001504001448000c48001348000f2c001244001038000f38000d24000c28000b280005280001200009200007100006100005100003080001080001000 4 7 18 (.L 11 0x1a3c000f38000f2c001068001038000b280010180005280006100005100007100 15 26) (.X 7 0x160400150400012000010800170400075c2007100 2 3 4 (.L 21 0x1504001604001454201448001158201244000c48000c28000b28000f2c001b3c000f60001c6c201d70002060202180001f74001e84001f0c001e0c0003080 1 21) (.L 20 0xf2c001a3c000f60000b28001068002060202180000c2800104c002134000c48001348000d240012440009200016443016040001200001080003080 11 15))) = true := g_8.2.2.2.2.2.2.1
lemma c_112_1l_0l : ckA 8 64 1 4 1 1 0 1 33 0x742174116421542175116511641154113521052135110519521175207420041204137410652064205420751065106410541035200520351005185210342004204210 (.X 46 0x110400105c00118000111800117c001a7c201a6400104c00104800103c00093c20092000118000117000175400117c001874001e74001b70201b64001664001a6400185000175000165000155000104c00104800110400102c00061000103c000e30000730000d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 12 7 13 (.L 18 0x105c001048001750000d48200d30001850000230001874000200001e7400010000207830118000110400111800060c00070c0007300 23 16) (.L 7 0x104c001048000e4c200e30000d48200d300007300 19 16)) = true := g_8.2.2.2.2.2.2.2.1
lemma c_112_1e_3e : ckA 8 64 1 4 1 0 3 0 31 0x7421042575110515741164215421651164115411352105213511521175200413741004126520542064105410352005203510051052100420341004104210 (.X 32 0xf4c000d78000f74000d70000f6c000d68001460001960001754001254001654001444001344001244000f40000d1c000d0c000d14000f38000d04000c2c00082c000624000a240002240008100007100006100005100003000002000001000 9 10 18 (.L 13 0xd1c000d14000d0c000d04000710000510000300000100000610000200000624000224000a240 7 13) (.L 25 0xd78000d70000d68000d1c00197820196000177020175400166820165400071000146000125400081000144400124400082c001344000c2c000f4c001030300f40000f38000a38200a240 30 13)) = true := g_8.2.2.2.2.2.2.2.2.1
lemma c_112_1l_3l : ckA 8 64 1 4 1 1 3 1 30 0x741174216421542175116511641154113511051952113421042942117520041274207510041374106520642054206510641054103520052035105210 (.L 49 0xb3c000b34000b30000b2800093c20091c00083420081c00063020061000052820051000031c000110000300000100000200000e08000e74001774201758000e70000e64000e74001b70201b6800126800186420185800155800175800154c00144c001240001140000b3c000e08000b34000b30000b2800091c00031c00081c0006100001100005100003000002000001000 15 11) = true := g_8.2.2.2.2.2.2.2.2.2.1
lemma c_112_0e_2e : ckA 8 64 1 4 0 0 2 0 31 0x7411641154110521351105115211042134114211752074200424751005140413741004126520642054206510641054103520052035105210341004104210 (.X 32 0xf6c000f5c000f64000d78001a70001d70001670001b60001a60001960001754001654000f50000d14000f4c000d48000f44000d40000f38000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 17 0xf50000f4c000f44000f38000c50200c28000b4c200b2800094420091c00083820081c00062800041c00060c00040c00050c0 20 15) (.L 22 0xf6c000f64000f5c000f38001b6000196000175400083820081c001a6000165400021c001a70001670000200001d70000100001e74300d78000d04000d1400050c0 27 15)) = true := g_8.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_0l_2l : ckA 8 64 1 4 0 1 2 1 32 0x74217511041274116421542165116411541135210521351152117520041374106520742064205420751065106410541035200520351005185210342004284210 (.L 58 0x1d7c001d78001d70001d18001b7c201b6800197820195c00187020185c00060c00166800145c00070c00164c00144c00073000154c000f3000115400123c301148001140000940200920001154001d7c001d78001d70001668001b6800195c00145c00185c00164c00154c00144c00114800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 31 29) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_5e_4e : ckA 8 64 1 4 5 0 4 0 27 0x41064113420421004205420642004217410742042115411341104130511052152113515641034105410051005203514521004127411 (.X 32 0x15800123400113400010000176800171c001340001a04000504000404000f64001760001560001758000158001550001334000c34001234001134001038000f38000d2c000c28000b28000a240008180007180005080004080003080001000 6 8 19 (.L 7 0x1a0400015800176800175800171c0007180008180 1 26) (.L 17 0x100000158001900200f64001758000f380017600010380015600013400015500013340011503011340012340008482008180 0 1)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_5l_4l : ckA 8 64 1 4 5 1 4 1 31 0x6410521035187520742075107410541065103520041305215211642035210421342142115420652054216421052074210412751165117411641135195411 (.X 39 0xf50001b50001a5000144c001950001664201758001850000874001e60201778001d54001770000f50001b50001a5000195000185000175800153000144c001348001240000c44000e28001028000f34000e34000c2c000a2400081800071800031800051800041420040000020c2002000001000 9 10 18 (.L 9 0xf5000144c000f34001348000e34001240000e28001028000a240 20 15) (.L 13 0x1a50001b50001168200c44000b6c200c2c001530001d5400087400081800071800091c200a240 20 26)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_5e_7e : ckA 8 64 1 4 5 0 7 0 20 0x74100420041042100413042105210511521135154211342505203510341064105410521004120510 (.L 36 0x11c00010000120400014400021c00020000104800104400060800101400060c00050c00040c001048001310300f4c000f38000608001204001044000144000f34001014000f30000e24000d2c000c2c000b2800092000021c00011c00060c00050c00040c0002000001000 7 1) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_5l_7l : ckA 8 64 1 4 5 1 7 1 26 0x74216421651064107520741074200413751054106520751165117411641154213429542064200412352035100520521054113519 (.L 43 0x125400124c001244001250000f5420083c00074c20081c00174420174000165020105800052000101000050800040800030800060c00066400186420182800063000174000105800125400125000052000063800124c00124400101000083c000d38200d04000b3020012c000a2400081c00060c0005080004080003080001000 21 18) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_4e_6e : ckA 8 64 1 4 4 0 6 0 24 0x741105100420052004216411521035140412041042103424341005113511052152115410641004137410541142113411 (.L 47 0x40c000a1000042000044c00050c200614000a1c00081c00130400062c00091c000100000d2c000908000200000d38000248000f38000d38000a10001748300f5c000420000f58001158000f54000d54000908000f5000115000044c001304000d30000248001140000f38000d38000d2c000c2c00062c000a1c00091c00081c00061400040c0002000001000 3 4) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_4l_6l : ckA 8 64 1 4 4 1 6 1 29 0x35210521542164217520521165206420741175115420342874213520041374207510651074106410351854100412521005206411651135115411 (.L 53 0x640001418001318000610001940201a6400035020030000024c200200000510001a70000100000f14001770001704000f48001b5c001648001b38001858300e60000e34001b5c001a70001770001b38000e28001a64000e60001704001648000f48001534201548001418001318000f44001244000640000f14000e30000e34000b30200b1c00092820091c00081c0006100005100003000002000001000 16 6) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_9 :
    ckA 8 64 1 4 9 0 8 0 29 0x74207411051105215211042042110421351134110412421004106420342054200413741005200510521064115411651535103410651464105410 (.X 46 0xc70000c54000c2c001240000c6800125c000c6400126c001a60001960001224000920000a48000c68000c7000125c000c6400126c00164c001460001a60001960001744000344000e44001224000c54001654001418000718001318001240001140000f34000e34000c2c000a200004200009200007140006140002040004000003000002000001000 0 1 18 (.L 7 0x125c0012400017440011400003440003000001000 23 18) (.L 17 0x125c00126c00174400076c200718000e44001318000e3400164c000f34001654001c3c300c70000c54000c2c00012c2001000 23 18)) = true ∧
    ckA 8 64 1 4 9 1 8 1 34 0x7520751865203420741064200420751904137420542164216411541154203520042134114211521005203511352105215211641034103510541042100410742104127411 (.X 36 0x172c001b1000216400206400194400041c00192800137c001378000478001974001370001b04001a04001960001758000c50001550001050001348000e4800113c00103c000e18000e34000134000c24000b24000a2400081400071400061400040c00010c0001080001000 5 8 19 (.L 11 0x1b0400010c000134001b1000040c000e3400041c000e180007140006140008140 1 27) (.X 7 0x21640019440019280019600019740008742008140 9 10 3 (.L 20 0x100001b04000134001500201550001b10000e34001050000478000e4800103c00137800134800113c001370001944001870301960001928000a240 0 1) (.L 21 0x2164001960001f8420137c001c60201370001348000e48000e34000134000100000108001500201550001608201758000c5000172c000c24000b24000a240 25 33))) = true ∧
    ckA 8 64 1 4 9 0 11 0 24 0x52174100511641034210420041004125211351105103510052052105411651542105410341054216425421104130421 (.L 45 0xd40000b40001240001140000d28000b28000748000744000c28000714000c1800061400141800165030015800010000015800020000010000170400173c00015800024c000154000f54000748000c18001418000744001310000d40001240001140000b40000f38000938000d28000c28000b2800092000071400061400040c0002000001000 16 13) = true ∧
    ckA 8 64 1 4 9 1 11 1 31 0x4210351142113411341054116411642052116520041075197411742904120521042174200511752065105410641054207510351005203520521004137410 (.X 32 0xf58001478001a78001c3800197400167400196c001c6c001a2400196000075c001630000914000754001440001340001240001140000440000f04000e04000d04000c04000b0400092800092000070c0001180005080004080003080001000 2 4 3 (.L 17 0x118000100000d04000b04000a1820092800080020092000173420075c00152c20075400091400070c0005080003080004080 6 1) (.L 22 0x100000f04000c04000e04000800200920000f58001630001c38001a24001674001c6c001a7800197400196c0014780019600014400012603012400004400004080 0 1)) = true ∧
    ckA 8 64 1 4 8 0 10 0 15 0x341052100510052004104210041204203510651454103420352054206424 (.L 43 0x234008a34100a08000234028e08134e08100e08038108134938100e04000938000928000a38000a34000a2000081c00092800091c000a38000c20000b20000324000928000338000938000a38000e08000c34000b34000634000934000e34000234000c20000b20000a2000091c00081c0006100005100003040002040001000 13 2) = true ∧
    ckA 8 64 1 4 8 1 10 1 31 0x7421751174116421542165116411541135210521351152117520742875180413741004126520542064105410352005203510051052100420341004104210 (.X 32 0xf54000d78000d74000d70001668001b6800195c00145c00185c00164c00154c00144c000f48000d1c000f44000d0c000f40000d14000f38000d04000c2c00082c000624000a240002240008100007100006100005100003000002000001000 9 10 19 (.L 13 0xd1c000d14000d0c000d04000710000510000300000100000610000200000624000224000a240 7 13) (.L 25 0xd78000d74000d70000d1c001b78201b6800197420195c00187020185c00071000166800145c00081000164c00144c00082c00154c000c2c000f54001230300f48000f38000a38200a240 30 13)) = true ∧
    ckA 8 64 1 4 1 0 5 1 31 0x6420642175205421742104206520742064103410351054103521741042103420751165115420352052110521741164115411351952100412052004130515 (.X 33 0x308001940001e30001054001d6c001c04001410001b48001a0c00190c000e0c000c6000015c00164c00154c00144c00122800014400103c000c3c000d38200634000320000c2c00042c000124000a2400072020061c0006140004080003080001000 2 4 4 (.L 21 0x12400014400015c000a2400164420164c001e5c201e3000122800154c000c3c001b4800105400103c001d6c001940001a74301a0c00190c0003080004080 9 1) (.L 14 0x14400015c001c0400164420164c001e5c201e30001870200c6000144c000c2c00141000042c0004080 17 1)) = true ∧
    ckA 8 64 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 64 1 4 5 0 9 1 28 0x4211421004217420342064207519041005200420041374100511052135155211641134115411542035205210041274116410341035105410 (.X 31 0x114000064c001b64001b28001768001468001a48001a08001944001844000f44001138001720001620001514001414001314001214001140000f30000e30000d30000b24000a2400061c00081c0006040005100003000002000001000 0 3 19 (.L 11 0x1414001214001314001468001a4800064c001a080006040002000001000003000 5 20) (.L 21 0x510001214001314000b10200b24001a4800064c000a2400176800061c001b2800172000081c001b640016200019440018583018440011400003402003000 4 5)) = true ∧
    ckA 8 64 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true ∧
    ckA 7 8 1 5 1 0 0 0 31 0x4511461165114621652135100510352006150621052145104610651052113511051345203611652046205210052036100620362062100512061462113621 (.X 30 0x360001e70000370001d70000368001b68000154001924001824001724001438001638001538000318001440001344000e4400124400103c000e2c000d2c000130000b280003200009200007100006100005100003080001000 4 6 3 (.L 9 0xe44000e2c001244000b280007482007100005282005100006100 17 14) (.X 6 0x3600003700003680003200003180006100 8 9 4 (.L 19 0xe4400143800153800134400144000015400194c20192400103c000130001824001e3c301e70001d30301d700003600003700003200009200 17 14) (.L 19 0x370000368001d70001b68000c7420013000006c200100000154001538000e44000e2c001344000d2c00194c2019240017342017240009200 28 3))) = true ∧
    ckA 7 8 1 5 1 1 0 1 24 0x462165216511362106214611361106196211051246204520652005136510362006204610361006186210352005205210 (.L 44 0xc2c000a2c000230200200000a4c00010000133c000e0400143c000e1c00070c00080c001750301758000e1c000e04000d20300d2c000c2c000a4c001340000e58001758000e5400125400143c00133c00114820113c00103c000e04000710000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 11 12) = true ∧
    ckA 7 8 1 5 1 0 3 0 23 0x6153510461165110610461065104510052006200525362136114621652105125210051005136211062162103610 (.X 23 0x161000151800144c00074c00014800074800044000114000103c00073800063800013400073400043000032c0003280007200009200007140006140004080003080001000 2 3 4 (.L 9 0x72000074c00092000144c000b2420032c000a502003280003080 8 7) (.L 17 0x748000734000738000714000148000134000638000614000100001518001100301140000f5430103c0004400004080003080 18 7)) = true ∧
    ckA 7 8 1 5 1 1 3 1 20 0x36204610651006206210361005130512652145213521521105296520462065114611361162110619 (.L 25 0x1148001134000e48200f38000d18000614001314200f4c001148001134000f40000c40000f38000c10000d18000c2c000a2c00092820092000081c00061400040c00020c2002040001000 18 17) = true ∧
    ckA 7 8 1 5 0 0 2 0 26 0x45110621061405244610061105216510451065114611351005105210621136110512051346206520362036100620621052113511 (.X 25 0x84c00106400086000182c000d24001024001724001624000848001548000850000b5000130400124400103c000e30000d30000b2800090c0008180007180005080004080003080001000 2 3 4 (.L 9 0x81800084800071800154800051c2005080004542004080003080 6 8) (.L 21 0x84800084c00086000085000124400130400182c000b50000e44200e30000100000b28000d30001900301064000f2830103c000d2400102400090c0003080 18 8)) = true ∧
    ckA 7 8 1 5 0 1 2 1 20 0x65104610361036113621051362110621652146216210061805124611651165204520352005285210 (.L 28 0x714000b1c000614000b28001018201034000f28200f34000d30000e30000e10000e4c00124c001148200944001034000f34000b1c000e30000d30000b2800092000071400061400040c00020c2002000001000 5 7) = true ∧
    ckA 7 8 1 5 5 0 4 0 24 0x351145116511521145200510352045100620351006100512521005200521652065100513621036140621061136156211 (.X 27 0xc2800071800145c00155800153000123000142400132000122c00112c00101c000c3c00053c000b38000c34000534000c28000b280009180008180003180002180007180005100003000002000001000 10 11 4 (.L 14 0x91800071800142400101c00145c000e40200b3800165c30155800122c001530001230000c28000b280 6 9) (.L 9 0x81800071800132000101c00114c20112c000e40200b38000b280 6 8)) = true ∧
    ckA 7 8 1 5 5 1 4 1 20 0x35205210062162113621462145200513462065206510461836206210062005206521051265114619 (.L 33 0x408000508001210000518001348000718000d4c300d28000c28000b1c300b28000c44001140000c28001348001210000930000c44000f40001140000e3c300e0c000d28000c28000b280009200007180005180005080004080003080001080001000 2 4) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_112_9e_8e : ckA 8 64 1 4 9 0 8 0 29 0x74207411051105215211042042110421351134110412421004106420342054200413741005200510521064115411651535103410651464105410 (.X 46 0xc70000c54000c2c001240000c6800125c000c6400126c001a60001960001224000920000a48000c68000c7000125c000c6400126c00164c001460001a60001960001744000344000e44001224000c54001654001418000718001318001240001140000f34000e34000c2c000a200004200009200007140006140002040004000003000002000001000 0 1 18 (.L 7 0x125c0012400017440011400003440003000001000 23 18) (.L 17 0x125c00126c00174400076c200718000e44001318000e3400164c000f34001654001c3c300c70000c54000c2c00012c2001000 23 18)) = true := g_9.1
lemma c_112_9l_8l : ckA 8 64 1 4 9 1 8 1 34 0x7520751865203420741064200420751904137420542164216411541154203520042134114211521005203511352105215211641034103510541042100410742104127411 (.X 36 0x172c001b1000216400206400194400041c00192800137c001378000478001974001370001b04001a04001960001758000c50001550001050001348000e4800113c00103c000e18000e34000134000c24000b24000a2400081400071400061400040c00010c0001080001000 5 8 19 (.L 11 0x1b0400010c000134001b1000040c000e3400041c000e180007140006140008140 1 27) (.X 7 0x21640019440019280019600019740008742008140 9 10 3 (.L 20 0x100001b04000134001500201550001b10000e34001050000478000e4800103c00137800134800113c001370001944001870301960001928000a240 0 1) (.L 21 0x2164001960001f8420137c001c60201370001348000e48000e34000134000100000108001500201550001608201758000c5000172c000c24000b24000a240 25 33))) = true := g_9.2.1
lemma c_112_9e_11e : ckA 8 64 1 4 9 0 11 0 24 0x52174100511641034210420041004125211351105103510052052105411651542105410341054216425421104130421 (.L 45 0xd40000b40001240001140000d28000b28000748000744000c28000714000c1800061400141800165030015800010000015800020000010000170400173c00015800024c000154000f54000748000c18001418000744001310000d40001240001140000b40000f38000938000d28000c28000b2800092000071400061400040c0002000001000 16 13) = true := g_9.2.2.1
lemma c_112_9l_11l : ckA 8 64 1 4 9 1 11 1 31 0x4210351142113411341054116411642052116520041075197411742904120521042174200511752065105410641054207510351005203520521004137410 (.X 32 0xf58001478001a78001c3800197400167400196c001c6c001a2400196000075c001630000914000754001440001340001240001140000440000f04000e04000d04000c04000b0400092800092000070c0001180005080004080003080001000 2 4 3 (.L 17 0x118000100000d04000b04000a1820092800080020092000173420075c00152c20075400091400070c0005080003080004080 6 1) (.L 22 0x100000f04000c04000e04000800200920000f58001630001c38001a24001674001c6c001a7800197400196c0014780019600014400012603012400004400004080 0 1)) = true := g_9.2.2.2.1
lemma c_112_8e_10e : ckA 8 64 1 4 8 0 10 0 15 0x341052100510052004104210041204203510651454103420352054206424 (.L 43 0x234008a34100a08000234028e08134e08100e08038108134938100e04000938000928000a38000a34000a2000081c00092800091c000a38000c20000b20000324000928000338000938000a38000e08000c34000b34000634000934000e34000234000c20000b20000a2000091c00081c0006100005100003040002040001000 13 2) = true := g_9.2.2.2.2.1
lemma c_112_8l_10l : ckA 8 64 1 4 8 1 10 1 31 0x7421751174116421542165116411541135210521351152117520742875180413741004126520542064105410352005203510051052100420341004104210 (.X 32 0xf54000d78000d74000d70001668001b6800195c00145c00185c00164c00154c00144c000f48000d1c000f44000d0c000f40000d14000f38000d04000c2c00082c000624000a240002240008100007100006100005100003000002000001000 9 10 19 (.L 13 0xd1c000d14000d0c000d04000710000510000300000100000610000200000624000224000a240 7 13) (.L 25 0xd78000d74000d70000d1c001b78201b6800197420195c00187020185c00071000166800145c00081000164c00144c00082c00154c000c2c000f54001230300f48000f38000a38200a240 30 13)) = true := g_9.2.2.2.2.2.1
lemma c_112_1e_5l : ckA 8 64 1 4 1 0 5 1 31 0x6420642175205421742104206520742064103410351054103521741042103420751165115420352052110521741164115411351952100412052004130515 (.X 33 0x308001940001e30001054001d6c001c04001410001b48001a0c00190c000e0c000c6000015c00164c00154c00144c00122800014400103c000c3c000d38200634000320000c2c00042c000124000a2400072020061c0006140004080003080001000 2 4 4 (.L 21 0x12400014400015c000a2400164420164c001e5c201e3000122800154c000c3c001b4800105400103c001d6c001940001a74301a0c00190c0003080004080 9 1) (.L 14 0x14400015c001c0400164420164c001e5c201e30001870200c6000144c000c2c00141000042c0004080 17 1)) = true := g_9.2.2.2.2.2.2.1
lemma c_112_1l_5e : ckA 8 64 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true := g_9.2.2.2.2.2.2.2.1
lemma c_112_5e_9l : ckA 8 64 1 4 5 0 9 1 28 0x4211421004217420342064207519041005200420041374100511052135155211641134115411542035205210041274116410341035105410 (.X 31 0x114000064c001b64001b28001768001468001a48001a08001944001844000f44001138001720001620001514001414001314001214001140000f30000e30000d30000b24000a2400061c00081c0006040005100003000002000001000 0 3 19 (.L 11 0x1414001214001314001468001a4800064c001a080006040002000001000003000 5 20) (.L 21 0x510001214001314000b10200b24001a4800064c000a2400176800061c001b2800172000081c001b640016200019440018583018440011400003402003000 4 5)) = true := g_9.2.2.2.2.2.2.2.2.1
lemma c_112_5l_9e : ckA 8 64 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true := g_9.2.2.2.2.2.2.2.2.2.1
lemma c_120_1e_0e : ckA 7 8 1 5 1 0 0 0 31 0x4511461165114621652135100510352006150621052145104610651052113511051345203611652046205210052036100620362062100512061462113621 (.X 30 0x360001e70000370001d70000368001b68000154001924001824001724001438001638001538000318001440001344000e4400124400103c000e2c000d2c000130000b280003200009200007100006100005100003080001000 4 6 3 (.L 9 0xe44000e2c001244000b280007482007100005282005100006100 17 14) (.X 6 0x3600003700003680003200003180006100 8 9 4 (.L 19 0xe4400143800153800134400144000015400194c20192400103c000130001824001e3c301e70001d30301d700003600003700003200009200 17 14) (.L 19 0x370000368001d70001b68000c7420013000006c200100000154001538000e44000e2c001344000d2c00194c2019240017342017240009200 28 3))) = true := g_9.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_1l_0l : ckA 7 8 1 5 1 1 0 1 24 0x462165216511362106214611361106196211051246204520652005136510362006204610361006186210352005205210 (.L 44 0xc2c000a2c000230200200000a4c00010000133c000e0400143c000e1c00070c00080c001750301758000e1c000e04000d20300d2c000c2c000a4c001340000e58001758000e5400125400143c00133c00114820113c00103c000e04000710000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 11 12) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_1e_3e : ckA 7 8 1 5 1 0 3 0 23 0x6153510461165110610461065104510052006200525362136114621652105125210051005136211062162103610 (.X 23 0x161000151800144c00074c00014800074800044000114000103c00073800063800013400073400043000032c0003280007200009200007140006140004080003080001000 2 3 4 (.L 9 0x72000074c00092000144c000b2420032c000a502003280003080 8 7) (.L 17 0x748000734000738000714000148000134000638000614000100001518001100301140000f5430103c0004400004080003080 18 7)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_1l_3l : ckA 7 8 1 5 1 1 3 1 20 0x36204610651006206210361005130512652145213521521105296520462065114611361162110619 (.L 25 0x1148001134000e48200f38000d18000614001314200f4c001148001134000f40000c40000f38000c10000d18000c2c000a2c00092820092000081c00061400040c00020c2002040001000 18 17) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_0e_2e : ckA 7 8 1 5 0 0 2 0 26 0x45110621061405244610061105216510451065114611351005105210621136110512051346206520362036100620621052113511 (.X 25 0x84c00106400086000182c000d24001024001724001624000848001548000850000b5000130400124400103c000e30000d30000b2800090c0008180007180005080004080003080001000 2 3 4 (.L 9 0x81800084800071800154800051c2005080004542004080003080 6 8) (.L 21 0x84800084c00086000085000124400130400182c000b50000e44200e30000100000b28000d30001900301064000f2830103c000d2400102400090c0003080 18 8)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_0l_2l : ckA 7 8 1 5 0 1 2 1 20 0x65104610361036113621051362110621652146216210061805124611651165204520352005285210 (.L 28 0x714000b1c000614000b28001018201034000f28200f34000d30000e30000e10000e4c00124c001148200944001034000f34000b1c000e30000d30000b2800092000071400061400040c00020c2002000001000 5 7) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_5e_4e : ckA 7 8 1 5 5 0 4 0 24 0x351145116511521145200510352045100620351006100512521005200521652065100513621036140621061136156211 (.X 27 0xc2800071800145c00155800153000123000142400132000122c00112c00101c000c3c00053c000b38000c34000534000c28000b280009180008180003180002180007180005100003000002000001000 10 11 4 (.L 14 0x91800071800142400101c00145c000e40200b3800165c30155800122c001530001230000c28000b280 6 9) (.L 9 0x81800071800132000101c00114c20112c000e40200b38000b280 6 8)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_5l_4l : ckA 7 8 1 5 5 1 4 1 20 0x35205210062162113621462145200513462065206510461836206210062005206521051265114619 (.L 33 0x408000508001210000518001348000718000d4c300d28000c28000b1c300b28000c44001140000c28001348001210000930000c44000f40001140000e3c300e0c000d28000c28000b280009200007180005180005080004080003080001080001000 2 4) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_10 :
    ckA 7 8 1 5 5 0 7 0 20 0x46103610061005210611051306216211361505200510351052105211352505126210062065104510 (.L 34 0xa10000910000444000408000a1c00091c00110c00030800081c00120c000020300100000a1000091000134830014c00044400120c00110c000138000f38001038001018000f30000e34000c34000c2c000a1c00091c00081c0006140004080003080001000 4 10) = true ∧
    ckA 7 8 1 5 5 1 7 1 14 0x36103620621006206510461005126511461965214529051346206520 (.L 18 0x908000920000200000100000d20200b34000c04200b30000908000b2800072800071000092000071800061400040c0002000001000 2 9) = true ∧
    ckA 7 8 1 5 4 0 6 0 23 0x5100520451035113611621152103510352406200610621036140512451146116511061165100621521105130521 (.L 43 0x10000050400030400040400020000054400034400141000024c001244000f5020103c00084c30081800074830071800105800091800095800105800095400105400103c00141000093400024c001244000544000344000930001038000f38000d2c000c2c000b280009180008180007180005040004040003040002000001000 0 1) = true ∧
    ckA 7 8 1 5 4 1 6 1 14 0x46113611651105120621461865100513452865206521462162113621 (.L 18 0xb28000328000308000008200100000d2c000c34200130000b2800032800012400062400061c00081c0006100005100003080001000 10 11) = true ∧
    ckA 7 8 1 5 1 0 5 1 24 0x452035204620461046213510652145100620361006156520651046196511521005120520362162103620051362110621 (.X 29 0xc08000b08000200000100000504000718001730000858000c54000b5000131430114c000848000f1c00111c000b40000f10000e10000d08000c08000b08000724000a2400081800071800050400040c0002000001000 6 8 3 (.L 12 0xb08000c08000b50000c54000e50200e1000035420040c000f10000f1c0007180008180 2 11) (.L 9 0xc08000b08001730000b4000165c2008580012402008480008180 2 12)) = true ∧
    ckA 7 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 8 1 5 1 0 0 0 36 0x351152114611751106204520362045107521462165216511451146204610362136116520351005200614621036103520651005125210051062110521762006157520751006210513 (.X 36 0x2388000688002060002160000e7c001b28002028001f28000548001278000e74001c2c001b64001a6400185c001258000b5400141c00131c00120c000a40001124001024000a3c000e34000930000b08000a200009200007040006000005000004000003000002000001000 2 11 22 (.X 6 0x600000500000300000100000200000b080 1 7 4 (.L 20 0x50000030000054800120c001258001d58200e74000e7c001f28001b28002028001b64002060001a6400216000146820141c00138420131c0007040 0 5) (.L 21 0x2028000a40001f28002060001024000e7c00185c000930000e7400235c202388001e3030127800167430125800068800120c0006000003000001000007040 10 32)) (.L 13 0xa40000a20001f28001024000920000e7c001124000e34001c44301c2c001534300b54000b080 16 10)) = true ∧
    ckA 8 8 1 5 1 1 0 1 31 0x3620462165213610362165114610621006186510761075100513461136117511761106207521051205207520452076204620652052103520062162110619 (.X 48 0x94800074800024800144800134800145400154c000d2c000c2c000b28001854000f2c000e2c001e5c00193c000204001d70001938001734001c30001b6020176c000168001944001454001854001758000d5800154c000948000748001448001348001044200140000f2c000e2c000d2c000c2c000428000b2800091400081400071400061400040c0002000001000 5 6 16 (.L 19 0x248000948000204000914000168000814001d68301d7000032020040c001c30000428000c2c000b28000d2c001734001e5c0006783006140 18 2) (.L 5 0x9480007480009140007140006140 18 9)) = true ∧
    ckA 8 8 1 5 1 0 3 0 31 0x525061546217521652176114611751165113621062136116211051305127620462065204610751045106510362006203610061062100520351005105210 (.X 32 0x115000106c00117800106400117400105c001c68001b6800195800185800175800154800144800134800113c00101c00100c00101400112c001004000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 21 (.L 15 0x101c00101400100c001004000710000510000300000100000610000200000c18300c24000a08300a24000b240 7 16) (.L 23 0x106c00106400105c00101c001b68001958001758000710001c68001858000810001570201548001360201348000e20300e34001448000f3400115000113c00112c000b240 27 16)) = true ∧
    ckA 8 8 1 5 1 1 3 1 27 0x752165217611751165114611361106196211452135210529521105120513762046207520652076104610751065103620062036106210 (.L 46 0xc2c000c24000c1c000c14000b20000920000710000510000a20000610000328200300000118200100000200000d08000d5c001758000d68000d60000d5c001a64001164001858001558001758001454201448001348001044201038000f38000c2c000d08000c24000c1c000c14000b20000a200009200007100006100005100003000002000001000 11 12) = true ∧
    ckA 8 8 1 5 0 0 2 0 31 0x4611751145116511062136110611621105213511521105240614051305127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x1168001158001160001074001e6c001d6c001c6c001a5c00195c00185c00165000155000113c00101400113400104c00112c001048001124001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 4 (.L 15 0x113c00113400112c001124000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 17) (.L 23 0x1168001160001158001124001a5c00185c00165000091c00195c00155000081c001e64301e6c001c54301c6c000220200200001d6c00010000107400100400101400050c0 26 17)) = true ∧
    ckA 8 8 1 5 0 1 2 1 30 0x51246217521652176114611751165113621062136116211051376204620752065207610751065103620062046103610061862104520352005285210 (.L 56 0x1d6c001d64001d5c001d20001b68001958001758000810001c68001858000910001570201548001360201348000f24300f3400144800103400115000114000112c000b28001150001d6c001d64001d5c001c68001b68001958001858001758001548001448001348001140001138000f0c00113000081400112c001034000f34000e34000334000c28000728000b2800091000081000061c20061000051000020c2002000001000 27 29) = true ∧
    ckA 8 8 1 5 5 0 4 0 27 0x61006207510752065204520052162103614751152113511062105130611651045106511451105203520621136153510051252100510 (.X 31 0x21c000244000200001a08000264000b60001a4c00194c00173400183400175800021c001654001050000d50000d3800134800024400094400103c000e14000d30000530000b2800092000070400060400051000010c0002000001000 3 1 10 (.L 5 0x21c00020000070400010000010c0 7 2) (.L 19 0x21c000244000704000944000604000920001518301654000f2020103c001758001050001734000d50001834000b60000b2800032820010c0 7 2)) = true ∧
    ckA 8 8 1 5 5 1 4 1 27 0x362136207521761075104520762046206211062176116210062065104618051275116511461965214621052035205210051365207520 (.X 31 0x244000b38000200001a4800025000181c000f6400182c00052c00102c00025c000d5c000258000d58001504001404001304000244001244001024000f38000b38000d30000b2800092800092000071800050c00040c0002000001000 0 1 22 (.L 16 0xb3800182c000f3800181c000f64000718001364301304001a18201a480014040012440002500002440002000001000 14 11) (.L 11 0x52c000b3800050c000f3800040c000f640015103015040013643013040001000 11 5)) = true ∧
    ckA 8 8 1 5 5 0 7 0 21 0x51035100611052152113525361006206210061075104610451065100513062152100512052062113615 (.L 37 0x33400032c000350000308000d30000c2c000450000408000e3000044c00093830091c00084c30081c000a1c000a1800045000035000044c00064400064800033400120400114000103c000e30000d3000032c000c2c000a1c00091c00081c0006140001140004080003080001000 13 3) = true ∧
    ckA 8 8 1 5 5 1 7 1 21 0x62076117510461076106510361005130512751162103620651146194620762075206520752145296521 (.L 36 0xd48000d40000d14000d1000123c00103c00050c00040c00113c00060c000e44200a38000918200a24000d48000d40000a50000c50000c4c001320000d14000c0800123c00113c00103c000a38000d10000c2c00082c000a2400081c00060c00050c00040c0002000001000 18 13) = true ∧
    ckA 8 8 1 5 4 0 6 0 25 0x520061006200510521135113611651045106210361462117510052106110621051335105210352405124611451175116511 (.L 48 0xc20000a20000920000b20000c44000a34000d2400142c00114000123400144c00074020071800034830030000024c300200000654000100000454000404000c4400045c00045800142c00071800046000066000173c00163c00045400065400144c001234000a34001140000f38000d24000c20000b20000a200009200007140006140004040003000002000001000 8 12) = true ∧
    ckA 8 8 1 5 4 1 6 1 25 0x621361175107520762036206210051376106211362146216510461846116521652045284620651106207511752176110512 (.L 47 0x400000300000100000200001210000314000504000908001348000a1400093400064c300818001728200f5c000e34200f3800142000183c00115000184400183c001154000f5c001150001158000c58001520001420001348001210001140000c40000f3800081c000934000c2c000314000a140009080008180007180005040004000003000002000001000 0 4) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_120_5e_7e : ckA 7 8 1 5 5 0 7 0 20 0x46103610061005210611051306216211361505200510351052105211352505126210062065104510 (.L 34 0xa10000910000444000408000a1c00091c00110c00030800081c00120c000020300100000a1000091000134830014c00044400120c00110c000138000f38001038001018000f30000e34000c34000c2c000a1c00091c00081c0006140004080003080001000 4 10) = true := g_10.1
lemma c_120_5l_7l : ckA 7 8 1 5 5 1 7 1 14 0x36103620621006206510461005126511461965214529051346206520 (.L 18 0x908000920000200000100000d20200b34000c04200b30000908000b2800072800071000092000071800061400040c0002000001000 2 9) = true := g_10.2.1
lemma c_120_4e_6e : ckA 7 8 1 5 4 0 6 0 23 0x5100520451035113611621152103510352406200610621036140512451146116511061165100621521105130521 (.L 43 0x10000050400030400040400020000054400034400141000024c001244000f5020103c00084c30081800074830071800105800091800095800105800095400105400103c00141000093400024c001244000544000344000930001038000f38000d2c000c2c000b280009180008180007180005040004040003040002000001000 0 1) = true := g_10.2.2.1
lemma c_120_4l_6l : ckA 7 8 1 5 4 1 6 1 14 0x46113611651105120621461865100513452865206521462162113621 (.L 18 0xb28000328000308000008200100000d2c000c34200130000b2800032800012400062400061c00081c0006100005100003080001000 10 11) = true := g_10.2.2.2.1
lemma c_120_1e_5l : ckA 7 8 1 5 1 0 5 1 24 0x452035204620461046213510652145100620361006156520651046196511521005120520362162103620051362110621 (.X 29 0xc08000b08000200000100000504000718001730000858000c54000b5000131430114c000848000f1c00111c000b40000f10000e10000d08000c08000b08000724000a2400081800071800050400040c0002000001000 6 8 3 (.L 12 0xb08000c08000b50000c54000e50200e1000035420040c000f10000f1c0007180008180 2 11) (.L 9 0xc08000b08001730000b4000165c2008580012402008480008180 2 12)) = true := g_10.2.2.2.2.1
lemma c_120_1l_5e : ckA 7 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true := g_10.2.2.2.2.2.1
lemma c_121_1e_0e : ckA 8 8 1 5 1 0 0 0 36 0x351152114611751106204520362045107521462165216511451146204610362136116520351005200614621036103520651005125210051062110521762006157520751006210513 (.X 36 0x2388000688002060002160000e7c001b28002028001f28000548001278000e74001c2c001b64001a6400185c001258000b5400141c00131c00120c000a40001124001024000a3c000e34000930000b08000a200009200007040006000005000004000003000002000001000 2 11 22 (.X 6 0x600000500000300000100000200000b080 1 7 4 (.L 20 0x50000030000054800120c001258001d58200e74000e7c001f28001b28002028001b64002060001a6400216000146820141c00138420131c0007040 0 5) (.L 21 0x2028000a40001f28002060001024000e7c00185c000930000e7400235c202388001e3030127800167430125800068800120c0006000003000001000007040 10 32)) (.L 13 0xa40000a20001f28001024000920000e7c001124000e34001c44301c2c001534300b54000b080 16 10)) = true := g_10.2.2.2.2.2.2.1
lemma c_121_1l_0l : ckA 8 8 1 5 1 1 0 1 31 0x3620462165213610362165114610621006186510761075100513461136117511761106207521051205207520452076204620652052103520062162110619 (.X 48 0x94800074800024800144800134800145400154c000d2c000c2c000b28001854000f2c000e2c001e5c00193c000204001d70001938001734001c30001b6020176c000168001944001454001854001758000d5800154c000948000748001448001348001044200140000f2c000e2c000d2c000c2c000428000b2800091400081400071400061400040c0002000001000 5 6 16 (.L 19 0x248000948000204000914000168000814001d68301d7000032020040c001c30000428000c2c000b28000d2c001734001e5c0006783006140 18 2) (.L 5 0x9480007480009140007140006140 18 9)) = true := g_10.2.2.2.2.2.2.2.1
lemma c_121_1e_3e : ckA 8 8 1 5 1 0 3 0 31 0x525061546217521652176114611751165113621062136116211051305127620462065204610751045106510362006203610061062100520351005105210 (.X 32 0x115000106c00117800106400117400105c001c68001b6800195800185800175800154800144800134800113c00101c00100c00101400112c001004000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 21 (.L 15 0x101c00101400100c001004000710000510000300000100000610000200000c18300c24000a08300a24000b240 7 16) (.L 23 0x106c00106400105c00101c001b68001958001758000710001c68001858000810001570201548001360201348000e20300e34001448000f3400115000113c00112c000b240 27 16)) = true := g_10.2.2.2.2.2.2.2.2.1
lemma c_121_1l_3l : ckA 8 8 1 5 1 1 3 1 27 0x752165217611751165114611361106196211452135210529521105120513762046207520652076104610751065103620062036106210 (.L 46 0xc2c000c24000c1c000c14000b20000920000710000510000a20000610000328200300000118200100000200000d08000d5c001758000d68000d60000d5c001a64001164001858001558001758001454201448001348001044201038000f38000c2c000d08000c24000c1c000c14000b20000a200009200007100006100005100003000002000001000 11 12) = true := g_10.2.2.2.2.2.2.2.2.2.1
lemma c_121_0e_2e : ckA 8 8 1 5 0 0 2 0 31 0x4611751145116511062136110611621105213511521105240614051305127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x1168001158001160001074001e6c001d6c001c6c001a5c00195c00185c00165000155000113c00101400113400104c00112c001048001124001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 4 (.L 15 0x113c00113400112c001124000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 17) (.L 23 0x1168001160001158001124001a5c00185c00165000091c00195c00155000081c001e64301e6c001c54301c6c000220200200001d6c00010000107400100400101400050c0 26 17)) = true := g_10.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_0l_2l : ckA 8 8 1 5 0 1 2 1 30 0x51246217521652176114611751165113621062136116211051376204620752065207610751065103620062046103610061862104520352005285210 (.L 56 0x1d6c001d64001d5c001d20001b68001958001758000810001c68001858000910001570201548001360201348000f24300f3400144800103400115000114000112c000b28001150001d6c001d64001d5c001c68001b68001958001858001758001548001448001348001140001138000f0c00113000081400112c001034000f34000e34000334000c28000728000b2800091000081000061c20061000051000020c2002000001000 27 29) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_5e_4e : ckA 8 8 1 5 5 0 4 0 27 0x61006207510752065204520052162103614751152113511062105130611651045106511451105203520621136153510051252100510 (.X 31 0x21c000244000200001a08000264000b60001a4c00194c00173400183400175800021c001654001050000d50000d3800134800024400094400103c000e14000d30000530000b2800092000070400060400051000010c0002000001000 3 1 10 (.L 5 0x21c00020000070400010000010c0 7 2) (.L 19 0x21c000244000704000944000604000920001518301654000f2020103c001758001050001734000d50001834000b60000b2800032820010c0 7 2)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_5l_4l : ckA 8 8 1 5 5 1 4 1 27 0x362136207521761075104520762046206211062176116210062065104618051275116511461965214621052035205210051365207520 (.X 31 0x244000b38000200001a4800025000181c000f6400182c00052c00102c00025c000d5c000258000d58001504001404001304000244001244001024000f38000b38000d30000b2800092800092000071800050c00040c0002000001000 0 1 22 (.L 16 0xb3800182c000f3800181c000f64000718001364301304001a18201a480014040012440002500002440002000001000 14 11) (.L 11 0x52c000b3800050c000f3800040c000f640015103015040013643013040001000 11 5)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_5e_7e : ckA 8 8 1 5 5 0 7 0 21 0x51035100611052152113525361006206210061075104610451065100513062152100512052062113615 (.L 37 0x33400032c000350000308000d30000c2c000450000408000e3000044c00093830091c00084c30081c000a1c000a1800045000035000044c00064400064800033400120400114000103c000e30000d3000032c000c2c000a1c00091c00081c0006140001140004080003080001000 13 3) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_5l_7l : ckA 8 8 1 5 5 1 7 1 21 0x62076117510461076106510361005130512751162103620651146194620762075206520752145296521 (.L 36 0xd48000d40000d14000d1000123c00103c00050c00040c00113c00060c000e44200a38000918200a24000d48000d40000a50000c50000c4c001320000d14000c0800123c00113c00103c000a38000d10000c2c00082c000a2400081c00060c00050c00040c0002000001000 18 13) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_4e_6e : ckA 8 8 1 5 4 0 6 0 25 0x520061006200510521135113611651045106210361462117510052106110621051335105210352405124611451175116511 (.L 48 0xc20000a20000920000b20000c44000a34000d2400142c00114000123400144c00074020071800034830030000024c300200000654000100000454000404000c4400045c00045800142c00071800046000066000173c00163c00045400065400144c001234000a34001140000f38000d24000c20000b20000a200009200007140006140004040003000002000001000 8 12) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_4l_6l : ckA 8 8 1 5 4 1 6 1 25 0x621361175107520762036206210051376106211362146216510461846116521652045284620651106207511752176110512 (.L 47 0x400000300000100000200001210000314000504000908001348000a1400093400064c300818001728200f5c000e34200f3800142000183c00115000184400183c001154000f5c001150001158000c58001520001420001348001210001140000c40000f3800081c000934000c2c000314000a140009080008180007180005040004000003000002000001000 0 4) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_11 :
    ckA 8 8 1 5 9 0 8 0 31 0x4511751176150620061005127520062105200510351162106520452036113520651146116211061152103510051352110521361046107614751045106510 (.X 47 0x86000080800081800085c00082c001730000c2c000c40001974001958000d40300e3400195400010000196c001958001e38001d38001d70000e70001b4c00196800136800085c00195400126000086000030800173000162800152800141c001314001244000c40000a3c000e3400082c000c2c000a240008180007180004143004000003000002000001000 0 2 21 (.L 8 0x1958001954001628001528000a240001243001000002000 22 25) (.L 16 0x1958001974001628001d38000a3c001e3800113c30124400147820141c0012600007180008600008180008080002000 22 25)) = true ∧
    ckA 8 8 1 5 9 1 8 1 36 0x351076194520762046200510361065207520052052103520462165217521062136214610451035116211361165107510362052110521051376180512621006207511451146116511 (.X 36 0x198c00202000068800060c000850002170002070001f7000067800197800057400086c001c6c00066800196800196000165c00065400165400143c00133c001234001134000a40000f38000830000d3000052c000a2400082400081c0006100005100003000002000001000 0 3 21 (.X 5 0x66800065400061000060c0003000 4 5 4 (.L 21 0x83000086c000850000d30001c6c00143c00113400217000133c00234420198c00188420196000174c30165c0019680016540006680006540006100005100 12 8) (.L 13 0x83000202000086c000d30002070001c6c001234001f70001d48200574000b7c20052c0005100 12 8)) (.L 25 0x61000067800066800051000197800196800057400198c00127430123400118c301134000d30000830000824000850000a2400143c000a40000f380002403002000001383001000003000 4 6)) = true ∧
    ckA 8 8 1 5 9 0 11 0 27 0x451046103610651075100621621036114611051362110611052152103510521105100520061006200512352145216521752565117615 (.L 48 0xa18000918000818000718000a3400093400142000141c000d30001460001a30301a5c00196030176400175800115800115400154000113c00103c001a5c00176400146000113800142000175800115800115400134000154000141c000a3400093400124c30014800113c00103c000e2c000d30000b14000a180009180008180007180004143003100003080001000 6 10) = true ∧
    ckA 8 8 1 5 9 1 11 1 31 0x7529761946117511451165110621361106116211052135115211051305127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x116000107800115000107400115800106c001c64001b64001a6400185400175400165400144800134800113c00101400113400112c001124001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 4 (.L 15 0x113c00113400112c001124000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 17) (.L 23 0x116000115800115000112400185400165400144800091c00175400134800081c001c5c301c64001a4c301a64000220200200001b6400010000106c00100400101400050c0 24 17)) = true ∧
    ckA 8 8 1 5 8 0 10 0 30 0x351106110512052005100621351052104610451035204520752465204611751145116511761465107510621136110620061036106210051352110521 (.L 59 0x270000260000200000224000870000860000100000a2400081c000174001428000f1c300f30000d74300d30001750201758000e30001958000e6c001b6400066c00060c001b1400050c00040c001a6c00066c000e6c001b64000174000870000270001b14001a5800175800195800086000026000174c00164c001510301528001428000b2800124c301240001140000f30000e30000d30000b24000a2400081c00060c00050c00040c0002000001000 28 2) = true ∧
    ckA 8 8 1 5 8 1 10 1 31 0x3510751105107611462165204620461045106510361006100620362136116211521005206511461105126521752162103620751075287620062176180513 (.X 32 0x1d30001e38000e7000190c000c6c001d28001328001c28001228001b28001a2400196000055400175400165400141c00131c00121c00023c00113c00103c000e34000a34000c2c000a200009200007180005000004000003000002000001000 21 5 22 (.L 15 0x1328001228001c28000a3400131c00121c000e70000e3400141c001e380017503017540016783016540005540 10 19) (.L 23 0x1228000a20001d28001b2800121c000920001d30000c6c000718001a24000c2c00181830196000116820113c00102c20103c00190c00023c0003000002000005000005540 10 18)) = true ∧
    ckA 8 8 1 5 1 0 5 1 30 0x752105206521462145203510362146206211051265205210352045104610651075117611461965113610062062103620061506217520762075100513 (.X 31 0x1420001b74001270001d50001c50001434001b6800194c00143000126000155c00135800151000142000130c001308001244000e40000e3c000e04000d28000c28000b2800091c00081c0007180005000004000003000002000001000 7 8 3 (.L 13 0x100000300000200000e0400130c001308000e3c00135800093c20091c00065820071800081c0 0 1) (.L 21 0x400000100000300001510000e0400130c00155c000e4000194c001a5c301b68001840201260001164201244001b74001270001d50001c5000142000081c0 0 4)) = true ∧
    ckA 8 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 8 1 5 5 0 9 1 30 0x52135115211061106214610451065114511752046204520652062113615351035205210761905207511051005120513651075100620362036106210 (.X 32 0x1418000610001d18001a18001918001418001d6c001c6c001a4000194000181400171400095800165400144400134400124400103c000e30000d30000a3000083000031c000b1c000a1c00091c00081c0006100005100003000002000001000 4 5 22 (.L 21 0x91c00031c000a1c000958000300000a30001654000200000d30001c54201c6c001308301344001234301244001d6c001444001d180014180006100005100 7 9) (.L 13 0x31c000a1c00081c000300000a30000830000100000e300018043018140017383017140005100 7 3)) = true ∧
    ckA 8 8 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 136 1 5 1 0 0 0 41 0x36208620752075113611452045116511461185100521351152117620352035100614852185110510062085200615652046204510461062103610752146216521521005120520651075103621051362110621 (.X 36 0x2834002708001e08002644000d5000258400240400118c00218800218000027c001e70001d7000116c001a2000152000192000181c00171c00161c00151c00141c00024c000248001140000f14000e14000d30000b24000a2400081800071800051000010c0002000001000 4 5 21 (.X 7 0x2708001e0800024c00020000027c00047c2005100 0 1 4 (.L 24 0x24c00270800264c202644001b9c20116c001140002840202834000d5000141c00161c00171c002558202584000b5c200b24002180000a2400248020240400032820010c0001000 19 2) (.L 23 0x161c00071800141c002558202584000818000d50002188001a20002834001d88201d7000236830118c0010a0301140001e70002644001e0800139830024c0002000001000 7 22)) (.L 13 0x151c00071800141c001520000818000d50001920000d30000f64300f14000e30300e140005100 7 21)) = true ∧
    ckA 9 136 1 5 1 1 0 1 38 0x35203611362146207620861085207611461146107610851075206520452085210513862085114621651075106521752152100520651175110512861162110619062136200618361006206210 (.X 56 0x1f5400155000151400162400093000090400205400156800092000094c001b80201b44001068201140001e20201e2c000a4c200b28001c44001d2c00027020020000253400247420241c00078c002260001884002054001f54000718001e2c001d2c001c44001b4400156800186400185c00162400155000094c000f48001140000f38000d30000930000304000904000b280009200007140006140004000003000002000001000 0 1 3 (.L 10 0x1550001f5400215020188400197c2018640022600004882004000001000 20 21) (.L 18 0x1514001f5400071400197c20186400078c00185c00128c300f4800255c202534000f38000d300016383016240009300009040001000 5 21)) = true ∧
    ckA 9 136 1 5 1 0 3 0 36 0x852105258611061585114621752165217611461175116511362106213611621186200513851005127620462065204610751045106510362006203610061062100520351005105210 (.X 32 0x125800108c00128800108400128000107c001e70001d70001b60001a6000196000175000165000155000124c00101c00100c001014001244001004000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 21 (.L 15 0x101c00101400100c001004000710000510000300000100000610000200000c18300c24000a08300a24000b240 7 16) (.L 28 0x108c00108400107c00101c001d8c201d70001b84201b6000197c201960000710001e70001a60000810001778201750001568201550000e20300e34001650000f3400125800133c30124c001244000b44200b240 35 16)) = true ∧
    ckA 9 136 1 5 1 1 3 1 34 0x8511852175216521861176117511651146113611061962114521352105295211862005128520861005138510762046207520652076104610751065103620062036106210 (.L 53 0xd44000d3c000d38000d30000b44200b2000093c200920000738200710000530200510000a20000610000328200300000118200100000200001008001084001b84201b68001080001074001084001f80201f78001578001c74201c68001968001b68001864201858001758001454201448001348000d44001008000d3c000d38000d30000b20000a200009200007100006100005100003000002000001000 17 13) = true ∧
    ckA 9 136 1 5 0 0 2 0 36 0x851146117511451165110621361106116211052135115211862085200524861006140513851005127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x127800126800127000108c00227c00217c00207c001e6c001d6c001c6c001a6000196000125c00101400125800105400125000104c001244001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 4 (.L 19 0x125c001258001250001244000f5c200f30000d58200d30000b50200b1c00094420091c000e30000a1c00063820060c00042820040c00050c0 23 18) (.L 25 0x1278001270001268001244001e6c001c6c001a6000094420091c001d6c00196000081c00227430227c00206430207c00022020020000217c00010000238430108c00100400101400050c0 30 18)) = true ∧
    ckA 9 136 1 5 0 1 2 1 37 0x8511462085207520762065207521861076108510751085216510861145203520052852100512461176116511751146103610362006180620621065214621062136110513862062113621 (.L 62 0x244800126400125c00105c20103c000e90200f38001e64201e1c00122400113c000718000920000444200404000018200100000b2000050400232c30237c00207c000314000280300308001d0c00220c00235800244800237c00218820217c00167c00207c00036c001e1c001c74201c60001a6c201a6000126400183400125c00155820154c00144c000a2400122400113c00103c000f38000c34200c20000b20000a200009200003140007180005040004040003080001000 18 36) = true ∧
    ckA 9 136 1 5 5 0 4 0 30 0x451005100520351005210620751106110621752045206520521135110610051285118510621036146511451165107510521035200513852062113615 (.X 32 0x190c000e34000330000308001944000e70000774001c14000e6c00056c00056800160c00190c00150c000e60000b6000095c001604001504001448001348001140000e3c000b3c000e34000330000b280009200007180005100003080001000 6 7 21 (.L 19 0xe34000e6c00173420095c00056c00092000051000102020114000131030134800194400144800190c0002503003080003300006302007180 13 14) (.L 8 0xe70000e6c001c1400056c000568001d683007740007180 28 14)) = true ∧
    ckA 9 136 1 5 5 1 4 1 34 0x8520761162103620762086207511462145216511461905213621062162116521752146205211352165207520062085218511861105120513861076108510751046186510 (.X 36 0xb1c000a1c00091c00081c000b7c000684002020201880000650001f78000d74000670001b2420186c00126800126400065800185c00163c00154c00144c001244000d40000614000f38000d30000b1c000a1c00091c00081c00060c00041420040000020c2002000001000 17 18 21 (.L 11 0x65000065800144c00163c00154c000f38001a543012680019383012640012440 20 6) (.L 14 0x670000684001d70200d74000c84200d30000d40001e40201f78000b7c000b1c000a1c0011282012440 28 6)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_121_9e_8e : ckA 8 8 1 5 9 0 8 0 31 0x4511751176150620061005127520062105200510351162106520452036113520651146116211061152103510051352110521361046107614751045106510 (.X 47 0x86000080800081800085c00082c001730000c2c000c40001974001958000d40300e3400195400010000196c001958001e38001d38001d70000e70001b4c00196800136800085c00195400126000086000030800173000162800152800141c001314001244000c40000a3c000e3400082c000c2c000a240008180007180004143004000003000002000001000 0 2 21 (.L 8 0x1958001954001628001528000a240001243001000002000 22 25) (.L 16 0x1958001974001628001d38000a3c001e3800113c30124400147820141c0012600007180008600008180008080002000 22 25)) = true := g_11.1
lemma c_121_9l_8l : ckA 8 8 1 5 9 1 8 1 36 0x351076194520762046200510361065207520052052103520462165217521062136214610451035116211361165107510362052110521051376180512621006207511451146116511 (.X 36 0x198c00202000068800060c000850002170002070001f7000067800197800057400086c001c6c00066800196800196000165c00065400165400143c00133c001234001134000a40000f38000830000d3000052c000a2400082400081c0006100005100003000002000001000 0 3 21 (.X 5 0x66800065400061000060c0003000 4 5 4 (.L 21 0x83000086c000850000d30001c6c00143c00113400217000133c00234420198c00188420196000174c30165c0019680016540006680006540006100005100 12 8) (.L 13 0x83000202000086c000d30002070001c6c001234001f70001d48200574000b7c20052c0005100 12 8)) (.L 25 0x61000067800066800051000197800196800057400198c00127430123400118c301134000d30000830000824000850000a2400143c000a40000f380002403002000001383001000003000 4 6)) = true := g_11.2.1
lemma c_121_9e_11e : ckA 8 8 1 5 9 0 11 0 27 0x451046103610651075100621621036114611051362110611052152103510521105100520061006200512352145216521752565117615 (.L 48 0xa18000918000818000718000a3400093400142000141c000d30001460001a30301a5c00196030176400175800115800115400154000113c00103c001a5c00176400146000113800142000175800115800115400134000154000141c000a3400093400124c30014800113c00103c000e2c000d30000b14000a180009180008180007180004143003100003080001000 6 10) = true := g_11.2.2.1
lemma c_121_9l_11l : ckA 8 8 1 5 9 1 11 1 31 0x7529761946117511451165110621361106116211052135115211051305127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x116000107800115000107400115800106c001c64001b64001a6400185400175400165400144800134800113c00101400113400112c001124001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 4 (.L 15 0x113c00113400112c001124000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 17) (.L 23 0x116000115800115000112400185400165400144800091c00175400134800081c001c5c301c64001a4c301a64000220200200001b6400010000106c00100400101400050c0 24 17)) = true := g_11.2.2.2.1
lemma c_121_8e_10e : ckA 8 8 1 5 8 0 10 0 30 0x351106110512052005100621351052104610451035204520752465204611751145116511761465107510621136110620061036106210051352110521 (.L 59 0x270000260000200000224000870000860000100000a2400081c000174001428000f1c300f30000d74300d30001750201758000e30001958000e6c001b6400066c00060c001b1400050c00040c001a6c00066c000e6c001b64000174000870000270001b14001a5800175800195800086000026000174c00164c001510301528001428000b2800124c301240001140000f30000e30000d30000b24000a2400081c00060c00050c00040c0002000001000 28 2) = true := g_11.2.2.2.2.1
lemma c_121_8l_10l : ckA 8 8 1 5 8 1 10 1 31 0x3510751105107611462165204620461045106510361006100620362136116211521005206511461105126521752162103620751075287620062176180513 (.X 32 0x1d30001e38000e7000190c000c6c001d28001328001c28001228001b28001a2400196000055400175400165400141c00131c00121c00023c00113c00103c000e34000a34000c2c000a200009200007180005000004000003000002000001000 21 5 22 (.L 15 0x1328001228001c28000a3400131c00121c000e70000e3400141c001e380017503017540016783016540005540 10 19) (.L 23 0x1228000a20001d28001b2800121c000920001d30000c6c000718001a24000c2c00181830196000116820113c00102c20103c00190c00023c0003000002000005000005540 10 18)) = true := g_11.2.2.2.2.2.1
lemma c_121_1e_5l : ckA 8 8 1 5 1 0 5 1 30 0x752105206521462145203510362146206211051265205210352045104610651075117611461965113610062062103620061506217520762075100513 (.X 31 0x1420001b74001270001d50001c50001434001b6800194c00143000126000155c00135800151000142000130c001308001244000e40000e3c000e04000d28000c28000b2800091c00081c0007180005000004000003000002000001000 7 8 3 (.L 13 0x100000300000200000e0400130c001308000e3c00135800093c20091c00065820071800081c0 0 1) (.L 21 0x400000100000300001510000e0400130c00155c000e4000194c001a5c301b68001840201260001164201244001b74001270001d50001c5000142000081c0 0 4)) = true := g_11.2.2.2.2.2.2.1
lemma c_121_1l_5e : ckA 8 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true := g_11.2.2.2.2.2.2.2.1
lemma c_121_5e_9l : ckA 8 8 1 5 5 0 9 1 30 0x52135115211061106214610451065114511752046204520652062113615351035205210761905207511051005120513651075100620362036106210 (.X 32 0x1418000610001d18001a18001918001418001d6c001c6c001a4000194000181400171400095800165400144400134400124400103c000e30000d30000a3000083000031c000b1c000a1c00091c00081c0006100005100003000002000001000 4 5 22 (.L 21 0x91c00031c000a1c000958000300000a30001654000200000d30001c54201c6c001308301344001234301244001d6c001444001d180014180006100005100 7 9) (.L 13 0x31c000a1c00081c000300000a30000830000100000e300018043018140017383017140005100 7 3)) = true := g_11.2.2.2.2.2.2.2.2.1
lemma c_121_5l_9e : ckA 8 8 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true := g_11.2.2.2.2.2.2.2.2.2.1
lemma c_122_1e_0e : ckA 9 136 1 5 1 0 0 0 41 0x36208620752075113611452045116511461185100521351152117620352035100614852185110510062085200615652046204510461062103610752146216521521005120520651075103621051362110621 (.X 36 0x2834002708001e08002644000d5000258400240400118c00218800218000027c001e70001d7000116c001a2000152000192000181c00171c00161c00151c00141c00024c000248001140000f14000e14000d30000b24000a2400081800071800051000010c0002000001000 4 5 21 (.X 7 0x2708001e0800024c00020000027c00047c2005100 0 1 4 (.L 24 0x24c00270800264c202644001b9c20116c001140002840202834000d5000141c00161c00171c002558202584000b5c200b24002180000a2400248020240400032820010c0001000 19 2) (.L 23 0x161c00071800141c002558202584000818000d50002188001a20002834001d88201d7000236830118c0010a0301140001e70002644001e0800139830024c0002000001000 7 22)) (.L 13 0x151c00071800141c001520000818000d50001920000d30000f64300f14000e30300e140005100 7 21)) = true := g_11.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_1l_0l : ckA 9 136 1 5 1 1 0 1 38 0x35203611362146207620861085207611461146107610851075206520452085210513862085114621651075106521752152100520651175110512861162110619062136200618361006206210 (.X 56 0x1f5400155000151400162400093000090400205400156800092000094c001b80201b44001068201140001e20201e2c000a4c200b28001c44001d2c00027020020000253400247420241c00078c002260001884002054001f54000718001e2c001d2c001c44001b4400156800186400185c00162400155000094c000f48001140000f38000d30000930000304000904000b280009200007140006140004000003000002000001000 0 1 3 (.L 10 0x1550001f5400215020188400197c2018640022600004882004000001000 20 21) (.L 18 0x1514001f5400071400197c20186400078c00185c00128c300f4800255c202534000f38000d300016383016240009300009040001000 5 21)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_1e_3e : ckA 9 136 1 5 1 0 3 0 36 0x852105258611061585114621752165217611461175116511362106213611621186200513851005127620462065204610751045106510362006203610061062100520351005105210 (.X 32 0x125800108c00128800108400128000107c001e70001d70001b60001a6000196000175000165000155000124c00101c00100c001014001244001004000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 21 (.L 15 0x101c00101400100c001004000710000510000300000100000610000200000c18300c24000a08300a24000b240 7 16) (.L 28 0x108c00108400107c00101c001d8c201d70001b84201b6000197c201960000710001e70001a60000810001778201750001568201550000e20300e34001650000f3400125800133c30124c001244000b44200b240 35 16)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_1l_3l : ckA 9 136 1 5 1 1 3 1 34 0x8511852175216521861176117511651146113611061962114521352105295211862005128520861005138510762046207520652076104610751065103620062036106210 (.L 53 0xd44000d3c000d38000d30000b44200b2000093c200920000738200710000530200510000a20000610000328200300000118200100000200001008001084001b84201b68001080001074001084001f80201f78001578001c74201c68001968001b68001864201858001758001454201448001348000d44001008000d3c000d38000d30000b20000a200009200007100006100005100003000002000001000 17 13) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_0e_2e : ckA 9 136 1 5 0 0 2 0 36 0x851146117511451165110621361106116211052135115211862085200524861006140513851005127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x127800126800127000108c00227c00217c00207c001e6c001d6c001c6c001a6000196000125c00101400125800105400125000104c001244001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 4 (.L 19 0x125c001258001250001244000f5c200f30000d58200d30000b50200b1c00094420091c000e30000a1c00063820060c00042820040c00050c0 23 18) (.L 25 0x1278001270001268001244001e6c001c6c001a6000094420091c001d6c00196000081c00227430227c00206430207c00022020020000217c00010000238430108c00100400101400050c0 30 18)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_0l_2l : ckA 9 136 1 5 0 1 2 1 37 0x8511462085207520762065207521861076108510751085216510861145203520052852100512461176116511751146103610362006180620621065214621062136110513862062113621 (.L 62 0x244800126400125c00105c20103c000e90200f38001e64201e1c00122400113c000718000920000444200404000018200100000b2000050400232c30237c00207c000314000280300308001d0c00220c00235800244800237c00218820217c00167c00207c00036c001e1c001c74201c60001a6c201a6000126400183400125c00155820154c00144c000a2400122400113c00103c000f38000c34200c20000b20000a200009200003140007180005040004040003080001000 18 36) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_5e_4e : ckA 9 136 1 5 5 0 4 0 30 0x451005100520351005210620751106110621752045206520521135110610051285118510621036146511451165107510521035200513852062113615 (.X 32 0x190c000e34000330000308001944000e70000774001c14000e6c00056c00056800160c00190c00150c000e60000b6000095c001604001504001448001348001140000e3c000b3c000e34000330000b280009200007180005100003080001000 6 7 21 (.L 19 0xe34000e6c00173420095c00056c00092000051000102020114000131030134800194400144800190c0002503003080003300006302007180 13 14) (.L 8 0xe70000e6c001c1400056c000568001d683007740007180 28 14)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_5l_4l : ckA 9 136 1 5 5 1 4 1 34 0x8520761162103620762086207511462145216511461905213621062162116521752146205211352165207520062085218511861105120513861076108510751046186510 (.X 36 0xb1c000a1c00091c00081c000b7c000684002020201880000650001f78000d74000670001b2420186c00126800126400065800185c00163c00154c00144c001244000d40000614000f38000d30000b1c000a1c00091c00081c00060c00041420040000020c2002000001000 17 18 21 (.L 11 0x65000065800144c00163c00154c000f38001a543012680019383012640012440 20 6) (.L 14 0x670000684001d70200d74000c84200d30000d40001e40201f78000b7c000b1c000a1c0011282012440 28 6)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_12 :
    ckA 9 136 1 5 5 0 7 0 22 0x8510461045100621351006110513361062100620061005100521352552116510751062113615521005120520 (.L 38 0xc04000b04000a04000100000c34000b34000228000200000e34000244001438301418001344301318000614001514300f54001418001318000228000f48000448000244000f40000440000f24000c34000e34000b34000c04000b04000a0400091c00081c00061400040c0002000001000 1 12) = true ∧
    ckA 9 136 1 5 5 1 7 1 28 0x4610751036208611761185117511651076106511461985108520861086200513462075207620652005120620852175216521452962103610 (.L 45 0xf30000d30001030000e30000a3c200a20000934200920001a40201a5000133820144c000b20001b5000192c20190400006c200100000118000718001b50001a5000190400181c00051c00161c00176020174800155820154800144c001244001030000f30000e30000d30000b20000a2000092000011800071800041420040c0003080001000 12 15) = true ∧
    ckA 9 136 1 5 4 0 6 0 27 0x451085113611851006216211061105130521051252113511051005203510352452104611451165117511062006103614621065107510 (.L 49 0x164c00135000134800174c00155800155000104800005c20010000156000103c001a0400096030091c00083c30081c000c68200c28000718000e28001918301164000e44000d44001114001a0400155800116400156000174c00164c001550001350001048001348000c2c00111000103c000e28000d28000c28000b2800091c00081c0007180005080004080003080001000 19 22) = true ∧
    ckA 9 136 1 5 4 1 6 1 32 0x36116210362085218611062046217521652162113621051285117611751146116511062186200513851075108610761085207520762046204528652065104618 (.L 52 0x1b5000144c001c50001a5000126c20123c00114c20113c00187020185c001e6800103c00195c001e74001f40201f58001564201654000474300408000508001e68000e58001f58001e74001c50001b50001a5000195c00185c00165400144c00123c00113c00103c00040c000e30000d14300d30000930000b30000730000a2c200a0400082420080400061c2006080005080004080003080001000 20 27) = true ∧
    ckA 9 136 1 5 9 0 8 0 34 0x521461106208511451145206520752045105211351185203611061136104610052035203510851062100610651076147510051252100510051362110621651175117615 (.X 50 0x58400055800053800055000050c00141000040c001e20000844000818000830001510001f20000d30000584001f34002160002054302008001f20001e20000274001c6c000844001b6800192c00185c000204000558000d4c00055000151000141000124c300b4800111c00101c000f1c000538000d30000830000b28000b24000a2400081800071800050c00040c0002000001000 9 11 21 (.L 19 0x1e2000084400017820020400111c00027400101c00177420185c001c40301c6c002160001b68000584001668300558000538000938200b240 8 30) (.L 8 0x84400081800111c000718000f1c00193c30192c000b240 17 8)) = true ∧
    ckA 9 136 1 5 9 1 8 1 41 0x76204520361135100520852186198511051205107511461145116511752175205211351146100620362045106521462165204620362105218618851086208520621036106211051306216510751052103520 (.X 36 0x284000109c00261800240400250400248000238000228000158000218000017c00207c001e6c001d6c001c6c001268001064000d6000185c00160c00152000142000034c00124400103c000638000d14000c14000b14000a1400091400081c0006100005100003080001000 2 3 21 (.X 7 0xd14000a14000914000510000b1400022c2003080 4 6 3 (.L 24 0xa1400091400282820284000192420106400103c00143c201420001520001580002180002380001e84201e6c001a8c201268001d6c001244002674202618000e442006380006100 5 10) (.L 23 0x2180002480001580001e84201e6c002404001520001c6c00010000142000177020185c00270030109c000f5030103c000d60001064000d140009643009140005100006100 32 33)) (.L 13 0x158000248000207c00152000240400017c00081c00250400161c30160c00139430034c0003080 32 21)) = true ∧
    ckA 9 136 1 5 9 0 11 0 28 0x611851062110621361146113521452175256521351052106210361075104610451065100510062005200610051265117615051352110521 (.L 49 0x814000614000914000714000f20000f18000940000740000f38001140000c38300c28000b44300b28000d28001a34300268000260001960000200000100000f2000026c00196c00015400026800195c000260001960000f1800165c300458001454301448001348001140000940000740000f38000d28000c28000b2800091400081400071400061400040c0002000001000 5 8) = true ∧
    ckA 9 136 1 5 9 1 11 1 36 0x351052108529051046107610451085116510751085200611751145114620762086200621851005138610362065207520861965114611621136113511052152113610051262100620 (.X 32 0x228c002280000860002108002008001f6c001e6c001d6c000270001b68001940001840000a5c000a5800153400143400104c00084800104800104400101400103c000e04000d3000022c000a2400081c00061000051000010c0002000001000 0 1 4 (.L 25 0x1044001014001840001048001a44201b68000510000860000848001d6c00061000081c00237420228c001618300a5800091c300a24002280000a5c002008001c5c3002700002000001000 17 16) (.L 19 0x104c00194000103c00104400144c201434000c64200d30001e3c201e6c001a44201b68001534001f6c000e54200e0400037c20010c0001000 19 16)) = true ∧
    ckA 9 136 1 5 8 0 10 0 32 0x85113611521135110521062105100620061062110611621046117511451165110512052005138510452075246520751036104610451076146510521035103520 (.L 62 0x1a34000d54001b34000d30001668001654001d6c00083020080c001678001d7000050c001378301340001170301140000114200204001240001908001f48300f7c000f64001908000f38000238000200000100001d6c000f60000f7c000f5c001678001668001d70000f64001b34001a34001908001850001750001654000d5400020400141c001340001240001140000f38000238000d30000810000b00300b24000a2400080c00061c30060c00050c00040c0002000001000 13 26) = true ∧
    ckA 9 136 1 5 8 1 10 1 36 0x852176113611752186117511462065207620652146218618062185286511461185100620061036203610621005128511751045104610651005138620621136210510351005205210 (.X 32 0xd0c00055c000d8c002254000584001a80000d48000d7c000d44001578001d70001c6c001a64000d0400181c00171c00161c00155000074c001238001138001038000f38000d30000b20000a200009200007180005100003000002000001000 8 11 22 (.L 15 0xd0c000d04000d48000d44000300000100001238001138000200000f38000a08300a2000093c300920000b200 3 13) (.L 28 0xd7c000d30000d8c000d4800227c202254001e3020157800208c201a80001238001550001a64001038002150200584000464200510001d40301d7000055c001c6c00171c00066c30071800074c000b4c200b200 31 13)) = true ∧
    ckA 9 136 1 5 1 0 5 1 36 0x351085213520752106218620852006154610451065214621462075207620051385103620521005206211362165107510361085117511861176114619651165204520621005120620 (.X 35 0x2204000140000100001f3c002344000804000a04002204001184001980001f50001e50001d50001c50001b34001a3400196000171000161000151000144c000248001140000140000f38000d3000022c00092820091400072020071400061400040c0002000001000 0 2 4 (.L 24 0x1f5000144c001d50001f3c000c4c200d30001674201610000f38001a3400040c00183830196000236820234400210c2011840019800011400022803022040001400001000002000 20 31) (.L 16 0x1d50001e5000144c001674201610001578201510000c4c200d30001710001b3400125c200248000b6c20022c0002000 20 29)) = true ∧
    ckA 9 136 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 136 1 5 5 0 9 1 33 0x851185207511452036200510351045103610352086190611062136156211851005134620652075204610621006206511451152100512052065107510351105215211 (.X 32 0x1044001004002018001f40001e24001054000e74001c2c00076c00066c000768001910000b6000075c001050000658001548001448001348001044001004000e3c000e34000430000628000b2800092000071400061400040c0002000001000 3 4 21 (.L 24 0x614000628002018000714000b28001e80201e2400075c001c2c000920001d5c300e74000f70300e3c000220200200000e34000100001f34301f4000100400104400034420040c0 5 6) (.L 13 0x66c00061400062800076c000714000b28000768000b60001968301910000c6030043000040c0 27 6)) = true ∧
    ckA 9 136 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true ∧
    ckA 6 1 2 4 1 0 0 0 22 0x525053114314321042005240430543054201420143043205431542115315321532015300423043104220530 (.X 22 0x150c000350000534000334001348000848000904001104001004000f04000804000538000338000d28000c28000b280009180008180007180005100003080001000 13 3 10 (.X 10 0x9040008040001000004003005100005380003500003380003080003340 6 7 6 (.L 10 0x90400080400094800084800134800024c2003080003500007503007180 1 9) (.L 5 0x9040008040009180008180007180 1 9)) (.L 12 0x100001104000f04000400300510000c44300c28000b3c300b28000534000d280003340 0 1)) = true ∧
    ckA 6 1 2 4 1 1 0 1 14 0x5300430042304224320143054215321152954305420152815305320 (.L 30 0x92c02c32410032402440c10092c00042c00042400092c000920000c20200a30000a34000134300100000400000a34000a3000040c00032400042c00032c000a1c0009200007180002040006140004000003000002000001000 11 9) = true ∧
    ckA 6 1 2 4 1 0 3 0 20 0x5300420543105200435053104230525542114201430432004220430542015301520532053211531 (.X 19 0x14400131c00121c00111c000740000f34000534000e34000d3000012c00072c000a200009200005200007180005080004080003080001000 0 1 6 (.L 5 0x111c00072c00014400012c0001000 7 17) (.L 18 0x121c00071800131c000740000a48300a2000091830092000044c300408000340300308000520000508000534000e340000383001000 7 18)) = true ∧
    ckA 6 1 2 4 1 1 3 1 7 0x422543154211439432153211529 (.L 14 0x6080184081004080105081005080006080005100005180004180004040005080004080003080001000 2 6) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_122_5e_7e : ckA 9 136 1 5 5 0 7 0 22 0x8510461045100621351006110513361062100620061005100521352552116510751062113615521005120520 (.L 38 0xc04000b04000a04000100000c34000b34000228000200000e34000244001438301418001344301318000614001514300f54001418001318000228000f48000448000244000f40000440000f24000c34000e34000b34000c04000b04000a0400091c00081c00061400040c0002000001000 1 12) = true := g_12.1
lemma c_122_5l_7l : ckA 9 136 1 5 5 1 7 1 28 0x4610751036208611761185117511651076106511461985108520861086200513462075207620652005120620852175216521452962103610 (.L 45 0xf30000d30001030000e30000a3c200a20000934200920001a40201a5000133820144c000b20001b5000192c20190400006c200100000118000718001b50001a5000190400181c00051c00161c00176020174800155820154800144c001244001030000f30000e30000d30000b20000a2000092000011800071800041420040c0003080001000 12 15) = true := g_12.2.1
lemma c_122_4e_6e : ckA 9 136 1 5 4 0 6 0 27 0x451085113611851006216211061105130521051252113511051005203510352452104611451165117511062006103614621065107510 (.L 49 0x164c00135000134800174c00155800155000104800005c20010000156000103c001a0400096030091c00083c30081c000c68200c28000718000e28001918301164000e44000d44001114001a0400155800116400156000174c00164c001550001350001048001348000c2c00111000103c000e28000d28000c28000b2800091c00081c0007180005080004080003080001000 19 22) = true := g_12.2.2.1
lemma c_122_4l_6l : ckA 9 136 1 5 4 1 6 1 32 0x36116210362085218611062046217521652162113621051285117611751146116511062186200513851075108610761085207520762046204528652065104618 (.L 52 0x1b5000144c001c50001a5000126c20123c00114c20113c00187020185c001e6800103c00195c001e74001f40201f58001564201654000474300408000508001e68000e58001f58001e74001c50001b50001a5000195c00185c00165400144c00123c00113c00103c00040c000e30000d14300d30000930000b30000730000a2c200a0400082420080400061c2006080005080004080003080001000 20 27) = true := g_12.2.2.2.1
lemma c_122_9e_8e : ckA 9 136 1 5 9 0 8 0 34 0x521461106208511451145206520752045105211351185203611061136104610052035203510851062100610651076147510051252100510051362110621651175117615 (.X 50 0x58400055800053800055000050c00141000040c001e20000844000818000830001510001f20000d30000584001f34002160002054302008001f20001e20000274001c6c000844001b6800192c00185c000204000558000d4c00055000151000141000124c300b4800111c00101c000f1c000538000d30000830000b28000b24000a2400081800071800050c00040c0002000001000 9 11 21 (.L 19 0x1e2000084400017820020400111c00027400101c00177420185c001c40301c6c002160001b68000584001668300558000538000938200b240 8 30) (.L 8 0x84400081800111c000718000f1c00193c30192c000b240 17 8)) = true := g_12.2.2.2.2.1
lemma c_122_9l_8l : ckA 9 136 1 5 9 1 8 1 41 0x76204520361135100520852186198511051205107511461145116511752175205211351146100620362045106521462165204620362105218618851086208520621036106211051306216510751052103520 (.X 36 0x284000109c00261800240400250400248000238000228000158000218000017c00207c001e6c001d6c001c6c001268001064000d6000185c00160c00152000142000034c00124400103c000638000d14000c14000b14000a1400091400081c0006100005100003080001000 2 3 21 (.X 7 0xd14000a14000914000510000b1400022c2003080 4 6 3 (.L 24 0xa1400091400282820284000192420106400103c00143c201420001520001580002180002380001e84201e6c001a8c201268001d6c001244002674202618000e442006380006100 5 10) (.L 23 0x2180002480001580001e84201e6c002404001520001c6c00010000142000177020185c00270030109c000f5030103c000d60001064000d140009643009140005100006100 32 33)) (.L 13 0x158000248000207c00152000240400017c00081c00250400161c30160c00139430034c0003080 32 21)) = true := g_12.2.2.2.2.2.1
lemma c_122_9e_11e : ckA 9 136 1 5 9 0 11 0 28 0x611851062110621361146113521452175256521351052106210361075104610451065100510062005200610051265117615051352110521 (.L 49 0x814000614000914000714000f20000f18000940000740000f38001140000c38300c28000b44300b28000d28001a34300268000260001960000200000100000f2000026c00196c00015400026800195c000260001960000f1800165c300458001454301448001348001140000940000740000f38000d28000c28000b2800091400081400071400061400040c0002000001000 5 8) = true := g_12.2.2.2.2.2.2.1
lemma c_122_9l_11l : ckA 9 136 1 5 9 1 11 1 36 0x351052108529051046107610451085116510751085200611751145114620762086200621851005138610362065207520861965114611621136113511052152113610051262100620 (.X 32 0x228c002280000860002108002008001f6c001e6c001d6c000270001b68001940001840000a5c000a5800153400143400104c00084800104800104400101400103c000e04000d3000022c000a2400081c00061000051000010c0002000001000 0 1 4 (.L 25 0x1044001014001840001048001a44201b68000510000860000848001d6c00061000081c00237420228c001618300a5800091c300a24002280000a5c002008001c5c3002700002000001000 17 16) (.L 19 0x104c00194000103c00104400144c201434000c64200d30001e3c201e6c001a44201b68001534001f6c000e54200e0400037c20010c0001000 19 16)) = true := g_12.2.2.2.2.2.2.2.1
lemma c_122_8e_10e : ckA 9 136 1 5 8 0 10 0 32 0x85113611521135110521062105100620061062110611621046117511451165110512052005138510452075246520751036104610451076146510521035103520 (.L 62 0x1a34000d54001b34000d30001668001654001d6c00083020080c001678001d7000050c001378301340001170301140000114200204001240001908001f48300f7c000f64001908000f38000238000200000100001d6c000f60000f7c000f5c001678001668001d70000f64001b34001a34001908001850001750001654000d5400020400141c001340001240001140000f38000238000d30000810000b00300b24000a2400080c00061c30060c00050c00040c0002000001000 13 26) = true := g_12.2.2.2.2.2.2.2.2.1
lemma c_122_8l_10l : ckA 9 136 1 5 8 1 10 1 36 0x852176113611752186117511462065207620652146218618062185286511461185100620061036203610621005128511751045104610651005138620621136210510351005205210 (.X 32 0xd0c00055c000d8c002254000584001a80000d48000d7c000d44001578001d70001c6c001a64000d0400181c00171c00161c00155000074c001238001138001038000f38000d30000b20000a200009200007180005100003000002000001000 8 11 22 (.L 15 0xd0c000d04000d48000d44000300000100001238001138000200000f38000a08300a2000093c300920000b200 3 13) (.L 28 0xd7c000d30000d8c000d4800227c202254001e3020157800208c201a80001238001550001a64001038002150200584000464200510001d40301d7000055c001c6c00171c00066c30071800074c000b4c200b200 31 13)) = true := g_12.2.2.2.2.2.2.2.2.2.1
lemma c_122_1e_5l : ckA 9 136 1 5 1 0 5 1 36 0x351085213520752106218620852006154610451065214621462075207620051385103620521005206211362165107510361085117511861176114619651165204520621005120620 (.X 35 0x2204000140000100001f3c002344000804000a04002204001184001980001f50001e50001d50001c50001b34001a3400196000171000161000151000144c000248001140000140000f38000d3000022c00092820091400072020071400061400040c0002000001000 0 2 4 (.L 24 0x1f5000144c001d50001f3c000c4c200d30001674201610000f38001a3400040c00183830196000236820234400210c2011840019800011400022803022040001400001000002000 20 31) (.L 16 0x1d50001e5000144c001674201610001578201510000c4c200d30001710001b3400125c200248000b6c20022c0002000 20 29)) = true := g_12.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_1l_5e : ckA 9 136 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_5e_9l : ckA 9 136 1 5 5 0 9 1 33 0x851185207511452036200510351045103610352086190611062136156211851005134620652075204610621006206511451152100512052065107510351105215211 (.X 32 0x1044001004002018001f40001e24001054000e74001c2c00076c00066c000768001910000b6000075c001050000658001548001448001348001044001004000e3c000e34000430000628000b2800092000071400061400040c0002000001000 3 4 21 (.L 24 0x614000628002018000714000b28001e80201e2400075c001c2c000920001d5c300e74000f70300e3c000220200200000e34000100001f34301f4000100400104400034420040c0 5 6) (.L 13 0x66c00061400062800076c000714000b28000768000b60001968301910000c6030043000040c0 27 6)) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_5l_9e : ckA 9 136 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_200_1e_0e : ckA 6 1 2 4 1 0 0 0 22 0x525053114314321042005240430543054201420143043205431542115315321532015300423043104220530 (.X 22 0x150c000350000534000334001348000848000904001104001004000f04000804000538000338000d28000c28000b280009180008180007180005100003080001000 13 3 10 (.X 10 0x9040008040001000004003005100005380003500003380003080003340 6 7 6 (.L 10 0x90400080400094800084800134800024c2003080003500007503007180 1 9) (.L 5 0x9040008040009180008180007180 1 9)) (.L 12 0x100001104000f04000400300510000c44300c28000b3c300b28000534000d280003340 0 1)) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_200_1l_0l : ckA 6 1 2 4 1 1 0 1 14 0x5300430042304224320143054215321152954305420152815305320 (.L 30 0x92c02c32410032402440c10092c00042c00042400092c000920000c20200a30000a34000134300100000400000a34000a3000040c00032400042c00032c000a1c0009200007180002040006140004000003000002000001000 11 9) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_200_1e_3e : ckA 6 1 2 4 1 0 3 0 20 0x5300420543105200435053104230525542114201430432004220430542015301520532053211531 (.X 19 0x14400131c00121c00111c000740000f34000534000e34000d3000012c00072c000a200009200005200007180005080004080003080001000 0 1 6 (.L 5 0x111c00072c00014400012c0001000 7 17) (.L 18 0x121c00071800131c000740000a48300a2000091830092000044c300408000340300308000520000508000534000e340000383001000 7 18)) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_200_1l_3l : ckA 6 1 2 4 1 1 3 1 7 0x422543154211439432153211529 (.L 14 0x6080184081004080105081005080006080005100005180004180004040005080004080003080001000 2 6) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_13 :
    ckA 6 1 2 4 0 0 2 0 21 0x153143201420153014310434053004204321542154200431053105215320042354300422052453211521 (.X 20 0x1404000a4c001348000a18001118001030000f0c000e0c000d0c00012c000c2c00032c000a140009140008140007140006100005100003080001000 6 17 7 (.L 5 0xa14000510000a180006100011180 5 10) (.L 20 0xa14000814000714000914000a4c00142030140400001c30010000102430103000134800012c000c2c000d48200d0c00032c000e0c0011383011180 5 10)) = true ∧
    ckA 6 1 2 4 0 1 2 1 7 0x1438432054300423542015285320 (.L 14 0x20c00c50810050800841410050c00040c00041400061400040800050800040c00020c0002000001000 3 2) = true ∧
    ckA 7 1 2 4 1 0 0 0 27 0x153164210524042014200430532164315431542015305320042205300531043164306420432014300525542114314321543004236530 (.X 28 0x1914000550001a50000844001124001938001838001738000e4c000a08000858000e5400144800134800113c00103c00023c000e34000c04000b04000a0400090400081c00011800050c00040c0002000001000 3 4 6 (.X 3 0xb0400042c30040c0 1 9 12 (.L 13 0x1738000e54000e3400165c30085800075430081c00103430103c00084400113c0011240009040 14 23) (.L 16 0x1938000e4c000e3400191400134800103430103c00055000144800023c001a50000200000c68200c040001000009040 14 25)) (.L 18 0x904000a04000100001124000a0800020000113c00023c00103c000d40200e34001938000e4c00191400134800050c00120c00040c0 1 9)) = true ∧
    ckA 7 1 2 4 1 1 0 1 24 0x653064306420543104306431053043201430652064215321153115290423053154305420153053201528542104226521 (.X 36 0x130400120400110400013400010000023400020000092000172400095800171c00161c000c2c000c08000954000654001250000c5000130400120400110400103c000938000638000234000134000c28000b2800092000071000061000051000050c00040c0002000001000 4 5 7 (.L 6 0x172400095800171c00161c0007100005100 9 23) (.L 15 0x95800092000161c000b20300c2c000740000c5000103c00125000133c2013040012040011040005443005100 22 9)) = true ∧
    ckA 7 1 2 4 1 0 3 0 26 0x5310435052564316521642115315431542153210530043005200423042204206530642015301520543053201430142054204320 (.X 27 0xc64000b58000c60000b54000c5c000b50001648001544001444001340001240001140000c24000b3c000b38000b34000c20000b280009140008040007100006100005100001100003000002000001000 1 8 19 (.L 15 0xb3c000b34000b38000b2800073c3007100006343006100003383003000002283002000001100001000008040 15 11) (.L 19 0xb58000b54000b50000b3c00164800154400144400073c30071000124000114000051000134000091400194c200c64000c24000c200008040 22 11)) = true ∧
    ckA 7 1 2 4 1 1 3 1 20 0x53201530053054206431543143211439543064206520653064300423042265216421542153211529 (.L 31 0x818000718000a18000918000b20000b1c001028001024000b4c00104c00124c001148201114000f14001028001024000f38000d38000510000d30000b20000b1c000a1800091800081800071800050c0004080003080001080001000 6 8) = true ∧
    ckA 7 1 2 4 0 0 2 0 26 0x5310431052164211531152153211431542143210530043405240423042204206530643065206420153054305320142054204320 (.X 27 0xc64000c60000c5c000b5800164400154c00144c00114c001240001140000c24000b3c000c20000b38000c1c000b34000c18000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 11 0xc24000c20000c1c000c1800091000081000070400060400040c00010c00050c0 9 12) (.L 22 0xc64000c5c000c60000c1800156430154c00145c30144c00126030124000060400114c001140000100001644000200000b58000a08200b28000b3c00053c30050c0 25 12)) = true ∧
    ckA 7 1 2 4 0 1 2 1 11 0x4236520642064306530543043201438542053201528 (.L 25 0x610018210100610000210018510108510100214000510000608000614000a18000a24000a1c000a20000a1800090800080800071400061400021400021000051000040c0002040001000 4 6) = true ∧
    ckA 7 1 2 4 9 0 8 0 28 0x1431043015304321052015201420053115310521152153215421642165256420532065245420042004220530643054304320143004230431 (.X 37 0x768000738000c0400011400072000071800010000186c000768001918300b6400075c00140400011400183c000c2800165c300b58000148000354000f38001350301340001148301140000f40000f34000e34000324000c24000b24000a240007200007180005100003080001000 2 3 6 (.L 15 0x100000c04001b0030186c000c2400183c000324000f380003540007380008542007200007680002683003080 0 1) (.L 7 0xc04000114000c240005100003240003100003080 1 12)) = true ∧
    ckA 7 1 2 4 9 1 8 1 27 0x53104316529643164211531543153211431542143210530043065280423042204206530643064201530543053201430142054204320 (.X 28 0xc68000b5c000c64000b60000b5800175000164400154c00144c00114c001240001140000c24000b3c000c20000b38000c34000c1c000b280009140008140007040006100005100001100003000002000001000 4 6 7 (.L 9 0xc24000c20000c1c0009140008140007040005100001100006100 9 12) (.X 7 0xb5c000b58000b38000b28000b3c00063c3006100 0 3 6 (.L 16 0xb5c000b5800175000164400144c00114c00154c001a54200c68000c20000c1c0008140007040005000001000003000 23 11) (.L 19 0xc68000c64000c1c00156830154c00126430124000070400114c001140000100001644000200000b58000a08200b28000b380003383003000 26 12))) = true ∧
    ckA 7 1 2 4 9 0 11 0 26 0x4316420153053201520042005200430052115210423053115315321652554211430542054316435042205304320142043211431 (.L 44 0x51000131400121400141400171030175800154c30165400094830090c00025030030800085800080c001820000f60000f64000064300100000704000f60000f64001820000f44001758000858001654001414001314001214001044300c40000f38000d38300c34000c28000b2800072800090c00080c0007180005100003080001000 4 5) = true ∧
    ckA 7 1 2 4 9 1 11 1 26 0x5316439043165290521642115311521532114315421432105300423042204206530643065206420153054305320142054204320 (.X 27 0xc64000b60000c5c000b58000c54000b5000143c001344001244000f44001038000f38000c24000b34000c20000c1c000c18000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 11 0xc24000c20000c1c000c1800091000081000070400060400040c00010c00050c0 9 12) (.L 22 0xc64000c54000c5c000c1800136430134400125430124400105c301038000604000f44000f3800010000143c000200000b50000a08200b28000b3400053430050c0 25 12)) = true ∧
    ckA 7 1 2 4 8 0 10 0 15 0x152014206524143005200430042204200530153053205420432064345430 (.L 32 0xd00034400100d00000400034200110200100408000200000d10000d0800073420081c000a20000920000e28300e1000040c000d08000408000330000b2430022c000620000a2000092000081c0005183004140004000003000002000001000 0 13) = true ∧
    ckA 7 1 2 4 8 1 10 1 26 0x5316431652164211531543154215321053064380430652805200423042204206530642015301520543053201430142054204320 (.X 27 0xc64000b60000b5c000b5800185000174c00164c001548001448001348000c24000b44000c40000b3c000c38000b34000c20000b280009140008040007100006100005100001100003000002000001000 1 8 19 (.L 15 0xb44000b34000b3c000b2800074430071000063430061000033c3003000002283002000001100001000008040 17 11) (.L 19 0xb60000b5c000b58000b4400185000174c00164c000744300710001448001348000510001548000914001954200c64000c24000c200008040 24 11)) = true ∧
    ckA 7 1 2 4 1 0 9 1 27 0x53105250430643165291530653064305430543164215421042004315320432114315321153104236420042205301430142054204320 (.X 28 0x1a1c00076400075000074c00056000055c00115c000558000c54001448001348000c4800054000112400103c000b3c00093c000538000734000c04000b280009200007180001180005100003000002000001000 6 1 18 (.X 6 0x1a1c00075000074c0007340007180001180 8 9 7 (.L 15 0x75000074c001448001348000c48000c5400045420051000055c00054000115c00103c00112400093c0009200 20 7) (.L 18 0x51000055c000540001510300c5400115c00103c000c4800112c000b3c001348000b2800074c000d28200734001a1c0008683009200 4 5)) (.L 12 0x510000560000538001510300c54000360300300000238300200000c040001000001180 4 5)) = true ∧
    ckA 7 1 2 4 1 1 9 0 4 0x1529532165255421 (.L 3 0x20c0002000001000 3 2) = true ∧
    ckA 8 65 2 4 1 0 0 0 32 0x14314321753064206430142054204320143005316421743104300530052504200524153154210422742154306530643153215431043153201530743004237420 (.X 28 0x1f78000d78000174000464001c64000428001b28001a6000196000185c000158000d54001430001330001230000144000c40000c3c000e1c000d1c000c2c000a2400081800071800011400040c0001080001000 6 8 19 (.X 3 0x14300008502008180 3 4 6 (.L 21 0x100000114000158001c00201c64001f14301f78000e58300e1c001960000d78000d1c001a60000d54001068200c40000b54300c2c00123000034830040c0 0 1) (.L 12 0x100000108000174001c00201c64001b08201b28000974200a2400046400042800040c0 0 1)) (.L 23 0x1230000c4000133000034830040c001a40301a6000174c30185c000464001960001c64000070300100000114000158001f14301f78000e58300e1c001e180007180008180 12 18)) = true ∧
    ckA 8 65 2 4 1 1 0 1 31 0x6421652154217430753043201430532115291531752104300530743174206420543164317520652004230531542065306430543004227421153053201528 (.X 39 0x1310001210001110001a28001410000a2400040c001e0c201c78001d50201c74001c5c001738001b28001028000c28001a28001960001758001754001654001410001310001210001110000f4020083c000e34000b3020082c000a2400080400020400071400061400011400040c0002000001000 5 6 19 (.L 9 0x131000121000184c3019600002483002040019140001140006140 4 19) (.L 17 0x1210001110000248300204000d44200e34000114001738000714001754001a1c301a28000954200a24001b2800066c2006140 4 18)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_200_0e_2e : ckA 6 1 2 4 0 0 2 0 21 0x153143201420153014310434053004204321542154200431053105215320042354300422052453211521 (.X 20 0x1404000a4c001348000a18001118001030000f0c000e0c000d0c00012c000c2c00032c000a140009140008140007140006100005100003080001000 6 17 7 (.L 5 0xa14000510000a180006100011180 5 10) (.L 20 0xa14000814000714000914000a4c00142030140400001c30010000102430103000134800012c000c2c000d48200d0c00032c000e0c0011383011180 5 10)) = true := g_13.1
lemma c_200_0l_2l : ckA 6 1 2 4 0 1 2 1 7 0x1438432054300423542015285320 (.L 14 0x20c00c50810050800841410050c00040c00041400061400040800050800040c00020c0002000001000 3 2) = true := g_13.2.1
lemma c_201_1e_0e : ckA 7 1 2 4 1 0 0 0 27 0x153164210524042014200430532164315431542015305320042205300531043164306420432014300525542114314321543004236530 (.X 28 0x1914000550001a50000844001124001938001838001738000e4c000a08000858000e5400144800134800113c00103c00023c000e34000c04000b04000a0400090400081c00011800050c00040c0002000001000 3 4 6 (.X 3 0xb0400042c30040c0 1 9 12 (.L 13 0x1738000e54000e3400165c30085800075430081c00103430103c00084400113c0011240009040 14 23) (.L 16 0x1938000e4c000e3400191400134800103430103c00055000144800023c001a50000200000c68200c040001000009040 14 25)) (.L 18 0x904000a04000100001124000a0800020000113c00023c00103c000d40200e34001938000e4c00191400134800050c00120c00040c0 1 9)) = true := g_13.2.2.1
lemma c_201_1l_0l : ckA 7 1 2 4 1 1 0 1 24 0x653064306420543104306431053043201430652064215321153115290423053154305420153053201528542104226521 (.X 36 0x130400120400110400013400010000023400020000092000172400095800171c00161c000c2c000c08000954000654001250000c5000130400120400110400103c000938000638000234000134000c28000b2800092000071000061000051000050c00040c0002000001000 4 5 7 (.L 6 0x172400095800171c00161c0007100005100 9 23) (.L 15 0x95800092000161c000b20300c2c000740000c5000103c00125000133c2013040012040011040005443005100 22 9)) = true := g_13.2.2.2.1
lemma c_201_1e_3e : ckA 7 1 2 4 1 0 3 0 26 0x5310435052564316521642115315431542153210530043005200423042204206530642015301520543053201430142054204320 (.X 27 0xc64000b58000c60000b54000c5c000b50001648001544001444001340001240001140000c24000b3c000b38000b34000c20000b280009140008040007100006100005100001100003000002000001000 1 8 19 (.L 15 0xb3c000b34000b38000b2800073c3007100006343006100003383003000002283002000001100001000008040 15 11) (.L 19 0xb58000b54000b50000b3c00164800154400144400073c30071000124000114000051000134000091400194c200c64000c24000c200008040 22 11)) = true := g_13.2.2.2.2.1
lemma c_201_1l_3l : ckA 7 1 2 4 1 1 3 1 20 0x53201530053054206431543143211439543064206520653064300423042265216421542153211529 (.L 31 0x818000718000a18000918000b20000b1c001028001024000b4c00104c00124c001148201114000f14001028001024000f38000d38000510000d30000b20000b1c000a1800091800081800071800050c0004080003080001080001000 6 8) = true := g_13.2.2.2.2.2.1
lemma c_201_0e_2e : ckA 7 1 2 4 0 0 2 0 26 0x5310431052164211531152153211431542143210530043405240423042204206530643065206420153054305320142054204320 (.X 27 0xc64000c60000c5c000b5800164400154c00144c00114c001240001140000c24000b3c000c20000b38000c1c000b34000c18000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 11 0xc24000c20000c1c000c1800091000081000070400060400040c00010c00050c0 9 12) (.L 22 0xc64000c5c000c60000c1800156430154c00145c30144c00126030124000060400114c001140000100001644000200000b58000a08200b28000b3c00053c30050c0 25 12)) = true := g_13.2.2.2.2.2.2.1
lemma c_201_0l_2l : ckA 7 1 2 4 0 1 2 1 11 0x4236520642064306530543043201438542053201528 (.L 25 0x610018210100610000210018510108510100214000510000608000614000a18000a24000a1c000a20000a1800090800080800071400061400021400021000051000040c0002040001000 4 6) = true := g_13.2.2.2.2.2.2.2.1
lemma c_201_9e_8e : ckA 7 1 2 4 9 0 8 0 28 0x1431043015304321052015201420053115310521152153215421642165256420532065245420042004220530643054304320143004230431 (.X 37 0x768000738000c0400011400072000071800010000186c000768001918300b6400075c00140400011400183c000c2800165c300b58000148000354000f38001350301340001148301140000f40000f34000e34000324000c24000b24000a240007200007180005100003080001000 2 3 6 (.L 15 0x100000c04001b0030186c000c2400183c000324000f380003540007380008542007200007680002683003080 0 1) (.L 7 0xc04000114000c240005100003240003100003080 1 12)) = true := g_13.2.2.2.2.2.2.2.2.1
lemma c_201_9l_8l : ckA 7 1 2 4 9 1 8 1 27 0x53104316529643164211531543153211431542143210530043065280423042204206530643064201530543053201430142054204320 (.X 28 0xc68000b5c000c64000b60000b5800175000164400154c00144c00114c001240001140000c24000b3c000c20000b38000c34000c1c000b280009140008140007040006100005100001100003000002000001000 4 6 7 (.L 9 0xc24000c20000c1c0009140008140007040005100001100006100 9 12) (.X 7 0xb5c000b58000b38000b28000b3c00063c3006100 0 3 6 (.L 16 0xb5c000b5800175000164400144c00114c00154c001a54200c68000c20000c1c0008140007040005000001000003000 23 11) (.L 19 0xc68000c64000c1c00156830154c00126430124000070400114c001140000100001644000200000b58000a08200b28000b380003383003000 26 12))) = true := g_13.2.2.2.2.2.2.2.2.2.1
lemma c_201_9e_11e : ckA 7 1 2 4 9 0 11 0 26 0x4316420153053201520042005200430052115210423053115315321652554211430542054316435042205304320142043211431 (.L 44 0x51000131400121400141400171030175800154c30165400094830090c00025030030800085800080c001820000f60000f64000064300100000704000f60000f64001820000f44001758000858001654001414001314001214001044300c40000f38000d38300c34000c28000b2800072800090c00080c0007180005100003080001000 4 5) = true := g_13.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_9l_11l : ckA 7 1 2 4 9 1 11 1 26 0x5316439043165290521642115311521532114315421432105300423042204206530643065206420153054305320142054204320 (.X 27 0xc64000b60000c5c000b58000c54000b5000143c001344001244000f44001038000f38000c24000b34000c20000c1c000c18000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 11 0xc24000c20000c1c000c1800091000081000070400060400040c00010c00050c0 9 12) (.L 22 0xc64000c54000c5c000c1800136430134400125430124400105c301038000604000f44000f3800010000143c000200000b50000a08200b28000b3400053430050c0 25 12)) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_8e_10e : ckA 7 1 2 4 8 0 10 0 15 0x152014206524143005200430042204200530153053205420432064345430 (.L 32 0xd00034400100d00000400034200110200100408000200000d10000d0800073420081c000a20000920000e28300e1000040c000d08000408000330000b2430022c000620000a2000092000081c0005183004140004000003000002000001000 0 13) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_8l_10l : ckA 7 1 2 4 8 1 10 1 26 0x5316431652164211531543154215321053064380430652805200423042204206530642015301520543053201430142054204320 (.X 27 0xc64000b60000b5c000b5800185000174c00164c001548001448001348000c24000b44000c40000b3c000c38000b34000c20000b280009140008040007100006100005100001100003000002000001000 1 8 19 (.L 15 0xb44000b34000b3c000b2800074430071000063430061000033c3003000002283002000001100001000008040 17 11) (.L 19 0xb60000b5c000b58000b4400185000174c00164c000744300710001448001348000510001548000914001954200c64000c24000c200008040 24 11)) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_1e_9l : ckA 7 1 2 4 1 0 9 1 27 0x53105250430643165291530653064305430543164215421042004315320432114315321153104236420042205301430142054204320 (.X 28 0x1a1c00076400075000074c00056000055c00115c000558000c54001448001348000c4800054000112400103c000b3c00093c000538000734000c04000b280009200007180001180005100003000002000001000 6 1 18 (.X 6 0x1a1c00075000074c0007340007180001180 8 9 7 (.L 15 0x75000074c001448001348000c48000c5400045420051000055c00054000115c00103c00112400093c0009200 20 7) (.L 18 0x51000055c000540001510300c5400115c00103c000c4800112c000b3c001348000b2800074c000d28200734001a1c0008683009200 4 5)) (.L 12 0x510000560000538001510300c54000360300300000238300200000c040001000001180 4 5)) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_1l_9e : ckA 7 1 2 4 1 1 9 0 4 0x1529532165255421 (.L 3 0x20c0002000001000 3 2) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_202_1e_0e : ckA 8 65 2 4 1 0 0 0 32 0x14314321753064206430142054204320143005316421743104300530052504200524153154210422742154306530643153215431043153201530743004237420 (.X 28 0x1f78000d78000174000464001c64000428001b28001a6000196000185c000158000d54001430001330001230000144000c40000c3c000e1c000d1c000c2c000a2400081800071800011400040c0001080001000 6 8 19 (.X 3 0x14300008502008180 3 4 6 (.L 21 0x100000114000158001c00201c64001f14301f78000e58300e1c001960000d78000d1c001a60000d54001068200c40000b54300c2c00123000034830040c0 0 1) (.L 12 0x100000108000174001c00201c64001b08201b28000974200a2400046400042800040c0 0 1)) (.L 23 0x1230000c4000133000034830040c001a40301a6000174c30185c000464001960001c64000070300100000114000158001f14301f78000e58300e1c001e180007180008180 12 18)) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_202_1l_0l : ckA 8 65 2 4 1 1 0 1 31 0x6421652154217430753043201430532115291531752104300530743174206420543164317520652004230531542065306430543004227421153053201528 (.X 39 0x1310001210001110001a28001410000a2400040c001e0c201c78001d50201c74001c5c001738001b28001028000c28001a28001960001758001754001654001410001310001210001110000f4020083c000e34000b3020082c000a2400080400020400071400061400011400040c0002000001000 5 6 19 (.L 9 0x131000121000184c3019600002483002040019140001140006140 4 19) (.L 17 0x1210001110000248300204000d44200e34000114001738000714001754001a1c301a28000954200a24001b2800066c2006140 4 18)) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_14 :
    ckA 8 65 2 4 1 0 3 0 31 0x531743104357521052574216431652164211531543154215321753005300430052004237420042204206530642015301520543053201430142054204320 (.X 27 0xd78000b74000d70000b6c000d68000b6400185000174c00164c001548001448001348000d44000b40000b3c000b38000d30000b280009140008040007100006100005100001100003000002000001000 1 8 19 (.L 15 0xb40000b38000b3c000b2800074030071000063830061000033c3003000002283002000001100001000008040 16 11) (.L 24 0xb74000b6c000b64000b4000187420185000176c20174c00166420164c000740300710001448001348000510001548000914001e54200d78001124300d44000d300008302008040 29 11)) = true ∧
    ckA 8 65 2 4 1 1 3 1 27 0x53065306431543174306430743174216421753015305430752065205320042275216521542064205421152953214321143904237420 (.L 44 0x14400160400013800010000194420193c001558200f54000d38200d2000070020081c000f30000c20001030001a40201a2c000b50001a2c00193c001850201760000b4c00170c001604000f54000b5000124c200648000144001030000f30000138000d20000c20000b2800092820062400081c0006100003100005100003080001000 17 1) = true ∧
    ckA 8 65 2 4 0 0 2 0 31 0x531043105217421642115311521532114315421432175300530743004347520052404237420042204206530643065206420153054305320142054204320 (.X 27 0xd78000d74000d70000b6c001a5400195c00185c00155c001650001550000d4c000b48000d44000b40000d3c000b38000d30000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 6 (.L 15 0xd4c000d44000d3c000d3000094c20091000084420081000073c20070400063020060400040c00010c00050c0 19 13) (.L 24 0xd78000d70000d74000d3000197830195c00187030185c00167430165000063020060400155c001550000100001a54000200001b68300b6c000a08200b28000b4800054830050c0 30 13)) = true ∧
    ckA 8 65 2 4 0 1 2 1 15 0x753004237520652074306430143843205430653074206420542015285320 (.L 29 0x71401c21411460810021c00071400861c11461c10021800021400061c000614000218000e14300e34000434000d28000d30000b3020022c00092820062400021c00061c00081c00061400031020020c0002000001000 5 7) = true ∧
    ckA 8 65 2 4 9 0 8 0 31 0x1530152053201521153153216421542165250430053005201420432114310521043174300531042043201430042274215430643004237420542064206524 (.X 42 0x82c00081c000e10000d1000040c00152000142000084c000f10000c10001e50301e70001d4c301c7400185c001744001c08001b3c301b64001a30301a6400176400022800185800175800152000142000084c000a48001140000f10000e10000d10000c1000082c000a2400081c00061400040c0002040002000001000 1 2 18 (.L 17 0x81c00152000181c20185c000954300a24001744000a18001140000614000e40200e10000d14300d1000040c00010c2002040 7 8) (.L 8 0x82c00152000122c300a48000954300a240002280002040 11 8)) = true ∧
    ckA 8 65 2 4 9 1 8 1 32 0x64200420053075294321143165306430543054201430642154211531532174314320142054316431752805317420753074300430042274210423043153201530 (.X 28 0x167c001e14001d1400136c000570001b6800160400195c00185c00015c00163c00153c001350001344001244000d44000540000f38000d30000b0c000a0c00090c00080c00070c0005180005100003080001000 0 1 6 (.X 7 0x1e14000540000518000510001d140000743001000 16 5 27 (.L 19 0x90c000308000a0c001f2420167c001a08301b6800122830124400163c00136c001344000f38001350001e38201e140004503005100005400 3 9) (.L 21 0x518001e1400151830153c000e78300f3800163c00167c00097c30090c000308000a0c001a08301b68001228301244001b34000d44000d300010303005400 6 5)) (.L 12 0x90c00080c00070c001f2420167c00192020195c00181c20185c00160400015c0001000 3 9)) = true ∧
    ckA 8 65 2 4 9 0 11 0 27 0x42014310530742004230431052115210531153114201430432015300520432164355431532165255421532015200422043054206420 (.L 43 0x360000330001a0c000308000d60300534000430300510001068301038000f08300f38000114000138000100001700301758001654001a0c00195430192c000114000360001758001258001650001654001350301320001148301120001038000f38000138000534000330000b24000a240008180007180005100003080001000 24 3) = true ∧
    ckA 8 65 2 4 9 1 11 1 31 0x531743904317529052174216421153115215321143154214321753005307430752004237420042204206530643065206420153054305320142054204320 (.X 27 0xd78000b74000d70000b6c000d68000b6400184c001754001654001354001448001348000d44000b40000d3c000d38000d30000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 15 0xd44000d3c000d38000d3000094420091000083c20081000073820070400063020060400040c00010c00050c0 17 13) (.L 24 0xd78000d68000d70000d3000177830175400166830165400147030144800063020060400135400134800010000184c000200001960300b64000a08200b28000b4000054030050c0 30 13)) = true ∧
    ckA 8 65 2 4 8 0 10 0 15 0x153004200430143014204320042205300520152054306434532065245420 (.L 30 0xa10028210100210000a10008910128910100224000910000228000a24000d28200d2000081c000e1c300238000620000c20000d20000224000b30300b24000a2400021000091000081c00051830021400040c0002000001000 4 10) = true ∧
    ckA 8 65 2 4 8 1 10 1 31 0x6530152054301530643174207438053114301420543115315321753064210423752854216521532064204320542074310430042075210520742105300422 (.X 27 0x1e70001d2c001c2c000b6c00146800193c000f60000f5c001624000954001448000d48001348000f44000d40000f38000d30000b20000a200009200007000006000005000004000003000002000001000 8 10 19 (.L 15 0x300000100000600000500001d0c301d2c001b04300b6c001618301624001514300954000b20000920000a200 0 3) (.L 24 0x700000200000400000100001a1c201468001008200d40000c10200d30001b04300b6c001448000d48001c2c001348001e7000174c200f5c001178300f4400193c000a64200a200 0 7)) = true ∧
    ckA 8 65 2 4 1 0 9 1 32 0x14201430153174200531753043205420642004317421743104300420052504237430542164210530643053215430653004227529532015304321143154316431 (.X 28 0x1f64001e64001d28001c40001b40001a4000196000056000185c00105800151c00141c00131c00121c00104400103c000a38000338000e34000730000524000b24000a040009200007180005100003080001000 0 1 18 (.L 23 0x121c00131c000730001f48301f64001e4c301e6400043030051000196000056000185c001c5c301c40001b40001058001d6c301d28000258300308000a040003040001000 7 18) (.X 3 0x141c0000502001000 4 5 6 (.L 21 0x1b40001058001c40001d6c301d2800025830030800177020185c000a38000338001960000e34001f6400153430151c00127c20121c0007300004303005100 16 27) (.L 12 0x1c4000103c001a4000177020185c000b3c200b240008682009200005600005240005100 16 28))) = true ∧
    ckA 8 65 2 4 1 1 9 0 4 0x1529532165255421 (.L 3 0x20c0002000001000 3 2) = true ∧
    ckA 7 1 2 5 1 0 0 0 28 0x624152015300520532065216530063106254621452065204620163046306320052305314631653106306321163145211531532105220530 (.X 29 0x16c001a5c00176400016000153400174400015800045800164800042400152c00142c00132c001218000918000f40001140000b40000f30000e30000d30000b2800012000092000011c0006140004080003080001000 5 6 6 (.L 7 0x1580001200016480009200012180009180006140 22 1) (.X 6 0x152c000b40000b2800142c0005503006140 2 3 7 (.L 17 0x11c000160000100000e1c300e30001a60301a5c001900301764000f30001744000f40001140000b40000b280003283003080 7 1) (.L 23 0xb4000152c000f40001534000f30000d30000e3000073820011c00012000042002091010042402421010090800042000092000012000011c0001580004580004080003080 16 11))) = true ∧
    ckA 7 1 2 5 1 1 0 1 22 0x631653165214631163146211629632106300522053065300523652046301630462016286320453015305320 (.L 43 0x200000228000100000928000b04200c2c000954000c3400115430113800063430060c00123800070c001250000c34000c2c00072800022800095400113c000c50001250000c4c00104c001238001138001038000f38000c34000c2c00061000092800072800022800092000052000070c00060c00050c00040c0002000001000 0 2) = true ∧
    ckA 7 1 2 5 1 0 3 0 24 0x163106304520152015305320652163214621463165311630162005300620632046200625652006310522052005230535 (.X 23 0x174000151400103800110c00035800154800144800134800113c00103c000e34000334000c20000b2000032800032400051c00081c0006040005040004040003080001000 16 23 7 (.L 20 0x308000328000358000324001408301448001328301348000c58300c20000b24300b2000154800081c00151400051c0005040004040017103017400 2 3) (.L 7 0x33400110c000e3400113c00103800103c0017400 13 3)) = true ∧
    ckA 7 1 2 5 1 1 3 1 17 0x65314621652163211629453116305321153905220630052346206520653063204630 (.L 27 0x50c00050800040c000200000404000100000128000628200718000738000f3800101c00102c000508000f34000f38000738000d30000404000b2400012800092000071800050c00040c0002000001000 3 5) = true ∧
    ckA 7 1 2 5 0 0 2 0 26 0x6314521052006240630052205346521162116314621632165205321153115204520532005316530463046201630632005230621 (.X 25 0x16400184800183000175000165000155000125000144c000134000d1000123c001138001038000f38000d24000c2c000a2000092000011c0005180001180005080004080003080001000 2 3 7 (.L 7 0x118000134000518000d100005080004080003080 6 1) (.L 23 0x13400011c000100000164000d24000b1c300c2c001100301138001064301038000920001830000f38000a2000184800123c0017282017500012500015500003543003080 13 1)) = true ∧
    ckA 7 1 2 5 0 1 2 1 17 0x65214621063165204620632116316320162805236530453005224631653153201538 (.L 24 0x40800101000030800103c00032c000b3c000b2800101000032c00103c000b3c000e28200738000734000c34000c24000b280009200007180005180005040004080003080001000 2 4) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_202_1e_3e : ckA 8 65 2 4 1 0 3 0 31 0x531743104357521052574216431652164211531543154215321753005300430052004237420042204206530642015301520543053201430142054204320 (.X 27 0xd78000b74000d70000b6c000d68000b6400185000174c00164c001548001448001348000d44000b40000b3c000b38000d30000b280009140008040007100006100005100001100003000002000001000 1 8 19 (.L 15 0xb40000b38000b3c000b2800074030071000063830061000033c3003000002283002000001100001000008040 16 11) (.L 24 0xb74000b6c000b64000b4000187420185000176c20174c00166420164c000740300710001448001348000510001548000914001e54200d78001124300d44000d300008302008040 29 11)) = true := g_14.1
lemma c_202_1l_3l : ckA 8 65 2 4 1 1 3 1 27 0x53065306431543174306430743174216421753015305430752065205320042275216521542064205421152953214321143904237420 (.L 44 0x14400160400013800010000194420193c001558200f54000d38200d2000070020081c000f30000c20001030001a40201a2c000b50001a2c00193c001850201760000b4c00170c001604000f54000b5000124c200648000144001030000f30000138000d20000c20000b2800092820062400081c0006100003100005100003080001000 17 1) = true := g_14.2.1
lemma c_202_0e_2e : ckA 8 65 2 4 0 0 2 0 31 0x531043105217421642115311521532114315421432175300530743004347520052404237420042204206530643065206420153054305320142054204320 (.X 27 0xd78000d74000d70000b6c001a5400195c00185c00155c001650001550000d4c000b48000d44000b40000d3c000b38000d30000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 6 (.L 15 0xd4c000d44000d3c000d3000094c20091000084420081000073c20070400063020060400040c00010c00050c0 19 13) (.L 24 0xd78000d70000d74000d3000197830195c00187030185c00167430165000063020060400155c001550000100001a54000200001b68300b6c000a08200b28000b4800054830050c0 30 13)) = true := g_14.2.2.1
lemma c_202_0l_2l : ckA 8 65 2 4 0 1 2 1 15 0x753004237520652074306430143843205430653074206420542015285320 (.L 29 0x71401c21411460810021c00071400861c11461c10021800021400061c000614000218000e14300e34000434000d28000d30000b3020022c00092820062400021c00061c00081c00061400031020020c0002000001000 5 7) = true := g_14.2.2.2.1
lemma c_202_9e_8e : ckA 8 65 2 4 9 0 8 0 31 0x1530152053201521153153216421542165250430053005201420432114310521043174300531042043201430042274215430643004237420542064206524 (.X 42 0x82c00081c000e10000d1000040c00152000142000084c000f10000c10001e50301e70001d4c301c7400185c001744001c08001b3c301b64001a30301a6400176400022800185800175800152000142000084c000a48001140000f10000e10000d10000c1000082c000a2400081c00061400040c0002040002000001000 1 2 18 (.L 17 0x81c00152000181c20185c000954300a24001744000a18001140000614000e40200e10000d14300d1000040c00010c2002040 7 8) (.L 8 0x82c00152000122c300a48000954300a240002280002040 11 8)) = true := g_14.2.2.2.2.1
lemma c_202_9l_8l : ckA 8 65 2 4 9 1 8 1 32 0x64200420053075294321143165306430543054201430642154211531532174314320142054316431752805317420753074300430042274210423043153201530 (.X 28 0x167c001e14001d1400136c000570001b6800160400195c00185c00015c00163c00153c001350001344001244000d44000540000f38000d30000b0c000a0c00090c00080c00070c0005180005100003080001000 0 1 6 (.X 7 0x1e14000540000518000510001d140000743001000 16 5 27 (.L 19 0x90c000308000a0c001f2420167c001a08301b6800122830124400163c00136c001344000f38001350001e38201e140004503005100005400 3 9) (.L 21 0x518001e1400151830153c000e78300f3800163c00167c00097c30090c000308000a0c001a08301b68001228301244001b34000d44000d300010303005400 6 5)) (.L 12 0x90c00080c00070c001f2420167c00192020195c00181c20185c00160400015c0001000 3 9)) = true := g_14.2.2.2.2.2.1
lemma c_202_9e_11e : ckA 8 65 2 4 9 0 11 0 27 0x42014310530742004230431052115210531153114201430432015300520432164355431532165255421532015200422043054206420 (.L 43 0x360000330001a0c000308000d60300534000430300510001068301038000f08300f38000114000138000100001700301758001654001a0c00195430192c000114000360001758001258001650001654001350301320001148301120001038000f38000138000534000330000b24000a240008180007180005100003080001000 24 3) = true := g_14.2.2.2.2.2.2.1
lemma c_202_9l_11l : ckA 8 65 2 4 9 1 11 1 31 0x531743904317529052174216421153115215321143154214321753005307430752004237420042204206530643065206420153054305320142054204320 (.X 27 0xd78000b74000d70000b6c000d68000b6400184c001754001654001354001448001348000d44000b40000d3c000d38000d30000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 15 0xd44000d3c000d38000d3000094420091000083c20081000073820070400063020060400040c00010c00050c0 17 13) (.L 24 0xd78000d68000d70000d3000177830175400166830165400147030144800063020060400135400134800010000184c000200001960300b64000a08200b28000b4000054030050c0 30 13)) = true := g_14.2.2.2.2.2.2.2.1
lemma c_202_8e_10e : ckA 8 65 2 4 8 0 10 0 15 0x153004200430143014204320042205300520152054306434532065245420 (.L 30 0xa10028210100210000a10008910128910100224000910000228000a24000d28200d2000081c000e1c300238000620000c20000d20000224000b30300b24000a2400021000091000081c00051830021400040c0002000001000 4 10) = true := g_14.2.2.2.2.2.2.2.2.1
lemma c_202_8l_10l : ckA 8 65 2 4 8 1 10 1 31 0x6530152054301530643174207438053114301420543115315321753064210423752854216521532064204320542074310430042075210520742105300422 (.X 27 0x1e70001d2c001c2c000b6c00146800193c000f60000f5c001624000954001448000d48001348000f44000d40000f38000d30000b20000a200009200007000006000005000004000003000002000001000 8 10 19 (.L 15 0x300000100000600000500001d0c301d2c001b04300b6c001618301624001514300954000b20000920000a200 0 3) (.L 24 0x700000200000400000100001a1c201468001008200d40000c10200d30001b04300b6c001448000d48001c2c001348001e7000174c200f5c001178300f4400193c000a64200a200 0 7)) = true := g_14.2.2.2.2.2.2.2.2.2.1
lemma c_202_1e_9l : ckA 8 65 2 4 1 0 9 1 32 0x14201430153174200531753043205420642004317421743104300420052504237430542164210530643053215430653004227529532015304321143154316431 (.X 28 0x1f64001e64001d28001c40001b40001a4000196000056000185c00105800151c00141c00131c00121c00104400103c000a38000338000e34000730000524000b24000a040009200007180005100003080001000 0 1 18 (.L 23 0x121c00131c000730001f48301f64001e4c301e6400043030051000196000056000185c001c5c301c40001b40001058001d6c301d28000258300308000a040003040001000 7 18) (.X 3 0x141c0000502001000 4 5 6 (.L 21 0x1b40001058001c40001d6c301d2800025830030800177020185c000a38000338001960000e34001f6400153430151c00127c20121c0007300004303005100 16 27) (.L 12 0x1c4000103c001a4000177020185c000b3c200b240008682009200005600005240005100 16 28))) = true := g_14.2.2.2.2.2.2.2.2.2.2.1
lemma c_202_1l_9e : ckA 8 65 2 4 1 1 9 0 4 0x1529532165255421 (.L 3 0x20c0002000001000 3 2) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_1e_0e : ckA 7 1 2 5 1 0 0 0 28 0x624152015300520532065216530063106254621452065204620163046306320052305314631653106306321163145211531532105220530 (.X 29 0x16c001a5c00176400016000153400174400015800045800164800042400152c00142c00132c001218000918000f40001140000b40000f30000e30000d30000b2800012000092000011c0006140004080003080001000 5 6 6 (.L 7 0x1580001200016480009200012180009180006140 22 1) (.X 6 0x152c000b40000b2800142c0005503006140 2 3 7 (.L 17 0x11c000160000100000e1c300e30001a60301a5c001900301764000f30001744000f40001140000b40000b280003283003080 7 1) (.L 23 0xb4000152c000f40001534000f30000d30000e3000073820011c00012000042002091010042402421010090800042000092000012000011c0001580004580004080003080 16 11))) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_1l_0l : ckA 7 1 2 5 1 1 0 1 22 0x631653165214631163146211629632106300522053065300523652046301630462016286320453015305320 (.L 43 0x200000228000100000928000b04200c2c000954000c3400115430113800063430060c00123800070c001250000c34000c2c00072800022800095400113c000c50001250000c4c00104c001238001138001038000f38000c34000c2c00061000092800072800022800092000052000070c00060c00050c00040c0002000001000 0 2) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_1e_3e : ckA 7 1 2 5 1 0 3 0 24 0x163106304520152015305320652163214621463165311630162005300620632046200625652006310522052005230535 (.X 23 0x174000151400103800110c00035800154800144800134800113c00103c000e34000334000c20000b2000032800032400051c00081c0006040005040004040003080001000 16 23 7 (.L 20 0x308000328000358000324001408301448001328301348000c58300c20000b24300b2000154800081c00151400051c0005040004040017103017400 2 3) (.L 7 0x33400110c000e3400113c00103800103c0017400 13 3)) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_1l_3l : ckA 7 1 2 5 1 1 3 1 17 0x65314621652163211629453116305321153905220630052346206520653063204630 (.L 27 0x50c00050800040c000200000404000100000128000628200718000738000f3800101c00102c000508000f34000f38000738000d30000404000b2400012800092000071800050c00040c0002000001000 3 5) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_0e_2e : ckA 7 1 2 5 0 0 2 0 26 0x6314521052006240630052205346521162116314621632165205321153115204520532005316530463046201630632005230621 (.X 25 0x16400184800183000175000165000155000125000144c000134000d1000123c001138001038000f38000d24000c2c000a2000092000011c0005180001180005080004080003080001000 2 3 7 (.L 7 0x118000134000518000d100005080004080003080 6 1) (.L 23 0x13400011c000100000164000d24000b1c300c2c001100301138001064301038000920001830000f38000a2000184800123c0017282017500012500015500003543003080 13 1)) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_0l_2l : ckA 7 1 2 5 0 1 2 1 17 0x65214621063165204620632116316320162805236530453005224631653153201538 (.L 24 0x40800101000030800103c00032c000b3c000b2800101000032c00103c000b3c000e28200738000734000c34000c24000b280009200007180005180005040004080003080001000 2 4) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_15 :
    ckA 7 1 2 5 5 0 4 0 28 0x1620163053211531652005310620063006311631062116210530632046244520153015205320453005236530052045210522652163214625 (.X 36 0x33c00031400030800075800150c00140c000718000c5c001b54301b38001a50301a3800191000196000171c00131c00111c00075800150c00140c00124c30120400104430100400033c000e34000c24000824000b24000a240008180007180003140004080003080001000 9 11 7 (.L 7 0x171c000718000c5c000818000c24000824000b240 7 23) (.L 15 0x171c000758000c5c001858301960000c24001910000a2400040800052820031400030800033c000b3c300b240 7 23)) = true ∧
    ckA 7 1 2 5 5 1 4 1 20 0x15305320063116316321463145300523653065204628163046306320063005306531052265214629 (.L 30 0x408000508001310301348000814300818000d48000718000d2c00072c000c2c001348000d48000a30000c4400104430103c000e3c000e0c000d2c000c2c00072c000a240008180007180005080004080003080001080001000 2 4) = true ∧
    ckA 7 1 2 5 5 0 7 0 25 0x1630632016200620053006300520052205311531453553211520153053204520462005236520062116210631163163214625 (.L 41 0x1244001444001344001544000c48300c28000b50300b2800184c30176000165430175800092800172000091800081800071800176000172000175800101c00070c000714001544001444001344001244000f40300f34000e34000928000c28000b2800091800081800071800041430040400020c3002040001000 17 18) = true ∧
    ckA 7 1 2 5 5 1 7 1 13 0x630653046306531453946200523652005224629652163201630 (.L 20 0x614000b18000714000b28000704000128000100000c00200430000704000b18000424000b280001280009200007140006140004080003080001000 5 6) = true ∧
    ckA 7 1 2 5 4 0 6 0 27 0x62106310520153145215321652005220523053165214621053015301520452045345320063016300620162016316321162163204624 (.L 48 0x1250001244001264001a4800142c001744301754000464300310000268300308000b2400165400033c000c2400164000103c001830201360001340001a4800126400084c00136000125000164000134000175400165400131800142c001338001244000b2800103c00033c000d38300d24000c24000b24000a240007203007040005183005040003100003080001000 20 18) = true ∧
    ckA 7 1 2 5 4 1 6 1 13 0x6321463116310631462145386530052346286520653165210522 (.L 17 0x200000100000b08000804000b30000830000c28000b0800092820052400080400051800071800050c00040c0002000001000 0 2) = true ∧
    ckA 7 1 2 5 1 0 5 1 22 0x1530453045205320653065200631062505230630653105300522463046201630632065214629163146316321 (.X 28 0x1134001034000f3400023c30020000010000084400074000115000104c000b04001548001448001348001134001034000f34000e34000c24000b24000a2400042400081400071400061400040c0002000001000 5 6 6 (.L 7 0x11340010340008440007400008140007140006140 13 17) (.L 12 0x113400103400115000104c001448001348001548000a54200a24000c240006303006140 13 17)) = true ∧
    ckA 7 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 1 2 5 1 0 0 0 34 0x1631163075317530463006257630532115310530053146217521452165210630452015201530062463204620653053204530652075200522052063216531463105230631 (.X 36 0x2110001610001f0c000d80001f18000654000178000b78000d74000b74001120001a5000017000016c000b6c001a6400066000015c00164c00154c00144c000648001128001028000f28000638000d30000830000b24000a2400011c00081c0006140004080003080001000 32 13 7 (.X 7 0x1f18000654000660000614000648002048300d800 21 6 21 (.L 22 0x614000660001014301028000f60300f2800112800112000081c00011c00010000015c00210030211000195c301a64001610001a5000164c00144c00154c0006540 5 6) (.L 19 0x10000011c00017800210030211000081c000b78000408001120000b24000308001128000a24001f0c000f28001f1800183c2006600006540 0 1)) (.L 11 0x17800016c00011c000b78000b6c00081c000b74000830000d74000d30000d800 30 1)) = true ∧
    ckA 8 1 2 5 1 1 0 1 29 0x6301530462005307531063175205320052276214621752165216531463116306320162863211631162965200523762076307530463045306530 (.X 49 0x1718000418000318001c50001618000614001464001460001444001140000758000714001350001340001240000a24001a1c001c5000135000156c000758001a30000d30000a48001464000f60001460000c08001718000418000318001618001504001444001340001240001140000f38000a38000d2c000c2c000a200009200007140006140004000003000002000001000 0 2 15 (.L 19 0x31800171800030000095c300a24000100000a38001504000f3800156c000f6000196c201464001460001c50000d70300d30000c080002000 6 3) (.L 5 0x4180003180004000003000002000 6 4)) = true ∧
    ckA 8 1 2 5 1 0 3 0 31 0x631062005300520462006257521163046216521762176307531463165310522063005351520452065304630632116315320153063201620052365207520 (.X 32 0x278000f74000f48000f70000168000f6c000f60001a1000026400012c00165400185400045c001620001120000f5000155000024c000a4c001240001140000f38000234000c18000b18000a2400042400081c00061400040c0002000001000 0 1 21 (.L 22 0xf60000f50000f48000f3800185400155000124000173830045c001654001140000424001620001120000a2400081c000a4c001e1c20027800024c0002000001000 24 15) (.L 17 0xf38000f74000f6c000f7000173830045c00037430040c000c6c300c18000570300614001a10000b1800016800012c0001000 14 15)) = true ∧
    ckA 8 1 2 5 1 1 3 1 24 0x753165317621752165214621162963214531153953210522063005237630753065307620752065204630163046206320 (.L 43 0xa24000a20000a18000a1400091c00081c00061000051000031c000110000300000100000200000b08200c2c000c5000144c000c5c000c54000c50001758000f5800154c00124c00144c001240001140000f34000e34000a24000c2c000a20000a18000a1400091c00031c00081c0006100001100005100003000002000001000 9 10) = true ∧
    ckA 8 1 2 5 0 0 2 0 31 0x631053106217521652116314621162163211531452153210630053406240523052205207630753065307620752065204630163046206320452015205320 (.X 32 0xf78000f74000f70000e6c001868001b6800146800195800185800175800154c00144c000f30000e48000f2c000e44000f24000e40000f20000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 13 0xf30000f2c000f24000f20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 15) (.L 25 0xf78000f70000f74000f2000197830195800177030175800157430154c00081c00185800144c00021c001868001468000200001b68000100000e6c000d04200e34000e4800054830050c0 30 15)) = true ∧
    ckA 8 1 2 5 0 1 2 1 27 0x63175316531762175216521463116314621632105220630052376307530653076207520652046301630462016286320453015385320 (.L 54 0x106400105c00105800103c00196000175400165400063c30060c00146000125400070c00144400124400072c001344000d2c001a4c200e68000e34000e24000920000e6800106400105c001058001460001960001754001254001654001444001344001244000e3400103c000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 25 16) = true ∧
    ckA 8 1 2 5 5 0 4 0 31 0x7521652016307520053105306521152045200620162006311631062116210520052375306320462463214625653045301531452153215320153005220630 (.X 38 0x178001a3800016400013c000e34000100000178000154001e60001b74001674001c00301c30001b38001338001a3800113800016400181400170c00160c001454300c5000124c30122800104430102800013c000834000e34000c2c000a2400081c00031c0006100005100003080001000 2 3 6 (.L 17 0x1a38001b38000668300610001b7400051000167400181400160c001e6000170c000178000f5c20013c0001640002643003080 14 26) (.L 9 0x1b38000e34001b7400083400167400081c00160c00031c0003080 14 27)) = true ∧
    ckA 8 1 2 5 5 1 4 1 27 0x653175310530532015300522063075217621462965214631163163217620752046286520453076304630063105236530753063201630 (.X 32 0x155000041c000414000408000f68001a6400085c00195400185400154c000c10000b1000154800175800155000041c001340001240001140000f34000e34000c24000b24000a2400080c00070c0001180003180004140004080003080001000 0 1 7 (.L 17 0x414000408000e14300e34000308000f3400080c000f6800085c001a640017580019540018582018540015500000503001000 5 4) (.L 7 0x41c00040800070c0003080003180001180001000 7 4)) = true ∧
    ckA 8 1 2 5 5 0 7 0 26 0x5200630062016204620452065200522053075206320163015300523532015200531153145355321063116310621162146256321 (.L 39 0x1948001244000d44300b34000a64300b28001244000b50001948001848000e60300f3800144c000b5000194800174800184800165c30163c00153c00154c00104c00144c001244001030000930000330000f38000b34000c14000b2800082430081800071800041430040000020c3002000001000 18 25) = true ∧
    ckA 8 1 2 5 5 1 7 1 20 0x6307620462016306520752075310522052376217521652146296531453963207530763046306530 (.L 36 0x122c000b38000b0c000b0800123c000f3800030000020000113c00010000111000040400101000122c00134020133000123c00113c001110001010000c28000b38000f38000b0c000c34000634000c24000b08000a2000092000081c0006140004040003000002000001000 11 18) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_210_5e_4e : ckA 7 1 2 5 5 0 4 0 28 0x1620163053211531652005310620063006311631062116210530632046244520153015205320453005236530052045210522652163214625 (.X 36 0x33c00031400030800075800150c00140c000718000c5c001b54301b38001a50301a3800191000196000171c00131c00111c00075800150c00140c00124c30120400104430100400033c000e34000c24000824000b24000a240008180007180003140004080003080001000 9 11 7 (.L 7 0x171c000718000c5c000818000c24000824000b240 7 23) (.L 15 0x171c000758000c5c001858301960000c24001910000a2400040800052820031400030800033c000b3c300b240 7 23)) = true := g_15.1
lemma c_210_5l_4l : ckA 7 1 2 5 5 1 4 1 20 0x15305320063116316321463145300523653065204628163046306320063005306531052265214629 (.L 30 0x408000508001310301348000814300818000d48000718000d2c00072c000c2c001348000d48000a30000c4400104430103c000e3c000e0c000d2c000c2c00072c000a240008180007180005080004080003080001080001000 2 4) = true := g_15.2.1
lemma c_210_5e_7e : ckA 7 1 2 5 5 0 7 0 25 0x1630632016200620053006300520052205311531453553211520153053204520462005236520062116210631163163214625 (.L 41 0x1244001444001344001544000c48300c28000b50300b2800184c30176000165430175800092800172000091800081800071800176000172000175800101c00070c000714001544001444001344001244000f40300f34000e34000928000c28000b2800091800081800071800041430040400020c3002040001000 17 18) = true := g_15.2.2.1
lemma c_210_5l_7l : ckA 7 1 2 5 5 1 7 1 13 0x630653046306531453946200523652005224629652163201630 (.L 20 0x614000b18000714000b28000704000128000100000c00200430000704000b18000424000b280001280009200007140006140004080003080001000 5 6) = true := g_15.2.2.2.1
lemma c_210_4e_6e : ckA 7 1 2 5 4 0 6 0 27 0x62106310520153145215321652005220523053165214621053015301520452045345320063016300620162016316321162163204624 (.L 48 0x1250001244001264001a4800142c001744301754000464300310000268300308000b2400165400033c000c2400164000103c001830201360001340001a4800126400084c00136000125000164000134000175400165400131800142c001338001244000b2800103c00033c000d38300d24000c24000b24000a240007203007040005183005040003100003080001000 20 18) = true := g_15.2.2.2.2.1
lemma c_210_4l_6l : ckA 7 1 2 5 4 1 6 1 13 0x6321463116310631462145386530052346286520653165210522 (.L 17 0x200000100000b08000804000b30000830000c28000b0800092820052400080400051800071800050c00040c0002000001000 0 2) = true := g_15.2.2.2.2.2.1
lemma c_210_1e_5l : ckA 7 1 2 5 1 0 5 1 22 0x1530453045205320653065200631062505230630653105300522463046201630632065214629163146316321 (.X 28 0x1134001034000f3400023c30020000010000084400074000115000104c000b04001548001448001348001134001034000f34000e34000c24000b24000a2400042400081400071400061400040c0002000001000 5 6 6 (.L 7 0x11340010340008440007400008140007140006140 13 17) (.L 12 0x113400103400115000104c001448001348001548000a54200a24000c240006303006140 13 17)) = true := g_15.2.2.2.2.2.2.1
lemma c_210_1l_5e : ckA 7 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true := g_15.2.2.2.2.2.2.2.1
lemma c_211_1e_0e : ckA 8 1 2 5 1 0 0 0 34 0x1631163075317530463006257630532115310530053146217521452165210630452015201530062463204620653053204530652075200522052063216531463105230631 (.X 36 0x2110001610001f0c000d80001f18000654000178000b78000d74000b74001120001a5000017000016c000b6c001a6400066000015c00164c00154c00144c000648001128001028000f28000638000d30000830000b24000a2400011c00081c0006140004080003080001000 32 13 7 (.X 7 0x1f18000654000660000614000648002048300d800 21 6 21 (.L 22 0x614000660001014301028000f60300f2800112800112000081c00011c00010000015c00210030211000195c301a64001610001a5000164c00144c00154c0006540 5 6) (.L 19 0x10000011c00017800210030211000081c000b78000408001120000b24000308001128000a24001f0c000f28001f1800183c2006600006540 0 1)) (.L 11 0x17800016c00011c000b78000b6c00081c000b74000830000d74000d30000d800 30 1)) = true := g_15.2.2.2.2.2.2.2.2.1
lemma c_211_1l_0l : ckA 8 1 2 5 1 1 0 1 29 0x6301530462005307531063175205320052276214621752165216531463116306320162863211631162965200523762076307530463045306530 (.X 49 0x1718000418000318001c50001618000614001464001460001444001140000758000714001350001340001240000a24001a1c001c5000135000156c000758001a30000d30000a48001464000f60001460000c08001718000418000318001618001504001444001340001240001140000f38000a38000d2c000c2c000a200009200007140006140004000003000002000001000 0 2 15 (.L 19 0x31800171800030000095c300a24000100000a38001504000f3800156c000f6000196c201464001460001c50000d70300d30000c080002000 6 3) (.L 5 0x4180003180004000003000002000 6 4)) = true := g_15.2.2.2.2.2.2.2.2.2.1
lemma c_211_1e_3e : ckA 8 1 2 5 1 0 3 0 31 0x631062005300520462006257521163046216521762176307531463165310522063005351520452065304630632116315320153063201620052365207520 (.X 32 0x278000f74000f48000f70000168000f6c000f60001a1000026400012c00165400185400045c001620001120000f5000155000024c000a4c001240001140000f38000234000c18000b18000a2400042400081c00061400040c0002000001000 0 1 21 (.L 22 0xf60000f50000f48000f3800185400155000124000173830045c001654001140000424001620001120000a2400081c000a4c001e1c20027800024c0002000001000 24 15) (.L 17 0xf38000f74000f6c000f7000173830045c00037430040c000c6c300c18000570300614001a10000b1800016800012c0001000 14 15)) = true := g_15.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_1l_3l : ckA 8 1 2 5 1 1 3 1 24 0x753165317621752165214621162963214531153953210522063005237630753065307620752065204630163046206320 (.L 43 0xa24000a20000a18000a1400091c00081c00061000051000031c000110000300000100000200000b08200c2c000c5000144c000c5c000c54000c50001758000f5800154c00124c00144c001240001140000f34000e34000a24000c2c000a20000a18000a1400091c00031c00081c0006100001100005100003000002000001000 9 10) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_0e_2e : ckA 8 1 2 5 0 0 2 0 31 0x631053106217521652116314621162163211531452153210630053406240523052205207630753065307620752065204630163046206320452015205320 (.X 32 0xf78000f74000f70000e6c001868001b6800146800195800185800175800154c00144c000f30000e48000f2c000e44000f24000e40000f20000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 13 0xf30000f2c000f24000f20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 15) (.L 25 0xf78000f70000f74000f2000197830195800177030175800157430154c00081c00185800144c00021c001868001468000200001b68000100000e6c000d04200e34000e4800054830050c0 30 15)) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_0l_2l : ckA 8 1 2 5 0 1 2 1 27 0x63175316531762175216521463116314621632105220630052376307530653076207520652046301630462016286320453015385320 (.L 54 0x106400105c00105800103c00196000175400165400063c30060c00146000125400070c00144400124400072c001344000d2c001a4c200e68000e34000e24000920000e6800106400105c001058001460001960001754001254001654001444001344001244000e3400103c000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 25 16) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5e_4e : ckA 8 1 2 5 5 0 4 0 31 0x7521652016307520053105306521152045200620162006311631062116210520052375306320462463214625653045301531452153215320153005220630 (.X 38 0x178001a3800016400013c000e34000100000178000154001e60001b74001674001c00301c30001b38001338001a3800113800016400181400170c00160c001454300c5000124c30122800104430102800013c000834000e34000c2c000a2400081c00031c0006100005100003080001000 2 3 6 (.L 17 0x1a38001b38000668300610001b7400051000167400181400160c001e6000170c000178000f5c20013c0001640002643003080 14 26) (.L 9 0x1b38000e34001b7400083400167400081c00160c00031c0003080 14 27)) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5l_4l : ckA 8 1 2 5 5 1 4 1 27 0x653175310530532015300522063075217621462965214631163163217620752046286520453076304630063105236530753063201630 (.X 32 0x155000041c000414000408000f68001a6400085c00195400185400154c000c10000b1000154800175800155000041c001340001240001140000f34000e34000c24000b24000a2400080c00070c0001180003180004140004080003080001000 0 1 7 (.L 17 0x414000408000e14300e34000308000f3400080c000f6800085c001a640017580019540018582018540015500000503001000 5 4) (.L 7 0x41c00040800070c0003080003180001180001000 7 4)) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5e_7e : ckA 8 1 2 5 5 0 7 0 26 0x5200630062016204620452065200522053075206320163015300523532015200531153145355321063116310621162146256321 (.L 39 0x1948001244000d44300b34000a64300b28001244000b50001948001848000e60300f3800144c000b5000194800174800184800165c30163c00153c00154c00104c00144c001244001030000930000330000f38000b34000c14000b2800082430081800071800041430040000020c3002000001000 18 25) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5l_7l : ckA 8 1 2 5 5 1 7 1 20 0x6307620462016306520752075310522052376217521652146296531453963207530763046306530 (.L 36 0x122c000b38000b0c000b0800123c000f3800030000020000113c00010000111000040400101000122c00134020133000123c00113c001110001010000c28000b38000f38000b0c000c34000634000c24000b08000a2000092000081c0006140004040003000002000001000 11 18) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_16 :
    ckA 8 1 2 5 4 0 6 0 29 0x65204520053015304534052005227521063175200621053105231531532145210620162006301630632046246521162116314621632153201520 (.L 52 0x1440001240001140000f44300f38000548300508000450300408001340000e34000308001c4c00063400060c001b70000654001b0400010000170020165c001654001b70000a58001668001c4c001b60001630001b0400196830190400180400165c001654000654001440001340001240001140000f38000634000e34000b30300b2000092830092000081c00060c0005080004080003080001000 16 20) = true ∧
    ckA 8 1 2 5 4 1 6 1 24 0x63165311630632076207630463075304538653005237520753176210630652046284631462116316321652105227521 (.L 45 0x124000b04000a0400010000152430155000162c000a0800020000115000065800050800113800060c00050c00123800040c000d48001710200d5c00065800162c000d40000508000a08001150001550000d4c00132000113c001238001138001038000f38000d30000830000b04000a0400012400081c00060c00050c00040c0002000001000 9 1) = true ∧
    ckA 8 1 2 5 9 0 8 0 33 0x162016211631153116306320062106316321753045306530052006200630053005221520462153214521752046207624052305311530752165217625532065204520 (.X 48 0x1720000b2000081c001140000540001a2000192000144000134000124000010000204c30206c001f68301f60001e64301e60001d34001c48301b70001b28000b24001a20001920001720000b2000183800025800175400165400144000134000124000114000023c000510000e10000d30000430000b04000a0400090400081c00021800050c00040c0002000001000 0 2 13 (.L 7 0x1440001140000f5030023c0006443002180002000 16 20) (.L 18 0x1140000540000644300218000510000258000430001654000d30001754001d3400172000077420081c000b20000b040001000002000 16 17)) = true ∧
    ckA 8 1 2 5 9 1 8 1 34 0x4621652146316530632116314520153046301630462063206531763076287530053106316520052375205320152045211531453153210630752105307531762905200522 (.X 36 0x1f74002174001978001478000580002180000a80001f54001e48000c6c001d7000173c001b3c000c6800152000195800185800175800150c001438001338001238001138001038000f34000e34000c2c000a1c00091c00081c0006000005000004000003000002000001000 13 15 22 (.X 6 0x1438001238001138001038000e34000f340 7 9 7 (.L 21 0x60000030000050000181830185800150c000580001958001f54002180001978001f74002174001478001d7000143800107020103800113800094430091c0 0 6) (.L 18 0x1438001238001478001e4800197800195800185800066020060000050000030000058000150c000a80001520000a1c00081c00091c0 14 20)) (.L 14 0x600000400000100001818301858001a10300c68000b04300c2c001758000c6c00173c001b3c000f340 0 6)) = true ∧
    ckA 8 1 2 5 9 0 11 0 30 0x453116216531753546217625652105200630062006210631053105235321153175206520152045200522053046201630532015306320162063211631 (.L 52 0x152400142400162400092000065430060c000250300308000b58300b1400042030051000070c000a14000730000a30000d30001034001240001140000e44300f38000048300100001340000f74001d6c001c4c300170000164001b6800195c00185c001624001524001424001340001240001140001034000f38000730000a30000d30000b14000a1400092000070c00060c0005100003080001000 9 21) = true ∧
    ckA 8 1 2 5 9 1 11 1 31 0x631753905317629062175216521163146211621632115314521532106300523052205207630753065307620752065204630163046206320452015205320 (.X 32 0xf78000e74000f70000e6c000f68000e64001660001960001260001750001650001550001344001244000f30000e40000f2c000f24000f20000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 13 0xf30000f2c000f24000f20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 15) (.L 25 0xf78000f68000f70000f2000177830175000156830155000137030134400081c00165000124400021c001660001260000200001960000100000e64000d04200e34000e4000054030050c0 30 15)) = true ∧
    ckA 8 1 2 5 8 0 10 0 32 0x15301620163063200620752106300530063106210531532015200522052016311621453075346530452046206521632146211531452153217624052365207520 (.L 62 0x20000150800170800160800010000065430061000105c301020000f58300f20000b0400051000081c000b5000091400091c00144c001a24001a4800114c20124400144c001b48001a48001948001848000b50001f6030147c000b38001438001a24000914001e6c301e70001d64301d70000a70001b48001a4800194800184800170800160800150800144c001244001020000f20000e30000d30000b04000a0400030400091c00081c0006100005100003000002000001000 0 2) = true ∧
    ckA 8 1 2 5 8 1 10 1 31 0x631062076280520752146207531653176307538653046301630463146216521762115204520153053200630632116310522053063201620052365207520 (.X 32 0x278001a1800067400066000027000016400066c001a3c00191000185c00174400013000025800145800025400144c00044c000f40000448001120001020000638000f38000d28000c28000b2800062400081c00061400040c0002000001000 0 1 22 (.L 22 0x660001a1800063800062400185c001a3c000f38001224300448001744000f4000044c00112000102000144c00081c001458001e1c2002780002580002000001000 24 6) (.L 17 0x62400067400066c00061400122430044800037430040c000d6c300d28000b14300b28001910000c280001640001300001000 9 6)) = true ∧
    ckA 8 1 2 5 1 0 5 1 28 0x7531163106310530763015304520752065200522063063216531463175304620163046306320532065304530052306257621752146296521 (.X 33 0x126c00126000124400120c00126c000f6c00106800191400171400126000120800171c000a1c000854000550000858000c4c00154c00144c001244001038000f38000534000734000c24000b24000a240008180007180005100003000002000001000 9 11 6 (.L 11 0x55000171400053400144c00171c000734000c4c000a1c000c24000a24000b240 20 5) (.L 21 0x1914000550000534001a6430106800144c00073400103800154c000718000f38000854000818000f6c00085800126c001858201260001244000b44300b240 5 25)) = true ∧
    ckA 8 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 1 2 5 5 0 9 1 31 0x531052046207521163006211621163163214625153165215321452106307629453015301520452053206320463006316530753005220530052365207520 (.X 36 0x21400020000027800021c001c0400027800063800047400046c001c2400026400012c001b4c00096800186430185800171c30175800165400144800134400124400044000043c000e28000d28000c28000b2800062000092000021c00021400061400040c0002000001000 0 1 22 (.L 21 0x46c00040c000440001b4c000d0c300d28001a40300968001344000e28000920001244000638000620001448000614001e502002780002140002000001000 27 4) (.L 14 0x44000040c000474001a40300968000d0c300d28000c74300c28001c24000b28001c0400012c0001000 16 4)) = true ∧
    ckA 8 1 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 129 2 5 1 0 0 0 38 0x15315321452185208530063105316521752146211631632163201630462006250523863075304630763065304631452065207520153053201520653175310624063085218531053005200522 (.X 35 0x1e70002494000f8c00248c001e8c002254002154002054001f54001764001948001e74000f68001c68001b68001960001734001558001550001340001240001140000f20000a38000d38000d30000a2c000a2400081c0006000005000004000003000002000001000 12 13 21 (.X 7 0x2154002054001f54001550002254000c88200d300 7 8 22 (.L 16 0x2320020f8c100f8c03e48c102320000f9000248c002494001f94201f54002054001b80301b68000f68000f2000081c0 8 35) (.X 3 0x30000070c20081c0 29 30 22 (.L 11 0x2054001f54001b80301b6800257c302494001c6800248c001e70001e8c001e740 21 32) (.L 14 0x2154001550001384201340001150201140001240001948001960000560200500000400001d10201e740 21 33))) (.L 14 0x500000200000100001814301960000b08300a2c000904300a24001764000a38001734000d38000d300 0 5)) = true ∧
    ckA 9 129 2 5 1 1 0 1 36 0x753076308621762185214630653045306531753146314621053086200631852085308531052386304620762075206520532015300522063063201630162816316321162965217521 (.X 51 0x154400134400114000095c00094800092000164400144400097c000e58200e30000d50200d3000007c200100000f30001e74002374000984001b64001d8800208420200400180400097c001e1c000f1c001d70000b70001b6800040c00190c00180c00095c001644001544001444001344000948001140000f30000e30000d30000b280009200007180007140006140004080003080001000 6 7 6 (.L 19 0x134400154400234c20237400045430040c001d7000190c000b70001b64000b28001b6800172820095c0012683009480009200006203007180 17 19) (.L 9 0x134400114000234c202374002240201d88001e74001e1c0007180 17 19)) = true ∧
    ckA 9 129 2 5 1 0 3 0 36 0x163175311630632165314631852185314630653076308621162046217521762165210630632046204520153015205320062005306520752005220520863005350625852006310523 (.X 32 0x238000168000227c001184002078001f78001d1c001c1c00116c001a6c000f24001a6400076000115c00164c00154c00144c000748001140000940000f30000e30000d3000072c0007280009200007180005000004000003000002000001000 8 9 21 (.L 27 0x748001d1c000760001c1c00214830118400157420154c00146020144c00227020227c00116c00164c001f78001a6c001680002078001a6400238000056430050000018c2001000002000008082009200 18 7) (.L 17 0x72800071800074800072c000e28300e30000d18300d3000214830118400172c30115c000f30001140000f240009400009200 10 7)) = true ∧
    ckA 9 129 2 5 1 1 3 1 31 0x8521853175316531862176217521652146211629632145311539532186300522063085308620052385207630753065307620752065204630163046206320 (.L 50 0xb40000b34000b30000b2800094020091c00083420081c00063020061000052820051000031c000110000300000100000200000e08200f38000f7800187820185c000f74000f68000f78001c74201c6c00136c00196820195c00165c00185c001650001550001344001244000b40000f38000b34000b30000b2800091c00031c00081c0006100001100005100003000002000001000 16 11) = true ∧
    ckA 9 129 2 5 0 0 2 0 36 0x63105310621852175216521163146211621632115314521532186300630853005348620062405238520052205207630753065307620752065204630163046206320452015205320 (.X 32 0x108c001088001084000e80001c78001f78001878001d68001c68001b6800195c00185c001058000e54001050000e4c001048000e4400103c000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 17 0x105800105000104800103c000c58200c28000b50200b2800094820091c00083c20081c00062800041c00060c00040c00050c0 22 16) (.L 27 0x108c00108400108800103c001d8c301d68001b84301b6800198830195c00083c20081c001c6800185c00021c001c78001878000200001f7800010000207c300e80000d04200e34000e5400055430050c0 35 16)) = true ∧
    ckA 9 129 2 5 0 1 2 1 34 0x631853186218521753165317621752165214631163146216321863005220630052385207630853075306530862076207520652046301630462016286320453015385320 (.L 61 0x138000137c001378001348001d80201d70001b7c201b64001a78201a6400064830060c00187000166400070c001854001654000730001754000f3000215c20118400143c30115000114000094020092000118400138000137c001378001870001d70001b64001664001a6400185400175400165400115000134800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 32 19) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_211_4e_6e : ckA 8 1 2 5 4 0 6 0 29 0x65204520053015304534052005227521063175200621053105231531532145210620162006301630632046246521162116314621632153201520 (.L 52 0x1440001240001140000f44300f38000548300508000450300408001340000e34000308001c4c00063400060c001b70000654001b0400010000170020165c001654001b70000a58001668001c4c001b60001630001b0400196830190400180400165c001654000654001440001340001240001140000f38000634000e34000b30300b2000092830092000081c00060c0005080004080003080001000 16 20) = true := g_16.1
lemma c_211_4l_6l : ckA 8 1 2 5 4 1 6 1 24 0x63165311630632076207630463075304538653005237520753176210630652046284631462116316321652105227521 (.L 45 0x124000b04000a0400010000152430155000162c000a0800020000115000065800050800113800060c00050c00123800040c000d48001710200d5c00065800162c000d40000508000a08001150001550000d4c00132000113c001238001138001038000f38000d30000830000b04000a0400012400081c00060c00050c00040c0002000001000 9 1) = true := g_16.2.1
lemma c_211_9e_8e : ckA 8 1 2 5 9 0 8 0 33 0x162016211631153116306320062106316321753045306530052006200630053005221520462153214521752046207624052305311530752165217625532065204520 (.X 48 0x1720000b2000081c001140000540001a2000192000144000134000124000010000204c30206c001f68301f60001e64301e60001d34001c48301b70001b28000b24001a20001920001720000b2000183800025800175400165400144000134000124000114000023c000510000e10000d30000430000b04000a0400090400081c00021800050c00040c0002000001000 0 2 13 (.L 7 0x1440001140000f5030023c0006443002180002000 16 20) (.L 18 0x1140000540000644300218000510000258000430001654000d30001754001d3400172000077420081c000b20000b040001000002000 16 17)) = true := g_16.2.2.1
lemma c_211_9l_8l : ckA 8 1 2 5 9 1 8 1 34 0x4621652146316530632116314520153046301630462063206531763076287530053106316520052375205320152045211531453153210630752105307531762905200522 (.X 36 0x1f74002174001978001478000580002180000a80001f54001e48000c6c001d7000173c001b3c000c6800152000195800185800175800150c001438001338001238001138001038000f34000e34000c2c000a1c00091c00081c0006000005000004000003000002000001000 13 15 22 (.X 6 0x1438001238001138001038000e34000f340 7 9 7 (.L 21 0x60000030000050000181830185800150c000580001958001f54002180001978001f74002174001478001d7000143800107020103800113800094430091c0 0 6) (.L 18 0x1438001238001478001e4800197800195800185800066020060000050000030000058000150c000a80001520000a1c00081c00091c0 14 20)) (.L 14 0x600000400000100001818301858001a10300c68000b04300c2c001758000c6c00173c001b3c000f340 0 6)) = true := g_16.2.2.2.1
lemma c_211_9e_11e : ckA 8 1 2 5 9 0 11 0 30 0x453116216531753546217625652105200630062006210631053105235321153175206520152045200522053046201630532015306320162063211631 (.L 52 0x152400142400162400092000065430060c000250300308000b58300b1400042030051000070c000a14000730000a30000d30001034001240001140000e44300f38000048300100001340000f74001d6c001c4c300170000164001b6800195c00185c001624001524001424001340001240001140001034000f38000730000a30000d30000b14000a1400092000070c00060c0005100003080001000 9 21) = true := g_16.2.2.2.2.1
lemma c_211_9l_11l : ckA 8 1 2 5 9 1 11 1 31 0x631753905317629062175216521163146211621632115314521532106300523052205207630753065307620752065204630163046206320452015205320 (.X 32 0xf78000e74000f70000e6c000f68000e64001660001960001260001750001650001550001344001244000f30000e40000f2c000f24000f20000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 13 0xf30000f2c000f24000f20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 15) (.L 25 0xf78000f68000f70000f2000177830175000156830155000137030134400081c00165000124400021c001660001260000200001960000100000e64000d04200e34000e4000054030050c0 30 15)) = true := g_16.2.2.2.2.2.1
lemma c_211_8e_10e : ckA 8 1 2 5 8 0 10 0 32 0x15301620163063200620752106300530063106210531532015200522052016311621453075346530452046206521632146211531452153217624052365207520 (.L 62 0x20000150800170800160800010000065430061000105c301020000f58300f20000b0400051000081c000b5000091400091c00144c001a24001a4800114c20124400144c001b48001a48001948001848000b50001f6030147c000b38001438001a24000914001e6c301e70001d64301d70000a70001b48001a4800194800184800170800160800150800144c001244001020000f20000e30000d30000b04000a0400030400091c00081c0006100005100003000002000001000 0 2) = true := g_16.2.2.2.2.2.2.1
lemma c_211_8l_10l : ckA 8 1 2 5 8 1 10 1 31 0x631062076280520752146207531653176307538653046301630463146216521762115204520153053200630632116310522053063201620052365207520 (.X 32 0x278001a1800067400066000027000016400066c001a3c00191000185c00174400013000025800145800025400144c00044c000f40000448001120001020000638000f38000d28000c28000b2800062400081c00061400040c0002000001000 0 1 22 (.L 22 0x660001a1800063800062400185c001a3c000f38001224300448001744000f4000044c00112000102000144c00081c001458001e1c2002780002580002000001000 24 6) (.L 17 0x62400067400066c00061400122430044800037430040c000d6c300d28000b14300b28001910000c280001640001300001000 9 6)) = true := g_16.2.2.2.2.2.2.2.1
lemma c_211_1e_5l : ckA 8 1 2 5 1 0 5 1 28 0x7531163106310530763015304520752065200522063063216531463175304620163046306320532065304530052306257621752146296521 (.X 33 0x126c00126000124400120c00126c000f6c00106800191400171400126000120800171c000a1c000854000550000858000c4c00154c00144c001244001038000f38000534000734000c24000b24000a240008180007180005100003000002000001000 9 11 6 (.L 11 0x55000171400053400144c00171c000734000c4c000a1c000c24000a24000b240 20 5) (.L 21 0x1914000550000534001a6430106800144c00073400103800154c000718000f38000854000818000f6c00085800126c001858201260001244000b44300b240 5 25)) = true := g_16.2.2.2.2.2.2.2.2.1
lemma c_211_1l_5e : ckA 8 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true := g_16.2.2.2.2.2.2.2.2.2.1
lemma c_211_5e_9l : ckA 8 1 2 5 5 0 9 1 31 0x531052046207521163006211621163163214625153165215321452106307629453015301520452053206320463006316530753005220530052365207520 (.X 36 0x21400020000027800021c001c0400027800063800047400046c001c2400026400012c001b4c00096800186430185800171c30175800165400144800134400124400044000043c000e28000d28000c28000b2800062000092000021c00021400061400040c0002000001000 0 1 22 (.L 21 0x46c00040c000440001b4c000d0c300d28001a40300968001344000e28000920001244000638000620001448000614001e502002780002140002000001000 27 4) (.L 14 0x44000040c000474001a40300968000d0c300d28000c74300c28001c24000b28001c0400012c0001000 16 4)) = true := g_16.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5l_9e : ckA 8 1 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1e_0e : ckA 9 129 2 5 1 0 0 0 38 0x15315321452185208530063105316521752146211631632163201630462006250523863075304630763065304631452065207520153053201520653175310624063085218531053005200522 (.X 35 0x1e70002494000f8c00248c001e8c002254002154002054001f54001764001948001e74000f68001c68001b68001960001734001558001550001340001240001140000f20000a38000d38000d30000a2c000a2400081c0006000005000004000003000002000001000 12 13 21 (.X 7 0x2154002054001f54001550002254000c88200d300 7 8 22 (.L 16 0x2320020f8c100f8c03e48c102320000f9000248c002494001f94201f54002054001b80301b68000f68000f2000081c0 8 35) (.X 3 0x30000070c20081c0 29 30 22 (.L 11 0x2054001f54001b80301b6800257c302494001c6800248c001e70001e8c001e740 21 32) (.L 14 0x2154001550001384201340001150201140001240001948001960000560200500000400001d10201e740 21 33))) (.L 14 0x500000200000100001814301960000b08300a2c000904300a24001764000a38001734000d38000d300 0 5)) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1l_0l : ckA 9 129 2 5 1 1 0 1 36 0x753076308621762185214630653045306531753146314621053086200631852085308531052386304620762075206520532015300522063063201630162816316321162965217521 (.X 51 0x154400134400114000095c00094800092000164400144400097c000e58200e30000d50200d3000007c200100000f30001e74002374000984001b64001d8800208420200400180400097c001e1c000f1c001d70000b70001b6800040c00190c00180c00095c001644001544001444001344000948001140000f30000e30000d30000b280009200007180007140006140004080003080001000 6 7 6 (.L 19 0x134400154400234c20237400045430040c001d7000190c000b70001b64000b28001b6800172820095c0012683009480009200006203007180 17 19) (.L 9 0x134400114000234c202374002240201d88001e74001e1c0007180 17 19)) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1e_3e : ckA 9 129 2 5 1 0 3 0 36 0x163175311630632165314631852185314630653076308621162046217521762165210630632046204520153015205320062005306520752005220520863005350625852006310523 (.X 32 0x238000168000227c001184002078001f78001d1c001c1c00116c001a6c000f24001a6400076000115c00164c00154c00144c000748001140000940000f30000e30000d3000072c0007280009200007180005000004000003000002000001000 8 9 21 (.L 27 0x748001d1c000760001c1c00214830118400157420154c00146020144c00227020227c00116c00164c001f78001a6c001680002078001a6400238000056430050000018c2001000002000008082009200 18 7) (.L 17 0x72800071800074800072c000e28300e30000d18300d3000214830118400172c30115c000f30001140000f240009400009200 10 7)) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1l_3l : ckA 9 129 2 5 1 1 3 1 31 0x8521853175316531862176217521652146211629632145311539532186300522063085308620052385207630753065307620752065204630163046206320 (.L 50 0xb40000b34000b30000b2800094020091c00083420081c00063020061000052820051000031c000110000300000100000200000e08200f38000f7800187820185c000f74000f68000f78001c74201c6c00136c00196820195c00165c00185c001650001550001344001244000b40000f38000b34000b30000b2800091c00031c00081c0006100001100005100003000002000001000 16 11) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_0e_2e : ckA 9 129 2 5 0 0 2 0 36 0x63105310621852175216521163146211621632115314521532186300630853005348620062405238520052205207630753065307620752065204630163046206320452015205320 (.X 32 0x108c001088001084000e80001c78001f78001878001d68001c68001b6800195c00185c001058000e54001050000e4c001048000e4400103c000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 17 0x105800105000104800103c000c58200c28000b50200b2800094820091c00083c20081c00062800041c00060c00040c00050c0 22 16) (.L 27 0x108c00108400108800103c001d8c301d68001b84301b6800198830195c00083c20081c001c6800185c00021c001c78001878000200001f7800010000207c300e80000d04200e34000e5400055430050c0 35 16)) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_0l_2l : ckA 9 129 2 5 0 1 2 1 34 0x631853186218521753165317621752165214631163146216321863005220630052385207630853075306530862076207520652046301630462016286320453015385320 (.L 61 0x138000137c001378001348001d80201d70001b7c201b64001a78201a6400064830060c00187000166400070c001854001654000730001754000f3000215c20118400143c30115000114000094020092000118400138000137c001378001870001d70001b64001664001a6400185400175400165400115000134800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 32 19) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_17 :
    ckA 9 129 2 5 5 0 4 0 34 0x1620853016300531753065307520652063204624052385200631163106211621462563214530452015208521053006200630052005221531532145217521652153201530 (.X 38 0x81c001758000c1c000b1c000a1c00091c00212830198400205c001f2430197c001778000f70001d70000e68001b6800196000175400174c00175800145430144000124c301240001140000f04000e04000d04000c1c000b1c000a1c00091c00081c0006140004140004080003080001000 0 1 7 (.L 19 0x1778001758000678300614001b58201b68000414000e68000408000e04000308000d04000c0c300c1c00083420081c000b1c00002c3001000 30 23) (.L 11 0x205c001758001d80201d70001b58201b68000f70000e68000f04000e040001000 23 32)) = true ∧
    ckA 9 129 2 5 5 1 4 1 34 0x8530163006317531653185314631163163217521762186207620852075206521462905308621532015308521632005220630652046287630453075304630653005238630 (.X 40 0xa2400210400017c001c28000a40000a3c000a30000100001404002104000e1400202c00017c001b74001e74001c28000158001b64001a6400183020184800173c20174800155820152000135020084c001244000a40000a3c000e34000a30000b0c000a2400081c0006080005080004080003080001000 2 3 16 (.L 21 0x17c002104001a7c301a64000484200408001b64000508001b74000e14001e74000e34001c78301c28001034200a40000a2400202430202c000b0c0003080 31 1) (.L 7 0x1000021040006002006080004842004080003080 0 1)) = true ∧
    ckA 9 129 2 5 5 0 7 0 27 0x462016201520153063201630163153204520063105238520062116210531153145355321062006300530052205206321462565207520 (.L 45 0x81400071400051000061400192030166400151c30165400181030184c00171830174c001668001348000168000148000100000f0030103c00114000166800016800166400184c00174c00165400144430140c000148001348000c4000114000103800103c000d38300334000b30300b24000a240008140007140006140005100003080001000 5 8) = true ∧
    ckA 9 129 2 5 5 1 7 1 27 0x632046204630163006300522763085308630653075308621762185217521462965218531753145396531852075200523862065207620 (.L 42 0x120c00130c00031400030800144820115000104c201140000414200110000008200100001844000164001868001a64001768001868000164001a6400184400165c201654000d54000954000f5400115000130c00120c001140000e3c200e28000c34200c28000b280008242008180007180003140001100003080001000 3 18) = true ∧
    ckA 9 129 2 5 4 0 6 0 31 0x520152045210530153075216520752006201620652106301630532045204534852006211631162146216321632046240522852105310523063153211531 (.L 54 0x33800031000030800033400173820185c000010300100000c08300c24000b34300b24001060001c04000a24001140001c50001428001d44001464001e74200678000564300614001b18001618001c50000678001d44001c04001140001a6c30116800106000064c00146400185c00155830085400142800124c30084800113c00103c000338000334000c24000b24000a2400081c0006140003100003080001000 14 3) = true ∧
    ckA 9 129 2 5 4 1 6 1 31 0x6531753185318621863085214631163163214621762105220630853075307630453865300523063165217521852075208620762046286520163046306320 (.L 54 0x1348001c4c001b4c001364000248300200001d70201e7400146c201428000964200a24000100001e60001528000134001858001558000f34001758001a3c300c68000b5c200c2c001e60001e74000830001c4c001b4c000c68001364001858001558001758001528001428000c18000138000c44001348001044201034000f34000134000e34000c2c000a2400072020070c00051820050c00040c0002000001000 18 19) = true ∧
    ckA 9 129 2 5 9 0 8 0 36 0x52085211621753006301630632016207520462076246520062185300620153153216321163106310522053065307521462145217625652115204520153045305320053105238520 (.X 51 0xf8c000f88000f38000108000100000f7c000f54001604000140001140301244001e7c301d78001c54301d70001704000f8c000f8800215c302148000b48001d68000d80000f7c001b64001d78001d70001b60000660001a60001960001704001604000f54000c2400144c000a4c001244000140000f38000d10000c20000b20000a2000092000070c00060c00050c00040c0001080001000 3 5 6 (.L 11 0x100001604001b00201b60002058200d80000660000d1000060c00040c00050c0 0 1) (.L 19 0x100000108001b00201b6000140830144c000660000a4c00060c000a2000070c000c2000231c200f8c002230300f88000f3800053830050c0 0 1)) = true ∧
    ckA 9 129 2 5 9 1 8 1 39 0x753086298628852086300631853075204521652175210520852153211531853176304620652046300530753115204520653116314621463163210523053115300522063065305320453063201630 (.X 36 0x1e74001d3000261000145400069400242400232400222400212400202400147c001e64001d7000066c00066800196000065c00045800150400143c00044c00014c000648000e4400100c000f0c000e2c000d28000c28000b2800092000031c0006140004080003080001000 0 1 6 (.X 7 0x66c00066800065c0006480006140000143001000 7 3 7 (.L 24 0x2324000920002124001f8c20147c001820301960000d84300d2800143c001e64000c28000f0c001e74001d3000100c001d70001b4020066c001a7030066800064800074830031c0 9 35) (.L 24 0x66800065c001c68201d7000115c200e44001d30000e2c000c28000b28000d28002134202124002324002024001f8c20147c00268020261000143c000408000f0c00030800031c0 26 6)) (.L 14 0x2324002024002224001f8c20147c00268020261000168820045800145400044c00150400014c0001000 9 35)) = true ∧
    ckA 9 129 2 5 9 0 11 0 31 0x1631162115315321462045317535653116206320163063214621053005200630652176250522062065207520063185200621053105234520153015205320 (.L 51 0xc2c000f3000113000103000162c30155800143c301550000244300200000140300100001a54000300001a28000328000a24000724300710000810000610000510001e20301e4c001d18301374001a54001c14301c6c001b64001a2800032800195c00185c001558001550001348000e48001130001030000f30000e34000c2c000a240008100007100006100005100003000002000001000 11 12) = true ∧
    ckA 9 129 2 5 9 1 11 1 36 0x862985218539752116214621063065216321163105220520463075306530763063201630852086300621862005314521153153214620452075208530652076205320152005230631 (.X 32 0x94c001c78002364002264002164001c80001f6c001e6c001974001c30001b6800196000155c00135c001558001550001348001104001004000f04000e04000320000134000c28000b280009140008140007140001180005100003080001000 18 19 7 (.L 27 0xf04000100000134001104001f3c301f6c001a00301b68000b34300b28000744200714001e6c000c28000814001c78001c30000320001c800003080022803022640018082019600019740012743013480 1 15) (.L 17 0x1104000e0400011800100400074420071400043820051000161820155800144020155000091400155c00094c00135c0013480 1 17)) = true ∧
    ckA 9 129 2 5 8 0 10 0 34 0x1631052006300631462145210620852065217521163016207520762453211531152005301530452053200621652063204620453005230531653075346321162105228521 (.L 65 0x768000778000730000718001568200b54002178300384000230300308001218301348000b38000374001c4c000e34001d64001c64001134001960002044202004000060300100001f0400016c00177c30172800166c300a58000a24000b24000374000384002004001f04000778001d64001c64001c4c00016c000768001960000140000b54001728000a58000b38000838000b50001550001348001134000f40300f34000834000e34000730000b24000a240008140007180005100003080001000 26 7) = true ∧
    ckA 9 129 2 5 8 1 10 1 36 0x753116316531463185318521862146307630653005300630752116307621162063216521462163204620452015301520532006206520752005220520853886308520862806310523 (.X 32 0x218c001c4000224c002180001380001f1c001e1c001d1c001c68001b68000764000760000e2400125c00105800125400105000134400124400103c00093c000e2c000d2c000c2c0007280009200007180005000004000003000002000001000 8 9 21 (.L 27 0x760001f1c001e1c001d1c00166030105800237c20218c00177820125c001574201254001c40002180001244001c68001380001344001b6800224c00046c30040000018820010000030000080c2009200 24 7) (.L 17 0x764000718000760000728000d64300d2c000c18300c2c001660301058001428301050000e2c00103c000e2400093c0009200 25 7)) = true ∧
    ckA 9 129 2 5 1 0 5 1 34 0x7621462046307630753065304520453075214631653175318530063185208630062505236520752063211631532015308521053085310630862105226521462963201630 (.X 37 0x810000710000610000910000510001b3c000f8000185c002114200384002004001f04001a70001f70001e70001d70001b2c001a2c001924200364001834001758001540001440001340001240001140000f38000d30000b280009100008100007100006100005100003080001000 0 1 7 (.L 24 0x1340001540001440000e4c200f38001d54201d70000c50300d30001b3c001a70001834001b2c001a2c00185c000b280017580008282008100007583007100006100000183001000 16 19) (.L 14 0x1340001240001540000e4c200f38001e48201e70001d54201d70000f80001f70002004001f040001000 16 19)) = true ∧
    ckA 9 129 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 129 2 5 5 0 9 1 34 0x531152015311530852005238530463075300621162106311631462563215320653045307521632016300630052086298521052205307520462045206520532165214521 (.X 34 0x1c74001c6c002170001c60001c58000e14000e6800128000121000027c001278001c74001c6c001a4400194400176030174c00155830154c00144c00124000114000013c000e34000c20000b20000a2000092000081c00060c00050c00040c0002000001000 3 6 22 (.L 14 0xc20000b2000081c000d30300e3400202c301280001e1c301278000e1400121000050c00040c00060c0 8 12) (.L 24 0x920000c2000081c000f2420013c000d30300e34001e1c301278000100000e68001240000200001a4400114000027c00194400217c202170001b64301c6c001c7400067420060c0 8 9)) = true ∧
    ckA 9 129 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 17 2 6 1 0 0 0 36 0x563046205721562157307630073106311620572047305731173006200730762106307631163047311731472173210623072576205620632046304621163163210622072473204720 (.X 30 0x1e8c002220002150002050001e7c001e30001d30001c3000086c001a28000c2800190400184800015c00160c00150c00140c00130c00120c000844001034000f34000e34000c2c000a2400081c0006100005100003080001000 13 15 6 (.X 6 0x1e30001c30000c28001d30000f74300f340 10 12 14 (.L 21 0x130c00150c00140c00114c30084400175430015c00205000081c00190400068020061000231c301e8c001f64301e7c000510001e30001c14201c30000c280 3 19) (.L 16 0x150c00160c00130c00175430015c001b5830086c00114c300844000100002220001a00301a28000988300a24000c280 3 21)) (.L 9 0x120c00140c001848002150001060201034000e84200e34000f340 3 18)) = true ∧
    ckA 8 17 2 6 1 1 0 1 27 0x73157317631762147311731572147211729732107300622063057305630763006237620473017305720472017287320463016306320 (.L 48 0x200000c08300c2c000100000a2c000e04200f38000a68000f4000156830154400074030070c00164400080c001958301960000f40000f38000d20300d2c000c2c000a68001548000f60001960000f5c00145c001644001544001350201344001244000f40000f38000710000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 0 2) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_212_5e_4e : ckA 9 129 2 5 5 0 4 0 34 0x1620853016300531753065307520652063204624052385200631163106211621462563214530452015208521053006200630052005221531532145217521652153201530 (.X 38 0x81c001758000c1c000b1c000a1c00091c00212830198400205c001f2430197c001778000f70001d70000e68001b6800196000175400174c00175800145430144000124c301240001140000f04000e04000d04000c1c000b1c000a1c00091c00081c0006140004140004080003080001000 0 1 7 (.L 19 0x1778001758000678300614001b58201b68000414000e68000408000e04000308000d04000c0c300c1c00083420081c000b1c00002c3001000 30 23) (.L 11 0x205c001758001d80201d70001b58201b68000f70000e68000f04000e040001000 23 32)) = true := g_17.1
lemma c_212_5l_4l : ckA 9 129 2 5 5 1 4 1 34 0x8530163006317531653185314631163163217521762186207620852075206521462905308621532015308521632005220630652046287630453075304630653005238630 (.X 40 0xa2400210400017c001c28000a40000a3c000a30000100001404002104000e1400202c00017c001b74001e74001c28000158001b64001a6400183020184800173c20174800155820152000135020084c001244000a40000a3c000e34000a30000b0c000a2400081c0006080005080004080003080001000 2 3 16 (.L 21 0x17c002104001a7c301a64000484200408001b64000508001b74000e14001e74000e34001c78301c28001034200a40000a2400202430202c000b0c0003080 31 1) (.L 7 0x1000021040006002006080004842004080003080 0 1)) = true := g_17.2.1
lemma c_212_5e_7e : ckA 9 129 2 5 5 0 7 0 27 0x462016201520153063201630163153204520063105238520062116210531153145355321062006300530052205206321462565207520 (.L 45 0x81400071400051000061400192030166400151c30165400181030184c00171830174c001668001348000168000148000100000f0030103c00114000166800016800166400184c00174c00165400144430140c000148001348000c4000114000103800103c000d38300334000b30300b24000a240008140007140006140005100003080001000 5 8) = true := g_17.2.2.1
lemma c_212_5l_7l : ckA 9 129 2 5 5 1 7 1 27 0x632046204630163006300522763085308630653075308621762185217521462965218531753145396531852075200523862065207620 (.L 42 0x120c00130c00031400030800144820115000104c201140000414200110000008200100001844000164001868001a64001768001868000164001a6400184400165c201654000d54000954000f5400115000130c00120c001140000e3c200e28000c34200c28000b280008242008180007180003140001100003080001000 3 18) = true := g_17.2.2.2.1
lemma c_212_4e_6e : ckA 9 129 2 5 4 0 6 0 31 0x520152045210530153075216520752006201620652106301630532045204534852006211631162146216321632046240522852105310523063153211531 (.L 54 0x33800031000030800033400173820185c000010300100000c08300c24000b34300b24001060001c04000a24001140001c50001428001d44001464001e74200678000564300614001b18001618001c50000678001d44001c04001140001a6c30116800106000064c00146400185c00155830085400142800124c30084800113c00103c000338000334000c24000b24000a2400081c0006140003100003080001000 14 3) = true := g_17.2.2.2.2.1
lemma c_212_4l_6l : ckA 9 129 2 5 4 1 6 1 31 0x6531753185318621863085214631163163214621762105220630853075307630453865300523063165217521852075208620762046286520163046306320 (.L 54 0x1348001c4c001b4c001364000248300200001d70201e7400146c201428000964200a24000100001e60001528000134001858001558000f34001758001a3c300c68000b5c200c2c001e60001e74000830001c4c001b4c000c68001364001858001558001758001528001428000c18000138000c44001348001044201034000f34000134000e34000c2c000a2400072020070c00051820050c00040c0002000001000 18 19) = true := g_17.2.2.2.2.2.1
lemma c_212_9e_8e : ckA 9 129 2 5 9 0 8 0 36 0x52085211621753006301630632016207520462076246520062185300620153153216321163106310522053065307521462145217625652115204520153045305320053105238520 (.X 51 0xf8c000f88000f38000108000100000f7c000f54001604000140001140301244001e7c301d78001c54301d70001704000f8c000f8800215c302148000b48001d68000d80000f7c001b64001d78001d70001b60000660001a60001960001704001604000f54000c2400144c000a4c001244000140000f38000d10000c20000b20000a2000092000070c00060c00050c00040c0001080001000 3 5 6 (.L 11 0x100001604001b00201b60002058200d80000660000d1000060c00040c00050c0 0 1) (.L 19 0x100000108001b00201b6000140830144c000660000a4c00060c000a2000070c000c2000231c200f8c002230300f88000f3800053830050c0 0 1)) = true := g_17.2.2.2.2.2.2.1
lemma c_212_9l_8l : ckA 9 129 2 5 9 1 8 1 39 0x753086298628852086300631853075204521652175210520852153211531853176304620652046300530753115204520653116314621463163210523053115300522063065305320453063201630 (.X 36 0x1e74001d3000261000145400069400242400232400222400212400202400147c001e64001d7000066c00066800196000065c00045800150400143c00044c00014c000648000e4400100c000f0c000e2c000d28000c28000b2800092000031c0006140004080003080001000 0 1 6 (.X 7 0x66c00066800065c0006480006140000143001000 7 3 7 (.L 24 0x2324000920002124001f8c20147c001820301960000d84300d2800143c001e64000c28000f0c001e74001d3000100c001d70001b4020066c001a7030066800064800074830031c0 9 35) (.L 24 0x66800065c001c68201d7000115c200e44001d30000e2c000c28000b28000d28002134202124002324002024001f8c20147c00268020261000143c000408000f0c00030800031c0 26 6)) (.L 14 0x2324002024002224001f8c20147c00268020261000168820045800145400044c00150400014c0001000 9 35)) = true := g_17.2.2.2.2.2.2.2.1
lemma c_212_9e_11e : ckA 9 129 2 5 9 0 11 0 31 0x1631162115315321462045317535653116206320163063214621053005200630652176250522062065207520063185200621053105234520153015205320 (.L 51 0xc2c000f3000113000103000162c30155800143c301550000244300200000140300100001a54000300001a28000328000a24000724300710000810000610000510001e20301e4c001d18301374001a54001c14301c6c001b64001a2800032800195c00185c001558001550001348000e48001130001030000f30000e34000c2c000a240008100007100006100005100003000002000001000 11 12) = true := g_17.2.2.2.2.2.2.2.2.1
lemma c_212_9l_11l : ckA 9 129 2 5 9 1 11 1 36 0x862985218539752116214621063065216321163105220520463075306530763063201630852086300621862005314521153153214620452075208530652076205320152005230631 (.X 32 0x94c001c78002364002264002164001c80001f6c001e6c001974001c30001b6800196000155c00135c001558001550001348001104001004000f04000e04000320000134000c28000b280009140008140007140001180005100003080001000 18 19 7 (.L 27 0xf04000100000134001104001f3c301f6c001a00301b68000b34300b28000744200714001e6c000c28000814001c78001c30000320001c800003080022803022640018082019600019740012743013480 1 15) (.L 17 0x1104000e0400011800100400074420071400043820051000161820155800144020155000091400155c00094c00135c0013480 1 17)) = true := g_17.2.2.2.2.2.2.2.2.2.1
lemma c_212_8e_10e : ckA 9 129 2 5 8 0 10 0 34 0x1631052006300631462145210620852065217521163016207520762453211531152005301530452053200621652063204620453005230531653075346321162105228521 (.L 65 0x768000778000730000718001568200b54002178300384000230300308001218301348000b38000374001c4c000e34001d64001c64001134001960002044202004000060300100001f0400016c00177c30172800166c300a58000a24000b24000374000384002004001f04000778001d64001c64001c4c00016c000768001960000140000b54001728000a58000b38000838000b50001550001348001134000f40300f34000834000e34000730000b24000a240008140007180005100003080001000 26 7) = true := g_17.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_8l_10l : ckA 9 129 2 5 8 1 10 1 36 0x753116316531463185318521862146307630653005300630752116307621162063216521462163204620452015301520532006206520752005220520853886308520862806310523 (.X 32 0x218c001c4000224c002180001380001f1c001e1c001d1c001c68001b68000764000760000e2400125c00105800125400105000134400124400103c00093c000e2c000d2c000c2c0007280009200007180005000004000003000002000001000 8 9 21 (.L 27 0x760001f1c001e1c001d1c00166030105800237c20218c00177820125c001574201254001c40002180001244001c68001380001344001b6800224c00046c30040000018820010000030000080c2009200 24 7) (.L 17 0x764000718000760000728000d64300d2c000c18300c2c001660301058001428301050000e2c00103c000e2400093c0009200 25 7)) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1e_5l : ckA 9 129 2 5 1 0 5 1 34 0x7621462046307630753065304520453075214631653175318530063185208630062505236520752063211631532015308521053085310630862105226521462963201630 (.X 37 0x810000710000610000910000510001b3c000f8000185c002114200384002004001f04001a70001f70001e70001d70001b2c001a2c001924200364001834001758001540001440001340001240001140000f38000d30000b280009100008100007100006100005100003080001000 0 1 7 (.L 24 0x1340001540001440000e4c200f38001d54201d70000c50300d30001b3c001a70001834001b2c001a2c00185c000b280017580008282008100007583007100006100000183001000 16 19) (.L 14 0x1340001240001540000e4c200f38001e48201e70001d54201d70000f80001f70002004001f040001000 16 19)) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1l_5e : ckA 9 129 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_5e_9l : ckA 9 129 2 5 5 0 9 1 34 0x531152015311530852005238530463075300621162106311631462563215320653045307521632016300630052086298521052205307520462045206520532165214521 (.X 34 0x1c74001c6c002170001c60001c58000e14000e6800128000121000027c001278001c74001c6c001a4400194400176030174c00155830154c00144c00124000114000013c000e34000c20000b20000a2000092000081c00060c00050c00040c0002000001000 3 6 22 (.L 14 0xc20000b2000081c000d30300e3400202c301280001e1c301278000e1400121000050c00040c00060c0 8 12) (.L 24 0x920000c2000081c000f2420013c000d30300e34001e1c301278000100000e68001240000200001a4400114000027c00194400217c202170001b64301c6c001c7400067420060c0 8 9)) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_5l_9e : ckA 9 129 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_220_1e_0e : ckA 8 17 2 6 1 0 0 0 36 0x563046205721562157307630073106311620572047305731173006200730762106307631163047311731472173210623072576205620632046304621163163210622072473204720 (.X 30 0x1e8c002220002150002050001e7c001e30001d30001c3000086c001a28000c2800190400184800015c00160c00150c00140c00130c00120c000844001034000f34000e34000c2c000a2400081c0006100005100003080001000 13 15 6 (.X 6 0x1e30001c30000c28001d30000f74300f340 10 12 14 (.L 21 0x130c00150c00140c00114c30084400175430015c00205000081c00190400068020061000231c301e8c001f64301e7c000510001e30001c14201c30000c280 3 19) (.L 16 0x150c00160c00130c00175430015c001b5830086c00114c300844000100002220001a00301a28000988300a24000c280 3 21)) (.L 9 0x120c00140c001848002150001060201034000e84200e34000f340 3 18)) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_220_1l_0l : ckA 8 17 2 6 1 1 0 1 27 0x73157317631762147311731572147211729732107300622063057305630763006237620473017305720472017287320463016306320 (.L 48 0x200000c08300c2c000100000a2c000e04200f38000a68000f4000156830154400074030070c00164400080c001958301960000f40000f38000d20300d2c000c2c000a68001548000f60001960000f5c00145c001644001544001350201344001244000f40000f38000710000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 0 2) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_18 :
    ckA 8 17 2 6 1 0 3 0 28 0x635062017204720072507200730073106307631573106235620162016306320462076205720062257217621732017304731472117317321 (.X 23 0x106c00086800084800056400056000105c00085800085400105000084c001244001028000f28000e30000d30000c2c000a240008180007180005100003000002000001000 0 1 7 (.L 22 0x86800084c000858000854000e68300e30000d4c300d30001958300564000454300510000c2c000560000f2c300f28000960300a240010280010500001503001000 26 8) (.L 9 0x84800081800124400071800034420030000021c2002000001000 18 8)) = true ∧
    ckA 8 17 2 6 1 1 3 1 21 0x572007300622763176215721472117297321762057300623763017304720473073205631463116396321 (.L 29 0xb2400092000142c000a2000065020061000052820051000071000131c20134800142c00114800134800104800110c00103c000e3c200e30000d30000b24000a2000092000071000061000051000020c2002000001000 9 11) = true ∧
    ckA 8 17 2 6 0 0 2 0 31 0x5721573017215621163146216321073076210620173176300631072173214721562016204620632076205720472047301730732006340622072406230731 (.X 25 0x1678001374001c4000166c001a6000196000170c00160c00150c00105000130400120400110400103c000e28000128000d2c000c2c000a240008140007140006140003100003080001000 5 6 7 (.L 9 0x128001304000a240013740008242008140007742007140006140 10 1) (.L 26 0x1104000100001204000128001c44301c40001400301050001a48301a60000e2800103c001960000c38200c2c001e3c301678001b6430166c000d2c00160c00153420150c00170c00065c3006140 1 17)) = true ∧
    ckA 8 17 2 6 0 1 2 1 21 0x472107314731732117310623762057204720172873207630563046306320163857217621062257317631 (.L 28 0x20c00020000040c000100001410201444001204201148001140001444001340200f4c000f24001148001140000f38000d38000c34200c28000b2800092000072020071800061400020c00040c0002000001000 3 2) = true ∧
    ckA 8 17 2 6 5 0 4 0 31 0x5630063076300631762056200620062256217621072017200730173047247320062307311731072117214725732116314621632116204630462016306320 (.X 31 0x1760001754001e70001d5c00145c001a38001c38000e6c001a64001760000e3400174800175400165400135030133c00114830113c00103c000e2c000c34300c20000a2c300a200009200007140006140004000003000002000001000 0 1 6 (.L 9 0x1c38001a38001e70001a640003782003000002642002000001000 14 28) (.L 17 0x1a38000e6c001a6400076c300714000264200200000614000400001618301654001810201760001754001d5c0001743001000 14 26)) = true ∧
    ckA 8 17 2 6 5 1 4 1 23 0x47315731573007314730732017304630062306307631073006227621572973211731762057287630563063201630 (.L 35 0x13c00010000023c300308000d00200d28000338000b2800133800102c30114000064c30071800124400030800161c001558300c5400144830140c00033800133800124400114000013c000e14000d28000c28000b280009280009200007180005100003080001000 15 1) = true ∧
    ckA 8 17 2 6 5 0 7 0 27 0x63007200620162006220730163006311631463563210731173107211721173047206320462073214725732017205720062356207620 (.L 43 0x1654001664001660001a58000b54300b14000464300510001760301724001468300950000a14000920000328300300000120300100000200001a58000f0800130800166400023400166000172400165400095000124c301240001140000e3c300e1c000c34300c1c000b14000a140009200007180005100003000002000001000 21 22) = true ∧
    ckA 8 17 2 6 5 1 7 1 15 0x572047205730473073201730073076207630062376215729062256397631 (.L 17 0x714000614000e1c000c18000d38200d28000b30200b28000a2400082420022000021000071400061400040c0002000001000 5 7) = true ∧
    ckA 8 17 2 6 4 0 6 0 30 0x562076200731062056210721062246216321163117214721173173210730173007201720063016304634162046206320732047240623063176215721 (.L 51 0x308001408301550000360001b0c001c0c00155800136030134000116c301140001d70001958301904001240000774200718001704001904000048300100000818001d70001c0c001b0c001a20201a5c00173400170400190400173c00036000172c00155800155000091c001340001240001140000e3c300538000c34300530000a2c300a180009180008180007180005100003080001000 2 3) = true ∧
    ckA 8 17 2 6 4 1 6 1 15 0x472147317321173107310623563876300622762157217631573176205728 (.L 19 0x61400051000060c000308000e10200e30000614000d08200c34000c2c000a2c20092800090400091c00081c00060c0005100003080001000 5 6) = true ∧
    ckA 8 17 2 6 1 0 5 1 27 0x173157300725572076305630573176317321473106300730062247204730762056204620463063201630762157297320173006230731 (.X 29 0x160400012c000100001a00301a48001244001a4800160400166400016000172c00012c00165400144430144c000e4c001244000e40000e3c000e14000d0c000c0c000b2800091c0007200007180005100003080001000 2 3 6 (.L 14 0x12c001604000b2800165400092820091c000854200720000718001018200e40000e3c00023c3003080 11 1) (.L 9 0x12c00160400172c001664000d5c200d0c000c64200c0c0003080 11 1)) = true ∧
    ckA 8 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 17 2 6 1 0 0 0 41 0x6205731073017310724472186210630732147315620562106227631863156305730762157214630163046204730472006310731072586208630462116316321732017307620572063201620763006238730 (.X 36 0x287000276c001c98001c88002094001c9000208c00225c001c8400207c001e18000634001774001c68001b68001908001808001758000230001510001410001310001220001120001004000f04000e04000d04000c04000b24000a2400081c00061400040c0002000001000 7 8 7 (.X 7 0x2870001c88001c84001c68001c9800079830081c0 9 10 7 (.X 3 0x1004000a40300a240 1 14 15 (.L 12 0x1c840028700014843014100003a030040c001310001e4c301e18000634000d04000e040 33 28) (.L 14 0x1c88001c6800225c001b6800175800276c00235820208c001f9c20207c002094000f94200f04000e040 34 28)) (.L 27 0xc04000d04000f0400023000063400253c302094001908001e1800207c00156420151000137820131000277c30276c001410001b68002150201c84001c68001c8800225c001774000b74200b24000a240 1 12)) (.L 13 0xc04000100000d0400023000020000063400180800061400126020122000111420112000081c0 1 12)) = true ∧
    ckA 9 17 2 6 1 1 0 1 34 0x4630863086205730762163201630563057317631872076208621863107300630872106227630873047315721472117317321172906230731173057204720473017287320 (.X 44 0x1440001340001240001140001d4400154000073800071800201c002170001574000c7400203c00077c00167c000f78001d44001c6c000f6800146000196000075c00165c001610001540001440001340001240001140000738000f38000d24000a24000b30200b24000a200009200005040007180005000003102003000002000001000 0 5 7 (.L 8 0x201c00073800203c000f38000f780002782002000005000 7 32) (.L 19 0x71800201c000a18300a2400203c000d24000f68001934301960002168202170001460001c6c00144000126c20124000134000054c3005000 6 7)) = true ∧
    ckA 9 17 2 6 1 0 3 0 36 0x62017318721472186310730072086215730763157310622063007310635762157214730472017301720732007255620572086207620763006238730732147314620163016206320 (.X 32 0x216000188c00058800215000058000187c001a7c00187800187400187000147000086c001a6400185c00161c00151c00144c000728001238001138001038000f38000734000c24000b24000a240008180007180005100003000002000001000 9 10 24 (.L 19 0x185c00188c00187800187400025c30020000018c300100001078301038000f74300f38000300001138000c0c300c24000b44300b24000a240 23 24) (.L 25 0x216000187000187c001878002150001470001a7c00107830103800144c001a6400123800204c200580000464200510001b4830086c00058800081800168820161c000718000728000a240 24 33)) = true ∧
    ckA 9 17 2 6 1 1 3 1 28 0x8631763187218621762157214721172973215631463116396321062207300623873057308630763087205720862076204730173047207320 (.L 47 0xc2c000c24000c1c000c14000b20000920000710000510000a20000610000328200300000118200100000200000d08200e34000e6000185c000e6c000e64000e60001b6800126800195c00165c00185c00155820154c00144c00114820113c00103c000c2c000e34000c24000c1c000c14000b20000a200009200007100006100005100003000002000001000 11 12) = true ∧
    ckA 9 17 2 6 0 0 2 0 36 0x73106310721572186215621762117314721172173211631462163210730063407240623062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x128c00128800128400117c002074001f74001e74001c64001b64001a6400185800175800123c00115400123400115000122c00114c001224001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 6 (.L 15 0x123c00123400122c001224000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 18) (.L 28 0x128c001284001288001224001c8c301c64001a84301a6400188830185800091c001b6400175800081c00206c302074001e5c301e74000220200200001f7400010000117c00100420114000115400055430050c0 35 18)) = true ∧
    ckA 9 17 2 6 0 1 2 1 32 0x7315731863176318721572186217621473117314721732106220730062387305730863076308720862076204730173057204720172873205630463016386320 (.L 59 0x137400136c001364001348001d70001b60001960000848300810001e70001a60000910001778201750001568201550000f24300f34001650001034001f5820117c00114000112c000b2800117c00137400136c001364001e70001d70001b60001a60001960001750001650001550001140001348001138000f0c00113000081400112c001034000f34000e34000334000c28000728000b2800091000081000061c20061000051000020c2002000001000 29 19) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_220_1e_3e : ckA 8 17 2 6 1 0 3 0 28 0x635062017204720072507200730073106307631573106235620162016306320462076205720062257217621732017304731472117317321 (.X 23 0x106c00086800084800056400056000105c00085800085400105000084c001244001028000f28000e30000d30000c2c000a240008180007180005100003000002000001000 0 1 7 (.L 22 0x86800084c000858000854000e68300e30000d4c300d30001958300564000454300510000c2c000560000f2c300f28000960300a240010280010500001503001000 26 8) (.L 9 0x84800081800124400071800034420030000021c2002000001000 18 8)) = true := g_18.1
lemma c_220_1l_3l : ckA 8 17 2 6 1 1 3 1 21 0x572007300622763176215721472117297321762057300623763017304720473073205631463116396321 (.L 29 0xb2400092000142c000a2000065020061000052820051000071000131c20134800142c00114800134800104800110c00103c000e3c200e30000d30000b24000a2000092000071000061000051000020c2002000001000 9 11) = true := g_18.2.1
lemma c_220_0e_2e : ckA 8 17 2 6 0 0 2 0 31 0x5721573017215621163146216321073076210620173176300631072173214721562016204620632076205720472047301730732006340622072406230731 (.X 25 0x1678001374001c4000166c001a6000196000170c00160c00150c00105000130400120400110400103c000e28000128000d2c000c2c000a240008140007140006140003100003080001000 5 6 7 (.L 9 0x128001304000a240013740008242008140007742007140006140 10 1) (.L 26 0x1104000100001204000128001c44301c40001400301050001a48301a60000e2800103c001960000c38200c2c001e3c301678001b6430166c000d2c00160c00153420150c00170c00065c3006140 1 17)) = true := g_18.2.2.1
lemma c_220_0l_2l : ckA 8 17 2 6 0 1 2 1 21 0x472107314731732117310623762057204720172873207630563046306320163857217621062257317631 (.L 28 0x20c00020000040c000100001410201444001204201148001140001444001340200f4c000f24001148001140000f38000d38000c34200c28000b2800092000072020071800061400020c00040c0002000001000 3 2) = true := g_18.2.2.2.1
lemma c_220_5e_4e : ckA 8 17 2 6 5 0 4 0 31 0x5630063076300631762056200620062256217621072017200730173047247320062307311731072117214725732116314621632116204630462016306320 (.X 31 0x1760001754001e70001d5c00145c001a38001c38000e6c001a64001760000e3400174800175400165400135030133c00114830113c00103c000e2c000c34300c20000a2c300a200009200007140006140004000003000002000001000 0 1 6 (.L 9 0x1c38001a38001e70001a640003782003000002642002000001000 14 28) (.L 17 0x1a38000e6c001a6400076c300714000264200200000614000400001618301654001810201760001754001d5c0001743001000 14 26)) = true := g_18.2.2.2.2.1
lemma c_220_5l_4l : ckA 8 17 2 6 5 1 4 1 23 0x47315731573007314730732017304630062306307631073006227621572973211731762057287630563063201630 (.L 35 0x13c00010000023c300308000d00200d28000338000b2800133800102c30114000064c30071800124400030800161c001558300c5400144830140c00033800133800124400114000013c000e14000d28000c28000b280009280009200007180005100003080001000 15 1) = true := g_18.2.2.2.2.2.1
lemma c_220_5e_7e : ckA 8 17 2 6 5 0 7 0 27 0x63007200620162006220730163006311631463563210731173107211721173047206320462073214725732017205720062356207620 (.L 43 0x1654001664001660001a58000b54300b14000464300510001760301724001468300950000a14000920000328300300000120300100000200001a58000f0800130800166400023400166000172400165400095000124c301240001140000e3c300e1c000c34300c1c000b14000a140009200007180005100003000002000001000 21 22) = true := g_18.2.2.2.2.2.2.1
lemma c_220_5l_7l : ckA 8 17 2 6 5 1 7 1 15 0x572047205730473073201730073076207630062376215729062256397631 (.L 17 0x714000614000e1c000c18000d38200d28000b30200b28000a2400082420022000021000071400061400040c0002000001000 5 7) = true := g_18.2.2.2.2.2.2.2.1
lemma c_220_4e_6e : ckA 8 17 2 6 4 0 6 0 30 0x562076200731062056210721062246216321163117214721173173210730173007201720063016304634162046206320732047240623063176215721 (.L 51 0x308001408301550000360001b0c001c0c00155800136030134000116c301140001d70001958301904001240000774200718001704001904000048300100000818001d70001c0c001b0c001a20201a5c00173400170400190400173c00036000172c00155800155000091c001340001240001140000e3c300538000c34300530000a2c300a180009180008180007180005100003080001000 2 3) = true := g_18.2.2.2.2.2.2.2.2.1
lemma c_220_4l_6l : ckA 8 17 2 6 4 1 6 1 15 0x472147317321173107310623563876300622762157217631573176205728 (.L 19 0x61400051000060c000308000e10200e30000614000d08200c34000c2c000a2c20092800090400091c00081c00060c0005100003080001000 5 6) = true := g_18.2.2.2.2.2.2.2.2.2.1
lemma c_220_1e_5l : ckA 8 17 2 6 1 0 5 1 27 0x173157300725572076305630573176317321473106300730062247204730762056204620463063201630762157297320173006230731 (.X 29 0x160400012c000100001a00301a48001244001a4800160400166400016000172c00012c00165400144430144c000e4c001244000e40000e3c000e14000d0c000c0c000b2800091c0007200007180005100003080001000 2 3 6 (.L 14 0x12c001604000b2800165400092820091c000854200720000718001018200e40000e3c00023c3003080 11 1) (.L 9 0x12c00160400172c001664000d5c200d0c000c64200c0c0003080 11 1)) = true := g_18.2.2.2.2.2.2.2.2.2.2.1
lemma c_220_1l_5e : ckA 8 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1e_0e : ckA 9 17 2 6 1 0 0 0 41 0x6205731073017310724472186210630732147315620562106227631863156305730762157214630163046204730472006310731072586208630462116316321732017307620572063201620763006238730 (.X 36 0x287000276c001c98001c88002094001c9000208c00225c001c8400207c001e18000634001774001c68001b68001908001808001758000230001510001410001310001220001120001004000f04000e04000d04000c04000b24000a2400081c00061400040c0002000001000 7 8 7 (.X 7 0x2870001c88001c84001c68001c9800079830081c0 9 10 7 (.X 3 0x1004000a40300a240 1 14 15 (.L 12 0x1c840028700014843014100003a030040c001310001e4c301e18000634000d04000e040 33 28) (.L 14 0x1c88001c6800225c001b6800175800276c00235820208c001f9c20207c002094000f94200f04000e040 34 28)) (.L 27 0xc04000d04000f0400023000063400253c302094001908001e1800207c00156420151000137820131000277c30276c001410001b68002150201c84001c68001c8800225c001774000b74200b24000a240 1 12)) (.L 13 0xc04000100000d0400023000020000063400180800061400126020122000111420112000081c0 1 12)) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1l_0l : ckA 9 17 2 6 1 1 0 1 34 0x4630863086205730762163201630563057317631872076208621863107300630872106227630873047315721472117317321172906230731173057204720473017287320 (.X 44 0x1440001340001240001140001d4400154000073800071800201c002170001574000c7400203c00077c00167c000f78001d44001c6c000f6800146000196000075c00165c001610001540001440001340001240001140000738000f38000d24000a24000b30200b24000a200009200005040007180005000003102003000002000001000 0 5 7 (.L 8 0x201c00073800203c000f38000f780002782002000005000 7 32) (.L 19 0x71800201c000a18300a2400203c000d24000f68001934301960002168202170001460001c6c00144000126c20124000134000054c3005000 6 7)) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1e_3e : ckA 9 17 2 6 1 0 3 0 36 0x62017318721472186310730072086215730763157310622063007310635762157214730472017301720732007255620572086207620763006238730732147314620163016206320 (.X 32 0x216000188c00058800215000058000187c001a7c00187800187400187000147000086c001a6400185c00161c00151c00144c000728001238001138001038000f38000734000c24000b24000a240008180007180005100003000002000001000 9 10 24 (.L 19 0x185c00188c00187800187400025c30020000018c300100001078301038000f74300f38000300001138000c0c300c24000b44300b24000a240 23 24) (.L 25 0x216000187000187c001878002150001470001a7c00107830103800144c001a6400123800204c200580000464200510001b4830086c00058800081800168820161c000718000728000a240 24 33)) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1l_3l : ckA 9 17 2 6 1 1 3 1 28 0x8631763187218621762157214721172973215631463116396321062207300623873057308630763087205720862076204730173047207320 (.L 47 0xc2c000c24000c1c000c14000b20000920000710000510000a20000610000328200300000118200100000200000d08200e34000e6000185c000e6c000e64000e60001b6800126800195c00165c00185c00155820154c00144c00114820113c00103c000c2c000e34000c24000c1c000c14000b20000a200009200007100006100005100003000002000001000 11 12) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_0e_2e : ckA 9 17 2 6 0 0 2 0 36 0x73106310721572186215621762117314721172173211631462163210730063407240623062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x128c00128800128400117c002074001f74001e74001c64001b64001a6400185800175800123c00115400123400115000122c00114c001224001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 6 (.L 15 0x123c00123400122c001224000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 18) (.L 28 0x128c001284001288001224001c8c301c64001a84301a6400188830185800091c001b6400175800081c00206c302074001e5c301e74000220200200001f7400010000117c00100420114000115400055430050c0 35 18)) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_0l_2l : ckA 9 17 2 6 0 1 2 1 32 0x7315731863176318721572186217621473117314721732106220730062387305730863076308720862076204730173057204720172873205630463016386320 (.L 59 0x137400136c001364001348001d70001b60001960000848300810001e70001a60000910001778201750001568201550000f24300f34001650001034001f5820117c00114000112c000b2800117c00137400136c001364001e70001d70001b60001a60001960001750001650001550001140001348001138000f0c00113000081400112c001034000f34000e34000334000c28000728000b2800091000081000061c20061000051000020c2002000001000 29 19) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_19 :
    ckA 9 17 2 6 5 0 4 0 34 0x1720173006318630563076305620732047240623762086200731173107211721472573214630462016200630072007300620062216314621632186215621762163201630 (.X 38 0x920001858000420000c20000b20000a2000212c301a84001e60002028301a8000187c001e70001d70001b5c001a6400185400184c00185800175800145430144000124c301240001140000f04000e04000d04000420000c20000b20000a200009200007140006140004080003080001000 0 1 6 (.L 19 0x187c00185800077c300714001758000614001b5c000318300308000e6c200e04000408000d04000420000934200920000c200000303001000 31 24) (.L 11 0x1e60001858001e70001758001d70001b5c000f74200f04000e6c200e040001000 24 30)) = true ∧
    ckA 9 17 2 6 5 1 4 1 30 0x73187208620073047304630563086300622063087218621572976217620572857300623763087304731173173216320163057318631763173201730 (.X 33 0xc7400150c000c58001550000c28001c30000c74001c3c000c6c000f6c001a5400135400150c000c5800154800190400181800172c00162c001550001340001240001140000f38000b34000c28000b2800091c00081c0006140004080003080001000 0 1 6 (.L 19 0xc74000c5800087430081c00162c00091c00172c00042430040800185c20181800030800061400150c001414201550001a540000683001000 29 12) (.L 8 0xc58000c2800162c000b28000b340019342019040001000 22 12)) = true ∧
    ckA 9 17 2 6 5 0 7 0 28 0x1630073007200620172017304620632016207320472006220630063116314635632106230721172107311731472573218620572076205620 (.L 44 0x106400106800103c00106000176430125c001668301258001b3c30146c00136030144c00124400145400024430020400005430010000030400146c00106800106400106000125c00125800145400144c001244000328000e28000a1c00103c000d38300d2c000c2c000a2400082430081000061c3006100005100003040002040001000 25 16) = true ∧
    ckA 9 17 2 6 5 1 7 1 22 0x730472086208631872017300622732047307631563987218621572976215730863076205720062376308730 (.L 38 0x130800024400021400020000131000044400050400010000040c00060400140c201438000d18200e34000e40001310001540200f54001438000f28001308000f48000c48000444000244000e40000f24000214000e34000c2c000a1c00091c00081c00060400050400040c0002000001000 2 19) = true ∧
    ckA 9 17 2 6 4 0 6 0 32 0x17300730562076200720172006207320472406224621163163210630163016204620463463201721472117317321862007210731063106238621572156217621 (.L 56 0x710000610000510000810000c1c300c24000a18300a2400141430144c000870000b2400154c001d7000022c300200000154300100000f74200f34000300001034000358001940201664001e58001f7830187c001e58001b58000358000870001d70001a6c301868000f3800166400185c00164800154c00144c001148301134001034000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 4 7) = true ∧
    ckA 9 17 2 6 4 1 6 1 27 0x73187308630573147307320173006238721073087208620572876205721763057305638173147314721732176218621763106228631 (.L 48 0x110400010000120400010c00144430155000020000121000040c001558001708000430000a58300b2800075c20071400063020061400192c00081400194c001a20201a4c00136000192c00182c00170800134000155800155000133c000b28001210001204001104001034000f34000e34000430000b24000a2400081400071400061400040c00010c0002000001000 1 17) = true ∧
    ckA 9 17 2 6 9 0 8 0 38 0x57215621173007200630073176218725862156204720572016316321462173201720063186207620872416201630463046206320062086305630763017214721173173210622073006230721 (.X 52 0x1304000a0400015000010000018000070030071000058030051000210c00032c00037400061000220c001588301654000308001348002518301f94000a04001f9000230830168c00220c00210c00166c000180001f78001f74001e74001270001a6c30126800186400185c001654000150001344001244001030000f30000e30000d3000032c000a200009200007100006100005100003080001000 12 13 12 (.L 21 0x210c000374000f84300f30001f74000e30001f9000093830092000179020185c000a20001864000a04001464200150001304001348001270000d70200d300 3 33) (.L 7 0x32c00210c00102c301030000f84300f30000d300 11 3)) = true ∧
    ckA 9 17 2 6 9 1 8 1 41 0x47204721073187288630573087307630573156314731862056207620572006230631163046207321173156216320162046214631163163210620872906300730862147307621572173201730763106228631 (.X 36 0x281000159c002664002464002564001d64002264002484002384002284002008001f08001578001d6c001c6c001b68001960001748001648001550001318000818001244001034000f34000e34000c04000b04000a0400090400080400041c00061400040c0002000001000 0 2 25 (.L 30 0xa04000c0400090400172830174800113030124400032430040c001648002810001c58301c6c001aa0301b68001d6c001d64002664001960001498301550000e60300e34001578000f34002078302008001f3c301f080002000 1 10) (.X 2 0x1000002000 3 4 6 (.L 25 0x1d64001960002664001d6c000e60300e34001498301550001c6c00103400159c00167020164800134030131800059c300614001244000818000c44200c0400080400090400032430040c0 25 29) (.L 13 0x1d64002464002264001d6c002484002284001b6800238400286820281000078c20041c00040c0 25 29))) = true ∧
    ckA 9 17 2 6 9 0 11 0 34 0x721073117314720472157217321172146315631162056208620572076206321163176318635173046206320163073201720062306317621872507300720063006200622 (.L 55 0x100000200000400000300001704301730000b08300c2c000e10300a3800090c300a24000c34001e2800163430164c00147830144c00154c00085400081c002120001a84301b6800111c301244002020002120001f80301f6c001d6c001e28000854001948001c74300670001b6800186430184000173000164c00154c00144c00124400103c000a38000c34000c2c000a2400081c0006140004000003000002000001000 0 1) = true ∧
    ckA 9 17 2 6 9 1 11 1 36 0x73186390631872907215721862156217621173147211721732116314621632107300623062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x128c00118800128400118000127c001174001e6c001d6c001c6c001a5c00195c00185c00165000155000123c00114c00123400122c001224001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 15 0x123c00123400122c001224000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 18) (.L 28 0x128c00127c001284001224001a8c301a5c00187c30185c00168430165000091c00195c00155000081c001e64301e6c001c54301c6c000220200200001d6c00010000117400100420114000114c00054c30050c0 35 18)) = true ∧
    ckA 9 17 2 6 8 0 10 0 37 0x731163006314721172173211731173007208621073016310623072106305721162017205720562086208724762063204620463056300622062076215621763086347320472063214621 (.L 67 0x185c00189000188800184000205c30207c001e90301f7800198830190400103800217c000100001138001584300754000600300718000c44200d3000076c000d50001b24000850200920001a24001c24001d6830037400137030034c000958000308001890002358300d8c00188800217c00207c001f7800076c000374001c24001b24001a2400190400185c00095800075400103c000d50000d2c00034c001208301238001138001038000f38000d30000b30000a2c300a140009200007180005100003080001000 23 24) = true ∧
    ckA 9 17 2 6 8 1 10 1 36 0x62017310730072057218621872176215730763006220630073187308638872847210623173047201720863157317631562057208620762073204730732147314620163016206320 (.X 32 0x198c002214001978001984001938001974001980001f70001e70001d70001b6800166800196000174800164800154800144800054c00122400111c00101c000f1c000e30000d30000b20000a200009200007180005100003000002000001000 8 9 25 (.L 19 0x196000198c00198400198000026030020000018c30010000118430111c000f80300f1c00030000101c000b0c300b20000a40300a200009200 24 25) (.L 25 0x1978001974001938001984001e70001d70000e3000118430111c001f70000d3000071800137c20054c000434200510001b18301b680022140016680017882017480016480012240009200 30 25)) = true ∧
    ckA 9 17 2 6 1 0 5 1 33 0x573176311731873007255630462046304730732147318631063047200731632016308620573076300623863056207320173076205720062207308721862157297621 (.X 32 0x141400051000207c00157c001d34001778001d30001c30000d6c00116800116400096000175800151400031400141400094c000c4800114000073c000c3c000d38000508000d2c000c2c0007280009200007180005100003000002000001000 8 9 6 (.L 24 0xc48000c3c000c2c001e4830177800073c000d2c001758000728000d6c00205830207c001a2820116800196c20116400157c0011400015140014402014140005100008103009200 18 12) (.L 13 0x1d30000c2c000c3c001d34000d2c00073c000d3800071800183820096000131820094c0009200 12 29)) = true ∧
    ckA 9 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 17 2 6 5 0 9 1 36 0x62047304621173006301731072117216321163106317320472086308729862176215621563006220730163046301620462063207630573073214725862056205720762006230731 (.X 36 0x50400016400015800010000108c002260001b8400050400017400188000105000107c001e00301e1c001c74301c1c001b6800016400185c00095800015800105400144c00134800094400103c000e28000d28000c28000b280009200007180005080004080003080001000 2 5 24 (.L 16 0x107c00108c00103c000e7c300e28000c8c300c2800203c301880000b2800185c00042c30040800035c3003080005080 31 16) (.L 24 0x105000107c00103c00144c000e7c300e2800203c301880001348000d28002260002148201b84001134300944000888300920001b680009580019682001640001580005040005080 20 16)) = true ∧
    ckA 9 17 2 6 5 1 9 0 3 0x872557297621 (.L 2 0x2000001000 0 2) = true ∧
    ckA 10 273 2 6 1 0 0 0 46 0x724073096318631462046301630162063200620763157315621173096218630563087305721762186219630063196209730072507310623763057301631462163210622063047201731473147217321862057205620762073204730 (.X 36 0xcb4000cb0000cac0023a8002994002894002794002694000c90002388001a84002004000c7c001e44001d44001c44001a6c001a64001848001748001648001548001448001348001140000f34000e34000c2c0001280009180008180007180005080004080003080001000 2 5 25 (.L 16 0xcb0000c2c000c900020b030200400272c3027940026903026940001280029940004283004080003a43003080005080 44 12) (.X 7 0x18480017480015480013480016480005582005080 6 9 7 (.L 27 0xc2c000cb0000c7c00272c3027940020b030200400197c201a64002894000100001a84001da0301d44001000301140000e84200e34001e44000f3400187830184800173c20174800134800094c3009180 11 12) (.L 25 0x1848001548001e60201e44001c54201c44001140000040200100002004002c80200cb0000cac000c7c002aac2023a800197c201a64002388001a6c00088820081800076c2007180009180 18 24))) = true ∧
    ckA 10 273 2 6 1 1 0 1 41 0x86311731172976315731472186219730073196305721963197219621463016306320073087209620862076200622063087305730563086307630732147317621872157204720473017301728732006239720 (.X 54 0x1d4800125c001244001b48001c4800226c202224000870200920000978002378200b8c000b2800210400200400017c000100000b9c0025a0000b98002798002590000b8c00222400210400200400017c000978001d48001c48001b48000154001a6000196000125c00160020135800040c00145420135000131c001244001030000f30000e30000d30000b2800092000061c2006080005080004080003080001000 2 4 7 (.L 10 0x210400017c001084201030000d7c200d30000f3000053c2005080004080 1 33) (.L 21 0x200400017c002780300b9c000d7c200d30000b28000e30002428302590001a38201a600025a0001960001da0301d4800116420124400125c00045c3004080 1 32)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_221_5e_4e : ckA 9 17 2 6 5 0 4 0 34 0x1720173006318630563076305620732047240623762086200731173107211721472573214630462016200630072007300620062216314621632186215621762163201630 (.X 38 0x920001858000420000c20000b20000a2000212c301a84001e60002028301a8000187c001e70001d70001b5c001a6400185400184c00185800175800145430144000124c301240001140000f04000e04000d04000420000c20000b20000a200009200007140006140004080003080001000 0 1 6 (.L 19 0x187c00185800077c300714001758000614001b5c000318300308000e6c200e04000408000d04000420000934200920000c200000303001000 31 24) (.L 11 0x1e60001858001e70001758001d70001b5c000f74200f04000e6c200e040001000 24 30)) = true := g_19.1
lemma c_221_5l_4l : ckA 9 17 2 6 5 1 4 1 30 0x73187208620073047304630563086300622063087218621572976217620572857300623763087304731173173216320163057318631763173201730 (.X 33 0xc7400150c000c58001550000c28001c30000c74001c3c000c6c000f6c001a5400135400150c000c5800154800190400181800172c00162c001550001340001240001140000f38000b34000c28000b2800091c00081c0006140004080003080001000 0 1 6 (.L 19 0xc74000c5800087430081c00162c00091c00172c00042430040800185c20181800030800061400150c001414201550001a540000683001000 29 12) (.L 8 0xc58000c2800162c000b28000b340019342019040001000 22 12)) = true := g_19.2.1
lemma c_221_5e_7e : ckA 9 17 2 6 5 0 7 0 28 0x1630073007200620172017304620632016207320472006220630063116314635632106230721172107311731472573218620572076205620 (.L 44 0x106400106800103c00106000176430125c001668301258001b3c30146c00136030144c00124400145400024430020400005430010000030400146c00106800106400106000125c00125800145400144c001244000328000e28000a1c00103c000d38300d2c000c2c000a2400082430081000061c3006100005100003040002040001000 25 16) = true := g_19.2.2.1
lemma c_221_5l_7l : ckA 9 17 2 6 5 1 7 1 22 0x730472086208631872017300622732047307631563987218621572976215730863076205720062376308730 (.L 38 0x130800024400021400020000131000044400050400010000040c00060400140c201438000d18200e34000e40001310001540200f54001438000f28001308000f48000c48000444000244000e40000f24000214000e34000c2c000a1c00091c00081c00060400050400040c0002000001000 2 19) = true := g_19.2.2.2.1
lemma c_221_4e_6e : ckA 9 17 2 6 4 0 6 0 32 0x17300730562076200720172006207320472406224621163163210630163016204620463463201721472117317321862007210731063106238621572156217621 (.L 56 0x710000610000510000810000c1c300c24000a18300a2400141430144c000870000b2400154c001d7000022c300200000154300100000f74200f34000300001034000358001940201664001e58001f7830187c001e58001b58000358000870001d70001a6c301868000f3800166400185c00164800154c00144c001148301134001034000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 4 7) = true := g_19.2.2.2.2.1
lemma c_221_4l_6l : ckA 9 17 2 6 4 1 6 1 27 0x73187308630573147307320173006238721073087208620572876205721763057305638173147314721732176218621763106228631 (.L 48 0x110400010000120400010c00144430155000020000121000040c001558001708000430000a58300b2800075c20071400063020061400192c00081400194c001a20201a4c00136000192c00182c00170800134000155800155000133c000b28001210001204001104001034000f34000e34000430000b24000a2400081400071400061400040c00010c0002000001000 1 17) = true := g_19.2.2.2.2.2.1
lemma c_221_9e_8e : ckA 9 17 2 6 9 0 8 0 38 0x57215621173007200630073176218725862156204720572016316321462173201720063186207620872416201630463046206320062086305630763017214721173173210622073006230721 (.X 52 0x1304000a0400015000010000018000070030071000058030051000210c00032c00037400061000220c001588301654000308001348002518301f94000a04001f9000230830168c00220c00210c00166c000180001f78001f74001e74001270001a6c30126800186400185c001654000150001344001244001030000f30000e30000d3000032c000a200009200007100006100005100003080001000 12 13 12 (.L 21 0x210c000374000f84300f30001f74000e30001f9000093830092000179020185c000a20001864000a04001464200150001304001348001270000d70200d300 3 33) (.L 7 0x32c00210c00102c301030000f84300f30000d300 11 3)) = true := g_19.2.2.2.2.2.2.1
lemma c_221_9l_8l : ckA 9 17 2 6 9 1 8 1 41 0x47204721073187288630573087307630573156314731862056207620572006230631163046207321173156216320162046214631163163210620872906300730862147307621572173201730763106228631 (.X 36 0x281000159c002664002464002564001d64002264002484002384002284002008001f08001578001d6c001c6c001b68001960001748001648001550001318000818001244001034000f34000e34000c04000b04000a0400090400080400041c00061400040c0002000001000 0 2 25 (.L 30 0xa04000c0400090400172830174800113030124400032430040c001648002810001c58301c6c001aa0301b68001d6c001d64002664001960001498301550000e60300e34001578000f34002078302008001f3c301f080002000 1 10) (.X 2 0x1000002000 3 4 6 (.L 25 0x1d64001960002664001d6c000e60300e34001498301550001c6c00103400159c00167020164800134030131800059c300614001244000818000c44200c0400080400090400032430040c0 25 29) (.L 13 0x1d64002464002264001d6c002484002284001b6800238400286820281000078c20041c00040c0 25 29))) = true := g_19.2.2.2.2.2.2.2.1
lemma c_221_9e_11e : ckA 9 17 2 6 9 0 11 0 34 0x721073117314720472157217321172146315631162056208620572076206321163176318635173046206320163073201720062306317621872507300720063006200622 (.L 55 0x100000200000400000300001704301730000b08300c2c000e10300a3800090c300a24000c34001e2800163430164c00147830144c00154c00085400081c002120001a84301b6800111c301244002020002120001f80301f6c001d6c001e28000854001948001c74300670001b6800186430184000173000164c00154c00144c00124400103c000a38000c34000c2c000a2400081c0006140004000003000002000001000 0 1) = true := g_19.2.2.2.2.2.2.2.2.1
lemma c_221_9l_11l : ckA 9 17 2 6 9 1 11 1 36 0x73186390631872907215721862156217621173147211721732116314621632107300623062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x128c00118800128400118000127c001174001e6c001d6c001c6c001a5c00195c00185c00165000155000123c00114c00123400122c001224001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 15 0x123c00123400122c001224000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 18) (.L 28 0x128c00127c001284001224001a8c301a5c00187c30185c00168430165000091c00195c00155000081c001e64301e6c001c54301c6c000220200200001d6c00010000117400100420114000114c00054c30050c0 35 18)) = true := g_19.2.2.2.2.2.2.2.2.2.1
lemma c_221_8e_10e : ckA 9 17 2 6 8 0 10 0 37 0x731163006314721172173211731173007208621073016310623072106305721162017205720562086208724762063204620463056300622062076215621763086347320472063214621 (.L 67 0x185c00189000188800184000205c30207c001e90301f7800198830190400103800217c000100001138001584300754000600300718000c44200d3000076c000d50001b24000850200920001a24001c24001d6830037400137030034c000958000308001890002358300d8c00188800217c00207c001f7800076c000374001c24001b24001a2400190400185c00095800075400103c000d50000d2c00034c001208301238001138001038000f38000d30000b30000a2c300a140009200007180005100003080001000 23 24) = true := g_19.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_8l_10l : ckA 9 17 2 6 8 1 10 1 36 0x62017310730072057218621872176215730763006220630073187308638872847210623173047201720863157317631562057208620762073204730732147314620163016206320 (.X 32 0x198c002214001978001984001938001974001980001f70001e70001d70001b6800166800196000174800164800154800144800054c00122400111c00101c000f1c000e30000d30000b20000a200009200007180005100003000002000001000 8 9 25 (.L 19 0x196000198c00198400198000026030020000018c30010000118430111c000f80300f1c00030000101c000b0c300b20000a40300a200009200 24 25) (.L 25 0x1978001974001938001984001e70001d70000e3000118430111c001f70000d3000071800137c20054c000434200510001b18301b680022140016680017882017480016480012240009200 30 25)) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1e_5l : ckA 9 17 2 6 1 0 5 1 33 0x573176311731873007255630462046304730732147318631063047200731632016308620573076300623863056207320173076205720062207308721862157297621 (.X 32 0x141400051000207c00157c001d34001778001d30001c30000d6c00116800116400096000175800151400031400141400094c000c4800114000073c000c3c000d38000508000d2c000c2c0007280009200007180005100003000002000001000 8 9 6 (.L 24 0xc48000c3c000c2c001e4830177800073c000d2c001758000728000d6c00205830207c001a2820116800196c20116400157c0011400015140014402014140005100008103009200 18 12) (.L 13 0x1d30000c2c000c3c001d34000d2c00073c000d3800071800183820096000131820094c0009200 12 29)) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1l_5e : ckA 9 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_5e_9l : ckA 9 17 2 6 5 0 9 1 36 0x62047304621173006301731072117216321163106317320472086308729862176215621563006220730163046301620462063207630573073214725862056205720762006230731 (.X 36 0x50400016400015800010000108c002260001b8400050400017400188000105000107c001e00301e1c001c74301c1c001b6800016400185c00095800015800105400144c00134800094400103c000e28000d28000c28000b280009200007180005080004080003080001000 2 5 24 (.L 16 0x107c00108c00103c000e7c300e28000c8c300c2800203c301880000b2800185c00042c30040800035c3003080005080 31 16) (.L 24 0x105000107c00103c00144c000e7c300e2800203c301880001348000d28002260002148201b84001134300944000888300920001b680009580019682001640001580005040005080 20 16)) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_5l_9e : ckA 9 17 2 6 5 1 9 0 3 0x872557297621 (.L 2 0x2000001000 0 2) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_1e_0e : ckA 10 273 2 6 1 0 0 0 46 0x724073096318631462046301630162063200620763157315621173096218630563087305721762186219630063196209730072507310623763057301631462163210622063047201731473147217321862057205620762073204730 (.X 36 0xcb4000cb0000cac0023a8002994002894002794002694000c90002388001a84002004000c7c001e44001d44001c44001a6c001a64001848001748001648001548001448001348001140000f34000e34000c2c0001280009180008180007180005080004080003080001000 2 5 25 (.L 16 0xcb0000c2c000c900020b030200400272c3027940026903026940001280029940004283004080003a43003080005080 44 12) (.X 7 0x18480017480015480013480016480005582005080 6 9 7 (.L 27 0xc2c000cb0000c7c00272c3027940020b030200400197c201a64002894000100001a84001da0301d44001000301140000e84200e34001e44000f3400187830184800173c20174800134800094c3009180 11 12) (.L 25 0x1848001548001e60201e44001c54201c44001140000040200100002004002c80200cb0000cac000c7c002aac2023a800197c201a64002388001a6c00088820081800076c2007180009180 18 24))) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_1l_0l : ckA 10 273 2 6 1 1 0 1 41 0x86311731172976315731472186219730073196305721963197219621463016306320073087209620862076200622063087305730563086307630732147317621872157204720473017301728732006239720 (.X 54 0x1d4800125c001244001b48001c4800226c202224000870200920000978002378200b8c000b2800210400200400017c000100000b9c0025a0000b98002798002590000b8c00222400210400200400017c000978001d48001c48001b48000154001a6000196000125c00160020135800040c00145420135000131c001244001030000f30000e30000d30000b2800092000061c2006080005080004080003080001000 2 4 7 (.L 10 0x210400017c001084201030000d7c200d30000f3000053c2005080004080 1 33) (.L 21 0x200400017c002780300b9c000d7c200d30000b28000e30002428302590001a38201a600025a0001960001da0301d4800116420124400125c00045c3004080 1 32)) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_20 :
    ckA 10 273 2 6 1 0 3 0 41 0x7319631063597210725962157318631763187215721862176214731173147217321973007300630072006239620062206208730573076305720862056207620473017304720172073201630462016206320 (.X 32 0x13a000119c00139800119400139000118c002280002180001f70001e70001d70001b60001a6000196000135c001158001154001150001348001140000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 24 (.L 19 0x1158001150001154001140000758300710000550300510000354300300000140300100000610000200000c18300c24000a08300a24000b240 22 17) (.L 30 0x119c00119400118c00115800219c202180001f94201f70001d8c201d70000758300710002280001e70000810001b88201b60001978201960000e20300e34001a60000f340028682013a000173c30135c001348000b48200b240 39 17)) = true ∧
    ckA 10 273 2 6 1 1 3 1 35 0x96219631863176319721872186217621572147211729732156314631163963219730062207309630972006239620873057308630763087205720862076204730173047207320 (.L 54 0xd48000d3c000d38000d30000b48200b2000093c200920000738200710000530200510000a20000610000328200300000118200100000200001008201140001188001c88201c6c00118400117800118800208420207c00167c001d78201d6c001a6c001c6c00196820195c00185c00155820154c00144c000d48001140000d3c000d38000d30000b20000a200009200007100006100005100003000002000001000 18 13) = true ∧
    ckA 10 273 2 6 0 0 2 0 41 0x7310631072196215721862156217621173147211721732116314621632197300730963006349720072406239620062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x13a000139c001398001194002484002384002284002074001f74001e74001c68001b6800136400116000135c001158001354001150001348001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 19 0x136400135c001354001348000f64200f30000d5c200d30000b54200b1c00094820091c000e30000a1c00063820060c00042820040c00050c0 25 19) (.L 30 0x13a000139800139c0013480020a0302074001e98301e74001c9c301c6800094820091c001f74001b6800081c00247c30248400226c30228400022020020000238400010000258c30119400100420114000116000056030050c0 40 19)) = true ∧
    ckA 10 273 2 6 0 1 2 1 39 0x972196308630573086215721972087209620862076207621872156304630163863200730473147215731863176314730572047201730172873209631062296217321173197307630873006230731 (.L 64 0x262000082400081c00112420114000221c20226c001a98201b68000854001240001b84000c54300c28001448201418001384201318000f2800061400233c30230c000308000408300110000014200100002620002004002504000c2c00198c00249420240c00190c00230c00017800226c001b84001f80201f70001d78201d70001c38001b68001864201858001758000854001418001318001240001140000f28000d38200d28000c28000b2800082400081c0006140001100003080001000 8 38) = true ∧
    ckA 10 273 2 6 5 0 4 0 37 0x620072017208621173056308630763016317320472496209630073117310721172147257321632146210730962106230631462016201630463063200622063076215621562086207620 (.X 39 0x63800061400069000193400183400063c000d3000069000068c00228c30226c00048400203c301b80001f74001e74001c44001b6800153400193400173400183400165c30164800145430144800134800114000063c000638000d30000b1c000a1c00091c00081c00061400040c0002000001000 0 1 24 (.L 10 0x690000614000a90300a1c00091430091c000b1c00022c3002000001000 36 6) (.L 21 0x61400063800091430091c00213820048400081c00040c001f20301f7400100c201140001e74001c44001878301834000c70200d300019340001642001000 5 6)) = true ∧
    ckA 10 273 2 6 5 1 4 1 37 0x8631763157310630963197300731073057305630962086209720872006239630473017314630632016308730062276308630972187219621862157297621732147317620572873201730 (.X 38 0xe84000e8000167c001678000e74001654000e24002390001858001a58002388000e84000e8000167c001678000e74001c34001b3400196820190c00176020170c001654000150001314001148001140000d3c000e2c000d30000a2c200a180008242008180007180005100003080001000 0 1 7 (.L 21 0x1654001678000c54200d30001378301314001b3400051000126c201148002210302388001140002390002140200e84002090300e80000e740000743001000 21 22) (.L 10 0x167c001654000f7c200d3c000c54200d30001c340014702001500001000 31 22)) = true ∧
    ckA 10 273 2 6 5 0 7 0 29 0x16200721172146200623962007311731632016308620572076205620063116314635632106200720063007300622732147254720172017307320 (.L 46 0x918000718000a1800081800022430020000011c300100001c2830147000132030144c00030000146400110c301140000f6430103c00124000174830185c000e6000186c001470001858001a6c301a1400146400185c00155830055400144c00124000114000103c000d38300d2c000c2c000a180009180008180007180005100003000002000001000 6 9) = true ∧
    ckA 10 273 2 6 5 1 7 1 29 0x96209630473097205720872006239730173007307320472006227620862086305730962186219721872157297621763087309631863156397631 (.L 44 0x166c001654001664001670000d6c200d1400045420051000176420173c000e70200f38000c1400183c001a3020126800116020124400167000125000166c00126800166400183c00173c001654001350201340000b40000340001244001024000f38000d14000c14000a2c200a1800082420081800071800051000020c2002000001000 27 22) = true ∧
    ckA 10 273 2 6 4 0 6 0 34 0x4621632116318620762056200620073017300721063107310720172006239620472117210630163016207320472446346320462073211731062296218621562157217621 (.L 56 0x174c00184c00164c001348001f5c30207c001060300740000658300718001e48201e7400218000111c001d70000284300200000144300100000870200920000300000d2400040c30051000218000207c001e74001d70001b34201b1400056800196830193000055400053c00184c00174c00164c001454300c5000134800111c000740000e3c300e24000d24000a24000c2c000a200009200007180005100003000002000001000 19 23) = true ∧
    ckA 10 273 2 6 4 1 6 1 34 0x4731173107311730963086309720872096208620572876207320473087309721962107309631062273214721572187218621762157310623973057307630563876318631 (.L 54 0x1578001078201038001238001138001550000f38000a48200a2000094420092000045030040c00003c200100000b2000034c000704000c2c200d3000054c30061400211c202134000d80001f80201f1800066c00157800067400066400040c001c74201c0c001a6c201a5800186420185800175800155000034c001238001138001038000f38000d30000b20000a200009200007040006140004080003080001000 30 21) = true ∧
    ckA 10 273 2 6 9 0 8 0 41 0x57219621063086305621762186218725073196209630072106230631173116304630172106201730172073207321472146216321163107301620862047205720872456207620062207207630563063204620 (.X 55 0x1f70001e70001c6c002070001c74002714000598000558001a80301a4800177430125c00051000124400141030144c00053400071800284430288c002714000598000394002388002390002384002284002070001f70001e70000b20001c74001c6c001a4800016400016000125c00055800153430154c000a4c00144c00124400103c000f38000534000130000b180009283009180008180007180005100003080001000 0 1 13 (.L 7 0x598000558001998300164000c583001300001000 38 5) (.L 24 0x59800271400199830016400229c20238800016000239000026030030800109020103c000394000f38001e94301e70001b38201c6c001f70000b7c200b1800071800001c2001000 38 5)) = true ∧
    ckA 10 273 2 6 9 1 8 1 46 0x630962107300620972906229631862156215630873046211631632186315731763186307621572186205720763057309630063197300731972896200623473017304720732046304620163016206320762056204731472117317321 (.X 37 0x2da0002ca0002ba0000a240028a80028a400289c00266c00256c00245c00178c002280002180001f74001e74001770001b6800191400181400175800153c00143c00133c00123c00113c00103c000e2c000d2c000c2c000a180009180008180007180005100003000002000001000 6 9 12 (.X 11 0x2891810153c00143c00133c00123c00103c0019402019140005100009102009180 0 1 6 (.L 27 0x2da0002ba0002ca00008b4300818000dac300d2c0026b020266c000a18000e2c00256c00242830245c00163830175800229420228000177000218000157030153c00148420143c00123c0001483001000 40 45) (.L 25 0x133c00153c00234c20178c001c54201770001758000e58200e2c000d2c002b34202ba000289c002ca0001f9c201f740026b020266c001e74001b680003782003000002682002000001000 15 19)) (.L 25 0x133c00153c00103c00234c20178c001c54201770001940201914001758001814000e58200e2c000c60200c2c000d2c002b34202ba0002da00028a80008b43008180007a83007180009180 15 19)) = true ∧
    ckA 10 273 2 6 9 0 11 0 35 0x16305720562046200620962007210730063007317620862057218725762163201620173147211721732117201730472073200622072006230631163163214631563176318635 (.L 57 0x92000096c000968001e24000d20300d28000c6c300c2800226830224c001278301348000b2800137c00212c30216000207c30206000185c001d5c301d1c000764001c1c001164301138000f70300f3800103800224c00216000206000137c001e24001d1c001c1c00096c00096800076400185c001640301650001550001348001138001038000f38000d28000c28000b2800092000071800051830041400040c00020c3001080001000 8 9) = true ∧
    ckA 10 273 2 6 9 1 11 1 41 0x17310730963997295730973047219720863056215721763087300731562087205720862076209621063106220620162076218621163146216321632046209630732117219620473017304720732006230721 (.X 32 0x8a000139c00139800139400247400018c000888000184001d8000107c001078001d7000016c001a5800195800185800175800135400015000134800112c00103c000e30000d30000b2800012400081c0001180005080004080003080001000 2 4 7 (.L 19 0x12400018c000184000118002024201d80001c8c201d700019842019580017182017580024740018580005902005080003602003080004080 9 1) (.L 30 0x15000016c000100000118000e50300e3000286c3008a000070030081c001718201758000d30000888001a58001f3430107c001e88301078000a68200b2800103c00112c00153c30135400124420134800139c00049c3004080 20 1)) = true ∧
    ckA 10 273 2 6 8 0 10 0 39 0x73116201630063117314621962017217321472156218621572176211730172073200623072163211631562047205720862087247620632046200730072096210630062206204630563086347630 (.L 69 0x158c00265400155000158000128c301348002298301e88001f50301e7c000e80200e3000214c001e74001130001c84301c64001a74301a64000a44200b28001b6400252c00076c30071400049420051000091400081400182430185800172030175800061400265400252c00241830242c00158c000b28001e8800214c001580001e7c000e34001e74001c64001b64001a64001058001858001758001550001348001130000f40300f30000e30000d30000b0c000a0c00091400081400071400061400051000020c3002000001000 35 21) = true ∧
    ckA 10 273 2 6 8 1 10 1 41 0x57215730472176308730562097289620973096381730572047308621472047317321173106309721963196210720062046201630162063207320172086315731763176208620062307317621872106220730 (.X 32 0x280c00259c00266000259000078c00221400211400201400057c000c78000774000c7000036c000c6800186400185c001604001504001404001304001204001104001034000f34000e34000c2c000a200009200007180005100003080001000 6 7 24 (.L 30 0x100001304001504001404001e00300c78001b4c20036c000254200308000a50200a20000c7000280c00092000277030259c0026a020266000192420186400259000185c00209030201400045c2005100021140006842007180 0 1) (.L 19 0x1604001104000100001204000f58300f34000e44300e34001e00300c78000b48300c2c001034000c6800234030078c001d683007740007180 1 22)) = true ∧
    ckA 10 273 2 6 1 0 5 1 39 0x72596308630073156205720573096310730163046201731973087308631573176319721872196218621632046307621572906239620062206307620862076305630732147314730173047207320 (.X 35 0x1f2c001e2c000b28002634000d9400241c000d8c00222400212400078000152c001f2c001e2c00132c001d44001c44001b14000d6800076400185800175800145420143c00124c20123c001140000f38000d30000b280009200007180005100003000002000001000 0 2 6 (.L 16 0xd94000d68000d3000249420241c0019682007640008302009200007800021240003802003000001842001000002000 37 13) (.L 27 0xd8c000d30000d94001b8c301b1400083020092000249420241c000510002224000718001710301758001c88201c44001018201140001858001d44001f60301f2c000a74200b28001e2c0002783002000 35 13)) = true ∧
    ckA 10 273 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_222_1e_3e : ckA 10 273 2 6 1 0 3 0 41 0x7319631063597210725962157318631763187215721862176214731173147217321973007300630072006239620062206208730573076305720862056207620473017304720172073201630462016206320 (.X 32 0x13a000119c00139800119400139000118c002280002180001f70001e70001d70001b60001a6000196000135c001158001154001150001348001140000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 24 (.L 19 0x1158001150001154001140000758300710000550300510000354300300000140300100000610000200000c18300c24000a08300a24000b240 22 17) (.L 30 0x119c00119400118c00115800219c202180001f94201f70001d8c201d70000758300710002280001e70000810001b88201b60001978201960000e20300e34001a60000f340028682013a000173c30135c001348000b48200b240 39 17)) = true := g_20.1
lemma c_222_1l_3l : ckA 10 273 2 6 1 1 3 1 35 0x96219631863176319721872186217621572147211729732156314631163963219730062207309630972006239620873057308630763087205720862076204730173047207320 (.L 54 0xd48000d3c000d38000d30000b48200b2000093c200920000738200710000530200510000a20000610000328200300000118200100000200001008201140001188001c88201c6c00118400117800118800208420207c00167c001d78201d6c001a6c001c6c00196820195c00185c00155820154c00144c000d48001140000d3c000d38000d30000b20000a200009200007100006100005100003000002000001000 18 13) = true := g_20.2.1
lemma c_222_0e_2e : ckA 10 273 2 6 0 0 2 0 41 0x7310631072196215721862156217621173147211721732116314621632197300730963006349720072406239620062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x13a000139c001398001194002484002384002284002074001f74001e74001c68001b6800136400116000135c001158001354001150001348001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 19 0x136400135c001354001348000f64200f30000d5c200d30000b54200b1c00094820091c000e30000a1c00063820060c00042820040c00050c0 25 19) (.L 30 0x13a000139800139c0013480020a0302074001e98301e74001c9c301c6800094820091c001f74001b6800081c00247c30248400226c30228400022020020000238400010000258c30119400100420114000116000056030050c0 40 19)) = true := g_20.2.2.1
lemma c_222_0l_2l : ckA 10 273 2 6 0 1 2 1 39 0x972196308630573086215721972087209620862076207621872156304630163863200730473147215731863176314730572047201730172873209631062296217321173197307630873006230731 (.L 64 0x262000082400081c00112420114000221c20226c001a98201b68000854001240001b84000c54300c28001448201418001384201318000f2800061400233c30230c000308000408300110000014200100002620002004002504000c2c00198c00249420240c00190c00230c00017800226c001b84001f80201f70001d78201d70001c38001b68001864201858001758000854001418001318001240001140000f28000d38200d28000c28000b2800082400081c0006140001100003080001000 8 38) = true := g_20.2.2.2.1
lemma c_222_5e_4e : ckA 10 273 2 6 5 0 4 0 37 0x620072017208621173056308630763016317320472496209630073117310721172147257321632146210730962106230631462016201630463063200622063076215621562086207620 (.X 39 0x63800061400069000193400183400063c000d3000069000068c00228c30226c00048400203c301b80001f74001e74001c44001b6800153400193400173400183400165c30164800145430144800134800114000063c000638000d30000b1c000a1c00091c00081c00061400040c0002000001000 0 1 24 (.L 10 0x690000614000a90300a1c00091430091c000b1c00022c3002000001000 36 6) (.L 21 0x61400063800091430091c00213820048400081c00040c001f20301f7400100c201140001e74001c44001878301834000c70200d300019340001642001000 5 6)) = true := g_20.2.2.2.2.1
lemma c_222_5l_4l : ckA 10 273 2 6 5 1 4 1 37 0x8631763157310630963197300731073057305630962086209720872006239630473017314630632016308730062276308630972187219621862157297621732147317620572873201730 (.X 38 0xe84000e8000167c001678000e74001654000e24002390001858001a58002388000e84000e8000167c001678000e74001c34001b3400196820190c00176020170c001654000150001314001148001140000d3c000e2c000d30000a2c200a180008242008180007180005100003080001000 0 1 7 (.L 21 0x1654001678000c54200d30001378301314001b3400051000126c201148002210302388001140002390002140200e84002090300e80000e740000743001000 21 22) (.L 10 0x167c001654000f7c200d3c000c54200d30001c340014702001500001000 31 22)) = true := g_20.2.2.2.2.2.1
lemma c_222_5e_7e : ckA 10 273 2 6 5 0 7 0 29 0x16200721172146200623962007311731632016308620572076205620063116314635632106200720063007300622732147254720172017307320 (.L 46 0x918000718000a1800081800022430020000011c300100001c2830147000132030144c00030000146400110c301140000f6430103c00124000174830185c000e6000186c001470001858001a6c301a1400146400185c00155830055400144c00124000114000103c000d38300d2c000c2c000a180009180008180007180005100003000002000001000 6 9) = true := g_20.2.2.2.2.2.2.1
lemma c_222_5l_7l : ckA 10 273 2 6 5 1 7 1 29 0x96209630473097205720872006239730173007307320472006227620862086305730962186219721872157297621763087309631863156397631 (.L 44 0x166c001654001664001670000d6c200d1400045420051000176420173c000e70200f38000c1400183c001a3020126800116020124400167000125000166c00126800166400183c00173c001654001350201340000b40000340001244001024000f38000d14000c14000a2c200a1800082420081800071800051000020c2002000001000 27 22) = true := g_20.2.2.2.2.2.2.2.1
lemma c_222_4e_6e : ckA 10 273 2 6 4 0 6 0 34 0x4621632116318620762056200620073017300721063107310720172006239620472117210630163016207320472446346320462073211731062296218621562157217621 (.L 56 0x174c00184c00164c001348001f5c30207c001060300740000658300718001e48201e7400218000111c001d70000284300200000144300100000870200920000300000d2400040c30051000218000207c001e74001d70001b34201b1400056800196830193000055400053c00184c00174c00164c001454300c5000134800111c000740000e3c300e24000d24000a24000c2c000a200009200007180005100003000002000001000 19 23) = true := g_20.2.2.2.2.2.2.2.2.1
lemma c_222_4l_6l : ckA 10 273 2 6 4 1 6 1 34 0x4731173107311730963086309720872096208620572876207320473087309721962107309631062273214721572187218621762157310623973057307630563876318631 (.L 54 0x1578001078201038001238001138001550000f38000a48200a2000094420092000045030040c00003c200100000b2000034c000704000c2c200d3000054c30061400211c202134000d80001f80201f1800066c00157800067400066400040c001c74201c0c001a6c201a5800186420185800175800155000034c001238001138001038000f38000d30000b20000a200009200007040006140004080003080001000 30 21) = true := g_20.2.2.2.2.2.2.2.2.2.1
lemma c_222_9e_8e : ckA 10 273 2 6 9 0 8 0 41 0x57219621063086305621762186218725073196209630072106230631173116304630172106201730172073207321472146216321163107301620862047205720872456207620062207207630563063204620 (.X 55 0x1f70001e70001c6c002070001c74002714000598000558001a80301a4800177430125c00051000124400141030144c00053400071800284430288c002714000598000394002388002390002384002284002070001f70001e70000b20001c74001c6c001a4800016400016000125c00055800153430154c000a4c00144c00124400103c000f38000534000130000b180009283009180008180007180005100003080001000 0 1 13 (.L 7 0x598000558001998300164000c583001300001000 38 5) (.L 24 0x59800271400199830016400229c20238800016000239000026030030800109020103c000394000f38001e94301e70001b38201c6c001f70000b7c200b1800071800001c2001000 38 5)) = true := g_20.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_9l_8l : ckA 10 273 2 6 9 1 8 1 46 0x630962107300620972906229631862156215630873046211631632186315731763186307621572186205720763057309630063197300731972896200623473017304720732046304620163016206320762056204731472117317321 (.X 37 0x2da0002ca0002ba0000a240028a80028a400289c00266c00256c00245c00178c002280002180001f74001e74001770001b6800191400181400175800153c00143c00133c00123c00113c00103c000e2c000d2c000c2c000a180009180008180007180005100003000002000001000 6 9 12 (.X 11 0x2891810153c00143c00133c00123c00103c0019402019140005100009102009180 0 1 6 (.L 27 0x2da0002ba0002ca00008b4300818000dac300d2c0026b020266c000a18000e2c00256c00242830245c00163830175800229420228000177000218000157030153c00148420143c00123c0001483001000 40 45) (.L 25 0x133c00153c00234c20178c001c54201770001758000e58200e2c000d2c002b34202ba000289c002ca0001f9c201f740026b020266c001e74001b680003782003000002682002000001000 15 19)) (.L 25 0x133c00153c00103c00234c20178c001c54201770001940201914001758001814000e58200e2c000c60200c2c000d2c002b34202ba0002da00028a80008b43008180007a83007180009180 15 19)) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_9e_11e : ckA 10 273 2 6 9 0 11 0 35 0x16305720562046200620962007210730063007317620862057218725762163201620173147211721732117201730472073200622072006230631163163214631563176318635 (.L 57 0x92000096c000968001e24000d20300d28000c6c300c2800226830224c001278301348000b2800137c00212c30216000207c30206000185c001d5c301d1c000764001c1c001164301138000f70300f3800103800224c00216000206000137c001e24001d1c001c1c00096c00096800076400185c001640301650001550001348001138001038000f38000d28000c28000b2800092000071800051830041400040c00020c3001080001000 8 9) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_9l_11l : ckA 10 273 2 6 9 1 11 1 41 0x17310730963997295730973047219720863056215721763087300731562087205720862076209621063106220620162076218621163146216321632046209630732117219620473017304720732006230721 (.X 32 0x8a000139c00139800139400247400018c000888000184001d8000107c001078001d7000016c001a5800195800185800175800135400015000134800112c00103c000e30000d30000b2800012400081c0001180005080004080003080001000 2 4 7 (.L 19 0x12400018c000184000118002024201d80001c8c201d700019842019580017182017580024740018580005902005080003602003080004080 9 1) (.L 30 0x15000016c000100000118000e50300e3000286c3008a000070030081c001718201758000d30000888001a58001f3430107c001e88301078000a68200b2800103c00112c00153c30135400124420134800139c00049c3004080 20 1)) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_8e_10e : ckA 10 273 2 6 8 0 10 0 39 0x73116201630063117314621962017217321472156218621572176211730172073200623072163211631562047205720862087247620632046200730072096210630062206204630563086347630 (.L 69 0x158c00265400155000158000128c301348002298301e88001f50301e7c000e80200e3000214c001e74001130001c84301c64001a74301a64000a44200b28001b6400252c00076c30071400049420051000091400081400182430185800172030175800061400265400252c00241830242c00158c000b28001e8800214c001580001e7c000e34001e74001c64001b64001a64001058001858001758001550001348001130000f40300f30000e30000d30000b0c000a0c00091400081400071400061400051000020c3002000001000 35 21) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_8l_10l : ckA 10 273 2 6 8 1 10 1 41 0x57215730472176308730562097289620973096381730572047308621472047317321173106309721963196210720062046201630162063207320172086315731763176208620062307317621872106220730 (.X 32 0x280c00259c00266000259000078c00221400211400201400057c000c78000774000c7000036c000c6800186400185c001604001504001404001304001204001104001034000f34000e34000c2c000a200009200007180005100003080001000 6 7 24 (.L 30 0x100001304001504001404001e00300c78001b4c20036c000254200308000a50200a20000c7000280c00092000277030259c0026a020266000192420186400259000185c00209030201400045c2005100021140006842007180 0 1) (.L 19 0x1604001104000100001204000f58300f34000e44300e34001e00300c78000b48300c2c001034000c6800234030078c001d683007740007180 1 22)) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_1e_5l : ckA 10 273 2 6 1 0 5 1 39 0x72596308630073156205720573096310730163046201731973087308631573176319721872196218621632046307621572906239620062206307620862076305630732147314730173047207320 (.X 35 0x1f2c001e2c000b28002634000d9400241c000d8c00222400212400078000152c001f2c001e2c00132c001d44001c44001b14000d6800076400185800175800145420143c00124c20123c001140000f38000d30000b280009200007180005100003000002000001000 0 2 6 (.L 16 0xd94000d68000d3000249420241c0019682007640008302009200007800021240003802003000001842001000002000 37 13) (.L 27 0xd8c000d30000d94001b8c301b1400083020092000249420241c000510002224000718001710301758001c88201c44001018201140001858001d44001f60301f2c000a74200b28001e2c0002783002000 35 13)) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_1l_5e : ckA 10 273 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_21 :
    ckA 10 273 2 6 5 0 9 1 39 0x572006319620163146216321163016204630562196306320462006235620863056305730763076218621962106200730972906300622472017307620862007311731072117214725732173204730 (.X 33 0x197000099800256400199000191c00238400228400206c001f6c001e6c001d4c001970001b68001914000960001750001650001550001348001130001030000f30000e30000d30000b04000a0400092000061c3006080004143004080003080001000 8 9 24 (.L 27 0x1130000d30000f3000124420134800203430206c000a3c300a04001d4c001e6c00010000227420228400167830165000150030155000238400175000258c202564001c5c3019700019900008902009200 12 17) (.L 16 0xf30000d30001030000a3c300a0400203430206c001f40301f6c000b04001b6800262c3009980018683009600009200 12 15)) = true ∧
    ckA 10 273 2 6 5 1 9 0 3 0x872557297621 (.L 2 0x2000001000 0 2) = true := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

lemma c_222_5e_9l : ckA 10 273 2 6 5 0 9 1 39 0x572006319620163146216321163016204630562196306320462006235620863056305730763076218621962106200730972906300622472017307620862007311731072117214725732173204730 (.X 33 0x197000099800256400199000191c00238400228400206c001f6c001e6c001d4c001970001b68001914000960001750001650001550001348001130001030000f30000e30000d30000b04000a0400092000061c3006080004143004080003080001000 8 9 24 (.L 27 0x1130000d30000f3000124420134800203430206c000a3c300a04001d4c001e6c00010000227420228400167830165000150030155000238400175000258c202564001c5c3019700019900008902009200 12 17) (.L 16 0xf30000d30001030000a3c300a0400203430206c001f40301f6c000b04001b6800262c3009980018683009600009200 12 15)) = true := g_21.1
lemma c_222_5l_9e : ckA 10 273 2 6 5 1 9 0 3 0x872557297621 (.L 2 0x2000001000 0 2) = true := g_21.2

def Ok (Z f A B x1 v1 x2 v2 : ℕ) : Prop := ∃ P Q T, ckA Z f A B x1 v1 x2 v2 P Q T = true

/-- One gap: the four classes of the gap are linked. -/
def Gp (O : ℕ → ℕ → ℕ → ℕ → Prop) (g : ℕ) : Prop :=
  (O (4 * g + 1) 0 (4 * g + 0) 0 ∧ O (4 * g + 1) 1 (4 * g + 0) 1) ∧
  (O (4 * g + 1) 0 (4 * g + 3) 0 ∧ O (4 * g + 1) 1 (4 * g + 3) 1) ∧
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
  V (4 * g + 0 + 1) = c ∧ V (4 * g + 0 + 0) + c = 1 ∧ V (4 * g + 2 + 1) + c = 1 ∧ V (4 * g + 2 + 0) = c

lemma gp_use {g c : ℕ} (G : Gp O g) (hc : V (4 * g + 1) = c) : Qv V g c := by
  subst hc
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩⟩ := G
  have a : V (4 * g + 1) + V (4 * g + 0) = 1 := ne_use h2 no a1 a2
  have b : V (4 * g + 1) + V (4 * g + 3) = 1 := ne_use h2 no b1 b2
  have c : V (4 * g + 0) + V (4 * g + 2) = 1 := ne_use h2 no c1 c2
  refine ⟨rfl, ?_, ?_, ?_⟩
  · show V (4 * g + 0) + V (4 * g + 1) = 1
    omega
  · show V (4 * g + 3) + V (4 * g + 1) = 1
    omega
  · show V (4 * g + 2) = V (4 * g + 1)
    omega
end use

lemma e_001 : Gp (Ok 5 0 0 2) 2 :=
  ⟨⟨⟨_, _, _, c_001_9e_8e⟩, ⟨_, _, _, c_001_9l_8l⟩⟩, ⟨⟨_, _, _, c_001_9e_11e⟩, ⟨_, _, _, c_001_9l_11l⟩⟩, ⟨⟨_, _, _, c_001_8e_10e⟩, ⟨_, _, _, c_001_8l_10l⟩⟩⟩

lemma e_002 : Gp (Ok 6 16 0 2) 2 :=
  ⟨⟨⟨_, _, _, c_002_9e_8e⟩, ⟨_, _, _, c_002_9l_8l⟩⟩, ⟨⟨_, _, _, c_002_9e_11e⟩, ⟨_, _, _, c_002_9l_11l⟩⟩, ⟨⟨_, _, _, c_002_8e_10e⟩, ⟨_, _, _, c_002_8l_10l⟩⟩⟩

lemma e_010 : Gp (Ok 5 0 0 3) 1 :=
  ⟨⟨⟨_, _, _, c_010_5e_4e⟩, ⟨_, _, _, c_010_5l_4l⟩⟩, ⟨⟨_, _, _, c_010_5e_7e⟩, ⟨_, _, _, c_010_5l_7l⟩⟩, ⟨⟨_, _, _, c_010_4e_6e⟩, ⟨_, _, _, c_010_4l_6l⟩⟩⟩

lemma e_011 : Gp (Ok 6 0 0 3) 1 ∧ Gp (Ok 6 0 0 3) 2 ∧ Lk (Ok 6 0 0 3) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_011_5e_4e⟩, ⟨_, _, _, c_011_5l_4l⟩⟩, ⟨⟨_, _, _, c_011_5e_7e⟩, ⟨_, _, _, c_011_5l_7l⟩⟩, ⟨⟨_, _, _, c_011_4e_6e⟩, ⟨_, _, _, c_011_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_011_9e_8e⟩, ⟨_, _, _, c_011_9l_8l⟩⟩, ⟨⟨_, _, _, c_011_9e_11e⟩, ⟨_, _, _, c_011_9l_11l⟩⟩, ⟨⟨_, _, _, c_011_8e_10e⟩, ⟨_, _, _, c_011_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_011_5e_9l⟩, ⟨_, _, _, c_011_5l_9e⟩⟩⟩

lemma e_012 : Gp (Ok 7 32 0 3) 1 ∧ Gp (Ok 7 32 0 3) 2 ∧ Lk (Ok 7 32 0 3) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_012_5e_4e⟩, ⟨_, _, _, c_012_5l_4l⟩⟩, ⟨⟨_, _, _, c_012_5e_7e⟩, ⟨_, _, _, c_012_5l_7l⟩⟩, ⟨⟨_, _, _, c_012_4e_6e⟩, ⟨_, _, _, c_012_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_012_9e_8e⟩, ⟨_, _, _, c_012_9l_8l⟩⟩, ⟨⟨_, _, _, c_012_9e_11e⟩, ⟨_, _, _, c_012_9l_11l⟩⟩, ⟨⟨_, _, _, c_012_8e_10e⟩, ⟨_, _, _, c_012_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_012_5e_9l⟩, ⟨_, _, _, c_012_5l_9e⟩⟩⟩

lemma e_020 : Gp (Ok 6 4 0 4) 1 :=
  ⟨⟨⟨_, _, _, c_020_5e_4e⟩, ⟨_, _, _, c_020_5l_4l⟩⟩, ⟨⟨_, _, _, c_020_5e_7e⟩, ⟨_, _, _, c_020_5l_7l⟩⟩, ⟨⟨_, _, _, c_020_4e_6e⟩, ⟨_, _, _, c_020_4l_6l⟩⟩⟩

lemma e_021 : Gp (Ok 7 4 0 4) 1 ∧ Gp (Ok 7 4 0 4) 2 ∧ Lk (Ok 7 4 0 4) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_021_5e_4e⟩, ⟨_, _, _, c_021_5l_4l⟩⟩, ⟨⟨_, _, _, c_021_5e_7e⟩, ⟨_, _, _, c_021_5l_7l⟩⟩, ⟨⟨_, _, _, c_021_4e_6e⟩, ⟨_, _, _, c_021_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_021_9e_8e⟩, ⟨_, _, _, c_021_9l_8l⟩⟩, ⟨⟨_, _, _, c_021_9e_11e⟩, ⟨_, _, _, c_021_9l_11l⟩⟩, ⟨⟨_, _, _, c_021_8e_10e⟩, ⟨_, _, _, c_021_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_021_5e_9l⟩, ⟨_, _, _, c_021_5l_9e⟩⟩⟩

lemma e_022 : Gp (Ok 8 68 0 4) 1 ∧ Gp (Ok 8 68 0 4) 2 ∧ Lk (Ok 8 68 0 4) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_022_5e_4e⟩, ⟨_, _, _, c_022_5l_4l⟩⟩, ⟨⟨_, _, _, c_022_5e_7e⟩, ⟨_, _, _, c_022_5l_7l⟩⟩, ⟨⟨_, _, _, c_022_4e_6e⟩, ⟨_, _, _, c_022_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_022_9e_8e⟩, ⟨_, _, _, c_022_9l_8l⟩⟩, ⟨⟨_, _, _, c_022_9e_11e⟩, ⟨_, _, _, c_022_9l_11l⟩⟩, ⟨⟨_, _, _, c_022_8e_10e⟩, ⟨_, _, _, c_022_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_022_5e_9l⟩, ⟨_, _, _, c_022_5l_9e⟩⟩⟩

lemma e_100 : Gp (Ok 5 0 1 3) 0 :=
  ⟨⟨⟨_, _, _, c_100_1e_0e⟩, ⟨_, _, _, c_100_1l_0l⟩⟩, ⟨⟨_, _, _, c_100_1e_3e⟩, ⟨_, _, _, c_100_1l_3l⟩⟩, ⟨⟨_, _, _, c_100_0e_2e⟩, ⟨_, _, _, c_100_0l_2l⟩⟩⟩

lemma e_101 : Gp (Ok 6 0 1 3) 0 ∧ Gp (Ok 6 0 1 3) 2 ∧ Lk (Ok 6 0 1 3) 0 2 :=
  ⟨⟨⟨⟨_, _, _, c_101_1e_0e⟩, ⟨_, _, _, c_101_1l_0l⟩⟩, ⟨⟨_, _, _, c_101_1e_3e⟩, ⟨_, _, _, c_101_1l_3l⟩⟩, ⟨⟨_, _, _, c_101_0e_2e⟩, ⟨_, _, _, c_101_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_101_9e_8e⟩, ⟨_, _, _, c_101_9l_8l⟩⟩, ⟨⟨_, _, _, c_101_9e_11e⟩, ⟨_, _, _, c_101_9l_11l⟩⟩, ⟨⟨_, _, _, c_101_8e_10e⟩, ⟨_, _, _, c_101_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_101_1e_9l⟩, ⟨_, _, _, c_101_1l_9e⟩⟩⟩

lemma e_102 : Gp (Ok 7 32 1 3) 0 ∧ Gp (Ok 7 32 1 3) 2 ∧ Lk (Ok 7 32 1 3) 0 2 :=
  ⟨⟨⟨⟨_, _, _, c_102_1e_0e⟩, ⟨_, _, _, c_102_1l_0l⟩⟩, ⟨⟨_, _, _, c_102_1e_3e⟩, ⟨_, _, _, c_102_1l_3l⟩⟩, ⟨⟨_, _, _, c_102_0e_2e⟩, ⟨_, _, _, c_102_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_102_9e_8e⟩, ⟨_, _, _, c_102_9l_8l⟩⟩, ⟨⟨_, _, _, c_102_9e_11e⟩, ⟨_, _, _, c_102_9l_11l⟩⟩, ⟨⟨_, _, _, c_102_8e_10e⟩, ⟨_, _, _, c_102_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_102_1e_9l⟩, ⟨_, _, _, c_102_1l_9e⟩⟩⟩

lemma e_110 : Gp (Ok 6 0 1 4) 0 ∧ Gp (Ok 6 0 1 4) 1 ∧ Lk (Ok 6 0 1 4) 0 1 :=
  ⟨⟨⟨⟨_, _, _, c_110_1e_0e⟩, ⟨_, _, _, c_110_1l_0l⟩⟩, ⟨⟨_, _, _, c_110_1e_3e⟩, ⟨_, _, _, c_110_1l_3l⟩⟩, ⟨⟨_, _, _, c_110_0e_2e⟩, ⟨_, _, _, c_110_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_110_5e_4e⟩, ⟨_, _, _, c_110_5l_4l⟩⟩, ⟨⟨_, _, _, c_110_5e_7e⟩, ⟨_, _, _, c_110_5l_7l⟩⟩, ⟨⟨_, _, _, c_110_4e_6e⟩, ⟨_, _, _, c_110_4l_6l⟩⟩⟩,
    ⟨⟨_, _, _, c_110_1e_5l⟩, ⟨_, _, _, c_110_1l_5e⟩⟩⟩

lemma e_111 : Gp (Ok 7 0 1 4) 0 ∧ Gp (Ok 7 0 1 4) 1 ∧ Gp (Ok 7 0 1 4) 2 ∧ Lk (Ok 7 0 1 4) 0 1 ∧ Lk (Ok 7 0 1 4) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_111_1e_0e⟩, ⟨_, _, _, c_111_1l_0l⟩⟩, ⟨⟨_, _, _, c_111_1e_3e⟩, ⟨_, _, _, c_111_1l_3l⟩⟩, ⟨⟨_, _, _, c_111_0e_2e⟩, ⟨_, _, _, c_111_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_111_5e_4e⟩, ⟨_, _, _, c_111_5l_4l⟩⟩, ⟨⟨_, _, _, c_111_5e_7e⟩, ⟨_, _, _, c_111_5l_7l⟩⟩, ⟨⟨_, _, _, c_111_4e_6e⟩, ⟨_, _, _, c_111_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_111_9e_8e⟩, ⟨_, _, _, c_111_9l_8l⟩⟩, ⟨⟨_, _, _, c_111_9e_11e⟩, ⟨_, _, _, c_111_9l_11l⟩⟩, ⟨⟨_, _, _, c_111_8e_10e⟩, ⟨_, _, _, c_111_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_111_1e_5l⟩, ⟨_, _, _, c_111_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_111_5e_9l⟩, ⟨_, _, _, c_111_5l_9e⟩⟩⟩

lemma e_112 : Gp (Ok 8 64 1 4) 0 ∧ Gp (Ok 8 64 1 4) 1 ∧ Gp (Ok 8 64 1 4) 2 ∧ Lk (Ok 8 64 1 4) 0 1 ∧ Lk (Ok 8 64 1 4) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_112_1e_0e⟩, ⟨_, _, _, c_112_1l_0l⟩⟩, ⟨⟨_, _, _, c_112_1e_3e⟩, ⟨_, _, _, c_112_1l_3l⟩⟩, ⟨⟨_, _, _, c_112_0e_2e⟩, ⟨_, _, _, c_112_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_112_5e_4e⟩, ⟨_, _, _, c_112_5l_4l⟩⟩, ⟨⟨_, _, _, c_112_5e_7e⟩, ⟨_, _, _, c_112_5l_7l⟩⟩, ⟨⟨_, _, _, c_112_4e_6e⟩, ⟨_, _, _, c_112_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_112_9e_8e⟩, ⟨_, _, _, c_112_9l_8l⟩⟩, ⟨⟨_, _, _, c_112_9e_11e⟩, ⟨_, _, _, c_112_9l_11l⟩⟩, ⟨⟨_, _, _, c_112_8e_10e⟩, ⟨_, _, _, c_112_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_112_1e_5l⟩, ⟨_, _, _, c_112_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_112_5e_9l⟩, ⟨_, _, _, c_112_5l_9e⟩⟩⟩

lemma e_120 : Gp (Ok 7 8 1 5) 0 ∧ Gp (Ok 7 8 1 5) 1 ∧ Lk (Ok 7 8 1 5) 0 1 :=
  ⟨⟨⟨⟨_, _, _, c_120_1e_0e⟩, ⟨_, _, _, c_120_1l_0l⟩⟩, ⟨⟨_, _, _, c_120_1e_3e⟩, ⟨_, _, _, c_120_1l_3l⟩⟩, ⟨⟨_, _, _, c_120_0e_2e⟩, ⟨_, _, _, c_120_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_120_5e_4e⟩, ⟨_, _, _, c_120_5l_4l⟩⟩, ⟨⟨_, _, _, c_120_5e_7e⟩, ⟨_, _, _, c_120_5l_7l⟩⟩, ⟨⟨_, _, _, c_120_4e_6e⟩, ⟨_, _, _, c_120_4l_6l⟩⟩⟩,
    ⟨⟨_, _, _, c_120_1e_5l⟩, ⟨_, _, _, c_120_1l_5e⟩⟩⟩

lemma e_121 : Gp (Ok 8 8 1 5) 0 ∧ Gp (Ok 8 8 1 5) 1 ∧ Gp (Ok 8 8 1 5) 2 ∧ Lk (Ok 8 8 1 5) 0 1 ∧ Lk (Ok 8 8 1 5) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_121_1e_0e⟩, ⟨_, _, _, c_121_1l_0l⟩⟩, ⟨⟨_, _, _, c_121_1e_3e⟩, ⟨_, _, _, c_121_1l_3l⟩⟩, ⟨⟨_, _, _, c_121_0e_2e⟩, ⟨_, _, _, c_121_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_121_5e_4e⟩, ⟨_, _, _, c_121_5l_4l⟩⟩, ⟨⟨_, _, _, c_121_5e_7e⟩, ⟨_, _, _, c_121_5l_7l⟩⟩, ⟨⟨_, _, _, c_121_4e_6e⟩, ⟨_, _, _, c_121_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_121_9e_8e⟩, ⟨_, _, _, c_121_9l_8l⟩⟩, ⟨⟨_, _, _, c_121_9e_11e⟩, ⟨_, _, _, c_121_9l_11l⟩⟩, ⟨⟨_, _, _, c_121_8e_10e⟩, ⟨_, _, _, c_121_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_121_1e_5l⟩, ⟨_, _, _, c_121_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_121_5e_9l⟩, ⟨_, _, _, c_121_5l_9e⟩⟩⟩

lemma e_122 : Gp (Ok 9 136 1 5) 0 ∧ Gp (Ok 9 136 1 5) 1 ∧ Gp (Ok 9 136 1 5) 2 ∧ Lk (Ok 9 136 1 5) 0 1 ∧ Lk (Ok 9 136 1 5) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_122_1e_0e⟩, ⟨_, _, _, c_122_1l_0l⟩⟩, ⟨⟨_, _, _, c_122_1e_3e⟩, ⟨_, _, _, c_122_1l_3l⟩⟩, ⟨⟨_, _, _, c_122_0e_2e⟩, ⟨_, _, _, c_122_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_122_5e_4e⟩, ⟨_, _, _, c_122_5l_4l⟩⟩, ⟨⟨_, _, _, c_122_5e_7e⟩, ⟨_, _, _, c_122_5l_7l⟩⟩, ⟨⟨_, _, _, c_122_4e_6e⟩, ⟨_, _, _, c_122_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_122_9e_8e⟩, ⟨_, _, _, c_122_9l_8l⟩⟩, ⟨⟨_, _, _, c_122_9e_11e⟩, ⟨_, _, _, c_122_9l_11l⟩⟩, ⟨⟨_, _, _, c_122_8e_10e⟩, ⟨_, _, _, c_122_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_122_1e_5l⟩, ⟨_, _, _, c_122_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_122_5e_9l⟩, ⟨_, _, _, c_122_5l_9e⟩⟩⟩

lemma e_200 : Gp (Ok 6 1 2 4) 0 :=
  ⟨⟨⟨_, _, _, c_200_1e_0e⟩, ⟨_, _, _, c_200_1l_0l⟩⟩, ⟨⟨_, _, _, c_200_1e_3e⟩, ⟨_, _, _, c_200_1l_3l⟩⟩, ⟨⟨_, _, _, c_200_0e_2e⟩, ⟨_, _, _, c_200_0l_2l⟩⟩⟩

lemma e_201 : Gp (Ok 7 1 2 4) 0 ∧ Gp (Ok 7 1 2 4) 2 ∧ Lk (Ok 7 1 2 4) 0 2 :=
  ⟨⟨⟨⟨_, _, _, c_201_1e_0e⟩, ⟨_, _, _, c_201_1l_0l⟩⟩, ⟨⟨_, _, _, c_201_1e_3e⟩, ⟨_, _, _, c_201_1l_3l⟩⟩, ⟨⟨_, _, _, c_201_0e_2e⟩, ⟨_, _, _, c_201_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_201_9e_8e⟩, ⟨_, _, _, c_201_9l_8l⟩⟩, ⟨⟨_, _, _, c_201_9e_11e⟩, ⟨_, _, _, c_201_9l_11l⟩⟩, ⟨⟨_, _, _, c_201_8e_10e⟩, ⟨_, _, _, c_201_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_201_1e_9l⟩, ⟨_, _, _, c_201_1l_9e⟩⟩⟩

lemma e_202 : Gp (Ok 8 65 2 4) 0 ∧ Gp (Ok 8 65 2 4) 2 ∧ Lk (Ok 8 65 2 4) 0 2 :=
  ⟨⟨⟨⟨_, _, _, c_202_1e_0e⟩, ⟨_, _, _, c_202_1l_0l⟩⟩, ⟨⟨_, _, _, c_202_1e_3e⟩, ⟨_, _, _, c_202_1l_3l⟩⟩, ⟨⟨_, _, _, c_202_0e_2e⟩, ⟨_, _, _, c_202_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_202_9e_8e⟩, ⟨_, _, _, c_202_9l_8l⟩⟩, ⟨⟨_, _, _, c_202_9e_11e⟩, ⟨_, _, _, c_202_9l_11l⟩⟩, ⟨⟨_, _, _, c_202_8e_10e⟩, ⟨_, _, _, c_202_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_202_1e_9l⟩, ⟨_, _, _, c_202_1l_9e⟩⟩⟩

lemma e_210 : Gp (Ok 7 1 2 5) 0 ∧ Gp (Ok 7 1 2 5) 1 ∧ Lk (Ok 7 1 2 5) 0 1 :=
  ⟨⟨⟨⟨_, _, _, c_210_1e_0e⟩, ⟨_, _, _, c_210_1l_0l⟩⟩, ⟨⟨_, _, _, c_210_1e_3e⟩, ⟨_, _, _, c_210_1l_3l⟩⟩, ⟨⟨_, _, _, c_210_0e_2e⟩, ⟨_, _, _, c_210_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_210_5e_4e⟩, ⟨_, _, _, c_210_5l_4l⟩⟩, ⟨⟨_, _, _, c_210_5e_7e⟩, ⟨_, _, _, c_210_5l_7l⟩⟩, ⟨⟨_, _, _, c_210_4e_6e⟩, ⟨_, _, _, c_210_4l_6l⟩⟩⟩,
    ⟨⟨_, _, _, c_210_1e_5l⟩, ⟨_, _, _, c_210_1l_5e⟩⟩⟩

lemma e_211 : Gp (Ok 8 1 2 5) 0 ∧ Gp (Ok 8 1 2 5) 1 ∧ Gp (Ok 8 1 2 5) 2 ∧ Lk (Ok 8 1 2 5) 0 1 ∧ Lk (Ok 8 1 2 5) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_211_1e_0e⟩, ⟨_, _, _, c_211_1l_0l⟩⟩, ⟨⟨_, _, _, c_211_1e_3e⟩, ⟨_, _, _, c_211_1l_3l⟩⟩, ⟨⟨_, _, _, c_211_0e_2e⟩, ⟨_, _, _, c_211_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_211_5e_4e⟩, ⟨_, _, _, c_211_5l_4l⟩⟩, ⟨⟨_, _, _, c_211_5e_7e⟩, ⟨_, _, _, c_211_5l_7l⟩⟩, ⟨⟨_, _, _, c_211_4e_6e⟩, ⟨_, _, _, c_211_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_211_9e_8e⟩, ⟨_, _, _, c_211_9l_8l⟩⟩, ⟨⟨_, _, _, c_211_9e_11e⟩, ⟨_, _, _, c_211_9l_11l⟩⟩, ⟨⟨_, _, _, c_211_8e_10e⟩, ⟨_, _, _, c_211_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_211_1e_5l⟩, ⟨_, _, _, c_211_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_211_5e_9l⟩, ⟨_, _, _, c_211_5l_9e⟩⟩⟩

lemma e_212 : Gp (Ok 9 129 2 5) 0 ∧ Gp (Ok 9 129 2 5) 1 ∧ Gp (Ok 9 129 2 5) 2 ∧ Lk (Ok 9 129 2 5) 0 1 ∧ Lk (Ok 9 129 2 5) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_212_1e_0e⟩, ⟨_, _, _, c_212_1l_0l⟩⟩, ⟨⟨_, _, _, c_212_1e_3e⟩, ⟨_, _, _, c_212_1l_3l⟩⟩, ⟨⟨_, _, _, c_212_0e_2e⟩, ⟨_, _, _, c_212_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_212_5e_4e⟩, ⟨_, _, _, c_212_5l_4l⟩⟩, ⟨⟨_, _, _, c_212_5e_7e⟩, ⟨_, _, _, c_212_5l_7l⟩⟩, ⟨⟨_, _, _, c_212_4e_6e⟩, ⟨_, _, _, c_212_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_212_9e_8e⟩, ⟨_, _, _, c_212_9l_8l⟩⟩, ⟨⟨_, _, _, c_212_9e_11e⟩, ⟨_, _, _, c_212_9l_11l⟩⟩, ⟨⟨_, _, _, c_212_8e_10e⟩, ⟨_, _, _, c_212_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_212_1e_5l⟩, ⟨_, _, _, c_212_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_212_5e_9l⟩, ⟨_, _, _, c_212_5l_9e⟩⟩⟩

lemma e_220 : Gp (Ok 8 17 2 6) 0 ∧ Gp (Ok 8 17 2 6) 1 ∧ Lk (Ok 8 17 2 6) 0 1 :=
  ⟨⟨⟨⟨_, _, _, c_220_1e_0e⟩, ⟨_, _, _, c_220_1l_0l⟩⟩, ⟨⟨_, _, _, c_220_1e_3e⟩, ⟨_, _, _, c_220_1l_3l⟩⟩, ⟨⟨_, _, _, c_220_0e_2e⟩, ⟨_, _, _, c_220_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_220_5e_4e⟩, ⟨_, _, _, c_220_5l_4l⟩⟩, ⟨⟨_, _, _, c_220_5e_7e⟩, ⟨_, _, _, c_220_5l_7l⟩⟩, ⟨⟨_, _, _, c_220_4e_6e⟩, ⟨_, _, _, c_220_4l_6l⟩⟩⟩,
    ⟨⟨_, _, _, c_220_1e_5l⟩, ⟨_, _, _, c_220_1l_5e⟩⟩⟩

lemma e_221 : Gp (Ok 9 17 2 6) 0 ∧ Gp (Ok 9 17 2 6) 1 ∧ Gp (Ok 9 17 2 6) 2 ∧ Lk (Ok 9 17 2 6) 0 1 ∧ Lk (Ok 9 17 2 6) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_221_1e_0e⟩, ⟨_, _, _, c_221_1l_0l⟩⟩, ⟨⟨_, _, _, c_221_1e_3e⟩, ⟨_, _, _, c_221_1l_3l⟩⟩, ⟨⟨_, _, _, c_221_0e_2e⟩, ⟨_, _, _, c_221_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_221_5e_4e⟩, ⟨_, _, _, c_221_5l_4l⟩⟩, ⟨⟨_, _, _, c_221_5e_7e⟩, ⟨_, _, _, c_221_5l_7l⟩⟩, ⟨⟨_, _, _, c_221_4e_6e⟩, ⟨_, _, _, c_221_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_221_9e_8e⟩, ⟨_, _, _, c_221_9l_8l⟩⟩, ⟨⟨_, _, _, c_221_9e_11e⟩, ⟨_, _, _, c_221_9l_11l⟩⟩, ⟨⟨_, _, _, c_221_8e_10e⟩, ⟨_, _, _, c_221_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_221_1e_5l⟩, ⟨_, _, _, c_221_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_221_5e_9l⟩, ⟨_, _, _, c_221_5l_9e⟩⟩⟩

lemma e_222 : Gp (Ok 10 273 2 6) 0 ∧ Gp (Ok 10 273 2 6) 1 ∧ Gp (Ok 10 273 2 6) 2 ∧ Lk (Ok 10 273 2 6) 0 1 ∧ Lk (Ok 10 273 2 6) 1 2 :=
  ⟨⟨⟨⟨_, _, _, c_222_1e_0e⟩, ⟨_, _, _, c_222_1l_0l⟩⟩, ⟨⟨_, _, _, c_222_1e_3e⟩, ⟨_, _, _, c_222_1l_3l⟩⟩, ⟨⟨_, _, _, c_222_0e_2e⟩, ⟨_, _, _, c_222_0l_2l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_222_5e_4e⟩, ⟨_, _, _, c_222_5l_4l⟩⟩, ⟨⟨_, _, _, c_222_5e_7e⟩, ⟨_, _, _, c_222_5l_7l⟩⟩, ⟨⟨_, _, _, c_222_4e_6e⟩, ⟨_, _, _, c_222_4l_6l⟩⟩⟩,
    ⟨⟨⟨_, _, _, c_222_9e_8e⟩, ⟨_, _, _, c_222_9l_8l⟩⟩, ⟨⟨_, _, _, c_222_9e_11e⟩, ⟨_, _, _, c_222_9l_11l⟩⟩, ⟨⟨_, _, _, c_222_8e_10e⟩, ⟨_, _, _, c_222_8l_10l⟩⟩⟩,
    ⟨⟨_, _, _, c_222_1e_5l⟩, ⟨_, _, _, c_222_1l_5e⟩⟩,
    ⟨⟨_, _, _, c_222_5e_9l⟩, ⟨_, _, _, c_222_5l_9e⟩⟩⟩

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro n N hn d b K W bd rev tri anti isl fit i j hij hj full x y hxy c1 c2
  classical
  have ev : ∀ s : Bool, decide ((if s = true then 1 else 0) % 2 = 1) = s := by decide
  let rg : ℕ → ℕ := fun k => if k < i then 0 else if k < j then 1 else 2
  let F : ℕ → ℕ → Bool → Fin N → Prop := fun k r s p => if r = 0 then Wc n (b p) s i (j + 1) k else Wc n (b p) s (i + 1) j k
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
      rcases le_total k l with m | m
      · exact (c2 s k l p q m (by omega) hp hq).mp h
      · exact (c2 s l k q p m (by omega) hq hp).mpr h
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
      (Wc n (b p) s (i + 1) j k → (b p (2 * k + 2) = b p (2 * k + 1) ↔
        V (4 * (if k < i then 0 else if k < j then 1 else 2) + 2 + (if s = true then 1 else 0)) = 1)) := by
    intro s k p h1 h2 h3 h4 h5
    exact ⟨fun h => val 0 s k p (by omega) ⟨h1, h2, h3, h4, h5⟩ h, fun h => val 1 s k p (by omega) ⟨h1, h2, h3, h4, h5⟩ h⟩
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
  refine ⟨decide (c = 1), fun s k p h1 h2 h3 h4 h5 => ?_⟩
  have fin : ∀ g, Qv V g c → ∀ s : Bool,
      (V (4 * g + 0 + (if s = true then 1 else 0)) = 1 ↔ s = decide (c = 1)) ∧
      (V (4 * g + 2 + (if s = true then 1 else 0)) = 1 ↔ s = !decide (c = 1)) := by
    rintro g ⟨a1, a2, a3, a4⟩ s
    rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> cases s
    · show (V (4 * g + 0 + 0) = 1 ↔ _) ∧ (V (4 * g + 2 + 0) = 1 ↔ _)
      exact ⟨iff_of_true (by omega) (by decide), iff_of_false (by omega) (by decide)⟩
    · show (V (4 * g + 0 + 1) = 1 ↔ _) ∧ (V (4 * g + 2 + 1) = 1 ↔ _)
      exact ⟨iff_of_false (by omega) (by decide), iff_of_true (by omega) (by decide)⟩
    · show (V (4 * g + 0 + 0) = 1 ↔ _) ∧ (V (4 * g + 2 + 0) = 1 ↔ _)
      exact ⟨iff_of_false (by omega) (by decide), iff_of_true (by omega) (by decide)⟩
    · show (V (4 * g + 0 + 1) = 1 ↔ _) ∧ (V (4 * g + 2 + 1) = 1 ↔ _)
      exact ⟨iff_of_true (by omega) (by decide), iff_of_false (by omega) (by decide)⟩
  have Q : Qv V (if k < i then 0 else if k < j then 1 else 2) c := by
    split_ifs with e1 e2
    · exact q0 (by omega)
    · exact q1 (by omega)
    · exact q2 (by omega)
  have a := hV s k p h1 h2 h3 h4 h5
  have f := fin _ Q s
  exact ⟨fun h => (a.1 h).trans f.1, fun h => (a.2 h).trans f.2⟩

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3.sol
