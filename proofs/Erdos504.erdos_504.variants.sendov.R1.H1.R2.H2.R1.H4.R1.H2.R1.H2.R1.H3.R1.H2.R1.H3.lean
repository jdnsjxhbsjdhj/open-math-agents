import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Families that jump over a gap have one common pattern

The proof is uniform in `n`.  It is a port of the sibling proof; only classes with two cells in `i, i+1, j, j+1` need a point (`wn`).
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

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3

open OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1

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

/-- The code `q` belongs to a point that exists. -/
def wn (i j e : ℕ) : Bool := (Nat.beq e i || Nat.beq e (i + 1)) || (Nat.beq e j || Nat.beq e (j + 1))

def okc (Z i j x1 v1 x2 v2 : ℕ) (q : ℕ) : Bool :=
  bif b1 q 1 then Nat.beq (ei q 4) i && Nat.beq (ei q 8) j else
  bif Nat.beq (fg q) 0 then Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) && (wn i j (ei q 4) && wn i j (ei q 8)))))) else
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
    {i j : ℕ} (hij : i + 1 < j) (hj : j < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ∃ x, Wc n (b x) s u v k) {x y : Fin N} {V : ℕ → ℕ}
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
      (κ (ei r 8) = i ∨ κ (ei r 8) = i + 1 ∨ κ (ei r 8) = j ∨ κ (ei r 8) = j + 1) := by
    intro r hr
    simp only [isF, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hr
    rcases hr.2.1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [a1, a2]; exact ⟨Or.inl kA.1, Or.inr (Or.inr (Or.inr kB.2))⟩
    · rw [a1, a2]; exact ⟨Or.inr (Or.inl kA.2), Or.inr (Or.inr (Or.inl kB.1))⟩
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
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
        have t2 := Nat.eq_of_beq_eq_true t2
        have T1 := Y.top h2
        have T2 := Y.top h3
        obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4) (Y.ne h3 h2 h5) (wnk _ h6) (wnk _ h7)
        exact ⟨z, mm_std Y t1 (by omega) h2 h3 (by omega) h4 h5 hz (isl z) (by omega) (by omega)⟩
      | false =>
        rw [t2, cond_false, Bool.and_eq_true] at hr
        obtain ⟨h0, h3⟩ := hr
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at h3
        obtain ⟨-, g1, g2, g3, g4, g5, g6⟩ := isF_ok r h0
        have T1 := Y.top g2
        have T2 := Y.top g3
        obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj g1 g2) (by omega) (by omega) (Y.ne g3 (by omega) g4) (Y.ne g3 g2 g5) (wfix r h0).1 (wfix r h0).2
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
    ckA 5 0 0 2 9 0 8 0 14 0x2023100210021010203310142103210420132014305420032004304 (.L 29 0x718000724000b18000224000d2c000204000d14000b04000510000d14000d2c000a10000c34000d2c000724000224000928000c04000204000b04000a1000051000092000042000071800050c00040c0002000001000 6 7) = true ∧
    ckA 5 0 0 2 9 1 8 1 17 0x43094310421043082100020342000202321032003100421132113101420121013201 (.X 22 0x914000940000f20000e2000090800032c000f2c000e2c000d2c00012c000930000730000728000b280009180008180007180003100005100003000002000001000 4 5 13 (.X 2 0x9140005100 0 2 13 (.L 11 0xf2c000e2c000b28000f20000e200007280008180007180009180009080002000 11 15) (.L 5 0x32c00012c0003000001000002000 11 3)) (.L 11 0x930000918000730000718000728000b2800032c00012c0003100001100005100 12 9)) = true ∧
    ckA 5 0 0 2 9 0 11 0 7 0x203210142153211310143053201 (.L 14 0x50c01420c10020c00c60810050c00060c00050800051800021800050c00020c00040c0002000001000 3 5) = true ∧
    ckA 5 0 0 2 9 1 11 1 15 0x421931003210020243094310421021013101420132014300320002034200 (.X 19 0xb38000930000234000b34000c34000b14000c20000b2800070400090400060400080400071000061000051000020c00010c0002000001000 4 5 12 (.L 13 0x10c00010000090400080400020c000200000930000c20000234000c34000b34000b140005100 3 1) (.L 5 0x7040006040007100006100005100 1 7)) = true ∧
    ckA 5 0 0 2 8 0 10 0 7 0x202210042143210310032004304 (.L 14 0x20c00c50810020c00c60810050c00060c00050800051800021800050c00040c00020c0002040001000 3 2) = true ∧
    ckA 5 0 0 2 8 1 10 1 16 0x4308431042183210310002022100020332004200420143013201310142113211 (.X 20 0xe30000f20000e20000834000808000528000128000428000c2c000a2c000b1c000a2400072400081800071800050c00020c00040c0002000001000 6 7 12 (.L 15 0xa2c000528000428000128000c2c00050c00040c000100000e3000020c000200000e200008080008180007180 11 10) (.L 5 0xa2c000a24000b1c0007240007180 11 10)) = true ∧
    ckA 6 16 0 2 9 0 8 0 17 0x52105200520102030202210031003210421042003200430421014201310143053201 (.L 31 0xb24000920000b30001020300d40000e30000d3c00033820030000073c200718000400000b18000d40000d3c000d10000e30000b30000d08000c28000b18000718000a180003040009200007140006140004000003000002000001000 9 11) = true ∧
    ckA 6 16 0 2 9 1 8 1 22 0x4210420031005201321043105308520053105210020332002100321142115309020252113101210142013201 (.X 22 0x114c00054c00115400142800132800054800032000114000032c000f2c00022c000e2c000d2c000c2c000524000a2400081c0005180005100003000002000001000 7 8 13 (.L 12 0x54c000524001328000a24001428000e50300e2c00032c00022c00032000022000081c0 19 5) (.X 3 0x51000071020081c0 0 1 12 (.L 15 0xc2c000d2c000e2c00153020115400103420114000143820142800114c00132800054c0005480001482001000 11 12) (.L 5 0x32c00022c0003000002000001000 11 3))) = true ∧
    ckA 6 16 0 2 9 0 11 0 7 0x3211421521010203310132014305 (.L 14 0x60c01820c10060801840810060c00040c00061000060800040800061400040c00020c0002040001000 3 6) = true ∧
    ckA 6 16 0 2 9 1 11 1 20 0x43005210530031015201521953092101520042100202310032014201321043100203531032004200 (.X 19 0x14c000348000344000340000740000f24000e24000d2400033000073000032c000a140001200009200005200007180005100003080001000 6 7 13 (.L 5 0x3400003300007400007300007180 16 3) (.L 18 0x34400032c00034800030800134420014c00002c200100000a48200a14000408200510000120000520000920000f2400063c2007180 17 3)) = true ∧
    ckA 6 16 0 2 8 0 10 0 7 0x202210042143210310043043200 (.L 14 0x20c00c50810020c00c60810050c00060c00050800051800021800050c00020c00040c0002000001000 3 2) = true ∧
    ckA 6 16 0 2 8 1 10 1 21 0x431032105200430142015310521832015211520131010202530131002100420032003211421102035308 (.X 20 0x72400062400074c00144c000148000d44000d4000013c000138000128000d2800093000092c000a0c0009200007100006100005100003080001000 4 5 13 (.L 5 0x7240006240007100006100005100 9 7) (.L 20 0x72400092000092c00093000074c001120200d4400102c200d4000023020030800144c000d28000a0c000f5030013c0001280001480005482005100 9 7)) = true ∧
    ckA 5 0 0 3 5 0 4 0 14 0x31002300430123014300310141012405231003034310030241002404 (.L 21 0x40c00091000050c000c2400053400040c000c34000234000534000c2400022c000b2800082800091000081000071000071800050c00040c0002040001000 3 4) = true ∧
    ckA 5 0 0 3 5 1 4 1 14 0x3034101241143114300240824094301431031002310030224104100 (.L 22 0x21000040c00020000010000050400050c000200000534000c34000934000c2c000b2800022800021000050400092000021800071800050c00040c0002000001000 4 2) = true ∧
    ckA 5 0 0 3 5 0 7 0 11 0x41002400430003033101231541012405230003023100 (.L 13 0x200000100000128000a2400022000092000072000071800071000061400040c0002000001000 0 2) = true ∧
    ckA 5 0 0 3 5 1 7 1 11 0x24104310410003020303240043004301240943112319 (.L 14 0x918000610000510000928000a2000091800081400081c00011c00070c0006100005100003080001000 6 9) = true ∧
    ckA 5 0 0 3 4 0 6 0 11 0x31012301430124010303410123143100030224044100 (.L 14 0x61400062800071400092800062800092000072000022000071400061400020c00040c0002000001000 5 6) = true ∧
    ckA 5 0 0 3 4 1 6 1 11 0x24112401410103034300240843014311030243102318 (.L 13 0x408000308000a0c000a2000042400082400081c0007040007180006140004080003080001000 2 4) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_001_9e_8e : ckA 5 0 0 2 9 0 8 0 14 0x2023100210021010203310142103210420132014305420032004304 (.L 29 0x718000724000b18000224000d2c000204000d14000b04000510000d14000d2c000a10000c34000d2c000724000224000928000c04000204000b04000a1000051000092000042000071800050c00040c0002000001000 6 7) = true := g_0.1
lemma c_001_9l_8l : ckA 5 0 0 2 9 1 8 1 17 0x43094310421043082100020342000202321032003100421132113101420121013201 (.X 22 0x914000940000f20000e2000090800032c000f2c000e2c000d2c00012c000930000730000728000b280009180008180007180003100005100003000002000001000 4 5 13 (.X 2 0x9140005100 0 2 13 (.L 11 0xf2c000e2c000b28000f20000e200007280008180007180009180009080002000 11 15) (.L 5 0x32c00012c0003000001000002000 11 3)) (.L 11 0x930000918000730000718000728000b2800032c00012c0003100001100005100 12 9)) = true := g_0.2.1
lemma c_001_9e_11e : ckA 5 0 0 2 9 0 11 0 7 0x203210142153211310143053201 (.L 14 0x50c01420c10020c00c60810050c00060c00050800051800021800050c00020c00040c0002000001000 3 5) = true := g_0.2.2.1
lemma c_001_9l_11l : ckA 5 0 0 2 9 1 11 1 15 0x421931003210020243094310421021013101420132014300320002034200 (.X 19 0xb38000930000234000b34000c34000b14000c20000b2800070400090400060400080400071000061000051000020c00010c0002000001000 4 5 12 (.L 13 0x10c00010000090400080400020c000200000930000c20000234000c34000b34000b140005100 3 1) (.L 5 0x7040006040007100006100005100 1 7)) = true := g_0.2.2.2.1
lemma c_001_8e_10e : ckA 5 0 0 2 8 0 10 0 7 0x202210042143210310032004304 (.L 14 0x20c00c50810020c00c60810050c00060c00050800051800021800050c00040c00020c0002040001000 3 2) = true := g_0.2.2.2.2.1
lemma c_001_8l_10l : ckA 5 0 0 2 8 1 10 1 16 0x4308431042183210310002022100020332004200420143013201310142113211 (.X 20 0xe30000f20000e20000834000808000528000128000428000c2c000a2c000b1c000a2400072400081800071800050c00020c00040c0002000001000 6 7 12 (.L 15 0xa2c000528000428000128000c2c00050c00040c000100000e3000020c000200000e200008080008180007180 11 10) (.L 5 0xa2c000a24000b1c0007240007180 11 10)) = true := g_0.2.2.2.2.2.1
lemma c_002_9e_8e : ckA 6 16 0 2 9 0 8 0 17 0x52105200520102030202210031003210421042003200430421014201310143053201 (.L 31 0xb24000920000b30001020300d40000e30000d3c00033820030000073c200718000400000b18000d40000d3c000d10000e30000b30000d08000c28000b18000718000a180003040009200007140006140004000003000002000001000 9 11) = true := g_0.2.2.2.2.2.2.1
lemma c_002_9l_8l : ckA 6 16 0 2 9 1 8 1 22 0x4210420031005201321043105308520053105210020332002100321142115309020252113101210142013201 (.X 22 0x114c00054c00115400142800132800054800032000114000032c000f2c00022c000e2c000d2c000c2c000524000a2400081c0005180005100003000002000001000 7 8 13 (.L 12 0x54c000524001328000a24001428000e50300e2c00032c00022c00032000022000081c0 19 5) (.X 3 0x51000071020081c0 0 1 12 (.L 15 0xc2c000d2c000e2c00153020115400103420114000143820142800114c00132800054c0005480001482001000 11 12) (.L 5 0x32c00022c0003000002000001000 11 3))) = true := g_0.2.2.2.2.2.2.2.1
lemma c_002_9e_11e : ckA 6 16 0 2 9 0 11 0 7 0x3211421521010203310132014305 (.L 14 0x60c01820c10060801840810060c00040c00061000060800040800061400040c00020c0002040001000 3 6) = true := g_0.2.2.2.2.2.2.2.2.1
lemma c_002_9l_11l : ckA 6 16 0 2 9 1 11 1 20 0x43005210530031015201521953092101520042100202310032014201321043100203531032004200 (.X 19 0x14c000348000344000340000740000f24000e24000d2400033000073000032c000a140001200009200005200007180005100003080001000 6 7 13 (.L 5 0x3400003300007400007300007180 16 3) (.L 18 0x34400032c00034800030800134420014c00002c200100000a48200a14000408200510000120000520000920000f2400063c2007180 17 3)) = true := g_0.2.2.2.2.2.2.2.2.2.1
lemma c_002_8e_10e : ckA 6 16 0 2 8 0 10 0 7 0x202210042143210310043043200 (.L 14 0x20c00c50810020c00c60810050c00060c00050800051800021800050c00020c00040c0002000001000 3 2) = true := g_0.2.2.2.2.2.2.2.2.2.2.1
lemma c_002_8l_10l : ckA 6 16 0 2 8 1 10 1 21 0x431032105200430142015310521832015211520131010202530131002100420032003211421102035308 (.X 20 0x72400062400074c00144c000148000d44000d4000013c000138000128000d2800093000092c000a0c0009200007100006100005100003080001000 4 5 13 (.L 5 0x7240006240007100006100005100 9 7) (.L 20 0x72400092000092c00093000074c001120200d4400102c200d4000023020030800144c000d28000a0c000f5030013c0001280001480005482005100 9 7)) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_5e_4e : ckA 5 0 0 3 5 0 4 0 14 0x31002300430123014300310141012405231003034310030241002404 (.L 21 0x40c00091000050c000c2400053400040c000c34000234000534000c2400022c000b2800082800091000081000071000071800050c00040c0002040001000 3 4) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_5l_4l : ckA 5 0 0 3 5 1 4 1 14 0x3034101241143114300240824094301431031002310030224104100 (.L 22 0x21000040c00020000010000050400050c000200000534000c34000934000c2c000b2800022800021000050400092000021800071800050c00040c0002000001000 4 2) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_5e_7e : ckA 5 0 0 3 5 0 7 0 11 0x41002400430003033101231541012405230003023100 (.L 13 0x200000100000128000a2400022000092000072000071800071000061400040c0002000001000 0 2) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_5l_7l : ckA 5 0 0 3 5 1 7 1 11 0x24104310410003020303240043004301240943112319 (.L 14 0x918000610000510000928000a2000091800081400081c00011c00070c0006100005100003080001000 6 9) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_4e_6e : ckA 5 0 0 3 4 0 6 0 11 0x31012301430124010303410123143100030224044100 (.L 14 0x61400062800071400092800062800092000072000022000071400061400020c00040c0002000001000 5 6) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_010_4l_6l : ckA 5 0 0 3 4 1 6 1 11 0x24112401410103034300240843014311030243102318 (.L 13 0x408000308000a0c000a2000042400082400081c0007040007180006140004080003080001000 2 4) = true := g_0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_1 :
    ckA 6 0 0 3 5 0 4 0 17 0x43002300530031004100240403024301530153102310431023013101030324054101 (.L 27 0x714000708000614000e08000634001038000d28000a2000092000103c001038000f34000634000708000e08000d28000c28000c2c000424000a2000092000071400061400040c00020c0002000001000 5 7) = true ∧
    ckA 6 0 0 3 5 1 4 1 21 0x431153110302531054103100231041004310241054005300430024085401530124094301241103034101 (.X 27 0x123c00010000140800144c001104000d4800134800121800121400123c000140001130001030000f38000c38000d2c000c2c00012800082800012400082400081c00060c00050c00040c0002000001000 11 12 9 (.L 5 0x1104000140001130001030000c2c0 1 17) (.L 13 0x100001104000200001130001408000c3800144c000f3800134800123c000d48000d2c000c2c0 0 1)) = true ∧
    ckA 6 0 0 3 5 0 7 0 12 0x240043005300410124052300030323153101410031000302 (.L 16 0x100000200000604000b08000a18000a2c000b08000a2400091400052000081c00060400050c00040c0002000001000 0 1) = true ∧
    ckA 6 0 0 3 5 1 7 1 20 0x3025310540024005300430054015301410043102410030354115311410123194311241143012409 (.L 39 0x81400112000083c000848000508001138000f38001228000308001038000a2400070c000b40000b2400074c00132c001120001334000848001330001318000b4000083c001228001138001038000f38000d04000c04000b24000a2400081400070c00060c00040c0005080004080003080001000 5 8) = true ∧
    ckA 6 0 0 3 4 0 6 0 12 0x240141010303310123014301530131002314030224044100 (.L 13 0xa24000b28000b18000824000a2400081c00061c00061400021400021000040c0002000001000 9 10) = true ∧
    ckA 6 0 0 3 4 1 6 1 20 0x24114311410143012401530053015401531103035400430024080302410054105310231824104310 (.L 37 0xd18000c18000614000d40001030000114000b1800103c00010000122c00113c00040000124c001344001128000d4000103000122c00113c00103c000a10000a38000838000d18000c18000b18000a0c000a2400082400081c0002040006140001140004000003000002000001000 6 13) = true ∧
    ckA 6 0 0 3 9 0 8 0 19 0x4100310103035310431023010302231041012401310024005404530023004300430153015405 (.L 39 0xf38000f40000b38001014000b2000050c000c2000040c000c04000204000b20000810000c04000d08001014000c2000040c000c4800121c001134001140000f40000a40000f38000b38000d08000204000c20000b20000614000a2400022400081000070c00060c00050c00040c0002000001000 14 15) = true ∧
    ckA 6 0 0 3 9 1 8 1 24 0x310154092410410023015301430124014101241143110302531154083100231024002300530043004310030354105310 (.X 31 0xf0800030400020400035400135c00025c001630000930000750001550000c50000c48001344001244000f40001140000918000f38000d38000d2c000c2c0002280002140003200009200007100006100005100003000002000001000 0 3 16 (.X 3 0x400c1002000003000 4 5 15 (.L 7 0xc500009300007500009180007100006100005100 20 12) (.L 16 0xc48000c2c000c50001244000d2c001550001140000d38000354000f40000f38000304000f080002040002140005100 18 12)) (.L 15 0x25c000f0800135c000f40001344001140001244000c48000c500009300015500009200003540003200003000 23 2)) = true ∧
    ckA 6 0 0 3 9 0 11 0 16 0x4100240043005300410124015405430103033101231153154311230003023100 (.L 22 0x100000f04000200000e3c000234000e34000e3c000f04000c34000234000e34000c1c000b1c000b28000a2000092000071800051800050c00040c0002000001000 0 1) = true ∧
    ckA 6 0 0 3 9 1 11 1 19 0x4100530024005400430031010303410124012301530143015310541024104310531903025409 (.X 23 0xd30000c44000148001048000c18000c3c000c14001210001138001038000f38000d24000120000a2c000c2c000a1c00091c00081c00060c00050c00040c0001080001000 7 8 15 (.L 15 0xc44000c3c000c18000c14001138000f3800060c00050c00103800040c00104800121000014800012000081c0 17 12) (.L 7 0xc2c000d30000a2c000d24000a1c00091c00081c0 11 12)) = true ∧
    ckA 6 0 0 3 8 0 10 0 16 0x302530124014100240043012301430054043101410103033100231043105314 (.L 24 0x510000610000534000624000a34000a24000e28000f38000f30000f38000f0c000e28000a34000534000c2c00082c000624000a2400081c0006100005100003080001080001000 4 5) = true ∧
    ckA 6 0 0 3 8 1 10 1 21 0x241153014100431153112410431054105408310041012401430103025401030353182400230053004300 (.X 25 0x1320000a5000115000131c000b1c00034800074800123c001140000740000d38000f38000a14000d14000c14000b08000824000a240008180007180005040005100003000002000001000 0 1 16 (.L 7 0x748000b1c000348000b080003000002000001000 18 7) (.L 18 0x74000131c00071800074800114000132000081800123c001150000824000f38000a50000a24000d38000a14000d140005040001000 16 7)) = true ∧
    ckA 6 0 0 3 5 0 9 1 19 0x4301230124105301410054090302310153100303410124054310310023102400230053004300 (.X 25 0xe30000c14000f3000123c000a18000640001244000b44000338001038000f30000e30000d30000214000c14000b24000a2400012400082400081c0006100005100003000002000001000 0 1 15 (.L 7 0xe30000c140003380002140003000002000001000 12 14) (.L 10 0xe30000c14001038000510000640000610000a18000a240001240001000 12 14)) = true ∧
    ckA 6 0 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true ∧
    ckA 7 32 0 3 5 0 4 0 20 0x24046310410063010302630023002301310143005300531003034301530141012405310043102310 (.L 33 0x73800121c000938200a24000848200120000a3400010000023400020000023c00113c00103c00054020061400134400121c00023c00113c00103c000c18000738000a34000234000c2c00072c000a2400012000071000061400040c0002000001000 14 7) = true ∧
    ckA 7 32 0 3 5 1 4 1 28 0x6410631053106311410024103100231053114310541043110302630153016401540124094301640054006300530003032411410143002408 (.X 32 0x153c000f5c000408001b1000046800194800183c000c3c00153c000f5c00125800175800155000125000134000124400100c000420000418000f38000d38200d24000b30200b24000a240007202007040005182005040004080003080001000 23 15 12 (.L 13 0x40800046800030800196820194800100c00125000134000155000184c30183c00153c000f5c0 2 4) (.L 9 0x468001b1000196820194800116c201244001258001758000f5c0 26 4)) = true ∧
    ckA 7 32 0 3 5 0 7 0 13 0x2400410003023100430023005300630023153101030341012405 (.L 17 0x91c00092800081c000b28000b30000c20000818000b2800092800091c00081c00051830050800020c00040c0002040001000 7 9) = true ∧
    ckA 7 32 0 3 5 1 7 1 27 0x630064006411030363105400530041010302631153115411231924114311241064015401630153012409430143004100240043105310 (.L 47 0x1758001764001a5c00174c000058200100001564201510001468201410001334000b04000408000d3000032c000308000f3000120c001a5c00176400183c301848000a4800174c00175800124400151000141000120c001334000e3400032c001220001044201030000f30000e30000d30000b040009282009140007202007140006140004080003080001000 22 23) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_011_5e_4e : ckA 6 0 0 3 5 0 4 0 17 0x43002300530031004100240403024301530153102310431023013101030324054101 (.L 27 0x714000708000614000e08000634001038000d28000a2000092000103c001038000f34000634000708000e08000d28000c28000c2c000424000a2000092000071400061400040c00020c0002000001000 5 7) = true := g_1.1
lemma c_011_5l_4l : ckA 6 0 0 3 5 1 4 1 21 0x431153110302531054103100231041004310241054005300430024085401530124094301241103034101 (.X 27 0x123c00010000140800144c001104000d4800134800121800121400123c000140001130001030000f38000c38000d2c000c2c00012800082800012400082400081c00060c00050c00040c0002000001000 11 12 9 (.L 5 0x1104000140001130001030000c2c0 1 17) (.L 13 0x100001104000200001130001408000c3800144c000f3800134800123c000d48000d2c000c2c0 0 1)) = true := g_1.2.1
lemma c_011_5e_7e : ckA 6 0 0 3 5 0 7 0 12 0x240043005300410124052300030323153101410031000302 (.L 16 0x100000200000604000b08000a18000a2c000b08000a2400091400052000081c00060400050c00040c0002000001000 0 1) = true := g_1.2.2.1
lemma c_011_5l_7l : ckA 6 0 0 3 5 1 7 1 20 0x3025310540024005300430054015301410043102410030354115311410123194311241143012409 (.L 39 0x81400112000083c000848000508001138000f38001228000308001038000a2400070c000b40000b2400074c00132c001120001334000848001330001318000b4000083c001228001138001038000f38000d04000c04000b24000a2400081400070c00060c00040c0005080004080003080001000 5 8) = true := g_1.2.2.2.1
lemma c_011_4e_6e : ckA 6 0 0 3 4 0 6 0 12 0x240141010303310123014301530131002314030224044100 (.L 13 0xa24000b28000b18000824000a2400081c00061c00061400021400021000040c0002000001000 9 10) = true := g_1.2.2.2.2.1
lemma c_011_4l_6l : ckA 6 0 0 3 4 1 6 1 20 0x24114311410143012401530053015401531103035400430024080302410054105310231824104310 (.L 37 0xd18000c18000614000d40001030000114000b1800103c00010000122c00113c00040000124c001344001128000d4000103000122c00113c00103c000a10000a38000838000d18000c18000b18000a0c000a2400082400081c0002040006140001140004000003000002000001000 6 13) = true := g_1.2.2.2.2.2.1
lemma c_011_9e_8e : ckA 6 0 0 3 9 0 8 0 19 0x4100310103035310431023010302231041012401310024005404530023004300430153015405 (.L 39 0xf38000f40000b38001014000b2000050c000c2000040c000c04000204000b20000810000c04000d08001014000c2000040c000c4800121c001134001140000f40000a40000f38000b38000d08000204000c20000b20000614000a2400022400081000070c00060c00050c00040c0002000001000 14 15) = true := g_1.2.2.2.2.2.2.1
lemma c_011_9l_8l : ckA 6 0 0 3 9 1 8 1 24 0x310154092410410023015301430124014101241143110302531154083100231024002300530043004310030354105310 (.X 31 0xf0800030400020400035400135c00025c001630000930000750001550000c50000c48001344001244000f40001140000918000f38000d38000d2c000c2c0002280002140003200009200007100006100005100003000002000001000 0 3 16 (.X 3 0x400c1002000003000 4 5 15 (.L 7 0xc500009300007500009180007100006100005100 20 12) (.L 16 0xc48000c2c000c50001244000d2c001550001140000d38000354000f40000f38000304000f080002040002140005100 18 12)) (.L 15 0x25c000f0800135c000f40001344001140001244000c48000c500009300015500009200003540003200003000 23 2)) = true := g_1.2.2.2.2.2.2.2.1
lemma c_011_9e_11e : ckA 6 0 0 3 9 0 11 0 16 0x4100240043005300410124015405430103033101231153154311230003023100 (.L 22 0x100000f04000200000e3c000234000e34000e3c000f04000c34000234000e34000c1c000b1c000b28000a2000092000071800051800050c00040c0002000001000 0 1) = true := g_1.2.2.2.2.2.2.2.2.1
lemma c_011_9l_11l : ckA 6 0 0 3 9 1 11 1 19 0x4100530024005400430031010303410124012301530143015310541024104310531903025409 (.X 23 0xd30000c44000148001048000c18000c3c000c14001210001138001038000f38000d24000120000a2c000c2c000a1c00091c00081c00060c00050c00040c0001080001000 7 8 15 (.L 15 0xc44000c3c000c18000c14001138000f3800060c00050c00103800040c00104800121000014800012000081c0 17 12) (.L 7 0xc2c000d30000a2c000d24000a1c00091c00081c0 11 12)) = true := g_1.2.2.2.2.2.2.2.2.2.1
lemma c_011_8e_10e : ckA 6 0 0 3 8 0 10 0 16 0x302530124014100240043012301430054043101410103033100231043105314 (.L 24 0x510000610000534000624000a34000a24000e28000f38000f30000f38000f0c000e28000a34000534000c2c00082c000624000a2400081c0006100005100003080001080001000 4 5) = true := g_1.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_8l_10l : ckA 6 0 0 3 8 1 10 1 21 0x241153014100431153112410431054105408310041012401430103025401030353182400230053004300 (.X 25 0x1320000a5000115000131c000b1c00034800074800123c001140000740000d38000f38000a14000d14000c14000b08000824000a240008180007180005040005100003000002000001000 0 1 16 (.L 7 0x748000b1c000348000b080003000002000001000 18 7) (.L 18 0x74000131c00071800074800114000132000081800123c001150000824000f38000a50000a24000d38000a14000d140005040001000 16 7)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_5e_9l : ckA 6 0 0 3 5 0 9 1 19 0x4301230124105301410054090302310153100303410124054310310023102400230053004300 (.X 25 0xe30000c14000f3000123c000a18000640001244000b44000338001038000f30000e30000d30000214000c14000b24000a2400012400082400081c0006100005100003000002000001000 0 1 15 (.L 7 0xe30000c140003380002140003000002000001000 12 14) (.L 10 0xe30000c14001038000510000640000610000a18000a240001240001000 12 14)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_011_5l_9e : ckA 6 0 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_012_5e_4e : ckA 7 32 0 3 5 0 4 0 20 0x24046310410063010302630023002301310143005300531003034301530141012405310043102310 (.L 33 0x73800121c000938200a24000848200120000a3400010000023400020000023c00113c00103c00054020061400134400121c00023c00113c00103c000c18000738000a34000234000c2c00072c000a2400012000071000061400040c0002000001000 14 7) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_012_5l_4l : ckA 7 32 0 3 5 1 4 1 28 0x6410631053106311410024103100231053114310541043110302630153016401540124094301640054006300530003032411410143002408 (.X 32 0x153c000f5c000408001b1000046800194800183c000c3c00153c000f5c00125800175800155000125000134000124400100c000420000418000f38000d38200d24000b30200b24000a240007202007040005182005040004080003080001000 23 15 12 (.L 13 0x40800046800030800196820194800100c00125000134000155000184c30183c00153c000f5c0 2 4) (.L 9 0x468001b1000196820194800116c201244001258001758000f5c0 26 4)) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_012_5e_7e : ckA 7 32 0 3 5 0 7 0 13 0x2400410003023100430023005300630023153101030341012405 (.L 17 0x91c00092800081c000b28000b30000c20000818000b2800092800091c00081c00051830050800020c00040c0002040001000 7 9) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_012_5l_7l : ckA 7 32 0 3 5 1 7 1 27 0x630064006411030363105400530041010302631153115411231924114311241064015401630153012409430143004100240043105310 (.L 47 0x1758001764001a5c00174c000058200100001564201510001468201410001334000b04000408000d3000032c000308000f3000120c001a5c00176400183c301848000a4800174c00175800124400151000141000120c001334000e3400032c001220001044201030000f30000e30000d30000b040009282009140007202007140006140004080003080001000 22 23) = true := g_1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_2 :
    ckA 7 32 0 3 4 0 6 0 13 0x4301530163012301310103032401410123143100030224044100 (.L 17 0x720000920000714000614000630000930000b30000a2c30022800072000092000071400061400020c00040c0002000001000 8 7) = true ∧
    ckA 7 32 0 3 4 1 6 1 27 0x540141006301641024016401030263115410631053105311410143112411030363005300640054002408430024104310231843015301 (.L 43 0x146400144c001910000f4c200d3c00146000040c000d3000006020010000120c000e30001454001a54201a04001604001464001910001460001748300b5c001638000b38000b44001454000b2800144c00040c00120c00104420100c000d3c000e30000d30000b200009282009140007202007140006140004080003080001000 25 20) = true ∧
    ckA 7 32 0 3 9 0 8 0 22 0x3100231043105310630031016310410003026301540423002400530043000303410123012401530143015405 (.L 43 0xf1800111800123c20134800084420081c00144c000a1c001454000a54000d54000d30000230200204000e34000e24000404000a1c00091c000e34001454000d54000a5400144c000440001348001118001018000f18000e24000b20000d30000b1c000a1c00091c00081c0006140003140004040003040002040002000001000 6 15) = true ∧
    ckA 7 32 0 3 9 1 8 1 29 0x53115301410024102401431124114301230164106310410164083101640931002310631103026301541043105310240053002300430003036300 (.X 31 0x1770000568001968001b54001a2800081c00191c000334000a34001160001560001758001158000f50001550001304001204001104001004000f04000a38000730000d30000a2c000a240008180007180005080004080003080001000 6 7 15 (.X 4 0x2061c1012040006482007180 2 4 16 (.L 7 0x1a28000a340005680003340005080003080004080 10 26) (.L 20 0x1a28000a24000a2c001968001b24201b54001c2c20177000191c00156000175800081c0011600011580013203013040011040001000004002004080 10 26)) (.L 16 0x1104000f04001160000f50001560001550001b5400096c300a24001a28000a34001968000d3000191c0007300007180 1 17)) = true ∧
    ckA 7 32 0 3 9 0 11 0 17 0x53003101231103036300410143115315240154054301410024000302430031002300 (.L 25 0x314000304000510000100000210000200001008000c40300d30001008000d2c000d3c000f38000a38000d30000b20000a240008180007180003140002100005100003040002000001000 5 3) = true ∧
    ckA 7 32 0 3 9 1 11 1 24 0x631063016319640964006300540064102301310103032401410103022400241041004300530054104301530143105310 (.X 23 0x1734001628000a54000c0c000a50000d4c000120000d4800111800091800033c000d40000d38000f38000d2c000c2c000a1c00091c00081c0006140001100003080001000 2 3 15 (.L 7 0xd2c000d38000c2c000f38000c0c00033c0003080 11 13) (.L 20 0xd4c000d48000d4000173400114c20111800054820061400044020011000005c20010000091800012000091c00081c000a1c0016280002582003080 19 13)) = true ∧
    ckA 7 32 0 3 8 0 10 0 17 0x63013100231031015301230143010302410024010303410143105314240054044300 (.L 24 0x614000d18000714000d2c000728000b28000c2800103030094000093c000f38000438000d18000d2c000c28000728000b2800092000022000071400061400040c0002000001000 5 6) = true ∧
    ckA 7 32 0 3 8 1 10 1 26 0x63116301630064106408631803032411310041012400230054105301540124014301431153114300530003026401410043102410 (.X 25 0x191000046000174c00164c001354001350000848001340001240000408000f08000444000e44001028000f18000e18000d04000c24000b24000a2400081c00061400040c0002000001000 5 6 15 (.L 23 0x40800191000046000040c00020000076420081c000c60200c24000b0c200b24000100000848000a24000d0400124000102800163430164c00134000174c00055c2006140 2 4) (.L 7 0x408000444000f08000e44000f18000e180006140 2 4)) = true ∧
    ckA 7 32 0 3 5 0 9 1 22 0x6409231063006310310053014301630124100302410053002300240043004310531023013101030324054101 (.X 26 0xc2c001130000c38001530001130001150000d1800141800130800024800112400103820103c00043c000c38000d2c000c2c00082c000a1c00091c00081c00061400040c00020c0002000001000 5 6 15 (.L 12 0x1130000c2c00112400082c00091c00081c000a1c0013283013080002480005482006140 12 17) (.L 7 0xc2c001130000d2c001150000d180014180006140 11 12)) = true ∧
    ckA 7 32 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true ∧
    ckA 6 4 0 4 5 0 4 0 17 0x34002400241054004100510025040402540134105410340124014101040325055101 (.L 21 0x218000718000d08000d40000f40200f30000e1c200e30000d08000c24000b24000b2800092000081400071800021800041420040c00020c0002000001000 6 2) = true ∧
    ckA 6 4 0 4 5 1 4 1 17 0x24105400350851014100251135115411040235095401040335103410541051002510 (.L 25 0x120000c2000010000103000040030040800034030030800050800053c001030000f38000534000d2c000c20000120000a2c300a240008240008180007180005080004080003080001000 8 1) = true ∧
    ckA 6 4 0 4 5 0 7 0 13 0x3500410024003400540004035101250541012415250004025100 (.L 15 0x200000100000b04000c08300830000b2800092830082400081c00061c00041c00061400040c0002000001000 0 2) = true ∧
    ckA 6 4 0 4 5 1 7 1 13 0x403541035102510250051005400350035095401040234195411 (.L 15 0x61400081420081c000c18000c2c000a2c00092820091c00021c00081c00061400020c00040c0002000001000 5 6) = true ∧
    ckA 6 4 0 4 4 0 6 0 13 0x4101240134013501540124144100040351012501040225045100 (.L 16 0xc1400051000040c000b30000c14000a2c300a2000090c30092000022000021800071800051000040c0002000001000 5 12) = true ∧
    ckA 6 4 0 4 4 1 6 1 13 0x5401350125012511510104035410341835110402541154003508 (.L 16 0x308000c0c000408000c2c000c0c000a2c20082800091020082400081c00011c00061c0006140004080003080001000 2 3) = true ∧
    ckA 7 4 0 4 5 0 4 0 20 0x24002410240164004101540134016401410064105400340054103410040225045100040351012505 (.L 32 0x718000a1c001218200b48000a08000b14001008000c14001024000c38000920000e34000c3800132020132c000b48001134200f44001024001008000f08000a08000e34000c14000b14000a1c00092000071800050c00040c0002040001000 6 7) = true ∧
    ckA 7 4 0 4 5 1 4 1 24 0x410024106411541135115100251065010402640154013509251151016500640035085400040334106410351065105410 (.X 28 0x50c00052800050400123c000f5c001758000f5400155000144c000f4000091400081400124400050c001034000f38000d38000d30000b280005280009180008180007180005040004000003000002000001000 0 2 12 (.L 16 0x50c000528000300000b2800040000132c30144c001610201758001550000f5c000f5400123c0012440002443002000 3 5) (.L 5 0x50c0005040003000001000002000 3 5)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_012_4e_6e : ckA 7 32 0 3 4 0 6 0 13 0x4301530163012301310103032401410123143100030224044100 (.L 17 0x720000920000714000614000630000930000b30000a2c30022800072000092000071400061400020c00040c0002000001000 8 7) = true := g_2.1
lemma c_012_4l_6l : ckA 7 32 0 3 4 1 6 1 27 0x540141006301641024016401030263115410631053105311410143112411030363005300640054002408430024104310231843015301 (.L 43 0x146400144c001910000f4c200d3c00146000040c000d3000006020010000120c000e30001454001a54201a04001604001464001910001460001748300b5c001638000b38000b44001454000b2800144c00040c00120c00104420100c000d3c000e30000d30000b200009282009140007202007140006140004080003080001000 25 20) = true := g_2.2.1
lemma c_012_9e_8e : ckA 7 32 0 3 9 0 8 0 22 0x3100231043105310630031016310410003026301540423002400530043000303410123012401530143015405 (.L 43 0xf1800111800123c20134800084420081c00144c000a1c001454000a54000d54000d30000230200204000e34000e24000404000a1c00091c000e34001454000d54000a5400144c000440001348001118001018000f18000e24000b20000d30000b1c000a1c00091c00081c0006140003140004040003040002040002000001000 6 15) = true := g_2.2.2.1
lemma c_012_9l_8l : ckA 7 32 0 3 9 1 8 1 29 0x53115301410024102401431124114301230164106310410164083101640931002310631103026301541043105310240053002300430003036300 (.X 31 0x1770000568001968001b54001a2800081c00191c000334000a34001160001560001758001158000f50001550001304001204001104001004000f04000a38000730000d30000a2c000a240008180007180005080004080003080001000 6 7 15 (.X 4 0x2061c1012040006482007180 2 4 16 (.L 7 0x1a28000a340005680003340005080003080004080 10 26) (.L 20 0x1a28000a24000a2c001968001b24201b54001c2c20177000191c00156000175800081c0011600011580013203013040011040001000004002004080 10 26)) (.L 16 0x1104000f04001160000f50001560001550001b5400096c300a24001a28000a34001968000d3000191c0007300007180 1 17)) = true := g_2.2.2.2.1
lemma c_012_9e_11e : ckA 7 32 0 3 9 0 11 0 17 0x53003101231103036300410143115315240154054301410024000302430031002300 (.L 25 0x314000304000510000100000210000200001008000c40300d30001008000d2c000d3c000f38000a38000d30000b20000a240008180007180003140002100005100003040002000001000 5 3) = true := g_2.2.2.2.2.1
lemma c_012_9l_11l : ckA 7 32 0 3 9 1 11 1 24 0x631063016319640964006300540064102301310103032401410103022400241041004300530054104301530143105310 (.X 23 0x1734001628000a54000c0c000a50000d4c000120000d4800111800091800033c000d40000d38000f38000d2c000c2c000a1c00091c00081c0006140001100003080001000 2 3 15 (.L 7 0xd2c000d38000c2c000f38000c0c00033c0003080 11 13) (.L 20 0xd4c000d48000d4000173400114c20111800054820061400044020011000005c20010000091800012000091c00081c000a1c0016280002582003080 19 13)) = true := g_2.2.2.2.2.2.1
lemma c_012_8e_10e : ckA 7 32 0 3 8 0 10 0 17 0x63013100231031015301230143010302410024010303410143105314240054044300 (.L 24 0x614000d18000714000d2c000728000b28000c2800103030094000093c000f38000438000d18000d2c000c28000728000b2800092000022000071400061400040c0002000001000 5 6) = true := g_2.2.2.2.2.2.2.1
lemma c_012_8l_10l : ckA 7 32 0 3 8 1 10 1 26 0x63116301630064106408631803032411310041012400230054105301540124014301431153114300530003026401410043102410 (.X 25 0x191000046000174c00164c001354001350000848001340001240000408000f08000444000e44001028000f18000e18000d04000c24000b24000a2400081c00061400040c0002000001000 5 6 15 (.L 23 0x40800191000046000040c00020000076420081c000c60200c24000b0c200b24000100000848000a24000d0400124000102800163430164c00134000174c00055c2006140 2 4) (.L 7 0x408000444000f08000e44000f18000e180006140 2 4)) = true := g_2.2.2.2.2.2.2.2.1
lemma c_012_5e_9l : ckA 7 32 0 3 5 0 9 1 22 0x6409231063006310310053014301630124100302410053002300240043004310531023013101030324054101 (.X 26 0xc2c001130000c38001530001130001150000d1800141800130800024800112400103820103c00043c000c38000d2c000c2c00082c000a1c00091c00081c00061400040c00020c0002000001000 5 6 15 (.L 12 0x1130000c2c00112400082c00091c00081c000a1c0013283013080002480005482006140 12 17) (.L 7 0xc2c001130000d2c001150000d180014180006140 11 12)) = true := g_2.2.2.2.2.2.2.2.2.1
lemma c_012_5l_9e : ckA 7 32 0 3 5 1 9 0 3 0x540524094301 (.L 2 0x2000001000 0 2) = true := g_2.2.2.2.2.2.2.2.2.2.1
lemma c_020_5e_4e : ckA 6 4 0 4 5 0 4 0 17 0x34002400241054004100510025040402540134105410340124014101040325055101 (.L 21 0x218000718000d08000d40000f40200f30000e1c200e30000d08000c24000b24000b2800092000081400071800021800041420040c00020c0002000001000 6 2) = true := g_2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_5l_4l : ckA 6 4 0 4 5 1 4 1 17 0x24105400350851014100251135115411040235095401040335103410541051002510 (.L 25 0x120000c2000010000103000040030040800034030030800050800053c001030000f38000534000d2c000c20000120000a2c300a240008240008180007180005080004080003080001000 8 1) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_5e_7e : ckA 6 4 0 4 5 0 7 0 13 0x3500410024003400540004035101250541012415250004025100 (.L 15 0x200000100000b04000c08300830000b2800092830082400081c00061c00041c00061400040c0002000001000 0 2) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_5l_7l : ckA 6 4 0 4 5 1 7 1 13 0x403541035102510250051005400350035095401040234195411 (.L 15 0x61400081420081c000c18000c2c000a2c00092820091c00021c00081c00061400020c00040c0002000001000 5 6) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_4e_6e : ckA 6 4 0 4 4 0 6 0 13 0x4101240134013501540124144100040351012501040225045100 (.L 16 0xc1400051000040c000b30000c14000a2c300a2000090c30092000022000021800071800051000040c0002000001000 5 12) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_020_4l_6l : ckA 6 4 0 4 4 1 6 1 13 0x5401350125012511510104035410341835110402541154003508 (.L 16 0x308000c0c000408000c2c000c0c000a2c20082800091020082400081c00011c00061c0006140004080003080001000 2 3) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_021_5e_4e : ckA 7 4 0 4 5 0 4 0 20 0x24002410240164004101540134016401410064105400340054103410040225045100040351012505 (.L 32 0x718000a1c001218200b48000a08000b14001008000c14001024000c38000920000e34000c3800132020132c000b48001134200f44001024001008000f08000a08000e34000c14000b14000a1c00092000071800050c00040c0002040001000 6 7) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_021_5l_4l : ckA 7 4 0 4 5 1 4 1 24 0x410024106411541135115100251065010402640154013509251151016500640035085400040334106410351065105410 (.X 28 0x50c00052800050400123c000f5c001758000f5400155000144c000f4000091400081400124400050c001034000f38000d38000d30000b280005280009180008180007180005040004000003000002000001000 0 2 12 (.L 16 0x50c000528000300000b2800040000132c30144c001610201758001550000f5c000f5400123c0012440002443002000 3 5) (.L 5 0x50c0005040003000001000002000 3 5)) = true := g_2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_3 :
    ckA 7 4 0 4 5 0 7 0 14 0x35003400540064002415410104032505510124004100040225005100 (.L 18 0x20c00040c000200000100000d04300b34000c10300b30000b2800072800072000092000071400061400020c00040c0002000001000 3 2) = true ∧
    ckA 7 4 0 4 5 1 7 1 23 0x25005100251035105410651164113419541135113500540025110402641051016400650004036501640135095401 (.L 42 0x71000061000051000081000072800062c00052c000848000d28300e34000c2c00134800113800163020155800144c20155000112400095400094000155800155000134800084800090c001138001038000f38000f34000e34000c2c00062c00052c0007280009080008100007100006100005100003000002000001000 4 7) = true ∧
    ckA 7 4 0 4 4 0 6 0 14 0x25013501340154016401510124010403410141002414040225045100 (.L 17 0x614000714000818000d20000c34300c28000b1c300b2800092800090800081800071400061400021000040c0002000001000 5 6) = true ∧
    ckA 7 4 0 4 4 1 6 1 23 0x25015411351164116410040365102510510035105410341865016500640035085400510125113501040254016401 (.L 42 0x238001308000f38000a0800020000154c000d3c300d30000a04000100001550000c4000010c00045020051000114000154c00160c201614001114001550000a08001308001148001124001120001230000d30001140000c40000238000f38000d2c000c2c000a0400091800081800071800051000010c0002000001000 14 2) = true ∧
    ckA 7 4 0 4 9 0 8 0 24 0x240141013500641024003401340025000402510054103410410024100403510125013501650454006400640154016505 (.L 43 0x90c00095000040c001434000444000d30001344200b4c000a30200b28000b3c00023c000204000f3800120400103800044400090c001748201758000958000950001540301510000510001434000b4c000b3c001204000204000444001038000f38000d30000b2800092000072000061c30011800050c00040c0002000001000 3 9) = true ∧
    ckA 7 4 0 4 9 1 8 1 31 0x3501250064106510241035105410341035116509650854116411350064002401410134015400340041002400040254016401040325112501510151002510 (.X 30 0x187000186c000120000a20001e1c000174001c14001014001b14000a6800186400185c00164c000854000550000848001348001130001030000538000f38000734000c2c000a240008180007180005080004080003080001000 6 7 19 (.L 9 0x508000538000308000f38001e0c301e1c000d3c3007340007180 2 5) (.X 5 0x120000a200008480008180007180 8 1 13 (.L 13 0x1014001c14001b1400103000187000186c001130001864001d442001740000642001000001200 5 16) (.L 18 0x1c1400101400050800187000103000040800185c000c2c00161030164c001a5c200a6800092c200a24001348000a200008480001200 5 28))) = true ∧
    ckA 7 4 0 4 9 0 11 0 20 0x25006400350051000402510125013501540034000403410141002400540165052411341164155411 (.L 29 0x103c000f1c00104c00071800114c30112c000a18300b2800122c00122400092000104c00122400122c00112c00103c000f1c000938000d38000c34300530000b2800032000092000071800051000020c3002000001000 15 16) = true ∧
    ckA 7 4 0 4 9 1 11 1 23 0x54003500250064196509510025102401250164006500410151010403340135010402540164013510641065105410 (.X 23 0x1634001630001654001150001118001318001218001140000b3c000e28000d24000c24000224000b24000124000a2400081400051c0006100005100003000002000001000 4 5 18 (.L 9 0xb24000a24000b3c000e2800083c30081400073830051c0005100 9 11) (.L 17 0xd24000c2400022400012400163400163000020000010000165400030000145420115000100c2011400011180006100005100 9 13)) = true ∧
    ckA 7 4 0 4 8 0 10 0 20 0x64014100241034100402510054106414350141012401540134012500350065045400250104035101 (.L 27 0x100000128000200000a24000b0830082c00072430081c00084c000f4c00084c000f48001244001044300d40000f38000638000128000d3000082c000a2400081c00051830050c00040c0002000001000 0 1) = true ∧
    ckA 7 4 0 4 8 1 10 1 26 0x24004100340065013511641154116401040225002501251135105410540135016510650851016418350054000403640051002510 (.X 25 0x1864001844001150001710000b5800115800154c00144c000b48001148001104001004000f1c000e1c000930000d30000b2800090c00080c00070c00060c0004140004080003080001000 2 4 19 (.L 21 0x1104001158001148001150000100000b58000b4800144c000d00300d30000b2800154c000930000f28200f1c000e54200e1c00090c00070c0003080004080 1 17) (.L 9 0x18440011040018640010040017643017100005403004140004080 17 24)) = true ∧
    ckA 7 4 0 4 5 0 9 1 24 0x350024102500240164104101251034002400351054006400541034103401540104032505510141005100650964010402 (.X 28 0x400000300000100000120000920000d5c000458000354000b4c00142420144800131c00121c000344000d4000043c000b38000d30000730000b280009200001200007140006140004000003000002000001000 12 13 19 (.L 12 0x300000400000344000458000e44300b38000a58300b28000b4c00131c000730000d300 0 3) (.L 9 0x30000040000035400043c001754300d5c00103c300d40000d300 0 3)) = true ∧
    ckA 7 4 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 68 0 4 5 0 4 0 23 0x74106401740064103410541024014101241024000403250551013400640054007401410004025100250454013401 (.L 35 0x1244000e48200e1400134400051000164c300c58000610000c5000151820150400085020081c00010000091c000c58001504000c5000134400124400100020103c000c3c000e14000d24200534000c28000b2800091c00081c0006100005100003100003080001000 17 18) = true ∧
    ckA 8 68 0 4 5 1 4 1 31 0x3511651034107411541164117410751074016401750165013509540104022410410051002510641004037400640075006500350854005101251154103510 (.X 33 0x1728001034001038000a0c001a78001d04000170001b40001440001a64001828000928001728000728001034001058001558201544001350201344001244001038000f38000d3000012c000a0c00082420081000061c2006100005100003080001000 0 1 13 (.L 7 0x1728001828001d5c201d04000b6020012c0001000 10 23) (.L 18 0xa0c001828000308000b6020012c001e08301a78000170001a64000f70200f38001b64301b40001038001034000d300000303001000 3 10)) = true ∧
    ckA 8 68 0 4 5 0 7 0 15 0x350034005400510025006400740025055101240004024100040324154101 (.L 19 0x40c00050c000b10000b28000e28300e30000d14300d30000c24000b10000b2800082430022000021800071800050c00040c0002000001000 3 4) = true ∧
    ckA 8 68 0 4 5 1 7 1 30 0x251035105410641075110402510025007501650174016401251174107400510154013509741164116511351134195411650064000403750054003500 (.L 49 0xe0c000308000f0c00113800100c00050820050400043c200404000844300818001a40201b68000100000918001b70001600201758001924301960001d70201774001b7000081c001b68001760001560001960001360000b6000175800145420143400124c20123400113800100c000f0c000e0c000d30000a2c200a180009180008180007180005040004040003080001000 3 14) = true ∧
    ckA 8 68 0 4 4 0 6 0 15 0x410104032401340151012501640174010402540135014100241451002504 (.L 18 0xd28000a24000424300510000e34000e30000d28000b30300b14000814000a240007203007180003180001180005100003080001000 10 13) = true ∧
    ckA 8 68 0 4 4 1 6 1 30 0x251064012511351151012501541164117500650074106410740064000403751051007411750174010402350134183510540035085410651054016501 (.L 49 0xb24000a24000c24001c2820017000002c200100000d24001630201758000120000d74001768001820201960000674300318000308000e08300f38000d74000170001b68201b64000f64001768001960001758000f54000f4c000f4400145420055000124c20120c00031c001044200540000f38000d24000c24000b24000a240001200003180007180005100003080001000 9 11) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_021_5e_7e : ckA 7 4 0 4 5 0 7 0 14 0x35003400540064002415410104032505510124004100040225005100 (.L 18 0x20c00040c000200000100000d04300b34000c10300b30000b2800072800072000092000071400061400020c00040c0002000001000 3 2) = true := g_3.1
lemma c_021_5l_7l : ckA 7 4 0 4 5 1 7 1 23 0x25005100251035105410651164113419541135113500540025110402641051016400650004036501640135095401 (.L 42 0x71000061000051000081000072800062c00052c000848000d28300e34000c2c00134800113800163020155800144c20155000112400095400094000155800155000134800084800090c001138001038000f38000f34000e34000c2c00062c00052c0007280009080008100007100006100005100003000002000001000 4 7) = true := g_3.2.1
lemma c_021_4e_6e : ckA 7 4 0 4 4 0 6 0 14 0x25013501340154016401510124010403410141002414040225045100 (.L 17 0x614000714000818000d20000c34300c28000b1c300b2800092800090800081800071400061400021000040c0002000001000 5 6) = true := g_3.2.2.1
lemma c_021_4l_6l : ckA 7 4 0 4 4 1 6 1 23 0x25015411351164116410040365102510510035105410341865016500640035085400510125113501040254016401 (.L 42 0x238001308000f38000a0800020000154c000d3c300d30000a04000100001550000c4000010c00045020051000114000154c00160c201614001114001550000a08001308001148001124001120001230000d30001140000c40000238000f38000d2c000c2c000a0400091800081800071800051000010c0002000001000 14 2) = true := g_3.2.2.2.1
lemma c_021_9e_8e : ckA 7 4 0 4 9 0 8 0 24 0x240141013500641024003401340025000402510054103410410024100403510125013501650454006400640154016505 (.L 43 0x90c00095000040c001434000444000d30001344200b4c000a30200b28000b3c00023c000204000f3800120400103800044400090c001748201758000958000950001540301510000510001434000b4c000b3c001204000204000444001038000f38000d30000b2800092000072000061c30011800050c00040c0002000001000 3 9) = true := g_3.2.2.2.2.1
lemma c_021_9l_8l : ckA 7 4 0 4 9 1 8 1 31 0x3501250064106510241035105410341035116509650854116411350064002401410134015400340041002400040254016401040325112501510151002510 (.X 30 0x187000186c000120000a20001e1c000174001c14001014001b14000a6800186400185c00164c000854000550000848001348001130001030000538000f38000734000c2c000a240008180007180005080004080003080001000 6 7 19 (.L 9 0x508000538000308000f38001e0c301e1c000d3c3007340007180 2 5) (.X 5 0x120000a200008480008180007180 8 1 13 (.L 13 0x1014001c14001b1400103000187000186c001130001864001d442001740000642001000001200 5 16) (.L 18 0x1c1400101400050800187000103000040800185c000c2c00161030164c001a5c200a6800092c200a24001348000a200008480001200 5 28))) = true := g_3.2.2.2.2.2.1
lemma c_021_9e_11e : ckA 7 4 0 4 9 0 11 0 20 0x25006400350051000402510125013501540034000403410141002400540165052411341164155411 (.L 29 0x103c000f1c00104c00071800114c30112c000a18300b2800122c00122400092000104c00122400122c00112c00103c000f1c000938000d38000c34300530000b2800032000092000071800051000020c3002000001000 15 16) = true := g_3.2.2.2.2.2.2.1
lemma c_021_9l_11l : ckA 7 4 0 4 9 1 11 1 23 0x54003500250064196509510025102401250164006500410151010403340135010402540164013510641065105410 (.X 23 0x1634001630001654001150001118001318001218001140000b3c000e28000d24000c24000224000b24000124000a2400081400051c0006100005100003000002000001000 4 5 18 (.L 9 0xb24000a24000b3c000e2800083c30081400073830051c0005100 9 11) (.L 17 0xd24000c2400022400012400163400163000020000010000165400030000145420115000100c2011400011180006100005100 9 13)) = true := g_3.2.2.2.2.2.2.2.1
lemma c_021_8e_10e : ckA 7 4 0 4 8 0 10 0 20 0x64014100241034100402510054106414350141012401540134012500350065045400250104035101 (.L 27 0x100000128000200000a24000b0830082c00072430081c00084c000f4c00084c000f48001244001044300d40000f38000638000128000d3000082c000a2400081c00051830050c00040c0002000001000 0 1) = true := g_3.2.2.2.2.2.2.2.2.1
lemma c_021_8l_10l : ckA 7 4 0 4 8 1 10 1 26 0x24004100340065013511641154116401040225002501251135105410540135016510650851016418350054000403640051002510 (.X 25 0x1864001844001150001710000b5800115800154c00144c000b48001148001104001004000f1c000e1c000930000d30000b2800090c00080c00070c00060c0004140004080003080001000 2 4 19 (.L 21 0x1104001158001148001150000100000b58000b4800144c000d00300d30000b2800154c000930000f28200f1c000e54200e1c00090c00070c0003080004080 1 17) (.L 9 0x18440011040018640010040017643017100005403004140004080 17 24)) = true := g_3.2.2.2.2.2.2.2.2.2.1
lemma c_021_5e_9l : ckA 7 4 0 4 5 0 9 1 24 0x350024102500240164104101251034002400351054006400541034103401540104032505510141005100650964010402 (.X 28 0x400000300000100000120000920000d5c000458000354000b4c00142420144800131c00121c000344000d4000043c000b38000d30000730000b280009200001200007140006140004000003000002000001000 12 13 19 (.L 12 0x300000400000344000458000e44300b38000a58300b28000b4c00131c000730000d300 0 3) (.L 9 0x30000040000035400043c001754300d5c00103c300d40000d300 0 3)) = true := g_3.2.2.2.2.2.2.2.2.2.2.1
lemma c_021_5l_9e : ckA 7 4 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_5e_4e : ckA 8 68 0 4 5 0 4 0 23 0x74106401740064103410541024014101241024000403250551013400640054007401410004025100250454013401 (.L 35 0x1244000e48200e1400134400051000164c300c58000610000c5000151820150400085020081c00010000091c000c58001504000c5000134400124400100020103c000c3c000e14000d24200534000c28000b2800091c00081c0006100005100003100003080001000 17 18) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_5l_4l : ckA 8 68 0 4 5 1 4 1 31 0x3511651034107411541164117410751074016401750165013509540104022410410051002510641004037400640075006500350854005101251154103510 (.X 33 0x1728001034001038000a0c001a78001d04000170001b40001440001a64001828000928001728000728001034001058001558201544001350201344001244001038000f38000d3000012c000a0c00082420081000061c2006100005100003080001000 0 1 13 (.L 7 0x1728001828001d5c201d04000b6020012c0001000 10 23) (.L 18 0xa0c001828000308000b6020012c001e08301a78000170001a64000f70200f38001b64301b40001038001034000d300000303001000 3 10)) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_5e_7e : ckA 8 68 0 4 5 0 7 0 15 0x350034005400510025006400740025055101240004024100040324154101 (.L 19 0x40c00050c000b10000b28000e28300e30000d14300d30000c24000b10000b2800082430022000021800071800050c00040c0002000001000 3 4) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_5l_7l : ckA 8 68 0 4 5 1 7 1 30 0x251035105410641075110402510025007501650174016401251174107400510154013509741164116511351134195411650064000403750054003500 (.L 49 0xe0c000308000f0c00113800100c00050820050400043c200404000844300818001a40201b68000100000918001b70001600201758001924301960001d70201774001b7000081c001b68001760001560001960001360000b6000175800145420143400124c20123400113800100c000f0c000e0c000d30000a2c200a180009180008180007180005040004040003080001000 3 14) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_4e_6e : ckA 8 68 0 4 4 0 6 0 15 0x410104032401340151012501640174010402540135014100241451002504 (.L 18 0xd28000a24000424300510000e34000e30000d28000b30300b14000814000a240007203007180003180001180005100003080001000 10 13) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_022_4l_6l : ckA 8 68 0 4 4 1 6 1 30 0x251064012511351151012501541164117500650074106410740064000403751051007411750174010402350134183510540035085410651054016501 (.L 49 0xb24000a24000c24001c2820017000002c200100000d24001630201758000120000d74001768001820201960000674300318000308000e08300f38000d74000170001b68201b64000f64001768001960001758000f54000f4c000f4400145420055000124c20120c00031c001044200540000f38000d24000c24000b24000a240001200003180007180005100003080001000 9 11) = true := g_3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_4 :
    ckA 8 68 0 4 9 0 8 0 27 0x240134103500340054006504640041017400741004035101240025013501340125007401510004025410641064015401650541002410 (.L 46 0x1240001140001448201650000544200614001758001918000e5c20013800006420010000011c00091c00042420040c00081c000b0c000828001a2c201a4c001918001828301858001758001654001650001550001340001240001140000f40000f34000138000c34300c0c00040c000b0c00082800011c00091c00081c0006140004080003080001000 16 18) = true ∧
    ckA 8 68 0 4 9 1 8 1 36 0x750874102500750941012401741135012410351165115100251041002400340174007511541164113510641054016401250104032511510104027401541034103500640034005400 (.X 30 0x1f28000a8c000a8800216000201c00181c001f78000774000d70001b58000758001a4400194400185c001654000d50000a4c000748001140000f14000e14000d30000b20000a200009200007180005100003000002000001000 0 2 18 (.L 9 0x181c0007580021600016540003843003000001543001000002000 7 24) (.X 6 0x1f28000a88000a20000a4c00024c2002000 8 10 5 (.L 16 0x718000748000774000c18200d30001948201944001074201140000d70001a44000b70200b20000968200920000a200 6 7) (.L 19 0x71800181c000758000c18200d3000185c001b58000d50000f5c300f1400046c300510001e50201f78000e14001f28002238300a88000a200 6 7))) = true ∧
    ckA 8 68 0 4 9 0 11 0 21 0x740034004101240024113411350041000402510025000403510125013501540165055411641554006400 (.L 28 0xd30000b30001134000b2800134430014c000e2830013800010000140030095000094800014c001240001134000f40300f0c000138000b30000d30000b2800092000072000061c3006140005100003080001000 12 13) = true ∧
    ckA 8 68 0 4 9 1 11 1 28 0x3500740164007510750035106410251074007410541065105400650025015101750924010403410104027419350164015401340151002500 (.X 23 0x1b3c000768000704000f6400096000095c00164400154400015000094c000948001140000f38000d3000093000072c000a2000092000071800050c00040c0003080001000 3 4 19 (.L 22 0x94800096000094c00095c00154820154400106020114000194c200f64000e5c200f38001644001b3c00145820015000006c20010000070400076800046820040c0 18 9) (.L 9 0x930000920000d30000a2000053430050c00022830030800040c0 12 9)) = true ∧
    ckA 8 68 0 4 8 0 10 0 21 0x510025003500250151015400650434014100350104027401241034105401640104032401410154106414 (.L 29 0x408000440000308001140000d0c300d18000b4430062c000614000914300a24000a5000144c00124c30123c001140000440000f38000d18000a3000083000062c000a240007203007040006140004080003080001000 2 4) = true ∧
    ckA 8 68 0 4 8 1 10 1 31 0x3510340064113500540064005410651074187510240041002511251025005100510125017508541135116501640135015401040374007501740104027411 (.X 25 0x1e60001d68000b70001a6c001a6400185c00055800055400014c00144c00123800053800013c00113c00103c000e34000530000b2800091800081800071800051000010c0001080001000 25 26 19 (.L 26 0x13c00010000010c00010800113c001c00200b7000090c200918000808200818001e44301e60000b2800071800185c001228201238000d1c200e3400155c300554000538000510001910201a640 15 1) (.L 9 0x14c00013c00144c00103c001d50301d68001b40301a6c001a640 19 1)) = true ∧
    ckA 8 68 0 4 5 0 9 1 27 0x240125004101750934003401350054016401641024107410040274014100240034105410351054006400740051002510040325055101 (.X 29 0x438000c38000e3400123420134800154c001a54201868000464001808000438000c3800173800075800154c000750001348000944000c4000023c000e34000c2c00092800092000071800021400040c0002000001000 6 7 18 (.L 14 0xc38000438000c4000040c000a4030092800080c300920000944000f4430023c0002140006142007180 14 12) (.L 9 0xc38000438000c2c00046400162c3007580014643007500007180 14 12)) = true ∧
    ckA 8 68 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true ∧
    ckA 5 0 1 3 1 0 0 0 17 0x4154310032004204321042142110313421043203210031003120414431103213211 (.X 22 0x21000012400094000043000092c00063c00093c00083c000438000638000434000834000228000c28000b2800091c00081c00041400061400040c0002000001000 0 1 4 (.X 2 0x1240001000 10 11 3 (.L 11 0x43800041400043400063800061400083400063c00083c00093c00092c000b280 14 4) (.L 5 0x210000430000228000c28000b280 4 2)) (.L 11 0x93c00091c00083c00081c000834000434000210000430000200000c000001000 15 9)) = true ∧
    ckA 5 0 1 3 1 1 0 1 14 0x3120320321003130421432143110419421143200420431004184210 (.L 28 0xc2c00042c000c34000428000334000928000300000914000400000814000928000428000c34000834000334000734000918000c2c000a080003040009140008140007140006140004000003000002000001000 11 12) = true ∧
    ckA 5 0 1 3 1 0 3 0 15 0x32504154211042103134321041043114210031204200310032043103210 (.X 19 0xe28000d28000930000c1c000818000a2c000c2c000a040006040003140009140008140002140007140006100005100003000002000001000 11 12 4 (.L 5 0x914000714000930000c1c000c2c0 5 9) (.L 13 0x814000510000314000214000818000610000300000200000604000100000a04000a2c000c2c0 5 8)) = true ∧
    ckA 5 0 1 3 1 1 3 1 7 0x312432103293211431104194211 (.L 14 0x50c01420c10020c00c60810050c00060c00050800051800021800050c00040c00020c0002000001000 3 5) = true ∧
    ckA 5 0 1 3 0 0 2 0 16 0x3210032403100414431132114210031204204320431004110321421103130421 (.X 20 0x53c000408000f3400062400052400022c000e20000d20000c20000b20000328000b2800091c00081c0006040005040004040003040002000001000 7 9 4 (.L 15 0x50400040400010000030400053c000408000200000328000f3400022c000b28000d20000b2000081c00091c0 1 5) (.L 5 0x60400050400062400052400091c0 1 6)) = true ∧
    ckA 5 0 1 3 0 1 2 1 7 0x3210032843200313431004184210 (.L 14 0x20c00c60810060800841810060c00040c00041800040800060800061400040c00020c0002000001000 3 2) = true ∧
    ckA 6 0 1 3 1 0 0 0 22 0x5311032053214211432104210415532003100414432003135420032143113211531032104310031242100420 (.X 28 0x24c000b04000748000254000754001240000250001410001344001244000b38000528000828001028000f28000e28000234000434000230000b24000a2400081800071800050c00010c00040c0002000001000 17 19 16 (.X 2 0x24c0013440 0 1 4 (.L 15 0x102800082800052800124000081800050c00074800071800040c0007540004340002540002340002000001000 10 16) (.L 9 0xe28000a24000528000b38000b2400050c000b0400010c0001000 10 14)) (.L 17 0x20000025000023400010000141000043400010c00040c00050c0005280010280008280012400008180012440011180013440 0 2)) = true ∧
    ckA 6 0 1 3 1 1 0 1 21 0x321003205321531103125411432143115320421104210419531054104310031343205420421004200418 (.X 33 0x50c00104c000c1400052800071400100400071800124000114000144c00104c001238000c1400081400071400113400103c000d3c000e2c000d2c000b28000c10000210000b24000a2400020400081800021800071800050c00040c0002000001000 1 2 3 (.L 12 0x528000c14000b28000c10000e2c00141000123800144c00124000104c0010040002040 10 5) (.L 6 0xc1400050c000c1000040c0002100002040 5 12)) = true ∧
    ckA 6 0 1 3 1 0 3 0 21 0x32504155321541153110421432143114211031303125420531004200410432042100320031043103210 (.X 27 0xb3c000a48000b50000a44000b4c000a40001238001134001034000f30000e30000d30000b24000a1c000a0c000a18000b20000a080009140008040007100006100005100001100003000002000001000 1 8 15 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 17 0xa48000a44000a40000a1c001238001134001034000710000e30000d30000510000f30000914000b3c000b24000b200008040 18 10)) = true ∧
    ckA 6 0 1 3 1 1 3 1 11 0x53215411531104194211031254214321431103293211 (.L 28 0x400010200100200000400008300110300100308000300000310000210000510000a14000524000520000328000308000a140002240005240002200005200002180007180003100005100003000002000001000 0 4) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_022_9e_8e : ckA 8 68 0 4 9 0 8 0 27 0x240134103500340054006504640041017400741004035101240025013501340125007401510004025410641064015401650541002410 (.L 46 0x1240001140001448201650000544200614001758001918000e5c20013800006420010000011c00091c00042420040c00081c000b0c000828001a2c201a4c001918001828301858001758001654001650001550001340001240001140000f40000f34000138000c34300c0c00040c000b0c00082800011c00091c00081c0006140004080003080001000 16 18) = true := g_4.1
lemma c_022_9l_8l : ckA 8 68 0 4 9 1 8 1 36 0x750874102500750941012401741135012410351165115100251041002400340174007511541164113510641054016401250104032511510104027401541034103500640034005400 (.X 30 0x1f28000a8c000a8800216000201c00181c001f78000774000d70001b58000758001a4400194400185c001654000d50000a4c000748001140000f14000e14000d30000b20000a200009200007180005100003000002000001000 0 2 18 (.L 9 0x181c0007580021600016540003843003000001543001000002000 7 24) (.X 6 0x1f28000a88000a20000a4c00024c2002000 8 10 5 (.L 16 0x718000748000774000c18200d30001948201944001074201140000d70001a44000b70200b20000968200920000a200 6 7) (.L 19 0x71800181c000758000c18200d3000185c001b58000d50000f5c300f1400046c300510001e50201f78000e14001f28002238300a88000a200 6 7))) = true := g_4.2.1
lemma c_022_9e_11e : ckA 8 68 0 4 9 0 11 0 21 0x740034004101240024113411350041000402510025000403510125013501540165055411641554006400 (.L 28 0xd30000b30001134000b2800134430014c000e2830013800010000140030095000094800014c001240001134000f40300f0c000138000b30000d30000b2800092000072000061c3006140005100003080001000 12 13) = true := g_4.2.2.1
lemma c_022_9l_11l : ckA 8 68 0 4 9 1 11 1 28 0x3500740164007510750035106410251074007410541065105400650025015101750924010403410104027419350164015401340151002500 (.X 23 0x1b3c000768000704000f6400096000095c00164400154400015000094c000948001140000f38000d3000093000072c000a2000092000071800050c00040c0003080001000 3 4 19 (.L 22 0x94800096000094c00095c00154820154400106020114000194c200f64000e5c200f38001644001b3c00145820015000006c20010000070400076800046820040c0 18 9) (.L 9 0x930000920000d30000a2000053430050c00022830030800040c0 12 9)) = true := g_4.2.2.2.1
lemma c_022_8e_10e : ckA 8 68 0 4 8 0 10 0 21 0x510025003500250151015400650434014100350104027401241034105401640104032401410154106414 (.L 29 0x408000440000308001140000d0c300d18000b4430062c000614000914300a24000a5000144c00124c30123c001140000440000f38000d18000a3000083000062c000a240007203007040006140004080003080001000 2 4) = true := g_4.2.2.2.2.1
lemma c_022_8l_10l : ckA 8 68 0 4 8 1 10 1 31 0x3510340064113500540064005410651074187510240041002511251025005100510125017508541135116501640135015401040374007501740104027411 (.X 25 0x1e60001d68000b70001a6c001a6400185c00055800055400014c00144c00123800053800013c00113c00103c000e34000530000b2800091800081800071800051000010c0001080001000 25 26 19 (.L 26 0x13c00010000010c00010800113c001c00200b7000090c200918000808200818001e44301e60000b2800071800185c001228201238000d1c200e3400155c300554000538000510001910201a640 15 1) (.L 9 0x14c00013c00144c00103c001d50301d68001b40301a6c001a640 19 1)) = true := g_4.2.2.2.2.2.1
lemma c_022_5e_9l : ckA 8 68 0 4 5 0 9 1 27 0x240125004101750934003401350054016401641024107410040274014100240034105410351054006400740051002510040325055101 (.X 29 0x438000c38000e3400123420134800154c001a54201868000464001808000438000c3800173800075800154c000750001348000944000c4000023c000e34000c2c00092800092000071800021400040c0002000001000 6 7 18 (.L 14 0xc38000438000c4000040c000a4030092800080c300920000944000f4430023c0002140006142007180 14 12) (.L 9 0xc38000438000c2c00046400162c3007580014643007500007180 14 12)) = true := g_4.2.2.2.2.2.2.1
lemma c_022_5l_9e : ckA 8 68 0 4 5 1 9 0 3 0x650535095401 (.L 2 0x2000001000 0 2) = true := g_4.2.2.2.2.2.2.2.1
lemma c_100_1e_0e : ckA 5 0 1 3 1 0 0 0 17 0x4154310032004204321042142110313421043203210031003120414431103213211 (.X 22 0x21000012400094000043000092c00063c00093c00083c000438000638000434000834000228000c28000b2800091c00081c00041400061400040c0002000001000 0 1 4 (.X 2 0x1240001000 10 11 3 (.L 11 0x43800041400043400063800061400083400063c00083c00093c00092c000b280 14 4) (.L 5 0x210000430000228000c28000b280 4 2)) (.L 11 0x93c00091c00083c00081c000834000434000210000430000200000c000001000 15 9)) = true := g_4.2.2.2.2.2.2.2.2.1
lemma c_100_1l_0l : ckA 5 0 1 3 1 1 0 1 14 0x3120320321003130421432143110419421143200420431004184210 (.L 28 0xc2c00042c000c34000428000334000928000300000914000400000814000928000428000c34000834000334000734000918000c2c000a080003040009140008140007140006140004000003000002000001000 11 12) = true := g_4.2.2.2.2.2.2.2.2.2.1
lemma c_100_1e_3e : ckA 5 0 1 3 1 0 3 0 15 0x32504154211042103134321041043114210031204200310032043103210 (.X 19 0xe28000d28000930000c1c000818000a2c000c2c000a040006040003140009140008140002140007140006100005100003000002000001000 11 12 4 (.L 5 0x914000714000930000c1c000c2c0 5 9) (.L 13 0x814000510000314000214000818000610000300000200000604000100000a04000a2c000c2c0 5 8)) = true := g_4.2.2.2.2.2.2.2.2.2.2.1
lemma c_100_1l_3l : ckA 5 0 1 3 1 1 3 1 7 0x312432103293211431104194211 (.L 14 0x50c01420c10020c00c60810050c00060c00050800051800021800050c00040c00020c0002000001000 3 5) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_100_0e_2e : ckA 5 0 1 3 0 0 2 0 16 0x3210032403100414431132114210031204204320431004110321421103130421 (.X 20 0x53c000408000f3400062400052400022c000e20000d20000c20000b20000328000b2800091c00081c0006040005040004040003040002000001000 7 9 4 (.L 15 0x50400040400010000030400053c000408000200000328000f3400022c000b28000d20000b2000081c00091c0 1 5) (.L 5 0x60400050400062400052400091c0 1 6)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_100_0l_2l : ckA 5 0 1 3 0 1 2 1 7 0x3210032843200313431004184210 (.L 14 0x20c00c60810060800841810060c00040c00041800040800060800061400040c00020c0002000001000 3 2) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_1e_0e : ckA 6 0 1 3 1 0 0 0 22 0x5311032053214211432104210415532003100414432003135420032143113211531032104310031242100420 (.X 28 0x24c000b04000748000254000754001240000250001410001344001244000b38000528000828001028000f28000e28000234000434000230000b24000a2400081800071800050c00010c00040c0002000001000 17 19 16 (.X 2 0x24c0013440 0 1 4 (.L 15 0x102800082800052800124000081800050c00074800071800040c0007540004340002540002340002000001000 10 16) (.L 9 0xe28000a24000528000b38000b2400050c000b0400010c0001000 10 14)) (.L 17 0x20000025000023400010000141000043400010c00040c00050c0005280010280008280012400008180012440011180013440 0 2)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_1l_0l : ckA 6 0 1 3 1 1 0 1 21 0x321003205321531103125411432143115320421104210419531054104310031343205420421004200418 (.X 33 0x50c00104c000c1400052800071400100400071800124000114000144c00104c001238000c1400081400071400113400103c000d3c000e2c000d2c000b28000c10000210000b24000a2400020400081800021800071800050c00040c0002000001000 1 2 3 (.L 12 0x528000c14000b28000c10000e2c00141000123800144c00124000104c0010040002040 10 5) (.L 6 0xc1400050c000c1000040c0002100002040 5 12)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_1e_3e : ckA 6 0 1 3 1 0 3 0 21 0x32504155321541153110421432143114211031303125420531004200410432042100320031043103210 (.X 27 0xb3c000a48000b50000a44000b4c000a40001238001134001034000f30000e30000d30000b24000a1c000a0c000a18000b20000a080009140008040007100006100005100001100003000002000001000 1 8 15 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 17 0xa48000a44000a40000a1c001238001134001034000710000e30000d30000510000f30000914000b3c000b24000b200008040 18 10)) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_101_1l_3l : ckA 6 0 1 3 1 1 3 1 11 0x53215411531104194211031254214321431103293211 (.L 28 0x400010200100200000400008300110300100308000300000310000210000510000a14000524000520000328000308000a140002240005240002200005200002180007180003100005100003000002000001000 0 4) = true := g_4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_5 :
    ckA 6 0 1 3 0 0 2 0 21 0x531104210411421103214311321103240414031303125420532054105310042043204210031043103210 (.X 27 0xb4c000b40000b48000a5000143c001344001244000f44001038000f38000b24000a14000b20000a34000b1c000a30000b18000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 4 (.L 11 0xb24000b20000b1c000b1800091000081000070400060400040c00010c00050c0 9 11) (.L 17 0xb4c000b48000b40000b18001344001244001038000604000f44000f3800010000143c000200000a50000a08000a1400050c0 19 11)) = true ∧
    ckA 6 0 1 3 0 1 2 1 11 0x53205410531042100418031354204310432003283210 (.L 25 0x40001030010030000040000c200110200100308000200000310000210000510000a14000a0800030800052400032400052000032000031c0007180005100002100003000002000001000 0 4) = true ∧
    ckA 6 0 1 3 9 0 8 0 21 0x432003200420042153203211032153114311541542110313041104104210531054144310031232100310 (.X 34 0x1024000914000938000920000a20001124000200000d30000f30001050000d08001128000c2800024c00014c000248000648001124001024000f38000938000d2c000c2c000a2000092000051000021c00061c00010c00060c00050c00040c0002000001000 3 5 16 (.L 6 0x24c00020000014c00010000010c00050c0 19 2) (.L 12 0x24c000d0800014c000d30001404000f30001050000f3800102400093800091400050c0 19 2)) = true ∧
    ckA 6 0 1 3 9 1 8 1 22 0x5311431003203211432032100310532143214311421154195420532053100421032154180313031242100420 (.X 28 0x15000025400123000153000141c00024c00144000134000121400094400084400014400023c00103c000238000d38000d2c000c2c00062c00022800090c00080c00070c00060c00050c00040c0002000001000 14 13 15 (.L 17 0x20000024c00023c00010000134000103c00015000144000141c00070c00050c00060c00121400062c001234000d2c000d380 0 2) (.X 2 0x238000d380 0 1 3 (.L 15 0x50c00060c00070c00121400062c00141c001230000c2c00144000153000103c00025400023c0002000001000 3 5) (.L 9 0x70c00090c00080c00141c0009440008440001500001440001000 3 7))) = true ∧
    ckA 6 0 1 3 9 0 11 0 19 0x321042142105310431004200410032003130411321003120310321153254321421154154311 (.L 33 0xd1c000c1c00072c000718000d4000103000082c000818001038000838000f38000d40001030000f28000a48000548000a44000244001038000f38000838000d1c000c1c00082c00072c000a2400022400081800071800050c00040c0002000001000 7 13) = true ∧
    ckA 6 0 1 3 9 1 11 1 21 0x532954195311042104114211032143113211031303125420532054105310042043204210031043103210 (.X 27 0xb44000a50000b38000a4c000b40000a4800123400113c00103c000d3c000e30000d30000b24000a14000b20000b1c000b18000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 11 0xb24000b20000b1c000b1800091000081000070400060400040c00010c00050c0 9 11) (.L 17 0xb44000b40000b38000b1800113c00103c000e30000604000d3c000d30000100001234000200000a48000a08000a1400050c0 17 11)) = true ∧
    ckA 6 0 1 3 8 0 10 0 19 0x5311031204110320321043110321031132110410042042110313042143205324421054144310 (.L 32 0x64000061400063000062c000740000714000c28000b28000734000d28001234000734001244000f4400094400084400074000064000063000062c000f38000438000d28000c28000b2800090800080800071400061400040c0002000001000 16 6) = true ∧
    ckA 6 0 1 3 8 1 10 1 21 0x532154115311042143214311421153285418031303125420531004200410432042100320031043103210 (.X 27 0xb44000a50000a4c000a4800144000133c00123c001138001038000f38000b24000a1c000b34000a0c000b30000a18000b20000a080009140008040007100006100005100001100003000002000001000 1 8 16 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 17 0xa50000a4c000a48000a1c00144000133c00123c000710001038000f38000510001138000914000b44000b24000b200008040 20 10)) = true ∧
    ckA 6 0 1 3 1 0 9 1 22 0x5419531143113211031042115321432103123210032053100415032154205320042103134320431004204210 (.X 28 0x1134001534000d50000d3c00104c00144c00124c000a0800122000113000023000031c000d04000318001014001038000f38000d2c000c2c000a100009100008100007100006100005100003000002000001000 14 15 16 (.X 2 0xd3c000f380 0 1 4 (.L 9 0x710000610000a1000031c000318000a080003000002000001000 4 7) (.L 15 0xa10000510000810000a0800101400122000023000104c00124c00113000144c001134000d50000d040001000 4 10)) (.L 17 0x1134000d2c000d04001130000c2c000100000230000200000a08000a10000510000810001014001220001038001238000f380 13 17)) = true ∧
    ckA 6 0 1 3 1 1 9 0 4 0x419421143115415 (.L 3 0x3080002040001000 2 3) = true ∧
    ckA 7 32 1 3 1 0 0 0 27 0x642053206311631063214320542004150321041403103210032004213211531143115321421143214210031204204310531003136320 (.X 28 0x1518001a0400120400156400056000015c00055800054000155000060c00014c00123000054400103c00033c000134000538000f38000d20000c28000b2800082800091c00081c0006100005100003080001000 2 3 16 (.X 7 0x1a0400120400013400010000015c00025c2003080 7 9 16 (.X 3 0x55800095820091c0 4 6 3 (.L 11 0x1204000134001230000d20000c28000828000b2800182c3005600005100006100 1 18) (.L 8 0x100001a040019002015640014682015500015180006100 0 1)) (.L 7 0x1204000134001230000d20000c1c00081c00091c0 1 18)) (.L 9 0x51000054000053800061000103c000f3800060c00033c0003080 4 5)) = true ∧
    ckA 7 32 1 3 1 1 0 1 28 0x5320632154105420532143216410632064200313541163115311431103203210042142110419631053100312641143204310042004184210 (.X 38 0xb48001448001348000608000668000634001548000614001b1000064000066800195420190c000460001758000634000b28001628001548001448001348000848001114201138000f40200f38000a38000d30000b24000a2400072020031c0006140002040004000003000002000001000 0 2 4 (.L 8 0x1448001348001b50201b1000184c2004600004000002000 18 20) (.L 14 0xb48001448000b28001b50201b10001628000430001758000d30001a5c3006680006340006080002000 18 11)) = true ∧
    ckA 7 32 1 3 1 0 3 0 26 0x63210325641104156311532154115311042143214311421164200313631003125420531004200410432042100320031043103210 (.X 27 0xc44000a64000c60000a5c000c58000a5400144000133c00123c001138001038000f38000c34000a1c000a0c000a18000c2c000a080009140008040007100006100005100001100003000002000001000 1 8 15 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 22 0xa64000a5c000a54000a1c00146420144000135c20133c00125420123c000710001038000f38000510001138000914000c44000d24300c34000c2c00082c2008040 25 10)) = true ∧
    ckA 7 32 1 3 1 1 3 1 26 0x54206311531164115411632153214311641063104321032932116320432053204211041903124210042003136420541043105310 (.L 41 0x40c00043000111000101000190c200b64000a30200b28000244200108000040200100000b1800011800061400071400181c000750000b64000758001760201748001558201548001350200f4c001224001110001010000f34000e34000430000b18000118000b2800092000071400061400040c0001080001000 3 4) = true ∧
    ckA 7 32 1 3 0 0 2 0 26 0x63115311042104114211032143113211642063200324641004140313631003125420532054105310042043204210031043103210 (.X 27 0xc5c000c50000c58000a6400184c001754001654001354001448001348000c44000a14000c40000a3c000c38000a34000c2c000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 15 0xc44000c40000c38000c2c00094420091000084020081000073820070400062c20060400040c00010c00050c0 17 12) (.L 19 0xc5c000c58000c50000c2c00175400165400144800062c20060400135400134800010000184c000200001960300a64000a08000a1400050c0 23 12)) = true ∧
    ckA 7 32 1 3 0 1 2 1 15 0x532054200328631053106410541043203210431064200313632042100418 (.L 31 0xd14034614100d18000614034718114718100718000714000734000d14000614000434300310000308000e08200e1c000734000b0c00090c000718000c18000a2c200a140008242008140007140001140006140003100003080001000 5 13) = true ∧
    ckA 7 32 1 3 9 0 8 0 20 0x4200410432053200312031003204210321054145310431063200421041103136310421143115415 (.X 27 0xf3400040c000f38000c44000e2c000c2c000f4c000c4c000f48000c48001140000f34000e34000b34000a24000c20000b20000a2000092000071000061000051000060800050800040c0002040001000 8 9 16 (.L 6 0xf38000f34000e2c000b34000b200009200 14 15) (.L 24 0x1134034e44100e44044c38100c44038b30144b30100c2c00112c000e30000e2c000e34000f38000f34001134000e2c000b3400112c00114000074030071000040c00090c2009200 13 17)) = true ∧
    ckA 7 32 1 3 9 1 8 1 27 0x531053114311532142114321532064206320042164186310542032104320431042103211031303210320632164196311031004200312 (.X 28 0xb68001644001960000960001660001754001654000c50001320001220001120001020000f20000c38000634000b34000234000c28000b2800012800091c00081c0006000005000004000003000002000001000 21 23 16 (.X 3 0x5000017142017540 10 1 3 (.L 12 0x1220001320000f20001448200c50000e4c200c38001a3c200b68000c28000b280001280 8 18) (.L 17 0x81c001120000f2000091c001644001a3c200b68000960001660000b340019600002340003643003000002000001000001280 7 8)) (.L 18 0x600000200000100000634000234000128000b34000b28000b68000f68300f2000081c00112000091c0016440009540016540017540 0 6)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_101_0e_2e : ckA 6 0 1 3 0 0 2 0 21 0x531104210411421103214311321103240414031303125420532054105310042043204210031043103210 (.X 27 0xb4c000b40000b48000a5000143c001344001244000f44001038000f38000b24000a14000b20000a34000b1c000a30000b18000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 4 (.L 11 0xb24000b20000b1c000b1800091000081000070400060400040c00010c00050c0 9 11) (.L 17 0xb4c000b48000b40000b18001344001244001038000604000f44000f3800010000143c000200000a50000a08000a1400050c0 19 11)) = true := g_5.1
lemma c_101_0l_2l : ckA 6 0 1 3 0 1 2 1 11 0x53205410531042100418031354204310432003283210 (.L 25 0x40001030010030000040000c200110200100308000200000310000210000510000a14000a0800030800052400032400052000032000031c0007180005100002100003000002000001000 0 4) = true := g_5.2.1
lemma c_101_9e_8e : ckA 6 0 1 3 9 0 8 0 21 0x432003200420042153203211032153114311541542110313041104104210531054144310031232100310 (.X 34 0x1024000914000938000920000a20001124000200000d30000f30001050000d08001128000c2800024c00014c000248000648001124001024000f38000938000d2c000c2c000a2000092000051000021c00061c00010c00060c00050c00040c0002000001000 3 5 16 (.L 6 0x24c00020000014c00010000010c00050c0 19 2) (.L 12 0x24c000d0800014c000d30001404000f30001050000f3800102400093800091400050c0 19 2)) = true := g_5.2.2.1
lemma c_101_9l_8l : ckA 6 0 1 3 9 1 8 1 22 0x5311431003203211432032100310532143214311421154195420532053100421032154180313031242100420 (.X 28 0x15000025400123000153000141c00024c00144000134000121400094400084400014400023c00103c000238000d38000d2c000c2c00062c00022800090c00080c00070c00060c00050c00040c0002000001000 14 13 15 (.L 17 0x20000024c00023c00010000134000103c00015000144000141c00070c00050c00060c00121400062c001234000d2c000d380 0 2) (.X 2 0x238000d380 0 1 3 (.L 15 0x50c00060c00070c00121400062c00141c001230000c2c00144000153000103c00025400023c0002000001000 3 5) (.L 9 0x70c00090c00080c00141c0009440008440001500001440001000 3 7))) = true := g_5.2.2.2.1
lemma c_101_9e_11e : ckA 6 0 1 3 9 0 11 0 19 0x321042142105310431004200410032003130411321003120310321153254321421154154311 (.L 33 0xd1c000c1c00072c000718000d4000103000082c000818001038000838000f38000d40001030000f28000a48000548000a44000244001038000f38000838000d1c000c1c00082c00072c000a2400022400081800071800050c00040c0002000001000 7 13) = true := g_5.2.2.2.2.1
lemma c_101_9l_11l : ckA 6 0 1 3 9 1 11 1 21 0x532954195311042104114211032143113211031303125420532054105310042043204210031043103210 (.X 27 0xb44000a50000b38000a4c000b40000a4800123400113c00103c000d3c000e30000d30000b24000a14000b20000b1c000b18000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 11 0xb24000b20000b1c000b1800091000081000070400060400040c00010c00050c0 9 11) (.L 17 0xb44000b40000b38000b1800113c00103c000e30000604000d3c000d30000100001234000200000a48000a08000a1400050c0 17 11)) = true := g_5.2.2.2.2.2.1
lemma c_101_8e_10e : ckA 6 0 1 3 8 0 10 0 19 0x5311031204110320321043110321031132110410042042110313042143205324421054144310 (.L 32 0x64000061400063000062c000740000714000c28000b28000734000d28001234000734001244000f4400094400084400074000064000063000062c000f38000438000d28000c28000b2800090800080800071400061400040c0002000001000 16 6) = true := g_5.2.2.2.2.2.2.1
lemma c_101_8l_10l : ckA 6 0 1 3 8 1 10 1 21 0x532154115311042143214311421153285418031303125420531004200410432042100320031043103210 (.X 27 0xb44000a50000a4c000a4800144000133c00123c001138001038000f38000b24000a1c000b34000a0c000b30000a18000b20000a080009140008040007100006100005100001100003000002000001000 1 8 16 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 17 0xa50000a4c000a48000a1c00144000133c00123c000710001038000f38000510001138000914000b44000b24000b200008040 20 10)) = true := g_5.2.2.2.2.2.2.2.1
lemma c_101_1e_9l : ckA 6 0 1 3 1 0 9 1 22 0x5419531143113211031042115321432103123210032053100415032154205320042103134320431004204210 (.X 28 0x1134001534000d50000d3c00104c00144c00124c000a0800122000113000023000031c000d04000318001014001038000f38000d2c000c2c000a100009100008100007100006100005100003000002000001000 14 15 16 (.X 2 0xd3c000f380 0 1 4 (.L 9 0x710000610000a1000031c000318000a080003000002000001000 4 7) (.L 15 0xa10000510000810000a0800101400122000023000104c00124c00113000144c001134000d50000d040001000 4 10)) (.L 17 0x1134000d2c000d04001130000c2c000100000230000200000a08000a10000510000810001014001220001038001238000f380 13 17)) = true := g_5.2.2.2.2.2.2.2.2.1
lemma c_101_1l_9e : ckA 6 0 1 3 1 1 9 0 4 0x419421143115415 (.L 3 0x3080002040001000 2 3) = true := g_5.2.2.2.2.2.2.2.2.2.1
lemma c_102_1e_0e : ckA 7 32 1 3 1 0 0 0 27 0x642053206311631063214320542004150321041403103210032004213211531143115321421143214210031204204310531003136320 (.X 28 0x1518001a0400120400156400056000015c00055800054000155000060c00014c00123000054400103c00033c000134000538000f38000d20000c28000b2800082800091c00081c0006100005100003080001000 2 3 16 (.X 7 0x1a0400120400013400010000015c00025c2003080 7 9 16 (.X 3 0x55800095820091c0 4 6 3 (.L 11 0x1204000134001230000d20000c28000828000b2800182c3005600005100006100 1 18) (.L 8 0x100001a040019002015640014682015500015180006100 0 1)) (.L 7 0x1204000134001230000d20000c1c00081c00091c0 1 18)) (.L 9 0x51000054000053800061000103c000f3800060c00033c0003080 4 5)) = true := g_5.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_1l_0l : ckA 7 32 1 3 1 1 0 1 28 0x5320632154105420532143216410632064200313541163115311431103203210042142110419631053100312641143204310042004184210 (.X 38 0xb48001448001348000608000668000634001548000614001b1000064000066800195420190c000460001758000634000b28001628001548001448001348000848001114201138000f40200f38000a38000d30000b24000a2400072020031c0006140002040004000003000002000001000 0 2 4 (.L 8 0x1448001348001b50201b1000184c2004600004000002000 18 20) (.L 14 0xb48001448000b28001b50201b10001628000430001758000d30001a5c3006680006340006080002000 18 11)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_1e_3e : ckA 7 32 1 3 1 0 3 0 26 0x63210325641104156311532154115311042143214311421164200313631003125420531004200410432042100320031043103210 (.X 27 0xc44000a64000c60000a5c000c58000a5400144000133c00123c001138001038000f38000c34000a1c000a0c000a18000c2c000a080009140008040007100006100005100001100003000002000001000 1 8 15 (.L 11 0xa1c000a18000a0c000a080007100006100003000002000001100001000008040 7 10) (.L 22 0xa64000a5c000a54000a1c00146420144000135c20133c00125420123c000710001038000f38000510001138000914000c44000d24300c34000c2c00082c2008040 25 10)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_1l_3l : ckA 7 32 1 3 1 1 3 1 26 0x54206311531164115411632153214311641063104321032932116320432053204211041903124210042003136420541043105310 (.L 41 0x40c00043000111000101000190c200b64000a30200b28000244200108000040200100000b1800011800061400071400181c000750000b64000758001760201748001558201548001350200f4c001224001110001010000f34000e34000430000b18000118000b2800092000071400061400040c0001080001000 3 4) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_0e_2e : ckA 7 32 1 3 0 0 2 0 26 0x63115311042104114211032143113211642063200324641004140313631003125420532054105310042043204210031043103210 (.X 27 0xc5c000c50000c58000a6400184c001754001654001354001448001348000c44000a14000c40000a3c000c38000a34000c2c000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 15 0xc44000c40000c38000c2c00094420091000084020081000073820070400062c20060400040c00010c00050c0 17 12) (.L 19 0xc5c000c58000c50000c2c00175400165400144800062c20060400135400134800010000184c000200001960300a64000a08000a1400050c0 23 12)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_0l_2l : ckA 7 32 1 3 0 1 2 1 15 0x532054200328631053106410541043203210431064200313632042100418 (.L 31 0xd14034614100d18000614034718114718100718000714000734000d14000614000434300310000308000e08200e1c000734000b0c00090c000718000c18000a2c200a140008242008140007140001140006140003100003080001000 5 13) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_9e_8e : ckA 7 32 1 3 9 0 8 0 20 0x4200410432053200312031003204210321054145310431063200421041103136310421143115415 (.X 27 0xf3400040c000f38000c44000e2c000c2c000f4c000c4c000f48000c48001140000f34000e34000b34000a24000c20000b20000a2000092000071000061000051000060800050800040c0002040001000 8 9 16 (.L 6 0xf38000f34000e2c000b34000b200009200 14 15) (.L 24 0x1134034e44100e44044c38100c44038b30144b30100c2c00112c000e30000e2c000e34000f38000f34001134000e2c000b3400112c00114000074030071000040c00090c2009200 13 17)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_102_9l_8l : ckA 7 32 1 3 9 1 8 1 27 0x531053114311532142114321532064206320042164186310542032104320431042103211031303210320632164196311031004200312 (.X 28 0xb68001644001960000960001660001754001654000c50001320001220001120001020000f20000c38000634000b34000234000c28000b2800012800091c00081c0006000005000004000003000002000001000 21 23 16 (.X 3 0x5000017142017540 10 1 3 (.L 12 0x1220001320000f20001448200c50000e4c200c38001a3c200b68000c28000b280001280 8 18) (.L 17 0x81c001120000f2000091c001644001a3c200b68000960001660000b340019600002340003643003000002000001000001280 7 8)) (.L 18 0x600000200000100000634000234000128000b34000b28000b68000f68300f2000081c00112000091c0016440009540016540017540 0 6)) = true := g_5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_6 :
    ckA 7 32 1 3 9 0 11 0 20 0x63100321042143105310421003130411041003100420321153254321421154154311321003120320 (.L 36 0xa04000100000b04000904000228000200000b38000e24000240000e4000103c00133c301334000d48001134001334000848000d48001114000228000b38000240000e4000103c000e24000d30000530000b04000a0400090400081800071800050c00040c0002000001000 1 10) = true ∧
    ckA 7 32 1 3 9 1 11 1 26 0x63296419631153110421041142110321431132116420632064100313631003125420532054105310042043204210031043103210 (.X 27 0xc54000a64000c48000a60000c50000a5c00164400154c00144c00114c001240001140000c3c000a14000c38000c34000c2c000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 15 0xc3c000c38000c34000c2c00093c20091000083820081000073420070400062c20060400040c00010c00050c0 15 12) (.L 19 0xc54000c50000c48000c2c00154c00144c00124000062c20060400114c001140000100001644000200001758300a5c000a08000a1400050c0 21 12)) = true ∧
    ckA 7 32 1 3 8 0 10 0 20 0x53110311032063110313321103210420431104110421421103120410421054144310321053244320 (.L 35 0xf48000f34000f28000f24000e48000e34000a20000920000b38000b20000b4c00104c30074000111c000f28000b4c000b38000f48000e48001108000740000f24000f34000e34000730000530000b20000a2000092000071800051800050c00040c0002000001000 18 15) = true ∧
    ckA 7 32 1 3 8 1 10 1 26 0x53104310641804216328631032104210542043205411421103136420641103200420041003106321631103124311531143215321 (.X 27 0x184800122400186400184c000a4c00033800163800122000173400163400153400143400131c00124000114000033c000e04000d30000b10000a100009100008100007100006100005100003080001000 25 24 16 (.L 22 0xb10000510000610000910000f2c20033c000214200308000018200100001224000338000e04001240001638001140001634000c44300d300014340019502018640 4 11) (.L 11 0x910000810000a10000710001224001220000a4c00131c00184800184c0018640 4 9)) = true ∧
    ckA 7 32 1 3 1 0 9 1 27 0x631064200415641963115420031003206321432053205311632003214311321153103210431053214321421103130421031242100420 (.X 28 0x1a10000d1000191000181000170800140800160800115400110400142400024c00094c000248001140000530000f30000438000d2c000c2c000a2000012000092000051800071800050c00040c0002000001000 6 7 16 (.X 3 0x2480007482007180 0 1 3 (.L 17 0x1a1000040c000d10000a68200a2000050c000d2c000920000530000c2c001424000f3000140800163c3016080002000001000 4 26) (.L 12 0x1910000438001a10001564201154001038201140000a68200a200011040001200001000 4 25)) (.L 18 0x20000140800024c00010000142400094c000120000920000a20001a28301a1000040c000d1000050c000d2c000518000b180007180 0 2)) = true ∧
    ckA 7 32 1 3 1 1 9 0 4 0x5415431142110419 (.L 3 0x20c0002040001000 3 2) = true ∧
    ckA 6 0 1 4 1 0 0 0 24 0x51534115410341054115421041034205420351005203520521042110421051404134210041204203511352105215211 (.X 30 0x34c00075400075c000a5800135800153800024800155000101800141800111800131400121400111400103c00073c000534000f30000e2c000d2c000c2c000a240007240005200007040006100005100003000002000001000 21 7 14 (.X 12 0x1314001214000510000534000d2c000c2c00103c000f3000073c0007240007040007540 0 1 3 (.L 12 0x510001314000610001358001018000a5800103c000a2400073c0007240007040001000 4 5) (.L 7 0x131400121400034c0002480003000002000001000 5 19)) (.L 11 0x534001114000510000d2c001118000610000e2c0014180015380015500007540 13 5)) = true ∧
    ckA 6 0 1 4 1 1 0 1 19 0x5421541135210521351105195211041254200413541035200520351005185210342004204210 (.L 39 0x22800092800020000093c000100000f30000b04001030000b1800060c00070c001048000b18000b0400072800022800093c000f34000b48001048000b44000e44001030000f30000e30000d30000b0400061000092800072800022800092000052000070c00060c00050c00040c0002000001000 10 2) = true ∧
    ckA 6 0 1 4 1 0 3 0 19 0x510041054110420051504255421041205200413421034103511352105215211541052103510 (.X 23 0x120400084400122c00112c000640000b40000b3000083c000b3c000e24000224000d24000c14000128000b2800091000081c00021c00060c00050c00040c0002000001000 3 4 4 (.L 15 0x112c000b3c00122c000b2800084400083c00120400012800081c00010000021c00020000022400091000040c0 11 17) (.L 7 0xb40000b30000640000c1400060c00050c00040c0 16 11)) = true ∧
    ckA 6 0 1 4 1 1 3 1 16 0x5411351104120520352052103510521105195421342154205410041342110429 (.L 24 0x30800040800090c00042c000928000b28000c28000c34000f34000c3400042c000f38000838000d18000c28000928000b2800090c00081c0006140001140004080003080001000 2 3) = true ∧
    ckA 6 0 1 4 0 0 2 0 21 0x541154200514541005113511341004104210341104214211352035100520521004135211052104120424 (.X 25 0xb5000140400084c00143c001010001310000428000134000148000118000e4400044400074400100c000f0c000e30000d30000b24000a240008140007140006140004080003080001000 5 6 4 (.L 7 0x131000044400084c0007440008140007140006140 4 19) (.L 18 0x428001010000408000444000a2400100c000308000e44000b24000f0c000e30000b5000143c000d300014040001340001180006140 10 4)) = true ∧
    ckA 6 0 1 4 0 1 2 1 16 0x413542104125411052135213511521154105420342042100428351005185210 (.L 23 0xe34000d30000a38000930000a20000920000b20000b3c000f1c000a38000f18000e34000930000d30000b20000a2000092000070800061400041400040c0002000001000 13 14) = true ∧
    ckA 6 0 1 4 5 0 4 0 21 0x542054110413541005210511052034110421421105105210351434203410041052113515041242100420 (.X 29 0x123000124400021400020000144800130800124000141c00133400123c001230001244000644001010000f10000238000938000d2c000c2c00022800092800021400092000070400060400050400040c0002000001000 0 1 3 (.L 12 0x1230001244000c2c000644000d2c0006040013340005040013080002140002000001000 12 18) (.L 7 0x144800124400141c0006440007040006040001000 18 20)) = true ∧
    ckA 6 0 1 4 5 1 4 1 17 0x5200521521152100413352054203521542134200420421054103518041235195411 (.L 27 0x608001008000614000d40000714000d2c000728000b28000c28000d40000608001008000f30000430000f38000938000d2c000728000c28000b2800092000022000071400061400040c0002000001000 2 6) = true ∧
    ckA 6 0 1 4 5 0 7 0 18 0x341035105210541005110510052004200421421134250413052152113515421004120410 (.L 30 0xc04000b04000c3c000f2c000a0400010000103c000228000200001038000244000e4400103c000c3c000f2c000e18000634000228000d10000c04000b04000a0400062400082400081c00061400041400040c0002000001000 1 12) = true ∧
    ckA 6 0 1 4 5 1 7 1 12 0x521005200412542134293520542054113519041335105410 (.L 16 0x614000214000200000100000b18000b04000b2800092800091000092000081c00061400021400040c0002000001000 5 6) = true ∧
    ckA 6 0 1 4 4 0 6 0 18 0x351152113411421154110412042042103424051104110421052104130510052035145210 (.L 31 0x710000610000810000510000738000638000840001014000f38001044000f34000840000d44001044001014000f38000738000638000d30000b30000330000230000b28000a240008100007100006100005100003000002000001000 4 7) = true ∧
    ckA 6 0 1 4 4 1 6 1 12 0x542135215211041235115411052104133518541054203428 (.L 15 0x82c000818000718000a2c00082c000a240007240005240008180007180005100001100004080003080001000 11 8) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_102_9e_11e : ckA 7 32 1 3 9 0 11 0 20 0x63100321042143105310421003130411041003100420321153254321421154154311321003120320 (.L 36 0xa04000100000b04000904000228000200000b38000e24000240000e4000103c00133c301334000d48001134001334000848000d48001114000228000b38000240000e4000103c000e24000d30000530000b04000a0400090400081800071800050c00040c0002000001000 1 10) = true := g_6.1
lemma c_102_9l_11l : ckA 7 32 1 3 9 1 11 1 26 0x63296419631153110421041142110321431132116420632064100313631003125420532054105310042043204210031043103210 (.X 27 0xc54000a64000c48000a60000c50000a5c00164400154c00144c00114c001240001140000c3c000a14000c38000c34000c2c000a0800091000081000070400060400050c00040c00010c0002000001000 3 5 3 (.L 15 0xc3c000c38000c34000c2c00093c20091000083820081000073420070400062c20060400040c00010c00050c0 15 12) (.L 19 0xc54000c50000c48000c2c00154c00144c00124000062c20060400114c001140000100001644000200001758300a5c000a08000a1400050c0 21 12)) = true := g_6.2.1
lemma c_102_8e_10e : ckA 7 32 1 3 8 0 10 0 20 0x53110311032063110313321103210420431104110421421103120410421054144310321053244320 (.L 35 0xf48000f34000f28000f24000e48000e34000a20000920000b38000b20000b4c00104c30074000111c000f28000b4c000b38000f48000e48001108000740000f24000f34000e34000730000530000b20000a2000092000071800051800050c00040c0002000001000 18 15) = true := g_6.2.2.1
lemma c_102_8l_10l : ckA 7 32 1 3 8 1 10 1 26 0x53104310641804216328631032104210542043205411421103136420641103200420041003106321631103124311531143215321 (.X 27 0x184800122400186400184c000a4c00033800163800122000173400163400153400143400131c00124000114000033c000e04000d30000b10000a100009100008100007100006100005100003080001000 25 24 16 (.L 22 0xb10000510000610000910000f2c20033c000214200308000018200100001224000338000e04001240001638001140001634000c44300d300014340019502018640 4 11) (.L 11 0x910000810000a10000710001224001220000a4c00131c00184800184c0018640 4 9)) = true := g_6.2.2.2.1
lemma c_102_1e_9l : ckA 7 32 1 3 1 0 9 1 27 0x631064200415641963115420031003206321432053205311632003214311321153103210431053214321421103130421031242100420 (.X 28 0x1a10000d1000191000181000170800140800160800115400110400142400024c00094c000248001140000530000f30000438000d2c000c2c000a2000012000092000051800071800050c00040c0002000001000 6 7 16 (.X 3 0x2480007482007180 0 1 3 (.L 17 0x1a1000040c000d10000a68200a2000050c000d2c000920000530000c2c001424000f3000140800163c3016080002000001000 4 26) (.L 12 0x1910000438001a10001564201154001038201140000a68200a200011040001200001000 4 25)) (.L 18 0x20000140800024c00010000142400094c000120000920000a20001a28301a1000040c000d1000050c000d2c000518000b180007180 0 2)) = true := g_6.2.2.2.2.1
lemma c_102_1l_9e : ckA 7 32 1 3 1 1 9 0 4 0x5415431142110419 (.L 3 0x20c0002040001000 3 2) = true := g_6.2.2.2.2.2.1
lemma c_110_1e_0e : ckA 6 0 1 4 1 0 0 0 24 0x51534115410341054115421041034205420351005203520521042110421051404134210041204203511352105215211 (.X 30 0x34c00075400075c000a5800135800153800024800155000101800141800111800131400121400111400103c00073c000534000f30000e2c000d2c000c2c000a240007240005200007040006100005100003000002000001000 21 7 14 (.X 12 0x1314001214000510000534000d2c000c2c00103c000f3000073c0007240007040007540 0 1 3 (.L 12 0x510001314000610001358001018000a5800103c000a2400073c0007240007040001000 4 5) (.L 7 0x131400121400034c0002480003000002000001000 5 19)) (.L 11 0x534001114000510000d2c001118000610000e2c0014180015380015500007540 13 5)) = true := g_6.2.2.2.2.2.2.1
lemma c_110_1l_0l : ckA 6 0 1 4 1 1 0 1 19 0x5421541135210521351105195211041254200413541035200520351005185210342004204210 (.L 39 0x22800092800020000093c000100000f30000b04001030000b1800060c00070c001048000b18000b0400072800022800093c000f34000b48001048000b44000e44001030000f30000e30000d30000b0400061000092800072800022800092000052000070c00060c00050c00040c0002000001000 10 2) = true := g_6.2.2.2.2.2.2.2.1
lemma c_110_1e_3e : ckA 6 0 1 4 1 0 3 0 19 0x510041054110420051504255421041205200413421034103511352105215211541052103510 (.X 23 0x120400084400122c00112c000640000b40000b3000083c000b3c000e24000224000d24000c14000128000b2800091000081c00021c00060c00050c00040c0002000001000 3 4 4 (.L 15 0x112c000b3c00122c000b2800084400083c00120400012800081c00010000021c00020000022400091000040c0 11 17) (.L 7 0xb40000b30000640000c1400060c00050c00040c0 16 11)) = true := g_6.2.2.2.2.2.2.2.2.1
lemma c_110_1l_3l : ckA 6 0 1 4 1 1 3 1 16 0x5411351104120520352052103510521105195421342154205410041342110429 (.L 24 0x30800040800090c00042c000928000b28000c28000c34000f34000c3400042c000f38000838000d18000c28000928000b2800090c00081c0006140001140004080003080001000 2 3) = true := g_6.2.2.2.2.2.2.2.2.2.1
lemma c_110_0e_2e : ckA 6 0 1 4 0 0 2 0 21 0x541154200514541005113511341004104210341104214211352035100520521004135211052104120424 (.X 25 0xb5000140400084c00143c001010001310000428000134000148000118000e4400044400074400100c000f0c000e30000d30000b24000a240008140007140006140004080003080001000 5 6 4 (.L 7 0x131000044400084c0007440008140007140006140 4 19) (.L 18 0x428001010000408000444000a2400100c000308000e44000b24000f0c000e30000b5000143c000d300014040001340001180006140 10 4)) = true := g_6.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_0l_2l : ckA 6 0 1 4 0 1 2 1 16 0x413542104125411052135213511521154105420342042100428351005185210 (.L 23 0xe34000d30000a38000930000a20000920000b20000b3c000f1c000a38000f18000e34000930000d30000b20000a2000092000070800061400041400040c0002000001000 13 14) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_5e_4e : ckA 6 0 1 4 5 0 4 0 21 0x542054110413541005210511052034110421421105105210351434203410041052113515041242100420 (.X 29 0x123000124400021400020000144800130800124000141c00133400123c001230001244000644001010000f10000238000938000d2c000c2c00022800092800021400092000070400060400050400040c0002000001000 0 1 3 (.L 12 0x1230001244000c2c000644000d2c0006040013340005040013080002140002000001000 12 18) (.L 7 0x144800124400141c0006440007040006040001000 18 20)) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_5l_4l : ckA 6 0 1 4 5 1 4 1 17 0x5200521521152100413352054203521542134200420421054103518041235195411 (.L 27 0x608001008000614000d40000714000d2c000728000b28000c28000d40000608001008000f30000430000f38000938000d2c000728000c28000b2800092000022000071400061400040c0002000001000 2 6) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_5e_7e : ckA 6 0 1 4 5 0 7 0 18 0x341035105210541005110510052004200421421134250413052152113515421004120410 (.L 30 0xc04000b04000c3c000f2c000a0400010000103c000228000200001038000244000e4400103c000c3c000f2c000e18000634000228000d10000c04000b04000a0400062400082400081c00061400041400040c0002000001000 1 12) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_5l_7l : ckA 6 0 1 4 5 1 7 1 12 0x521005200412542134293520542054113519041335105410 (.L 16 0x614000214000200000100000b18000b04000b2800092800091000092000081c00061400021400040c0002000001000 5 6) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_4e_6e : ckA 6 0 1 4 4 0 6 0 18 0x351152113411421154110412042042103424051104110421052104130510052035145210 (.L 31 0x710000610000810000510000738000638000840001014000f38001044000f34000840000d44001044001014000f38000738000638000d30000b30000330000230000b28000a240008100007100006100005100003000002000001000 4 7) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_110_4l_6l : ckA 6 0 1 4 4 1 6 1 12 0x542135215211041235115411052104133518541054203428 (.L 15 0x82c000818000718000a2c00082c000a240007240005240008180007180005100001100004080003080001000 11 8) = true := g_6.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_7 :
    ckA 6 0 1 4 1 0 5 1 19 0x521351034200413051552113521541034105420521035204210052054210420041254113519 (.X 24 0xf2c000f2400123c00112c000f2c001234001024000f24001120000520001018000f38000d30000430000b2800062800091c00081c00060c0005080004080003080001080001000 3 6 4 (.L 10 0xf2c000f2400112c00091c00112000081c00052000050800030800060c0 11 15) (.L 7 0xf24000f2c001024000b2800101800062800060c0 9 15)) = true ∧
    ckA 6 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 7 0 1 4 1 0 0 0 29 0x5140410042035206420341035100515642104214210342042113411541164115421541064105210041205203511052135215211542004136520 (.X 36 0x638001b20000868000958000964000870001b48001748001a4800085000180800190800180400050400172c00162c00015400143000104c00014c00124400024400103c000e3c000e34000834000c10000128000b2800091c00081c00060c00050c00040c0002000001000 10 11 18 (.X 6 0x180400050400014c000100000128000b280 3 5 3 (.L 18 0x81c00086800083400091c001a48000e34000964001244000e3c00190800024400103c00180800104c00180400014c00050400050c0 7 8) (.L 17 0x180400010000180800020000190800096400091c00081c000834000850000e34001430000638000c1000060c00040c00050c0 1 24)) (.L 11 0x1b2000086800081c001b48001a4800091c00174800095800172c00162c000b280 8 27)) = true ∧
    ckA 7 0 1 4 1 1 0 1 26 0x64105411651054216420041365205410351105213521051952115420642165116411041234200420421005203510352005185210 (.X 42 0x420000b20000620000a2000092000144000182800182400145400144c00146400116000194800182800182400145c00125c000f58000b5800145400103800073000153000144c000c4c00120c001134001034000f34000e34000c08000b20000a200009200006200004040007140006140004000003000002000001000 0 4 4 (.L 7 0x145400144c001530000c4c000c080002000004000 21 20) (.L 14 0x1440001454001034001530000f34000730000f58000714000b58000614000b200006200004200004000 16 20)) = true ∧
    ckA 7 0 1 4 1 0 3 0 26 0x4250515642154216511641154113521052135115211041304126520542064105410352005203510051052100420341004104210 (.X 32 0xe44000d5c000e64000d54000e60000d5000125800175800154c00104c00144c00123c00113c00103c000e30000d1c000d0c000d14000e28000d04000c2c00082c000624000a240002240008100007100006100005100003000002000001000 9 10 18 (.L 13 0xd1c000d14000d0c000d04000710000510000300000100000610000200000624000224000a240 7 13) (.L 20 0xd5c000d54000d50000d1c00175800154c00144c00071000125800104c00081000123c00103c00082c00113c000c2c000e44000e30000e28000a240 23 13)) = true ∧
    ckA 7 0 1 4 1 1 3 1 25 0x6521642154216511641154113521052135110519521134210429421104120413642054206510641054103520052035105210 (.L 51 0x92000091800091400094400081c00061000051000113800031c000110001238000300000100001258000200001858000a08000a60000a5000144c000a60000a5c001234000a5400113c000a50001858001258001758000d5800154c00104c00144c001238001138001038000f38000d2c000c2c000a0800092000091800091400031c00081c0006100001100005100003000002000001000 8 9) = true ∧
    ckA 7 0 1 4 0 0 2 0 26 0x64115411052135110511521104213411421104240514041304126520642054206510641054103520052035105210341004104210 (.X 32 0xe5c000e4c000e54000d64001660001960001260001750001650001550001344001244000e30000d14000e2c000d40000e24000d3c000e20000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 13 0xe30000e2c000e24000e20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 14) (.L 20 0xe5c000e54000e4c000e2000175000155000134400081c00165000124400021c001660001260000200001960000100000d64000d04000d1400050c0 23 14)) = true ∧
    ckA 7 0 1 4 0 1 2 1 25 0x412642154216511641154113521052135115211041365206420542065106410541035200520351005185210342004284210 (.L 51 0x185c00185400185000181800175800154c00144c00060c00125800104c00070c00123c00103c00072c00113c000d2c000e44000e34000e24000920000e4400185c00185400185000125800175800154c00104c00144c00123c00113c00103c000e34000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 23 24) = true ∧
    ckA 7 0 1 4 5 0 4 0 24 0x52105110413542064205211351564115411342004100420421005200412051052103514042134114211341064105410 (.X 32 0x150400093000094000154c000934000928000554000e5000155c00150400093000155800174800164800094000154c00144c00124400043c00103c000e2c000d2c00022c000c2c000a1c00092000072000071800050c00040c0002000001000 0 1 19 (.L 7 0x934000930000d2c000c2c00022c0002000001000 13 9) (.L 14 0x94000093000103c000c2c00043c000e2c00040c000e5000050c00144c00055400154c0015040001000 16 9)) = true ∧
    ckA 7 0 1 4 5 1 4 1 24 0x651042100520042064103521521105210412542164210413521064116511351954115410351865203420642035205420 (.X 32 0x143c000c40000f34000c0800043000152c000c5c00171800035800145800124400153c000a3c00093c00143c000c4c00064c001238000c40001140000f34000e34000c08000b04000a1c00091c00081c0006140004000003000002000001000 0 1 13 (.L 16 0xc08000c40000200001140000300001244000358001238001458000e3400143c000f3400153c00152c000b040001000 2 12) (.L 5 0x430000c080004000002000001000 12 4)) = true ∧
    ckA 7 0 1 4 5 0 7 0 19 0x6410541034104210041304213425421105210511351552110410042004123510051005205210 (.L 33 0x610000510000210000404000f18000f1400020000010000103c000300001140000344001148001238000e28000e2400114000103c000f18000f14000e34000d2c000c2c000a1c00091c00081c0006100002100005100004040003000002000001000 4 6) = true ∧
    ckA 7 0 1 4 5 1 7 1 22 0x6521642105203520542065110521642065100412641154215211342935215210351054113519541004136410 (.L 43 0xe04000134000100000f04001138000234000200000f2400114800021400091c001218000614000a1c001318000a54000c4c000c54000a54001148000c50000a50001318001218001138000f24000c40000440000f04000e04000234000134000c2c00042c000a20000a1c00091c00081c00021400061400040c0002000001000 1 14) = true ∧
    ckA 7 0 1 4 4 0 6 0 19 0x5411341135115211641104120420052005103514521042114210342405110521042104110413 (.L 34 0x20000010000040000030000070800070400043c00033c00111c00103c001148001048000e4800114800104800111c00043c00103c00033c000e34000b34000c34000a34000c18000708000b20000a200009200007040006140004000003000002000001000 0 2) = true ∧
    ckA 7 0 1 4 4 1 6 1 22 0x521352152115411351152105421041365116411052064210412352064206520342854206510641035185410 (.L 43 0xb24000b40000a24000d24000c24000840000f28000d48000c4800081000143c001244000610001350001344000e1800154c001538000e1c000d48000c4800135000143c000e0c001344001244000840000b40000f28000e08000e18000814000d24000c24000b24000a240008100007100006100005100003000002000001000 9 11) = true ∧
    ckA 7 0 1 4 9 0 8 0 26 0x34110510421104210520521035100412642054205411651564110521351104203420041034104210641054106514041352110511 (.X 44 0x508000258000244000c08000200000c04000100000b04000f2c00122800123400122000193c001848000f3800195c001228001850000c0800175800025800051000024400125400145400144c00044c00122000041c000940001140000f2c000f34000e34000c04000b04000a1800091800081800071800050c00040c0002000001000 6 7 10 (.L 16 0x1234001228000f34000a1800193c00091800195c00094000175800114000025800024400050800051000041c0007180 13 18) (.L 5 0x1228001220000a180008180007180 10 18)) = true ∧
    ckA 7 0 1 4 9 1 8 1 29 0x35113520521034114211421034200421652035215411542064206518542105200420041065196411642104123510341064105410521104130521 (.X 36 0x1a6c001a34000270001948001c48001b44001a1800055c000c5c00172c00196000156000115800175800115000150400140400024c000e4c00011000122400114000014000013c000e20000d1c000c1c000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 4 19 (.L 11 0xd1c000c1c000b1c001a34000c5c00172c001a1800055c00060c00050c00040c0 7 13) (.X 6 0x150400140400014000010000011000040c0 0 2 4 (.L 17 0x1404000140001150001140001b44001a6c001a34000d1c00091c00081c001224000e20001c48000e4c00027000024c0002000 1 20) (.L 18 0x91c000d1c000c1c001224001a34000c5c001948001a6c001758001960001b440011580015600011400015040001400001000002000 7 9))) = true ∧
    ckA 7 0 1 4 9 0 11 0 23 0x5105210052005210511521134210420351154116515641035103410541004124210041042110413042154216425 (.L 43 0x75800075000073c00071400165400155000063c000614000a54000624000a20000920000b20000b0c000308000408000308000758000b0c00034c001654000a5400034800075000155000134400124400113800044000014000073c00063c000e34000d30000624000b20000a200009200007140006140004080003080001000 22 7) = true ∧
    ckA 7 0 1 4 9 1 11 1 26 0x64296519641154110521351105115211042134114211041304126520642054206510641054103520052035105210341004104210 (.X 32 0xe54000d64000e44000d60000e4c000d5c00145800175800105800154800144800134800113c00103c000e30000d14000e2c000e24000e20000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 13 0xe30000e2c000e24000e20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 14) (.L 20 0xe54000e4c000e44000e2000154800134800113c00081c00144800103c00021c001458001058000200001758000100000d5c000d04000d1400050c0 21 14)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_110_1e_5l : ckA 6 0 1 4 1 0 5 1 19 0x521351034200413051552113521541034105420521035204210052054210420041254113519 (.X 24 0xf2c000f2400123c00112c000f2c001234001024000f24001120000520001018000f38000d30000430000b2800062800091c00081c00060c0005080004080003080001080001000 3 6 4 (.L 10 0xf2c000f2400112c00091c00112000081c00052000050800030800060c0 11 15) (.L 7 0xf24000f2c001024000b2800101800062800060c0 9 15)) = true := g_7.1
lemma c_110_1l_5e : ckA 6 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true := g_7.2.1
lemma c_111_1e_0e : ckA 7 0 1 4 1 0 0 0 29 0x5140410042035206420341035100515642104214210342042113411541164115421541064105210041205203511052135215211542004136520 (.X 36 0x638001b20000868000958000964000870001b48001748001a4800085000180800190800180400050400172c00162c00015400143000104c00014c00124400024400103c000e3c000e34000834000c10000128000b2800091c00081c00060c00050c00040c0002000001000 10 11 18 (.X 6 0x180400050400014c000100000128000b280 3 5 3 (.L 18 0x81c00086800083400091c001a48000e34000964001244000e3c00190800024400103c00180800104c00180400014c00050400050c0 7 8) (.L 17 0x180400010000180800020000190800096400091c00081c000834000850000e34001430000638000c1000060c00040c00050c0 1 24)) (.L 11 0x1b2000086800081c001b48001a4800091c00174800095800172c00162c000b280 8 27)) = true := g_7.2.2.1
lemma c_111_1l_0l : ckA 7 0 1 4 1 1 0 1 26 0x64105411651054216420041365205410351105213521051952115420642165116411041234200420421005203510352005185210 (.X 42 0x420000b20000620000a2000092000144000182800182400145400144c00146400116000194800182800182400145c00125c000f58000b5800145400103800073000153000144c000c4c00120c001134001034000f34000e34000c08000b20000a200009200006200004040007140006140004000003000002000001000 0 4 4 (.L 7 0x145400144c001530000c4c000c080002000004000 21 20) (.L 14 0x1440001454001034001530000f34000730000f58000714000b58000614000b200006200004200004000 16 20)) = true := g_7.2.2.2.1
lemma c_111_1e_3e : ckA 7 0 1 4 1 0 3 0 26 0x4250515642154216511641154113521052135115211041304126520542064105410352005203510051052100420341004104210 (.X 32 0xe44000d5c000e64000d54000e60000d5000125800175800154c00104c00144c00123c00113c00103c000e30000d1c000d0c000d14000e28000d04000c2c00082c000624000a240002240008100007100006100005100003000002000001000 9 10 18 (.L 13 0xd1c000d14000d0c000d04000710000510000300000100000610000200000624000224000a240 7 13) (.L 20 0xd5c000d54000d50000d1c00175800154c00144c00071000125800104c00081000123c00103c00082c00113c000c2c000e44000e30000e28000a240 23 13)) = true := g_7.2.2.2.2.1
lemma c_111_1l_3l : ckA 7 0 1 4 1 1 3 1 25 0x6521642154216511641154113521052135110519521134210429421104120413642054206510641054103520052035105210 (.L 51 0x92000091800091400094400081c00061000051000113800031c000110001238000300000100001258000200001858000a08000a60000a5000144c000a60000a5c001234000a5400113c000a50001858001258001758000d5800154c00104c00144c001238001138001038000f38000d2c000c2c000a0800092000091800091400031c00081c0006100001100005100003000002000001000 8 9) = true := g_7.2.2.2.2.2.1
lemma c_111_0e_2e : ckA 7 0 1 4 0 0 2 0 26 0x64115411052135110511521104213411421104240514041304126520642054206510641054103520052035105210341004104210 (.X 32 0xe5c000e4c000e54000d64001660001960001260001750001650001550001344001244000e30000d14000e2c000d40000e24000d3c000e20000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 13 0xe30000e2c000e24000e20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 14) (.L 20 0xe5c000e54000e4c000e2000175000155000134400081c00165000124400021c001660001260000200001960000100000d64000d04000d1400050c0 23 14)) = true := g_7.2.2.2.2.2.2.1
lemma c_111_0l_2l : ckA 7 0 1 4 0 1 2 1 25 0x412642154216511641154113521052135115211041365206420542065106410541035200520351005185210342004284210 (.L 51 0x185c00185400185000181800175800154c00144c00060c00125800104c00070c00123c00103c00072c00113c000d2c000e44000e34000e24000920000e4400185c00185400185000125800175800154c00104c00144c00123c00113c00103c000e34000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 23 24) = true := g_7.2.2.2.2.2.2.2.1
lemma c_111_5e_4e : ckA 7 0 1 4 5 0 4 0 24 0x52105110413542064205211351564115411342004100420421005200412051052103514042134114211341064105410 (.X 32 0x150400093000094000154c000934000928000554000e5000155c00150400093000155800174800164800094000154c00144c00124400043c00103c000e2c000d2c00022c000c2c000a1c00092000072000071800050c00040c0002000001000 0 1 19 (.L 7 0x934000930000d2c000c2c00022c0002000001000 13 9) (.L 14 0x94000093000103c000c2c00043c000e2c00040c000e5000050c00144c00055400154c0015040001000 16 9)) = true := g_7.2.2.2.2.2.2.2.2.1
lemma c_111_5l_4l : ckA 7 0 1 4 5 1 4 1 24 0x651042100520042064103521521105210412542164210413521064116511351954115410351865203420642035205420 (.X 32 0x143c000c40000f34000c0800043000152c000c5c00171800035800145800124400153c000a3c00093c00143c000c4c00064c001238000c40001140000f34000e34000c08000b04000a1c00091c00081c0006140004000003000002000001000 0 1 13 (.L 16 0xc08000c40000200001140000300001244000358001238001458000e3400143c000f3400153c00152c000b040001000 2 12) (.L 5 0x430000c080004000002000001000 12 4)) = true := g_7.2.2.2.2.2.2.2.2.2.1
lemma c_111_5e_7e : ckA 7 0 1 4 5 0 7 0 19 0x6410541034104210041304213425421105210511351552110410042004123510051005205210 (.L 33 0x610000510000210000404000f18000f1400020000010000103c000300001140000344001148001238000e28000e2400114000103c000f18000f14000e34000d2c000c2c000a1c00091c00081c0006100002100005100004040003000002000001000 4 6) = true := g_7.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_5l_7l : ckA 7 0 1 4 5 1 7 1 22 0x6521642105203520542065110521642065100412641154215211342935215210351054113519541004136410 (.L 43 0xe04000134000100000f04001138000234000200000f2400114800021400091c001218000614000a1c001318000a54000c4c000c54000a54001148000c50000a50001318001218001138000f24000c40000440000f04000e04000234000134000c2c00042c000a20000a1c00091c00081c00021400061400040c0002000001000 1 14) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_4e_6e : ckA 7 0 1 4 4 0 6 0 19 0x5411341135115211641104120420052005103514521042114210342405110521042104110413 (.L 34 0x20000010000040000030000070800070400043c00033c00111c00103c001148001048000e4800114800104800111c00043c00103c00033c000e34000b34000c34000a34000c18000708000b20000a200009200007040006140004000003000002000001000 0 2) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_4l_6l : ckA 7 0 1 4 4 1 6 1 22 0x521352152115411351152105421041365116411052064210412352064206520342854206510641035185410 (.L 43 0xb24000b40000a24000d24000c24000840000f28000d48000c4800081000143c001244000610001350001344000e1800154c001538000e1c000d48000c4800135000143c000e0c001344001244000840000b40000f28000e08000e18000814000d24000c24000b24000a240008100007100006100005100003000002000001000 9 11) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_9e_8e : ckA 7 0 1 4 9 0 8 0 26 0x34110510421104210520521035100412642054205411651564110521351104203420041034104210641054106514041352110511 (.X 44 0x508000258000244000c08000200000c04000100000b04000f2c00122800123400122000193c001848000f3800195c001228001850000c0800175800025800051000024400125400145400144c00044c00122000041c000940001140000f2c000f34000e34000c04000b04000a1800091800081800071800050c00040c0002000001000 6 7 10 (.L 16 0x1234001228000f34000a1800193c00091800195c00094000175800114000025800024400050800051000041c0007180 13 18) (.L 5 0x1228001220000a180008180007180 10 18)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_9l_8l : ckA 7 0 1 4 9 1 8 1 29 0x35113520521034114211421034200421652035215411542064206518542105200420041065196411642104123510341064105410521104130521 (.X 36 0x1a6c001a34000270001948001c48001b44001a1800055c000c5c00172c00196000156000115800175800115000150400140400024c000e4c00011000122400114000014000013c000e20000d1c000c1c000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 4 19 (.L 11 0xd1c000c1c000b1c001a34000c5c00172c001a1800055c00060c00050c00040c0 7 13) (.X 6 0x150400140400014000010000011000040c0 0 2 4 (.L 17 0x1404000140001150001140001b44001a6c001a34000d1c00091c00081c001224000e20001c48000e4c00027000024c0002000 1 20) (.L 18 0x91c000d1c000c1c001224001a34000c5c001948001a6c001758001960001b440011580015600011400015040001400001000002000 7 9))) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_9e_11e : ckA 7 0 1 4 9 0 11 0 23 0x5105210052005210511521134210420351154116515641035103410541004124210041042110413042154216425 (.L 43 0x75800075000073c00071400165400155000063c000614000a54000624000a20000920000b20000b0c000308000408000308000758000b0c00034c001654000a5400034800075000155000134400124400113800044000014000073c00063c000e34000d30000624000b20000a200009200007140006140004080003080001000 22 7) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_111_9l_11l : ckA 7 0 1 4 9 1 11 1 26 0x64296519641154110521351105115211042134114211041304126520642054206510641054103520052035105210341004104210 (.X 32 0xe54000d64000e44000d60000e4c000d5c00145800175800105800154800144800134800113c00103c000e30000d14000e2c000e24000e20000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 13 0xe30000e2c000e24000e20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 14) (.L 20 0xe54000e4c000e44000e2000154800134800113c00081c00144800103c00021c001458001058000200001758000100000d5c000d04000d1400050c0 21 14)) = true := g_7.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_8 :
    ckA 7 0 1 4 8 0 10 0 15 0x352042105210342034103510542064240410052005100420041254106514 (.L 44 0x630018e30100e18000e30018a38130a38100e28028838130d28100828000d28000d18000630000628000608000508000408000628000530000430000b28000308000d18000d0c000e30000d30000930000530000430000e20000d2c00082c000e28000d28000628000c28000b2800090400081c0006080005080004080003080001000 12 6) = true ∧
    ckA 7 0 1 4 8 1 10 1 24 0x652164215421651164115411352105213511521164286518041304126410541005203510051052100420341004104210 (.X 30 0xa5c000b40000a58000a50000a4c001754001154001654001448000f48001348001138001038000f38000a1c000b34000a0c000b30000a14000b24000a040006200009200002200007100006100005100003000002000001000 16 11 13 (.L 14 0xa5c000a58000a50000a4c001754001654001448001348001154000f48001138000f38001038000b400 23 10) (.L 15 0xa1c000a14000a0c000a04000710000510000300000100000610000200000620000220000920000b24000b400 7 10)) = true ∧
    ckA 7 0 1 4 1 0 5 1 25 0x3520351064206520641005155211041305210420542034205210052054104210341065110412641164213521542154113519 (.X 30 0x1638001538001838001730001830001728001428000348001644001544001444001344000f24001240001140000f18000418000e34000934000c2c00062c000a2000092000061c00011c0006140001140004080003080001000 11 6 3 (.L 17 0x1644001444001140001638001428001240000e34000a20000348000934000920000308000f24000408000f1800041800062c0 17 22) (.L 12 0x1444001644001544001428001638001538001728001838001730001830000c2c00062c0 17 20)) = true ∧
    ckA 7 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 7 0 1 4 5 0 9 1 25 0x5420521035206420342042100421052004106519042004134211341105210511351552113510641034105410541104126411 (.X 30 0x156000185000115c00065c001858001758001534001234000534000d2800144c00104c00044c001338001230001104001004000f04000e04000d2400022c000c2c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 18 (.L 11 0x1104001004000e0400115c00104c00133800065c00044c00060c00040c00050c0 1 17) (.L 18 0xe0400110400010000133800115c00020000144c00175800022c001850001858000c2c00156000123000153400123400053400050c0 1 14)) = true ∧
    ckA 7 0 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 64 1 4 1 0 0 0 34 0x7421042064117410752074110410052052103510742064215421041205144210341005153520642065203420542054106410041304215411421134113521351105215211 (.X 36 0x2050002150002048001f18001e20001d2000146800147000081c00146c00126c000f64001a64001960000a6000123000085c00165400035400144c001244000a44000840000608000f2c000e2c000d2c000c2c000a240008040007140006100005100003000002000001000 9 10 19 (.X 7 0x1d2000081c00085c000804001e20000978200a240 0 1 4 (.L 20 0x1470001468002050001f70201f18001a64002048000610000f64001230000510000f2c000c2c000714000e2c00081c00173830085c0008040001000 28 20) (.L 21 0x85c001d20000e5c200e2c000d74200d2c000f2c000f64001a64001468002150001470001684201654001f70201f180003540006080003000002000001000 23 8)) (.L 11 0x146800205000146c001a6400204800126c001960001244000a60000a44000a240 26 20)) = true ∧
    ckA 8 64 1 4 1 1 0 1 33 0x741165107520742065207511651164207421342064106421542074105410542104124210042054116411041375100521351135210519521105203520351005185210 (.X 46 0x44000106000103800092c002040001e2c001d2c000b4c000c80200d30000b28001750002040001f2820127c001e2c001d2c00106c001470001a6c201a3400146400106000173c00164c20125800115400140c000b4c001208000d2000040400111c001038000f38000918000d30000b280009140008140007140006140004000003000002000001000 0 4 4 (.L 9 0x1e2c001d2c001c7820147000197420146400140c0003000004000 11 30) (.L 16 0x92c001d2c00091400197420146400071400175000111c00173c001154000f380018543010600010380004400004000 11 9)) = true ∧
    ckA 8 64 1 4 1 0 3 0 31 0x7421042575110515741164215421651164115411352105213511521175200413741004126520542064105410352005203510051052100420341004104210 (.X 32 0xf4c000d78000f74000d70000f6c000d68001460001960001754001254001654001444001344001244000f40000d1c000d0c000d14000f38000d04000c2c00082c000624000a240002240008100007100006100005100003000002000001000 9 10 18 (.L 13 0xd1c000d14000d0c000d04000710000510000300000100000610000200000624000224000a240 7 13) (.L 25 0xd78000d70000d68000d1c00197820196000177020175400166820165400071000146000125400081000144400124400082c001344000c2c000f4c001030300f40000f38000a38200a240 30 13)) = true ∧
    ckA 8 64 1 4 1 1 3 1 32 0x75217411652174216421542175116511641154113521052135110519521134210429421104127420751004137410642054206510641054103520052035105210 (.L 58 0xa30000a2c000a24000a5000083020081c00062c20061000052420051000144400031c000110001544000300000100001568000200001d68000d08001f74300d7c000d78001778201758000d7c000d70001540000d64001448000d78001d68001568001b70201b68001068001864201858001358001758001544001444001344001244001038000f38000d08000a30000a2c000a2400031c00081c0006100001100005100003000002000001000 12 10) = true ∧
    ckA 8 64 1 4 0 0 2 0 31 0x7411641154110521351105115211042134114211752074200424751005140413741004126520642054206510641054103520052035105210341004104210 (.X 32 0xf6c000f5c000f64000d78001a70001d70001670001b60001a60001960001754001654000f50000d14000f4c000d48000f44000d40000f38000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 17 0xf50000f4c000f44000f38000c50200c28000b4c200b2800094420091c00083820081c00062800041c00060c00040c00050c0 20 15) (.L 22 0xf6c000f64000f5c000f38001b6000196000175400083820081c001a6000165400021c001a70001670000200001d70000100001e74300d78000d04000d1400050c0 27 15)) = true ∧
    ckA 8 64 1 4 0 1 2 1 32 0x74217511041274116421542165116411541135210521351152117520041374106520742064205420751065106410541035200520351005185210342004284210 (.L 58 0x1d7c001d78001d70001d18001b7c201b6800197820195c00187020185c00060c00166800145c00070c00164c00144c00073000154c000f3000115400123c301148001140000940200920001154001d7c001d78001d70001668001b6800195c00145c00185c00164c00154c00144c00114800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 31 29) = true ∧
    ckA 8 64 1 4 5 0 4 0 27 0x642034205420741004200520051052103514421004106411541134110421421174200511041305215211351534106410541004127411 (.X 30 0x140000100001158001164001a6000196000111000085c00160400150400140400154c00144c001348001140000140000f38000d38000830000d2c000c2c00082800082400062400081c00061c0006140004080003080001000 2 3 18 (.L 7 0x16040001400011580011400011100004080003080 1 22) (.L 17 0x100001604000f00200f38001158000d38001164000d2c001960000c2c001a60000830000a6830082800085c00035c2003080 0 1)) = true ∧
    ckA 8 64 1 4 5 1 4 1 31 0x420752142103420742065100520642074106410052154103518542052103520642174116411751165113519541104127421041375106521521154213521 (.X 37 0x568000760000550000718000510000778001e70000774001614001c6c00116c00072c00056800191020136400076000106000115c00155820135400025000055000134800113c00103c000e04000734000c34200c20000a2c200a2000092000071800051000010c0002000001000 0 1 13 (.L 15 0x778000760001e70001060001c6c00103c00116c00113c00115c001a5c3005680005500002500002000001000 30 7) (.L 7 0x718000774000e18200e0400037420010c0001000 6 7)) = true ∧
    ckA 8 64 1 4 5 0 7 0 20 0x35105410641074100511041305210421341042100520042004105211351542113425521004120510 (.L 35 0x90400010000080400070400022400020000082800072800024c000b2800124c00122c00022400124400124c00024c00122c001044300e40000e30000e3c00063c000e34000634000c10000828000b2800072800090400080400070400061400040c0002000001000 1 9) = true ∧
    ckA 8 64 1 4 5 1 7 1 29 0x52115210052075213520041274116411751165113519541174216421352165213429542164103510651054107510742074100521041354206420 (.L 49 0x508000408000608000308000014200100000a10200a1c00081820081c00037000180400091c001c3800186c001b24000e2c000d2c000370001a6c00186c001c38001b24000e30001a5c00193430195c00105c001804001750001758001558201544001350201344001244000f40200f2c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001000 2 5) = true ∧
    ckA 8 64 1 4 4 0 6 0 20 0x74110520051004125210351405210420421034240421041142115211041305116411341135115411 (.L 36 0x914000814000d1400051000091c00081c00063400061000021c00060400020000010000030000130c30134000104800123c001044000f44001030000f38000634000914000d14000814000604000c2c000b2800091c00081c00021c0006100005100003000002000001000 5 9) = true ∧
    ckA 8 64 1 4 4 1 6 1 29 0x74115211751105213521642154210520521035116411651154110413752065207420642004127421352054203428741064107510651054103518 (.L 50 0xa54001550000a24000a70000a6800085000172420175800127020124000116820114000081c001858001340000d1c00186c00136c000e34300f38000a7000196c00186c00136c000a68000a5400193c000c3c00033c00053c001858001758000850001550001340001240001140000f38000d1c000b30200b1c00081c000a2400081800071800041420040400020c2002040001000 21 10) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_111_8e_10e : ckA 7 0 1 4 8 0 10 0 15 0x352042105210342034103510542064240410052005100420041254106514 (.L 44 0x630018e30100e18000e30018a38130a38100e28028838130d28100828000d28000d18000630000628000608000508000408000628000530000430000b28000308000d18000d0c000e30000d30000930000530000430000e20000d2c00082c000e28000d28000628000c28000b2800090400081c0006080005080004080003080001000 12 6) = true := g_8.1
lemma c_111_8l_10l : ckA 7 0 1 4 8 1 10 1 24 0x652164215421651164115411352105213511521164286518041304126410541005203510051052100420341004104210 (.X 30 0xa5c000b40000a58000a50000a4c001754001154001654001448000f48001348001138001038000f38000a1c000b34000a0c000b30000a14000b24000a040006200009200002200007100006100005100003000002000001000 16 11 13 (.L 14 0xa5c000a58000a50000a4c001754001654001448001348001154000f48001138000f38001038000b400 23 10) (.L 15 0xa1c000a14000a0c000a04000710000510000300000100000610000200000620000220000920000b24000b400 7 10)) = true := g_8.2.1
lemma c_111_1e_5l : ckA 7 0 1 4 1 0 5 1 25 0x3520351064206520641005155211041305210420542034205210052054104210341065110412641164213521542154113519 (.X 30 0x1638001538001838001730001830001728001428000348001644001544001444001344000f24001240001140000f18000418000e34000934000c2c00062c000a2000092000061c00011c0006140001140004080003080001000 11 6 3 (.L 17 0x1644001444001140001638001428001240000e34000a20000348000934000920000308000f24000408000f1800041800062c0 17 22) (.L 12 0x1444001644001544001428001638001538001728001838001730001830000c2c00062c0 17 20)) = true := g_8.2.2.1
lemma c_111_1l_5e : ckA 7 0 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true := g_8.2.2.2.1
lemma c_111_5e_9l : ckA 7 0 1 4 5 0 9 1 25 0x5420521035206420342042100421052004106519042004134211341105210511351552113510641034105410541104126411 (.X 30 0x156000185000115c00065c001858001758001534001234000534000d2800144c00104c00044c001338001230001104001004000f04000e04000d2400022c000c2c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 18 (.L 11 0x1104001004000e0400115c00104c00133800065c00044c00060c00040c00050c0 1 17) (.L 18 0xe0400110400010000133800115c00020000144c00175800022c001850001858000c2c00156000123000153400123400053400050c0 1 14)) = true := g_8.2.2.2.2.1
lemma c_111_5l_9e : ckA 7 0 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true := g_8.2.2.2.2.2.1
lemma c_112_1e_0e : ckA 8 64 1 4 1 0 0 0 34 0x7421042064117410752074110410052052103510742064215421041205144210341005153520642065203420542054106410041304215411421134113521351105215211 (.X 36 0x2050002150002048001f18001e20001d2000146800147000081c00146c00126c000f64001a64001960000a6000123000085c00165400035400144c001244000a44000840000608000f2c000e2c000d2c000c2c000a240008040007140006100005100003000002000001000 9 10 19 (.X 7 0x1d2000081c00085c000804001e20000978200a240 0 1 4 (.L 20 0x1470001468002050001f70201f18001a64002048000610000f64001230000510000f2c000c2c000714000e2c00081c00173830085c0008040001000 28 20) (.L 21 0x85c001d20000e5c200e2c000d74200d2c000f2c000f64001a64001468002150001470001684201654001f70201f180003540006080003000002000001000 23 8)) (.L 11 0x146800205000146c001a6400204800126c001960001244000a60000a44000a240 26 20)) = true := g_8.2.2.2.2.2.2.1
lemma c_112_1l_0l : ckA 8 64 1 4 1 1 0 1 33 0x741165107520742065207511651164207421342064106421542074105410542104124210042054116411041375100521351135210519521105203520351005185210 (.X 46 0x44000106000103800092c002040001e2c001d2c000b4c000c80200d30000b28001750002040001f2820127c001e2c001d2c00106c001470001a6c201a3400146400106000173c00164c20125800115400140c000b4c001208000d2000040400111c001038000f38000918000d30000b280009140008140007140006140004000003000002000001000 0 4 4 (.L 9 0x1e2c001d2c001c7820147000197420146400140c0003000004000 11 30) (.L 16 0x92c001d2c00091400197420146400071400175000111c00173c001154000f380018543010600010380004400004000 11 9)) = true := g_8.2.2.2.2.2.2.2.1
lemma c_112_1e_3e : ckA 8 64 1 4 1 0 3 0 31 0x7421042575110515741164215421651164115411352105213511521175200413741004126520542064105410352005203510051052100420341004104210 (.X 32 0xf4c000d78000f74000d70000f6c000d68001460001960001754001254001654001444001344001244000f40000d1c000d0c000d14000f38000d04000c2c00082c000624000a240002240008100007100006100005100003000002000001000 9 10 18 (.L 13 0xd1c000d14000d0c000d04000710000510000300000100000610000200000624000224000a240 7 13) (.L 25 0xd78000d70000d68000d1c00197820196000177020175400166820165400071000146000125400081000144400124400082c001344000c2c000f4c001030300f40000f38000a38200a240 30 13)) = true := g_8.2.2.2.2.2.2.2.2.1
lemma c_112_1l_3l : ckA 8 64 1 4 1 1 3 1 32 0x75217411652174216421542175116511641154113521052135110519521134210429421104127420751004137410642054206510641054103520052035105210 (.L 58 0xa30000a2c000a24000a5000083020081c00062c20061000052420051000144400031c000110001544000300000100001568000200001d68000d08001f74300d7c000d78001778201758000d7c000d70001540000d64001448000d78001d68001568001b70201b68001068001864201858001358001758001544001444001344001244001038000f38000d08000a30000a2c000a2400031c00081c0006100001100005100003000002000001000 12 10) = true := g_8.2.2.2.2.2.2.2.2.2.1
lemma c_112_0e_2e : ckA 8 64 1 4 0 0 2 0 31 0x7411641154110521351105115211042134114211752074200424751005140413741004126520642054206510641054103520052035105210341004104210 (.X 32 0xf6c000f5c000f64000d78001a70001d70001670001b60001a60001960001754001654000f50000d14000f4c000d48000f44000d40000f38000d04000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 4 (.L 17 0xf50000f4c000f44000f38000c50200c28000b4c200b2800094420091c00083820081c00062800041c00060c00040c00050c0 20 15) (.L 22 0xf6c000f64000f5c000f38001b6000196000175400083820081c001a6000165400021c001a70001670000200001d70000100001e74300d78000d04000d1400050c0 27 15)) = true := g_8.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_0l_2l : ckA 8 64 1 4 0 1 2 1 32 0x74217511041274116421542165116411541135210521351152117520041374106520742064205420751065106410541035200520351005185210342004284210 (.L 58 0x1d7c001d78001d70001d18001b7c201b6800197820195c00187020185c00060c00166800145c00070c00164c00144c00073000154c000f3000115400123c301148001140000940200920001154001d7c001d78001d70001668001b6800195c00145c00185c00164c00154c00144c00114800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 31 29) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_5e_4e : ckA 8 64 1 4 5 0 4 0 27 0x642034205420741004200520051052103514421004106411541134110421421174200511041305215211351534106410541004127411 (.X 30 0x140000100001158001164001a6000196000111000085c00160400150400140400154c00144c001348001140000140000f38000d38000830000d2c000c2c00082800082400062400081c00061c0006140004080003080001000 2 3 18 (.L 7 0x16040001400011580011400011100004080003080 1 22) (.L 17 0x100001604000f00200f38001158000d38001164000d2c001960000c2c001a60000830000a6830082800085c00035c2003080 0 1)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_5l_4l : ckA 8 64 1 4 5 1 4 1 31 0x420752142103420742065100520642074106410052154103518542052103520642174116411751165113519541104127421041375106521521154213521 (.X 37 0x568000760000550000718000510000778001e70000774001614001c6c00116c00072c00056800191020136400076000106000115c00155820135400025000055000134800113c00103c000e04000734000c34200c20000a2c200a2000092000071800051000010c0002000001000 0 1 13 (.L 15 0x778000760001e70001060001c6c00103c00116c00113c00115c001a5c3005680005500002500002000001000 30 7) (.L 7 0x718000774000e18200e0400037420010c0001000 6 7)) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_5e_7e : ckA 8 64 1 4 5 0 7 0 20 0x35105410641074100511041305210421341042100520042004105211351542113425521004120510 (.L 35 0x90400010000080400070400022400020000082800072800024c000b2800124c00122c00022400124400124c00024c00122c001044300e40000e30000e3c00063c000e34000634000c10000828000b2800072800090400080400070400061400040c0002000001000 1 9) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_5l_7l : ckA 8 64 1 4 5 1 7 1 29 0x52115210052075213520041274116411751165113519541174216421352165213429542164103510651054107510742074100521041354206420 (.L 49 0x508000408000608000308000014200100000a10200a1c00081820081c00037000180400091c001c3800186c001b24000e2c000d2c000370001a6c00186c001c38001b24000e30001a5c00193430195c00105c001804001750001758001558201544001350201344001244000f40200f2c000e2c000d2c000c2c000a1c00091c00081c0006080005080004080003080001000 2 5) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_4e_6e : ckA 8 64 1 4 4 0 6 0 20 0x74110520051004125210351405210420421034240421041142115211041305116411341135115411 (.L 36 0x914000814000d1400051000091c00081c00063400061000021c00060400020000010000030000130c30134000104800123c001044000f44001030000f38000634000914000d14000814000604000c2c000b2800091c00081c00021c0006100005100003000002000001000 5 9) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_112_4l_6l : ckA 8 64 1 4 4 1 6 1 29 0x74115211751105213521642154210520521035116411651154110413752065207420642004127421352054203428741064107510651054103518 (.L 50 0xa54001550000a24000a70000a6800085000172420175800127020124000116820114000081c001858001340000d1c00186c00136c000e34300f38000a7000196c00186c00136c000a68000a5400193c000c3c00033c00053c001858001758000850001550001340001240001140000f38000d1c000b30200b1c00081c000a2400081800071800041420040400020c2002040001000 21 10) = true := g_8.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_9 :
    ckA 8 64 1 4 9 0 8 0 29 0x74200420741134110521041074104211042105106420421054203420041305113410351052113511641054106514041252100520641154116515 (.X 44 0xe58000e50001c3800056c000568000e6000055c000e3400050c00040c000c44001904000204001c3800056c00116c000568001954000a60000e6000055c00115c000e58000e5000155000054c00044c00124000042c00113c00103c000a34000e34000c1c00081c000b1c000a2400012400081800071800050c00040c0002000001000 7 8 18 (.L 7 0x56c00055c00116c00115c000c44000c1c00081c0 27 5) (.L 17 0x56c00056800116c00026820020400113c00190400103c001954001240001550001c48301c38000e50000e5800085820081c0 27 5)) = true ∧
    ckA 8 64 1 4 9 1 8 1 34 0x6411041004207521741065216421542164203420542075197518742042103410541104133411042142113521351105215211052035203510521074110412742154106410 (.X 36 0x204c001f4c00214400200c00080c001f0c00136000037800113c001074000c68001c68001b6800195c00075c00185c00035800060400105400105000134800014800112c001038001028000f34000e34000c24000b24000a240008140007140006140003100003080001000 0 1 19 (.X 6 0x10500010380010280010740000742001000 10 16 10 (.L 15 0x378000308000310001c78201c68001b08201b68002110202144000c6800112c000c24000b24000a240010280 30 3) (.L 19 0x80c001f0c000310000814001f4c00211020214400071400136000113c00075c00185c000f3400195c000e340014643010500010380010280 3 8)) (.L 11 0x80c00200c001f0c00081400204c001f4c0006140013480006040001480001000 3 8)) = true ∧
    ckA 8 64 1 4 9 0 11 0 24 0x741034104210042105114211351104135211052154106410042004100412541165153510052005105210342164255421 (.L 43 0x524000424000b24000a2400050c00040c000b5400152800060c001558000634001634000d3000173030105c001038000f3800104c000b5400105c00155800063400163400152800105000125000133c00113c001208001120001038000f38000d30000b24000a2400052400042400081c00060c00050c00040c0002000001000 9 5) = true ∧
    ckA 8 64 1 4 9 1 11 1 31 0x7429052052116410341042100410751964113511541104127411741074200521051175207510652035200413521035105420642054106510341104214211 (.X 32 0x874000f70001e4c001d4c001c54001c3800082800046c00046800196800136000196000135c001650001550000250001348001124001024000f24000e24000d24000c24000b18000a1800090400081c00041c00061400040c0002000001000 29 8 4 (.L 22 0x1124000f24000e24000904001b4420046c000f70001c38000100000468001c54000200001968001550000250001960001650001360001258301348001d4c0008740 9 17) (.L 17 0xd24001024001124000c24000b34200b18000540200614001b4420046c00033020040c000a1800041c00082800081c0008740 9 13)) = true ∧
    ckA 8 64 1 4 8 0 10 0 27 0x741105100520641135115411341004103420642454200412421004205210351054106410651434114211521105210421741005110413 (.L 55 0x400000100000300000200000414000504000318000908200a24001614000718001428001654000754000e50001754000e4c001a5c300f68000f4c000e4c000f34000e3400193c00183c000f68001238001930001830001250000e50000414001614001754001654000754001428000f4c000e4c000a24001240001140000f34000e34000c2c000a2c000a200009200003180007180005040004000003000002000001000 0 4) = true ∧
    ckA 8 64 1 4 8 1 10 1 31 0x3520652054206411521042103511642154213521521104100520051004207421751104127411541165113410641035105410742875207518052174100413 (.X 32 0x1e68001e70001d70000b6c001a48000b60001a44001a1c001364000964001940001850001758001454001654001408001334001234001134001034000f34000e34000d30000b280009180008180007180005000004000003000002000001000 6 8 19 (.L 13 0x1334001034001234001134001364001940001a48001a44000964001a1c0009180007180008180 13 19) (.L 25 0x1234000d30000e34000f34001a48001b30200b6c000a38200b2800173c201758001e68000b60001654001e70001850001454001d700014080004743004000002000001000008042008180 13 18)) = true ∧
    ckA 8 64 1 4 1 0 5 1 31 0x7421052052106420352065207520042074100412351005215211742034100413051554106410542042103420642135215421751165117411641135195411 (.X 32 0x1e54001754001d54001470001d70001a70000f4c001b2c001a2c00150c000b64000f60001728000f58001514001434001348000748000f44000a40000d40000f38000d30000b24000a2400081800071800041420040000020c2002000001000 21 29 6 (.L 15 0xf58000f44000f60000c58200d30001b44201b2c001960200b64001434001a2c001470001a70001d70001d540 22 15) (.L 20 0xf4c000f58000f44001348000c58200d30001b44201b2c000748000d40000b24000718000a40000a24000818001728001e20301e54001754001d540 19 15)) = true ∧
    ckA 8 64 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 64 1 4 5 0 9 1 28 0x3420742074106411541134106420542035204210051104130521521135155210351054106410052074110420041075190412341104214211 (.X 30 0x1b50000830001b48001648001a4000194000014000025c00185c00162800145400121800144c000c4c001214001044000e4400103c000e3c000e34000c2c000a2c000a2400080c00070c00060c00050c00040c0002000001000 9 10 19 (.L 21 0x60c00080c00070c00121800083000181c20185c001b48000c4c00025c001b5000144c000200001454000100001a54301a40000140001940000964200a240 3 6) (.L 11 0x60c00050c00080c001218001214000830001648000c2c001628000a2c000a240 3 6)) = true ∧
    ckA 8 64 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true ∧
    ckA 7 8 1 5 1 0 0 0 31 0x615052146106510451045114611651146203610351035200510052052100614652045206521462105120620521135113611362105136211062162103620 (.X 30 0x474000478000438001d2000046c001c6c001b6800195c00185c001228001728000e58000154000a30000a44001440001340001240001140000a3c000e34000c2c000124000a2400081c00060c00050c0004080003080001000 2 3 3 (.L 9 0x1728000a3000185c000c2c00066020060c00052c20050c0003080 10 23) (.X 5 0x47400043800046c0004080003080 27 4 11 (.L 18 0x1728000a24000a4400195c00012400114000076420081c000100001340001d20001600300e58000d4c300e3400047400043800046c0 10 23) (.L 13 0xa24001228000a44000124001240001140000154001440001c54301c6c001a50301b6800046c0 9 10))) = true ∧
    ckA 7 8 1 5 1 1 0 1 24 0x462165216511362106214611361106196211051246204520652005136510362006204610361006186210352005205210 (.L 44 0xc2c000a2c000230200200000a4c00010000133c000e0400143c000e1c00070c00080c001750301758000e1c000e04000d20300d2c000c2c000a4c001340000e58001758000e5400125400143c00133c00114820113c00103c000e04000710000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 11 12) = true ∧
    ckA 7 8 1 5 1 0 3 0 23 0x46110525461046210513061565104510361106213621621165110620652106100512621036100520051035105210 (.X 23 0x162800104800154800105000091400132000123400124400103c000e2c000d2c000c2c00051c000a180009180008180003180002180007180005100003000002000001000 11 13 4 (.L 17 0x91800071800031800021800091400051c000300000200000510000100001410301050000f0430103c001048001234000d2c0 6 9) (.L 9 0xa18000818001628001320000e58200e2c000c4c200c2c000d2c0 6 10)) = true ∧
    ckA 7 8 1 5 1 1 3 1 20 0x65116521461036204521352105295211461136116510051362110619051206206520462062103610 (.L 28 0x32000092000030800112400100820014000004420010000011000051000121400054c00132c00123c001124000140000e3c200e30000d30000a2c200a1c0003200009200007180005100001100003080001000 8 3) = true ∧
    ckA 7 8 1 5 0 0 2 0 26 0x6213510361146206520361036204510461065104611621106110524621006200513052152113511521005100512061465114511 (.X 25 0xe64001924000560000e5c00095400165400142c00132c00124000094000114000013c000e34000934000c0c00010c000b280003280009200007200007180005100003100003080001000 10 11 3 (.L 21 0x1924000934000920000940000e64000e34000720001240000e5c000718001848200560000f5c30013c00001830010000051000010c000310000328000b280 9 25) (.L 9 0x94000095400114000165400144420142c00135820132c000b280 16 9)) = true ∧
    ckA 7 8 1 5 0 1 2 1 20 0x6213611651005136211362146116511051246216521461036100618621065204520352005285210 (.L 26 0xb30000b24000d30000a24001234200f48000e28200f38000f4c001340001140000f48001120001010000f38000d30000b30000b24000a2400072020071400061400040c00020c2002000001000 12 11) = true ∧
    ckA 7 8 1 5 5 0 4 0 24 0x352005100520051245204510651145110521652065100513062106110610062036146210521135115210351062113615 (.X 29 0x1550001444000e30000d3000035c000358000354001650000950001550001444001420001338000f14001234001140000f30000b30000e30000a30000d30000b04000a040009180008180007180005100003080001000 2 3 10 (.L 5 0x16500015500003580003540003080 20 22) (.L 16 0x144400155000114000035400044020051000035c000f1400135c301338000f30000e30000d300012340002482003080 17 20)) = true ∧
    ckA 7 8 1 5 5 1 4 1 20 0x62103621462165210620362046200512461965110520352052100513621106216510461865204520 (.L 30 0x81c00091c000020300100000930000f30000604000100000610000510000f4c000e4c001214001148301044001030000930000f30000d38300d04000604000c28000b2800091c00081c00060c0006100005100003080001000 7 8) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_112_9e_8e : ckA 8 64 1 4 9 0 8 0 29 0x74200420741134110521041074104211042105106420421054203420041305113410351052113511641054106514041252100520641154116515 (.X 44 0xe58000e50001c3800056c000568000e6000055c000e3400050c00040c000c44001904000204001c3800056c00116c000568001954000a60000e6000055c00115c000e58000e5000155000054c00044c00124000042c00113c00103c000a34000e34000c1c00081c000b1c000a2400012400081800071800050c00040c0002000001000 7 8 18 (.L 7 0x56c00055c00116c00115c000c44000c1c00081c0 27 5) (.L 17 0x56c00056800116c00026820020400113c00190400103c001954001240001550001c48301c38000e50000e5800085820081c0 27 5)) = true := g_9.1
lemma c_112_9l_8l : ckA 8 64 1 4 9 1 8 1 34 0x6411041004207521741065216421542164203420542075197518742042103410541104133411042142113521351105215211052035203510521074110412742154106410 (.X 36 0x204c001f4c00214400200c00080c001f0c00136000037800113c001074000c68001c68001b6800195c00075c00185c00035800060400105400105000134800014800112c001038001028000f34000e34000c24000b24000a240008140007140006140003100003080001000 0 1 19 (.X 6 0x10500010380010280010740000742001000 10 16 10 (.L 15 0x378000308000310001c78201c68001b08201b68002110202144000c6800112c000c24000b24000a240010280 30 3) (.L 19 0x80c001f0c000310000814001f4c00211020214400071400136000113c00075c00185c000f3400195c000e340014643010500010380010280 3 8)) (.L 11 0x80c00200c001f0c00081400204c001f4c0006140013480006040001480001000 3 8)) = true := g_9.2.1
lemma c_112_9e_11e : ckA 8 64 1 4 9 0 11 0 24 0x741034104210042105114211351104135211052154106410042004100412541165153510052005105210342164255421 (.L 43 0x524000424000b24000a2400050c00040c000b5400152800060c001558000634001634000d3000173030105c001038000f3800104c000b5400105c00155800063400163400152800105000125000133c00113c001208001120001038000f38000d30000b24000a2400052400042400081c00060c00050c00040c0002000001000 9 5) = true := g_9.2.2.1
lemma c_112_9l_11l : ckA 8 64 1 4 9 1 11 1 31 0x7429052052116410341042100410751964113511541104127411741074200521051175207510652035200413521035105420642054106510341104214211 (.X 32 0x874000f70001e4c001d4c001c54001c3800082800046c00046800196800136000196000135c001650001550000250001348001124001024000f24000e24000d24000c24000b18000a1800090400081c00041c00061400040c0002000001000 29 8 4 (.L 22 0x1124000f24000e24000904001b4420046c000f70001c38000100000468001c54000200001968001550000250001960001650001360001258301348001d4c0008740 9 17) (.L 17 0xd24001024001124000c24000b34200b18000540200614001b4420046c00033020040c000a1800041c00082800081c0008740 9 13)) = true := g_9.2.2.2.1
lemma c_112_8e_10e : ckA 8 64 1 4 8 0 10 0 27 0x741105100520641135115411341004103420642454200412421004205210351054106410651434114211521105210421741005110413 (.L 55 0x400000100000300000200000414000504000318000908200a24001614000718001428001654000754000e50001754000e4c001a5c300f68000f4c000e4c000f34000e3400193c00183c000f68001238001930001830001250000e50000414001614001754001654000754001428000f4c000e4c000a24001240001140000f34000e34000c2c000a2c000a200009200003180007180005040004000003000002000001000 0 4) = true := g_9.2.2.2.2.1
lemma c_112_8l_10l : ckA 8 64 1 4 8 1 10 1 31 0x3520652054206411521042103511642154213521521104100520051004207421751104127411541165113410641035105410742875207518052174100413 (.X 32 0x1e68001e70001d70000b6c001a48000b60001a44001a1c001364000964001940001850001758001454001654001408001334001234001134001034000f34000e34000d30000b280009180008180007180005000004000003000002000001000 6 8 19 (.L 13 0x1334001034001234001134001364001940001a48001a44000964001a1c0009180007180008180 13 19) (.L 25 0x1234000d30000e34000f34001a48001b30200b6c000a38200b2800173c201758001e68000b60001654001e70001850001454001d700014080004743004000002000001000008042008180 13 18)) = true := g_9.2.2.2.2.2.1
lemma c_112_1e_5l : ckA 8 64 1 4 1 0 5 1 31 0x7421052052106420352065207520042074100412351005215211742034100413051554106410542042103420642135215421751165117411641135195411 (.X 32 0x1e54001754001d54001470001d70001a70000f4c001b2c001a2c00150c000b64000f60001728000f58001514001434001348000748000f44000a40000d40000f38000d30000b24000a2400081800071800041420040000020c2002000001000 21 29 6 (.L 15 0xf58000f44000f60000c58200d30001b44201b2c001960200b64001434001a2c001470001a70001d70001d540 22 15) (.L 20 0xf4c000f58000f44001348000c58200d30001b44201b2c000748000d40000b24000718000a40000a24000818001728001e20301e54001754001d540 19 15)) = true := g_9.2.2.2.2.2.2.1
lemma c_112_1l_5e : ckA 8 64 1 4 1 1 5 0 3 0x351505195211 (.L 2 0x2000001000 0 2) = true := g_9.2.2.2.2.2.2.2.1
lemma c_112_5e_9l : ckA 8 64 1 4 5 0 9 1 28 0x3420742074106411541134106420542035204210051104130521521135155210351054106410052074110420041075190412341104214211 (.X 30 0x1b50000830001b48001648001a4000194000014000025c00185c00162800145400121800144c000c4c001214001044000e4400103c000e3c000e34000c2c000a2c000a2400080c00070c00060c00050c00040c0002000001000 9 10 19 (.L 21 0x60c00080c00070c00121800083000181c20185c001b48000c4c00025c001b5000144c000200001454000100001a54301a40000140001940000964200a240 3 6) (.L 11 0x60c00050c00080c001218001214000830001648000c2c001628000a2c000a240 3 6)) = true := g_9.2.2.2.2.2.2.2.2.1
lemma c_112_5l_9e : ckA 8 64 1 4 5 1 9 0 3 0x651535195411 (.L 2 0x2000001000 0 2) = true := g_9.2.2.2.2.2.2.2.2.2.1
lemma c_120_1e_0e : ckA 7 8 1 5 1 0 0 0 31 0x615052146106510451045114611651146203610351035200510052052100614652045206521462105120620521135113611362105136211062162103620 (.X 30 0x474000478000438001d2000046c001c6c001b6800195c00185c001228001728000e58000154000a30000a44001440001340001240001140000a3c000e34000c2c000124000a2400081c00060c00050c0004080003080001000 2 3 3 (.L 9 0x1728000a3000185c000c2c00066020060c00052c20050c0003080 10 23) (.X 5 0x47400043800046c0004080003080 27 4 11 (.L 18 0x1728000a24000a4400195c00012400114000076420081c000100001340001d20001600300e58000d4c300e3400047400043800046c0 10 23) (.L 13 0xa24001228000a44000124001240001140000154001440001c54301c6c001a50301b6800046c0 9 10))) = true := g_9.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_1l_0l : ckA 7 8 1 5 1 1 0 1 24 0x462165216511362106214611361106196211051246204520652005136510362006204610361006186210352005205210 (.L 44 0xc2c000a2c000230200200000a4c00010000133c000e0400143c000e1c00070c00080c001750301758000e1c000e04000d20300d2c000c2c000a4c001340000e58001758000e5400125400143c00133c00114820113c00103c000e04000710000a2c000d2c000c2c000a2400062400080c00070c00051820050c00040c0002000001000 11 12) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_1e_3e : ckA 7 8 1 5 1 0 3 0 23 0x46110525461046210513061565104510361106213621621165110620652106100512621036100520051035105210 (.X 23 0x162800104800154800105000091400132000123400124400103c000e2c000d2c000c2c00051c000a180009180008180003180002180007180005100003000002000001000 11 13 4 (.L 17 0x91800071800031800021800091400051c000300000200000510000100001410301050000f0430103c001048001234000d2c0 6 9) (.L 9 0xa18000818001628001320000e58200e2c000c4c200c2c000d2c0 6 10)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_1l_3l : ckA 7 8 1 5 1 1 3 1 20 0x65116521461036204521352105295211461136116510051362110619051206206520462062103610 (.L 28 0x32000092000030800112400100820014000004420010000011000051000121400054c00132c00123c001124000140000e3c200e30000d30000a2c200a1c0003200009200007180005100001100003080001000 8 3) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_0e_2e : ckA 7 8 1 5 0 0 2 0 26 0x6213510361146206520361036204510461065104611621106110524621006200513052152113511521005100512061465114511 (.X 25 0xe64001924000560000e5c00095400165400142c00132c00124000094000114000013c000e34000934000c0c00010c000b280003280009200007200007180005100003100003080001000 10 11 3 (.L 21 0x1924000934000920000940000e64000e34000720001240000e5c000718001848200560000f5c30013c00001830010000051000010c000310000328000b280 9 25) (.L 9 0x94000095400114000165400144420142c00135820132c000b280 16 9)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_0l_2l : ckA 7 8 1 5 0 1 2 1 20 0x6213611651005136211362146116511051246216521461036100618621065204520352005285210 (.L 26 0xb30000b24000d30000a24001234200f48000e28200f38000f4c001340001140000f48001120001010000f38000d30000b30000b24000a2400072020071400061400040c00020c2002000001000 12 11) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_5e_4e : ckA 7 8 1 5 5 0 4 0 24 0x352005100520051245204510651145110521652065100513062106110610062036146210521135115210351062113615 (.X 29 0x1550001444000e30000d3000035c000358000354001650000950001550001444001420001338000f14001234001140000f30000b30000e30000a30000d30000b04000a040009180008180007180005100003080001000 2 3 10 (.L 5 0x16500015500003580003540003080 20 22) (.L 16 0x144400155000114000035400044020051000035c000f1400135c301338000f30000e30000d300012340002482003080 17 20)) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_120_5l_4l : ckA 7 8 1 5 5 1 4 1 20 0x62103621462165210620362046200512461965110520352052100513621106216510461865204520 (.L 30 0x81c00091c000020300100000930000f30000604000100000610000510000f4c000e4c001214001148301044001030000930000f30000d38300d04000604000c28000b2800091c00081c00060c0006100005100003080001000 7 8) = true := g_9.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_10 :
    ckA 7 8 1 5 5 0 7 0 20 0x5100520351052100620051206100521352552110611062136156211621036100513461045106510 (.L 36 0xe3c000e34001338001238000f1400053400134000124000051000114000021030020000014430010000030000090c00080c001338001238000e3c001340001240001140000f14000330000e34000534000c28000b280009180008180007180005100003000002000001000 15 14) = true ∧
    ckA 7 8 1 5 5 1 7 1 14 0x36103620621006204620051246106511461965214529651065200513 (.L 18 0x20000010000021c000904000d1c200b34000c24200b30000b28000a2000081800090400081000021c00061400040c0002000001000 0 2) = true ∧
    ckA 7 8 1 5 4 0 6 0 20 0x46113611621106110621351105120620061062103614051165114511521105130521052035245210 (.L 34 0x42000040c001010000f1000052000050c00114000113c00053800124400063830071800134830131c00124400114000113c001010000f10000734000c34000538000d08000d2c000c28000b28000a2400052000042000071800050c00040c0002000001000 8 4) = true ∧
    ckA 7 8 1 5 4 1 6 1 14 0x36214611062165116211361146210512652165104618051345286520 (.L 19 0xa18000614000a30000714000830200920000d1c200d24000a3000092c00022c000a1800092000021000071400061400040c0002000001000 6 10) = true ∧
    ckA 7 8 1 5 1 0 5 1 24 0x352036103621462152103510451062110621462065104610621036206521052006200512651146196520452005130615 (.X 28 0xd0400010c00013c00103c00071800154000135c000d04000b58001454300950001320001348000d4400103c00013c000e0c00010c000b1c000d30000b280009180008180005180007180005100003080001000 8 19 4 (.L 12 0xd0400010c000d30000e0c001630200b58000a38200b28000b1c0007180008180013200 1 13) (.L 9 0x10c000d04000308000d4400170820135c0012442013480013200 3 1)) = true ∧
    ckA 7 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 8 1 5 1 0 0 0 36 0x461005214611451176207520462065204520751052113511651045103510052036200620361062100614651175110512051006157521462165213611521035203621621105130621 (.X 36 0x1f04001e0400220400235c002264000e84000e80000c24001f70001e70001d70001c6c000168001768000c48000c50001960001758001514001414001340001240001140000c3c000e34000c34000c2c00052c00012800091c00081c00021800051000020c0002000001000 26 23 21 (.X 6 0x1f04001e040022040001000001680017680 0 2 4 (.L 20 0x1f04001e04001f70001e70001d70001374201340001240000c48000c34000c24000e3400091c000e8400081c00068420021800032020020c0002000 1 31) (.L 21 0xc48000c50000c34001240001414000e34001340000510000e80001d4c301d70001b10301c6c001880201960001e70002264001e040022040001000002000 18 12)) (.L 13 0xc48000c50000c2c00124000141400052c00114000151400234430235c0016543017580017680 18 12)) = true ∧
    ckA 8 8 1 5 1 1 0 1 31 0x7611751046113611051265117511452076207520752146216521362162110621061905205210352065204620051365107610062046103610362006186210 (.X 44 0x1a1400083c000858000854001a50001a34001a60001960000818000718001e68001e64000874000774001970000858000854001b7020106c001a50001a34001a6000196000103c001728001628001528000710001448001348000504001044001038000f38000d30000c2c000a240008180007180005000003102003000002000001000 0 5 3 (.L 8 0x858000854001628001528000a240002242002000005000 22 8) (.L 16 0x83c00085400103c001528001044001728001344301348000b5c200c2c001448000d30001a50001a34001a140005000 15 8)) = true ∧
    ckA 8 8 1 5 1 0 3 0 31 0x525061546217521652176114611751165113621062136116211051305127620462065204610751045106510362006203610061062100520351005105210 (.X 32 0x115000106c00117800106400117400105c001c68001b6800195800185800175800154800144800134800113c00101c00100c00101400112c001004000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 22 (.L 15 0x101c00101400100c001004000710000510000300000100000610000200000c18300c24000a08300a24000b240 7 16) (.L 23 0x106c00106400105c00101c001b68001958001758000710001c68001858000810001570201548001360201348000e20300e34001448000f3400115000113c00112c000b240 27 16)) = true ∧
    ckA 8 8 1 5 1 1 3 1 30 0x762146217521652176117511651136210621461136110619621145213521052952110512051346207520652076104610751065103620062036106210 (.L 56 0xb24000b1c000b14000b54000920000710000510001544000a20000610001644000328200300000118200100001c58301c68000200001d68000c08000c74000c6000185c000c74000c6c001c40000c64001548000c60001d68001c68001b6800106800195c00145c00185c001644001544001350201344001244000f40200f34000e34000c08000b24000b1c000b14000a200009200007100006100005100003000002000001000 9 11) = true ∧
    ckA 8 8 1 5 0 0 2 0 31 0x4611751145116511062136110611621105213511521105240614051305127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x1168001158001160001074001e6c001d6c001c6c001a5c00195c00185c00165000155000113c00101400113400104c00112c001048001124001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 3 (.L 15 0x113c00113400112c001124000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 17) (.L 23 0x1168001160001158001124001a5c00185c00165000091c00195c00155000081c001e64301e6c001c54301c6c000220200200001d6c00010000107400100400101400050c0 26 17)) = true ∧
    ckA 8 8 1 5 0 1 2 1 30 0x362046117511752065117611762075107610651046103610462165204620051265217521452035205210052805130621621006200618362162113611 (.L 54 0xe10000e30000e6c000e60000510000d3000196c001960001d14000d44001c64000f7430103c00024420010800007020010000105c00011800075c000718000758001d14001c64000e6c00196c000768001068000754000e6000196000103c00075c00105c00165000155000135000124c200548000d4400102c000f2c000e30000d30000a2c200a2400092000051000071800011800050c00040c0001080001000 4 14) = true ∧
    ckA 8 8 1 5 5 0 4 0 27 0x51245106510751005130611062105214511751165110620061036146210621136154520752065205211351105200510351052103520 (.X 31 0x1a4400165c00162000046800164c001a0c001a3c001a44001a3800186400165400165c00185c00165000162000152c00142c001318001240001140000f30000e30000d30000b2800091c00081c0006140004040003040002040001000 1 2 10 (.L 19 0x1a4400046800114000040400124000010000054820061400090030091c00131800081c00164c00162000165c00185c0018640002642002040 17 26) (.L 5 0x468001a0c0004040003040002040 26 4)) = true ∧
    ckA 8 8 1 5 5 1 4 1 27 0x362135206211762006214520521005207610751006200513752076117511462165104618051265217521621036206520462065114619 (.X 33 0x163c00084c000840000f38000818000d2000186800146400170c00185800173c00123c00113c00163c00035400083000084c00144c001228001128000840000540000338000f38000d04000c04000b1c000a240008180007180005100003080001000 2 3 15 (.L 5 0x173c000f3800170c0003380003080 15 23) (.L 19 0xf3800163c000338001858000354001868001954201464000b68300b1c00144c00071800084c0008180008400005400005100002103003080 14 15)) = true ∧
    ckA 8 8 1 5 5 0 7 0 21 0x461036106510451075100610062105103510521005200521352552110513061162113615621005120620 (.L 36 0x13c000100000d0400012800023c000200000d2c000b2800024c000c2c00144c30125000113030124400104800125000024c001244000d0400101800091800063800023c00013c000e10000d2c000c2c000128000b2800091c00081c00061400041400040c0002000001000 15 1) = true ∧
    ckA 8 8 1 5 5 1 7 1 25 0x621361062113621062062103620461075100512752176210513651076107511761146196511462075206520462165214529 (.L 46 0xc60001858000c40000c28000c1000165400102c000b2800040c00025430020400112c00050c000d0400174420174c001214201348000f34000c60000c4000185800144c00174c00165400143c000e3c00093c00083c00134800112c00102c000f34000c10000204000e04000d04000c28000b2800091800081800071800050c00040c0002000001000 24 12) = true ∧
    ckA 8 8 1 5 4 0 6 0 21 0x52135114511051352110511651146110611361106216211751105120620061005203524521062103614 (.L 36 0x144400113c00113000112800144000103c000c24000a2400104c000b2400124c300e48000d2c300e3400083800144400144000113000104c000e4800112800113c00103c000e34000c24000b24000a2400081c00061c00041c0007140006040005040004080003080001000 17 20) = true ∧
    ckA 8 8 1 5 4 1 6 1 25 0x3620462105137510761065114611762075206210462065204528761175110620652105127521362106213611621165104618 (.L 46 0x91c000718000b1c000a1c000f24000818000b4c000a4c000f6000085c001348000e60300e3400055c200508000348200308001134000408000f6000115800161000165400164000085c001650000b4c000a4c001504001404001348001134000e34001034000f24000e30000d30000b1c000a1c00091c0008180007180005080004080003080001000 7 9) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_120_5e_7e : ckA 7 8 1 5 5 0 7 0 20 0x5100520351052100620051206100521352552110611062136156211621036100513461045106510 (.L 36 0xe3c000e34001338001238000f1400053400134000124000051000114000021030020000014430010000030000090c00080c001338001238000e3c001340001240001140000f14000330000e34000534000c28000b280009180008180007180005100003000002000001000 15 14) = true := g_10.1
lemma c_120_5l_7l : ckA 7 8 1 5 5 1 7 1 14 0x36103620621006204620051246106511461965214529651065200513 (.L 18 0x20000010000021c000904000d1c200b34000c24200b30000b28000a2000081800090400081000021c00061400040c0002000001000 0 2) = true := g_10.2.1
lemma c_120_4e_6e : ckA 7 8 1 5 4 0 6 0 20 0x46113611621106110621351105120620061062103614051165114511521105130521052035245210 (.L 34 0x42000040c001010000f1000052000050c00114000113c00053800124400063830071800134830131c00124400114000113c001010000f10000734000c34000538000d08000d2c000c28000b28000a2400052000042000071800050c00040c0002000001000 8 4) = true := g_10.2.2.1
lemma c_120_4l_6l : ckA 7 8 1 5 4 1 6 1 14 0x36214611062165116211361146210512652165104618051345286520 (.L 19 0xa18000614000a30000714000830200920000d1c200d24000a3000092c00022c000a1800092000021000071400061400040c0002000001000 6 10) = true := g_10.2.2.2.1
lemma c_120_1e_5l : ckA 7 8 1 5 1 0 5 1 24 0x352036103621462152103510451062110621462065104610621036206521052006200512651146196520452005130615 (.X 28 0xd0400010c00013c00103c00071800154000135c000d04000b58001454300950001320001348000d4400103c00013c000e0c00010c000b1c000d30000b280009180008180005180007180005100003080001000 8 19 4 (.L 12 0xd0400010c000d30000e0c001630200b58000a38200b28000b1c0007180008180013200 1 13) (.L 9 0x10c000d04000308000d4400170820135c0012442013480013200 3 1)) = true := g_10.2.2.2.2.1
lemma c_120_1l_5e : ckA 7 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true := g_10.2.2.2.2.2.1
lemma c_121_1e_0e : ckA 8 8 1 5 1 0 0 0 36 0x461005214611451176207520462065204520751052113511651045103510052036200620361062100614651175110512051006157521462165213611521035203621621105130621 (.X 36 0x1f04001e0400220400235c002264000e84000e80000c24001f70001e70001d70001c6c000168001768000c48000c50001960001758001514001414001340001240001140000c3c000e34000c34000c2c00052c00012800091c00081c00021800051000020c0002000001000 26 23 21 (.X 6 0x1f04001e040022040001000001680017680 0 2 4 (.L 20 0x1f04001e04001f70001e70001d70001374201340001240000c48000c34000c24000e3400091c000e8400081c00068420021800032020020c0002000 1 31) (.L 21 0xc48000c50000c34001240001414000e34001340000510000e80001d4c301d70001b10301c6c001880201960001e70002264001e040022040001000002000 18 12)) (.L 13 0xc48000c50000c2c00124000141400052c00114000151400234430235c0016543017580017680 18 12)) = true := g_10.2.2.2.2.2.2.1
lemma c_121_1l_0l : ckA 8 8 1 5 1 1 0 1 31 0x7611751046113611051265117511452076207520752146216521362162110621061905205210352065204620051365107610062046103610362006186210 (.X 44 0x1a1400083c000858000854001a50001a34001a60001960000818000718001e68001e64000874000774001970000858000854001b7020106c001a50001a34001a6000196000103c001728001628001528000710001448001348000504001044001038000f38000d30000c2c000a240008180007180005000003102003000002000001000 0 5 3 (.L 8 0x858000854001628001528000a240002242002000005000 22 8) (.L 16 0x83c00085400103c001528001044001728001344301348000b5c200c2c001448000d30001a50001a34001a140005000 15 8)) = true := g_10.2.2.2.2.2.2.2.1
lemma c_121_1e_3e : ckA 8 8 1 5 1 0 3 0 31 0x525061546217521652176114611751165113621062136116211051305127620462065204610751045106510362006203610061062100520351005105210 (.X 32 0x115000106c00117800106400117400105c001c68001b6800195800185800175800154800144800134800113c00101c00100c00101400112c001004000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 22 (.L 15 0x101c00101400100c001004000710000510000300000100000610000200000c18300c24000a08300a24000b240 7 16) (.L 23 0x106c00106400105c00101c001b68001958001758000710001c68001858000810001570201548001360201348000e20300e34001448000f3400115000113c00112c000b240 27 16)) = true := g_10.2.2.2.2.2.2.2.2.1
lemma c_121_1l_3l : ckA 8 8 1 5 1 1 3 1 30 0x762146217521652176117511651136210621461136110619621145213521052952110512051346207520652076104610751065103620062036106210 (.L 56 0xb24000b1c000b14000b54000920000710000510001544000a20000610001644000328200300000118200100001c58301c68000200001d68000c08000c74000c6000185c000c74000c6c001c40000c64001548000c60001d68001c68001b6800106800195c00145c00185c001644001544001350201344001244000f40200f34000e34000c08000b24000b1c000b14000a200009200007100006100005100003000002000001000 9 11) = true := g_10.2.2.2.2.2.2.2.2.2.1
lemma c_121_0e_2e : ckA 8 8 1 5 0 0 2 0 31 0x4611751145116511062136110611621105213511521105240614051305127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x1168001158001160001074001e6c001d6c001c6c001a5c00195c00185c00165000155000113c00101400113400104c00112c001048001124001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 3 (.L 15 0x113c00113400112c001124000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 17) (.L 23 0x1168001160001158001124001a5c00185c00165000091c00195c00155000081c001e64301e6c001c54301c6c000220200200001d6c00010000107400100400101400050c0 26 17)) = true := g_10.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_0l_2l : ckA 8 8 1 5 0 1 2 1 30 0x362046117511752065117611762075107610651046103610462165204620051265217521452035205210052805130621621006200618362162113611 (.L 54 0xe10000e30000e6c000e60000510000d3000196c001960001d14000d44001c64000f7430103c00024420010800007020010000105c00011800075c000718000758001d14001c64000e6c00196c000768001068000754000e6000196000103c00075c00105c00165000155000135000124c200548000d4400102c000f2c000e30000d30000a2c200a2400092000051000071800011800050c00040c0001080001000 4 14) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_5e_4e : ckA 8 8 1 5 5 0 4 0 27 0x51245106510751005130611062105214511751165110620061036146210621136154520752065205211351105200510351052103520 (.X 31 0x1a4400165c00162000046800164c001a0c001a3c001a44001a3800186400165400165c00185c00165000162000152c00142c001318001240001140000f30000e30000d30000b2800091c00081c0006140004040003040002040001000 1 2 10 (.L 19 0x1a4400046800114000040400124000010000054820061400090030091c00131800081c00164c00162000165c00185c0018640002642002040 17 26) (.L 5 0x468001a0c0004040003040002040 26 4)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_5l_4l : ckA 8 8 1 5 5 1 4 1 27 0x362135206211762006214520521005207610751006200513752076117511462165104618051265217521621036206520462065114619 (.X 33 0x163c00084c000840000f38000818000d2000186800146400170c00185800173c00123c00113c00163c00035400083000084c00144c001228001128000840000540000338000f38000d04000c04000b1c000a240008180007180005100003080001000 2 3 15 (.L 5 0x173c000f3800170c0003380003080 15 23) (.L 19 0xf3800163c000338001858000354001868001954201464000b68300b1c00144c00071800084c0008180008400005400005100002103003080 14 15)) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_5e_7e : ckA 8 8 1 5 5 0 7 0 21 0x461036106510451075100610062105103510521005200521352552110513061162113615621005120620 (.L 36 0x13c000100000d0400012800023c000200000d2c000b2800024c000c2c00144c30125000113030124400104800125000024c001244000d0400101800091800063800023c00013c000e10000d2c000c2c000128000b2800091c00081c00061400041400040c0002000001000 15 1) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_5l_7l : ckA 8 8 1 5 5 1 7 1 25 0x621361062113621062062103620461075100512752176210513651076107511761146196511462075206520462165214529 (.L 46 0xc60001858000c40000c28000c1000165400102c000b2800040c00025430020400112c00050c000d0400174420174c001214201348000f34000c60000c4000185800144c00174c00165400143c000e3c00093c00083c00134800112c00102c000f34000c10000204000e04000d04000c28000b2800091800081800071800050c00040c0002000001000 24 12) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_4e_6e : ckA 8 8 1 5 4 0 6 0 21 0x52135114511051352110511651146110611361106216211751105120620061005203524521062103614 (.L 36 0x144400113c00113000112800144000103c000c24000a2400104c000b2400124c300e48000d2c300e3400083800144400144000113000104c000e4800112800113c00103c000e34000c24000b24000a2400081c00061c00041c0007140006040005040004080003080001000 17 20) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_121_4l_6l : ckA 8 8 1 5 4 1 6 1 25 0x3620462105137510761065114611762075206210462065204528761175110620652105127521362106213611621165104618 (.L 46 0x91c000718000b1c000a1c000f24000818000b4c000a4c000f6000085c001348000e60300e3400055c200508000348200308001134000408000f6000115800161000165400164000085c001650000b4c000a4c001504001404001348001134000e34001034000f24000e30000d30000b1c000a1c00091c0008180007180005080004080003080001000 7 9) = true := g_10.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_11 :
    ckA 8 8 1 5 9 0 8 0 31 0x4510061035115211452006206210361046100512062106110521652075200510351005206211361146114511751176156511521035206510761405137510 (.X 42 0x120400014000010000152000153400140400130400037800153c001574001874001c6c00126c001a4400156400186400185c00165c30035800153400143000133000030800140400130400120400081c001140000140000f14000e14000d14000c2c000a2c300a180009180008180007180005100003000002000001000 0 3 22 (.L 16 0x1520001534000818000d14000918000510001c24201c6c001a10301a4400126c0011400012040001400001000003000 8 21) (.L 8 0x153c001534000f14000d14000e14001e383003780003000 15 21)) = true ∧
    ckA 8 8 1 5 9 1 8 1 36 0x451146113520362076186511462165215210351076204520752062103610051006207511052075217619051245104610652046203511052152116510751036110513062162113621 (.X 36 0x2378002278001b50001b84001680001f0c00190c00164c001e4800035c001b44001d70001070001b6800192c00182c00172c001654001438001338001238001138001038000f38000320000d18000630000b2800091c00081c0003140006140004040003080001080001000 5 6 21 (.X 6 0x190c00035c0003200003080003140006140 2 1 3 (.L 20 0x190c00035c00192c00172c000b2800202820168000164c001338001238001038001e48001070002278001d700004882004040000742001000001080 3 25) (.L 21 0x1138001338001238001b4400164c001e48001b8400168000237800188430182c000a80300b2800098c20091c00172c00081c00035c0003200003080001080 14 17)) (.L 13 0x1438001138001338001b50001b4400164c001b68001654000d68300d18000c543006300006140 14 20)) = true ∧
    ckA 8 8 1 5 9 0 11 0 27 0x52146105211061106216211352145210510052035105210652175253611461165117615451005126510051375100610361006206210 (.L 46 0x70c00070400121c00111c00030000010000123c00113c00020000103c00190830066400084030062000061000051000055800165400171400056800186800066400121c00111c000558001850001754000c54001654001350300e4c00123c00113c00103c000e3400070c000b30300a2c000a240006200007040006100005100003000002000001000 3 7) = true ∧
    ckA 8 8 1 5 9 1 11 1 31 0x7529761946117511451165110621361106116211052135115211051305127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x116000107800115000107400115800106c001c64001b64001a6400185400175400165400144800134800113c00101400113400112c001124001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 3 (.L 15 0x113c00113400112c001124000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 17) (.L 23 0x116000115800115000112400185400165400144800091c00175400134800081c001c5c301c64001a4c301a64000220200200001b6400010000106c00100400101400050c0 24 17)) = true ∧
    ckA 8 8 1 5 8 0 10 0 30 0x62136117511461135106511451106200610351135204520752465206211061105200512521005106210361046104510751076146510051352110521 (.L 58 0x21400027400023800020000050c001d3c000f3800010000060c000f7000015000191820192c001a70301a6000175030185c000b28001b60000c28000c6c000c34000b34000c28000b28000c6c000274001d3c000c58000c54001364000f70001b60001a6000132c00192c00185c00162400152400015000124c301240001140000238000f38000510000c34000b34000c28000b2800092000072030070c00060c00050c00040c0002000001000 5 2) = true ∧
    ckA 8 8 1 5 8 1 10 1 31 0x3620462036116210361035105210652065214621621136210510062075210520061076110512751165114611451046106510752876187620062175100513 (.X 32 0x116c001b78001d5c001058001470001b38001b68001260001960000f6000170c001408000a3400165400144c001230001130001030000f30000e30000d30000a2c000c2c000a240008180007180006040005000004000003000002000001000 1 6 22 (.L 23 0x1130000d30000c2c00103000116c000a34000a2c001058001b78000a24001654001d78301d5c001c2420147000135420144c00170c0014080003000002000001000006040 12 17) (.L 15 0x1230000f30001130000e30001260000f6000116c001b38001960001b680008643008180007683007180006040 12 18)) = true ∧
    ckA 8 8 1 5 1 0 5 1 30 0x61575100520351045207620752052103520051275117611461005133621062162116510451075214621652165114619652046200620362036106210 (.X 30 0x1074000c70001070000a50000350001b5000106000144c001b58001a5800191400181400105c00055c00165400144800131c00121c000c44001038000f34000e34000c2c000a200009200007180005100003000002000001000 0 3 4 (.L 13 0x106000105c00107000181400055c000c70000510000c440002102002000001442001000003000 24 16) (.L 21 0x103800107000105c000e34000c7000055c000f34000c2c00191400093c300920001a2c201a58001564201654000a20001b58000a50001b500003500003000 14 16)) = true ∧
    ckA 8 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 8 1 5 5 0 9 1 30 0x752075104620652045204610651045106511451175117619051235200520051035105210062036106210362035110513521105210621061136156211 (.X 31 0x610001d18001d68001770000670001a6c001a6400176000060c001758001354001550001344000b44000f44001244000e44000608001030000f30000e30000d30000b24000a2400092000051c0006100005100003000002000001000 28 6 6 (.L 20 0xb44000f44001344000b24000f30001354000920001030001550001b20301a6c001940301a6400075020051c001d68000510001d180006100006700 17 11) (.L 14 0xb44000f44000e44000b24000f30000e30000a24000d300018283017600016343017580017700006700 17 11)) = true ∧
    ckA 8 8 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 136 1 5 1 0 0 0 41 0x36100615862085104621351185208511362075114511052005103520351052105211052165217521051346204520752076206520621006208521361136210621621165114611051206144510751046106510 (.X 36 0xea000275000265000255000169000188c001488002114001d14001c14000e80001f1c001e1c001d64001c64001b64001a6400185c00145c00165400142400133c00123c00113c00103c000e34000534000530000b20000a200009200007180005100003000002000001000 0 2 21 (.L 13 0x1d14001c14000534001d64001c64000e34001a64000ea00003683003000001a03001000002000 5 29) (.X 7 0x265000148800145c0014240025500002942002000 8 9 4 (.L 23 0x534001d14002114000e34001d64001f84201f1c000e80001b64001e1c00138030133c00126c30123c00237820188c00113c00185c00224430148800145c0014240009200 13 5) (.L 24 0x148800265000118820113c00109820103c00133c00204c200e80000e34000534002114000530001f84201f1c001530201654000718001690000b18200b20000a90200a200009200 34 20))) = true ∧
    ckA 9 136 1 5 1 1 0 1 38 0x46214521761075108521761185117511352152116521752105128611361036206511462075206210062006188610052186206510461085204611361106213621061962116520762005138510 (.X 51 0xe04000704000d04000128000f0400010000233c202330002200202230001944001984001960000c2c00197c00256c00246c002330002230001984002060202054001e7c201e54000e70001d70001b6800196000172c20174800164800152400140c00130c001244000714001240001140000f04000e04000704000d04000c2c0001280008242008100007100006100005100003080001000 17 25 14 (.L 14 0x704000e04000710000e70000610001d7000251830256c00247430246c001b680021683019840019440 1 7) (.L 11 0x128000d0400132820130c00023420030800140c0016502016480012440019440 10 1)) = true ∧
    ckA 9 136 1 5 1 0 3 0 36 0x852105258611061585114621752165217611461175116511362106213611621186200513851005127620462065204610751045106510362006203610061062100520351005105210 (.X 32 0x125800108c00128800108400128000107c001e70001d70001b60001a6000196000175000165000155000124c00101c00100c001014001244001004000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 22 (.L 15 0x101c00101400100c001004000710000510000300000100000610000200000c18300c24000a08300a24000b240 7 16) (.L 28 0x108c00108400107c00101c001d8c201d70001b84201b6000197c201960000710001e70001a60000810001778201750001568201550000e20300e34001650000f3400125800133c30124c001244000b44200b240 35 16)) = true ∧
    ckA 9 136 1 5 1 1 3 1 37 0x8621851176214621852175216521861176117511651136210621461136110619621145213521052952110512852086100513851046207520652076104610751065103620062036106210 (.L 63 0xc38000c34000c2c000c6000093820092000073420071000052c200510001850000a20000610001950000328200300000118200100002164302178000200002278000f08002488300f90000f8c001b8c201b68000f90000f8000214c000f74001854000f8c002278002178001f80201f78001378001c74201c68001768001b6800195000185000165c20165000155000124c201240001140000f08000c38000c34000c2c000a200009200007100006100005100003000002000001000 14 12) = true ∧
    ckA 9 136 1 5 0 0 2 0 36 0x851146117511451165110621361106116211052135115211862085200524861006140513851005127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x127800126800127000108c00227c00217c00207c001e6c001d6c001c6c001a6000196000125c00101400125800105400125000104c001244001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 4 (.L 19 0x125c001258001250001244000f5c200f30000d58200d30000b50200b1c00094420091c000e30000a1c00063820060c00042820040c00050c0 23 18) (.L 25 0x1278001270001268001244001e6c001c6c001a6000094420091c001d6c00196000081c00227430227c00206430207c00022020020000217c00010000238430108c00100400101400050c0 30 18)) = true ∧
    ckA 9 136 1 5 0 1 2 1 37 0x8521861105128511462175216521761146117511651136210621361162118620051385107620462085207520652086107610751065103620062046103610061862104520352005285210 (.L 63 0x229000228c002284002220001f90201f78001d8c201d68001b84201b68000810002078001c6800091000198020195800177020175800112430113800185800123800146000154830145400144c000b4c200b2800146000229000228c002284002078001f78001d68001c68001b6800195800185800175800145400144000110c00143400081400144c001238001138000f40200f38000338000c34200c28000728000b2800091000081000061c20061000051000020c2002000001000 36 34) = true ∧
    ckA 9 136 1 5 5 0 4 0 30 0x751185110512651145117520451006100620852005218510651075100621051306115211351162113615052005103520351052106210361465204520 (.X 30 0x1c6c00076c000c4c001a7400086c00166c001c6c00156c00076c001a6400016000115c00160c00150c001438001338001238000f38001140000f28000e34000a34000c2c000a240008100007100006100005100003080001000 4 5 10 (.L 22 0x86c001c6c000810001d70201a74000610001a64000018300100000b64200c2c000160000c4c00146030143800133800123800104820114000115c00055c2005100 27 8) (.L 5 0x86c00076c0008100007100005100 27 8)) = true ∧
    ckA 9 136 1 5 5 1 4 1 34 0x7620752062113621062185217521462145216521652046203620352185208620051352110521851075108610761065104618861176118511751146196511051262100620 (.X 37 0x27000114c00114800113c00020000215c000220001d7c001780001f78001d44000c44000270001b60001a6000196000113800175800021800150400144000114c00114800113c00103c000d38200a34000b30200a2c000a2400072020070c00051820050c00040c0002000001000 0 1 4 (.L 15 0x1d4400113c001d7c00103c001f78001440001a78301a60001950301960001b60001c6c3002700002000001000 17 29) (.L 10 0x114800114c00214820215c00204c2017800017580015582015040001000 18 17)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_121_9e_8e : ckA 8 8 1 5 9 0 8 0 31 0x4510061035115211452006206210361046100512062106110521652075200510351005206211361146114511751176156511521035206510761405137510 (.X 42 0x120400014000010000152000153400140400130400037800153c001574001874001c6c00126c001a4400156400186400185c00165c30035800153400143000133000030800140400130400120400081c001140000140000f14000e14000d14000c2c000a2c300a180009180008180007180005100003000002000001000 0 3 22 (.L 16 0x1520001534000818000d14000918000510001c24201c6c001a10301a4400126c0011400012040001400001000003000 8 21) (.L 8 0x153c001534000f14000d14000e14001e383003780003000 15 21)) = true := g_11.1
lemma c_121_9l_8l : ckA 8 8 1 5 9 1 8 1 36 0x451146113520362076186511462165215210351076204520752062103610051006207511052075217619051245104610652046203511052152116510751036110513062162113621 (.X 36 0x2378002278001b50001b84001680001f0c00190c00164c001e4800035c001b44001d70001070001b6800192c00182c00172c001654001438001338001238001138001038000f38000320000d18000630000b2800091c00081c0003140006140004040003080001080001000 5 6 21 (.X 6 0x190c00035c0003200003080003140006140 2 1 3 (.L 20 0x190c00035c00192c00172c000b2800202820168000164c001338001238001038001e48001070002278001d700004882004040000742001000001080 3 25) (.L 21 0x1138001338001238001b4400164c001e48001b8400168000237800188430182c000a80300b2800098c20091c00172c00081c00035c0003200003080001080 14 17)) (.L 13 0x1438001138001338001b50001b4400164c001b68001654000d68300d18000c543006300006140 14 20)) = true := g_11.2.1
lemma c_121_9e_11e : ckA 8 8 1 5 9 0 11 0 27 0x52146105211061106216211352145210510052035105210652175253611461165117615451005126510051375100610361006206210 (.L 46 0x70c00070400121c00111c00030000010000123c00113c00020000103c00190830066400084030062000061000051000055800165400171400056800186800066400121c00111c000558001850001754000c54001654001350300e4c00123c00113c00103c000e3400070c000b30300a2c000a240006200007040006100005100003000002000001000 3 7) = true := g_11.2.2.1
lemma c_121_9l_11l : ckA 8 8 1 5 9 1 11 1 31 0x7529761946117511451165110621361106116211052135115211051305127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x116000107800115000107400115800106c001c64001b64001a6400185400175400165400144800134800113c00101400113400112c001124001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 3 (.L 15 0x113c00113400112c001124000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 17) (.L 23 0x116000115800115000112400185400165400144800091c00175400134800081c001c5c301c64001a4c301a64000220200200001b6400010000106c00100400101400050c0 24 17)) = true := g_11.2.2.2.1
lemma c_121_8e_10e : ckA 8 8 1 5 8 0 10 0 30 0x62136117511461135106511451106200610351135204520752465206211061105200512521005106210361046104510751076146510051352110521 (.L 58 0x21400027400023800020000050c001d3c000f3800010000060c000f7000015000191820192c001a70301a6000175030185c000b28001b60000c28000c6c000c34000b34000c28000b28000c6c000274001d3c000c58000c54001364000f70001b60001a6000132c00192c00185c00162400152400015000124c301240001140000238000f38000510000c34000b34000c28000b2800092000072030070c00060c00050c00040c0002000001000 5 2) = true := g_11.2.2.2.2.1
lemma c_121_8l_10l : ckA 8 8 1 5 8 1 10 1 31 0x3620462036116210361035105210652065214621621136210510062075210520061076110512751165114611451046106510752876187620062175100513 (.X 32 0x116c001b78001d5c001058001470001b38001b68001260001960000f6000170c001408000a3400165400144c001230001130001030000f30000e30000d30000a2c000c2c000a240008180007180006040005000004000003000002000001000 1 6 22 (.L 23 0x1130000d30000c2c00103000116c000a34000a2c001058001b78000a24001654001d78301d5c001c2420147000135420144c00170c0014080003000002000001000006040 12 17) (.L 15 0x1230000f30001130000e30001260000f6000116c001b38001960001b680008643008180007683007180006040 12 18)) = true := g_11.2.2.2.2.2.1
lemma c_121_1e_5l : ckA 8 8 1 5 1 0 5 1 30 0x61575100520351045207620752052103520051275117611461005133621062162116510451075214621652165114619652046200620362036106210 (.X 30 0x1074000c70001070000a50000350001b5000106000144c001b58001a5800191400181400105c00055c00165400144800131c00121c000c44001038000f34000e34000c2c000a200009200007180005100003000002000001000 0 3 4 (.L 13 0x106000105c00107000181400055c000c70000510000c440002102002000001442001000003000 24 16) (.L 21 0x103800107000105c000e34000c7000055c000f34000c2c00191400093c300920001a2c201a58001564201654000a20001b58000a50001b500003500003000 14 16)) = true := g_11.2.2.2.2.2.2.1
lemma c_121_1l_5e : ckA 8 8 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true := g_11.2.2.2.2.2.2.2.1
lemma c_121_5e_9l : ckA 8 8 1 5 5 0 9 1 30 0x752075104620652045204610651045106511451175117619051235200520051035105210062036106210362035110513521105210621061136156211 (.X 31 0x610001d18001d68001770000670001a6c001a6400176000060c001758001354001550001344000b44000f44001244000e44000608001030000f30000e30000d30000b24000a2400092000051c0006100005100003000002000001000 28 6 6 (.L 20 0xb44000f44001344000b24000f30001354000920001030001550001b20301a6c001940301a6400075020051c001d68000510001d180006100006700 17 11) (.L 14 0xb44000f44000e44000b24000f30000e30000a24000d300018283017600016343017580017700006700 17 11)) = true := g_11.2.2.2.2.2.2.2.2.1
lemma c_121_5l_9e : ckA 8 8 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true := g_11.2.2.2.2.2.2.2.2.2.1
lemma c_122_1e_0e : ckA 9 136 1 5 1 0 0 0 41 0x36100615862085104621351185208511362075114511052005103520351052105211052165217521051346204520752076206520621006208521361136210621621165114611051206144510751046106510 (.X 36 0xea000275000265000255000169000188c001488002114001d14001c14000e80001f1c001e1c001d64001c64001b64001a6400185c00145c00165400142400133c00123c00113c00103c000e34000534000530000b20000a200009200007180005100003000002000001000 0 2 21 (.L 13 0x1d14001c14000534001d64001c64000e34001a64000ea00003683003000001a03001000002000 5 29) (.X 7 0x265000148800145c0014240025500002942002000 8 9 4 (.L 23 0x534001d14002114000e34001d64001f84201f1c000e80001b64001e1c00138030133c00126c30123c00237820188c00113c00185c00224430148800145c0014240009200 13 5) (.L 24 0x148800265000118820113c00109820103c00133c00204c200e80000e34000534002114000530001f84201f1c001530201654000718001690000b18200b20000a90200a200009200 34 20))) = true := g_11.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_1l_0l : ckA 9 136 1 5 1 1 0 1 38 0x46214521761075108521761185117511352152116521752105128611361036206511462075206210062006188610052186206510461085204611361106213621061962116520762005138510 (.X 51 0xe04000704000d04000128000f0400010000233c202330002200202230001944001984001960000c2c00197c00256c00246c002330002230001984002060202054001e7c201e54000e70001d70001b6800196000172c20174800164800152400140c00130c001244000714001240001140000f04000e04000704000d04000c2c0001280008242008100007100006100005100003080001000 17 25 14 (.L 14 0x704000e04000710000e70000610001d7000251830256c00247430246c001b680021683019840019440 1 7) (.L 11 0x128000d0400132820130c00023420030800140c0016502016480012440019440 10 1)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_1e_3e : ckA 9 136 1 5 1 0 3 0 36 0x852105258611061585114621752165217611461175116511362106213611621186200513851005127620462065204610751045106510362006203610061062100520351005105210 (.X 32 0x125800108c00128800108400128000107c001e70001d70001b60001a6000196000175000165000155000124c00101c00100c001014001244001004000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 22 (.L 15 0x101c00101400100c001004000710000510000300000100000610000200000c18300c24000a08300a24000b240 7 16) (.L 28 0x108c00108400107c00101c001d8c201d70001b84201b6000197c201960000710001e70001a60000810001778201750001568201550000e20300e34001650000f3400125800133c30124c001244000b44200b240 35 16)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_1l_3l : ckA 9 136 1 5 1 1 3 1 37 0x8621851176214621852175216521861176117511651136210621461136110619621145213521052952110512852086100513851046207520652076104610751065103620062036106210 (.L 63 0xc38000c34000c2c000c6000093820092000073420071000052c200510001850000a20000610001950000328200300000118200100002164302178000200002278000f08002488300f90000f8c001b8c201b68000f90000f8000214c000f74001854000f8c002278002178001f80201f78001378001c74201c68001768001b6800195000185000165c20165000155000124c201240001140000f08000c38000c34000c2c000a200009200007100006100005100003000002000001000 14 12) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_0e_2e : ckA 9 136 1 5 0 0 2 0 36 0x851146117511451165110621361106116211052135115211862085200524861006140513851005127620462075206520761046107510451065103620062036106210351005105210 (.X 32 0x127800126800127000108c00227c00217c00207c001e6c001d6c001c6c001a6000196000125c00101400125800105400125000104c001244001004000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 4 (.L 19 0x125c001258001250001244000f5c200f30000d58200d30000b50200b1c00094420091c000e30000a1c00063820060c00042820040c00050c0 23 18) (.L 25 0x1278001270001268001244001e6c001c6c001a6000094420091c001d6c00196000081c00227430227c00206430207c00022020020000217c00010000238430108c00100400101400050c0 30 18)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_0l_2l : ckA 9 136 1 5 0 1 2 1 37 0x8521861105128511462175216521761146117511651136210621361162118620051385107620462085207520652086107610751065103620062046103610061862104520352005285210 (.L 63 0x229000228c002284002220001f90201f78001d8c201d68001b84201b68000810002078001c6800091000198020195800177020175800112430113800185800123800146000154830145400144c000b4c200b2800146000229000228c002284002078001f78001d68001c68001b6800195800185800175800145400144000110c00143400081400144c001238001138000f40200f38000338000c34200c28000728000b2800091000081000061c20061000051000020c2002000001000 36 34) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_5e_4e : ckA 9 136 1 5 5 0 4 0 30 0x751185110512651145117520451006100620852005218510651075100621051306115211351162113615052005103520351052106210361465204520 (.X 30 0x1c6c00076c000c4c001a7400086c00166c001c6c00156c00076c001a6400016000115c00160c00150c001438001338001238000f38001140000f28000e34000a34000c2c000a240008100007100006100005100003080001000 4 5 10 (.L 22 0x86c001c6c000810001d70201a74000610001a64000018300100000b64200c2c000160000c4c00146030143800133800123800104820114000115c00055c2005100 27 8) (.L 5 0x86c00076c0008100007100005100 27 8)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_5l_4l : ckA 9 136 1 5 5 1 4 1 34 0x7620752062113621062185217521462145216521652046203620352185208620051352110521851075108610761065104618861176118511751146196511051262100620 (.X 37 0x27000114c00114800113c00020000215c000220001d7c001780001f78001d44000c44000270001b60001a6000196000113800175800021800150400144000114c00114800113c00103c000d38200a34000b30200a2c000a2400072020070c00051820050c00040c0002000001000 0 1 4 (.L 15 0x1d4400113c001d7c00103c001f78001440001a78301a60001950301960001b60001c6c3002700002000001000 17 29) (.L 10 0x114800114c00214820215c00204c2017800017580015582015040001000 18 17)) = true := g_11.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_12 :
    ckA 9 136 1 5 5 0 7 0 22 0x8510052152113525062105100620061005130611451046103510651075105210051205206210361062113615 (.L 38 0x1014000510000f14000e1400101800061000033c000338000624000308000b24300b20000a08300a2000081c00033c00033800151c301534001018000d44000d50001350001348001104001014000f14000e14000d30000130000b20000a2000062400081c0006100005100003080001000 5 16) = true ∧
    ckA 9 136 1 5 5 1 7 1 32 0x86108510752086216520462005128521752185207621362146107610062036106521452946216210362065107510851175118611761146196511051362110621 (.L 53 0x27c00027800025800020000127c201228000978200a24001d58201d6c000100001328001b6800015000104c201030000b68200c2c000d50300f34001130000f5400027c000278001d6c001164001c54301c64000864001b6800196000191800176020173c000f38000258000f54000150001328001228001130001030000f34000e34000c2c000a2400072020070c00051820050c00040c0002000001000 31 2) = true ∧
    ckA 9 136 1 5 4 0 6 0 22 0x4611751185110620061035110512052052103524521105110521051365114511621036143611061106216211 (.L 37 0x220000120000a20000920000200000100000a2c000b24000300000b4000150c30075400064030071800141c00075400135030133c00123c00113c000a2c001214001114000b40000f38000d38000d30000b24000a200002200009200001200007180005100003000002000001000 8 2) = true ∧
    ckA 9 136 1 5 4 1 6 1 32 0x86204611361106218510751076114621651175116521752105133620621086107610852075207620621136210620851186118521051245286520462065104618 (.L 54 0x71400081400061400091400191c201764001620201758001418201550000944001e5c001560001244001d78200b74000a60200b28000248300308000b70000c0c001370001f3030137c001e5c00136c000b74001370000b70001a6c200168001764001560001338001758001550001340000944001244000f4020013c000d38200d0c000c0c00040c000b280009140008140007140006140004080003080001000 5 7) = true ∧
    ckA 9 136 1 5 9 0 8 0 34 0x6211351035205210452036114611451165117511761585110510052005126520752035110610062062105211061106218510852005210513361046107614751045106510 (.X 44 0x918000818000718000a1800212800144c000b18000100000b84001c84002128002078001f78001578001478000308001274001b70301b64001a6400196000195c00185c00164c00154c000f4c00144c000e4c001244001030000f34000e34000534000c1c000b18000a180009180008180007180004143004000003000002000001000 0 2 21 (.L 8 0x154c00144c0015780014780020780001803001000002000 19 21) (.L 19 0x144c00164c001478001858201960001f78001a64001d7c301274001068201030001244000c1c0008443008180007180009180002242002000 19 20)) = true ∧
    ckA 9 136 1 5 9 1 8 1 41 0x76214621351035204510452075207511652175213610362065204620451165114611621085208510461052100513861805213511521136210621361162116510751005208511062005108521861986210512 (.X 36 0x288000209c00264c00254c00242400131c00237000227000216400207c001e5c001d5c001c6c001968001960001714001048001648001254000950001230001310001244001038000f38000d28000c28000b280009200007000006000005000004000003000002000001000 8 9 22 (.X 6 0x10480016480012300012540008542009200 10 12 3 (.L 23 0x60000070000050000211820216400131c00171400196800254c001d5c000f68200f38002394302370001b74301c6c001038002270001048001688301648001230000c280 0 6) (.L 16 0x100000300000600002804202880001f0c20207c00211820216400209c001960000d9c200d28000b60200b28000c280 0 1)) (.L 13 0x70000040000050000131c00131000171400264c001e5c0024983024240014783009500009200 0 7)) = true ∧
    ckA 9 136 1 5 9 0 11 0 28 0x611062106108510621145107510361035214521752565216510461005126210062005100520351052100513521105213611461176156511 (.L 47 0xa34000934001934000d2c000a1c00091c001930000c2c00081c000c5000162030163c000e50300f3800153c00185430066000061000051000066c00176c000668001768000a3400193400093400193000066000170c00163c00153c000c5000131400124c301240001140000f38000d2c000c2c000a1c00091c00081c00061000051000020c3002000001000 13 10) = true ∧
    ckA 9 136 1 5 9 1 11 1 36 0x362036103611851146117511051085297510461045107610651035115211752076204620652052103510621186196511451185108520061186100521862006210513621005120620 (.X 32 0x2308002208002138000e20002004001f30001e30001074000174000170001b5c001a5c00195c00185c00165400065400144400134400124400103c000e10000134000c2c000a0c00090c00080c00070c00060c00050c00040c0002000001000 0 2 3 (.L 25 0x80c00040c00060c000a0c000e20000e10000654001b28201b5c00213800165400195c001f84301f30000b58300c2c000f6420103c001e300010740020783020040001740001000002000 3 8) (.L 19 0x90c00050c000a0c00070c001424201444001314201344001b28201b5c00181c20185c001244001a5c0023482023080022682022080002000 3 9)) = true ∧
    ckA 9 136 1 5 8 0 10 0 32 0x75114511651146118510062006100520351005105210361162100512851135110521521135204520752465200611361046107510451076146510051362110621 (.L 59 0xf08000224000200001b08000f3800012400010000066c20060c00103800140400050c001e40301d78001c50301d70001714201754001f7400165400117c301244001648001a48001948001a4c001f74001d78001734001364001d70001b08000f08001848001648001a48001948001854001754001654000d54001404001320000610001244001038000f38000c34300c28000b2800022400012400072030070c00060c00050c00040c0002000001000 2 15) = true ∧
    ckA 9 136 1 5 8 1 10 1 36 0x361176116211362146203620752146216521461165207620621036105210351065117511461075104510651006100510852106208611851105200512062186188528851086200513 (.X 32 0x58400238400138800218000197c000d5c000a5c001e5c001d6c001c6c001368000c5400196000151c001758001550001348001138001038000f38000d18000c18000b18000a180009180008180007180005000004000003000002000001000 14 16 22 (.L 15 0xd18000a18000c18000718000d5c000a5c000c5400151c001758001550001158301138000f50300f380010380 6 13) (.L 28 0x918000818000b18000a18002224201388001220201348001d2c201d6c000a5c001368001c6c001e5c002368202384002070202180001f7830197c0005840019600005000001603001000002000010082010380 6 9)) = true ∧
    ckA 9 136 1 5 1 0 5 1 36 0x462085214520751076203621621185117511052046106520752035205210351086117611362036106510451005126210062006150621862085108520051365114619462175216521 (.X 33 0xd2c00188c000d88001884000f80000d68000d7000187c000d4c001e74000974001b7020046c001a54000f6400185c00155800155000124c200448001130001030000f38000d2c000c2c000a1400091400081400071400061400040c0002000001000 11 12 3 (.L 24 0x91400061400071400097400171820185c00201c200f80001e74001884000f38000278300200001684201558001438201550000100001a54002204300d88000d68000d2c000c2c0 5 9) (.L 16 0x814000614000714001f2020187c00171820185c00201c200f8000188c000f6400118c201130001064201030000c2c0 5 8)) = true ∧
    ckA 9 136 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 136 1 5 5 0 9 1 33 0x752035205211351105218520851036204520051335100611062185110620052052100510451105128619461045107510651065204620621036106511751162113615 (.X 30 0x780001c78001f40001e74001c5c001b5c001a5c00155c00104400191400121400076000175000105800150400140400133400123400113400103c000d3c000e0c000d30000b20000a200009200007180005100003080001000 23 26 13 (.L 15 0x1234001134000d3c00121400104400103c000510001058000b10300b20000a58300a20000920001a24301a5c0 13 18) (.L 22 0x133400113400123400024c200308001044001214000e0c001f40001914001d38201e7400187c300760000664300718001c78000780001c5c001b80301b5c001a5c0 13 19)) = true ∧
    ckA 9 136 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true ∧
    ckA 6 1 2 4 1 0 0 0 22 0x1530052505311420143043211431043004200524542154310530042243205420532054300423043153211531 (.X 22 0xb40000554000350000b0400034c00121c00111c00012800103c000e20000d20000c20000b20000a200009200003180005180007180003100005100003080001000 15 16 6 (.L 12 0x318000310000518000510000554000954200920000b20000a20000b4000102800103c0 6 3) (.X 3 0x308000f0830103c0 0 1 7 (.L 5 0xb20000a20000b040001280001000 8 11) (.L 15 0x920000d20000e2000152430055400123430121c00113830111c00051800071800031800034c00004c3001000 8 9))) = true ∧
    ckA 6 1 2 4 1 1 0 1 14 0x54210430053004225321152904231430432054305420153015285320 (.L 31 0x71401c31410031401440c10071400041c000414000714000614000c18200c28000b2800022c300200000d28000400000d2400040c000d28000c28000b2800092000041c00031c0003140006140002040004000003000002000001000 5 7) = true ∧
    ckA 6 1 2 4 1 0 3 0 20 0x15201430153004300520052504350531053054211531042053200423542004225321543143201420 (.X 19 0x74c001204000744000a10001010000f10000e18000d18000c1800042c000a0c00090c0004200007140001140006140004080003080001000 3 9 6 (.L 18 0xf1000042c00101000042000133c30074c00112c300744001240301204000020300100000714000114000614000c1800093030090c0 4 15) (.L 5 0xa10000408000a0c00030800090c0 4 10)) = true ∧
    ckA 6 1 2 4 1 1 3 1 7 0x422543114394321542115295321 (.L 14 0x60c01820c10020c00c50810050c00060c00050800051800021800050c00040c00020c0002000001000 3 6) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_122_5e_7e : ckA 9 136 1 5 5 0 7 0 22 0x8510052152113525062105100620061005130611451046103510651075105210051205206210361062113615 (.L 38 0x1014000510000f14000e1400101800061000033c000338000624000308000b24300b20000a08300a2000081c00033c00033800151c301534001018000d44000d50001350001348001104001014000f14000e14000d30000130000b20000a2000062400081c0006100005100003080001000 5 16) = true := g_12.1
lemma c_122_5l_7l : ckA 9 136 1 5 5 1 7 1 32 0x86108510752086216520462005128521752185207621362146107610062036106521452946216210362065107510851175118611761146196511051362110621 (.L 53 0x27c00027800025800020000127c201228000978200a24001d58201d6c000100001328001b6800015000104c201030000b68200c2c000d50300f34001130000f5400027c000278001d6c001164001c54301c64000864001b6800196000191800176020173c000f38000258000f54000150001328001228001130001030000f34000e34000c2c000a2400072020070c00051820050c00040c0002000001000 31 2) = true := g_12.2.1
lemma c_122_4e_6e : ckA 9 136 1 5 4 0 6 0 22 0x4611751185110620061035110512052052103524521105110521051365114511621036143611061106216211 (.L 37 0x220000120000a20000920000200000100000a2c000b24000300000b4000150c30075400064030071800141c00075400135030133c00123c00113c000a2c001214001114000b40000f38000d38000d30000b24000a200002200009200001200007180005100003000002000001000 8 2) = true := g_12.2.2.1
lemma c_122_4l_6l : ckA 9 136 1 5 4 1 6 1 32 0x86204611361106218510751076114621651175116521752105133620621086107610852075207620621136210620851186118521051245286520462065104618 (.L 54 0x71400081400061400091400191c201764001620201758001418201550000944001e5c001560001244001d78200b74000a60200b28000248300308000b70000c0c001370001f3030137c001e5c00136c000b74001370000b70001a6c200168001764001560001338001758001550001340000944001244000f4020013c000d38200d0c000c0c00040c000b280009140008140007140006140004080003080001000 5 7) = true := g_12.2.2.2.1
lemma c_122_9e_8e : ckA 9 136 1 5 9 0 8 0 34 0x6211351035205210452036114611451165117511761585110510052005126520752035110610062062105211061106218510852005210513361046107614751045106510 (.X 44 0x918000818000718000a1800212800144c000b18000100000b84001c84002128002078001f78001578001478000308001274001b70301b64001a6400196000195c00185c00164c00154c000f4c00144c000e4c001244001030000f34000e34000534000c1c000b18000a180009180008180007180004143004000003000002000001000 0 2 21 (.L 8 0x154c00144c0015780014780020780001803001000002000 19 21) (.L 19 0x144c00164c001478001858201960001f78001a64001d7c301274001068201030001244000c1c0008443008180007180009180002242002000 19 20)) = true := g_12.2.2.2.2.1
lemma c_122_9l_8l : ckA 9 136 1 5 9 1 8 1 41 0x76214621351035204510452075207511652175213610362065204620451165114611621085208510461052100513861805213511521136210621361162116510751005208511062005108521861986210512 (.X 36 0x288000209c00264c00254c00242400131c00237000227000216400207c001e5c001d5c001c6c001968001960001714001048001648001254000950001230001310001244001038000f38000d28000c28000b280009200007000006000005000004000003000002000001000 8 9 22 (.X 6 0x10480016480012300012540008542009200 10 12 3 (.L 23 0x60000070000050000211820216400131c00171400196800254c001d5c000f68200f38002394302370001b74301c6c001038002270001048001688301648001230000c280 0 6) (.L 16 0x100000300000600002804202880001f0c20207c00211820216400209c001960000d9c200d28000b60200b28000c280 0 1)) (.L 13 0x70000040000050000131c00131000171400264c001e5c0024983024240014783009500009200 0 7)) = true := g_12.2.2.2.2.2.1
lemma c_122_9e_11e : ckA 9 136 1 5 9 0 11 0 28 0x611062106108510621145107510361035214521752565216510461005126210062005100520351052100513521105213611461176156511 (.L 47 0xa34000934001934000d2c000a1c00091c001930000c2c00081c000c5000162030163c000e50300f3800153c00185430066000061000051000066c00176c000668001768000a3400193400093400193000066000170c00163c00153c000c5000131400124c301240001140000f38000d2c000c2c000a1c00091c00081c00061000051000020c3002000001000 13 10) = true := g_12.2.2.2.2.2.2.1
lemma c_122_9l_11l : ckA 9 136 1 5 9 1 11 1 36 0x362036103611851146117511051085297510461045107610651035115211752076204620652052103510621186196511451185108520061186100521862006210513621005120620 (.X 32 0x2308002208002138000e20002004001f30001e30001074000174000170001b5c001a5c00195c00185c00165400065400144400134400124400103c000e10000134000c2c000a0c00090c00080c00070c00060c00050c00040c0002000001000 0 2 3 (.L 25 0x80c00040c00060c000a0c000e20000e10000654001b28201b5c00213800165400195c001f84301f30000b58300c2c000f6420103c001e300010740020783020040001740001000002000 3 8) (.L 19 0x90c00050c000a0c00070c001424201444001314201344001b28201b5c00181c20185c001244001a5c0023482023080022682022080002000 3 9)) = true := g_12.2.2.2.2.2.2.2.1
lemma c_122_8e_10e : ckA 9 136 1 5 8 0 10 0 32 0x75114511651146118510062006100520351005105210361162100512851135110521521135204520752465200611361046107510451076146510051362110621 (.L 59 0xf08000224000200001b08000f3800012400010000066c20060c00103800140400050c001e40301d78001c50301d70001714201754001f7400165400117c301244001648001a48001948001a4c001f74001d78001734001364001d70001b08000f08001848001648001a48001948001854001754001654000d54001404001320000610001244001038000f38000c34300c28000b2800022400012400072030070c00060c00050c00040c0002000001000 2 15) = true := g_12.2.2.2.2.2.2.2.2.1
lemma c_122_8l_10l : ckA 9 136 1 5 8 1 10 1 36 0x361176116211362146203620752146216521461165207620621036105210351065117511461075104510651006100510852106208611851105200512062186188528851086200513 (.X 32 0x58400238400138800218000197c000d5c000a5c001e5c001d6c001c6c001368000c5400196000151c001758001550001348001138001038000f38000d18000c18000b18000a180009180008180007180005000004000003000002000001000 14 16 22 (.L 15 0xd18000a18000c18000718000d5c000a5c000c5400151c001758001550001158301138000f50300f380010380 6 13) (.L 28 0x918000818000b18000a18002224201388001220201348001d2c201d6c000a5c001368001c6c001e5c002368202384002070202180001f7830197c0005840019600005000001603001000002000010082010380 6 9)) = true := g_12.2.2.2.2.2.2.2.2.2.1
lemma c_122_1e_5l : ckA 9 136 1 5 1 0 5 1 36 0x462085214520751076203621621185117511052046106520752035205210351086117611362036106510451005126210062006150621862085108520051365114619462175216521 (.X 33 0xd2c00188c000d88001884000f80000d68000d7000187c000d4c001e74000974001b7020046c001a54000f6400185c00155800155000124c200448001130001030000f38000d2c000c2c000a1400091400081400071400061400040c0002000001000 11 12 3 (.L 24 0x91400061400071400097400171820185c00201c200f80001e74001884000f38000278300200001684201558001438201550000100001a54002204300d88000d68000d2c000c2c0 5 9) (.L 16 0x814000614000714001f2020187c00171820185c00201c200f8000188c000f6400118c201130001064201030000c2c0 5 8)) = true := g_12.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_1l_5e : ckA 9 136 1 5 1 1 5 0 3 0x361506196211 (.L 2 0x2000001000 0 2) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_5e_9l : ckA 9 136 1 5 5 0 9 1 33 0x752035205211351105218520851036204520051335100611062185110620052052100510451105128619461045107510651065204620621036106511751162113615 (.X 30 0x780001c78001f40001e74001c5c001b5c001a5c00155c00104400191400121400076000175000105800150400140400133400123400113400103c000d3c000e0c000d30000b20000a200009200007180005100003080001000 23 26 13 (.L 15 0x1234001134000d3c00121400104400103c000510001058000b10300b20000a58300a20000920001a24301a5c0 13 18) (.L 22 0x133400113400123400024c200308001044001214000e0c001f40001914001d38201e7400187c300760000664300718001c78000780001c5c001b80301b5c001a5c0 13 19)) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_122_5l_9e : ckA 9 136 1 5 5 1 9 0 3 0x761546196511 (.L 2 0x2000001000 0 2) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_200_1e_0e : ckA 6 1 2 4 1 0 0 0 22 0x1530052505311420143043211431043004200524542154310530042243205420532054300423043153211531 (.X 22 0xb40000554000350000b0400034c00121c00111c00012800103c000e20000d20000c20000b20000a200009200003180005180007180003100005100003080001000 15 16 6 (.L 12 0x318000310000518000510000554000954200920000b20000a20000b4000102800103c0 6 3) (.X 3 0x308000f0830103c0 0 1 7 (.L 5 0xb20000a20000b040001280001000 8 11) (.L 15 0x920000d20000e2000152430055400123430121c00113830111c00051800071800031800034c00004c3001000 8 9))) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_200_1l_0l : ckA 6 1 2 4 1 1 0 1 14 0x54210430053004225321152904231430432054305420153015285320 (.L 31 0x71401c31410031401440c10071400041c000414000714000614000c18200c28000b2800022c300200000d28000400000d2400040c000d28000c28000b2800092000041c00031c0003140006140002040004000003000002000001000 5 7) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_200_1e_3e : ckA 6 1 2 4 1 0 3 0 20 0x15201430153004300520052504350531053054211531042053200423542004225321543143201420 (.X 19 0x74c001204000744000a10001010000f10000e18000d18000c1800042c000a0c00090c0004200007140001140006140004080003080001000 3 9 6 (.L 18 0xf1000042c00101000042000133c30074c00112c300744001240301204000020300100000714000114000614000c1800093030090c0 4 15) (.L 5 0xa10000408000a0c00030800090c0 4 10)) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_200_1l_3l : ckA 6 1 2 4 1 1 3 1 7 0x422543114394321542115295321 (.L 14 0x60c01820c10020c00c50810050c00060c00050800051800021800050c00040c00020c0002000001000 3 6) = true := g_12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_13 :
    ckA 6 1 2 4 0 0 2 0 21 0x52104200530043405315430542004220524042304315320153043211431542115211531532143201420 (.X 20 0xf2c000b50001334001234000534001134000b40000f2400051c000b38000938000138000d30000b280009200007180005080004080003080001000 8 9 7 (.L 20 0xb38000b28000b50000b4000013800062830071800045030040800034030030800010000051c0005080013002013340005340012340008483009200 14 11) (.L 5 0xf2c000b38000f240009380009200 11 15)) = true ∧
    ckA 6 1 2 4 0 1 2 1 7 0x1438432054300423542015285320 (.L 14 0x20c00c50810050801440810050c00040c00041400061400040800050800040c00020c0002000001000 3 2) = true ∧
    ckA 7 1 2 4 1 0 0 0 27 0x53104310525653164316421153154315321143154214321053004300524042304220420643064201530543053201430142054204320 (.X 28 0xa5c000b68000a58000b64000b60000a5400174c00164c00154000144800134800104800113c00103c000a38000b20000a34000a30000b1c000a240008140007040006100005100001100003000002000001000 1 7 19 (.L 12 0xa38000a34000a240006383006100003343003000002243002000001100001000007040 14 10) (.X 5 0xb68000b64000b20000b1c0007040 26 11 15 (.L 11 0xa5c000a58000a5400174c00164c001540001348001048001448001a50200b680 23 10) (.L 17 0xa54000a38000a3400154000063830061000033430030000103c00051000050000113c000814001944200b64000b20000b680 21 10))) = true ∧
    ckA 7 1 2 4 1 1 0 1 24 0x43065210531642065205420653005300422642153201530152864315421153154311529532143201430042354306430 (.X 33 0xf28001508000244000f40000200000f5c000f58001624000f28001408001308001508001448001348000d48000d04000244000144000f40000d30000f38000938000d2c000c2c000a1c00081800091400081400071400061400040c0002000001000 0 1 19 (.L 14 0xf28000f40000a1c000c40300d30000714000d040008140001440015202015080002440002000001000 10 15) (.L 9 0xf40000f5c000c40300d3000035c30040c000d040001100001000 16 15)) = true ∧
    ckA 7 1 2 4 1 0 3 0 26 0x5310435052564316521642115315431542153210530043005200423042204206530642015301520543053201430142054204320 (.X 27 0xc64000b58000c60000b54000c5c000b50001648001544001444001340001240001140000c24000b3c000b38000b34000c20000b280009140008040007100006100005100001100003000002000001000 1 8 18 (.L 15 0xb3c000b34000b38000b2800073c3007100006343006100003383003000002283002000001100001000008040 15 11) (.L 19 0xb58000b54000b50000b3c00164800154400144400073c30071000124000114000051000134000091400194c200c64000c24000c200008040 22 11)) = true ∧
    ckA 7 1 2 4 1 1 3 1 11 0x64316531652104226421543143211439542115295321 (.L 26 0x510014210100210010908100910008524110524100508000510000914000908000724000728000724000720000a1400091400080800050800071800021800051000021000040c0002000001000 4 5) = true ∧
    ckA 7 1 2 4 0 0 2 0 26 0x5310431052164211531152153211431542143210530043405240423042204206530643065206420153054305320142054204320 (.X 27 0xc64000c60000c5c000b5800164400154c00144c00114c001240001140000c24000b3c000c20000b38000c1c000b34000c18000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 11 0xc24000c20000c1c000c1800091000081000070400060400040c00010c00050c0 9 12) (.L 22 0xc64000c5c000c60000c1800156430154c00145c30144c00126030124000060400114c001140000100001644000200000b58000a08200b28000b3c00053c30050c0 25 12)) = true ∧
    ckA 7 1 2 4 0 1 2 1 11 0x64306420652054201528532004235430653043201438 (.L 26 0x70800811c10011c00010801c30410830410010c00031c000308000708000408000308000a10000424000a0c00010c00011c00091c00031c0004200007200007140006140004080003080001000 2 7) = true ∧
    ckA 7 1 2 4 9 0 8 0 28 0x420043115200530153014314321143014200520042305311531052115215321042204306421542165256430543064205320432065245420 (.X 35 0xb28001b2c000b24000b48001b2c001110001168000b6000194830190c00176030170c001118001558001138001520000920001408001308000b48001140000f40300f30000d38300d30000830000b2800091c00081c0004040006140004000003000002000001000 0 4 18 (.L 8 0xb28001b2c00142830140800136c3013080002000004000 10 11) (.L 14 0xb24000b28000920001428301408001520000214001558000614001a582011680011180011100004000 9 11)) = true ∧
    ckA 7 1 2 4 9 1 8 1 27 0x143005310431652864200430042064315431042364216430653005304320142054201530543053200422652953211531143154214321 (.X 28 0x1644001a3000116400116000115c001628000c2800151800131800101800065000044800134800113c001138000404001004000f20000e20000634000c2c000a1c00091c00081c00061400040c0002000001000 7 9 6 (.L 9 0x164400113c001138001628000f20000e20000a1c00081c00091c0 17 22) (.X 7 0x151800131800101800065000063400093430091c0 0 2 7 (.X 3 0x11600002603002000 3 4 6 (.L 7 0x131800101800134800100400044800040400040c0 6 19) (.L 12 0x1518000650001a54301a30000b50300c2c000c2800162800164400116400036430040c0 6 21)) (.L 7 0x13180010180013480010040012000001000002000 6 19))) = true ∧
    ckA 7 1 2 4 9 0 11 0 26 0x15301430542053201520643554310431642004230521152143211431432014200530043005200420042205311531532165255421 (.L 43 0x814000614000914000714001820300b60000a18300b2800192430195800151c301654000b5c00165c00115c001140001240000c48300d30001958000b6000115c000b5c00165c001654000d4c00144c001240001140000f40000440000e3c300238000d30000b2800091400081400071400061400031030020c0002000001000 5 8) = true ∧
    ckA 7 1 2 4 9 1 11 1 26 0x5316439043165290521642115311521532114315421432105300423042204206530643065206420153054305320142054204320 (.X 27 0xc64000b60000c5c000b58000c54000b5000143c001344001244000f44001038000f38000c24000b34000c20000c1c000c18000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 11 0xc24000c20000c1c000c1800091000081000070400060400040c00010c00050c0 9 12) (.L 22 0xc64000c54000c5c000c1800136430134400125430124400105c301038000604000f44000f3800010000143c000200000b50000a08200b28000b3400053430050c0 25 12)) = true ∧
    ckA 7 1 2 4 8 0 10 0 15 0x143004300422042014204320643454300520152005301530532065245420 (.L 32 0x21c01c90810021c01ca08100a1c00892811c92810090800091c000928000228000b28200c2c000d30000c2c000e34300938000908000d30000630000c10000c2c00092800091c00021c00081c00051830021400031030020c0002000001000 7 2) = true ∧
    ckA 7 1 2 4 8 1 10 1 26 0x5316431652164211531543154215321053064380430652805200423042204206530642015301520543053201430142054204320 (.X 27 0xc64000b60000b5c000b5800185000174c00164c001548001448001348000c24000b44000c40000b3c000c38000b34000c20000b280009140008040007100006100005100001100003000002000001000 1 8 18 (.L 15 0xb44000b34000b3c000b2800074430071000063430061000033c3003000002283002000001100001000008040 17 11) (.L 19 0xb60000b5c000b58000b4400185000174c00164c000744300710001448001348000510001548000914001954200c64000c24000c200008040 24 11)) = true ∧
    ckA 7 1 2 4 1 0 9 1 27 0x52505310420053064216420652964306530542115315321043054310422643104230431142043201430432114311530542054305320 (.X 28 0x1158001114001a28001328001928001830001730001630000a48000254000a54000c5000130400120400113c000d3c00103c000c38000d2c000c2c000a2400021c00081c0007180005100003000002000001000 0 3 6 (.L 9 0xa54001328000a480002540013040012040002000001000003000 21 10) (.X 7 0x1830001630000c38000c2c00173000035c3003000 6 7 6 (.L 19 0xa54000a2400192800025400042430051000106430103c00021c00111400113c00081c001158001820201830001630000c380006383007180 21 10) (.L 16 0x1630000c2c001158000d2c00113c000d3c00103c001940201928000a5400132800025400130400021c00011c0007180 12 22))) = true ∧
    ckA 7 1 2 4 1 1 9 0 4 0x5321152954216525 (.L 3 0x10c0003080001000 3 1) = true ∧
    ckA 8 65 2 4 1 0 0 0 32 0x75307430043164210531643115315431542153214321143174210530052474311420143064306530543015300430042204206420432053205420052504237420 (.X 28 0x1f04001e04001d04001c5c00155c00016c001868001958001858001758001550001320001220001120001020000f14000e14000d2c000c2c000b10000a1000082400081c00060c00050c00040c0001080001000 3 6 18 (.L 12 0x81c000824001220000f1c300f14000e24300e14000a48300a1000050c00040c00060c0 7 8) (.X 7 0x1f04001e04001d0400016c00010000060020060c0 8 16 7 (.X 1 0x10200 8 18 14 (.L 10 0x1e04001f04000d78200d2c000c7c200c2c000b10000a100012282012200 1 30) (.L 12 0x1d0400016c00147430155000196c30195800155c001758001c5c0013703013200012200 1 29)) (.L 11 0x1d0400016c00147430155000196c3019580015600018580018680010683010200 1 29))) = true ∧
    ckA 8 65 2 4 1 1 0 1 31 0x7530743004314321143104230531653075206520643064217431742174206420652105300422752154211531152964315321543115305430542015285320 (.X 40 0xc34001d64001970001960001230001130000c2c000614001e64001064001d64001664001970001b6800196000035c001558200254000350001344200a4c000404001230001130000f4020023c000e2c200a38000c34000c2c000a180009180009200006200007140006140004000003000002000001000 0 4 7 (.L 8 0x1e64001d6400177820035c0014742003500003000004000 25 30) (.L 14 0x1970001960001a70301b68000960300918001b1400061400071400121c301230000c340004343004000 28 25)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_200_0e_2e : ckA 6 1 2 4 0 0 2 0 21 0x52104200530043405315430542004220524042304315320153043211431542115211531532143201420 (.X 20 0xf2c000b50001334001234000534001134000b40000f2400051c000b38000938000138000d30000b280009200007180005080004080003080001000 8 9 7 (.L 20 0xb38000b28000b50000b4000013800062830071800045030040800034030030800010000051c0005080013002013340005340012340008483009200 14 11) (.L 5 0xf2c000b38000f240009380009200 11 15)) = true := g_13.1
lemma c_200_0l_2l : ckA 6 1 2 4 0 1 2 1 7 0x1438432054300423542015285320 (.L 14 0x20c00c50810050801440810050c00040c00041400061400040800050800040c00020c0002000001000 3 2) = true := g_13.2.1
lemma c_201_1e_0e : ckA 7 1 2 4 1 0 0 0 27 0x53104310525653164316421153154315321143154214321053004300524042304220420643064201530543053201430142054204320 (.X 28 0xa5c000b68000a58000b64000b60000a5400174c00164c00154000144800134800104800113c00103c000a38000b20000a34000a30000b1c000a240008140007040006100005100001100003000002000001000 1 7 19 (.L 12 0xa38000a34000a240006383006100003343003000002243002000001100001000007040 14 10) (.X 5 0xb68000b64000b20000b1c0007040 26 11 15 (.L 11 0xa5c000a58000a5400174c00164c001540001348001048001448001a50200b680 23 10) (.L 17 0xa54000a38000a3400154000063830061000033430030000103c00051000050000113c000814001944200b64000b20000b680 21 10))) = true := g_13.2.2.1
lemma c_201_1l_0l : ckA 7 1 2 4 1 1 0 1 24 0x43065210531642065205420653005300422642153201530152864315421153154311529532143201430042354306430 (.X 33 0xf28001508000244000f40000200000f5c000f58001624000f28001408001308001508001448001348000d48000d04000244000144000f40000d30000f38000938000d2c000c2c000a1c00081800091400081400071400061400040c0002000001000 0 1 19 (.L 14 0xf28000f40000a1c000c40300d30000714000d040008140001440015202015080002440002000001000 10 15) (.L 9 0xf40000f5c000c40300d3000035c30040c000d040001100001000 16 15)) = true := g_13.2.2.2.1
lemma c_201_1e_3e : ckA 7 1 2 4 1 0 3 0 26 0x5310435052564316521642115315431542153210530043005200423042204206530642015301520543053201430142054204320 (.X 27 0xc64000b58000c60000b54000c5c000b50001648001544001444001340001240001140000c24000b3c000b38000b34000c20000b280009140008040007100006100005100001100003000002000001000 1 8 18 (.L 15 0xb3c000b34000b38000b2800073c3007100006343006100003383003000002283002000001100001000008040 15 11) (.L 19 0xb58000b54000b50000b3c00164800154400144400073c30071000124000114000051000134000091400194c200c64000c24000c200008040 22 11)) = true := g_13.2.2.2.2.1
lemma c_201_1l_3l : ckA 7 1 2 4 1 1 3 1 11 0x64316531652104226421543143211439542115295321 (.L 26 0x510014210100210010908100910008524110524100508000510000914000908000724000728000724000720000a1400091400080800050800071800021800051000021000040c0002000001000 4 5) = true := g_13.2.2.2.2.2.1
lemma c_201_0e_2e : ckA 7 1 2 4 0 0 2 0 26 0x5310431052164211531152153211431542143210530043405240423042204206530643065206420153054305320142054204320 (.X 27 0xc64000c60000c5c000b5800164400154c00144c00114c001240001140000c24000b3c000c20000b38000c1c000b34000c18000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 11 0xc24000c20000c1c000c1800091000081000070400060400040c00010c00050c0 9 12) (.L 22 0xc64000c5c000c60000c1800156430154c00145c30144c00126030124000060400114c001140000100001644000200000b58000a08200b28000b3c00053c30050c0 25 12)) = true := g_13.2.2.2.2.2.2.1
lemma c_201_0l_2l : ckA 7 1 2 4 0 1 2 1 11 0x64306420652054201528532004235430653043201438 (.L 26 0x70800811c10011c00010801c30410830410010c00031c000308000708000408000308000a10000424000a0c00010c00011c00091c00031c0004200007200007140006140004080003080001000 2 7) = true := g_13.2.2.2.2.2.2.2.1
lemma c_201_9e_8e : ckA 7 1 2 4 9 0 8 0 28 0x420043115200530153014314321143014200520042305311531052115215321042204306421542165256430543064205320432065245420 (.X 35 0xb28001b2c000b24000b48001b2c001110001168000b6000194830190c00176030170c001118001558001138001520000920001408001308000b48001140000f40300f30000d38300d30000830000b2800091c00081c0004040006140004000003000002000001000 0 4 18 (.L 8 0xb28001b2c00142830140800136c3013080002000004000 10 11) (.L 14 0xb24000b28000920001428301408001520000214001558000614001a582011680011180011100004000 9 11)) = true := g_13.2.2.2.2.2.2.2.2.1
lemma c_201_9l_8l : ckA 7 1 2 4 9 1 8 1 27 0x143005310431652864200430042064315431042364216430653005304320142054201530543053200422652953211531143154214321 (.X 28 0x1644001a3000116400116000115c001628000c2800151800131800101800065000044800134800113c001138000404001004000f20000e20000634000c2c000a1c00091c00081c00061400040c0002000001000 7 9 6 (.L 9 0x164400113c001138001628000f20000e20000a1c00081c00091c0 17 22) (.X 7 0x151800131800101800065000063400093430091c0 0 2 7 (.X 3 0x11600002603002000 3 4 6 (.L 7 0x131800101800134800100400044800040400040c0 6 19) (.L 12 0x1518000650001a54301a30000b50300c2c000c2800162800164400116400036430040c0 6 21)) (.L 7 0x13180010180013480010040012000001000002000 6 19))) = true := g_13.2.2.2.2.2.2.2.2.2.1
lemma c_201_9e_11e : ckA 7 1 2 4 9 0 11 0 26 0x15301430542053201520643554310431642004230521152143211431432014200530043005200420042205311531532165255421 (.L 43 0x814000614000914000714001820300b60000a18300b2800192430195800151c301654000b5c00165c00115c001140001240000c48300d30001958000b6000115c000b5c00165c001654000d4c00144c001240001140000f40000440000e3c300238000d30000b2800091400081400071400061400031030020c0002000001000 5 8) = true := g_13.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_9l_11l : ckA 7 1 2 4 9 1 11 1 26 0x5316439043165290521642115311521532114315421432105300423042204206530643065206420153054305320142054204320 (.X 27 0xc64000b60000c5c000b58000c54000b5000143c001344001244000f44001038000f38000c24000b34000c20000c1c000c18000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 11 0xc24000c20000c1c000c1800091000081000070400060400040c00010c00050c0 9 12) (.L 22 0xc64000c54000c5c000c1800136430134400125430124400105c301038000604000f44000f3800010000143c000200000b50000a08200b28000b3400053430050c0 25 12)) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_8e_10e : ckA 7 1 2 4 8 0 10 0 15 0x143004300422042014204320643454300520152005301530532065245420 (.L 32 0x21c01c90810021c01ca08100a1c00892811c92810090800091c000928000228000b28200c2c000d30000c2c000e34300938000908000d30000630000c10000c2c00092800091c00021c00081c00051830021400031030020c0002000001000 7 2) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_8l_10l : ckA 7 1 2 4 8 1 10 1 26 0x5316431652164211531543154215321053064380430652805200423042204206530642015301520543053201430142054204320 (.X 27 0xc64000b60000b5c000b5800185000174c00164c001548001448001348000c24000b44000c40000b3c000c38000b34000c20000b280009140008040007100006100005100001100003000002000001000 1 8 18 (.L 15 0xb44000b34000b3c000b2800074430071000063430061000033c3003000002283002000001100001000008040 17 11) (.L 19 0xb60000b5c000b58000b4400185000174c00164c000744300710001448001348000510001548000914001954200c64000c24000c200008040 24 11)) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_1e_9l : ckA 7 1 2 4 1 0 9 1 27 0x52505310420053064216420652964306530542115315321043054310422643104230431142043201430432114311530542054305320 (.X 28 0x1158001114001a28001328001928001830001730001630000a48000254000a54000c5000130400120400113c000d3c00103c000c38000d2c000c2c000a2400021c00081c0007180005100003000002000001000 0 3 6 (.L 9 0xa54001328000a480002540013040012040002000001000003000 21 10) (.X 7 0x1830001630000c38000c2c00173000035c3003000 6 7 6 (.L 19 0xa54000a2400192800025400042430051000106430103c00021c00111400113c00081c001158001820201830001630000c380006383007180 21 10) (.L 16 0x1630000c2c001158000d2c00113c000d3c00103c001940201928000a5400132800025400130400021c00011c0007180 12 22))) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_201_1l_9e : ckA 7 1 2 4 1 1 9 0 4 0x5321152954216525 (.L 3 0x10c0003080001000 3 1) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_202_1e_0e : ckA 8 65 2 4 1 0 0 0 32 0x75307430043164210531643115315431542153214321143174210530052474311420143064306530543015300430042204206420432053205420052504237420 (.X 28 0x1f04001e04001d04001c5c00155c00016c001868001958001858001758001550001320001220001120001020000f14000e14000d2c000c2c000b10000a1000082400081c00060c00050c00040c0001080001000 3 6 18 (.L 12 0x81c000824001220000f1c300f14000e24300e14000a48300a1000050c00040c00060c0 7 8) (.X 7 0x1f04001e04001d0400016c00010000060020060c0 8 16 7 (.X 1 0x10200 8 18 14 (.L 10 0x1e04001f04000d78200d2c000c7c200c2c000b10000a100012282012200 1 30) (.L 12 0x1d0400016c00147430155000196c30195800155c001758001c5c0013703013200012200 1 29)) (.L 11 0x1d0400016c00147430155000196c3019580015600018580018680010683010200 1 29))) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_202_1l_0l : ckA 8 65 2 4 1 1 0 1 31 0x7530743004314321143104230531653075206520643064217431742174206420652105300422752154211531152964315321543115305430542015285320 (.X 40 0xc34001d64001970001960001230001130000c2c000614001e64001064001d64001664001970001b6800196000035c001558200254000350001344200a4c000404001230001130000f4020023c000e2c200a38000c34000c2c000a180009180009200006200007140006140004000003000002000001000 0 4 7 (.L 8 0x1e64001d6400177820035c0014742003500003000004000 25 30) (.L 14 0x1970001960001a70301b68000960300918001b1400061400071400121c301230000c340004343004000 28 25)) = true := g_13.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_14 :
    ckA 8 65 2 4 1 0 3 0 31 0x531743104357521052574216431652164211531543154215321753005300430052004237420042204206530642015301520543053201430142054204320 (.X 27 0xd78000b74000d70000b6c000d68000b6400185000174c00164c001548001448001348000d44000b40000b3c000b38000d30000b280009140008040007100006100005100001100003000002000001000 1 8 18 (.L 15 0xb40000b38000b3c000b2800074030071000063830061000033c3003000002283002000001100001000008040 16 11) (.L 24 0xb74000b6c000b64000b4000187420185000176c20174c00166420164c000740300710001448001348000510001548000914001e54200d78001124300d44000d300008302008040 29 11)) = true ∧
    ckA 8 65 2 4 1 1 3 1 27 0x53074206420042254206520743164315431743075304321143915307521652174216421542104237520532115296430532054306530 (.L 42 0x191c000718000744000740001864201858001518201654000344200304000040200100000258000204000234001a34201a5c000c5c000a5c001a5c00191c000258001858001750001654001350201348000f48000744000740000f38000234000b30200b200009282009200005200007180005100003040002040001000 7 25) = true ∧
    ckA 8 65 2 4 0 0 2 0 31 0x531043105217421642115311521532114315421432175300530743004347520052404237420042204206530643065206420153054305320142054204320 (.X 27 0xd78000d74000d70000b6c001a5400195c00185c00155c001650001550000d4c000b48000d44000b40000d3c000b38000d30000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 15 0xd4c000d44000d3c000d3000094c20091000084420081000073c20070400063020060400040c00010c00050c0 19 13) (.L 24 0xd78000d70000d74000d3000197830195c00187030185c00167430165000063020060400155c001550000100001a54000200001b68300b6c000a08200b28000b4800054830050c0 30 13)) = true ∧
    ckA 8 65 2 4 0 1 2 1 15 0x42375306530743064307520652074206420543054204320143853201528 (.L 30 0x50c014c0c100c0c03040c10031003051010c51010050c000510000c14000c10000d30300e34000738000e24000e2c000e34000c14000a2c200a1400050c00082420081000061c2006100001100005100003100003080001000 3 5) = true ∧
    ckA 8 65 2 4 9 0 8 0 26 0x74200420043014201530052015204320143064305320543005211521053115316420542065245321652554210422053004237430 (.X 33 0x180c00170c000f3800030800010000016400013400140c00180c00170c00164800150830153c00135030133c00123c00012c000920001220000f20001244001038000f38000c34300630000a2c30062800091c00081c0006100005100003080001000 25 1 22 (.L 21 0x1638058f38101638000f3805923813d23810123c00123800164800163c00185820180c00170c00164800115c3012440012380010380000403001000001640 14 22) (.L 10 0x180c00170c00166030164800115c3012440012200009200019243001640 3 24)) = true ∧
    ckA 8 65 2 4 9 1 8 1 32 0x64211430153175307528043174207430653043201420042305316430752974317421043005305421143143211530543053205321643154310422042054206420 (.X 28 0x158000c7c001678000c18001d18001c50001b50001a5000195000146000172000165400144c00084800110c00100c000f0c000e0c000d0c000c28000b2800011c00091c00081c0006100005100003080001000 4 5 18 (.X 3 0x100c0005402005100 7 9 6 (.L 12 0x1950001c5000146000006420010000177020172000126020084800011c00081c00091c0 20 25) (.L 21 0x144c001a50001950001d4c301d18000b68300b28000064200100000c18000c28000158000c7c001654000f7c300f0c000254200308000d0c00093430091c0 19 20)) (.L 23 0xe0c000308000d0c001e3830167800150830165400093430091c00015800011c00010000190030195000144c001a50001d4c301d18000b68300b28000610000a100005100 3 14)) = true ∧
    ckA 8 65 2 4 9 0 11 0 27 0x152074200423143014201530053115310521152105300431143143215431643504305320432053216525542105200422042054206420 (.L 42 0x31000100c000328000308001a10301a24001540300954001728301720001608300858000904000804000100001900301960001a2400146000126000196000183c00172000085800095400135030131c00114830111c00100c000e3c300d38000d30000c2c0003280009040008040007140006140003100003080001000 4 3) = true ∧
    ckA 8 65 2 4 9 1 11 1 31 0x531743904317529052174216421153115215321143154214321753005307430752004237420042204206530643065206420153054305320142054204320 (.X 27 0xd78000b74000d70000b6c000d68000b6400184c001754001654001354001448001348000d44000b40000d3c000d38000d30000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 6 (.L 15 0xd44000d3c000d38000d3000094420091000083c20081000073820070400063020060400040c00010c00050c0 17 13) (.L 24 0xd78000d68000d70000d3000177830175400166830165400147030144800063020060400135400134800010000184c000200001960300b64000a08200b28000b4000054030050c0 30 13)) = true ∧
    ckA 8 65 2 4 8 0 10 0 15 0x142005301530052015200430143004220420652454204320532064345430 (.L 29 0xe00038200100e00000200038300108300100308000300000e0c000e08000638200718000d1c000724000e0c00072c000c34300c08000a2c300a080003080008243003200007180002100005100003000002000001000 0 14) = true ∧
    ckA 8 65 2 4 8 1 10 1 31 0x7521043074216521642114207431542105205321153104200422053015307438753043201430543164317420752854206420042305316530543053201520 (.X 27 0x11c001e48001d48001270001b5c001a5c001934000734001260000b5400175400125800155000124c001244000140000f14000e14000d30000b280005240005200007180005100001080003080001000 6 7 19 (.L 24 0x1244001260001e48001270001044300140000a60200b28001b78201b5c001a70201a5c000108000b54001754000308001550000e0c300e140004502005100005240006242007180 17 18) (.L 15 0x124400125800124c001d4800104430014000005830010000194c301934000c74300d3000011c0007340007180 17 18)) = true ∧
    ckA 8 65 2 4 1 0 9 1 32 0x64211531653064305421043005300420743153216431543175291420143043206420542015305430532005317530052504317420743004234321143104227421 (.X 28 0x1b7c001e58001b58001d30001c30001b0c001a0400190400180400170400165000155000014c000e40001240001140000e3c000e2c000d2c000c2c000a100009100008100007100006100005100003080001000 11 13 7 (.L 12 0x610000910000510000f18200e3c001d24201d30001c14201c30000e2c000c2c000d2c0 4 6) (.X 7 0x1a04001804001704000100001904000d64300d2c0 2 3 7 (.L 9 0x100001704001f00201b7c00155c201550001b0c0003500003080 0 1) (.X 3 0x71000021c3003080 15 14 18 (.L 14 0x100001704001f00201b7c00155c201550001b58001650001e58000a78200a10000610000f18200e3c0 0 1) (.L 8 0x1804001a04001260301240001168301140000e40000e3c0 1 24)))) = true ∧
    ckA 8 65 2 4 1 1 9 0 4 0x6525542153211529 (.L 3 0x20c0002040001000 3 2) = true ∧
    ckA 7 1 2 5 1 0 0 0 29 0x5200530062506311630062465311531652153214521453046211631463163211530532015200531632065304630452005234620652005220630 (.X 30 0x74400160400017000015000105000016c001a1000191000071000080c00086000015c00163800154c00144800134800052c00112c001034000f34000e34000b30000b280004240008180007180005080004080003080001000 2 4 16 (.X 13 0x160400015000016c0001000018003008600008180007440007180019100007100004240004080 4 25 8 (.L 13 0x16c000150000c6c300b3000144800112c00134800074400154c0007100009542004240019100 27 1) (.L 9 0x150001604001050001638001034000e34000f3400193c2019100 20 1)) (.L 14 0x16c000170000100000c6c300b30000a70300b2800180030086000052c00080c0005080003080004080 27 1)) = true ∧
    ckA 7 1 2 5 1 1 0 1 22 0x631063065316521052205300523652016304620463016286320653045305320153046214631162916316321 (.L 42 0x61c00081c000614000f20001014201140000f54001150000154300100000d50300d24000300000b2400130c00082c00081c00114000114c000f20000f5400082c00115000130c001148000448000d28001140000f38000c38000d24000c24000b24000a2400020400081c00061c0006140004000003000002000001000 7 6) = true ∧
    ckA 7 1 2 5 1 0 3 0 24 0x62516306520462006310520063005306320162065216531052305354621463116316321052206204520152015305320 (.X 23 0x354000b54000b5c000f58000f50001550000b4c000d14001214000c14001114001014000f38000d24000c20000b280009180008180007180005100003000002000001000 6 7 6 (.L 20 0x1214001014001114000510000248300200000140300100001644300f58000e10300f38000300000f50000354001550000b54000b4c00074c3007180 5 18) (.L 7 0xd14000c14000d24000c200009180008180007180 5 13)) = true ∧
    ckA 7 1 2 5 1 1 3 1 17 0x6300522652146214630462063201630653065200523653145315321153963211629 (.L 24 0x81800071800083000072c000c28000b28000a2400102420103c00053c000f38000830000e3400072c000d04000c28000b28000a240008180007180005100003100003080001000 6 8) = true ∧
    ckA 7 1 2 5 0 0 2 0 26 0x6210531063165200520062406300534452053201520462005234630653005226320163016311621652163214621452115315321 (.X 25 0x1634001934001834001644000d5c00163800152800142800132800122800114000103c000e24000930000d2c000c2c000214000a1400092000071000061000050c00040c0002000001000 8 9 7 (.L 23 0x1634001834000d5c00193400164400016030010000075c30071000066430061000114000020000040c00103c00021400050c00153c201528000a1400132800084c3009200 13 22) (.L 7 0x1634000d2c001638000c2c000e240009300009200 13 22)) = true ∧
    ckA 7 1 2 5 0 1 2 1 17 0x6311631052365206530453053201538632165314631052246216521462016286320 (.L 25 0x50c00051c00040c000718000810000818000f2000103c200e40000c38000e40000f20000e3400023400081000051c000c2c000a2c000a2400081800071800050c00040c0002000001000 3 5) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_202_1e_3e : ckA 8 65 2 4 1 0 3 0 31 0x531743104357521052574216431652164211531543154215321753005300430052004237420042204206530642015301520543053201430142054204320 (.X 27 0xd78000b74000d70000b6c000d68000b6400185000174c00164c001548001448001348000d44000b40000b3c000b38000d30000b280009140008040007100006100005100001100003000002000001000 1 8 18 (.L 15 0xb40000b38000b3c000b2800074030071000063830061000033c3003000002283002000001100001000008040 16 11) (.L 24 0xb74000b6c000b64000b4000187420185000176c20174c00166420164c000740300710001448001348000510001548000914001e54200d78001124300d44000d300008302008040 29 11)) = true := g_14.1
lemma c_202_1l_3l : ckA 8 65 2 4 1 1 3 1 27 0x53074206420042254206520743164315431743075304321143915307521652174216421542104237520532115296430532054306530 (.L 42 0x191c000718000744000740001864201858001518201654000344200304000040200100000258000204000234001a34201a5c000c5c000a5c001a5c00191c000258001858001750001654001350201348000f48000744000740000f38000234000b30200b200009282009200005200007180005100003040002040001000 7 25) = true := g_14.2.1
lemma c_202_0e_2e : ckA 8 65 2 4 0 0 2 0 31 0x531043105217421642115311521532114315421432175300530743004347520052404237420042204206530643065206420153054305320142054204320 (.X 27 0xd78000d74000d70000b6c001a5400195c00185c00155c001650001550000d4c000b48000d44000b40000d3c000b38000d30000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 7 (.L 15 0xd4c000d44000d3c000d3000094c20091000084420081000073c20070400063020060400040c00010c00050c0 19 13) (.L 24 0xd78000d70000d74000d3000197830195c00187030185c00167430165000063020060400155c001550000100001a54000200001b68300b6c000a08200b28000b4800054830050c0 30 13)) = true := g_14.2.2.1
lemma c_202_0l_2l : ckA 8 65 2 4 0 1 2 1 15 0x42375306530743064307520652074206420543054204320143853201528 (.L 30 0x50c014c0c100c0c03040c10031003051010c51010050c000510000c14000c10000d30300e34000738000e24000e2c000e34000c14000a2c200a1400050c00082420081000061c2006100001100005100003100003080001000 3 5) = true := g_14.2.2.2.1
lemma c_202_9e_8e : ckA 8 65 2 4 9 0 8 0 26 0x74200420043014201530052015204320143064305320543005211521053115316420542065245321652554210422053004237430 (.X 33 0x180c00170c000f3800030800010000016400013400140c00180c00170c00164800150830153c00135030133c00123c00012c000920001220000f20001244001038000f38000c34300630000a2c30062800091c00081c0006100005100003080001000 25 1 22 (.L 21 0x1638058f38101638000f3805923813d23810123c00123800164800163c00185820180c00170c00164800115c3012440012380010380000403001000001640 14 22) (.L 10 0x180c00170c00166030164800115c3012440012200009200019243001640 3 24)) = true := g_14.2.2.2.2.1
lemma c_202_9l_8l : ckA 8 65 2 4 9 1 8 1 32 0x64211430153175307528043174207430653043201420042305316430752974317421043005305421143143211530543053205321643154310422042054206420 (.X 28 0x158000c7c001678000c18001d18001c50001b50001a5000195000146000172000165400144c00084800110c00100c000f0c000e0c000d0c000c28000b2800011c00091c00081c0006100005100003080001000 4 5 18 (.X 3 0x100c0005402005100 7 9 6 (.L 12 0x1950001c5000146000006420010000177020172000126020084800011c00081c00091c0 20 25) (.L 21 0x144c001a50001950001d4c301d18000b68300b28000064200100000c18000c28000158000c7c001654000f7c300f0c000254200308000d0c00093430091c0 19 20)) (.L 23 0xe0c000308000d0c001e3830167800150830165400093430091c00015800011c00010000190030195000144c001a50001d4c301d18000b68300b28000610000a100005100 3 14)) = true := g_14.2.2.2.2.2.1
lemma c_202_9e_11e : ckA 8 65 2 4 9 0 11 0 27 0x152074200423143014201530053115310521152105300431143143215431643504305320432053216525542105200422042054206420 (.L 42 0x31000100c000328000308001a10301a24001540300954001728301720001608300858000904000804000100001900301960001a2400146000126000196000183c00172000085800095400135030131c00114830111c00100c000e3c300d38000d30000c2c0003280009040008040007140006140003100003080001000 4 3) = true := g_14.2.2.2.2.2.2.1
lemma c_202_9l_11l : ckA 8 65 2 4 9 1 11 1 31 0x531743904317529052174216421153115215321143154214321753005307430752004237420042204206530643065206420153054305320142054204320 (.X 27 0xd78000b74000d70000b6c000d68000b6400184c001754001654001354001448001348000d44000b40000d3c000d38000d30000b2800091000081000070400060400050c00040c00010c0002000001000 3 5 6 (.L 15 0xd44000d3c000d38000d3000094420091000083c20081000073820070400063020060400040c00010c00050c0 17 13) (.L 24 0xd78000d68000d70000d3000177830175400166830165400147030144800063020060400135400134800010000184c000200001960300b64000a08200b28000b4000054030050c0 30 13)) = true := g_14.2.2.2.2.2.2.2.1
lemma c_202_8e_10e : ckA 8 65 2 4 8 0 10 0 15 0x142005301530052015200430143004220420652454204320532064345430 (.L 29 0xe00038200100e00000200038300108300100308000300000e0c000e08000638200718000d1c000724000e0c00072c000c34300c08000a2c300a080003080008243003200007180002100005100003000002000001000 0 14) = true := g_14.2.2.2.2.2.2.2.2.1
lemma c_202_8l_10l : ckA 8 65 2 4 8 1 10 1 31 0x7521043074216521642114207431542105205321153104200422053015307438753043201430543164317420752854206420042305316530543053201520 (.X 27 0x11c001e48001d48001270001b5c001a5c001934000734001260000b5400175400125800155000124c001244000140000f14000e14000d30000b280005240005200007180005100001080003080001000 6 7 19 (.L 24 0x1244001260001e48001270001044300140000a60200b28001b78201b5c001a70201a5c000108000b54001754000308001550000e0c300e140004502005100005240006242007180 17 18) (.L 15 0x124400125800124c001d4800104430014000005830010000194c301934000c74300d3000011c0007340007180 17 18)) = true := g_14.2.2.2.2.2.2.2.2.2.1
lemma c_202_1e_9l : ckA 8 65 2 4 1 0 9 1 32 0x64211531653064305421043005300420743153216431543175291420143043206420542015305430532005317530052504317420743004234321143104227421 (.X 28 0x1b7c001e58001b58001d30001c30001b0c001a0400190400180400170400165000155000014c000e40001240001140000e3c000e2c000d2c000c2c000a100009100008100007100006100005100003080001000 11 13 7 (.L 12 0x610000910000510000f18200e3c001d24201d30001c14201c30000e2c000c2c000d2c0 4 6) (.X 7 0x1a04001804001704000100001904000d64300d2c0 2 3 7 (.L 9 0x100001704001f00201b7c00155c201550001b0c0003500003080 0 1) (.X 3 0x71000021c3003080 15 14 18 (.L 14 0x100001704001f00201b7c00155c201550001b58001650001e58000a78200a10000610000f18200e3c0 0 1) (.L 8 0x1804001a04001260301240001168301140000e40000e3c0 1 24)))) = true := g_14.2.2.2.2.2.2.2.2.2.2.1
lemma c_202_1l_9e : ckA 8 65 2 4 1 1 9 0 4 0x6525542153211529 (.L 3 0x20c0002040001000 3 2) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_1e_0e : ckA 7 1 2 5 1 0 0 0 29 0x5200530062506311630062465311531652153214521453046211631463163211530532015200531632065304630452005234620652005220630 (.X 30 0x74400160400017000015000105000016c001a1000191000071000080c00086000015c00163800154c00144800134800052c00112c001034000f34000e34000b30000b280004240008180007180005080004080003080001000 2 4 16 (.X 13 0x160400015000016c0001000018003008600008180007440007180019100007100004240004080 4 25 8 (.L 13 0x16c000150000c6c300b3000144800112c00134800074400154c0007100009542004240019100 27 1) (.L 9 0x150001604001050001638001034000e34000f3400193c2019100 20 1)) (.L 14 0x16c000170000100000c6c300b30000a70300b2800180030086000052c00080c0005080003080004080 27 1)) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_1l_0l : ckA 7 1 2 5 1 1 0 1 22 0x631063065316521052205300523652016304620463016286320653045305320153046214631162916316321 (.L 42 0x61c00081c000614000f20001014201140000f54001150000154300100000d50300d24000300000b2400130c00082c00081c00114000114c000f20000f5400082c00115000130c001148000448000d28001140000f38000c38000d24000c24000b24000a2400020400081c00061c0006140004000003000002000001000 7 6) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_1e_3e : ckA 7 1 2 5 1 0 3 0 24 0x62516306520462006310520063005306320162065216531052305354621463116316321052206204520152015305320 (.X 23 0x354000b54000b5c000f58000f50001550000b4c000d14001214000c14001114001014000f38000d24000c20000b280009180008180007180005100003000002000001000 6 7 6 (.L 20 0x1214001014001114000510000248300200000140300100001644300f58000e10300f38000300000f50000354001550000b54000b4c00074c3007180 5 18) (.L 7 0xd14000c14000d24000c200009180008180007180 5 13)) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_1l_3l : ckA 7 1 2 5 1 1 3 1 17 0x6300522652146214630462063201630653065200523653145315321153963211629 (.L 24 0x81800071800083000072c000c28000b28000a2400102420103c00053c000f38000830000e3400072c000d04000c28000b28000a240008180007180005100003100003080001000 6 8) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_0e_2e : ckA 7 1 2 5 0 0 2 0 26 0x6210531063165200520062406300534452053201520462005234630653005226320163016311621652163214621452115315321 (.X 25 0x1634001934001834001644000d5c00163800152800142800132800122800114000103c000e24000930000d2c000c2c000214000a1400092000071000061000050c00040c0002000001000 8 9 7 (.L 23 0x1634001834000d5c00193400164400016030010000075c30071000066430061000114000020000040c00103c00021400050c00153c201528000a1400132800084c3009200 13 22) (.L 7 0x1634000d2c001638000c2c000e240009300009200 13 22)) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_210_0l_2l : ckA 7 1 2 5 0 1 2 1 17 0x6311631052365206530453053201538632165314631052246216521462016286320 (.L 25 0x50c00051c00040c000718000810000818000f2000103c200e40000c38000e40000f20000e3400023400081000051c000c2c000a2c000a2400081800071800050c00040c0002000001000 3 5) = true := g_14.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_15 :
    ckA 7 1 2 5 5 0 4 0 28 0x520153105306530152045300531063116311621652153214521452065200522532015300620162006301630462463200523062163214625 (.X 33 0x360000354000334000308001b30001130001068000350000c6400036000166000172c00162c000354001350301304001208301204000b38000c2400113c00103c000334000e34000c1c000b2800082430081000061c3006100005100003080001000 10 11 6 (.L 15 0x334000354000e34001a54301068000b3800103c00172c00113c001b5c201b30001130000c64000a64300b280 13 3) (.L 7 0x360000334001660000e3400162c000b38000b280 24 3)) = true ∧
    ckA 7 1 2 5 5 1 4 1 20 0x16316321053015305320453065304628652046301630632006300523063146316531052246296521 (.L 31 0x1108001044300f4000021c000f3800091c300920000e34000a20000634000e34000614001314301348000448001108000f40000f38000a34000634000e3400062c000c2c000a2000092000021c00061400040c00020c0002000001000 2 17) = true ∧
    ckA 7 1 2 5 5 0 7 0 25 0x1530063006205320152045206520052005230631163106211621462563210531153145355321462016206320163005220530 (.L 41 0x160400170400010000014400045830040c00025c30030800180030185400144430155000050c00154c00054800134800104800185400154c00170400160400155000102400103400054800134800104800014400103c000e3c300e28000c34300c28000b2800082430081800071800050c00040c0003080001000 1 22) = true ∧
    ckA 7 1 2 5 5 1 7 1 13 0x4620632046301630063065206530052365214629052265314539 (.L 17 0x628000614000b28000714000c1c000c2c00092c000b2800062800082420080800040800071400061400040c0002040001000 10 6) = true ∧
    ckA 7 1 2 5 4 0 6 0 25 0x4621063105310522652145210620162006301630152106211631053015305321153163204624052305216321162153204534 (.L 39 0x510001614001714000534000e10300938000858300920000c5c30033000023430030800132400036000144c001460000360001714001614001454001254001054000b5400144c00132400114830111c000f40300f1c000938000534000330000a2c300a040009200007180005100003080001000 4 5) = true ∧
    ckA 7 1 2 5 4 1 6 1 13 0x4631632116310631653146210522652105234628652065304538 (.L 17 0x614000818000714000830000b1c000b30000830000b280009282009100008180007140006140004040004080003080001000 5 6) = true ∧
    ckA 7 1 2 5 1 0 5 1 22 0x530462016316321463165310631163005230625653063204630063065200522462965214530452015305320 (.X 27 0xd2c000d1c000d3c00133c301348000d2c000b0c00065400141c000d1c001428001148001348001140000640000d3c000a38000d30000b24000a240006200007080006100005100003000002000001000 0 1 7 (.L 7 0xd2c000d1c000b0c0007080003000002000001000 11 13) (.L 12 0xd1c000d2c00141c000b24001428000a24000a380008382006200006540001543001000 7 13)) = true ∧
    ckA 7 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 1 2 5 1 0 0 0 34 0x520063005301520752106241530063105310522753153204520753076306530653146201630463063200625453115310523652075206521532145214621163146316321 (.X 36 0x216000206000187c00031800167800187400067400187000166c001424001a2400192400185c00115c00112c00165400102000152000144800094c00124c001238001104001034000f34000e34000930000b14000a1400091c00081c0006100005100003000002000001000 7 8 22 (.X 6 0x1424001a2400192400094c00091c00081c0 0 2 6 (.L 21 0x206000185c001874000f80300f3400115c000674000e3400112c000610001238000b14000510001448000a14001424001928201924001a240002683002000 24 32) (.L 18 0x142400094c00144800124c001238000e34000f3400203c20206000187400185c00067400115c0003180011040003000001000002000 9 20)) (.L 14 0x206000216000187c000f80300f34001e84301678001b7c30166c00103400165400102000152000081c0 24 32)) = true ∧
    ckA 8 1 2 5 1 1 0 1 29 0x6307531053075216531463165200631753076307520762005230522762165214621153046204630632116311629163063201628532065304530 (.X 42 0x1540001440001340001240001140000f68001648001644001c3c001b3c00193c001b60000f6800090400015000014c001934000a5800185c001648001720001644001540001440001340001240001140000f38000d38000d3000083000022c00081c000a1000091000051000081800071800050c00040c0002000001000 4 5 7 (.L 7 0x144000134000015000014c0009040009100005100 16 20) (.L 17 0x154000144000075430081c00015000172000010000185c000200001b6000022c001b3c001a2c200f68001c3c0005703005100 16 21)) = true ∧
    ckA 8 1 2 5 1 0 3 0 31 0x625653076300630753165311520062053201530053505301631463176217521632165214621052205200523063116204630163063207520462045206520 (.X 32 0x32400097800102c001d18000b68000970001d70000b6c001a64001164000158001660000b5c001654000950000b3c000b4c001238001138001034000f34000e30000d30000b280009200007100006100002100005100003000002000001000 0 3 21 (.L 17 0xb5c000b6c000b28000b4c00075c30071000056c30051000182830166000154c3016540002100001580002000001000003000 23 11) (.L 22 0xb6c000b6800102c000b3c00056c300510001a64001034000f34000610001164000d30001d18001138000e30001d700012380009700008482009200003240003000 27 11)) = true ∧
    ckA 8 1 2 5 1 1 3 1 27 0x63176317531653176217521652146311631462116296321453115395321052206300523753065307620752065204630163046206320 (.L 54 0x92000091800091400096800081c00061000051000126830123c00031c00011000133c00030000010000135c00020000195c000a08200b28000b64000b54001550000b64000968000b60001338000b58001240000b5400195c00135c00185c000e5c00165000115000155000133c00123c00113c00103c000e30000d30000b2800092000091800091400031c00081c0006100001100005100003000002000001000 8 9) = true ∧
    ckA 8 1 2 5 0 0 2 0 31 0x631053106217521652116314621162163211531452153210630053406240523052205207630753065307620752065204630163046206320452015205320 (.X 32 0xf78000f74000f70000e6c001868001b6800146800195800185800175800154c00144c000f30000e48000f2c000e44000f24000e40000f20000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 13 0xf30000f2c000f24000f20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 15) (.L 25 0xf78000f70000f74000f2000197830195800177030175800157430154c00081c00185800144c00021c001868001468000200001b68000100000e6c000d04200e34000e4800054830050c0 30 15)) = true ∧
    ckA 8 1 2 5 0 1 2 1 27 0x63175316531762175216521463116314621632105220630052376307530653076207520652046301630462016286320453015385320 (.L 54 0x106400105c00105800103c00196000175400165400063c30060c00146000125400070c00144400124400072c001344000d2c001a4c200e68000e34000e24000920000e6800106400105c001058001460001960001754001254001654001444001344001244000e3400103c000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 25 16) = true ∧
    ckA 8 1 2 5 5 0 4 0 31 0x1520453005307521652105314521153153210631163106211621462563210620162006301630653005237530752045206520532015306320462405220520 (.X 37 0x1b04001c04000a64000a24000100001e14000574000b74000828001528001328000f04001b04001c04001868001b6800051c000a6400185800175800145430144000124c301240001140000134000e3c300e0c000c34300c0c000b24000a240008180007180005100003080001000 7 5 13 (.L 7 0x100001c04001e00301e1400047030051000051c0 0 1) (.L 18 0x1b04001c04001b68000470300510001868000574001858000b74001758000b2400195c200a64000a2400082800081800071800051c0 1 27)) = true ∧
    ckA 8 1 2 5 5 1 4 1 27 0x653106317620153053200523752045307530763046316530632116317531063005300522652046287521762146296521163046306320 (.X 32 0x1544001564000b24000a24001068000c6800154800156000154400156400182000135800175800155000085000133c00123c00113c001038000f04000e34000c24000624000b24000524000a2400081c00060c00050c00040c0002000001000 0 2 6 (.L 7 0x154800154400123c00113c000f040001000002000 18 21) (.L 17 0x1564001548000d64300e3400123c00103800133c001068001358000c68001758000c24000a5c200a24000b2400022c3002000 25 21)) = true ∧
    ckA 8 1 2 5 5 0 7 0 26 0x75200620153065204520062116210631163146256321162016304620632005200630052353201520053115314535532105220530 (.L 41 0x160000124000100000128000e60300e2c000d24300d2c00170030075c000628300718000c2c00075400163000165400166400086400163000084800016000085000075c00165400075400135030133c00114830113c00103c000e2c000d2c000c2c0001280001240008140007180004143004080003080001000 24 1) = true ∧
    ckA 8 1 2 5 5 1 7 1 24 0x63075217621763165204620463076207520063163201630052275311631652146296530052375306321653145394631 (.L 45 0xe14000510001014000f1400093830032400061000104c00133c000300001118001348000200001134000d48001408000d3000104c00142c00173020172c00162c000b5400133c001620001520001134001408001348000d48001118001014000f14000e14000d30000b2800022800032400020400081c0006100005100003000002000001000 5 14) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_210_5e_4e : ckA 7 1 2 5 5 0 4 0 28 0x520153105306530152045300531063116311621652153214521452065200522532015300620162006301630462463200523062163214625 (.X 33 0x360000354000334000308001b30001130001068000350000c6400036000166000172c00162c000354001350301304001208301204000b38000c2400113c00103c000334000e34000c1c000b2800082430081000061c3006100005100003080001000 10 11 6 (.L 15 0x334000354000e34001a54301068000b3800103c00172c00113c001b5c201b30001130000c64000a64300b280 13 3) (.L 7 0x360000334001660000e3400162c000b38000b280 24 3)) = true := g_15.1
lemma c_210_5l_4l : ckA 7 1 2 5 5 1 4 1 20 0x16316321053015305320453065304628652046301630632006300523063146316531052246296521 (.L 31 0x1108001044300f4000021c000f3800091c300920000e34000a20000634000e34000614001314301348000448001108000f40000f38000a34000634000e3400062c000c2c000a2000092000021c00061400040c00020c0002000001000 2 17) = true := g_15.2.1
lemma c_210_5e_7e : ckA 7 1 2 5 5 0 7 0 25 0x1530063006205320152045206520052005230631163106211621462563210531153145355321462016206320163005220530 (.L 41 0x160400170400010000014400045830040c00025c30030800180030185400144430155000050c00154c00054800134800104800185400154c00170400160400155000102400103400054800134800104800014400103c000e3c300e28000c34300c28000b2800082430081800071800050c00040c0003080001000 1 22) = true := g_15.2.2.1
lemma c_210_5l_7l : ckA 7 1 2 5 5 1 7 1 13 0x4620632046301630063065206530052365214629052265314539 (.L 17 0x628000614000b28000714000c1c000c2c00092c000b2800062800082420080800040800071400061400040c0002040001000 10 6) = true := g_15.2.2.2.1
lemma c_210_4e_6e : ckA 7 1 2 5 4 0 6 0 25 0x4621063105310522652145210620162006301630152106211631053015305321153163204624052305216321162153204534 (.L 39 0x510001614001714000534000e10300938000858300920000c5c30033000023430030800132400036000144c001460000360001714001614001454001254001054000b5400144c00132400114830111c000f40300f1c000938000534000330000a2c300a040009200007180005100003080001000 4 5) = true := g_15.2.2.2.2.1
lemma c_210_4l_6l : ckA 7 1 2 5 4 1 6 1 13 0x4631632116310631653146210522652105234628652065304538 (.L 17 0x614000818000714000830000b1c000b30000830000b280009282009100008180007140006140004040004080003080001000 5 6) = true := g_15.2.2.2.2.2.1
lemma c_210_1e_5l : ckA 7 1 2 5 1 0 5 1 22 0x530462016316321463165310631163005230625653063204630063065200522462965214530452015305320 (.X 27 0xd2c000d1c000d3c00133c301348000d2c000b0c00065400141c000d1c001428001148001348001140000640000d3c000a38000d30000b24000a240006200007080006100005100003000002000001000 0 1 7 (.L 7 0xd2c000d1c000b0c0007080003000002000001000 11 13) (.L 12 0xd1c000d2c00141c000b24001428000a24000a380008382006200006540001543001000 7 13)) = true := g_15.2.2.2.2.2.2.1
lemma c_210_1l_5e : ckA 7 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true := g_15.2.2.2.2.2.2.2.1
lemma c_211_1e_0e : ckA 8 1 2 5 1 0 0 0 34 0x520063005301520752106241530063105310522753153204520753076306530653146201630463063200625453115310523652075206521532145214621163146316321 (.X 36 0x216000206000187c00031800167800187400067400187000166c001424001a2400192400185c00115c00112c00165400102000152000144800094c00124c001238001104001034000f34000e34000930000b14000a1400091c00081c0006100005100003000002000001000 7 8 22 (.X 6 0x1424001a2400192400094c00091c00081c0 0 2 6 (.L 21 0x206000185c001874000f80300f3400115c000674000e3400112c000610001238000b14000510001448000a14001424001928201924001a240002683002000 24 32) (.L 18 0x142400094c00144800124c001238000e34000f3400203c20206000187400185c00067400115c0003180011040003000001000002000 9 20)) (.L 14 0x206000216000187c000f80300f34001e84301678001b7c30166c00103400165400102000152000081c0 24 32)) = true := g_15.2.2.2.2.2.2.2.2.1
lemma c_211_1l_0l : ckA 8 1 2 5 1 1 0 1 29 0x6307531053075216531463165200631753076307520762005230522762165214621153046204630632116311629163063201628532065304530 (.X 42 0x1540001440001340001240001140000f68001648001644001c3c001b3c00193c001b60000f6800090400015000014c001934000a5800185c001648001720001644001540001440001340001240001140000f38000d38000d3000083000022c00081c000a1000091000051000081800071800050c00040c0002000001000 4 5 7 (.L 7 0x144000134000015000014c0009040009100005100 16 20) (.L 17 0x154000144000075430081c00015000172000010000185c000200001b6000022c001b3c001a2c200f68001c3c0005703005100 16 21)) = true := g_15.2.2.2.2.2.2.2.2.2.1
lemma c_211_1e_3e : ckA 8 1 2 5 1 0 3 0 31 0x625653076300630753165311520062053201530053505301631463176217521632165214621052205200523063116204630163063207520462045206520 (.X 32 0x32400097800102c001d18000b68000970001d70000b6c001a64001164000158001660000b5c001654000950000b3c000b4c001238001138001034000f34000e30000d30000b280009200007100006100002100005100003000002000001000 0 3 21 (.L 17 0xb5c000b6c000b28000b4c00075c30071000056c30051000182830166000154c3016540002100001580002000001000003000 23 11) (.L 22 0xb6c000b6800102c000b3c00056c300510001a64001034000f34000610001164000d30001d18001138000e30001d700012380009700008482009200003240003000 27 11)) = true := g_15.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_1l_3l : ckA 8 1 2 5 1 1 3 1 27 0x63176317531653176217521652146311631462116296321453115395321052206300523753065307620752065204630163046206320 (.L 54 0x92000091800091400096800081c00061000051000126830123c00031c00011000133c00030000010000135c00020000195c000a08200b28000b64000b54001550000b64000968000b60001338000b58001240000b5400195c00135c00185c000e5c00165000115000155000133c00123c00113c00103c000e30000d30000b2800092000091800091400031c00081c0006100001100005100003000002000001000 8 9) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_0e_2e : ckA 8 1 2 5 0 0 2 0 31 0x631053106217521652116314621162163211531452153210630053406240523052205207630753065307620752065204630163046206320452015205320 (.X 32 0xf78000f74000f70000e6c001868001b6800146800195800185800175800154c00144c000f30000e48000f2c000e44000f24000e40000f20000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 13 0xf30000f2c000f24000f20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 15) (.L 25 0xf78000f70000f74000f2000197830195800177030175800157430154c00081c00185800144c00021c001868001468000200001b68000100000e6c000d04200e34000e4800054830050c0 30 15)) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_0l_2l : ckA 8 1 2 5 0 1 2 1 27 0x63175316531762175216521463116314621632105220630052376307530653076207520652046301630462016286320453015385320 (.L 54 0x106400105c00105800103c00196000175400165400063c30060c00146000125400070c00144400124400072c001344000d2c001a4c200e68000e34000e24000920000e6800106400105c001058001460001960001754001254001654001444001344001244000e3400103c000e30000708000e28000610000e24000d2c00072c000c2c00022c000a2000052000092000070c00060c00050c00040c0002000001000 25 16) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5e_4e : ckA 8 1 2 5 5 0 4 0 31 0x1520453005307521652105314521153153210631163106211621462563210620162006301630653005237530752045206520532015306320462405220520 (.X 37 0x1b04001c04000a64000a24000100001e14000574000b74000828001528001328000f04001b04001c04001868001b6800051c000a6400185800175800145430144000124c301240001140000134000e3c300e0c000c34300c0c000b24000a240008180007180005100003080001000 7 5 13 (.L 7 0x100001c04001e00301e1400047030051000051c0 0 1) (.L 18 0x1b04001c04001b68000470300510001868000574001858000b74001758000b2400195c200a64000a2400082800081800071800051c0 1 27)) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5l_4l : ckA 8 1 2 5 5 1 4 1 27 0x653106317620153053200523752045307530763046316530632116317531063005300522652046287521762146296521163046306320 (.X 32 0x1544001564000b24000a24001068000c6800154800156000154400156400182000135800175800155000085000133c00123c00113c001038000f04000e34000c24000624000b24000524000a2400081c00060c00050c00040c0002000001000 0 2 6 (.L 7 0x154800154400123c00113c000f040001000002000 18 21) (.L 17 0x1564001548000d64300e3400123c00103800133c001068001358000c68001758000c24000a5c200a24000b2400022c3002000 25 21)) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5e_7e : ckA 8 1 2 5 5 0 7 0 26 0x75200620153065204520062116210631163146256321162016304620632005200630052353201520053115314535532105220530 (.L 41 0x160000124000100000128000e60300e2c000d24300d2c00170030075c000628300718000c2c00075400163000165400166400086400163000084800016000085000075c00165400075400135030133c00114830113c00103c000e2c000d2c000c2c0001280001240008140007180004143004080003080001000 24 1) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5l_7l : ckA 8 1 2 5 5 1 7 1 24 0x63075217621763165204620463076207520063163201630052275311631652146296530052375306321653145394631 (.L 45 0xe14000510001014000f1400093830032400061000104c00133c000300001118001348000200001134000d48001408000d3000104c00142c00173020172c00162c000b5400133c001620001520001134001408001348000d48001118001014000f14000e14000d30000b2800022800032400020400081c0006100005100003000002000001000 5 14) = true := g_15.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_16 :
    ckA 8 1 2 5 4 0 6 0 26 0x15211531532105301530162105210621063116314521752153204534052263216521462105230531062016200630163046246320 (.L 42 0x131c00071800121c00111c00194c30195c00181830185c001448300a50001044300a40000f5c000a20000f24000920000e24000e2c00162c000f5c00195c00185c000b0c001558301534000a5000131c00121c00111c000a40000f24000e24000d30000b14000a2000092000071800041430040000020c3002000001000 7 19) = true ∧
    ckA 8 1 2 5 4 1 6 1 24 0x63146211630652176304631753076217521063075206321163163206530453846300523762065310522753165204628 (.L 45 0x100c000f0c00030800033800105000143c000408001538301528001650001210000a1c000c58000c4800091c000c2c001324000c5800172c20065c00064c00165000105000152800063400143c001324000c4800121000064400094400100c000f0c000338000d04000920000c2c000a1c00091c00081c0006140001140004080003080001000 3 16) = true ∧
    ckA 8 1 2 5 9 0 8 0 33 0x53106301531462016300520752076246520532105236530753045301530452063201620062116210620063116316321452146217521762565210522053053201520 (.X 47 0x36c000318000308001f0c000330001c7c301070000f3030103c001a58001d40001844001650001868002058000b58001874001f0c001778001d4000163800107000036c001354001864001a6400184400172000165000155000130400120400110400103c000d38300d24000330000a2c30092800091c0006140008100007100006100005100003080001000 22 26 20 (.L 10 0x30800036c00120830120400006c300100001104001844001868001a580 2 3) (.L 15 0x318000308000610001208301204000810001304001720001354001778001550002078202058001650001a580 6 3)) = true ∧
    ckA 8 1 2 5 9 1 8 1 34 0x5321153115201631063175307630653045307628532015300531452105307629052075314520462165217521462046301630632063216531463105236520752005220630 (.X 36 0x1484001c68002180001a6c000f5c001f5c000778001a28001d10001c10001b10001a64001764000460001758000454000640001434001304001204001104001004000f0c000b0c000738000d38000d30000130000b20000a200009200007140006140004080003080001000 8 9 7 (.L 11 0x408001c10001b10000308001c68001a6c000b0c001a28000b20000a200009200 2 4) (.X 7 0x13040011040010040001300001000009003009200 12 13 21 (.L 21 0x1104001304001f44301f5c00164c301758000f5c000f0c000308000408000454001d10002054302180001e74300778001484000738001434000d38000d300 1 17) (.L 20 0x408001c10001d10000308001c68001e74300778000f0c001a64000714000f5c001764000614001758000640001358201304001004000130000d300 2 4))) = true ∧
    ckA 8 1 2 5 9 0 11 0 30 0x153153211520163006211621063116316321532015300620052006304621052305316521762505220530453175356531752045204620652063201620 (.L 48 0x1128000a24001028001228001b44301b5000132430144c001a4030016800004830010000045000010c000408000308000508000538000e34001d34301d70001c20000450001b5000016800053800173800193800186430185400165c30165400153c00144c001228001128001028000f3000010c000e34000c2c000a240008180007180005080004080003080001000 10 17) = true ∧
    ckA 8 1 2 5 9 1 11 1 31 0x631753905317629062175216521163146211621632115314521532106300523052205207630753065307620752065204630163046206320452015205320 (.X 32 0xf78000e74000f70000e6c000f68000e64001660001960001260001750001650001550001344001244000f30000e40000f2c000f24000f20000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 13 0xf30000f2c000f24000f20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 15) (.L 25 0xf78000f68000f70000f2000177830175000156830155000137030134400081c00165000124400021c001660001260000200001960000100000e64000d04200e34000e4000054030050c0 30 15)) = true ∧
    ckA 8 1 2 5 8 0 10 0 32 0x16301620632015301621052005300630063105314620462175216521052206204520052306216520762475204530753465305320152045211531532163211631 (.L 60 0xe34001738001638000e28001b3430016c00005c300100000358300308000c28000150000408000f3000144800044800063c00134800061400114c001a14201a44001944001844001140000614001f60301f74001e40301d78001d54000150001c6430067000016c001a4400194400184400063c00173800163800114c001530000f30001448000448001348001140000c2c000624000f24000e34000c28000b2800091c00081c0006140004080003080001000 13 14) = true ∧
    ckA 8 1 2 5 8 1 10 1 31 0x1630162015201530532065304630632016310520063005307521062076210522753146316531652163214621452046206520753876307628063175200523 (.X 32 0x1778000464000b48001774001c68000868001b68001760001960000b40000a3400171c000a5800153c000e3c00143c00133c00123c00113c00103c000e30000d30000b24000a240008180007180006040005000004000003000002000001000 1 6 22 (.L 22 0x143c000e3c00123c00103c001e50301778000e30000b48000b40001760000d30000b24001960000a34000a24000464000a580004000002582002000001000006040 15 20) (.L 17 0x153c00133c00143c00113c001c54301c68001b4c301b68001e50301778001d4430177400086800171c0008180007180006040 15 21)) = true ∧
    ckA 8 1 2 5 1 0 5 1 28 0x4620153016310630053005227531632165314631453046300625753006317520652053204520653005237630762175214629652163201630 (.X 30 0xb6c000a44001b04000a68000140000b3000195000185800155800175800055800045800154c001448001348000e20001120001020000f1c000e1c000d1c000c1c000b24000a240008180007180005080004080003080001000 0 1 6 (.L 21 0xd1c000e1c000c1c001934301950000e20000b30001448001120000b24001348000a44000a2400154c000a680015580017682017580018580000603001000 7 13) (.L 11 0xc1c000e1c000718000b30000e20000818000b6c001020001b040001400001000 7 12)) = true ∧
    ckA 8 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 1 2 5 5 0 9 1 31 0x520153076290530152045214630532115316530453005317530052365217521532046207520452065200621162106311631462563210522063063201630 (.X 32 0xd04001e0c001940001d3800037000036c000e6800016000195c001854001548001758000e5000155000134400124400113000112400111c00033c00103c000e2c000d28000c28000b2800082430081000061c3006100005100003080001000 10 12 21 (.L 14 0x30800036c001e0c000008300100001d6c301d38001a78300e68000d04000e2c000d28000b28000c280 2 3) (.L 21 0x33c00030800036c00103c000008300100001d6c301d38001940000160000e5000195c001854001550001758001548001358201344001244001130000c280 15 3)) = true ∧
    ckA 8 1 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 129 2 5 1 0 0 0 39 0x53085317531463106240630753063211631152065315320153015314531532105318520062506318630853005236530763075214621452165210520052285211630463063204620752045206520 (.X 36 0x2620000894002470001c8c00237c000888000884000f80001f30001b04001f78001b74001c60001b6800195c00185c000b5c001640001540001440001340001240001140000f14000f38000d28000c28000b2800082400081c0003100006100005100003000002000001000 0 2 22 (.L 14 0x884000824002620000684300610001d24301b74001a98301b68000310001b040003000001000002000 33 8) (.X 7 0x16400013400012400011400015400002542002000 4 6 7 (.L 9 0x1140001240002044200f80000e48200f38000f140005100006100 16 17) (.X 5 0x89400081c0008840006843006100 23 25 6 (.L 16 0x89400081c002494202470000d1c200d28001c8c000c2800237c001f30001f7800137820134000164000195830195c0 37 8) (.L 11 0x89400081c002494202470000d1c200d28001c60000b2800185c000b5c00195c0 37 8)))) = true ∧
    ckA 9 129 2 5 1 1 0 1 36 0x863106318531852176317531653186217621752165214631163146211629632106308530052205300523852075306530862076207520652046301630462016286320453015305320 (.X 48 0x114c00114000118c000f88001184001180001a80201a64000f48000f3800093820092000118c000f88001184001170001754001180001f74001874001e74001b70201b64001664001a6400185000175000165000155000114c000f48001140000f2c000610000f38000730000d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 34 15 8 (.L 11 0x118c001184001f8c201f74001e84201e7400187400185000175000225c200f880 35 17) (.L 14 0x114c00114000064c30060c00014030010000070c000200000730000230000d30001234300f48000f880 19 17)) = true ∧
    ckA 9 129 2 5 1 0 3 0 36 0x852106207521163085318621462106301631763063216521762105300522052075314631653115301520532065304630752045204620652006318520062505358630052363201620 (.X 32 0x235400158800188400200400157c001874001578001d6400157000196c001a3400194800185c001558001550001344001244001038000f38000a38000124000130000d30000b20000a200009200007080006080005080004080003080001000 8 11 21 (.L 17 0x1558001550001570001588001058301038000f50300f38002070302004000088300100000a38000124000a20000920000b200 22 21) (.L 27 0x235400157800157c00157000218c20188400177820185c00137c201344002070302004001874001244000130001d64001948000d3000196c001a3400076c200708000368300308000608000b18200b200 21 35)) = true ∧
    ckA 9 129 2 5 1 1 3 1 34 0x1630852086217621463075306530853075216521462146318531753106318631453185216531763153211539632116291631052206300523862076206320462065207520 (.L 60 0x668000614000680001c68201c6c000414200110000080200100001d6c00010800064c001d0c00030800094c300b2400210c00162c00078420081c00163c000f3800123830084800084000162c001d0c00210c000680001f20001520001e7c201878001d6c001c6c00066800194020186400164400185c000b5c00163c00145420143c00113c00064c000848001134000840000f38000b28000d30000b24000a2400081c0006140001100003080001080001000 26 6) = true ∧
    ckA 9 129 2 5 0 0 2 0 36 0x63105310621852175216521163146211621632115314521532186300630853005348620062405238520052205207630753065307620752065204630163046206320452015205320 (.X 32 0x108c001088001084000e80001c78001f78001878001d68001c68001b6800195c00185c001058000e54001050000e4c001048000e4400103c000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 6 (.L 17 0x105800105000104800103c000c58200c28000b50200b2800094820091c00083c20081c00062800041c00060c00040c00050c0 22 16) (.L 27 0x108c00108400108800103c001d8c301d68001b84301b6800198830195c00083c20081c001c6800185c00021c001c78001878000200001f7800010000207c300e80000d04200e34000e5400055430050c0 35 16)) = true ∧
    ckA 9 129 2 5 0 1 2 1 34 0x631853186218521753165317621752165214631163146216321863005220630052385207630853075306530862076207520652046301630462016286320453015385320 (.L 61 0x138000137c001378001348001d80201d70001b7c201b64001a78201a6400064830060c00187000166400070c001854001654000730001754000f3000215c20118400143c30115000114000094020092000118400138000137c001378001870001d70001b64001664001a6400185400175400165400115000134800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 32 19) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_211_4e_6e : ckA 8 1 2 5 4 0 6 0 26 0x15211531532105301530162105210621063116314521752153204534052263216521462105230531062016200630163046246320 (.L 42 0x131c00071800121c00111c00194c30195c00181830185c001448300a50001044300a40000f5c000a20000f24000920000e24000e2c00162c000f5c00195c00185c000b0c001558301534000a5000131c00121c00111c000a40000f24000e24000d30000b14000a2000092000071800041430040000020c3002000001000 7 19) = true := g_16.1
lemma c_211_4l_6l : ckA 8 1 2 5 4 1 6 1 24 0x63146211630652176304631753076217521063075206321163163206530453846300523762065310522753165204628 (.L 45 0x100c000f0c00030800033800105000143c000408001538301528001650001210000a1c000c58000c4800091c000c2c001324000c5800172c20065c00064c00165000105000152800063400143c001324000c4800121000064400094400100c000f0c000338000d04000920000c2c000a1c00091c00081c0006140001140004080003080001000 3 16) = true := g_16.2.1
lemma c_211_9e_8e : ckA 8 1 2 5 9 0 8 0 33 0x53106301531462016300520752076246520532105236530753045301530452063201620062116210620063116316321452146217521762565210522053053201520 (.X 47 0x36c000318000308001f0c000330001c7c301070000f3030103c001a58001d40001844001650001868002058000b58001874001f0c001778001d4000163800107000036c001354001864001a6400184400172000165000155000130400120400110400103c000d38300d24000330000a2c30092800091c0006140008100007100006100005100003080001000 22 26 20 (.L 10 0x30800036c00120830120400006c300100001104001844001868001a580 2 3) (.L 15 0x318000308000610001208301204000810001304001720001354001778001550002078202058001650001a580 6 3)) = true := g_16.2.2.1
lemma c_211_9l_8l : ckA 8 1 2 5 9 1 8 1 34 0x5321153115201631063175307630653045307628532015300531452105307629052075314520462165217521462046301630632063216531463105236520752005220630 (.X 36 0x1484001c68002180001a6c000f5c001f5c000778001a28001d10001c10001b10001a64001764000460001758000454000640001434001304001204001104001004000f0c000b0c000738000d38000d30000130000b20000a200009200007140006140004080003080001000 8 9 7 (.L 11 0x408001c10001b10000308001c68001a6c000b0c001a28000b20000a200009200 2 4) (.X 7 0x13040011040010040001300001000009003009200 12 13 21 (.L 21 0x1104001304001f44301f5c00164c301758000f5c000f0c000308000408000454001d10002054302180001e74300778001484000738001434000d38000d300 1 17) (.L 20 0x408001c10001d10000308001c68001e74300778000f0c001a64000714000f5c001764000614001758000640001358201304001004000130000d300 2 4))) = true := g_16.2.2.2.1
lemma c_211_9e_11e : ckA 8 1 2 5 9 0 11 0 30 0x153153211520163006211621063116316321532015300620052006304621052305316521762505220530453175356531752045204620652063201620 (.L 48 0x1128000a24001028001228001b44301b5000132430144c001a4030016800004830010000045000010c000408000308000508000538000e34001d34301d70001c20000450001b5000016800053800173800193800186430185400165c30165400153c00144c001228001128001028000f3000010c000e34000c2c000a240008180007180005080004080003080001000 10 17) = true := g_16.2.2.2.2.1
lemma c_211_9l_11l : ckA 8 1 2 5 9 1 11 1 31 0x631753905317629062175216521163146211621632115314521532106300523052205207630753065307620752065204630163046206320452015205320 (.X 32 0xf78000e74000f70000e6c000f68000e64001660001960001260001750001650001550001344001244000f30000e40000f2c000f24000f20000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 7 (.L 13 0xf30000f2c000f24000f20000c28000b2800091c00081c00062800041c00060c00040c00050c0 12 15) (.L 25 0xf78000f68000f70000f2000177830175000156830155000137030134400081c00165000124400021c001660001260000200001960000100000e64000d04200e34000e4000054030050c0 30 15)) = true := g_16.2.2.2.2.2.1
lemma c_211_8e_10e : ckA 8 1 2 5 8 0 10 0 32 0x16301620632015301621052005300630063105314620462175216521052206204520052306216520762475204530753465305320152045211531532163211631 (.L 60 0xe34001738001638000e28001b3430016c00005c300100000358300308000c28000150000408000f3000144800044800063c00134800061400114c001a14201a44001944001844001140000614001f60301f74001e40301d78001d54000150001c6430067000016c001a4400194400184400063c00173800163800114c001530000f30001448000448001348001140000c2c000624000f24000e34000c28000b2800091c00081c0006140004080003080001000 13 14) = true := g_16.2.2.2.2.2.2.1
lemma c_211_8l_10l : ckA 8 1 2 5 8 1 10 1 31 0x1630162015201530532065304630632016310520063005307521062076210522753146316531652163214621452046206520753876307628063175200523 (.X 32 0x1778000464000b48001774001c68000868001b68001760001960000b40000a3400171c000a5800153c000e3c00143c00133c00123c00113c00103c000e30000d30000b24000a240008180007180006040005000004000003000002000001000 1 6 22 (.L 22 0x143c000e3c00123c00103c001e50301778000e30000b48000b40001760000d30000b24001960000a34000a24000464000a580004000002582002000001000006040 15 20) (.L 17 0x153c00133c00143c00113c001c54301c68001b4c301b68001e50301778001d4430177400086800171c0008180007180006040 15 21)) = true := g_16.2.2.2.2.2.2.2.1
lemma c_211_1e_5l : ckA 8 1 2 5 1 0 5 1 28 0x4620153016310630053005227531632165314631453046300625753006317520652053204520653005237630762175214629652163201630 (.X 30 0xb6c000a44001b04000a68000140000b3000195000185800155800175800055800045800154c001448001348000e20001120001020000f1c000e1c000d1c000c1c000b24000a240008180007180005080004080003080001000 0 1 6 (.L 21 0xd1c000e1c000c1c001934301950000e20000b30001448001120000b24001348000a44000a2400154c000a680015580017682017580018580000603001000 7 13) (.L 11 0xc1c000e1c000718000b30000e20000818000b6c001020001b040001400001000 7 12)) = true := g_16.2.2.2.2.2.2.2.2.1
lemma c_211_1l_5e : ckA 8 1 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true := g_16.2.2.2.2.2.2.2.2.2.1
lemma c_211_5e_9l : ckA 8 1 2 5 5 0 9 1 31 0x520153076290530152045214630532115316530453005317530052365217521532046207520452065200621162106311631462563210522063063201630 (.X 32 0xd04001e0c001940001d3800037000036c000e6800016000195c001854001548001758000e5000155000134400124400113000112400111c00033c00103c000e2c000d28000c28000b2800082430081000061c3006100005100003080001000 10 12 21 (.L 14 0x30800036c001e0c000008300100001d6c301d38001a78300e68000d04000e2c000d28000b28000c280 2 3) (.L 21 0x33c00030800036c00103c000008300100001d6c301d38001940000160000e5000195c001854001550001758001548001358201344001244001130000c280 15 3)) = true := g_16.2.2.2.2.2.2.2.2.2.2.1
lemma c_211_5l_9e : ckA 8 1 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1e_0e : ckA 9 129 2 5 1 0 0 0 39 0x53085317531463106240630753063211631152065315320153015314531532105318520062506318630853005236530763075214621452165210520052285211630463063204620752045206520 (.X 36 0x2620000894002470001c8c00237c000888000884000f80001f30001b04001f78001b74001c60001b6800195c00185c000b5c001640001540001440001340001240001140000f14000f38000d28000c28000b2800082400081c0003100006100005100003000002000001000 0 2 22 (.L 14 0x884000824002620000684300610001d24301b74001a98301b68000310001b040003000001000002000 33 8) (.X 7 0x16400013400012400011400015400002542002000 4 6 7 (.L 9 0x1140001240002044200f80000e48200f38000f140005100006100 16 17) (.X 5 0x89400081c0008840006843006100 23 25 6 (.L 16 0x89400081c002494202470000d1c200d28001c8c000c2800237c001f30001f7800137820134000164000195830195c0 37 8) (.L 11 0x89400081c002494202470000d1c200d28001c60000b2800185c000b5c00195c0 37 8)))) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1l_0l : ckA 9 129 2 5 1 1 0 1 36 0x863106318531852176317531653186217621752165214631163146211629632106308530052205300523852075306530862076207520652046301630462016286320453015305320 (.X 48 0x114c00114000118c000f88001184001180001a80201a64000f48000f3800093820092000118c000f88001184001170001754001180001f74001874001e74001b70201b64001664001a6400185000175000165000155000114c000f48001140000f2c000610000f38000730000d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 34 15 8 (.L 11 0x118c001184001f8c201f74001e84201e7400187400185000175000225c200f880 35 17) (.L 14 0x114c00114000064c30060c00014030010000070c000200000730000230000d30001234300f48000f880 19 17)) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1e_3e : ckA 9 129 2 5 1 0 3 0 36 0x852106207521163085318621462106301631763063216521762105300522052075314631653115301520532065304630752045204620652006318520062505358630052363201620 (.X 32 0x235400158800188400200400157c001874001578001d6400157000196c001a3400194800185c001558001550001344001244001038000f38000a38000124000130000d30000b20000a200009200007080006080005080004080003080001000 8 11 21 (.L 17 0x1558001550001570001588001058301038000f50300f38002070302004000088300100000a38000124000a20000920000b200 22 21) (.L 27 0x235400157800157c00157000218c20188400177820185c00137c201344002070302004001874001244000130001d64001948000d3000196c001a3400076c200708000368300308000608000b18200b200 21 35)) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1l_3l : ckA 9 129 2 5 1 1 3 1 34 0x1630852086217621463075306530853075216521462146318531753106318631453185216531763153211539632116291631052206300523862076206320462065207520 (.L 60 0x668000614000680001c68201c6c000414200110000080200100001d6c00010800064c001d0c00030800094c300b2400210c00162c00078420081c00163c000f3800123830084800084000162c001d0c00210c000680001f20001520001e7c201878001d6c001c6c00066800194020186400164400185c000b5c00163c00145420143c00113c00064c000848001134000840000f38000b28000d30000b24000a2400081c0006140001100003080001080001000 26 6) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_0e_2e : ckA 9 129 2 5 0 0 2 0 36 0x63105310621852175216521163146211621632115314521532186300630853005348620062405238520052205207630753065307620752065204630163046206320452015205320 (.X 32 0x108c001088001084000e80001c78001f78001878001d68001c68001b6800195c00185c001058000e54001050000e4c001048000e4400103c000e34000c28000628000b2800091c00041c00081c00021c00060c00050c00040c0002000001000 3 5 6 (.L 17 0x105800105000104800103c000c58200c28000b50200b2800094820091c00083c20081c00062800041c00060c00040c00050c0 22 16) (.L 27 0x108c00108400108800103c001d8c301d68001b84301b6800198830195c00083c20081c001c6800185c00021c001c78001878000200001f7800010000207c300e80000d04200e34000e5400055430050c0 35 16)) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_0l_2l : ckA 9 129 2 5 0 1 2 1 34 0x631853186218521753165317621752165214631163146216321863005220630052385207630853075306530862076207520652046301630462016286320453015385320 (.L 61 0x138000137c001378001348001d80201d70001b7c201b64001a78201a6400064830060c00187000166400070c001854001654000730001754000f3000215c20118400143c30115000114000094020092000118400138000137c001378001870001d70001b64001664001a6400185400175400165400115000134800113800070800112c000610001140000f30000730000d38200d30000230000a2c200a2000052000092000070c00060c00050c00040c0002000001000 32 19) = true := g_16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_17 :
    ckA 9 129 2 5 5 0 4 0 34 0x1531062185210520852085300522053053217521452165210630163015201530753045306530062016200631163146257520632116215320652045206320462405230531 (.X 38 0x174000170000100002004001b6800078030081c002164000c04002004001f6c001e6c00156c001b38000174000170001b6800195c00185800175800145430140c00131800121800101800113c00103c000d38300334000b30300b20000a2000091400081c0006100005100003080001000 4 6 12 (.L 7 0x1e6c001b680013783013180012683012180006100 27 30) (.L 21 0x1b68001f6c00126830121800187c20185800101800175800103c00195c00113c002164001c443001700000842001000001740009742009140005100006100 26 27)) = true ∧
    ckA 9 129 2 5 5 1 4 1 34 0x8531063006310531853076307530653086217621752105238630163146316321652146291630463063201531453153210522852185207520862076204628652065317531 (.X 38 0x2124002024001e58001d58001654000920002124002024001924001f58000758000558001e58001d58001c68001b68000e6800014c00186420184400172020174400165400144800134800012c001140000f34000e34000c28000b2800092000061c2006080004142004080003080001000 0 1 22 (.L 11 0x1f58001e5800147c301448000c78300c28001348000b2800014c00012c0001000 22 31) (.L 14 0x1654001d58001c54201c68001b74201b68000e68000e34000f3400203c2020240021240000842001000 21 22)) = true ∧
    ckA 9 129 2 5 5 0 7 0 27 0x852006200630652075201620163046206320053006311631062116214625632105230531153145355321052205204520153015205320 (.L 43 0x54400051000191400181400024430020000011030010000156430154800146030144800030000134800035c00174c00175800035c001a58301a28000e2800102800191400181400174c001758001548001448001348000544000f40300f2c000d38300d2c000c2c000a240008243008180007180005100003000002000001000 17 5) = true ∧
    ckA 9 129 2 5 5 1 7 1 31 0x630752076207530763185317531652046208520853006310523862086217621852175214629652116316321653046306320163046316531453905228631 (.L 53 0x1348001548001244001448000a4c300a24001d54201d5c001c44201770001b5020086c00042400175800081c00040c00065800061c001a0c000614000068300100001e14201e04001004001904001d5c00013800177000086c00040c001a0c00186420180c001758000658001548001448001348001244000f40200f2c000d38200d2c000c2c000a2400042400081c00061c0006140004080003080001000 18 19) = true ∧
    ckA 9 129 2 5 4 0 6 0 27 0x852105310530153015211531532045345321052245210621063105230521652175211621163146216321063016300620162046246320 (.L 43 0xd3c000d38000d30000d6400093c30091800083830081800163030164800156430154800071800124000072c00102c000b28001a28301168000d6400111400116000176030145c00164800154800144c00124000110c00072c00102c000d3c000d38000d30000b2800091800081800071800041430040000020c3002000001000 15 13) = true ∧
    ckA 9 129 2 5 4 1 6 1 31 0x8621863075217621063075316531852105228531632016300523063116314631652163214621763085307530862076208520752046286520463065304538 (.L 54 0x166800165400165c00167800136830144c001954201960001c5c201c38001b78201b3800025000183c000e30000204000f34000d3000012c001034001d2c301274001140201244000250001678000848001274001c38001b3800166800020400196000183c00165c00165400144c001228001218001244001034000f34000e30000d3000012c00092820012400072020070c00051820050c00040c0002000001000 26 22) = true ∧
    ckA 9 129 2 5 9 0 8 0 36 0x452153211531462106310621053115304530853015206530753053201631052005306321162105238520852116300620162063204520462005220630752065207624652175217625 (.X 49 0x1d4000106800103c001f40001e4000157c30125400117830124400141c00131c00073800071800228c00230800228400186c001280000280001f40001e40001d40001c58001b5800106800166400185c001624000204001254000c1c00141c00131c00124400103c000738000d18300d28000b30300b2800082800051000091000081000071800050c00040c0002000001000 4 5 22 (.L 9 0x131c00141c001c4c301c580019503016640016240009100005100 7 19) (.L 19 0x73800131c000138200204001c4c301c58002308001b5800228c00186c00228400185c001d84201d40001a5c30106800103c00053c2005100 14 7)) = true ∧
    ckA 9 129 2 5 9 1 8 1 39 0x152015304631452075214621653175316521852086288630063146204630753053204530053006308531852105200531632116316530763005228629153145215321632016306520752005238530 (.X 36 0x169800169400168c002090000e9000230c00190c002278001830000e84001e8400207c001e1c001d04001c04001b04001a04001914001814000c5c001654000c5400142800132800122800112800102800013c000e34000c2c000a240008180007180005100003080001000 4 5 7 (.X 7 0x142800122800112800102800132800044c3005100 10 17 10 (.L 22 0x1d04000100001a04000274200308001700200c5c000d68300e3400230c000c54000e9000168c00165400209000169400207c00149420142800127c3012280011280 1 29) (.L 24 0x102800142800264030169800255030169400168c00230c000308001d08301d04001a0400013c000d68300e3400083c300818000e84000718001e84001e1c0022780011883011280 10 16)) (.L 14 0x1d04000100001b04000274200308001700200c5c000b6c200c2c00190c0018300019140018140005100 1 29)) = true ∧
    ckA 9 129 2 5 9 0 11 0 31 0x1531532116310530063185200630162045317535653106211621062063214621052205207520462065206521762515304520152053206320163005230531 (.L 51 0xe44000e60001b38000e3400174430170c00026030030800076c300710000534300510000b0c000610000b28000628000c28001930301904000100001e00301e74001a04001674001e74001c68301070001b38001a04001904000e6000014c000b0c00170c00165000155000124c301048000e4400103c00093c000e34000c28000b280006280009200007100006100005100003080001000 17 14) = true ∧
    ckA 9 129 2 5 9 1 11 1 36 0x752105318520062106317520452165207620863053211531853906308521853045201520532005238620753086296530763046301630462063201621163105220520652163214621 (.X 32 0x1c4c00028c00108800108400108000107c001c78000274001974001c20001c6c00106800196000171000161000151000105000134400124400103c000a30000e30000434000c2c000a1c00091c00081c00060400050400040c0002000001000 7 9 6 (.L 17 0x105000106800108400103c000e50200e30000b68200c2c001e84201c78001b3c201c6c000a30001c20000a1c00081c00091c0 20 16) (.L 27 0x108800108000107c00108400188830196000068030060400057c300504001e84201c78001974000100001c4c00027400020000134400028c00124400158c30151000034820040c00161000095830091c0 34 16)) = true ∧
    ckA 9 129 2 5 8 0 10 0 19 0x520163006201620053005220630632015304520532015204620762465204530753446306530 (.L 46 0x11c01cb04100b0400011c02c80411c804100120004920100904024004100900000920000120000b1c00081c00121c200d48000d38000d30000b04000a38300a2000081c000100000d40000d4800113030112c000f40300f2c000d38000d30000b18000324000b04000904000b20000320000a2000092000081c0006100005100003000002000001000 7 1) = true ∧
    ckA 9 129 2 5 8 1 10 1 36 0x163186280631863075310630852165307630052086218531152016301620463063205320153085386531632146314621762175216521462075204520652005238520053005220620 (.X 32 0x1c50000c38000e8c002210002110000480000f7c001e04001d04001c6c00016800016400016000174800064800164c00154c00144c00084c001244000440000f34000e34000c24000b24000a2400081400071400061400040c0001080001000 5 7 22 (.L 17 0x1e0400010000016800010800167830164c00150030154c00176830174800110830124400084c0006480008140006140007140 1 30) (.L 27 0x164001d04000160001e04000b64200b24000a74200a24001f60200f7c00167830164c000c24000f3400144c000c38000e34001c50000e8c001c6c00218c20211000206c30048000040c00070c2007140 25 1)) = true ∧
    ckA 9 129 2 5 1 0 5 1 34 0x4630763063211631753015308520063185308630062505237531463165316530453006300530853105225320752046204520652063201630852175218621762146296521 (.X 34 0xf34000e3400214800211c00128000147c001f78001274001c30001b58001a5800195800185800175800154c00144c001244000c44000728001034000334000f34000e34000d14000c24000b20000a2000092000071800041420040000020c2002000001000 6 7 6 (.L 24 0x1958001b58001a58001d64201274000b6c200b20001e68301f7800124400092000147c000c44000c2400144c001c3000154c000f70200f34000e54300e340010340006403007180 22 25) (.L 14 0x1858001958001b58002060201280001d64201274000b6c200b20002148000a2000211c0007280007180 22 24)) = true ∧
    ckA 9 129 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 129 2 5 5 0 9 1 34 0x8521063005318530052005306320163046300631163115204530752145216521852005230621162153201530632146256530753053211531052286294520462075206520 (.X 34 0x107800104400058400058000107c001060001078000574001b08000570001b64001b68001524001924001760300b5c00033400163400153400131c00144800134800104400103c000e3c300b38000d30000b280009200007180005100003000002000001000 0 1 22 (.L 14 0x574000570000580001674301634000c70300d30001a80301b68000334001b080003000002000001000 29 5) (.L 24 0x584000570000580001484201448000c70300d30001a80301b68001348001534001b6400131c001524001924000718000920001f1820107c001e203010780010440001442001000 33 5)) = true ∧
    ckA 9 129 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true ∧
    ckA 8 17 2 6 1 0 0 0 36 0x462007315620072546301631462107306320163006315621473117316321162173214721072476315731762057205630062306217630573076215721473017300622063073204720 (.X 30 0x236c000b88000b38000e84000b80001b7c000340001578001574000370001b68000b6400181c00031c00174c00164c00155000134800034400103c000e34000b24000c24000b280009200007180005040004040003080001000 1 4 6 (.L 9 0xb24000b38000920000e340005202005040000342001000004040 9 11) (.X 6 0x34000031c0003080003700004703004040 7 3 12 (.L 16 0xb64000b28000b88001e6430157800142830155000168830164c00157400134800187430181c00064830071800031c0 25 11) (.L 19 0xb88000b38000b2400168830164c000e84000c2400174c00238420236c001f30201b7c000f5c30103c001b6800034000026820030800031c0 34 11))) = true ∧
    ckA 8 17 2 6 1 1 0 1 27 0x463047315731073006307631062276216320163057214721173173211729473047201728173073205630573057207620073176300623 (.L 44 0x165000175000115830124400085c30081c001a48000b1c00066830060400052c300504000100000300000310000200000e08300e34001934001a48001864301854001750001650001550001350001340001244000920000f40200d3c000e30000d30000b1c000a10200a1c00091c00081c0006040005040003100003000002000001000 20 22) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_212_5e_4e : ckA 9 129 2 5 5 0 4 0 34 0x1531062185210520852085300522053053217521452165210630163015201530753045306530062016200631163146257520632116215320652045206320462405230531 (.X 38 0x174000170000100002004001b6800078030081c002164000c04002004001f6c001e6c00156c001b38000174000170001b6800195c00185800175800145430140c00131800121800101800113c00103c000d38300334000b30300b20000a2000091400081c0006100005100003080001000 4 6 12 (.L 7 0x1e6c001b680013783013180012683012180006100 27 30) (.L 21 0x1b68001f6c00126830121800187c20185800101800175800103c00195c00113c002164001c443001700000842001000001740009742009140005100006100 26 27)) = true := g_17.1
lemma c_212_5l_4l : ckA 9 129 2 5 5 1 4 1 34 0x8531063006310531853076307530653086217621752105238630163146316321652146291630463063201531453153210522852185207520862076204628652065317531 (.X 38 0x2124002024001e58001d58001654000920002124002024001924001f58000758000558001e58001d58001c68001b68000e6800014c00186420184400172020174400165400144800134800012c001140000f34000e34000c28000b2800092000061c2006080004142004080003080001000 0 1 22 (.L 11 0x1f58001e5800147c301448000c78300c28001348000b2800014c00012c0001000 22 31) (.L 14 0x1654001d58001c54201c68001b74201b68000e68000e34000f3400203c2020240021240000842001000 21 22)) = true := g_17.2.1
lemma c_212_5e_7e : ckA 9 129 2 5 5 0 7 0 27 0x852006200630652075201620163046206320053006311631062116214625632105230531153145355321052205204520153015205320 (.L 43 0x54400051000191400181400024430020000011030010000156430154800146030144800030000134800035c00174c00175800035c001a58301a28000e2800102800191400181400174c001758001548001448001348000544000f40300f2c000d38300d2c000c2c000a240008243008180007180005100003000002000001000 17 5) = true := g_17.2.2.1
lemma c_212_5l_7l : ckA 9 129 2 5 5 1 7 1 31 0x630752076207530763185317531652046208520853006310523862086217621852175214629652116316321653046306320163046316531453905228631 (.L 53 0x1348001548001244001448000a4c300a24001d54201d5c001c44201770001b5020086c00042400175800081c00040c00065800061c001a0c000614000068300100001e14201e04001004001904001d5c00013800177000086c00040c001a0c00186420180c001758000658001548001448001348001244000f40200f2c000d38200d2c000c2c000a2400042400081c00061c0006140004080003080001000 18 19) = true := g_17.2.2.2.1
lemma c_212_4e_6e : ckA 9 129 2 5 4 0 6 0 27 0x852105310530153015211531532045345321052245210621063105230521652175211621163146216321063016300620162046246320 (.L 43 0xd3c000d38000d30000d6400093c30091800083830081800163030164800156430154800071800124000072c00102c000b28001a28301168000d6400111400116000176030145c00164800154800144c00124000110c00072c00102c000d3c000d38000d30000b2800091800081800071800041430040000020c3002000001000 15 13) = true := g_17.2.2.2.2.1
lemma c_212_4l_6l : ckA 9 129 2 5 4 1 6 1 31 0x8621863075217621063075316531852105228531632016300523063116314631652163214621763085307530862076208520752046286520463065304538 (.L 54 0x166800165400165c00167800136830144c001954201960001c5c201c38001b78201b3800025000183c000e30000204000f34000d3000012c001034001d2c301274001140201244000250001678000848001274001c38001b3800166800020400196000183c00165c00165400144c001228001218001244001034000f34000e30000d3000012c00092820012400072020070c00051820050c00040c0002000001000 26 22) = true := g_17.2.2.2.2.2.1
lemma c_212_9e_8e : ckA 9 129 2 5 9 0 8 0 36 0x452153211531462106310621053115304530853015206530753053201631052005306321162105238520852116300620162063204520462005220630752065207624652175217625 (.X 49 0x1d4000106800103c001f40001e4000157c30125400117830124400141c00131c00073800071800228c00230800228400186c001280000280001f40001e40001d40001c58001b5800106800166400185c001624000204001254000c1c00141c00131c00124400103c000738000d18300d28000b30300b2800082800051000091000081000071800050c00040c0002000001000 4 5 22 (.L 9 0x131c00141c001c4c301c580019503016640016240009100005100 7 19) (.L 19 0x73800131c000138200204001c4c301c58002308001b5800228c00186c00228400185c001d84201d40001a5c30106800103c00053c2005100 14 7)) = true := g_17.2.2.2.2.2.2.1
lemma c_212_9l_8l : ckA 9 129 2 5 9 1 8 1 39 0x152015304631452075214621653175316521852086288630063146204630753053204530053006308531852105200531632116316530763005228629153145215321632016306520752005238530 (.X 36 0x169800169400168c002090000e9000230c00190c002278001830000e84001e8400207c001e1c001d04001c04001b04001a04001914001814000c5c001654000c5400142800132800122800112800102800013c000e34000c2c000a240008180007180005100003080001000 4 5 7 (.X 7 0x142800122800112800102800132800044c3005100 10 17 10 (.L 22 0x1d04000100001a04000274200308001700200c5c000d68300e3400230c000c54000e9000168c00165400209000169400207c00149420142800127c3012280011280 1 29) (.L 24 0x102800142800264030169800255030169400168c00230c000308001d08301d04001a0400013c000d68300e3400083c300818000e84000718001e84001e1c0022780011883011280 10 16)) (.L 14 0x1d04000100001b04000274200308001700200c5c000b6c200c2c00190c0018300019140018140005100 1 29)) = true := g_17.2.2.2.2.2.2.2.1
lemma c_212_9e_11e : ckA 9 129 2 5 9 0 11 0 31 0x1531532116310530063185200630162045317535653106211621062063214621052205207520462065206521762515304520152053206320163005230531 (.L 51 0xe44000e60001b38000e3400174430170c00026030030800076c300710000534300510000b0c000610000b28000628000c28001930301904000100001e00301e74001a04001674001e74001c68301070001b38001a04001904000e6000014c000b0c00170c00165000155000124c301048000e4400103c00093c000e34000c28000b280006280009200007100006100005100003080001000 17 14) = true := g_17.2.2.2.2.2.2.2.2.1
lemma c_212_9l_11l : ckA 9 129 2 5 9 1 11 1 36 0x752105318520062106317520452165207620863053211531853906308521853045201520532005238620753086296530763046301630462063201621163105220520652163214621 (.X 32 0x1c4c00028c00108800108400108000107c001c78000274001974001c20001c6c00106800196000171000161000151000105000134400124400103c000a30000e30000434000c2c000a1c00091c00081c00060400050400040c0002000001000 7 9 6 (.L 17 0x105000106800108400103c000e50200e30000b68200c2c001e84201c78001b3c201c6c000a30001c20000a1c00081c00091c0 20 16) (.L 27 0x108800108000107c00108400188830196000068030060400057c300504001e84201c78001974000100001c4c00027400020000134400028c00124400158c30151000034820040c00161000095830091c0 34 16)) = true := g_17.2.2.2.2.2.2.2.2.2.1
lemma c_212_8e_10e : ckA 9 129 2 5 8 0 10 0 19 0x520163006201620053005220630632015304520532015204620762465204530753446306530 (.L 46 0x11c01cb04100b0400011c02c80411c804100120004920100904024004100900000920000120000b1c00081c00121c200d48000d38000d30000b04000a38300a2000081c000100000d40000d4800113030112c000f40300f2c000d38000d30000b18000324000b04000904000b20000320000a2000092000081c0006100005100003000002000001000 7 1) = true := g_17.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_8l_10l : ckA 9 129 2 5 8 1 10 1 36 0x163186280631863075310630852165307630052086218531152016301620463063205320153085386531632146314621762175216521462075204520652005238520053005220620 (.X 32 0x1c50000c38000e8c002210002110000480000f7c001e04001d04001c6c00016800016400016000174800064800164c00154c00144c00084c001244000440000f34000e34000c24000b24000a2400081400071400061400040c0001080001000 5 7 22 (.L 17 0x1e0400010000016800010800167830164c00150030154c00176830174800110830124400084c0006480008140006140007140 1 30) (.L 27 0x164001d04000160001e04000b64200b24000a74200a24001f60200f7c00167830164c000c24000f3400144c000c38000e34001c50000e8c001c6c00218c20211000206c30048000040c00070c2007140 25 1)) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1e_5l : ckA 9 129 2 5 1 0 5 1 34 0x4630763063211631753015308520063185308630062505237531463165316530453006300530853105225320752046204520652063201630852175218621762146296521 (.X 34 0xf34000e3400214800211c00128000147c001f78001274001c30001b58001a5800195800185800175800154c00144c001244000c44000728001034000334000f34000e34000d14000c24000b20000a2000092000071800041420040000020c2002000001000 6 7 6 (.L 24 0x1958001b58001a58001d64201274000b6c200b20001e68301f7800124400092000147c000c44000c2400144c001c3000154c000f70200f34000e54300e340010340006403007180 22 25) (.L 14 0x1858001958001b58002060201280001d64201274000b6c200b20002148000a2000211c0007280007180 22 24)) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_1l_5e : ckA 9 129 2 5 1 1 5 0 3 0x462516296321 (.L 2 0x2000001000 0 2) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_5e_9l : ckA 9 129 2 5 5 0 9 1 34 0x8521063005318530052005306320163046300631163115204530752145216521852005230621162153201530632146256530753053211531052286294520462075206520 (.X 34 0x107800104400058400058000107c001060001078000574001b08000570001b64001b68001524001924001760300b5c00033400163400153400131c00144800134800104400103c000e3c300b38000d30000b280009200007180005100003000002000001000 0 1 22 (.L 14 0x574000570000580001674301634000c70300d30001a80301b68000334001b080003000002000001000 29 5) (.L 24 0x584000570000580001484201448000c70300d30001a80301b68001348001534001b6400131c001524001924000718000920001f1820107c001e203010780010440001442001000 33 5)) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_212_5l_9e : ckA 9 129 2 5 5 1 9 0 3 0x762546296521 (.L 2 0x2000001000 0 2) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_220_1e_0e : ckA 8 17 2 6 1 0 0 0 36 0x462007315620072546301631462107306320163006315621473117316321162173214721072476315731762057205630062306217630573076215721473017300622063073204720 (.X 30 0x236c000b88000b38000e84000b80001b7c000340001578001574000370001b68000b6400181c00031c00174c00164c00155000134800034400103c000e34000b24000c24000b280009200007180005040004040003080001000 1 4 6 (.L 9 0xb24000b38000920000e340005202005040000342001000004040 9 11) (.X 6 0x34000031c0003080003700004703004040 7 3 12 (.L 16 0xb64000b28000b88001e6430157800142830155000168830164c00157400134800187430181c00064830071800031c0 25 11) (.L 19 0xb88000b38000b2400168830164c000e84000c2400174c00238420236c001f30201b7c000f5c30103c001b6800034000026820030800031c0 34 11))) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_220_1l_0l : ckA 8 17 2 6 1 1 0 1 27 0x463047315731073006307631062276216320163057214721173173211729473047201728173073205630573057207620073176300623 (.L 44 0x165000175000115830124400085c30081c001a48000b1c00066830060400052c300504000100000300000310000200000e08300e34001934001a48001864301854001750001650001550001350001340001244000920000f40200d3c000e30000d30000b1c000a10200a1c00091c00081c0006040005040003100003000002000001000 20 22) = true := g_17.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_18 :
    ckA 8 17 2 6 1 0 3 0 28 0x5721762107301630562046206320162007207631573106300622062047211731473173210635072507310623762057204720172017307320 (.X 23 0x1a6c001a3c00193c001560001714001558001550000f4c000f48001244000f40000f38000d28000c28000b280009180008180005180007180005100003000002000001000 10 12 7 (.L 22 0xf40000f38000f4c00193c00184030156000143830155000024c30020000016430010000155800030000175830171400040c300510000518000718000c1c300c280 16 15) (.L 9 0x1a3c000f48001a6c001244000d6c200d28000b44200b28000c280 15 26)) = true ∧
    ckA 8 17 2 6 1 1 3 1 21 0x73076315720062376200622763057307621173047305721472173204720563146311639632173211729 (.L 28 0xe44001140000e34001240000a34200a1c000648200718000b1c00142c20143c000e44000f4c00054c001240001140000f30000e34000c24000b1c000a1c0008242008040007180004142004080003080001000 17 14) = true ∧
    ckA 8 17 2 6 0 0 2 0 31 0x5621162057210721063147214621173163204620732117210731763057306321163176210730062006235720562076200724472017304730732006220634 (.X 25 0x1e34001674000d70000a44000a6c000a68001950000f6000145c00165400144c000a48001140000f38000d04000c04000b04000a1c00091c00081c0001180005080004080003080001000 2 4 6 (.L 9 0xa1c000a4400091c0011400005242005080003402003080004080 7 10) (.L 26 0xa68000a48000a6c000a1c000e68300f3800174830145c00136c30144c00081c000f60001950001520201654001e60301e34001c64300d70001674000d04000b74200b04000c040004303004080 26 10)) = true ∧
    ckA 8 17 2 6 0 1 2 1 21 0x73157314731472176300623762057204720732017287321173176315721062276215630463016386320 (.L 28 0x71400051000131c00061000124c20094800111820094400092000142020143c00103c00131c00094800094400100c000f38000e34000c34200c2c000b2800092000071400061000051000020c2002000001000 5 7) = true ∧
    ckA 8 17 2 6 5 0 4 0 31 0x631163116301620562176205620462063214621062306307621062006220721172107311731732147250730173007201720472473207630563063204630 (.X 32 0x146400147800140c000f5000146400147800140c001674001c04001b0400126800196000015c001654001434001340001240001140000940000740000e3c300e2c000c34300c2c000b2800082430081000061c3006100005100003080001000 25 20 17 (.L 15 0x1240001340001268001c4c301c04001568201654000100001674000200300308001e7420147800140c0014640 16 18) (.L 10 0x1340001140001c4c301c04001b44301b0400015c00185c3019600014640 16 19)) = true ∧
    ckA 8 17 2 6 5 1 4 1 23 0x7311731073006301630732176205728563057300623763047315731763163204630173047307320062257297621 (.L 33 0x130800140800124c30074800055030050c00071800040c000e18300e2c000d10300d2c000c2c000c58000c4000155830154400140800130800074800112800103c000e2c000d2c000c2c00092830092000022000071800050c00040c0002000001000 2 19) = true ∧
    ckA 8 17 2 6 5 0 7 0 27 0x572017200623063116317620562007311731472073201730072117210620072063214635063073214725462016301620632006220730 (.L 41 0x120000c04000b0400010000042030040800033030030800192c301940000f0030103c000508001044001414301550001a44301a5400194000156000136000185c00183800165c30162800155000124c30121c00104400103c000d38300734000c04000b04000a240001200007180005080004080003080001000 8 1) = true ∧
    ckA 8 17 2 6 5 1 7 1 15 0x473047207320173007305730062376300622762157297631563976205720 (.L 19 0x81c00091c000804000100000e24200e30000d00200d30000c2c000804000a2c200a1800051800091c00081c00060c0005100003080001000 7 8) = true ∧
    ckA 8 17 2 6 4 0 6 0 27 0x62206301630463463200730173007201720173147217321172173204724163146211621632107310721063106230621562176215721 (.L 42 0x51000040c000710000610000b14300b2000090c30092000111c30113c000e18300f38000a2000103c000228300108000040300100000168001a54001a4c001a6400186430185800175800145430143400124c300d4800113c00103c000f38000d30000b20000a2000092000071000061000051000040c0001080001000 4 5) = true ∧
    ckA 8 17 2 6 4 1 6 1 15 0x472117310731062373214731763056385731763176205728062257217621 (.L 20 0x614000918200a24000214000200000100000e04200e28000d28000c34200c2c00082c00042c000a2400081c00061400021400040c0002000001000 5 6) = true ∧
    ckA 8 17 2 6 1 0 5 1 27 0x463073211731573047304720063046207320173056200730072507310623762057204731573176310622763056306320163076215729 (.X 28 0x530000b30000d3000183430196000096400036800196000055c00164800154800141800034c00124400102c00063c000530000e30000d30000b30000b2800082430081c00061c0006040005100003080001000 2 3 6 (.L 14 0x530000b3000055c000b2800165c201648001528201548001244000f4420063c0014180002503003080 12 5) (.L 9 0x530000b3000051000102c001a1020036800134020034c0003080 12 5)) = true ∧
    ckA 8 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 17 2 6 1 0 0 0 41 0x17314731732147215721562176218621062086308620173057318631763147300630072557200730063106220724762056201630162046305730462116316321632046208730732047207630563006230731 (.X 36 0x1f0c00117800136c0026a000269c00269400229000228c002284001384001380001f04001e04000574001c68001b6800056400136000015c001158001354000150001348001140000f20000e20000d20000330000b24000a2400081c0003180001180005100003080001000 29 5 7 (.X 7 0x136c001384001380001360001354001d543005740 33 34 25 (.L 24 0x1360001380000f60300f20000e80300e2000081c00101c301140001178001e040001000001500028003026a0000a50300a24002694000b2400249430229000232c30228c0022840 24 19) (.L 23 0x100001f04001e040028003026a0001f0c00117800269c000308001140001c9c301c68000d08200d2000074020081c001b68000f2000136c00183c2013600013840022840 0 1)) (.L 13 0x1f04000118001e04001f0c0003180011780003300011580019302005640004582005100005740 1 31)) = true ∧
    ckA 9 17 2 6 1 1 0 1 34 0x731873157318631763187218621762147311731572147211729732107300622063006235730863056307630872086207620473017305720472017287320463016306320 (.X 46 0x124c00124400128000108400127800126c001b68001038001028000a2400128000108400127800127000185400126c002074001f74001e74001c68001768001b6800195000185000165c20165000155000124c00103800124400102c000710001028000f30000e30000d30000b24000624000a2400080c00070c00051820050c00040c0002000001000 29 31 19 (.L 5 0x1280001278002074001e74001f740 32 18) (.L 20 0x124c00124400074c30070c00014430010000080c000200000f20300f30000d08300d30000e30001038001084001884301850001950001f64301f740 19 18)) = true ∧
    ckA 9 17 2 6 1 0 3 0 36 0x72506351731472017204721073007200620873017308631573176310630732047307630573007310622062356205720862076205721872186217621732147311630462016206320 (.X 32 0x2338002238000584002050001f50000578001d3c00083c00183c001c3c001b3c000e68001268001464001858001758000f5400144c001244000e40000f1c000e2c000d28000c28000b280009180008180007180005100003000002000001000 10 11 24 (.L 19 0xf54001b3c001c3c001d3c00035430030000016c300100001f70301f50001974301464000200002050000d08300d28000c80300c28000b280 21 15) (.L 25 0x1d3c00083c000f1c00183c00197430146400081800071800185800144c00091800175800114c301244001e2420057800045c200510001268000584000e68001084200e40000e2c000b280 15 29)) = true ∧
    ckA 9 17 2 6 1 1 3 1 32 0x7318731573186317631872186217621473117315721472117297321563146311639632106220730062357308630763087205720862076204730173047207320 (.L 59 0xb24000b1c000b14000b7c00092000071000051000167c301648000a20000610001748000328200300000118200100001d5c301d6c000200001e6c000c08200d30000d78000d64001960000d78000b7c000d70001d44000d6800164c000d64001e6c001d6c001c6c00116c001a60001560001960001748001648001454201448001348001044201038000f38000d30000b24000b1c000b14000a200009200007100006100005100003000002000001000 9 11) = true ∧
    ckA 9 17 2 6 0 0 2 0 36 0x73106310721572186215621762117314721172173211631462163210730063407240623062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x128c00128800128400117c002074001f74001e74001c64001b64001a6400185800175800123c00115400123400115000122c00114c001224001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 15 0x123c00123400122c001224000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 18) (.L 28 0x128c001284001288001224001c8c301c64001a84301a6400188830185800091c001b6400175800081c00206c302074001e5c301e74000220200200001f7400010000117c00100420114000115400055430050c0 35 18)) = true ∧
    ckA 9 17 2 6 0 1 2 1 32 0x7315731863176318721572186217621473117314721732106220730062387305730863076308720862076204730173057204720172873205630463016386320 (.L 59 0x137400136c001364001348001d70001b60001960000848300810001e70001a60000910001778201750001568201550000f24300f34001650001034001f5820117c00114000112c000b2800117c00137400136c001364001e70001d70001b60001a60001960001750001650001550001140001348001138000f0c00113000081400112c001034000f34000e34000334000c28000728000b2800091000081000061c20061000051000020c2002000001000 29 19) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_220_1e_3e : ckA 8 17 2 6 1 0 3 0 28 0x5721762107301630562046206320162007207631573106300622062047211731473173210635072507310623762057204720172017307320 (.X 23 0x1a6c001a3c00193c001560001714001558001550000f4c000f48001244000f40000f38000d28000c28000b280009180008180005180007180005100003000002000001000 10 12 7 (.L 22 0xf40000f38000f4c00193c00184030156000143830155000024c30020000016430010000155800030000175830171400040c300510000518000718000c1c300c280 16 15) (.L 9 0x1a3c000f48001a6c001244000d6c200d28000b44200b28000c280 15 26)) = true := g_18.1
lemma c_220_1l_3l : ckA 8 17 2 6 1 1 3 1 21 0x73076315720062376200622763057307621173047305721472173204720563146311639632173211729 (.L 28 0xe44001140000e34001240000a34200a1c000648200718000b1c00142c20143c000e44000f4c00054c001240001140000f30000e34000c24000b1c000a1c0008242008040007180004142004080003080001000 17 14) = true := g_18.2.1
lemma c_220_0e_2e : ckA 8 17 2 6 0 0 2 0 31 0x5621162057210721063147214621173163204620732117210731763057306321163176210730062006235720562076200724472017304730732006220634 (.X 25 0x1e34001674000d70000a44000a6c000a68001950000f6000145c00165400144c000a48001140000f38000d04000c04000b04000a1c00091c00081c0001180005080004080003080001000 2 4 6 (.L 9 0xa1c000a4400091c0011400005242005080003402003080004080 7 10) (.L 26 0xa68000a48000a6c000a1c000e68300f3800174830145c00136c30144c00081c000f60001950001520201654001e60301e34001c64300d70001674000d04000b74200b04000c040004303004080 26 10)) = true := g_18.2.2.1
lemma c_220_0l_2l : ckA 8 17 2 6 0 1 2 1 21 0x73157314731472176300623762057204720732017287321173176315721062276215630463016386320 (.L 28 0x71400051000131c00061000124c20094800111820094400092000142020143c00103c00131c00094800094400100c000f38000e34000c34200c2c000b2800092000071400061000051000020c2002000001000 5 7) = true := g_18.2.2.2.1
lemma c_220_5e_4e : ckA 8 17 2 6 5 0 4 0 31 0x631163116301620562176205620462063214621062306307621062006220721172107311731732147250730173007201720472473207630563063204630 (.X 32 0x146400147800140c000f5000146400147800140c001674001c04001b0400126800196000015c001654001434001340001240001140000940000740000e3c300e2c000c34300c2c000b2800082430081000061c3006100005100003080001000 25 20 17 (.L 15 0x1240001340001268001c4c301c04001568201654000100001674000200300308001e7420147800140c0014640 16 18) (.L 10 0x1340001140001c4c301c04001b44301b0400015c00185c3019600014640 16 19)) = true := g_18.2.2.2.2.1
lemma c_220_5l_4l : ckA 8 17 2 6 5 1 4 1 23 0x7311731073006301630732176205728563057300623763047315731763163204630173047307320062257297621 (.L 33 0x130800140800124c30074800055030050c00071800040c000e18300e2c000d10300d2c000c2c000c58000c4000155830154400140800130800074800112800103c000e2c000d2c000c2c00092830092000022000071800050c00040c0002000001000 2 19) = true := g_18.2.2.2.2.2.1
lemma c_220_5e_7e : ckA 8 17 2 6 5 0 7 0 27 0x572017200623063116317620562007311731472073201730072117210620072063214635063073214725462016301620632006220730 (.L 41 0x120000c04000b0400010000042030040800033030030800192c301940000f0030103c000508001044001414301550001a44301a5400194000156000136000185c00183800165c30162800155000124c30121c00104400103c000d38300734000c04000b04000a240001200007180005080004080003080001000 8 1) = true := g_18.2.2.2.2.2.2.1
lemma c_220_5l_7l : ckA 8 17 2 6 5 1 7 1 15 0x473047207320173007305730062376300622762157297631563976205720 (.L 19 0x81c00091c000804000100000e24200e30000d00200d30000c2c000804000a2c200a1800051800091c00081c00060c0005100003080001000 7 8) = true := g_18.2.2.2.2.2.2.2.1
lemma c_220_4e_6e : ckA 8 17 2 6 4 0 6 0 27 0x62206301630463463200730173007201720173147217321172173204724163146211621632107310721063106230621562176215721 (.L 42 0x51000040c000710000610000b14300b2000090c30092000111c30113c000e18300f38000a2000103c000228300108000040300100000168001a54001a4c001a6400186430185800175800145430143400124c300d4800113c00103c000f38000d30000b20000a2000092000071000061000051000040c0001080001000 4 5) = true := g_18.2.2.2.2.2.2.2.2.1
lemma c_220_4l_6l : ckA 8 17 2 6 4 1 6 1 15 0x472117310731062373214731763056385731763176205728062257217621 (.L 20 0x614000918200a24000214000200000100000e04200e28000d28000c34200c2c00082c00042c000a2400081c00061400021400040c0002000001000 5 6) = true := g_18.2.2.2.2.2.2.2.2.2.1
lemma c_220_1e_5l : ckA 8 17 2 6 1 0 5 1 27 0x463073211731573047304720063046207320173056200730072507310623762057204731573176310622763056306320163076215729 (.X 28 0x530000b30000d3000183430196000096400036800196000055c00164800154800141800034c00124400102c00063c000530000e30000d30000b30000b2800082430081c00061c0006040005100003080001000 2 3 6 (.L 14 0x530000b3000055c000b2800165c201648001528201548001244000f4420063c0014180002503003080 12 5) (.L 9 0x530000b3000051000102c001a1020036800134020034c0003080 12 5)) = true := g_18.2.2.2.2.2.2.2.2.2.2.1
lemma c_220_1l_5e : ckA 8 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1e_0e : ckA 9 17 2 6 1 0 0 0 41 0x17314731732147215721562176218621062086308620173057318631763147300630072557200730063106220724762056201630162046305730462116316321632046208730732047207630563006230731 (.X 36 0x1f0c00117800136c0026a000269c00269400229000228c002284001384001380001f04001e04000574001c68001b6800056400136000015c001158001354000150001348001140000f20000e20000d20000330000b24000a2400081c0003180001180005100003080001000 29 5 7 (.X 7 0x136c001384001380001360001354001d543005740 33 34 25 (.L 24 0x1360001380000f60300f20000e80300e2000081c00101c301140001178001e040001000001500028003026a0000a50300a24002694000b2400249430229000232c30228c0022840 24 19) (.L 23 0x100001f04001e040028003026a0001f0c00117800269c000308001140001c9c301c68000d08200d2000074020081c001b68000f2000136c00183c2013600013840022840 0 1)) (.L 13 0x1f04000118001e04001f0c0003180011780003300011580019302005640004582005100005740 1 31)) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1l_0l : ckA 9 17 2 6 1 1 0 1 34 0x731873157318631763187218621762147311731572147211729732107300622063006235730863056307630872086207620473017305720472017287320463016306320 (.X 46 0x124c00124400128000108400127800126c001b68001038001028000a2400128000108400127800127000185400126c002074001f74001e74001c68001768001b6800195000185000165c20165000155000124c00103800124400102c000710001028000f30000e30000d30000b24000624000a2400080c00070c00051820050c00040c0002000001000 29 31 19 (.L 5 0x1280001278002074001e74001f740 32 18) (.L 20 0x124c00124400074c30070c00014430010000080c000200000f20300f30000d08300d30000e30001038001084001884301850001950001f64301f740 19 18)) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1e_3e : ckA 9 17 2 6 1 0 3 0 36 0x72506351731472017204721073007200620873017308631573176310630732047307630573007310622062356205720862076205721872186217621732147311630462016206320 (.X 32 0x2338002238000584002050001f50000578001d3c00083c00183c001c3c001b3c000e68001268001464001858001758000f5400144c001244000e40000f1c000e2c000d28000c28000b280009180008180007180005100003000002000001000 10 11 24 (.L 19 0xf54001b3c001c3c001d3c00035430030000016c300100001f70301f50001974301464000200002050000d08300d28000c80300c28000b280 21 15) (.L 25 0x1d3c00083c000f1c00183c00197430146400081800071800185800144c00091800175800114c301244001e2420057800045c200510001268000584000e68001084200e40000e2c000b280 15 29)) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1l_3l : ckA 9 17 2 6 1 1 3 1 32 0x7318731573186317631872186217621473117315721472117297321563146311639632106220730062357308630763087205720862076204730173047207320 (.L 59 0xb24000b1c000b14000b7c00092000071000051000167c301648000a20000610001748000328200300000118200100001d5c301d6c000200001e6c000c08200d30000d78000d64001960000d78000b7c000d70001d44000d6800164c000d64001e6c001d6c001c6c00116c001a60001560001960001748001648001454201448001348001044201038000f38000d30000b24000b1c000b14000a200009200007100006100005100003000002000001000 9 11) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_0e_2e : ckA 9 17 2 6 0 0 2 0 36 0x73106310721572186215621762117314721172173211631462163210730063407240623062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x128c00128800128400117c002074001f74001e74001c64001b64001a6400185800175800123c00115400123400115000122c00114c001224001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 15 0x123c00123400122c001224000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 18) (.L 28 0x128c001284001288001224001c8c301c64001a84301a6400188830185800091c001b6400175800081c00206c302074001e5c301e74000220200200001f7400010000117c00100420114000115400055430050c0 35 18)) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_0l_2l : ckA 9 17 2 6 0 1 2 1 32 0x7315731863176318721572186217621473117314721732106220730062387305730863076308720862076204730173057204720172873205630463016386320 (.L 59 0x137400136c001364001348001d70001b60001960000848300810001e70001a60000910001778201750001568201550000f24300f34001650001034001f5820117c00114000112c000b2800117c00137400136c001364001e70001d70001b60001a60001960001750001650001550001140001348001138000f0c00113000081400112c001034000f34000e34000334000c28000728000b2800091000081000061c20061000051000020c2002000001000 29 19) = true := g_18.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_19 :
    ckA 9 17 2 6 5 0 4 0 34 0x620062206301630462046308630063116316320162086215621762106230721172107311731472573216321462156208620762007201720073017304724732076305630 (.X 34 0x207c001324001b0400218000168000058000201c00207c001e60001d60001870001b4c001a4c00104c000c6400132400185c001650001550001348001148301134000f40300f34000e34000c2c000a2000092000061c3006080004143004080003080001000 8 9 24 (.L 10 0x207c002180001e7c301e6000178430185c001d60000a74300a200009200 31 32) (.L 18 0x207c001680001e7c301e60001650001870001550000070300100000b54200c2c001b04000c64001b4c001a64201a4c0013240009200 31 32)) = true ∧
    ckA 9 17 2 6 5 1 4 1 30 0x473187308630573046307630563006308631732117310731062307300622872086205728762063201630763157311730473073208621872157297621 (.X 32 0x163c00153c001148000f40001c44001b44000e44001474001c60001b6000186800192800085400185c00033c00163c00153c00144c001148001134000f40000f08000e2c000d2c000c2c000a2400081c0006100005100003000002000001000 4 6 7 (.L 8 0x1c44001b44001c60001b600018680005682005100006100 17 28) (.L 19 0x1b44001148001b6000134830144c00185c00147400195c20192800077430081c000a2400085400162420163c00153c000f400006403006100 17 27)) = true ∧
    ckA 9 17 2 6 5 0 7 0 28 0x720062007300622063016304620062307311731072117214725732163201620562086201730172006311631463563217620572073204720 (.L 45 0x185c001a60001960001b6000165c300d58000c68300d3000096430090400086c300804000d54000100000b54300b0c000200300308000a0c001428001b60001a6000196000115000185c00144c000d58001428000d5400141c00124c301238001044301038000f38000d30000b0c000a0c00090400080400061c3006100005100003080001000 23 24) = true ∧
    ckA 9 17 2 6 5 1 7 1 27 0x173007308621062287214730873186317320472076205720473157307630563976315731073186208630872006237621572973211731 (.L 47 0x81000061000071000051000002030010000063000101c001014000138000d3000103c000938300a2400153420125400113c20124400142800126800196820176400175000174c00176000036000101c001758000358001014001254001428001328000b2800124400103c000138000d30000630000b24000a240008100007100006100005100003080001000 4 8) = true ∧
    ckA 9 17 2 6 4 0 6 0 28 0x5721762156214721173186214621732117210622063016304634632016216321163107301730072017204724732006210731072106310623 (.L 43 0x30000020000040000010000170c30145c00130830144c000d10300c34000b04300c2c001460001530001b60301a6c001954301a64001668001a6c001a6400146000145c00164800114800084800153000144c001228001044301038000f38000c34000c2c0009283009140007203007140006140004000003000002000001000 0 3) = true ∧
    ckA 9 17 2 6 4 1 6 1 27 0x173107314731573176317321472187208620873006238630572176217630563857300730863187218621062247301730732076205728 (.L 48 0x914000324300308000814000714000614000408000858000734000634000a10300c28001758000e34000c4400185c201560001438201550001044001a5400196820106400104c001560001758000858001550001304001048000148001044000c4400103c000c3c000c2c000e34000734000634000c28000b280009140008140007140006140004080003080001000 5 9) = true ∧
    ckA 9 17 2 6 9 0 8 0 38 0x6205621462116316321563007311731072117217321162016304630763086300720172017307320632046204720572056208620762087240630472157210622073006230631762186218725 (.X 45 0x604002518000c1000045800062400061400040c002518000204000654001f10001d1000029000238400228400205c001e7c301e6c001c74301c6c00086c001a44001944001844000458001758001454301448001314301348000f48001140000e3c300e2c000c2c000d2c000c28000b2800062400072030021c00061400040c0002000001000 11 12 25 (.L 10 0x2518000624001a94301a44001924301944001140000d40300d2c000c2c0 6 37) (.L 18 0x62400060400192430194400020400184400029000206030205c00239020238400175800228400045800038820040c000c10000c2c0 9 6)) = true ∧
    ckA 9 17 2 6 9 1 8 1 41 0x47201630162047308631462006300631632046308729163156215721173147210730763157315720562086207620573087305630763086300620732147310622762186218728632146210623073173201730 (.X 36 0x280400209c00034000209800019400099000179000208c00098800038400207c000978000574001c20001b20001a2c00192c00096000175800034c001548001448001348001138001038000f38000334000e34000930000b2800091c00081c0003180005100003080001000 0 1 7 (.X 7 0x99000098800093000091c0009600000603001000 7 8 25 (.L 24 0x98800093000278830209c00263030209800208c00148c30144800134800034c000384000308001d84300574001a08301a2c00051000192c001c10301c20001b64301b2000081c0 34 9) (.L 23 0x30800034c000334001a08301a2c001348000e34000b28001448000f3800162830175800235020208c001f3c20207c00179000209c00099000229c20098800091c00081c0 2 3)) (.L 13 0x34c000340000334001348001038000e340015480011380028542028040025442001940001000 19 3)) = true ∧
    ckA 9 17 2 6 9 0 11 0 34 0x1731572006300720172106201730762056208620072106220730472016304620162063200623073106311631732173201720472157218725762163214631563186357631 (.L 53 0x1654001678001f58001670001b54300a6c000978300a2400137c301340001170301140000a50001240002050301a80001948301a64001a6000183c00173c000f3800213830212c001a80001f58001a60001678001d5c300b74001670000a6c001a64000d3c00183c00173c001654000a50001340001240001140000f38000c34300430000b20000a2400072030071400061400040c00020c3002000001000 21 22) = true ∧
    ckA 9 17 2 6 9 1 11 1 36 0x73186390631872907215721862156217621173147211721732116314621632107300623062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x128c00118800128400118000127c001174001e6c001d6c001c6c001a5c00195c00185c00165000155000123c00114c00123400122c001224001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 15 0x123c00123400122c001224000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 18) (.L 28 0x128c00127c001284001224001a8c301a5c00187c30185c00168430165000091c00195c00155000081c001e64301e6c001c54301c6c000220200200001d6c00010000117400100420114000114c00054c30050c0 35 18)) = true ∧
    ckA 9 17 2 6 8 0 10 0 37 0x5620572057211631073107210620072007300622862163214621762086208724062306317621562117304720172073200630163016204620632047211731172173214630563086347630 (.L 66 0x145800148000147c00144c00175800068030061000057c30051000214c30216400245c00071000196000099020092000221c302248001160301244000a20001268001e28201e6c001b68001b70001d6c001070301034000e74300e34000f3400245c00233c30178c00224800216400148000147c000c6c001e6c001d6c001b70001268001b6800175800196000175400165400144c001244001034000f34000e34000b30300b20000920000a2000090c00080c00071000061000051000020c3002000001000 22 20) = true ∧
    ckA 9 17 2 6 8 1 10 1 36 0x73007201731862157214730063047315730863176315731732147210620763016301620462063204720762106228721562057207620173087280731862087308638062373201720 (.X 32 0x2334000d88000d6800215c000e80000d80000e7c000178000d74001770001b50001a64001960001758000d5400141000134000124000114000013c000e30000d30000524000b24000a240001200007080006080005080004080003080001000 9 5 25 (.L 19 0xd74000d54002334000d8800137430134000125430124000088c30012000008830010000114000013c000b44300b24000a3c300a240005240 29 13) (.L 25 0xd68000d80000d30002334001a64000e80000e3000088c300120001960000e7c000178001c6020177000167c201758001b78301b5000215c0014100006842006080004080005080005240 26 13)) = true ∧
    ckA 9 17 2 6 1 0 5 1 33 0x63016304630073057308631632046207630563086308730862056205720762087210622862147317321173176215729072576315731173047304720732006230731 (.X 30 0xf80001f68001e68000f74000f6c001870001b1c001a6400185800185400185c001404001604001504001444001344001244000f40000a40000f38000a38000c34000c2c000a240001200007180005080004080003080001000 2 5 7 (.L 13 0x16040015040014040018580018540014440018700012440004702004080003482003080005080 1 22) (.L 24 0x1604001404000100001858001444000b00300c2c00185c001344000c34001e5c201e6800194c201a64000634300718001f68001b1c00207c200f80000f6c000f740005743005080 1 22)) = true ∧
    ckA 9 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true ∧
    ckA 9 17 2 6 5 0 9 1 36 0x163147306321462106318630573056307630062307311731072117211630562176214720162086210630872906207321472573201730462063204630862057205620762006220730 (.X 32 0x2384002228002180000568001e68001f68001a64001e6c001d6c001c6c001a5c00186430183000165c30163000075400104c00144c000a48000744001004000f04000e04000d04000c2c000a240007200007180005080004080003080001000 2 5 24 (.L 16 0x100000f04000d04000900300a2400153c300754001134300744000a480007200004483004080003203003080005080 0 1) (.L 24 0x100000f04001004000900300a2400153c30075400104c00222800071800144c001d88301d6c001c18301c6c002050202180001e6c002384001e68001f8c201f680005680005080 0 1)) = true ∧
    ckA 9 17 2 6 5 1 9 0 3 0x872557297621 (.L 2 0x2000001000 0 2) = true ∧
    ckA 10 273 2 6 1 0 0 0 46 0x1631573086305621963047210731063117319621062007300725973106239620862146201630463087315731863176310724473047201730732063201620762157217630563096316321462173214731062206305720862076205620 (.X 36 0x9b4002c30000cac002a3800297c0007a0001f9c001f98000794002414002314000588001f84000580001f78000e74001c40001b40001a4000195800185800175800055400144400134400124400103c000e34000c2c0005280009200007180005100003040002040001000 1 2 25 (.L 16 0x588000510002314001288301244001b10301b40000f8c30103c001344001c4000034c3003040000703001000002040 34 5) (.X 6 0x297c001f9c001f98001f780002782002040 39 31 15 (.L 18 0x2414000580000528001d90200e74001980201958001728201758000e340018580028342007a0000660200718000794002794201f9c0 5 36) (.L 25 0x588000510002414001288301244001b10301b40001d90200e74001444001a40002a38002c50302c30000b68300c2c0008a8200920000cac0009b40029ac30297c0026b4201f98001f9c0 34 5))) = true ∧
    ckA 10 273 2 6 1 1 0 1 41 0x96315731073087219621862176210631073197309720873006229721572147214731173173211729473057204720963006239620563146311631632176318631863087207630573017307320172876208620 (.X 51 0x2140002040001f40001044001e4000103c001ca0001c9800077820011c00003c200100001c6c002470001ca0002728001c9800256c20258800239020228c002268001304002140002040001f40001e40001d18001c6c00196820195800185800175800175400165400140c00124c20120c00040c00104400103c000a38000d2c000c2c000a2400062000011c0006140004080003080001000 5 6 18 (.L 7 0x1f40001044001d7c201d180008442006200006140 16 31) (.L 21 0x2040002140001780301758000c84300c2c001858000d2c002760302728000e34300a38000a24002824301ca0001c9800049830040c00140c0005503006140 16 32)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_221_5e_4e : ckA 9 17 2 6 5 0 4 0 34 0x620062206301630462046308630063116316320162086215621762106230721172107311731472573216321462156208620762007201720073017304724732076305630 (.X 34 0x207c001324001b0400218000168000058000201c00207c001e60001d60001870001b4c001a4c00104c000c6400132400185c001650001550001348001148301134000f40300f34000e34000c2c000a2000092000061c3006080004143004080003080001000 8 9 24 (.L 10 0x207c002180001e7c301e6000178430185c001d60000a74300a200009200 31 32) (.L 18 0x207c001680001e7c301e60001650001870001550000070300100000b54200c2c001b04000c64001b4c001a64201a4c0013240009200 31 32)) = true := g_19.1
lemma c_221_5l_4l : ckA 9 17 2 6 5 1 4 1 30 0x473187308630573046307630563006308631732117310731062307300622872086205728762063201630763157311730473073208621872157297621 (.X 32 0x163c00153c001148000f40001c44001b44000e44001474001c60001b6000186800192800085400185c00033c00163c00153c00144c001148001134000f40000f08000e2c000d2c000c2c000a2400081c0006100005100003000002000001000 4 6 7 (.L 8 0x1c44001b44001c60001b600018680005682005100006100 17 28) (.L 19 0x1b44001148001b6000134830144c00185c00147400195c20192800077430081c000a2400085400162420163c00153c000f400006403006100 17 27)) = true := g_19.2.1
lemma c_221_5e_7e : ckA 9 17 2 6 5 0 7 0 28 0x720062007300622063016304620062307311731072117214725732163201620562086201730172006311631463563217620572073204720 (.L 45 0x185c001a60001960001b6000165c300d58000c68300d3000096430090400086c300804000d54000100000b54300b0c000200300308000a0c001428001b60001a6000196000115000185c00144c000d58001428000d5400141c00124c301238001044301038000f38000d30000b0c000a0c00090400080400061c3006100005100003080001000 23 24) = true := g_19.2.2.1
lemma c_221_5l_7l : ckA 9 17 2 6 5 1 7 1 27 0x173007308621062287214730873186317320472076205720473157307630563976315731073186208630872006237621572973211731 (.L 47 0x81000061000071000051000002030010000063000101c001014000138000d3000103c000938300a2400153420125400113c20124400142800126800196820176400175000174c00176000036000101c001758000358001014001254001428001328000b2800124400103c000138000d30000630000b24000a240008100007100006100005100003080001000 4 8) = true := g_19.2.2.2.1
lemma c_221_4e_6e : ckA 9 17 2 6 4 0 6 0 28 0x5721762156214721173186214621732117210622063016304634632016216321163107301730072017204724732006210731072106310623 (.L 43 0x30000020000040000010000170c30145c00130830144c000d10300c34000b04300c2c001460001530001b60301a6c001954301a64001668001a6c001a6400146000145c00164800114800084800153000144c001228001044301038000f38000c34000c2c0009283009140007203007140006140004000003000002000001000 0 3) = true := g_19.2.2.2.2.1
lemma c_221_4l_6l : ckA 9 17 2 6 4 1 6 1 27 0x173107314731573176317321472187208620873006238630572176217630563857300730863187218621062247301730732076205728 (.L 48 0x914000324300308000814000714000614000408000858000734000634000a10300c28001758000e34000c4400185c201560001438201550001044001a5400196820106400104c001560001758000858001550001304001048000148001044000c4400103c000c3c000c2c000e34000734000634000c28000b280009140008140007140006140004080003080001000 5 9) = true := g_19.2.2.2.2.2.1
lemma c_221_9e_8e : ckA 9 17 2 6 9 0 8 0 38 0x6205621462116316321563007311731072117217321162016304630763086300720172017307320632046204720572056208620762087240630472157210622073006230631762186218725 (.X 45 0x604002518000c1000045800062400061400040c002518000204000654001f10001d1000029000238400228400205c001e7c301e6c001c74301c6c00086c001a44001944001844000458001758001454301448001314301348000f48001140000e3c300e2c000c2c000d2c000c28000b2800062400072030021c00061400040c0002000001000 11 12 25 (.L 10 0x2518000624001a94301a44001924301944001140000d40300d2c000c2c0 6 37) (.L 18 0x62400060400192430194400020400184400029000206030205c00239020238400175800228400045800038820040c000c10000c2c0 9 6)) = true := g_19.2.2.2.2.2.2.1
lemma c_221_9l_8l : ckA 9 17 2 6 9 1 8 1 41 0x47201630162047308631462006300631632046308729163156215721173147210730763157315720562086207620573087305630763086300620732147310622762186218728632146210623073173201730 (.X 36 0x280400209c00034000209800019400099000179000208c00098800038400207c000978000574001c20001b20001a2c00192c00096000175800034c001548001448001348001138001038000f38000334000e34000930000b2800091c00081c0003180005100003080001000 0 1 7 (.X 7 0x99000098800093000091c0009600000603001000 7 8 25 (.L 24 0x98800093000278830209c00263030209800208c00148c30144800134800034c000384000308001d84300574001a08301a2c00051000192c001c10301c20001b64301b2000081c0 34 9) (.L 23 0x30800034c000334001a08301a2c001348000e34000b28001448000f3800162830175800235020208c001f3c20207c00179000209c00099000229c20098800091c00081c0 2 3)) (.L 13 0x34c000340000334001348001038000e340015480011380028542028040025442001940001000 19 3)) = true := g_19.2.2.2.2.2.2.2.1
lemma c_221_9e_11e : ckA 9 17 2 6 9 0 11 0 34 0x1731572006300720172106201730762056208620072106220730472016304620162063200623073106311631732173201720472157218725762163214631563186357631 (.L 53 0x1654001678001f58001670001b54300a6c000978300a2400137c301340001170301140000a50001240002050301a80001948301a64001a6000183c00173c000f3800213830212c001a80001f58001a60001678001d5c300b74001670000a6c001a64000d3c00183c00173c001654000a50001340001240001140000f38000c34300430000b20000a2400072030071400061400040c00020c3002000001000 21 22) = true := g_19.2.2.2.2.2.2.2.2.1
lemma c_221_9l_11l : ckA 9 17 2 6 9 1 11 1 36 0x73186390631872907215721862156217621173147211721732116314621632107300623062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x128c00118800128400118000127c001174001e6c001d6c001c6c001a5c00195c00185c00165000155000123c00114c00123400122c001224001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 15 0x123c00123400122c001224000f30000d30000b1c00091c000e30000a1c00063820060c00042820040c00050c0 15 18) (.L 28 0x128c00127c001284001224001a8c301a5c00187c30185c00168430165000091c00195c00155000081c001e64301e6c001c54301c6c000220200200001d6c00010000117400100420114000114c00054c30050c0 35 18)) = true := g_19.2.2.2.2.2.2.2.2.2.1
lemma c_221_8e_10e : ckA 9 17 2 6 8 0 10 0 37 0x5620572057211631073107210620072007300622862163214621762086208724062306317621562117304720172073200630163016204620632047211731172173214630563086347630 (.L 66 0x145800148000147c00144c00175800068030061000057c30051000214c30216400245c00071000196000099020092000221c302248001160301244000a20001268001e28201e6c001b68001b70001d6c001070301034000e74300e34000f3400245c00233c30178c00224800216400148000147c000c6c001e6c001d6c001b70001268001b6800175800196000175400165400144c001244001034000f34000e34000b30300b20000920000a2000090c00080c00071000061000051000020c3002000001000 22 20) = true := g_19.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_8l_10l : ckA 9 17 2 6 8 1 10 1 36 0x73007201731862157214730063047315730863176315731732147210620763016301620462063204720762106228721562057207620173087280731862087308638062373201720 (.X 32 0x2334000d88000d6800215c000e80000d80000e7c000178000d74001770001b50001a64001960001758000d5400141000134000124000114000013c000e30000d30000524000b24000a240001200007080006080005080004080003080001000 9 5 25 (.L 19 0xd74000d54002334000d8800137430134000125430124000088c30012000008830010000114000013c000b44300b24000a3c300a240005240 29 13) (.L 25 0xd68000d80000d30002334001a64000e80000e3000088c300120001960000e7c000178001c6020177000167c201758001b78301b5000215c0014100006842006080004080005080005240 26 13)) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1e_5l : ckA 9 17 2 6 1 0 5 1 33 0x63016304630073057308631632046207630563086308730862056205720762087210622862147317321173176215729072576315731173047304720732006230731 (.X 30 0xf80001f68001e68000f74000f6c001870001b1c001a6400185800185400185c001404001604001504001444001344001244000f40000a40000f38000a38000c34000c2c000a240001200007180005080004080003080001000 2 5 7 (.L 13 0x16040015040014040018580018540014440018700012440004702004080003482003080005080 1 22) (.L 24 0x1604001404000100001858001444000b00300c2c00185c001344000c34001e5c201e6800194c201a64000634300718001f68001b1c00207c200f80000f6c000f740005743005080 1 22)) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_1l_5e : ckA 9 17 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_5e_9l : ckA 9 17 2 6 5 0 9 1 36 0x163147306321462106318630573056307630062307311731072117211630562176214720162086210630872906207321472573201730462063204630862057205620762006220730 (.X 32 0x2384002228002180000568001e68001f68001a64001e6c001d6c001c6c001a5c00186430183000165c30163000075400104c00144c000a48000744001004000f04000e04000d04000c2c000a240007200007180005080004080003080001000 2 5 24 (.L 16 0x100000f04000d04000900300a2400153c300754001134300744000a480007200004483004080003203003080005080 0 1) (.L 24 0x100000f04001004000900300a2400153c30075400104c00222800071800144c001d88301d6c001c18301c6c002050202180001e6c002384001e68001f8c201f680005680005080 0 1)) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_221_5l_9e : ckA 9 17 2 6 5 1 9 0 3 0x872557297621 (.L 2 0x2000001000 0 2) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_1e_0e : ckA 10 273 2 6 1 0 0 0 46 0x1631573086305621963047210731063117319621062007300725973106239620862146201630463087315731863176310724473047201730732063201620762157217630563096316321462173214731062206305720862076205620 (.X 36 0x9b4002c30000cac002a3800297c0007a0001f9c001f98000794002414002314000588001f84000580001f78000e74001c40001b40001a4000195800185800175800055400144400134400124400103c000e34000c2c0005280009200007180005100003040002040001000 1 2 25 (.L 16 0x588000510002314001288301244001b10301b40000f8c30103c001344001c4000034c3003040000703001000002040 34 5) (.X 6 0x297c001f9c001f98001f780002782002040 39 31 15 (.L 18 0x2414000580000528001d90200e74001980201958001728201758000e340018580028342007a0000660200718000794002794201f9c0 5 36) (.L 25 0x588000510002414001288301244001b10301b40001d90200e74001444001a40002a38002c50302c30000b68300c2c0008a8200920000cac0009b40029ac30297c0026b4201f98001f9c0 34 5))) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_1l_0l : ckA 10 273 2 6 1 1 0 1 41 0x96315731073087219621862176210631073197309720873006229721572147214731173173211729473057204720963006239620563146311631632176318631863087207630573017307320172876208620 (.X 51 0x2140002040001f40001044001e4000103c001ca0001c9800077820011c00003c200100001c6c002470001ca0002728001c9800256c20258800239020228c002268001304002140002040001f40001e40001d18001c6c00196820195800185800175800175400165400140c00124c20120c00040c00104400103c000a38000d2c000c2c000a2400062000011c0006140004080003080001000 5 6 18 (.L 7 0x1f40001044001d7c201d180008442006200006140 16 31) (.L 21 0x2040002140001780301758000c84300c2c001858000d2c002760302728000e34300a38000a24002824301ca0001c9800049830040c00140c0005503006140 16 32)) = true := g_19.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_20 :
    ckA 10 273 2 6 1 0 3 0 41 0x7319631063597210725962157318631763187215721862176214731173147217321973007300630072006239620062206208730573076305720862056207620473017304720172073201630462016206320 (.X 32 0x13a000119c00139800119400139000118c002280002180001f70001e70001d70001b60001a6000196000135c001158001154001150001348001140000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 24 (.L 19 0x1158001150001154001140000758300710000550300510000354300300000140300100000610000200000c18300c24000a08300a24000b240 22 17) (.L 30 0x119c00119400118c00115800219c202180001f94201f70001d8c201d70000758300710002280001e70000810001b88201b60001978201960000e20300e34001a60000f340028682013a000173c30135c001348000b48200b240 39 17)) = true ∧
    ckA 10 273 2 6 1 1 3 1 39 0x973107319621873157319631863176319721872186217621473117315721472117297321563146311639632106220730963097200623962057308630763087205720862076204730173047207320 (.L 66 0xc38000c34000c2c000c9400093820092000073420071000052c200510001994301954000a20000610001a5400032820030000011820010000226830227c00020000237c000f0820103c00268c301098001090001c90201c6c001098000c9400108400225000107800195800109000237c00227c00208420207c00147c001d78201d6c00186c001c6c001a5400195400176020175400165400135020134400124400103c000c38000c34000c2c000a200009200007100006100005100003000002000001000 14 12) = true ∧
    ckA 10 273 2 6 0 0 2 0 41 0x7310631072196215721862156217621173147211721732116314621632197300730963006349720072406239620062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x13a000139c001398001194002484002384002284002074001f74001e74001c68001b6800136400116000135c001158001354001150001348001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 19 0x136400135c001354001348000f64200f30000d5c200d30000b54200b1c00094820091c000e30000a1c00063820060c00042820040c00050c0 25 19) (.L 30 0x13a000139800139c0013480020a0302074001e98301e74001c9c301c6800094820091c001f74001b6800081c00247c30248400226c30228400022020020000238400010000258c30119400100420114000116000056030050c0 40 19)) = true ∧
    ckA 10 273 2 6 0 1 2 1 39 0x73196319721962157318631763187215721862176214731173147217321973006220730062396208730573096308630763097208720862076204730173057204720172873205630463016386320 (.L 66 0x169400169000168c001654002194202180001f90201f70001d8c201d70000854300810002280001e70000910001b88201b60001978201960001124301138001a6000123800266820149800174830145c00144c000b4c200b2800149800169400169000168c002280002180001f70001e70001d70001b60001a6000196000145c00165400144000110c00143400081400144c001238001138000f40200f38000338000c34200c28000728000b2800091000081000061c20061000051000020c2002000001000 37 22) = true ∧
    ckA 10 273 2 6 5 0 4 0 37 0x1631962186215621762106309630962056206321462146201620072017200730173006230631062206200721172107311731472573211630863073204724632046307620862076305630 (.X 37 0x117c001e4c001d4c00134800114000246c00234400174400228000218000117c000f4c001e4c001d4c000d4c001c0c001b6800191400181400115400165c30161c001454300750001348001140000e3c300e28000c34300c28000b280005240008040007180005100003080001000 2 3 24 (.L 21 0x117c00234400097c30052400228c202280000510002180000010300100001a84201b6800080400246c001e20301e4c001290201348001d4c0002742003080 31 17) (.L 10 0x114000117c00184030181400097c300524001914001c64301c0c0003080 16 17)) = true ∧
    ckA 10 273 2 6 5 1 4 1 37 0x4630063086306320163096218621073056307630573007319731972187210622963176215729863187315731763147307320173096300623972087209620862057287620473117317321 (.X 37 0x158c001574001560001550000928002484001f5400158c00226c002180001e7c20137800155c001574001b70001b6800192400082400156000165c201358001550001348001138001038000f38000d30000c2c00092800091800072020070c00051820050c00040c0002000001000 0 1 6 (.L 18 0x158c00157400208c302180000b74300c2c002484000d30001c90301b70001a34301b6800226c000a883009280019240001643001000 35 21) (.L 10 0x1550001560001150201138001060201038000f3800023c2002000001000 20 21)) = true ∧
    ckA 10 273 2 6 5 0 7 0 29 0x96200631163163214635572017305620062306200720073006300622073117310721172147257321762086204620163016206320472073201720 (.L 45 0x113c00123c00103c00133c00164430015800004830010000054030050c00044c30040c00010800060c00170830172000151830085400081c001c1c301c50001b50000c50001a6c301a6400196000172000015800085400143800133c00123c00113c00103c000d38300d24000b30300b24000a2400081c00060c00050c00040c0001080001000 15 17) = true ∧
    ckA 10 273 2 6 5 1 7 1 34 0x5720862007309731173106229721872196207321473157309631863187310731972096218621762157295639763157317630863047201730473073200623963076208720 (.L 55 0x190c000344000308000348002064202004000044200100000808200920001d48301d6000210400095800185c000784200710000558200510000a5c300b2800061000132c002104002004001f18201f70001e4c301e70001570001b70001d60001c40001a6c200e6800190c00185c00095800145420142c00132c000c2c000348000344000f40200e3c000e34000c28000b280009200007100006100005100003080001000 3 25) = true ∧
    ckA 10 273 2 6 4 0 6 0 29 0x96218621072107315721062216314621632116210631063016304634632076215621062306211721173107301730072017204724732073214721 (.L 45 0xb68000b64000b48000b2800096830090400086430080400164830145800132830144c000100001454001800300d60000c54300d30000d6c001c6c301c5c00075c000d6c000b68001714000b64000d6000174400145800145400144c000b48001044301038000f38000d30000b2800090400080400061c3006080004143004080003080001000 26 11) = true ∧
    ckA 10 273 2 6 4 1 6 1 34 0x9730862187211731472196208620972087207321473106230731762157211730762057289621073096310622972157318730963086305730563876307631863173204730 (.L 56 0xf30000c2c000d30000e3000203c202050001f2c201f5000023420030800123830120400144c000a0c000100001d4c201d6000172820185c000600300610001e60000910001578201654002124302158002050001f50001670001620001668001e60001d60001b70201b4400196820194400185c00165400144c001204001140000f30000e30000d30000c2c000a0c0006140009100007202007100006100005100003080001000 12 15) = true ∧
    ckA 10 273 2 6 9 0 8 0 41 0x17301731172116214621632116314620163086307321763056300631963007210731732017206320463096205620472057208724862076200623062107200730862156214721572187257621063006229621 (.X 51 0x108000100000a04000c4c000c2c001628301758001b30001a3000193000183000090400282430285c00115c00276030277800266430267800258c00248c002388002154002054001d7c000f38001e18001d70001b30001a30001930001830001758000810001550000c4c001234001044301034000f34000e34000c2c000a0400090400080c00070c00051830050c00040c0001080001000 3 8 25 (.L 18 0xc4c001a30000e4c200e34001f68201d7c001234001d7000214820215400147020155000205400028020010800010000080020080c0 19 12) (.L 10 0xc2c001b3000252c30258c00226c30238800248c00079030070c00080c0 11 12)) = true ∧
    ckA 10 273 2 6 9 1 8 1 46 0x5621972957210620463096215730762186218730562057204621073197309620963006319728062357314620163047301730472073208630073063201620963176305630632116317631863106220630472117314731732176208620 (.X 36 0x2d980007b00026ac0007a80010a40007a0002734002694000d9000230400220400212c002068001f68001e68001d68001c68001b6800096400106000105c00164c00154c00144c000d4800074400103c000738000d30000b280009200007180005080004080003080001000 0 1 24 (.X 7 0x2068001f68001d68001c68001e680000782001000 2 4 7 (.L 27 0x7440007180007a000154430154c00171830105c0025a020269400164c0010a4002d98002758302734000ca4300d300021b420212c000d48000b28001d48301d68001c28201c680020680004803004080 17 7) (.L 25 0x1f68001d6800247c200d90001274200d4800273400169c20164c00154c0011542007440007a00007380025a02026940008382009200026ac0009640005ac2005080003642003080004080 26 31)) (.L 16 0x7180007a800074400171830105c000fa830103c00154430154c00106000144c0023603023040022503022040001000 6 7)) = true ∧
    ckA 10 273 2 6 9 0 11 0 35 0x57205620762086200731173196200721063007204721572187257621062307300631163163210622062046315631863576317321172116304620173017204720732063201620 (.L 54 0xf4c00193c001a3c000f3800054c30050800046430040800076830070400003830010000030800060400220c30208800211830208400207c001c7c30147000146c00086c300920001e5000208800208400207c001d7830097400147000146c000960001a3c00193c001760301754001654001448000f4c001148301140000d40000f38000c34300c28000b280009200007040006040005080004080003080001000 19 15) = true ∧
    ckA 10 273 2 6 9 1 11 1 41 0x7319639063197290721962157218621562176211731472117217321163146216321973007309630972006239620062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x13a000119c00139800119400139000118c00227c00217c00207c001e6c001d6c001c6c001a6000196000135c001158001354001350001348001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 6 (.L 19 0x135c001354001350001348000f5c200f30000d54200d30000b50200b1c00094820091c000e30000a1c00063820060c00042820040c00050c0 23 19) (.L 30 0x13a0001390001398001348001ea0301e6c001c90301c6c001a98301a6000094820091c001d6c00196000081c00227430227c00206430207c00022020020000217c00010000238430118c00100420114000115800055830050c0 40 19)) = true ∧
    ckA 10 273 2 6 8 0 10 0 39 0x172147215720562016316321462176208620872473211731862156217621572107309621072006200622162006301630462063204630563076308634073106310721472017307320172006239620 (.L 69 0x70400060400080400010000221c302284002618302670001b20301c6c001e00201f78002180002570001f8c00198030196000179430185c000e8c200e34001a6000113400156830154800134420134800164800144800045830040c00025030030800050c00267000257000241430247c001f8c001f78002284002180001f74001e74000c38001c6c001a6000196000185c001648001048001548001448001348001134000f40300f34000c34000e34000b30300b28000a2400080400070400060400050c00040c0003080001000 1 7) = true ∧
    ckA 10 273 2 6 8 1 10 1 41 0x17204730173007319728732047208721873096204620163016206320962106200730063096319638972157311731473176318631062207208621762157217630573006239730862057207620562073214721 (.X 32 0x288c00278c00268c00251c00241c002388000b8400098000077c001e6c001d6c001c6c001a38001938001838001738001638000754000e5000134000120400110400103c000e34000b30000b2800092000071800050c00040c0003080001000 3 5 25 (.L 19 0xe3400183800173800193800283430288c00266030268c001d5c301d6c001c64301c6c002388001e6c00048830040c00027830030800050c0 13 14) (.L 30 0x1638000e50001a38001838000f5820103c002150200b84000c68200b3000266030268c001340000b2800278c00114c20110400002820010000089c30092000120400098000254820251c00068030071800077c00057c20050c0 14 22)) = true ∧
    ckA 10 273 2 6 1 0 5 1 39 0x463086305730473006300730963116308631973007258730632046200622963007317630563097218721962186210623962086205720562076207631573147311731732176215729472073201730 (.X 32 0x2668002554001590002304002260002160002060001844001a7c001e24001d3c001c3c00156c001a6400184c000f5c000f5800155000124c201210001044201010000f38000d28000c28000b2800092000071400061400040c0001080001000 0 1 7 (.L 27 0xf5c000f38000f5800255c202554000d38200d28000658300614001550000b2800071400265020266800192c201a6400081c300920001a7c001e2400227c2022600020783020600021600000843001000 23 15) (.L 16 0xf5c001d3c000f3800255c202554001b7420156c000d38200d28001590000c280023902023040002302001080001000 23 15)) = true ∧
    ckA 10 273 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

lemma c_222_1e_3e : ckA 10 273 2 6 1 0 3 0 41 0x7319631063597210725962157318631763187215721862176214731173147217321973007300630072006239620062206208730573076305720862056207620473017304720172073201630462016206320 (.X 32 0x13a000119c00139800119400139000118c002280002180001f70001e70001d70001b60001a6000196000135c001158001154001150001348001140000f34000e34000c24000b24000a240008100007100006100005100003000002000001000 9 11 24 (.L 19 0x1158001150001154001140000758300710000550300510000354300300000140300100000610000200000c18300c24000a08300a24000b240 22 17) (.L 30 0x119c00119400118c00115800219c202180001f94201f70001d8c201d70000758300710002280001e70000810001b88201b60001978201960000e20300e34001a60000f340028682013a000173c30135c001348000b48200b240 39 17)) = true := g_20.1
lemma c_222_1l_3l : ckA 10 273 2 6 1 1 3 1 39 0x973107319621873157319631863176319721872186217621473117315721472117297321563146311639632106220730963097200623962057308630763087205720862076204730173047207320 (.L 66 0xc38000c34000c2c000c9400093820092000073420071000052c200510001994301954000a20000610001a5400032820030000011820010000226830227c00020000237c000f0820103c00268c301098001090001c90201c6c001098000c9400108400225000107800195800109000237c00227c00208420207c00147c001d78201d6c00186c001c6c001a5400195400176020175400165400135020134400124400103c000c38000c34000c2c000a200009200007100006100005100003000002000001000 14 12) = true := g_20.2.1
lemma c_222_0e_2e : ckA 10 273 2 6 0 0 2 0 41 0x7310631072196215721862156217621173147211721732116314621632197300730963006349720072406239620062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x13a000139c001398001194002484002384002284002074001f74001e74001c68001b6800136400116000135c001158001354001150001348001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 7 (.L 19 0x136400135c001354001348000f64200f30000d5c200d30000b54200b1c00094820091c000e30000a1c00063820060c00042820040c00050c0 25 19) (.L 30 0x13a000139800139c0013480020a0302074001e98301e74001c9c301c6800094820091c001f74001b6800081c00247c30248400226c30228400022020020000238400010000258c30119400100420114000116000056030050c0 40 19)) = true := g_20.2.2.1
lemma c_222_0l_2l : ckA 10 273 2 6 0 1 2 1 39 0x73196319721962157318631763187215721862176214731173147217321973006220730062396208730573096308630763097208720862076204730173057204720172873205630463016386320 (.L 66 0x169400169000168c001654002194202180001f90201f70001d8c201d70000854300810002280001e70000910001b88201b60001978201960001124301138001a6000123800266820149800174830145c00144c000b4c200b2800149800169400169000168c002280002180001f70001e70001d70001b60001a6000196000145c00165400144000110c00143400081400144c001238001138000f40200f38000338000c34200c28000728000b2800091000081000061c20061000051000020c2002000001000 37 22) = true := g_20.2.2.2.1
lemma c_222_5e_4e : ckA 10 273 2 6 5 0 4 0 37 0x1631962186215621762106309630962056206321462146201620072017200730173006230631062206200721172107311731472573211630863073204724632046307620862076305630 (.X 37 0x117c001e4c001d4c00134800114000246c00234400174400228000218000117c000f4c001e4c001d4c000d4c001c0c001b6800191400181400115400165c30161c001454300750001348001140000e3c300e28000c34300c28000b280005240008040007180005100003080001000 2 3 24 (.L 21 0x117c00234400097c30052400228c202280000510002180000010300100001a84201b6800080400246c001e20301e4c001290201348001d4c0002742003080 31 17) (.L 10 0x114000117c00184030181400097c300524001914001c64301c0c0003080 16 17)) = true := g_20.2.2.2.2.1
lemma c_222_5l_4l : ckA 10 273 2 6 5 1 4 1 37 0x4630063086306320163096218621073056307630573007319731972187210622963176215729863187315731763147307320173096300623972087209620862057287620473117317321 (.X 37 0x158c001574001560001550000928002484001f5400158c00226c002180001e7c20137800155c001574001b70001b6800192400082400156000165c201358001550001348001138001038000f38000d30000c2c00092800091800072020070c00051820050c00040c0002000001000 0 1 6 (.L 18 0x158c00157400208c302180000b74300c2c002484000d30001c90301b70001a34301b6800226c000a883009280019240001643001000 35 21) (.L 10 0x1550001560001150201138001060201038000f3800023c2002000001000 20 21)) = true := g_20.2.2.2.2.2.1
lemma c_222_5e_7e : ckA 10 273 2 6 5 0 7 0 29 0x96200631163163214635572017305620062306200720073006300622073117310721172147257321762086204620163016206320472073201720 (.L 45 0x113c00123c00103c00133c00164430015800004830010000054030050c00044c30040c00010800060c00170830172000151830085400081c001c1c301c50001b50000c50001a6c301a6400196000172000015800085400143800133c00123c00113c00103c000d38300d24000b30300b24000a2400081c00060c00050c00040c0001080001000 15 17) = true := g_20.2.2.2.2.2.2.1
lemma c_222_5l_7l : ckA 10 273 2 6 5 1 7 1 34 0x5720862007309731173106229721872196207321473157309631863187310731972096218621762157295639763157317630863047201730473073200623963076208720 (.L 55 0x190c000344000308000348002064202004000044200100000808200920001d48301d6000210400095800185c000784200710000558200510000a5c300b2800061000132c002104002004001f18201f70001e4c301e70001570001b70001d60001c40001a6c200e6800190c00185c00095800145420142c00132c000c2c000348000344000f40200e3c000e34000c28000b280009200007100006100005100003080001000 3 25) = true := g_20.2.2.2.2.2.2.2.1
lemma c_222_4e_6e : ckA 10 273 2 6 4 0 6 0 29 0x96218621072107315721062216314621632116210631063016304634632076215621062306211721173107301730072017204724732073214721 (.L 45 0xb68000b64000b48000b2800096830090400086430080400164830145800132830144c000100001454001800300d60000c54300d30000d6c001c6c301c5c00075c000d6c000b68001714000b64000d6000174400145800145400144c000b48001044301038000f38000d30000b2800090400080400061c3006080004143004080003080001000 26 11) = true := g_20.2.2.2.2.2.2.2.2.1
lemma c_222_4l_6l : ckA 10 273 2 6 4 1 6 1 34 0x9730862187211731472196208620972087207321473106230731762157211730762057289621073096310622972157318730963086305730563876307631863173204730 (.L 56 0xf30000c2c000d30000e3000203c202050001f2c201f5000023420030800123830120400144c000a0c000100001d4c201d6000172820185c000600300610001e60000910001578201654002124302158002050001f50001670001620001668001e60001d60001b70201b4400196820194400185c00165400144c001204001140000f30000e30000d30000c2c000a0c0006140009100007202007100006100005100003080001000 12 15) = true := g_20.2.2.2.2.2.2.2.2.2.1
lemma c_222_9e_8e : ckA 10 273 2 6 9 0 8 0 41 0x17301731172116214621632116314620163086307321763056300631963007210731732017206320463096205620472057208724862076200623062107200730862156214721572187257621063006229621 (.X 51 0x108000100000a04000c4c000c2c001628301758001b30001a3000193000183000090400282430285c00115c00276030277800266430267800258c00248c002388002154002054001d7c000f38001e18001d70001b30001a30001930001830001758000810001550000c4c001234001044301034000f34000e34000c2c000a0400090400080c00070c00051830050c00040c0001080001000 3 8 25 (.L 18 0xc4c001a30000e4c200e34001f68201d7c001234001d7000214820215400147020155000205400028020010800010000080020080c0 19 12) (.L 10 0xc2c001b3000252c30258c00226c30238800248c00079030070c00080c0 11 12)) = true := g_20.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_9l_8l : ckA 10 273 2 6 9 1 8 1 46 0x5621972957210620463096215730762186218730562057204621073197309620963006319728062357314620163047301730472073208630073063201620963176305630632116317631863106220630472117314731732176208620 (.X 36 0x2d980007b00026ac0007a80010a40007a0002734002694000d9000230400220400212c002068001f68001e68001d68001c68001b6800096400106000105c00164c00154c00144c000d4800074400103c000738000d30000b280009200007180005080004080003080001000 0 1 24 (.X 7 0x2068001f68001d68001c68001e680000782001000 2 4 7 (.L 27 0x7440007180007a000154430154c00171830105c0025a020269400164c0010a4002d98002758302734000ca4300d300021b420212c000d48000b28001d48301d68001c28201c680020680004803004080 17 7) (.L 25 0x1f68001d6800247c200d90001274200d4800273400169c20164c00154c0011542007440007a00007380025a02026940008382009200026ac0009640005ac2005080003642003080004080 26 31)) (.L 16 0x7180007a800074400171830105c000fa830103c00154430154c00106000144c0023603023040022503022040001000 6 7)) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_9e_11e : ckA 10 273 2 6 9 0 11 0 35 0x57205620762086200731173196200721063007204721572187257621062307300631163163210622062046315631863576317321172116304620173017204720732063201620 (.L 54 0xf4c00193c001a3c000f3800054c30050800046430040800076830070400003830010000030800060400220c30208800211830208400207c001c7c30147000146c00086c300920001e5000208800208400207c001d7830097400147000146c000960001a3c00193c001760301754001654001448000f4c001148301140000d40000f38000c34300c28000b280009200007040006040005080004080003080001000 19 15) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_9l_11l : ckA 10 273 2 6 9 1 11 1 41 0x7319639063197290721962157218621562176211731472117217321163146216321973007309630972006239620062206208730573086307630872057208620562076204730173047207320462016206320 (.X 32 0x13a000119c00139800119400139000118c00227c00217c00207c001e6c001d6c001c6c001a6000196000135c001158001354001350001348001140000f30000e30000d30000b1c000a1c00091c00081c00060c00050c00040c0002000001000 3 5 6 (.L 19 0x135c001354001350001348000f5c200f30000d54200d30000b50200b1c00094820091c000e30000a1c00063820060c00042820040c00050c0 23 19) (.L 30 0x13a0001390001398001348001ea0301e6c001c90301c6c001a98301a6000094820091c001d6c00196000081c00227430227c00206430207c00022020020000217c00010000238430118c00100420114000115800055830050c0 40 19)) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_8e_10e : ckA 10 273 2 6 8 0 10 0 39 0x172147215720562016316321462176208620872473211731862156217621572107309621072006200622162006301630462063204630563076308634073106310721472017307320172006239620 (.L 69 0x70400060400080400010000221c302284002618302670001b20301c6c001e00201f78002180002570001f8c00198030196000179430185c000e8c200e34001a6000113400156830154800134420134800164800144800045830040c00025030030800050c00267000257000241430247c001f8c001f78002284002180001f74001e74000c38001c6c001a6000196000185c001648001048001548001448001348001134000f40300f34000c34000e34000b30300b28000a2400080400070400060400050c00040c0003080001000 1 7) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_8l_10l : ckA 10 273 2 6 8 1 10 1 41 0x17204730173007319728732047208721873096204620163016206320962106200730063096319638972157311731473176318631062207208621762157217630573006239730862057207620562073214721 (.X 32 0x288c00278c00268c00251c00241c002388000b8400098000077c001e6c001d6c001c6c001a38001938001838001738001638000754000e5000134000120400110400103c000e34000b30000b2800092000071800050c00040c0003080001000 3 5 25 (.L 19 0xe3400183800173800193800283430288c00266030268c001d5c301d6c001c64301c6c002388001e6c00048830040c00027830030800050c0 13 14) (.L 30 0x1638000e50001a38001838000f5820103c002150200b84000c68200b3000266030268c001340000b2800278c00114c20110400002820010000089c30092000120400098000254820251c00068030071800077c00057c20050c0 14 22)) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_1e_5l : ckA 10 273 2 6 1 0 5 1 39 0x463086305730473006300730963116308631973007258730632046200622963007317630563097218721962186210623962086205720562076207631573147311731732176215729472073201730 (.X 32 0x2668002554001590002304002260002160002060001844001a7c001e24001d3c001c3c00156c001a6400184c000f5c000f5800155000124c201210001044201010000f38000d28000c28000b2800092000071400061400040c0001080001000 0 1 7 (.L 27 0xf5c000f38000f5800255c202554000d38200d28000658300614001550000b2800071400265020266800192c201a6400081c300920001a7c001e2400227c2022600020783020600021600000843001000 23 15) (.L 16 0xf5c001d3c000f3800255c202554001b7420156c000d38200d28001590000c280023902023040002302001080001000 23 15)) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma c_222_1l_5e : ckA 10 273 2 6 1 1 5 0 3 0x472517297321 (.L 2 0x2000001000 0 2) = true := g_20.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
lemma g_21 :
    ckA 10 273 2 6 5 0 9 1 39 0x562086207620572016204630462056306320163056214621632116319621972907307621862186301730763057304720962096300631062306307320473007311731072117210622062073214725 (.X 32 0x249800249400248c002278001e84001e8000117c001e74001c54001a6c001a6400180c00170c00160c00155000114c00122400114000093c000e2c000d2c000c2c00072c00052c00032800092000061c3006040004143004040003080001000 37 36 24 (.L 27 0x32800160c00180c001d28301e74001258301224001460201550001e84000920001c54001f8430117c001020301140001b70201a6c00114c001a64000d4c300d2c000c64200c2c000e2c0025382024940 10 3) (.L 16 0x30800032800160c002208302278001d28301e74001258301224001e8000093c00268030249800233c30248c0024940 2 3)) = true ∧
    ckA 10 273 2 6 5 1 9 0 3 0x872557297621 (.L 2 0x2000001000 0 2) = true := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

lemma c_222_5e_9l : ckA 10 273 2 6 5 0 9 1 39 0x562086207620572016204630462056306320163056214621632116319621972907307621862186301730763057304720962096300631062306307320473007311731072117210622062073214725 (.X 32 0x249800249400248c002278001e84001e8000117c001e74001c54001a6c001a6400180c00170c00160c00155000114c00122400114000093c000e2c000d2c000c2c00072c00052c00032800092000061c3006040004143004040003080001000 37 36 24 (.L 27 0x32800160c00180c001d28301e74001258301224001460201550001e84000920001c54001f8430117c001020301140001b70201a6c00114c001a64000d4c300d2c000c64200c2c000e2c0025382024940 10 3) (.L 16 0x30800032800160c002208302278001d28301e74001258301224001e8000093c00268030249800233c30248c0024940 2 3)) = true := g_21.1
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

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3.sol
