import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
Separated-cell certificates for the fixed sign pattern with `2 <= i` and `i + 4 <= j`.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4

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
def wn (i j e : ℕ) : Bool := (Nat.beq e i || Nat.beq e (i + 1)) || (Nat.beq e j || Nat.beq e (j + 1))

def okc (Z i j : ℕ) (q : ℕ) : Bool :=
  bif b1 q 1 then Nat.beq (ei q 4) i && Nat.beq (ei q 8) j else
  bif Nat.beq (fg q) 0 then Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) && (wn i j (ei q 4) && wn i j (ei q 8)))))) else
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
    {i j : ℕ} (hij : i + 1 < j) (hj : j < n - 2)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ∃ x, Wc n (b x) s u v k) {x y : Fin N}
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
      (κ (ei r 8) = i ∨ κ (ei r 8) = i + 1 ∨ κ (ei r 8) = j ∨ κ (ei r 8) = j + 1) := by
    intro r hr
    simp only [isF, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at hr
    rcases hr.2.1 with ⟨a1, a2⟩ | ⟨a1, a2⟩
    · rw [a1, a2]; exact ⟨Or.inl kA.1, Or.inr (Or.inr (Or.inr kB.2))⟩
    · rw [a1, a2]; exact ⟨Or.inr (Or.inl kA.2), Or.inr (Or.inr (Or.inl kB.1))⟩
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
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
        have t2 := Nat.eq_of_beq_eq_true t2
        have T1 := Y.top h2
        have T2 := Y.top h3
        obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4) (Y.ne h3 h2 h5) (wnk _ h6) (wnk _ h7)
        exact (mm_std Y t1 (by omega) h2 h3 (by omega) h4 h5 hz (isl z) (by omega) (by omega)).elim fun m M =>
          ⟨z, m, M, by rw [Inn, if_neg (by rw [t1]; decide)]; exact hz⟩
      | false =>
        rw [t2, cond_false, Bool.and_eq_true] at hr
        obtain ⟨h0, h3⟩ := hr
        have h3 := Nat.eq_of_beq_eq_true h3
        obtain ⟨-, g1, g2, g3, g4, g5, g6⟩ := isF_ok r h0
        have T1 := Y.top g2
        have T2 := Y.top g3
        obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj g1 g2) (by omega) (by omega) (Y.ne g3 (by omega) g4) (Y.ne g3 g2 g5) (wfix r h0).1 (wfix r h0).2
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
    push Not at g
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
  hij : i + 1 < j
  hj : j < n - 2
  full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (u = i ∨ u = i + 1 ∨ u = j ∨ u = j + 1) → (v = i ∨ v = i + 1 ∨ v = j ∨ v = j + 1) → ∃ x, Wc n (b x) s u v k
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


def Gc1m4_1m34_0 : List ℕ := [129767388074512, 92405466518032, 129788861772561, 200136132206848, 200124001341952]

private theorem c1m4_1m34_0_0_3 : Ce 8 1 2 6 281472092108338 Gc1m4_1m34_0 0 5 :=
  ⟨15, 0x173047297621572976317320472406220730573057245731563847314638, 0, 0x2c308b040, 0x0, (.L 54 0xa14028b14100b1402c31410031400c414100a1401432811432c10031001000c100300000d0c10033410c214100d0000013410020c00c008110200100b2802cc2810030003410c10010c128730100134000304000334000304300328000b28000728000718000c1c000304000c2c00032c000e18300938000334000134000210000c28000328000728000b280009200007180002140004140002000001000004000 5 10), by decide +kernel⟩

private theorem c1m4_1m34_0_0_1 : Ce 9 33 2 7 281472360548146 Gc1m4_1m34_0 0 5 :=
  ⟨15, 0x482968316738073568295735472187310722872158245831573848314738, 0, 0x2c308b040, 0x0, (.X 94 0x62c02c31812c31410072c02c21c100c20000c1c000c1802433012033011c33011833010071001c21010033000032c00021c03020c12c20c12430811c30811030810030800031800031400031000800c11800c11400c11000c12cc0010032413032410832411432410000c000e0c10033810000c00010c11470c100e2010ce2010c23012cc0810003800013810c138100338000304000e0400031c00091c000d0c300d04300d1c000718000914000814000614000338000004000304000e04000030000324000008000c08000e2000001c00031c000c1c00091c000d1c00021c000018000318000c1800091800071800002c000c2c00092c00022c00082c000014000314000a140009140008140007140006140000100002100 7 9 15 (.L 10 0x1000091010002400091000022411022410090800872411072410091c0 4 0) (.L 48 0xc18030818100c20030020100818000520118520100814020014100014014600114320100320020b0c10002000032c020b0010c02c100018000b18100b1410002c00092c11892c11492c10092c02472c10072c00062c01c52c11852c100b1401462c10091800062c00071800032400091c000c2410cc2411cc24118c24100c2403002410002400072411472410091c0 6 12)), by decide +kernel⟩

private theorem c1m4_1m34_0_0_2 : Ce 9 17 2 7 281472360548146 Gc1m4_1m34_0 0 6 :=
  ⟨15, 0x83018308320482487210722682987316824683058296831673858315738, 0, 0x2c308b040, 0x0, (.L 50 0x71401c81410081400071402031411c31410031401460c10060c01800c10000c00040c11432010001000011010c51810081c02091c124a2010c21410020c01820010c00810000c00010c10040c00030400081c00030430031c00091c000928000938000d38300d30000c2c000600000a2000060800000800080c00040c00091c00081c00031c0006140002140000040004040003040 5 7), by decide +kernel⟩

private theorem c1m4_1m34_0_0_0 : Ce 10 81 2 8 281472628987954 Gc1m4_1m34_0 0 6 :=
  ⟨17, 0x79310822093098217929983178386924492419309320683559296931683859315838, 0, 0x2c308b040, 0x0, (.X 60 0x2430812420c124a0c10032402400c10000c01440010c400100010000110100a0c02c22811422810c22812422810022c00832c100310108314108f2c128f2c10020c00c00810000c00010c10010c000310000b3c000b14000b0c000f3800073830071800000800022c00100430100c30102c00000400023c000b3c000028000228000b28000f28000f34000f38000b14000d30000b0c00010c00050c000024000224000a240008180007180001100005100003100 9 5 28 (.L 12 0xb1402c214100b14008a1412ca14100214000a140080141280141000140009141005240 5 11) (.L 9 0xa14028b14100b14000a1402c2141282141002140089141005240 5 10)), by decide +kernel⟩

private theorem c1m4_1m34_0_1_3 : Ce 8 16 2 6 281472092108338 Gc1m4_1m34_0 1 1 :=
  ⟨25, 0x731062347317321573176305638763106224620632076215729562017311635073017307620472473201729163807290638, 0, 0x543095040, 0x0, (.L 114 0x91001072411c32410091000c624110624100624024a18100a1802831812431812811810c11810011801820410021800031800871810c71810070c00071800072400020400c11c11811c12411c10870410070400020401c80410880410080400572010401c15c72011c65c11810c10172005c02010402010c21c12070811841c104a2411840810902010102010432810170000015c119704100610001720001704001718001760000a04000a60300a5400165400145830144400170400176000171800031800011800062c000240000040001140000f2c200f3800174c001720000720001760000708000808000a0c00020c000a04001704000304000700000800000100001718000718000318000118000a54001654000354001444001348000840000240000d40000040001140000238000f38000d3000062c000a240003240001240006240007203007100002100006100005100 4 9), by decide +kernel⟩

private theorem c1m4_1m34_0_1_1 : Ce 9 34 3 7 281472378373955 Gc1m4_1m34_0 1 1 :=
  ⟨35, 0x68390841873108342841274854301841643007320431843158416748743068340733074568418741084058342840183484308730174507311431184024311839174808390748, 0, 0x603098040, 0x0, (.X 184 0x3ce24100e24039924100f2402533c12533813ce4c100e4c03d94c13994c14ca64124a6410123800194c00192800192403994814d264129264125264101264066048100f4c000f2404c13c12413c10194c001924000f0404816414c16412416413d90410c52c10452c10c214138d4c10dd3016c01410401410006c00016c16016c138d24114d2413ce14138a34114a3410190400406410053010c274101280048f8010403813d980101938128e64114e6411c10c101524000d24001424001324000a2400123c00123800121c00124c001228001224001284001b04001e84301e6c301e5c001758001238000f3800123c001058300f40000f14000e64001908001900001914000f38000014000614000510000c14000f64002064000e64000e30000e14000c38300c14300c28000b28000a14000f80000f38002088001284000f64002064000e64001908000e0000190000197c000274000e3400080c00020c001e5c001550000250001d5000121c00081c00181c00031c000e30000030001d3000086c00036c001204000f04000004001804000304000704001b04001470000e4c000d4c00014c000818001818000318000718001b18000118001468000e2c000e28001928001828000d28000328000c28001328000b28001758001524001224000e24000d24000324001424000124001324000a24001244000f40000f14000e14000214000014000d14000c14000614000b14000a140009140008100003100007100006100005100 12 3 7 (.L 45 0x1570071454101570001550054950101470001a7030146800142405022410022400832410032400c524100224024508109914100914024f1413c12410c124101524000324000124001224001204000124048e04124e04100124000e04000f1400191403850413c114164114100114004314138c04114c04100314000c04014c0c1043301003300 28 21) (.X 56 0x2ce0c128e0c100e0c03800c12c51812c51012c51c11061c10071801c11812061010071000061000061020011800071401850411c11410081c01d820100860021b6012986c10186c06066c100818000810018520110520101b18001b2800081401856c12856c121b1410000c000714001b1400011400061400051000050c12c50c12031411c31416c31410431411831411031410000c000328000314000c0c128c0c114c0c1003300 5 11 13 (.L 14 0x62c01882c10082c02072c10072c00062c02042c11c42c11842c100b1001852c11052c10072c000b140 11 6) (.L 13 0x1b2c06c12c101b2c00012c06c32c10432c10032c00ca2c16ca2c100b2800452c12852c100b140 11 27))), by decide +kernel⟩

private theorem c1m4_1m34_0_1_2 : Ce 9 33 3 7 281472378373955 Gc1m4_1m34_0 1 2 :=
  ⟨24, 0x684187416730674887400841073358416839873058340732284084300840743057308431873128412839274818391748, 0, 0x603098040, 0x0, (.X 103 0x44a30100c28030e2813094410112402c144124144100210008c10100c38044130138130124c04100c04000c10004030110030144b24104b2412c930128930104c2410c22c10001002c11010011012ce44128e4410513810402c138a2c130304110304100330000c4400c530144530110530100e28000344001114001138001104001128001124001148000110001138000e04000448300610001538000c00001124000640000c0800114c00075420081c000c24000b24000a24000510000344000c2c000c00000b00000318001740301758000c58000314000c14000308000c08000b08001538001138000b3800144c00114c001148000304001104000004000e0400022000064000053c000c28000b24300b28000228000e28000d28000c24000b24000a2400081c0003100006100005100001100 11 3 13 (.L 12 0xc04000124030b04124b04100c2c03112c10512c10112c000b0404432c10432c10032c0 1 12) (.L 9 0xa10028210100210000a10008b10128b10100b1001032c10032c0 4 10)), by decide +kernel⟩

private theorem c1m4_1m34_0_1_0 : Ce 10 69 4 8 281472664639572 Gc1m4_1m34_0 1 2 :=
  ⟨32, 0x79517840695139510951694498403950385868408540084315411950295139492950794995419540294498510944095098410842985078582949285819491858, 0, 0x6c309b040, 0x0, (.X 148 0x2c940100940040624118850150c18100c18030118100850020050124e4012ce40100118050018104018150f2013140c10140003c15010015013140414c14410cf2c104f2c11900414023c10c23c10403c101018001418040718150718150c3c10062013c81813081810834014434010122014c10c13d950131950124d40138d4012cd4012473812c73810193000143000140c001404000144001950000850001b5000140c00140400141c001034001c6c301c44300d70001950001d34000018000f00001978001f74300a7c000a18000f20000848000818000e34000850000f3000083000183c301820301848301830000c2c00167820165400072c000a18000f18000c18000018000818000718000f64000a7c000f20000848000f08001978000938001038000934001d34001034000e34001070000d70000550001950001b50000f4c001a30000f3000193000083000183000133000100c00020c00140c00130c000c0c001754001654001004001404001304000c04000304000f0000080000120000010000104400034400014400091c00101c000e1c00092c000f2c000e2c000d2c000c2c00072c000a180009180008180000180007180005100 20 15 36 (.L 7 0x118018f04100f04000f1800543c11943c100f500 6 1) (.X 18 0x2cf40100f4004033c12cf0c13134410134404434c13130c10130c00cf4c12cf4c100f4c04c13c100f0c000f0400d43c10543c100f500 11 15 15 (.L 13 0x32c00d12c10112c04532c10132c00032c04cc2c10cc2c144c2c100c2c04cf2c130f2c100f2c0 11 3) (.L 14 0x32c00d12c10112c04412c10032c00012c00d02c10502c14502c10102c040f2c10cf2c10012c000f2c0 11 3))), by decide +kernel⟩

private theorem c1m4_1m34_0_2_3 : Ce 8 1 2 6 281472092108338 Gc1m4_1m34_0 2 5 :=
  ⟨19, 0x7621472957294731573056380730173073207321172906226320763116384620572447245731, 0, 0x542015040, 0x0, (.X 141 0x4738144f0c100040001018040600144018140018118544101114000018014644101118101118044f1811843c100e1c03821c10010c00c504100f1801c60813c218138218100f0800021c00021803c50811c508118508100114018704114704100f1003c31010021c00011c00831c10431c100114000f0c00070c00040c00831410431414450c10050c14050c13c50c11c50c11050c10050c03820c11420c10441c13c71010831814060c11c60c11460c10021401850014401410801410011000461010c61010101800100c01874010c740114f44110a0410101c00101404051c13c51c14071413893c13493c11d240144f0010113c00093c00110000003c00003c300014001014000f14000f1c00071800071400071000070c00020c00121c00063400060c00042800110000124000004000113c00003c00093c00000800093800023800013800121c000c1c000f1c000018000f18000218000118000718001114000014001014000f14000714000614000f10000710000610000510000934000e34000634000b30300b2800012800042800092000020c00010c00070c00060c00050c00040c0 13 6 32 (.L 25 0xf3803d138101138044038100038001038100f3804433810033814033813c338140e0c100e0c00c138101138000038001038000138044638100638140638104638100e18038d181006340 14 15) (.L 3 0xf3403c6341006340 13 15)), by decide +kernel⟩

private theorem c1m4_1m34_0_2_1 : Ce 9 33 2 7 281472360548146 Gc1m4_1m34_0 2 5 :=
  ⟨18, 0x83018308320072218298321483147381738472087318721682973206738582448246831, 1, 0x6020180402c00cb2ca, 0x6400, (.X 55 0x28c2c11002c100b1002c210100b0800021002c70811070810881c10072001c22010070801070010801c10041401071410071401461c11ce1811c420108810100808000b30000e1c00071400081000040c000b00001138000b1c00002c30001c000e1c00104430103c00013c000720000008000808000e18000718000b30000a30000d30000b10000010000a1000091000071000081000021000001400071400061400040c0 10 11 11 (.L 9 0x40c01050c10040c00050c01000c11400c10000c000000400b280 3 4) (.L 3 0xa10010b28100b280 4 10)), by decide +kernel⟩

private theorem c1m4_1m34_0_2_2 : Ce 9 17 2 7 281472360548146 Gc1m4_1m34_0 2 6 :=
  ⟨21, 0x182917384831472018304824832047388321732067380722083087318721682958715720682458246831, 1, 0x6020180402c028b48d, 0x6400, (.X 85 0x400070410070810070400831c10431c10070c00c21c11cb0812c04811c90c10022c00090c02c90810c22411cb0c124b0c100224008724100b1402c71410071401461c11c91810021c00801c12c70011030812c308134c48128c48100c4800121000120000020c00072400004830070000071400090c00092c00110c20112c000b0c000b34000b28000920000c48000724000c5000121000020000120000070000040000071800091800132c00022c00122c00072c00092c00112c00042c00002c00020c00070c00090c00040c000b0c001020301038000f38000c34000b34000c28000b280009200007140000140006140002040004040000040003040 4 2 15 (.L 7 0x40044001004000004040002101042101002100 1 0) (.X 4 0x122c04842c12c2101002100 10 11 3 (.L 3 0x1228048b28100b280 10 18) (.L 8 0xb3402d234101234000000500528100a14014b28100b280 13 11))), by decide +kernel⟩

private theorem c1m4_1m34_0_2_0 : Ce 10 81 2 8 281472628987954 Gc1m4_1m34_0 2 6 :=
  ⟨21, 0x983148200930783818385820483883205981493149241930932008227929982193211929692459247931, 1, 0x6c201b0402c044b2ce, 0x7400, (.X 73 0x3402c100234001408135408100004000f04108f5010143c14442c13842c15133c10143c05023c134f08130f08150d4c10063403541810071801875011941c11c518101408008050135400100c2c00042c00002c00141c00002c301400001418000748000d3800094830092000141c00140000144c00143c00133c001418000018000008000f0800143400003400133c201334000f34000234000030000f30000d30000748000d44000444000d40000004000f04000204000c04000d3800043800002c000d2c000c2c00042c000a2000092000071400061400040c0 12 2 15 (.L 7 0xc04004030100030000c040002301042301002300 1 12) (.X 4 0xd2c02cc341342301002300 17 13 7 (.L 3 0x112c02cd44100d440 11 17) (.L 8 0xd38034b38100e2c000000500644100644018d44100d440 14 13))), by decide +kernel⟩

private theorem c1m4_1m34_0_f0 : Ce 8 1 2 6 281472092108338 Gc1m4_1m34_0 3 0 :=
  ⟨26, 0x56387630073107290623472417301731732076205724462063205620473156351638573176217321763117295729062207300638, 2, 0x54425558054f215508, 0x10015402, (.X 174 0xa30028830100b38000b30038f2c130f2c100e20000c2002c83c138f20130f20100f20000000420550104458100550014950120950110f4412530412903011153c15510414410811020412420410020410150800021005430811030810150c00020c00050c02c50810c50810c21410852012452010870c144e30108e30114e30144d38108d38114d38101424055444111444125150150d24130d2410c610154f50110f50138c3c101030000b5400115400154000153c00151400153800155000155800150400153000152000155c00061000125c300648000b18000b20000b5400155c00151000155800153400152000150c000b1400052800082c30052000050c000f10000b0800130400154000153c00151400150400023800022400023400022000020000021400060c001124001104001030000230000f30000e30000d30000204001304301344001540000b0800110800156000196000021c00113c00155c000b18000b14000214001110001510000f10000610001138000238000f38000538001028000528001150000f50000450001324001124000224000524001558000458001134001534000234000534000e30200e34001434000934001304001104000204000904000648000448001130001030000230000f30000530000430000e30000930000d30000b20000220000520000a2000092000070c00060c00050c00040c0002000001000 1 22 27 (.L 16 0x11080011300084441304441011100002100009300449101089101444241304241004240000044016000001581016040 2 17) (.X 19 0x8554124554141514108d54114d54124d541015140015240015340142541242541342541015080015240081541241541015040556041016040 10 5 16 (.L 39 0xb5402c254100b0802ce08154e08100b3800023802d538109538101538008854138854101520000e2002c80815422013822010022002cc08154c08120c08120954100920054c24120c24100230000930038c54109530125530100b30001530000c2002c530154530120530100530030a141005280 21 11) (.L 7 0x530031014101014000530040a14130a141005280 12 5))), by decide +kernel⟩

private theorem c1m4_1m34_0_3_3 : Ce 9 1 2 7 105550500103986 Gc1m4_1m34_0 3 5 :=
  ⟨10, 0x6831173887310722872168294829583148317320, 0, 0x2c200b040, 0x0, (.L 17 0x400030410030000020c10030800030400090830090430091c0000200007180005180003080000080005100003040000040 1 0), by decide +kernel⟩

private theorem c1m4_1m34_0_3_1 : Ce 10 33 2 8 123142954588210 Gc1m4_1m34_0 3 5 :=
  ⟨10, 0x4929183879319831082298217929593149318320, 0, 0x2c200b040, 0x0, (.L 15 0x400090410002400022410000800090800000400090400002000070830070430061c00061400041400040c0 1 0), by decide +kernel⟩

private theorem c1m4_1m34_0_3_2 : Ce 10 17 2 8 123142954588210 Gc1m4_1m34_0 3 6 :=
  ⟨14, 0x48386838183849317931983108227929982193211929693159318320, 1, 0x2c200b0402c230b28d, 0x6400, (.L 27 0x34000a34100d28000000530008128100134428100204100108000034000d1000000400002800042800012800003000002c00090430092830090830092000072000071400061400040c0000080001080 13 0), by decide +kernel⟩

private theorem c1m4_1m34_0_3_0 : Ce 11 81 2 9 140735409072434 Gc1m4_1m34_0 3 6 :=
  ⟨14, 0x1a2969384a318a31a93109228a29a9211a31493819386a315a319320, 1, 0x2c200b0402c230b2c4, 0x6400, (.L 26 0x10000b10100b1000000053000811052c12c100100204100b04000204000b14000d14000b00000200000100000030000a2c300a08300a04300a2400082400081800071800051000001000000c0 4 0), by decide +kernel⟩

private theorem c1m4_1m34_0_4_3 : Ce 9 1 2 7 105550500103986 Gc1m4_1m34_0 4 5 :=
  ⟨30, 0x183183210830183087211738473548314829083183206829582973208731583168310735687158714824072367204721682458248720572007224720, 0, 0x1080040, 0x0, (.X 199 0x4020104f20100f2010502013d02010102002014010002002010014901c110f2812ce4410083c02013c11c13c104d38140d38100d3811c14810120400124000121c004f48140f4811cf4810123c04993c11c20414410813c10810400813c008104f34140f34100f3410003c03c900100124100f24000120000124000f1002040412440413c110100a10000110004210104010100f2400502413d024100a1400021412821411032010421c11021c100b0c01831c12c70c10071410871413ce5411953815563810012002190415590413c16413d00010524410594810070c00050c00040c00002000083c00081c00082c00083800081400081000080c000850001d50301d70001670001654001638001538000b38001134000e3400123c000f38000d58300d38300f34000814000b1400014000013c00102000082c00083800021400021c00071400000800001c00001000010800011c00013800013400016400192000083c00102400081800085000080c00070c00060c00124400014000010000000820001c20100000016c000108000008001670001d70001264000164001020001654001954001a6c301a4c00123c00013c00103c00003c00023c00193c00153c00011c00101c00001c00021c000f1c00112c00072c001060001218001718001118000818001518001638000138001138001038001538000f38000b38000228000f28000b28000850001024000024001324001234000134001134001034000f34000e34000830000014000214000714000b14000010000210000710000a1000091000051000080c00070c00060c00050c00040c0 14 1 1 (.L 3 0x8380201381001380 14 8) (.X 71 0x81c00081801cb20118b20100b1801832c10082c000b0c02052c10c52c120b1410082c00072c000b38000b14000a2c200f28000b1403c52812ca14100a14014428100a10028f10100210000f10010f0811423c11023c13c01410023c00001400853c100f14100f1400071001473c110f1c100f1c048d1c13cd1c12c74410111c01c244100734044d0811c234148118100118019504104f5411953c10015400153c00505413d054101054054e40101038040038100234000038044e08134e08100238100238054e041401381001381081381001380 6 7 20 (.L 21 0xf1803d218101218048d18100634035118101118044e18100638044b18138b18100b1802c818100818000f1800063404871812071813c7181347181007180 6 15) (.L 13 0x6140142181002180084181006100101181001180006140047181087181147181107181007180 5 6))), by decide +kernel⟩

private theorem c1m4_1m34_0_4_1 : Ce 10 33 2 8 123142954588210 Gc1m4_1m34_0 4 5 :=
  ⟨23, 0x9301930082309311838192919319320492498307838792948389821593198319321793183204931582008224820, 1, 0x10800402c530b0ca, 0x7400, (.X 97 0x475011c05010405010140002010015010010070c12870c11050c11c02810402810075005011c10011c12070410c70412891c101404050204104008101404050b0410042c00142c00012c00042c05072c10472c11072c11071411c12411c40012860c10492c10075000140000140800144c00104c30064000080c00060c00050c00072c00070c00010800011000043000042800010c000a2400081c00075000070000111800052030050c30071400080400070400000400143400015800000800010800155830153c00144c000710000008200010000510000110001210001140000640000f38000d3000043000072c00052c000728000028000628000128000428000c28000724000124000b24000a2400080c00070c00060c00050c00010c00040c0 1 8 10 (.X 15 0x40c01000c12800c10000c00c80010080000022010010c11010c12810c10080800012010812010c8041008040 10 0 10 (.L 15 0x42c010c2c10042c02c510100510000430000c2c010c1411053012c530100530000000400a0c00c0281000280 11 4) (.L 12 0xc2c02c530100530000000400c2c02c430100a0c030a1010c4281004280100281000280 11 12)) (.L 4 0x8500501201008500008040 20 8)), by decide +kernel⟩

private theorem c1m4_1m34_0_4_2 : Ce 10 17 2 8 123142954588210 Gc1m4_1m34_0 4 6 :=
  ⟨27, 0x83598204931693109304924082309319320193079299821932119291931783859315838983179317820482018388320682008225820, 1, 0x10800402c72cb289, 0x7500, (.X 111 0x485010085010142002015010405012005010140005010012802416002410072811472810c72810176011576015c01411c01410140405020410400810085c124e6010081c10c81c10100c00c140101404000140050f04140f0410014005c80414080410012010175000140000142800142000140800144c000c4c300e3000144c001728001760000a60000e60000a1c00170400010800010c00175000142800142000143c00146400012000084000075c30072830076030081c00015800115830124400010800010c001a50001704000100000664001464001728000b24000024000938001760000a60000e60001720000120000020000158000840001254000a1c00081c00101c00144c000e3400001400091400124400013c00103c000e30000d30000108000008000b0c00010c00000c000a0c00090c00080c00070c00051820050020050820050c00040c0 10 0 10 (.L 14 0x10800970410170400545c10175000170805005c10805c15ca5010170000142805ca001500281000280 2 1) (.X 10 0x24060114060100060000a14000a0c060a0012402811402810c0281000280 5 9 10 (.L 12 0x100c00cb40100b4004072c100b1c000000400a2402832412c90c10090c00c5241009140 3 16) (.L 15 0x100c00cb40100b40000b0c04072c10c72c10cb1c100b1c000000400a240298241009600285241605241009140 3 16))), by decide +kernel⟩

private theorem c1m4_1m34_0_4_0 : Ce 11 81 2 9 140735409072434 Gc1m4_1m34_0 4 6 :=
  ⟨26, 0xa301a304a24a320a9218a29a92009350a3109238920492019388938a9316a318a3193204a311a3149381a29a321692009225920, 1, 0x10800402c930b1c5, 0x8400, (.X 116 0x4b4011c13811c11410404012c04010004001c100140100138b28100b2811c120120928104e14100b4001cb04128b0413812c10012c14012c100e0400403812ce0010014004020411431c101420020b50100b5002d55010014002c154141504104008120b2410483812c838100b40000040000240000a4000114000064430060c00070c000728000a2400072c000b50000b2800091c300928300b24001140000a40000704000e0400010800012800012c000b40001540001340000c20000120000520000020001504000704000e0400190400152c00072c000e2c00012c001864301858001758001550000b50000e14000c14000114000e00000100000b00000500000108000008000728000128000b28000b24001424000a2400133c001340001240001140000610000720000e00200e08200e3c200e20000d20000c20000120000b20000520000020000a2000092000070c00060c00050c00040c0 10 2 20 (.L 5 0xa400401281001280042281002280 16 10) (.X 17 0x1401c10073801ca3811ca20100700000e28000a2001ca001380281200281381281201281001280000280042281002281002280 5 14 10 (.L 12 0x1420020c50100c50000c20050930120930120c24100c2400000040071401ce14100e140 8 20) (.L 12 0x1420020c50100c50050930100c2400000040071401c814130520100520020e14100e140 8 20))), by decide +kernel⟩

private theorem c1m4_1m34_0_f1 : Ce 9 17 2 7 105550500103986 Gc1m4_1m34_0 5 0 :=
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

def Gc1m4_12m4_1 : List ℕ := [129767388074512, 92405466518032, 129803055321857, 92405466518032, 134375886848529, 134374529028864, 92418351383312, 134185566130961, 134152548589824, 134186891476994]

private theorem c1m4_12m4_1_0_3 : Ce 9 1 2 6 281442027337266 Gc1m4_12m4_1 0 5 :=
  ⟨10, 0x4729573057245729763186355731563847314638, 0, 0x2c308b040, 0x0, (.L 37 0x61401481810081800081401832011432010032002070c10031c01c00c10030000c90010090000012412020c11c20c10030800c00811c20010032410030002410c10010c10090c00090400030400081c0008080007080003180001000007000002000003043003140006140005100 5 6), by decide +kernel⟩

private theorem c1m4_12m4_1_0_1 : Ce 10 33 2 7 281446590744370 Gc1m4_12m4_1 0 5 :=
  ⟨11, 0x48295824673868315735973587315831573848314738, 0, 0x2c308b040, 0x0, (.X 39 0x1832010091002022411022410032000021002020c12430811830811030810090c00030802400c10800c11830010030000010c100a0c100a0000c128100128100a0c000318000a0400030400092000090000010000080000090800080800000800070c3007043007100003100006100005100002100 6 3 25 (.L 13 0x6000009181009180006000242181002181006080244181084181006100003181103181003180 0 6) (.L 14 0x6080089181009180240181006000006080248181008181088181006200203181083181006000003180 2 6)), by decide +kernel⟩

private theorem c1m4_12m4_1_0_2 : Ce 10 17 2 7 281446590744370 Gc1m4_12m4_1 0 6 :=
  ⟨10, 0x5829682997358731682468306831673858315738, 0, 0x2c308b040, 0x0, (.L 35 0x61001881010081000061002031011831010031001050c10031401400c10c41410030000c90010090002410010c21010030800c00811420010030000010c1003240003200003040009040002140003043003180008180007180002000001000005000002100005100 4 6), by decide +kernel⟩

private theorem c1m4_12m4_1_0_0 : Ce 11 81 2 8 281451154151474 Gc1m4_12m4_1 0 6 :=
  ⟨11, 0x592968357931a8359831783869246931683859315838, 0, 0x2c308b040, 0x0, (.X 41 0x41801821011431010831010021800831810040c01000c124300100300000a0c100328114324108324100a0000012810050c01021410c21410030800c00810030000010c10051000090c00010c00012800032800050800040800091800031800080430080c3008180007180002180005000004000001000002000 3 9 28 (.L 14 0x40001090010042401022410090800090001052410852410052410052401432410832410090000090c0 0 4) (.L 13 0x90000042410042400090001022410022410090801062410862410091801832410032410090c0 0 9)), by decide +kernel⟩

private theorem c1m4_12m4_1_1_3 : Ce 9 16 2 6 281442027337266 Gc1m4_12m4_1 1 1 :=
  ⟨20, 0x17304724762157295731863576314731732087240730862173211731062207241729163807290638, 0, 0x543095040, 0x0, (.L 67 0xb1802d31811834c100b1801812c100b0402c20410130c00020401814c10c14c10930410130400020404c904108904100904004a2410092802402810002802810014c11811830410404c10802410402412450010c24c125308100604000718000014000928001300000c1c00091400081400094c00084400132430132c000908001308000b08000900001300000200000b48001140000f30300f34000e34000c1c000718000b04000004000a0400060400091400081400001400020c00070c00060c00010c0005100 6 11), by decide +kernel⟩

private theorem c1m4_12m4_1_1_1 : Ce 10 34 3 7 281446608570179 Gc1m4_12m4_1 1 1 :=
  ⟨19, 0x834084007321834184058342840174527318430173198349731683987311839174808390748, 0, 0x603098040, 0x0, (.X 73 0x2c82813c828128804100a20000828200120000920004e2013ce20124e20100e28000e20028338120338100b24024e2c13832c10ce2c100b38000e0c000e2002c13810c13812013813ce04100e0403910410110400474410111c04411c10403810c238104044101044101000001138000e0000114000111c001000000c44300c38300930001138000b0c001140001048000b04000304001018000b28000328000128000e3c001100000e00001000000100000e24000f24000e08000308000934000930000b20000320000120000a2000092000011c0006100005100 15 14 12 (.L 13 0xb3c02c13c100b3c00013c02c83c10483c100f2002c93c12093c100f24004e3c124e3c100e3c0 15 11) (.L 14 0xf20020b3c100b3c02c13c10013c000f2002ca3c104a3c120a3c100a3c028e3c120e3c10013c000e3c0 8 15)), by decide +kernel⟩

private theorem c1m4_12m4_1_1_2 : Ce 10 33 3 7 281446608570179 Gc1m4_12m4_1 1 2 :=
  ⟨20, 0x97456839873197310834073208402840583484305841874168412841843198342839274818391748, 0, 0x603098040, 0x0, (.X 55 0x28404130010100638018138100010000e0401010013800410c230118030104030100600000118110118118304130d38100604000610000614000524000c38000d3800003800072430081c001038000c08000c3400084c001044001244000c00000200001038000d38000f38000038000c34300c28000228000b28000614000604000004000a04000610000a1000011000052400081c00020c00060c00050c00010c00040c0 0 12 25 (.L 18 0x628028c18118330100628018128100a04028204100c0c00020400c130108c04100c18000c04018e30104e30100c38038030100c000 10 6) (.L 22 0x628028c18118330100628018128100a04028204100204008c04100c18000c04000c0c01843010443010c430100c10008030118030104030110030100c0c000c000 10 6)), by decide +kernel⟩

private theorem c1m4_12m4_1_1_0 : Ce 11 69 4 8 281451189803092 Gc1m4_12m4_1 1 2 :=
  ⟨25, 0xa85539512951394998517951a841a949084269511950095039506944a9449541984179492950954029442949285819491858, 0, 0x6c309b040, 0x0, (.X 83 0x40d28114a0c100a3401802813402814002810002802810010014000404010c61010461015801810401815835411835410c218110954101034118d40100e3410160000015811072411081c101604001758301724000954000a3400093c000040000640000d4000133c30144c00081000093c00124000061400051000172400160c00003800030800122000146000032800091c00081c001754001654000954000354000018000218000034000e34000634001604000004000304000a0400150400144c000040001240001140000d4000093c000314000c38300c18300c34300c14000b14000a140006140009100008100007100006100005100 6 3 12 (.L 10 0x140040604100640004a18140a18100a180006040283181043181003180 16 1) (.X 13 0x1065410161401465810031400161800151800060401460c11060c1583181543181043181003180 4 6 15 (.L 13 0x161005811010161000011005831010431010031005851010c5101005100046101146101006100 4 22) (.L 14 0x31000d61010161005811010031000011005951010d51010551010151000c6101546101001100006100 4 3))), by decide +kernel⟩

private theorem c1m4_12m4_1_2_3 : Ce 9 1 2 6 281442027337266 Gc1m4_12m4_1 2 5 :=
  ⟨18, 0x863557244724163856207620463546205320872476314731573176214760572963204729, 0, 0x601098040, 0x0, (.X 141 0xa20000a3c03c72810072802901c134508100740040d1c100d1c00074003491c14091c10472413c724100d2400092000072401c02410072400092000090002c624120624100624100624024218100218008118100d1400811413411410060400050400070001800411400411c10010032400c02410490010090000022410022403410812810812410810020400010000840410040412400810090000401412450010401811c60010073c01c13c12413c100110004210124a4012c508108a3411ca34128d40124d4013470810851810451812451810061410812811c12810051c10471412cc34100600000b14000614000500000718000518300714000d24000d3000022c000c2c00021c000d1c000b1c00111c000d40000218000b18000718000d28000728001028000214000b14000714000614000204000d04000704000604000a34200a04000504000210000110000b0c00100c000224000d24000b24000724001024000624000a24000524000124000a3c00013c00033c00093c000138000d20000c20000b20000620000a200009200002000007000006000005000001000004000003000 9 11 9 (.L 18 0x100c040a0c100a0c028f0c10033c03c10c10100c00010c04090c12890c10490c13c90c140d24100d24000324034b2410cb24100b240 3 16) (.L 18 0xb2802822c100b2800872c12872c108b1c100b1c008d2c11cd2c128d2c100d2c03482c12882c10022c000b2000892c12092c100b240 10 11)), by decide +kernel⟩

private theorem c1m4_12m4_1_2_1 : Ce 10 33 2 7 281446590744370 Gc1m4_12m4_1 2 5 :=
  ⟨14, 0x18298321682947386738173887214831683197358731582973204829, 1, 0x6c109b0402c524b18a, 0x6400, (.X 39 0x604018004104518100004000b0400070412c70410070400421c10422c128c18124c18104018104314100c18000704000d30000a30000930000018000518000c1800022c00052c00021c00001c000b1c000204000a0400000400090400050400080400060400070400051830050c00010c00040c0 11 9 26 (.L 5 0x918018124100904004b2410092c0 6 9) (.L 6 0xa04004628100a18000000514b2410092c0 1 10)), by decide +kernel⟩

private theorem c1m4_12m4_1_2_2 : Ce 10 17 2 7 281446590744370 Gc1m4_12m4_1 2 6 :=
  ⟨13, 0x8721683147386738182948311831173887319735682973205829, 1, 0x6c109b0402cb24b1ca, 0x6400, (.X 36 0x2861c12461c10022c01cb0410812c10012c00402c100004000204000c04108c04100c0400423010442c100718000030000c08000004000a04000c0400090400020400011c00011000002c00022c00012c00072c000b1c30042c000a1800091800081800071800011400040c0 2 9 26 (.L 5 0x91c01c1241009040042241009080 7 9) (.L 7 0xa04004728100a1c00000050092c02c2241009080 1 10)), by decide +kernel⟩

private theorem c1m4_12m4_1_2_0 : Ce 11 81 2 8 281451154151474 Gc1m4_12m4_1 2 6 :=
  ⟨14, 0x48381929793149317929982118389831a83593217838692983205929, 1, 0x78109e0402cb0cb28d, 0x7400, (.X 36 0x12802800410462810000400012400080412480410012000422013442810c42810422410042800010c000434000004000d04000108000b24000224000430000b28300b1800011800002800042800012800062800002000012000022000092000011c00061400040c00010c0 3 9 28 (.L 6 0xd04004a34100d2800000052c90c10090c0 1 13) (.L 5 0xa0c02810c10010c00490c10090c0 3 10)), by decide +kernel⟩

private theorem c1m4_12m4_1_f0 : Ce 9 1 2 6 281442027337266 Gc1m4_12m4_1 3 0 :=
  ⟨30, 0x173107248635632006380622472417307620462057241638562007307320573147318621732176317621472957298620172907318638072987240623, 2, 0x61a1d8688545495099, 0x54021001, (.X 256 0x1a1c068a1c11533c11db60101b1c01ca6c15c01413c01416ce34168e34124e34160e3411ce3411414c14130416da50161a5010481c10081c13d06016da44161a4411535c10135c14174c10170400013c05c60413c604141648114210104b20100b2012000411c00414c100161a5c12c96c15123c14523c10174805da48151a48145a4814994014186414d15015d444148f5c140f5c16c91c11401811001810801815c60013c60011493012c93012893011c93015d51813d518138d2016d830129830141830124c60124b1411cb1410452c10052c16ca38168a38124a38160a38100e00000500000d00001400001a00000400000b0000020000080000110000070000061400060800060000014000054c001304000520000804000530000654001b60001840001640001700001300000100001100000f00001344001444001400001a44001a00000d2c00042c000b24000b20000b04000b1c000d20000e60000e20000a1c000a00000d60001460001960001a60001260000a60001844000c6000150400154400184000164030163c00063c00153c00123c00183c00103c000600000400000e6c001718001714000614001754000654000e34001b34001750001b50001b3000174c00054c00154c00144c000e68001768001b68000d68001444201468001648001448001948001a48000510001d10301d2c00052c000d2c000c2c00042c000e34300e28001b28000528000c28001a28000e24001b24000524000d24000c24000b24000a24000e60001b60001c60000d60001460000c60001960001a60001260000a60000960000608000508000408000e20000520000d20000b20000920001704000604000504001504000d04001404001304001a04000b04000a04000204000804001744001b44001544001444001344001a4400124400184400174000164000134000194000124000184000173c00163c00063c00053c00153c00143c00133c00123c00013c00113c00103c000e1c00051c000d1c000c1c000b1c000a1c00091c00081c00011c0006000005000004000003000002000001000 7 27 9 (.L 89 0x240040c08100c08008430100c10030610100610010218100608009018100640000240018140108140100140018130140c04100c04031b04100240041908101908000000501b0406cb04108564100b0400582c101804004a60100a04060c28104c2812c56c10456c101b14000c28000c0406cc14118530110530128530108530104530100530031814165814149814101b2c014b30110b3016cc2c160c2c100c2c00056003182c114b60100b6002cd60100d6001486013486012c860101820020e60100e6003876011476013476012c76012076013896011496013496012c96012896012096011c960100960061b2411473012c730160c1c100c1c00181c02476c131b1c161b1c101b1c0 16 2) (.X 27 0x8540101804060c04101800001000060c00140c00100560000540060c14140c14104530100530100530031b14100c00031b00100c04031b04101b14001b04001b0001476c10476c10076c101a1c001b1c0 15 18 21 (.X 27 0x4060101a0400406816da00161a0016ca00168a00160a00101804001b00001a00000a0000406016d800169800129800101800061000101000000240100240041908101908000000500548014f4810123c0 8 26 9 (.L 56 0x1800061100101100045b00101b44044e6c100e6c101844044e60100e60100e6c000e6006c038160038100e44000e0004543810143814546c145460144d6c100e50001b50038d5016cd5016d80013405016140010140006d800151800134150100150101404051804101460050d60104d60144d60100d60101b34000d6006c034160034138d00100d50000d04000d44000d00051a34105a34145a34101a34100d68034868101a200 0 24) (.L 7 0x1a1c01ce68100e68001a1c038868100004401a200 7 26)) (.L 48 0x56000054006171414171410171400056005d21416121414121415c54810054800000040190806500810024000814010014004180410180400556010156005516010184405536010536014536016105c10574010136004d46010174000146004185c15576015176014d76010576014576010176005cf60154f60150f6014cf60104f60144f6010183c06123c10123c0 24 5))), by decide +kernel⟩

private theorem c1m4_12m4_1_3_3 : Ce 10 32 2 7 270451474466610 Gc1m4_12m4_1 3 1 :=
  ⟨16, 0x8320183008301735982448241831072208249721682987211829173808290738, 0, 0x603098040, 0x0, (.L 94 0xf2803cc28100c28030928100a24028224100224008e24100c3c03ce30138330100c0c000e2400ce30124c38124a08100c2803032812432810c128100228000a0402810812410812820410032800022800ce28108e28100c38000338000e28000e2400020403013810c138128138124138108e04100e04000204038d04108d04100d04028b04134b04100b3403402c100b0002c10013800413400410083410883410c238138f28108f28130304124304108e34100800000808000b34000834000e34000818000c0c000800000038000e34300f38000808000308000f08000e08000b28000328000f28000e28000834000034000e34000234000c24000324000c04000b04000304000004000a0400090400081c0006100005100 10 15), by decide +kernel⟩

private theorem c1m4_12m4_1_3_1 : Ce 11 66 3 8 271555567327299 Gc1m4_12m4_1 3 1 :=
  ⟨24, 0xa9391941294059347941a83198310832194009409430a9342939793919345941294194319841a8451939184809390848, 0, 0x6c309b040, 0x0, (.X 98 0x24e0c134e0c124f2c10033803800c100b3c00033400030002c33c124f0c134f0c100f0c124a2c10030000c100100f0c000f0410c13c10013c03ce04100138004c38134c0c100e3003813012c23c10c23c104f2415832c10832c10403812862c12462c104f3810403c101038125128100e30001604001038000758300718001000001048000f00000f34000934000944001244001038000f38000d38000b18000a1800081800105c00160400162c00012c000b2800160c00010c000b0c000a24000f24001048000f0800030800153c301538301534001434000f3400033400093400132030054c000a44000944001244001000000100000f00001038000f38000938000d38000038000b1c000130000330000d30000b18000a180009180008180007180005100 9 3 13 (.L 3 0x9340343241003240 13 9) (.L 12 0x32400d624101624058124100124000324058b24104b2410cb24100b2402c3241003240 9 3)), by decide +kernel⟩

private theorem c1m4_12m4_1_3_2 : Ce 11 65 3 8 271555567327299 Gc1m4_12m4_1 3 2 :=
  ⟨22, 0x794109340832294009400939a83179399831a845943059345941984129819431a93429412939284819391848, 0, 0x6c309b040, 0x0, (.X 77 0x841c14d11414801c10021000881010081001012010001c00130400080401c10014c00412000410054404c01414801414401410001401500010100000014010404811004812091010c24810001001c40410011010431014914c10134410011000004c00054400061000134800091000134400124400091800004c00133c001014000920000020001524301520000048001244300b4800001c001350000808000b08001208000708000044001344001244001004000004000804000704000f34000e34000830000b2800091000061000081000071000011000060c00050c00020c00010c00040c0 4 18 12 (.L 10 0xb0802c708100b1c00070802d21c10921c10021001c4481092101012100 2 11) (.L 11 0x54801534810134804c14810054800120401434810434810120c00c4481012100 18 5)), by decide +kernel⟩

private theorem c1m4_12m4_1_3_0 : Ce 12 133 4 9 272659660187988 Gc1m4_12m4_1 3 2 :=
  ⟨19, 0x29553a49b9418a49a9410942ba492a44ba440a503a502a500a496a44a5402a4929581a491958, 0, 0x78309e040, 0x0, (.X 59 0x34928100a2402412811060c12400414472c10472c10c72c100d0402803410403414834411c34410002800062811c628110a1810c21c10001800011811c11810401c11c934100d24100a24000d24000b1c00001c00021c000034000734001034001244001204000004000a0400110400120c00020c00110c00010c000a18000118000318001038000f38000024000724000d24000d30000b10000a1000081c3008243008100007100003100006100005100 1 7 7 (.X 16 0x2c74410074400031004431c12c70c11070c10121001074811c34814434810c74810121c00070c04811c10c11c1007040 7 11 15 (.L 14 0xb0c00d22c10122c04812c100b04000b0c04912c10512c10d12c100b4404472c10c72c100b04000b1c0 3 11) (.L 13 0x1204048b0410122c000b0404832c10432c100b0c04842c10c42c100b1000472c11072c100b1c0 1 18)) (.L 7 0x734034a1c100a1c00073402811c13411c1007040 13 7)), by decide +kernel⟩

private theorem c1m4_12m4_1_4_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 4 6 :=
  ⟨7, 0x5720472073201738682458249735, 0, 0x542012040, 0x0, (.L 12 0x60001820010020000010810021800020400020000060000010000051820041400040c0 0 6), by decide +kernel⟩

private theorem c1m4_12m4_1_4_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 4 6 :=
  ⟨7, 0x582048208320183869245924a835, 0, 0x542012040, 0x0, (.L 12 0x60000021810000800010810060000010000060800010800000800051820041400040c0 0 6), by decide +kernel⟩

private theorem c1m4_12m4_1_4_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 4 7 :=
  ⟨7, 0x682048208320183879246924a835, 0, 0x602015040, 0x0, (.L 12 0x1801820010000800010810000400000800010800001800021800051820041400040c0 6 0), by decide +kernel⟩

private theorem c1m4_12m4_1_4_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 4 7 :=
  ⟨7, 0x49209320193869207a246a24b935, 0, 0x602015040, 0x0, (.L 12 0x30000c20010020000010810030800060c2006140005100002040003000002000001000 0 3), by decide +kernel⟩

private theorem c1m4_12m4_1_5_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 5 6 :=
  ⟨3, 0x682497355824, 0, 0x541092040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_12m4_1_5_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 5 6 :=
  ⟨3, 0x6924a8355924, 0, 0x541092040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_12m4_1_5_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 5 7 :=
  ⟨3, 0x7924a8356924, 0, 0x601095040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_12m4_1_5_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 5 7 :=
  ⟨3, 0x7a24b9356a24, 0, 0x601095040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_12m4_1_6_3 : Ce 10 32 2 7 270451474466610 Gc1m4_12m4_1 6 1 :=
  ⟨8, 0x17380738183048248320182908290830, 1, 0x68201a0406021d8046, 0x1003, (.L 19 0x50801470810070800000040060400401810050801410810050400801410401410051c00020400050000060000010000050030050c00040c0 2 5), by decide +kernel⟩

private theorem c1m4_12m4_1_6_1 : Ce 11 66 3 8 271555567327299 Gc1m4_12m4_1 6 1 :=
  ⟨10, 0x848184819402940083294305934193909390940, 1, 0x74201d0406c221b049, 0x1003, (.L 21 0x22000000040022000872010021c01c10810011c00801c10401c10090400402410090000020400000400001c00081c00060030061c30061000001400040c0 8 2), by decide +kernel⟩

private theorem c1m4_12m4_1_6_2 : Ce 11 65 3 8 271555567327299 Gc1m4_12m4_1 6 2 :=
  ⟨9, 0x294028489430593408480939293919390940, 1, 0x74201d0406c21db0c4, 0x2003, (.L 21 0x70800000040070800881c10c11010040401000410080802010810080400802010402010080000080030081800081c0006140000100003040000040002040 2 7), by decide +kernel⟩

private theorem c1m4_12m4_1_6_0 : Ce 12 133 4 9 272659660187988 Gc1m4_12m4_1 6 2 :=
  ⟨16, 0x3a506a4409583958b9418a49a9413a49a540ba440a4909420a442a491a490a50, 1, 0x80202004078831e14d, 0x3003, (.L 39 0x71001c81010072000042001cc20110c20100c2000000041c52011c61411c01010053401403410011410043000001c000730000010000710000430000f00300f1c000e1c00051c00001c000010000b10000034000730000430000b24000a2400052000072000051800071800050400000400040c0 4 7), by decide +kernel⟩

private theorem c1m4_12m4_1_7_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 7 6 :=
  ⟨28, 0x5829673808241829872168291830173868306824832008308720473557355824672048244720873197217320572007229735683198245831, 0, 0x601098040, 0x0, (.X 199 0x14b38114138100e2c038d2c114b3410013803800410400c10c60410011800000c01830410010c10010c00580c10180c00c76010181c06011c134b1812062c100b34001a3401803412c034114034168034100f30160f3012061410c61410124c16031c10011c00571c16171c168e34118800150a4810080c16080c100f48100b14101428051128100e68000b68138b68134b6815c80411c80411880410c80416165c100b24100048000b48118b48114b4816022015080816025810065801885815085814d21411854816123010002c000f2c138f2c134f2c12c65012865012041c10c41c10180802020415c20411c20410c20416010810013c16013c104008101848000b48000b14000548000c24000b2400052400181c000f04000f60000f30000f2c000f4800003800026c00066800062800092c20091420062400081000040c000710000440000f04000100000f60000160000060000120000020001820000108000008001808000200300808000f30001830000c4c00015c00185c00085c00025c00081c00021c00171c00006c00026c000f38000138000038000118000018000818000f2c00082c00062c000114001814000814000c14000614000b14000850000250000650000b50000f48001848000c48001348000648000b48000548001368000668000b68001910000810000710001858000858000258001758001540301544001344000644001444001244001328000628001228001128000440000f34000034000834000e34000634000124000c24000624000b24000524000a2400000c00080c00020c00070c00060c00050c00040c0 5 24 14 (.X 71 0x964c15944c124a4c10135005114c10135800134400132805064c15864c14464c12864c14d24414d25010131804da18150848100668068d18100c3800133803053814c538100e14000634038d1411853410053404852013481414d218120648150648144648100814000648001448015220118848150848118834100848000834048b20134b20148b5010082c000b5002022c15022c10002403050014c50012450010022c00001402c5081002141000300002301001241002300098301245041001141001140002140305601058141098141018140 19 0 16 (.L 7 0x26c00936c10024c00136c00804c16c04c10004c0 27 2) (.L 14 0x1324024c4c100c4c03054c130e4c114e4c10133800131400132403004c13804c11404c12404c10004c0 9 19)) (.L 13 0x21400811410011400431410021400050c00801410c01410001400181410981410d8141018140 5 2)), by decide +kernel⟩

private theorem c1m4_12m4_1_7_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 7 6 :=
  ⟨24, 0x9240930193093204924a82119297929982193217838a8355820482008221838983179314838493183206931a9245931, 1, 0x6c109b0402c634b105, 0x7400, (.X 123 0x4030100c0000013013030410010c11010c10013000010c03090410c90410012400512410112402524412c10010124404814412811010c70014824412424410c21013032c10073010011000401010120400110804820413020412420410c20414410814870813070812470810c70810100c00c74010c718114e10144f48108f4811cf4811c94810400813ce44101138000108000200000210000010000e10000c2400090800090c00091c00021c00001c000608300600300610300718000740000e3c000e1000050c001244001104000b04000b30000128001224001624000c24001724001558301550001208001108000108000c08000908000100000c0000020000144c00121c000c1c00091c00021c00001c00113800071800074000064000123c00113c00023c00073c000e3c00103c000d14000a14000e14000110000210000010000e10000d0c000b0c00010c000c0c000a2c200a0c00090c00020c00080c00000c00070c00060c00050c00040c0 3 4 11 (.X 4 0x14a10100a1002831010040c0 5 10 10 (.L 12 0x100c00cd40100d40000d0c04063410c63410cd18100d18000000400510010a14100a140 3 16) (.L 12 0x640040d18100d18000000400d4004033410051001031413450c10050c00ca14100a140 16 6)) (.L 13 0x108008b04100b04004c2c100b30000b0803002c10802c100b0002c30010000c00040c10040c0 2 1)), by decide +kernel⟩

private theorem c1m4_12m4_1_7_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 7 7 :=
  ⟨23, 0x49249320193019296820482098217929a8210924a8350930983118384838082278388320932149317931a9246931, 1, 0x6c109b0402c218b0c8, 0x7400, (.X 112 0xc114114c00104030100030000504000130114c04100c04030e0410533814810c14410c148100100e4c03814c10010c01400c10400c114a00131148114a04100a30104a3012040c100e0404d038105038104a4011891c100f14014a3c11ca3c11ca0810422810400811852413054414044c130738100e4c000a1c001244000e1c00091c00021c000c1c000b1c00142c30155000114820111400081400051800131000000c00040c000e1c001654001550000e4000104c00124400103c001220001120000014001214000914001114000814000008000f08000e30000030001230001130000530001010001310000810000004001004001304001204001104000804000504000204000028001028000f2800052800020030020c300228000c28000128000e1c000d1c00091c00021c000c1c000b1c000a1c00091800081800051800071800000c00050c00040c00010c0 1 18 20 (.L 3 0x12300301481012040 12 18) (.X 18 0x4520c12120c10c01410001400120c01520010c04810004800024810c12010c14410120800014810814810c1481452041212041012040 8 17 10 (.L 11 0x71801cf18100f1800071803c21811c21810021800000040080c00d1201011200 6 7) (.L 12 0xf1803c218100218000000400f1803c51810080c00c5201188141008140151201011200 6 15))), by decide +kernel⟩

private theorem c1m4_12m4_1_7_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 7 7 :=
  ⟨24, 0x8a290a301a300a24a3204a2419384a3149204938b92193206920a9318a3109228938b935a921a3211a297a31ba246a31, 1, 0x78109e0402c91cb40e, 0x8400, (.X 123 0x40130104018100c04000018030604100118100118018d0410433413c14012c14012c100130a04101004030040104040130900100d0c03410c130a24100d0403420412820411820410863413844012c81811c81812d12011d12010853410c53411883410173003065c101718000a1815ca18124a18108a1812cc4411cc4410400811440c11855c100b20001120000818000d20000d0c00040c000534000518000f2c000c1c000c38001010000008000204000818001714000534000f2c200f30000030000f2c000c2c000c44000b44000028001728000c28000040000c40000024001724000c24000900300940300908300a24000d20000b2000112000085800155830154c000510001010000850001348000c1c00111c00081c000008000508000d08000a08000f04000004000c04000b04000a04001004000204000f38000c38000b38000438000738000018000518000d18000c18000b18000a1800091800081800071800021800050c00040c00010c0 11 0 19 (.X 7 0xc4003cb40130b40138b40100b4004002c10002c0 14 15 10 (.L 11 0x71801971c10171c00071805c91c11891c10091c000000401038040f38100f380 6 7) (.L 12 0x171c05c91c10091c00000040171c05cc1c10103801ce30140c38100c38030f38100f380 7 23)) (.L 9 0x204008b04100b0400462c100b08000b1800802c11802c10002c0 1 2)), by decide +kernel⟩

private theorem c1m4_12m4_1_8_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 8 6 :=
  ⟨12, 0x673818294831683197358731832147381738682958297320, 1, 0x2420090402c82cb244, 0x6400, (.X 26 0x10524100008000220024800108800108020100020000120100620100b0000002400000800002000092000022000091400000400080400052800001800082430081800071800001000051000000c0 8 11 17 (.L 5 0x10000910100910000000500b200 4 0) (.L 12 0x10000910100910000000500b2002022c100b0800802c100b0000082c10882c100b200 4 0)), by decide +kernel⟩

private theorem c1m4_12m4_1_8_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 8 6 :=
  ⟨12, 0x19291931a835483898314931793118387838692959298320, 1, 0x2420090402c50cb188, 0x7400, (.X 25 0x1810010070410060000070401810011c004120a18100a1800000c000a20000a2c00051830051c000a1800072400080000070000060000070400060400000400050800000800001000000c0 3 0 34 (.L 8 0x80000062010081800000051420c10020c00800c10000c0 0 8) (.L 3 0x10c00400c10000c0 3 1)), by decide +kernel⟩

private theorem c1m4_12m4_1_8_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 8 7 :=
  ⟨12, 0xa83578387931183898314931483893211929792969298320, 1, 0x2420090402c928b185, 0x7400, (.X 29 0x90800020000802411890010890010090000012410072411441810041800091800050000012400091830091c000b1c000918000418000908000414000100000a0000090000080000070000060000020000050000040c0 5 6 13 (.L 9 0x200000a08100a08000a00008928100928100a240000004006140 0 2) (.L 3 0x5000006141006140 0 5)), by decide +kernel⟩

private theorem c1m4_12m4_1_8_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 8 7 :=
  ⟨12, 0x893849384a318a31b935a9311938a3211a297a296a299320, 1, 0x2420090402c82cb24a, 0x8400, (.X 23 0x24100100604100118000900018004124100128424100424000904000808000428000b00000900000100000200000a0000082430081800011800071800001800001400040c0 0 11 6 (.L 8 0xa0000092810092800000052022c100b0800802c100b000 0 10) (.L 3 0xb0400402c100b000 1 11)), by decide +kernel⟩

private theorem c1m4_12m4_1_9_3 : Ce 10 1 2 7 270451474466610 Gc1m4_12m4_1 9 6 :=
  ⟨24, 0x472097388731683108244831972197356829732017381831083118298321682487209720072387219824672057200722, 0, 0x602018040, 0x0, (.X 91 0x15000140000425010025010025005150810025400885410c91015000410155014004411404410c04415400810085400050000000c05402011480010c80012031411050c10010810ca2410110000150000100000140000080000012010080000422010022010050c00081400011400055000051000052c000c2c30093000090c000614000a2400094800091000080c000718000204000804001448301550000200000a2400022000021c00170820170420173800025400114000154000020400080400071800155000055800110000020000150000100000010000140000004c000948000910001110001010000f10000e34000a3000093000052c000a0c00090c00080c00070c00060c00050c00040c0 5 17 2 (.L 9 0x40c01100c10100c00040c04110c11110c10110c00c5441011140 3 4) (.L 9 0x5500501141001140005500040141500141005000011141011140 20 5)), by decide +kernel⟩

private theorem c1m4_12m4_1_9_1 : Ce 11 65 2 8 270456037873714 Gc1m4_12m4_1 9 6 :=
  ⟨32, 0x835492418380931093079310823092993211929193198217929a8218320a835493198316931483848207838932019307820a924a82098200924682058200822, 1, 0x6c201b0402da28b3cc, 0x7400, (.X 176 0x4d818104d3c144d3c130d3c12cd3c100b30134b3014d66414d660100648048518131d0010194804856414871412ce6814801c104e34144e3412ce3413153c168e00134e0011c200164200128200134e4010503812d03814d12c13912c100108140108155340101344001340000e4c144e4c140e4c12ce4c14144c14d44814d75810404010804012c04014804013117414d91810002c00012c10016400136400190800195800195400193400191400001c00000800002c00074800051000004400007400006800004000003800003400004800071400071000010800000800070800022800012c000b2800006c000164001440001448001918001908001914001938001130000b04200b1c200b0820112c00086c300920001970000f54000f34000e3400175800157030175400144c00174c00010000001c000144000044001f6400136000007400117400097800136800006800144000014000004000131800191800181800173c00113c000130000030001130001d3000197000006c000108000008000708001008000714000614000138001338000038001138001938001a3c301a34301a3800103800012c00002c00112c00102c000c2c000e2c001758001358001958001858001754001354000f54000c54001654001448001348000048000748001048000034001134001034000f34000e34000028000c28000228000b2800092000071000061000051000000c0 18 25 34 (.L 19 0x101804131811994c10136400105404d06414d94015594010101804121810131801924c10194000134800064804126414d9481199481019480 6 16) (.X 17 0x4e64100e64140e641001641401641381641001640019400019380040641400641380641000640019400012641412641019480 13 1 18 (.L 14 0x234008034135008101008008d401000340010340019341419341019340002340641341081341001340 13 2) (.X 11 0x3013c100f2c03cd2c13cd4410013c001134000b3403cd0414413412c1341001340 11 12 10 (.L 19 0x2802930010130004da00100068001328000028000a6814da28101a28101a28000000428c00100f3000113013d130101130044b30100c2c0 10 0) (.L 17 0xb2802d32810132c00130004da00100068001328000b28000a6814da28101a2812da28101a28000000400f3003cb30100c2c0 10 11)))), by decide +kernel⟩

private theorem c1m4_12m4_1_9_2 : Ce 11 33 2 8 270456037873714 Gc1m4_12m4_1 9 7 :=
  ⟨21, 0x792948204931a838082393217924a924a82098209821a821a83598311929793183201838782068200822, 0, 0x6c201b040, 0x0, (.X 109 0x11400001400421410021410021401470810021c008e1c100140001000004e40100e40128634114004128640114640118a24100d24024c34124b3010071411c00811820010010810103804043810043800073801003811c03812890012c024120024100400000200000700000024000020000014000038010138100138128f18124f1810003800423811023810023810022c100a40000440001018001014001030000f18000024000c2c000f48000a00000a24000a2000013800010800020000023800022c000548300714001428000d28000f2800011000130420130820044c000440000108000408000f4800021c000d18000f18000a18001018000218000100000400000200000700001044000d30001030000f24000a24000024000138000438000238000d2c00022c000c2c000a2000072000002000092000071400061400001400040c0 0 16 9 (.L 7 0x10140141401001400010140040401140401010000 5 16) (.L 16 0xa20028d20100d28000d20028934120934100d24034624100624024018118a00100a000006000290001190001010000 8 10)), by decide +kernel⟩

private theorem c1m4_12m4_1_9_0 : Ce 12 161 2 9 270460601280818 Gc1m4_12m4_1 9 7 :=
  ⟨32, 0xba291a300a31b9384a31b9358938b92149381938492093207a311a3109237a24b9208920ba24a9200a30a3204a24a921a931a3218a311a298a29792069200922, 1, 0x78201e0402c564b6d7, 0x8400, (.X 209 0x5540c11405412043415d36c15536c16c00416c050101834061034101514014a54154028100a1400002806004012900010100000014010474c15c74c15474c15054c10106006024015c66c10140c05070c15870c15470c10155c11d55c128b0010100006420014020014420011020010010816010812113410401c15c01c15401c16da0014da0010da0010005401d504161504100154101a0c06880c108060168060140c3412061016061010c61011886016c76814c76810c76810071415071412871410145411d454129454161454159454100844000744000144000244000d4400114c001110000f44001d44000f30000d30001274300648000610001460000160000260001854001810001004001908000108000e3000195400015400066c001b4c00131400001c00002c00005000000800006c00006800004c00005400001400006000150420150820153820145400074400074c00056c30054c30071400070c00060c00002c00190000001c00007c000818000050000750000648001028000028000728001428001e2c300a7800100400000400070400140400190800100800000800010800086000006000066000146000016000026000195c00005c00075c00065c00145c00015c00006c00076c00066c00146c000758001458000868000068000768001868001b68001034000834000f34000f44001d44001c44000d4400004c00074c00144c001b4c001a4c001954000054000754001454000a54000154001854001754001654000014000714001414000a14001314000810000710000610001210000210000d10001110001030000f30000e30000d3000002c000a2c000a2400080c00070c00060c00050c00040c0 4 24 2 (.L 16 0x1a34034868101a0c02046810c468121a1010da10100834001a34021834169834101834001a100344601698101018100 13 26) (.X 16 0x74410474410014411c14410074400014401c04410404414441c10004400071004440011c0101000100018101018100 19 1 9 (.L 9 0x24c00804c10004c00114c10024c00114c00814c14414c10014c0 19 2) (.X 11 0x5c16c16d350101b5406d35410016c00144c00135406d30415014c15414c10014c0 21 23 10 (.L 24 0x150c05590c10000c00c50010195400190c00001405456410c56410191415591410191400000046570010d65410176c00145c16d45c10145c05155c16575410165400150c0017540 3 21) (.L 12 0x150c05590c10195400190c05456410c56415591410191400000040176c06d55c1017540 3 21)))), by decide +kernel⟩

private theorem c1m4_12m4_1_f1 : Ce 10 33 2 7 270451474466610 Gc1m4_12m4_1 10 0 :=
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

def Gc1m4_1m34_1m4 : List ℕ := [92405466518032, 129767388074512, 167155077272081, 92568676221697, 129771683041808, 129754502078720, 167155077218306, 167356924007168, 167355582829073, 129755257164288, 167170881475089, 167136823661073, 167185897148673, 167335465853184, 200345226695424, 167359627252224, 167352629056256]

private theorem c1m4_1m34_1m4_0_3 : Ce 10 272 2 6 281029710476850 Gc1m4_1m34_1m4 0 1 :=
  ⟨21, 0x872473211731473157318635763117304724732007240730062296218621572976211729163807290638, 0, 0x543095040, 0x0, (.L 69 0x122c02cd48148334100d0c00c13410122c02c248100248008d48100d48034948100d0403490410090400094800542414942410095002405010005005010010024804800810004803414810014812414815014814830410402410403410c23410082410144800014800095000134800022c000020000920000d00000d24000024000d0800000800114c00000400140400144800134800014800020c00130c00010c00120c001044301038000f38000d24300d2c000c2c00022c000a2000002000092000072000061c2006100005100 11 18), by decide +kernel⟩

private theorem c1m4_1m34_1m4_0_1 : Ce 11 546 3 7 281103011186499 Gc1m4_1m34_1m4 0 1 :=
  ⟨20, 0xa83907322839174598341834084028400431184058348430a7319731683987311839174808390748, 0, 0x603098040, 0x0, (.X 84 0x38a44144328138d0c128d0c120d0c138a44100d0c03400c100300001128038a0c100a0c144328120b0c10032c038a2c10ca2c101020020a4014434012834010ca4010030000c100101028000328000b2804012810c12812c128100a04100a04028d04100d04004f34100d3c03413c144a3810ca38104a3814422810c22810402812c10c104034140344108344135200100048001140000d3800110c00100c000d0000032c000d3c000d28000e28000028000b28000308000a08000d48000748000048001348001104001004000304000004000b04000f04000d20000e20000320000c34300c28300c20000b20000a2000092000061c2006100005100 10 14 13 (.L 14 0xe0c00d038101038040138100e0c000e0404113810d138105138101138044a3810ca38100e04000e280 3 14) (.L 17 0x1004040e04101038000e04040338104338104b38100e0c000e2c04083810c83812c838100e2002ca38104a38120a38100e280 1 16)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_0_2 : Ce 11 545 3 7 281103011186499 Gc1m4_1m34_1m4 0 2 :=
  ⟨21, 0x9731873168392840583484309834a83908402841843158416841974587410732a7312839274818391748, 0, 0x603098040, 0x0, (.X 58 0x14c38100c3803003812c04413804413801410c24410003800011403810014400411400410022c02c00810002c00012c13812c12c304100530144c1410001400012c000b38000c38001114000c14000b2800051000030800020000030400000400032c00012c00024400004400003000113000141020144c00134800023c00113030113c00103c000338000138000b38000014000d14000c14000328000928000b280008243008180007180005100 17 11 10 (.L 13 0xe1403911410111401414410014400113800434413834410034400cb44104b44138b44100b440 5 14) (.L 19 0x1114014144101114004e44114e4410014400113800434413834410034400cb44144f2c100b3c03c22c10022c000b3c00912c13d12c100b440 5 17)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_0_0 : Ce 12 1093 4 8 281176311896148 Gc1m4_1m34_1m4 0 2 :=
  ⟨25, 0xb841694439513949a9442951a841794998419541294429500950084209449540395069517951a85598512949285819491858, 0, 0x6c309b040, 0x0, (.X 83 0x2540c12cc50101430034050130050100b5005012c10005005010013915410012c00402c13414c15014c139044104d3810cd38100b3015423410c23410403410835414c35412cc34144f54138f54101430000b00000d2c000d00000d30000b3000182c00126020104800103800093800083430083030092000113c00014c00144c00093400182c000154000100000d00000b00001544001140000d0800095c00095000015000153c00113c00164c300f5800014c00154c00144c000f1c00090c00010c00150c00020c00140c00130c001048000938000d38001138001038000f38000d30000b30000030000b2800092000061c3006100005100 20 13 36 (.L 7 0xd2c02c134100134000d2c00543412d434100d500 11 13) (.X 16 0x38d5410094c024d4c100d5400090c05433414c334124d0c138d0c100134000d4c000d0c00543414d43410d434100d500 14 13 15 (.L 13 0x133804c13810013800133800433814c33810033804c93810c938100938024d38104d38100d380 14 19) (.L 14 0x33800d33810133804c13810013800033800553814d53810d538101538054d3810cd38100138000d380 14 3))), by decide +kernel⟩

private theorem c1m4_1m34_1m4_1_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 1 5 :=
  ⟨10, 0x5730572447295729863576315731563847314638, 0, 0x2c308b040, 0x0, (.L 37 0x61001091810091801832410090c02480c10032002000c10030000c70010070000011c10091002431010031c10c92010c22410030800c00812020010030001c10c10010c10070c00060c0009080009200002200002000008000007040003040000040006100003043003100005100 4 6), by decide +kernel⟩

private theorem c1m4_1m34_1m4_1_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 1 5 :=
  ⟨12, 0x482968315735572067205824873197355831573848314738, 0, 0x2c308b040, 0x0, (.X 48 0x32412481c11881c11c80010081c00081c20002000032012432010081400051802031411831410000c000b0c10032c10c81810031c00c81c10032000c22010030800c00810002c00012c10000c00010c12c10c10032400002000000400030400001c00081c00000800080800032c00012c000a0c300a04300a140003140009140008140000180008180007180005100 9 3 24 (.L 13 0x9180180241000240009180008241188241009200205241185241009140003241143241003240 6 9) (.L 14 0x1800091810091801882410002400092000072412072411872410091c02032411c3241000240003240 6 0)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_1_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 1 6 :=
  ⟨10, 0x6829582968246830873197356831673858315738, 0, 0x2c308b040, 0x0, (.L 35 0x51801491810091800051802431811431810031800c71810070c01c00c10030000c80010080000012011832410c21810020c00c00811c20010030000010c10070800012000091400010c00090c00080c00030430050c0007000002000001000007180002180005100 6 5), by decide +kernel⟩

private theorem c1m4_1m34_1m4_1_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 1 6 :=
  ⟨11, 0x59296924783868357931a83598316931683859315838, 0, 0x2c308b040, 0x0, (.X 41 0x2032410832410090c02400c10091002431010021002420c11030810031c12031c10831c10032002422010c22010000c000a0c100a0000012810030800c00810000c00010c100a04000100000024000a0c00010c00070c00002000092000000800090800080800071000031000021000060430060c3006100005100 3 7 28 (.L 14 0x90800872410072402401c10001c00070800081c12481c10881c10072002031c10831c10001c00070c0 2 9) (.L 13 0x72402401c10001c00072400021c12421c10070802441c10841c10071000031c11031c10070c0 9 7)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_2_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 2 9 :=
  ⟨21, 0x173007307320472457295620462016381729762186219621632006220724762086209724963587248635, 0, 0x30308c040, 0x0, (.L 81 0xb1002ca10110128100b1001032c100b0c02c00c100a0400000c010328104328100a0c100a0c00000c02890c10090c10090c00cc24100930024230100c0802820c12420c13030810402810030800880c10080c00c72010c228110228100a2410831011010c10072410c72410c21c12470810093000031000001c00091c00072000070800051000131c000a08000720000a00000a2400002400144c30144800053c00131c00001c00091c001244000a24200a2c00002c00102c000e3c200e20000d20000720000c0c000b0c00080c000510000310000a080009080007080008080003080007180000040005040003040004040 4 11), by decide +kernel⟩

private theorem c1m4_1m34_1m4_2_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 2 9 :=
  ⟨21, 0x1729073017300724a6218621572976217320472456208620762006221638462063209724963587248635, 0, 0x30308c040, 0x0, (.X 68 0x1d05010002400022413c22410144001c25013c25014025010140800090803c20c15030812430810031c00030801c40c10840c10031000c71010403c10c21c13d01c10874012410c10c23c12423c108324100324000920001440000a2000073c00070800074000071000052820051000131c00003c000304000004000350000150000740000f40000324000124000308000708000008000f0800100800124c301230000744000034000f40200f34000e34000c2c000a200001200009200003100007100002100006100005100 1 15 24 (.L 10 0x73c01c33c10073c00d43c11d43c10033c000f5000c13c15013c100f040 15 7) (.L 9 0x934034024100024000934000f24134f24100f2402413c100f040 13 9)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_2_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 2 10 :=
  ⟨22, 0x1729a729862157291638632006229729963807301730732047248724a62196217621a760a724a63597249635, 0, 0x30308c040, 0x0, (.X 104 0x1462013862012011811870413870410070401c204138620100108000818038604108604120118104634114420100108000d1000840412011013411010011000461013861010011800063400061000431813431811031810031801870c10070c01d50c10075401c25410150801c20c11820c13820c15430811030810030800900c10100c00cf4010c21811060812063810463810c23c12001810401810012011012010c21c110708108f1c11030410103c000f0800071000060800061400053800080400075400010c00150c00100c00071800010000060000073c00143c000c3c00103c00081400131c201318201314001214000614000738000638000538001044000708001008000308000608000f08000e08000134000334000b30300a2c000a240008100007100001100003100006100005100002100 4 14 33 (.L 7 0x538014838100838000538020438114438100e100 14 5) (.L 11 0xe34034338100338000e3400c13813413810013800443810c438134438100e100 13 14)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_2_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 2 10 :=
  ⟨36, 0x17305731562046208620b62116385729b72907308621b638b6200622b63563200731962087240623763186357320762047249729172917314731762196217321a724a63597249635, 0, 0x30308c040, 0x0, (.X 160 0x402811424811422410090802430811420c12820c10024800964810164804835810160c00020c05940c10940c10441810140c00d650128b44124614128d3014821410c214149024118424114424104910148144114144104014128d2c10164804955810d55810513012cc44128c4411884c12434810834814034815434811842010481010c254104920115e5810504c10d04c10165400021400165000160800161400094000131800130400011000084c000818000804001678001e1400094800120c000c48000d28000c44000c0400197820191420066400062800165400166800124000014000100c00134000130c00174000091000084c300810000710000610000920001650001678002368300d8c001f48201f5c201f30000d30001608001408000c8400084c000948000c4800221c300f88000918000818001318002084201480000d2c000c2c001f44000c44001244000b44000014001e1400021400061400147400067000166c000904000804000004000c0400130400120400060400110400166800066400094000184000134000174000014000165400025400090c00140c00020c00130c00120c00110c00010c00100c000f38000d28000028000c28000228000628000b280005280009100008100007100006100005100001100 3 5 9 (.X 26 0x28544101218018548100c1400111400060403011414811414411411850412850411930410130400454c10121400050400050c04891410491410c91410091400131402431414c31414831410050c0 10 5 21 (.L 17 0x12800522810122804832810012800032804912810512810d128148c28100c280011280305281445281045281003280005280 10 1) (.L 13 0x122804832810122800032804812810c12810012804862810462810062801852810c5281005280 10 18)) (.L 3 0x161405831410050c0 5 22)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_3_3 : Ce 10 272 2 6 281029710476850 Gc1m4_1m34_1m4 3 1 :=
  ⟨33, 0x963807310724862056204620163847240623062296350638762073206320573176314731572996218621863573217621173193201729872496209724173007300729, 1, 0x4200104030358c14b, 0x9802, (.L 210 0x11401430410010c00cd0410070c000d0400cd1c10473413431c100d0c01d60c13560c10160c00000043411c10c40410070400011001d80411180410180400075800566011d858101858058d6010073400183401df34161f34101f3407c03411c65816065810c658100658000034000d0c058d1811c63416063417c63410063410c63410063403571811895c10065c00172401805c12405c10003400005c00011003410015c100110004100004005500100a2412d914134a18124a1811c01812860010192c02d36410132c04c92c159734124d5c12d26410132402404c10150000004c05420014c20012880012480010005c00015c135704134e2810180400406011d80014d80010077c01d87c10000801420410010811807c10024c11530813493816541414d41410941410062010015411c46010181010575410071000011400076000181800180000184c00181000187c00002000155c00170400175800181000001000150800087c300a20000634000d5c001704000108001d10201d50000204301308001414001948000628000028000f28000d24001724000c34200c24000b24000a2400092000187c001880000718001818001f18000700001800001f00000600000e3400155c000d5c000704001504000004001704001c50001d5000195000004c00194c00144c001778001d14001914001414001314001b70201b48001a48001948000710001810000010000758000d5800175800015800150800000800010800140800130800132c00122c00113c301140000b40000e28000628000028000d28000f28000e24000624000024000d24000c24000b24000a24000620000020000a2000092000070c00060c00050c00040c0 5 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_3_1 : Ce 11 546 3 7 281103011186499 Gc1m4_1m34_1m4 3 1 :=
  ⟨35, 0x2841843168415841a7450834a748a731683997315730a730a834073308415839973067302748a430284087418731974507320748283998347430843087305834184008400839, 1, 0x420010403d678f1cb, 0xa902, (.L 251 0x70401d604101604059b04101b04000f58004f6c159b3c16d63c101b5806de5813de58101e5800000042d31c101e3c03d57816c13c158f04100f0403d504101504004a54101578001528079b54129b5410156c001b3c05546c13d46c154028101b5005006c129b0015487813c878158878101b58001b0000087805486c15086c13c86c15886c10086c179b20101b2006c120101b00000a0000080406c10012810012000410000400490012c51c10143c07973c15173c10074c04c31c12c31c10052c000b0c014c2c10cc2c10130c000c0c04d00c13100c13c020101340000c4004c540130540120050101e5c05ca7811ce04100a5c03d75412955c10100c04c50c13050c14050c11c538100c1401533014133010d33010131406d32011c84c11484c14084c10c84c12c60c14da2c100c1404c01413001410081400084000080c03c22011422014022010c22010022000050000002402000813c20011420012420010020000010814cc6c15d55013841c11441c10c41c10c640101a2c02cc6810150402805410405413d500115500108e40100124100a00000128124a04178a6c104a6c168d2c10070400084c00074c001300000a24001b20001520000f5c001e28000a0400153c001550001f4c001b2800151400150000196c201930000c2c000224000204000e0400155c00071000125c20121000111000051000040c00060c000a04001520001b7800081c000748001550000850002250302284001f8400088400023c00083c001e3c001a3400207c302034000238001f4c001b4c001a4c00084c00074c001b28001e28001d28001570001b30001a30001930001330000214000814000714000e08300e04300e1400184420066000155c000f5c000858000758000f58001500000200000800001400000f00001300000c00000500000710001210000e10001110000510000240000e40000c40000640000540000204000f04000e04000a04000004000d2c000c2c00062c00052c000224000a2400012400020c00080c00070c00060c00050c00040c0 1 7), by decide +kernel⟩

private theorem c1m4_1m34_1m4_3_2 : Ce 11 545 3 7 281103011186499 Gc1m4_1m34_1m4 3 2 :=
  ⟨36, 0xa74827489730084128416839a730a8340748573017480840a430a745073208345841684197458741073328391839a731843187319731843074309834583487306730284018400839, 2, 0x420010403dc58f19160d65801b, 0xa9021000, (.L 233 0x1818019c60101870070c60101830001c5c061730170c5c131c5c100c7003167015d67015dc58101c5800000447176013185c10185c05cf60100f6000175806163c15cf58100f58058c3c100f30000c5c03e03015e030100c8008003013ce58170e5815ce58100030000c70000e58000e3013ce30180e30170e3015ce30158c38100c38031538138a54101538001528038054128054100054000030055800131800100060061b0010006c000000518544101114018844114844101120044a20100828028d2010193400083406423412023410023400813415dd58101d5805997410197406407410016c14621410005400195410006400016413416412003410803410006000016013c160118160128e0015c038118804100220138930120418104418114418100134020f34104f34128c54138080102214014788100f04020f0015cf0010403c10205c05cf80131558128e3413156016d560128b38124b3818881415dd3c100f7412ca2410003c000f80000f38000f34000074000f74001d5c002174202110000418001818001564000c3800040c00156c001558001560001530000c24000f20000f5c001a0c200768000714001804000204000f7400041400040c001528000c28000b28001128000930200a2400233c00003c001564001560001530000080000f8000224400002000222000112000221c000038000f38002038000b38000008001908000260300204300808000074000f74000004001904001804000804000204000e70002110000810000110002118000818001c18000418001f80300b7c000e7c000028001e28000c28000b28001128000e2800005c00185c000e5c001d5c001c5c00156c00186c00016c000768000b4c001558001958001858000c5800175800155000124c301240001140000034000f34000834000e34000a34000c24000b24000a2400081400071400041400061400040c0 6 24), by decide +kernel⟩

private theorem c1m4_1m34_1m4_3_0 : Ce 12 1093 4 8 281176311896148 Gc1m4_1m34_1m4 3 2 :=
  ⟨38, 0x6951185808583858b841b858084209447840a84069449840395069497949a855a84198410950b8550951b840194908439541b94495403951a944b54039499851795185406840295019500949, 2, 0x4200104048c4922566cf91b023, 0xba021000, (.L 279 0x1324024c4c10133003214c101384000c2004c884132120184c20100c84085230121230101230000004401220020e4813084c185320101320020e4c10133804df38101238000e7c04a13817e138100e84002120039184121184101184044084138f7c138f48130f48120f4810123c04a13c17e13c100f84000c8400008404478413c78413878413078410078412078410211c08531c100f7c000f8407d33c18533c10133c00131c00008403c04c11c04c18530010130004e30010230000018c102304159824102300000000501824061b24159b24160b24158b2410186c06046c10112004502011d02011c04412424c11cb2010166c00162c06d45812d45811d584100b5006d85012d85013c19013e40413937c10130003814c10014c159760160b6c150b6c101810060b1014df8410182c000b50060f2c150f2c11cf2c15a26c13cd60124d60120e3c13c734124734154d1c13ca34124a34100f9003c29013c728124728100f2c024b0813c22c185f4811ce4012103810175805c658101b24000b2406dc2412dc24101b8806cb88100f0803c108100e0400403815945c140e44100f0400403c10803c13545414df8c16da7012da7016c488101020001038000f38000e00000e20000e1c001138000f28000a2400103800101c00183c001824000f34000a44300d28000d24000d1c001c40201c6800211c001324001304001308002408000108001894002534001d6800127c00237c001f8400158400137c00022c00222c00194c301904301908300b6400059430061400037420040c001f8400165000158420155000185c00189400183c001138001038000f38001834002534000f3400138c001c6c001304002404002304000d54000f3000130800240800010800168800137c00127c00237c001c2c000f2c00162c001b2c00022c00222c001718001618001100000f00000e00000100000200001b10002210000b10001284001584001f84000e80001f78001c68001d68001b68000b68000f28000d28001c24001824000d24001b24000c24000b24001a24000a24000b64001850001750000f50001650000d50001550001320001020001220000f20000c20000b2000111c00101c000f1c000e1c000d1c000c1c000b1c00001c000a1c00091c00081c00061400040c0 9 19), by decide +kernel⟩

private theorem c1m4_1m34_1m4_4_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 4 5 :=
  ⟨8, 0x73211729763186355731563847314638, 1, 0x30308c0402c308b040, 0x5401, (.L 12 0x20c00000040000400070410070000070400000400020c0003043003140007180005100 3 2), by decide +kernel⟩

private theorem c1m4_1m34_1m4_4_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 4 5 :=
  ⟨9, 0x832118296831973587315831573848314738, 1, 0x30308c0402c308b040, 0x5401, (.L 13 0x30800000040000400080410002000000400080400081c00030800060c3006043006100005100 2 3), by decide +kernel⟩

private theorem c1m4_1m34_1m4_4_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 4 6 :=
  ⟨10, 0x8321182948318731973547386831673858315738, 1, 0x30308c0402c308b1c4, 0x6401, (.L 18 0x20c00000040071001011c11091c10011000401010072400070400091000092000031c30030430060c00020c0006140001000004000 3 2), by decide +kernel⟩

private theorem c1m4_1m34_1m4_4_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 4 6 :=
  ⟨11, 0x1929493179319831a835932148386931683859315838, 1, 0x30308c0402c308b244, 0x6401, (.L 19 0x20c00000040091001012410011000401011052410052400012400010000052800080430082430080c30081c00020c0007180005100000100 3 2), by decide +kernel⟩

private theorem c1m4_1m34_1m4_5_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 5 5 :=
  ⟨15, 0x472446215731163886354635763176208724462056205724572947296320, 0, 0x242009040, 0x0, (.X 85 0xc430100538030838114838100e20020b3812000c100b3803852c10052c000e2002c81413852010c52010052000000c01432010080c10080c00c42012001013802c134710100420010120134120100110000120010004120004100c08000c10004c0011403010803011003013803010c030100830100030000130134130120c0412c01412001410050c10c41410071000040c00051000050c000010000038000920000030000004000c0400051020001400002c00052c000008000c08000010000710000510000134000734000234000038000538000d24000020000c20000120000520000b20000220000420000a2000092000071800000c00050c00040c0 8 9 26 (.L 3 0x90c00c8241009200 3 9) (.L 24 0x40c010d0c100d0c00c534100534014e34100434014c34110c34138c3410cc34100c34030234100534000234000d38000d0c01483410883413883410c834100d200349201009200 3 4)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_5_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 5 5 :=
  ⟨12, 0x673818291738483168318731973583214738582948297320, 1, 0x2420090402c72cb203, 0x6401, (.X 23 0x62012c42010c42010080000012010000c00042c000120000420000100000b0000080000042800002400070800000800081800072030071800001800061400040c00000c0 0 11 9 (.L 8 0xc00080c10080c00000051c22c100b0800802c100b000 3 0) (.L 3 0xb2002002c100b000 8 11)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_5_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 5 6 :=
  ⟨12, 0x973568316738483187314738173883211829682958297320, 1, 0x2420090402ca24b206, 0x6401, (.X 26 0x18420100228000200008028108a00120a00100a00000128100728100228000a04000a20000420000a20300a1c000b1c000418000200000a0000010000090000080000070000060000050000040c0 6 8 12 (.L 9 0x900000224100224000900008a24100a24100a240000004008180 0 9) (.L 3 0x6000008181008180 0 6)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_5_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 5 6 :=
  ⟨12, 0x783818384838a83549319831932119297931692959298320, 1, 0x2420090402c32cb1c9, 0x7401, (.X 24 0x1c10010060410070000060401c10011800412451c10000400090000070000002c00002800091400071400031c3003180008180000180007040000040006040005100003080000080 11 0 26 (.L 8 0x90000072410091c00000050c22c100b0800802c10002c0 0 9) (.L 3 0xb0400402c10002c0 1 11)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_6_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 6 9 :=
  ⟨17, 0x86359635072496218621073017307621572917297320472463201638972487240622, 1, 0x30200c0403023cc050, 0x9802, (.L 40 0x100400000050023c03cd08100234008734100d1c03401c10001c03400811c20010020003c408100408100408008010104f4010403c10803413c034100d1c00040800043c000f34000f40000400000200000f00000d00000e00000b00000c34200c24000004000a2c30062800092000021c00061400040c0 1 16), by decide +kernel⟩

private theorem c1m4_1m34_1m4_6_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 6 9 :=
  ⟨18, 0x16386320a7241729a6218621a63586357621572907240730173047247320972487240622, 1, 0x30200c04030f2cc04a, 0xa802, (.L 41 0xa04000000500f2c02cd3c100f3403ce34100d38034f38104b2812c03c13403c13c20010000800100810100800804010402c10023c13423c12c034108034100d3800114000004000002c000f08000008001008000034000b34000f38000c34200c24000b2800001800000400092000001c00051830050c00040c0 1 10), by decide +kernel⟩

private theorem c1m4_1m34_1m4_6_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 6 10 :=
  ⟨18, 0x163807301730a6358635072463208724a621862173204724172976215729a72497240622, 1, 0x30200c04030238c28d, 0xa802, (.L 41 0xd28000000500e08038908100908008524100914024214124008100008038b08100b08100b0800802c128e34138128104038138024108024100914000024000e2c000e00000b00000b44000040000004000e24000024000f40300f1c000e34000030000b0800000800012800082420042000071800021400040c0 10 13), by decide +kernel⟩

private theorem c1m4_1m34_1m4_6_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 6 10 :=
  ⟨19, 0x863516388724b635073017300724b6218621572976217320472417296320b724a72497240622, 1, 0x30200c0403033cc412, 0xb802, (.L 42 0x1240000000500f0c03cb0c100b0c02c50c10052c02c21412c008100008000408140f4810040800801013c14010c02c10802c10403c12c03c10020c10123c000f0000040000000400044400014000052c000f2c00002c000038000d38300d1c000030000a2c200a2000092000071800050c0005080004080000080003080 16 18), by decide +kernel⟩

private theorem c1m4_1m34_1m4_7_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 7 9 :=
  ⟨5, 0x76215729962186219724, 0, 0x74201a040, 0x0, (.L 8 0x400020410020000020400000400010820011000040c0 1 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_7_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 7 9 :=
  ⟨8, 0x9635a63576215729972496218621a724, 1, 0x74201a04030018c0c7, 0xa902, (.L 24 0x70c00000050c21c10070c01c10c10001801820010020000010c00010810c20410020c00800c10400c10020400021c00011c00010820011400020000010000021800051000000c0 3 7), by decide +kernel⟩

private theorem c1m4_1m34_1m4_7_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 7 10 :=
  ⟨6, 0x862157297621a6219621a724, 0, 0x80201d040, 0x0, (.L 9 0x400020410020000020400000400050820050420050c00040c0 1 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_7_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 7 10 :=
  ⟨9, 0xa635b635862157297621a724a6219621b724, 1, 0x80201d0403001cc0c8, 0xba02, (.L 25 0x80c00000050080c00c12010c22010001c01c20010010c00000800c20410010810020c00400c10800c10000400080400000800080800070800010800060420060820061000051000000c0 3 8), by decide +kernel⟩

private theorem c1m4_1m34_1m4_8_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 8 9 :=
  ⟨3, 0x963586388635, 0, 0x74109a040, 0x0, (.L 5 0x40042001002000002040000040 1 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_8_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 8 9 :=
  ⟨3, 0x963586388635, 0, 0x74109a040, 0x0, (.L 5 0x40042001002000002040000040 1 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_8_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 8 10 :=
  ⟨30, 0x57618724476186218730062386354638973186201638a731632057317631762196214731572996205638732117290635a72497309638a63586389635, 2, 0x80109d0402d024b31630508c717, 0x5401a802, (.L 494 0x1644058c44100c44030844100844020d44100d44044a34100a34029534159530130354101630000004524140144230100230030808144220100834009020135020145020101020004240120240134240144240101008040b08120b08130b08100a54000a68059a54129568154f68168f28109540145540101024040f2414152413d524101654000a54000954058454128454124454101668058168101510040404168404158110124110154110100168000110068e04110e0410013800433810022c00832c140f34128f34154f34140f0412413c131d54154374101024024340154340169b28100a6c028f6c168f6c100d4400166800093c000f38000f34000f68000f2c000f6c001b6800100c001b0c001d6c301d0c000c0c000b0c040f0c16cf0c174f0c130f0c12cf0c100a3c000f0c02953c10553c13553c16953c10d53c140f54174f54130f54100f5403c65410065400156800150c018e54168e5410ce54100638000e54000e0c01803815403810c03810003800101001840013840010c400140010154010105910101604000124000108000164001910000a10000610000464300010000e10001a1003040812821011821010021013821015421016821013080c10080c02070c168728100220000a1c00070c02070812821c10c21c100e0c03850c12c50c10076806971c10063803851810171c01c55c10060000001000000c01850011050010c50011c50811853c10c53c15cf14108f14100f14138f1413c52811c52816852810021c000210000a14001714000f14000614000014000e1400056800052c00050c01c50811050812821415c21413c21411821410021413821416821412c21410c21410021400000044081010c51c11581811083811473815d27017144814915010144400910414014415014410014403820416820414420417144811482c14023410174804815c14825c140f0815cf08154f7410177007195c10084402034413034410813c13413c15883010883011083010c83010014800144800424815024810cd54100600000654008d18100d18154d1810093c02593c10993c13593c100f6400193400001005c06413c064134064111900100a44044228100a54000e54001568028254138254168254144254101654000954000d5400150c05815412415410815413415410c154100634028334120334118334100d0c100a0800022000021c00021800021400021000090c000d0c00110c02830812030811c30811830811430811030812420c13420c14420c10100400013c00013800013400015400016800190004000415c00413c00413800413400415400416800416410010020c00010000c008104200164200108d68104958100264008164108f30154f30144f30108d38120e3410170400405c108f40100f40134f40154f40144f4016503c134b3c108f2c13ce6816ce6811ce68120c40164c40110c4012d030164e5c10025000815010000c00810c10010c11472013881c16881c134e2c100814000810001930001d30000c10001030000f54000f30000f2c00081c00083800083000082c001444000d6800160400162400012400100800170800010800090800103030103c00173c00093c00023c001020001620001064000164000964000f64001c64000f6c000a1c00081c000f74001000001700000100000200000f00001738000238000f38000838001938001b38000738000038001034000234000f34000834000034000e34001054001654000954000254000f54001d54000054000d54001030000230000f30000830001930001d30001530000a14000f14000814000714000614000e14000150001c50001668001768000268000f68000868001b68000068001a34200e68000d68001010001610000a10000110000910000810001910000610000e10000c10000510000660000560001748000248001044001644000a44000244000f44000d44001544000c4400144400134400124400102c000f2c00082c000e2c000d2c000c2c00052c000a0c00010c00090c00080c00070c00060c00050c00040c0 17 22), by decide +kernel⟩

private theorem c1m4_1m34_1m4_8_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 8 10 :=
  ⟨32, 0x5761a724a72957319731476186355638a731163896209621972947247630632087245621862146389638873076311729462197304731a6217321a63586389635, 2, 0x80109d0402dc60b14c31e08c3d9, 0x5401a802, (.L 509 0xc4003054010054001434010100c00c44010d01010101000040c04151010d510101010001510011454100c14000004570960101454055b5011135410156c00154c055b4c161b2415096c14c96c10096c02476c10186c00156c00076c06066c15466c11c66c10066c06111816d118100644018d4411823411414010c140141604105858160270101c08071808170d60124d60118d60100d18019334109334101834000d08000d4c000d4400010c06013410813414c13414413410cd04100d04034704170934100d2405495013542417090815494c10150c00c65414ca18144a18100d1c03491c100d1c000704000718000e1c300e2400091c038b2411cb24101c6000185800180807116015916013516012516010916016d16010ca04101424001824000e24000d2400091c00094c000968001f6830157c00156800150c07c95416895410c954101424000e24000b2400152400091c00094c05062413862412c62415462411c62410862414c62410091802401816c01810180400160400010800014c000140001844001644000244000a04000a4c000a44000a18001418000e18000d1800151800062830001800071800064c05021813821813421815421812421810021811c21814c21816c218125e54125e2c100b7800157800097800060802c278154278124278119e08101e0800000046403c13d20011833815415012415011815013540416160810076c00531c10931c16d31c109338100e4c00074c038b4c154b4c11cb4c100b4c04dd2c101d2c07572c10172c054b5015d42c10142c00141800146c02d15015515012515011915016d15013544410144405134415900411d00410900410160400014005820411c20414020410004805005c14970010170000115c15d04415904410904410514010164400114005824414024411831c101404051304104a58128f5816503c15903c10103c10163c00123c00103c05823c14823c14023c10162800023c05822813ca0811852413091414091414026410174404425c14cb18100a0800812814022417090810812414c12410074000100c01cb40114b4010cb4010154c00156c00154000425414c25416c25414425414025410142c05042c154b1010cb10101d2c00172c000b4c000b40000b10000e08001508001e0800070800060807422c15c22c14c22c14022c11022c138b08154b08178b0811cb08118b0814ca24100a24000a4c00001802402814c028118a00100a0002810010004c00003c04d10013d100161058140224170908101824000c2400094c06112413112410912414d124108970129c24119c2414583010104810904810014c005b4c13031412c31411831412450c171934100b0802db0810186c000b6c00134406116c12d16c10916c14db4410016c001b4400406c14406c10090400011400816412590411590410193c001c4400094403d16417194412594410812c128570118570105434145434101404001444004050144050101944000044000244064144100144108144101904004064170964114964100004004200100a0c000a14000614001c1400094c00091400096c000b44001544000a4400014400064400113c000c4000124000101000070c00060c00050c001c64001d5c001858001c34001434001934001834001830000e2c000b54001c28001c14301c24001424001924001824000d24000c24000a24001f24000b78001578000978001400001900001700000900000d1c000b1c001804000b04001504000a04000004000704001c18001818000e18000b18001518000a18000918001e18000718000118001c08001d08001408001908001808001708001608000d08000908000008000108001748001d4c00144c000e4c000d4c00094c00004c00074c00024c001c14001914000a1400091400061400146c00186c00096c00006c00026c00136c001844001744000c44000b44001544000a44000144000644001344001b44000968001940001840001740001640000c40001540000940000040000240001240000540001410000210001310001010000a3c00123c00113c00103c000e0c000d0c000c0c000b0c000a0c00090c00080c00070c00010c00060c00050c00040c0 16 12), by decide +kernel⟩

private theorem c1m4_1m34_1m4_9_3 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 9 5 :=
  ⟨23, 0x16388621173196389620062357246320962176215729172997249635863557317631862087247620562006224620, 1, 0x108004030a24c108, 0x9802, (.X 116 0x110404430410001c00070400021c10421c134b1011c10010021c01c60811cb4413ce3410110c04420c100244000218045008119008108818100044045000108920101140044f40100f4000101803c140118140128138134e0413812410812411c904100f38000e2c000f04000904000e0400070400011800100402c20414020412820410c20414020010400813c04010404012461c100f44001444000d44000b4400111c001244000240000204000008000040000f38000f3400054820050c000f44000e0400071800020c00000820003c000f58000510000f10000f38000938000f34000434000e3400153820153400000800090800142c00042c000d2c00022c001344001244000b44000f20000920000d2000022000091c000b1c000040000f40000240000004000f04000904000e04000d04000204000704000d30000228000b2800091800021800081800071800011800050c00040c00020c0 1 17 36 (.L 28 0xf3403c434100f1000043403c810134810100420000000500928024e28128b24100e2800092c028b38124e2c100e2c03812c12d43810143803815013c134101404000d04000b0405110413510412d1041011040 13 15) (.L 7 0x111c01c04410004400111c00014411c1441011040 7 17)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_9_1 : Ce 11 545 2 7 281102993360690 Gc1m4_1m34_1m4 9 5 :=
  ⟨35, 0x97210824a720a73867384824183118295824832108319735a82447380723a7211738732087216831a73587318320083048316829183058319824672097208720572007224720, 2, 0x108004031638c1972cf78b295, 0xa9026401, (.X 227 0x112411c15411c100154d28100d2816504c16d04c154e3410002800001c028c0011cc00100130100d00035a00100130000d68031a04134168100168100168004068130f28144f2811cf24141b5014130415814c15014c101124001724145724138d1c104d1c130d1c13c83013483012883011c83013805413405410405410172406505c12505c130b0410016805820415020416820413800810400813cb20134b20128b2011cb2015d100135100131100119b64159b64151b6414196c15413810013810813814c138130d3c12cd3c144d3c120d3c179928155928124d5c10141c001b4c001344001050000d5000165000140000146c00140800142800146000144400141c001c60301c6400066400195800195000196c000e04000d0400010800014c00014400205000192800011c000a1c000f28000f1c000f2c00012c000b28000b20000b1c00048020040c000f28300f1c300f34000d30000d50000d2c000d28000d24000d20000d1c00010800014400082c300c2000012c000c2c00192800014c00050c001c64001e6400066400224c202240001740001940001734000f34000e34001004000e04000d04001958000610001e54001954000e54000d54000154000f30000d30000130000184001650002050001f50001700001e00000e00000d00000100001500000c00000c74000f2c000d2c00012c000c2c001c6c00066c00196c00106c00166c00146c000e08000108001608000008000c6800006800026800194c00104c000e4c00014c000f28001928000d28000c28000b28001460001744000f44000644000d44000144001644001544000c44001444000014200008200044001344001244000a44000f24001024000d24000f20000d20000c20000b20000a20000f1c000e1c000d1c00011c000c1c000b1c000a1c00091c00081c00060c00050c00040c0 7 30 18 (.X 8 0x152800000053ca78155e28101e2803c778128778101e1c0 19 20 3 (.X 20 0x38d50104d50100d50144d50138050134050104050100e50000d50001400001444038150134150100150144150100e5000015003935010535010144c0 17 10 12 (.L 3 0x1544054a44100a440 17 21) (.L 22 0x21c00811c11ce08100e08008738100e1c00011c03941c10541c10141c00021c05001c10801c10001c01ca0011ca50101428101428000028051128101128100a440 7 2)) (.L 35 0x1944044664100664000644065718145718165644144164101718000004500e58039358101644044158159b38100e6c03936c16500410190400100400015806540414140415940410536414536410015000194c00164c001b4c00535016544c15944c16d44c10144c0 17 25)) (.L 16 0x1e24024f78100f78000000401528028754101e24024078101e0000151c03c778100778124778155e1c101e1c101e1c0 9 30)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_9_2 : Ce 11 529 2 7 281102993360690 Gc1m4_1m34_1m4 9 6 :=
  ⟨32, 0x972087201830472048246829a738183118299824a824872197219735a7356831a72108248731083108300723a720732017388320682483214831672007225720, 1, 0x108004031544c592, 0xa902, (.X 150 0x840001004001000020240104240100240100240040d08100234008534158450140100151728150a5812813c15413c10100004060013410813c144100118100640000604000a04000d14018504128504134114100114004014104008105654101604005e5812135010535015971015045c120d40118d40104d40120f4c104f4c104278100114004214100214101628001028000a54000a00000a14000a30000804000204001104000d0400183030046000045800083c000f4c000f04001104001004000828001028001e5800020400021400020000001400060400133c20144c001404001428000a5c00045c00040c00063400100c301034000f04001304000d04000a3000012c000a24000808000848000460001f24201f78000278001f58000858000458001e58001d2c300674000840000640001c08201c0020087000066c000850001250001a5000045000165000082800162800192800045c00185c00165c00145c000a5c00083c00113c001654000a5400084c00144c000f4c000834000234001234000634001034000804000204001104001004000f04000e04000d04000a3000012c000200000600000100000a2400081c00021400061400001400040c0 10 8 13 (.L 24 0x1650050858100858001650021258151258101258000000501154044f54120150154a44101128000f54044f28154a3c100a3c00140403c128150a04100a04050a201048281008280 20 22) (.L 10 0x1000040a00101028000a00040128100128100a040408281048281008280 0 16)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_9_0 : Ce 12 1105 2 8 281176276244530 Gc1m4_1m34_1m4 9 6 :=
  ⟨37, 0x183809311930093093200924a8209820b82049247820692448200823b83858381929b8217838b924a924a82119319821b8359321792979318320a8359831693149315931682008225820, 2, 0x108004031130c4072c948b0d5, 0xba027501, (.X 240 0x2060c14d86813544411815411805411405411005410c05415400410c10015640414d80812051010051015c14c14414c12061413061410061416011c11470410c704100600019b0010016c10066c00016c06d90410016400406411c86014c86013062810533415489012891410066c01886c10486c12cd1c13574414c13014813013026814c26814cb50134b5014542c14142c12cf4c10016006d80010406012cd3c10016405c20415020416420414820414420413010814c10810400811461c10c61c154b10148b1010085c00065c00155c00170000174400170800173400171400177000235c001e70201e7400142c00112c00102c000e8c300e2c001a74001900001a08001208000008001a60000060001808000b1000051000050c00040c000524001a4c00144c00136000130800240400070400013000016000010800011400010c00085400080400085c00084c00086c00080000186820180020180820086000080800060400065c00062800061400091430091030090c30062400060c00014c00133c000184000f4c200f34000d2c000b1000242000081c00081800071800245400085400065400240400080400070400060400150400155c00235c000630000130000c68002284302280001e74001a7400084c00014c000c4c001a4c000184001548000148000c4800086c00196c00206c000800000600001500000100001900001b00001744001a4400144400017c001e40001440001d4000062800133c001770000860000760000160001a60001360001b60000060001160001060000808001508000108000c08001a08001408001908001308001208000008001108001808001438000734000134001434001334001134000a34000f3400175800152c00142c00132c00122c00112c00102c000f2c000e2c000d2c000814000714000614000114000c14000a14000810000b10000510000624000a2400052400080c00070c00060c00010c00050c00040c0 5 18 14 (.X 10 0x1445410c45410151400151001435411035410150c0000005245481012140 17 12 0 (.L 42 0x182c02d06010106000102c06074012c74012d160100740000004500c4403134416012c10532c16132c10134400132c04544c12d44c10144c04c150150d0412cd0410015000013400012c00116005110413510412d10414c14416014414c24416024414da44161a44100144001a44001108004c44168c44108c44100c440 11 24) (.X 21 0x2065c15465c10465c10065c11805c10405c10085c00065c00155c00170002015c11815c15415c10015c10015c00535c10174c05d14c10134404cc44100c440 5 23 34 (.L 16 0x8140215141008540202541008140545081202141542141002140081141001140217141557141057141097141017140 5 8) (.L 20 0x80c02150c15442010081002151010085402005411005410c05410001000000c05450011050010c50015401410155c00001405455c1017141017140 3 8))) (.L 17 0xa2402922410122400000040150c00c454101228028c48155210100c480012100305481285481105481245481312141012140 9 10)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_10_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 10 9 :=
  ⟨6, 0x862176215729963583218635, 0, 0x541095040, 0x0, (.L 11 0x50801410810010800400810000400050400000800050800010800051000040c0 2 5), by decide +kernel⟩

private theorem c1m4_1m34_1m4_10_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 10 9 :=
  ⟨6, 0x862157297621963583218635, 0, 0x541095040, 0x0, (.L 11 0x50401420410020400400810021400020000020400050400000400050c00040c0 1 5), by decide +kernel⟩

private theorem c1m4_1m34_1m4_10_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 10 10 :=
  ⟨35, 0x472476315731473106381731073017305620732086207620962186218635732157291638a62146207621632087240622a7291729a72407310729a638a6200623a63583219635, 2, 0x54109504030808c31454945519e, 0xa8021000, (.X 167 0x9620101620010840109020159020101c18071e18101e1800000051894011094011827814091c13493810102004092013503813423813883011c14010102400093402090811890814422414022413422413832014020412550810550813950810025400022400023805410812410813810813890c131b7013081011c62412431011c31010100400424013196c101930065830140b08109654140b70178b70110318124e5416576010020400400815532410532413932410090c00080c000e0c00060c00040c00102400103400070c00091000061000040c00022c00102c001e2c00094c001d1c30137400181020185c001c2c001c30001c6c001f4c001a5c001b7030196c00207c302180001338001e2c001034000f68200f34000e34001108000240000254000258001058001558001988001484000278001c78002180001f4c00154c00094c00022c001c2c00102c001e2c00097400137400020400100400150400130400092000196c001c6c000200000100001960001a5c00195c00185c00193000083000183000173000091c00011c000238001038001540201558201538000938001438001338001238000138000838000c38000918000c18000718001134000234001034000934000c34000f34000e34000910000810000c10000610000b2800090c00080c00070c00060c00050c00040c0 14 12 12 (.L 31 0x1c1807101810101801874010101c04041c10071001c610100610019c10101c10010870101c20001c18020c70118c70110c70101c30071030101030001c20030840110840171020101020040220100220000004401430050e30100c380 6 28) (.L 3 0xc34034e30100c380 13 12)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_10_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 10 10 :=
  ⟨37, 0x5731472407240622b635b6384731762107307320173017310623b621a6215729862107319621732176208620b6201729b724763106388635562046208724072916386320a63583219635, 2, 0x54109504030c80c18954d11514a, 0xb8021000, (.X 208 0x38c5c18173014450c101c1400050c070a1410ca14100a14000000538d5c101730080d3015cd3015cd4c14d25c118c38128d1415cd1410110c00d54410173402823418023415c23411023410c25410c22412540815540813540810025400025000023405410815010813410814c14810920410120400424815510413454c10965c13565c13525815e17017101810110c00c944100944045d2410925013544810544810094400020404412410890410090400402410a05c118d44114d44151134149134159134105134141a7011994411594410150c008b5410cb5415e18014d838115838135838118d64114d64141b68155d50145d50172128101814001838001360001918001914001c1800173400194c30194400064400054400113400217000212800218000215c000248001748001758001258001448001e44002170001c68000b54001a70301b6800145c201448201458201474001814001834001360001838000538000e34000f3820103c00247830242c002170002128001c28000b2400236c000b08000a08000908000b54002188000950000250001550001c40001b4000218000028000097400157400147400101800191800215c00025c00205c001f60001360001914001314000614001814000248001448001748000638001838000538000900001020001544001444001e44001d44001944000644000544001244001c68001b68001068000210001934001334000634001834000534000e3400113400025800175800125800115800090400020400150400140400130400120400000400110400103c00063c000630000e30000d30000b0c000a0c00090c00072020070c00020c00060c00050c00040c0 12 32 11 (.L 9 0x110c00c64410064400060c04491810c9181009180000045020300 3 17) (.L 27 0x1c1407171410171401535c10135c05ce4c10133804c538100538015c38101c38038c70101c14001c30014670138670130670101c1807171810065c001c30018c5c138c5c17173010173005e0301020300 5 28)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_11_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 11 9 :=
  ⟨6, 0x163887246320963597248635, 1, 0x24108904030108c100, 0x9802, (.L 11 0x40c00c01010001000000050011010020400000400011000000c00050c00040c0 3 4), by decide +kernel⟩

private theorem c1m4_1m34_1m4_11_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 11 9 :=
  ⟨7, 0xa6351638872463209635a7248635, 1, 0x24108904030118c100, 0xa802, (.L 13 0x31000c0101004000000005001101042181006080002040003140003100001100003000001000 4 3), by decide +kernel⟩

private theorem c1m4_1m34_1m4_11_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 11 10 :=
  ⟨15, 0x17299621a621862157297621062207240730173047247320a635a7249635, 0, 0x241089040, 0x0, (.L 28 0xc38038130100c04030d04100d04004234104034104230130808100d08000d30000230000204000c38000138000d00000100000220000c20000620000b34200b30200b24000a2400081c00051830050c00040c0 14 12), by decide +kernel⟩

private theorem c1m4_1m34_1m4_11_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 11 10 :=
  ⟨7, 0xb635972416386320a635b7249635, 1, 0x24108904030118c140, 0xb902, (.L 13 0x50c00c01410050000000050011410421810050400060800010800050c00040c0001000003000 3 5), by decide +kernel⟩

private theorem c1m4_1m34_1m4_12_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 12 9 :=
  ⟨33, 0x173086205731762076319638562046207320472417319620972407309635063863201638872447314729862173215729863576210623172907290731932106228321, 2, 0x60109804031448c3885453d5111, 0x98021000, (.L 185 0x131004c21010021001030810020c00950c10150c00c45410151001135410135405544c101310001350054e4c110e4c150e4c10133804c23810023800135003940815540814c250100250009250101250000004400e20020938100938038b24100b3803942c148b50100b5005540812c25014825010131004d110100444000000511244110548150548100250001214054508110508150508148214138a2410850c12463810021400811413c114114b0810022c00812c114b04100b0400011402c00411400410c41410092002072413984c138528100a1412ca1411465412872c12472c10000400020412c204154610125c20118c24138c2415460c161d3810814c14c144100248008148155438100004000b0400120400014400013c000e3000091800063800065400061400061000063000060c000a3800160c300a5800130400133800021400014400013c000d30000654001514001510000a14000a34000a1c00081c001360001d6000204c30206000000800002c00022c000028000b28001f54201d7c000b24000a24000248000b48001304000004000204001204001d38001838000a38001f38000938000638000970001e34301e70001d68000654000e54001c2000066c00196820194000185c000a14000614000e14001514000a34000a58000558000610000e10001510000510000e5000155000055000134400124400014400013c00103c000930000e30000d30000b1c000a1c00091c00081c00020c00060c00050c00040c0 4 19), by decide +kernel⟩

private theorem c1m4_1m34_1m4_12_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 12 9 :=
  ⟨34, 0xa321462097245620a6350638073107294731a62086200623a6380730762047241730732017291731632016385731763186358621872457297321a7247621932106228321, 2, 0x60109804030474c1c954f31569c, 0xa8021000, (.L 192 0x1468052168102168069b84101b8408586c10186c06da6010186806946010146006045010146800141006075016875011075010141c05211c10211c00141006048411c484152110102110085d10101d1000000440091c02431c10070c02481c10c81c10081c01df2016048417611010087c02017c101468051c68101c68000000502110060f84110f8411c50c10c41c184f6c101f0407cf04110f74184f68170f6817423c10423c13c17013da6c17015013c130101d3c03e17411d05010213c05018413c18410023c03c10811c46013c80810210400428414131c100f0402053c10453c11cf1410210400028400028420022000812011480410080402000411400410000400420016d66013d66016966011432010213c001d8408427410d610101d08008174101858000f58001a5800161000160c001b5800183c001868001858000714000f14000e6c30053800176020135c001d04000004000804001c0400013000141c00191400131c001378001340001404001c04000130001150301140000b64300b2800050c001d84000284001b84000200000220000920000020001470002078200d8000181c00131c00183c00023c001b3c00073c00077c000f7c001868001b68000768000f68001378001d04001404000204000004001c04001858001b58000f58001a58001914000014000814000714000f14001810000710000f1000161000135c00075c001654001440001340000740001240001140000f38000538000d30000130000928000b2800090c00080c00070c00060c00050c00040c0 26 20), by decide +kernel⟩

private theorem c1m4_1m34_1m4_12_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 12 10 :=
  ⟨35, 0x47245620972473204620632076208620862117308724a72476211731863557295731763116380638a63507300729a638a62017290623a6210731962173214731a32106229321, 2, 0x60109804031738c61454941530f, 0xa8021000, (.X 182 0x3805c12971c13875c10170000015c100c34034f30100f3000000053093c10170405c90415c938100e2403091c12891c13872410472410075c01c95c11c91810072401c12413c124100e00000538125a1c12414011801c12401c10050800811411050412450410050410050400090400070001000411400412400411c100161728160910100424118c2412566811020411135010144c04d15011161412561416193412535815164c165c6012444c100100004200171f64100e00000238100e0801c13810813811c13413c13410813411882812482810051c104714128830100724000c20000620000920000704001004000f04000e04000504000100000c28000a24000a20000620001834000d04001934001b28201c6c000704000714000e14000768001810001518300454001934301f64001870002170001f70001e84201e74001a1c201a1420166800042400040c00134400120c30124400073800185c00183000227c001870002170001f70001458001810001610001880001780001f64001c64001074001e74000c18000714000e1400161400041400186c001c6c001828001728000c2800045400164c00044c000768001668000f34001934000708000e08000408000508001824001724000c24001624000424000624000a24001524001324001444001344001244000704001004000f04000e04000d04000204000c20000b20000620000a2000092000070000040000060000050000020000010000040c0 4 24 18 (.L 35 0xc3403473010073003061c10071801ca18100628018c28100c28030d28100a34029734101734000c3405d83413183412983410183403426010180806200810200800878010078000173408171c12971c13475c10075c01ce5c100e5c0000044018500504601018100 13 12) (.L 3 0x18040044601018100 1 24)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_12_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 12 10 :=
  ⟨35, 0x462047247320b638173163201638862157315729473147291730073076217631063886355620b6359621b32106230731b620762017297321b724862007298724a32106229321, 2, 0x6010980403063cc0d1548715112, 0xb8021000, (.X 196 0x3cd1812863410151005521010121000000051084812883411083411883c13482c13c22010063403c818134818171720149720121408120e34100808020f0812017015c170121b3814991c12014811c14816414815c14814916410194406534415490c100f20020d3c10083402013410595c10080405072016c72010472013872010c81c11d444105464145464100f3403c234154234150e0810023400023420023800813813413810140400190400013800015c05000411c00416400413800415c00410083400010000013405020411c20416420413820410020415c20413420410875c10075c10815414815410c628120c28110c2811d46c125654100f0800813c128c2c12c420126058100830000c2c000c10000a20000a30000a1000052820091400090c00085c000f0400150c000940001b38000764001404001438001444000170000138000100000148001654000a3000075c00070c000c2c00185c000154000a20001420002240201d88001b3820146c00141c00081c001b1c000a18000818000958001408000808000708001464001364000764000264000f04000204000980001654301680002180000a30001f30000830001e2c300778000760001d70000170001438001b38000738000238001400000700000200001900000100000e0000082c000c2c001a6030136800091400085c00075c00025c00195c00185c00005c000954001654000154000148001548001444001344001244000940000f34000234000e34000b34000a10000810000c10000b10000a0c00090c00080c00070c00060c00050c00040c0 3 7 14 (.L 3 0x120c04870c10070c0 3 18) (.L 31 0x1510054d10100d10010b34100b34034a2c100a2c02c428100a10011528100a5402865410065400151002835411835411035410150c054d0c100654000d0c054d1812863410c634100634034f18100f1800000440110c04470c10070c0 4 21)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_13_3 : Ce 10 17 2 6 281029710476850 Gc1m4_1m34_1m4 13 9 :=
  ⟨32, 0x96384620863557299620072476315731473117308620963586211638062207309621063856200731762106230729732117311729732076204724972487246320, 2, 0x4200104054649524e30250c05d, 0x10009802, (.X 162 0x23c03d40810025000000047400413c00410404414050410401411402814402812820010010811804811034810120c04800c12803812403814501410454011054010426c15000811820014850c149640100a2411933c114404128110118110130918118b4c10022812cf4415113c14113c148e4012862012462012c81814c818141138101b28000a14000a08000a04000a24000a10000c2800092000073030081c00081800014000004400113800003c000c28000a00000a24000a20000a18001720000f18000f4c00124400144400114000113c000418001b2800000400003c00000c00185c301960000b44000b3c00133c200b4c00156c20151000114000164000011000043400040c001b28001f28000c28001214001b08000a08001d00001e34201e00000a00001200000500000200000050001d64000b70001244000544000044001444001b04001504000a04000504000204000004001168001258001640300558000c24000a24000024000124001960000b2000092000172000124000054000114000164000081c001510000510000110001010000b3c00003c00143c00113c000b4c00084c000f4c001238000038001138001038000f38000434000c18000b18000a1800021800001800011800091800081800071800041800050c00000c00040c0 8 17 12 (.L 44 0x1218000004400938039024100940040f2410093c024c3c100c3c030a3c100a3c03ce28100a38039028100a40029b40101b4006c24010024000094006c140128140108140124140100140040f0410024000013c040f0810423c10023c03063c12863c10863c12463c100f1804911813d118118b44100b4400111802c8441188441011200 6 18) (.L 40 0x1118001018044418140418101118000418045218141218111218101218000004400938039024100940041124101124024144100940045004124140145010101010041110100140041104104544110544100544001104001110014a44104a44110a44100a440011240011180288441248441188441011200 6 17)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_13_1 : Ce 11 529 2 6 281098429953586 Gc1m4_1m34_1m4 13 9 :=
  ⟨33, 0x46204731573186357631862117317321572976210724a6210638a635062216380730472417307320a638073156200729a6207620862017290623a724972487246320, 2, 0x420010405454552543034cc05d, 0x1000a802, (.X 144 0x150c05530c10130c00000047400415400415032415021010514811114811cd44115b54104d4011cd4015020c14c20c11576c10055c05da1410432011411c11011c11404410404411004415d96814d25410403411003411420011020015000814c00812c914155240135048141250100108100510000010000b1000091000040800081000051c00011c000710000620200718000554000054000728001448001348001148001548001004000110000810000004000054002028200080000010001a5c00195c000728001048001448001548000e40300e34000734001234000710000d10000408000b10000568000500000074000044000504000004000564001a2c301a64001b5400005400197c00005000105000155000008000004c00154c00052c000524000124000b24001e7c301e70001d70000120001b54201b5c00055c001a5c00195c00185c00051c00101c00011c001148001048001648001548001448001348000034001134001034000134000f34000e34000734000510000110000c10000b1000091000081000072800050c00010c00090c00080c0001180007180005080000080001080004080003080 9 21 10 (.L 31 0xb2402552c10152c02c45410151005541010141005101010101001084010102002034010100c02014011014010c14010100404150410015400100c00435414150c10152400150c02c55412455411055410c5541005540149541015240 9 11) (.L 33 0x74804851c10051c00054801d11414911411c54410054400000440142405102410102402414014901c10101c04121c101004041204104d4811cd4810014800074800123400444811c4481344481012100109481010240009480415241495241015240 18 7)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_13_2 : Ce 11 273 2 6 281098429953586 Gc1m4_1m34_1m4 13 10 :=
  ⟨33, 0x4620063557298621a6200724063856205731862086354731872417307620472407317621732117310623072973201729073076311638a6210622a635a72497246320, 2, 0x420010405491952da3020cc516, 0x1000a802, (.X 165 0x2821c10070800021401c30811430810020c00000042005015805015027013002812402815062812c068125d14114004128004150610104610130610140b24128b24150018104018130018124018124f7413ce24174e24150a2011c82813020012c20012420012800810c008100108128108100230129250121100128810128c2c101400000150129404101a2012046812041410c414120a44101430001030000030000230000c2c000c28000c24000c7000103000144800177020125c00142000081c000524000d40300e34000e24001948001d14000014000044000810000710000610001a1000040c000510001228000e5400072800140000080000206420200000081c000f38001408000008000708000e34001404000004000204001d14200f74000e74001430001030000030001f30000230000018000718000f78000014001d14000614001470000270000c70000868000068000810000710001b10000610000510001a1000194800144800185430076000142c00102c00002c00022c000c2c00084400004400145c00125c000058000758000e54001428000828000028001320301328000728000228000128000628000428001228000b28001128001024000024000f24000724000e24000224000d24000c24000b24000a2400080c00000c00070c00060c00050c00040c0 9 5 9 (.L 55 0x624000004401a2c06882c10082c02052c10052c02d014101014040c14100c14014330100c0c00c830100c0c03060c12451810c518100614018a14100830031c2010087007022010080800082c00942013142017142012d420101420020450100528050a1011442810141000042805011012811010011001050410080800011400052802050810421412821410021400062404091410891413091412c9141185241005240 9 6) (.L 26 0xa24028724100724000a2401c624128624100624000004401a2c06882c10082c02052c10082c02cc2011c428100830000428020430128c10100830000c1002053011053013091412c9141005240 9 10)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_13_0 : Ce 12 1297 2 6 281167149430322 Gc1m4_1m34_1m4 13 10 :=
  ⟨31, 0x47318621572973211731762186357631573107310623b638b6201730872407291729b72447247620732006381638b621b6350730b7290622a72497246320, 2, 0x4200104054e2153c930d18c418, 0x1000b802, (.X 163 0x70801c608100734008d1811c634100634000000439d1c14066014091814080c128f38128d3c110c2c14082413c82414002013c020138020138f5411823412c23412823410c234141114140a44140d4812431410031412850c12d00812900814002813c028138028134028114a0011800812800810c00813c200138200134200175b38165b3810100000014016d974100108110a3011831c11431c16470c101448001454001a54301b68001b3800073800000c001b7800101400051000111400090c00080c00070c00060c00050c00076400190c001678301758000c2c001114301128000528000b28000a10000a0c00010000000c00070c001b74000920001b78001454001d1c001b68001b64001d1c201d64001c6400076400103c00153c000918000718001818001004001b38001538001a38001938000f38001034000f34000e3400185c00091400111400175800102c000d2c000c2c00144c00154c000b4c001008000f08000108000e08000d08000b08001048001448000f48000e48000d48000b48001348001028000828000f28000e28000d28000c28001128000528000b28000228001000000800000f00000600000100000e00000d00000500000200000a00000710000c10000510000b10000a1000090c00080c00070c00060c00050c00000c00040c0 3 14 11 (.L 28 0xa0c00ce28100e28000e0c02883810c83810083800000440093c02453c100f1401433c100f0c03c00c10c500100f1403d01410101410101401434010100c000a0c040d0c128d0c100d0c03ce0c134e0c100e0c0 3 10) (.L 81 0x151001145410151001125410141001125015544810145405135415154c10154c00144804d25415154810154804875411075410151c054f1c101548054f4810073c000f4801c53c14853c100f1401493c10093c00000455131010131004d210101210010548100548048d1414cb10148b10100b1001072c10072c02ca1c100f14000d1403d01413501414901410101401434010072801c328140a0c10100c000a0c04020c12820c10020c00c70810072c000708000728000d1402cd1c108d1c148d1c128d1c114734100734000748054e1c13ce1c134e1c148e1c12033813990c10073800190c02033811c338164e0c100e0c0 4 21)), by decide +kernel⟩

private theorem c1m4_1m34_1m4_f0 : Ce 10 257 2 6 281029710476850 Gc1m4_1m34_1m4 14 0 :=
  ⟨36, 0x862157299729573193218635963807317631962006230729862006220638963517301638473176219621472917318321972473215620572463207620462017290730872473204724, 7, 0x6167d858c54c51531e24b5092de30b58c0960162405855444956152621c9387, 0x980c980a980b9806540910005405, (.X 277 0x96c06e02412456c100980024580101b1400201406d11418111416d12418112410112400111402474411474410111c044e1c10073800000051810c108a40159b44141b4411db44151b4410c80810078801db8810c12011103c14192c13ce2814186410c100140a30178a3013e238145b7815871416c71414190815930411060013507812907815872416c72415472415834c13d08816196811196815920010120002520411520412014810014812474811474810074812dc3414046017181011062010d34812450017d650140a1016442812c428108428114920168b0811021810460814950c10d65416997012d970140f5817cf5815163c10d63c140a34110800108800101a6400116400096400196c00196000192c001908001934000d2c001c64001c34001c2c000308000d70300d28000b28000428000228001c6400106400191c00196000193400191000192800162400161c00166c00167800165400165000161400160c00164c001648001164001138001128001180000810000808001a64001a60001a1000163c000f10001b88002044301b8000165000176820065c000610000608000604000600000700001644001640001140001624000920001a64001c6400161c00111c00091c00191c00233c20108c00166c00116c00106c00096c00196c00076c001a60001c6000106000196000163c00103c000f7c001678001178001078001b78001654000954000754001b54000f54001138000f38001088001b88000f88000e88001684000918000818001c34001034001180001b80001030001f30001e30001a2c00112c001c2c00102c00192c000d2c00065c001650001150000750001b50000f50001f50001e50001614000914000814000524200714001b14001974001a10001c10001010000810001910001b10001810000610000d10000b1000160c00080c00150c00060c001a08001008000808001908001808000608000b0800170800040800160400090400080400060400050400030400020400034c00130c30014c001648000948000748000f48001548001448000548000348000148001348001128001028000f28000e28000d28000c28000b280004280002280009000008000007000006000005000004000003000002000001000 4 15 30 (.X 18 0x6445816585016440c10185000180c050f6010cf60101608058f0810161000141000040c06043c10843c158f10150f1010cf10100f100 0 18 21 (.L 59 0x1614000008501614025158115158101644001624045958125958159524100954025954159444101150045950101164058764144764154764150764100964059b64125b6411db64155b64151b6410191c00196c00195400195001d66416d66415566415166416445016446c151b10101b1000141006d61015161010161005831010166400195405836415436411190c10190c00040c06580c11180c10180c00d5601018540000045004480100481012000 5 22) (.L 62 0x141000040c05081010c81010081000141002121015121010d21012044810044800000440185405436016025410180c00150806020c15430810030800d60810860c10160800060c00865810d61811880c10880c10080c00885815162010d62010161801895810162000162402055810000840161402405812005811805811405810805812415812015811815811415810815810015812000c11800c10800c15830010160405920410160000030000404815920010d2001012000 4 20)) (.X 41 0x68b3c150f2c10180c00d56010185400000456045415561014961011105812905810164000163400162c00162804045816445813445812c45812845812c450158f34158f28100f34000f2c000f2800161000151000141000044806843c17043c16043c13443c12c43c12843c158f10154f10150f10148f10100f100 11 13 29 (.L 65 0x1e08079008101008001e08040c08178c08100c08009930101930000c08000c28041630165630179630109630129630101630031f5810001850167c05947c101f5007cc50100c50059e30151e30100014401e30030a78101140058b40144b40108b40158a64130a64101928058a2c158b28164b28101178001e2800102c000b28044b78140b78108b78128b78141e2c129e2c101e2c00001050160800000c500b50050f2c101664058d6410193400162c000f2c058b34164b34158d2c13cd2c100d2c0 2 30) (.L 31 0xf0c00d83c10183c061c3c101c3c03da70101a70071868101a60060368101a0c068b0c10180c000b0c06820c16020c12c20c10030800cf08100f08000b0c068b3c108b3c10cf2c100f2c03d42c100b50000010401e2c078d2c100d2c0 3 15))), by decide +kernel⟩

private theorem c1m4_1m34_1m4_14_3 : Ce 11 513 2 7 105181132916530 Gc1m4_1m34_1m4 14 5 :=
  ⟨3, 0x582497354824, 0, 0x48108f040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_14_1 : Ce 12 1057 2 8 122846601844786 Gc1m4_1m34_1m4 14 5 :=
  ⟨3, 0x5924a8354924, 0, 0x48108f040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_14_2 : Ce 12 1041 2 8 122846601844786 Gc1m4_1m34_1m4 14 6 :=
  ⟨3, 0x6924a8355924, 0, 0x541092040, 0x0, (.L 5 0x1000042001001080001000002000 0 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_14_0 : Ce 13 2129 2 9 140512070773042 Gc1m4_1m34_1m4 14 6 :=
  ⟨3, 0x6a24b9355a24, 0, 0x541092040, 0x0, (.L 8 0x2000081001001080001000040081042001001080002000 0 2), by decide +kernel⟩

private theorem c1m4_1m34_1m4_15_3 : Ce 11 17 2 7 105181132916530 Gc1m4_1m34_1m4 15 10 :=
  ⟨8, 0x87206720472017387320a72068719720, 0, 0x84109e040, 0x0, (.L 11 0x400420010020000020400000400000820001c00071800051820050c00040c0 1 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_15_1 : Ce 12 1041 2 7 105249852393266 Gc1m4_1m34_1m4 15 10 :=
  ⟨8, 0x87206720472073201738a72068719720, 0, 0x84109e040, 0x0, (.L 11 0x10800400810010000010800000800000820001c00061c00051820051000040c0 2 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_15_2 : Ce 12 529 2 7 105249852393266 Gc1m4_1m34_1m4 15 11 :=
  ⟨9, 0x972087206720472017387320b7206871a720, 0, 0x9010a1040, 0x0, (.L 12 0x10800400810010000010800000800080020080820081c00061c00051820050c00040c0 2 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_15_0 : Ce 13 2577 2 7 105318571870002 Gc1m4_1m34_1m4 15 11 :=
  ⟨9, 0x972087206720472017387320b7206871a720, 0, 0x9010a1040, 0x0, (.L 16 0x800810010010000010800420010400810010000010800000800080020080820081c00061c00051820050c00040c0 2 0), by decide +kernel⟩

private theorem c1m4_1m34_1m4_16_3 : Ce 11 17 2 7 105181132916530 Gc1m4_1m34_1m4 16 10 :=
  ⟨6, 0x87216829a721a82497219824, 0, 0x7c309c040, 0x0, (.L 11 0x20400400810020400830410030800000800030400000400010c2005040005100 1 2), by decide +kernel⟩

private theorem c1m4_1m34_1m4_16_1 : Ce 12 1041 2 7 105249852393266 Gc1m4_1m34_1m4 16 10 :=
  ⟨6, 0x68298721a721a82497219824, 0, 0x7c309c040, 0x0, (.L 11 0x10800400810010800830410030400010000030800000800010c2001100005100 2 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_16_2 : Ce 12 529 2 7 105249852393266 Gc1m4_1m34_1m4 16 11 :=
  ⟨7, 0x972187216829b721b824a721a824, 0, 0x88309f040, 0x0, (.L 12 0x10800400810010800830410000400010c00000800030800060420060c2006140005100 2 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_16_0 : Ce 13 2577 2 7 105318571870002 Gc1m4_1m34_1m4 16 11 :=
  ⟨7, 0x972168298721b721b824a721a824, 0, 0x88309f040, 0x0, (.L 18 0x10c00400c10000c00c10010000400420010020400000c00830410010c10020000000400020c00010c00060420060c2006100005100 3 1), by decide +kernel⟩

private theorem c1m4_1m34_1m4_f1 : Ce 11 529 2 7 105181132916530 Gc1m4_1m34_1m4 17 0 :=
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

lemma Vv_s : ∀ g < 3, ∀ s : Bool, (s = true ↔ Vv (4 * g + 0 + (if s = true then 1 else 0)) = 1) ∧
    (s = false ↔ Vv (4 * g + 2 + (if s = true then 1 else 0)) = 1) := by decide +kernel

theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro n N hn d b K W bd rev tri anti isl fit gr i j hij hj hi full x y hxy hc
  obtain ⟨ha, hb⟩ := hi
  have e : Env n N d b i j x y := by
    refine ⟨bd, rev, tri, anti, isl, fit, hij, hj, full, hxy, fun s k p h1 h2 h3 h4 h5 => ?_⟩
    obtain ⟨u, v⟩ := hc s k p h1 h2 h3 h4 h5
    have q := Vv_s (if k < i then 0 else if k < j then 1 else 2) (by split_ifs <;> omega) s
    exact ⟨fun h => (u h).trans q.1, fun h => (v h).trans q.2⟩
  rcases (show n = j + 3 ∨ n = j + 4 ∨ j + 5 ≤ n by omega) with hd | hd | hd
  · exact c1m4_1m34_0 e ha hb hd
  · exact c1m4_12m4_1 e ha hb hd
  · exact c1m4_1m34_1m4 e ha hb hd

end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1.H4 :=
  OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R1_H2_R5_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4.sol
