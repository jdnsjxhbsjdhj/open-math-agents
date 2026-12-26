import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
Separated center-position opposite pairs (a, a + 2) and (a + 1, e - 1) cannot coexist when
e = a + 5 or e = a + 6, e < n - 1, and only (true, a, a + 2, e) is empty, for all n >= 10.

Uniform in n via eleven 2-endpoint contracted layouts (5 for e = c + 3, 6 for e = c + 4),
each refuted by a compact kernel-checked propagation and SAC-chain certificate with P <= 104.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2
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

structure Cf (P U D : ℕ) (df im : ℕ → ℕ → Bool) (ex : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (rm₀ : ℕ) (Z : ℕ → ℕ → ℕ → Bool) (m : ℕ → ℕ) (R : ℕ → ℕ → Prop) : Prop where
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
  rl : ∀ a b t p q s, a < P → b < P → p < P → q < P → t < 37 → s < 37 →
    R a b → R p q → ex a b t p q s = true → Z a b t = true → Z p q s = true
  i0 : ∀ p, p < P → rm₀.testBit (8 * p + m p) = false

def rd (st i j : ℕ) : ℕ := Nat.land (Nat.shiftRight st (5120 * i + 40 * j)) FT
def wr (st i j x : ℕ) : ℕ := Nat.lor st (Nat.shiftLeft x (5120 * i + 40 * j))

lemma rd_tb (st i j t : ℕ) : (rd st i j).testBit t = true ↔ t < 37 ∧ st.testBit (5120 * i + 40 * j + t) = true := by
  rw [rd, land_tb, shr_tb, FT_tb, Bool.and_eq_true, decide_eq_true_eq, and_comm]

lemma wr_tb {st i j x p q t : ℕ} (hj : j < 128) (hq : q < 128) (hx : ∀ s, x.testBit s = true → s < 37)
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
    · cases x.testBit k <;> simp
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
variable {P U D : ℕ} {df im : ℕ → ℕ → Bool} {ex : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool}
  {rm₀ : ℕ} {Z : ℕ → ℕ → ℕ → Bool} {m : ℕ → ℕ} {R : ℕ → ℕ → Prop}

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

lemma oC_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 128) {i j st rm : ℕ} {k : ℕ → ℕ → Bool} (hi : i < P) (hj : j < P)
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

lemma oT_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 128) {i j l st rm : ℕ} (hi : i < P) (hj : j < P) (hl : l < P)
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

def f2 (c : ℕ) : ℕ := Nat.land c 3
def f7 (c a : ℕ) : ℕ := Nat.land (Nat.shiftRight c a) 127

/-- One step of a certificate, 24 bits. -/
def stp (P U D : ℕ) (df im : ℕ → ℕ → Bool) (c st rm : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  (fun o i j l => Nat.blt i P && (Nat.blt j P && (
    bif Nat.beq o 0 then df i j && oC U D i j st rm k else
    bif Nat.beq o 1 then Nat.blt l P && (df i j && (df j l && (df i l && k (oT i j l st) rm))) else
    bif Nat.beq o 2 then im j i && (Nat.beq (Nat.land (w8 rm j) 15) 15 && k st (aw rm i 15)) else
    im i j && (Nat.beq (Nat.land (w8 rm j) 240) 240 && k st (aw rm i 240)))))
  (f2 c) (f7 c 2) (f7 c 9) (f7 c 16)

lemma mask_lt (x n s : ℕ) (hx : x < 2 ^ n) (h : x.testBit s = true) : s < n := by
  by_contra g
  rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.mp g)))] at h
  cases h

lemma t15 : ∀ c < 8, (15 : ℕ).testBit c = decide (c < 4) := by decide
lemma t240 : ∀ c < 8, (240 : ℕ).testBit c = decide (4 ≤ c) := by decide

lemma stp_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 128) {c st rm : ℕ} {k : ℕ → ℕ → Bool}
    (S : Snd P R Z m st rm) (h : stp P U D df im c st rm k = true) :
    ∃ st' rm', Snd P R Z m st' rm' ∧ k st' rm' = true := by
  unfold stp at h
  generalize f2 c = o at h
  generalize f7 c 2 = i at h
  generalize f7 c 9 = j at h
  generalize f7 c 16 = l at h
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

lemma run_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 128) {k : ℕ → ℕ → Bool} : ∀ (n c st rm : ℕ),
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


lemma t255 (s : ℕ) : (255 : ℕ).testBit s = decide (s < 8) := by
  have : (255 : ℕ) = 2 ^ 8 - 1 := by norm_num
  rw [this, Nat.testBit_two_pow_sub_one]

inductive Tr
  | L (n c i j : ℕ) : Tr
  | LM (n c i : ℕ) : Tr
  | M (n c i mask : ℕ) (a b : Tr) : Tr
  | R (n c a b t p q s : ℕ) (next : Tr) : Tr

def ck (P U D : ℕ) (df im : ℕ → ℕ → Bool) (ex : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : Tr → ℕ → ℕ → Bool
  | .L n c i j, st, rm => run P U D df im n c st rm fun st _ =>
      Nat.blt i P && (Nat.blt j P && (df i j && !Nat.beq (Nat.land (rd st i j) (rd st j i)) 0))
  | .LM n c i, st, rm => run P U D df im n c st rm fun _ rm =>
      Nat.blt i P && Nat.beq (w8 rm i) 255
  | .M n c i mask a b, st, rm => run P U D df im n c st rm fun st rm =>
      Nat.blt i P && (Nat.blt mask 256 &&
        (ck P U D df im ex a st (aw rm i mask) && ck P U D df im ex b st (aw rm i (Nat.xor 255 mask))))
  | .R n c a b t p q s next, st, rm => run P U D df im n c st rm fun st rm =>
      Nat.blt a P && (Nat.blt b P && (Nat.blt p P && (Nat.blt q P &&
        (Nat.blt t 37 && (Nat.blt s 37 && (df a b && (df p q &&
          (b1 (rd st a b) t && (ex a b t p q s && ck P U D df im ex next (wr st p q (Nat.shiftLeft 1 s)) rm)))))))))

lemma bit_tb {t s : ℕ} (h : (Nat.shiftLeft 1 t).testBit s = true) : s = t := by
  rw [shl_tb, one_tb, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h; omega

lemma ck_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 128) : ∀ (T : Tr) (st rm : ℕ),
    Snd P R Z m st rm → ck P U D df im ex T st rm = true → False := by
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
  | LM n c i =>
    intro st rm S h
    obtain ⟨st', rm', S', h'⟩ := run_ok C hP _ _ _ _ S h
    rw [Bool.and_eq_true, Nat.blt_eq] at h'
    have h1 := w8_tb (S'.2 i h'.1)
    rw [Nat.eq_of_beq_eq_true h'.2, t255, decide_eq_true (C.mb i)] at h1
    cases h1
  | M n c i mask a b ha hb =>
    intro st rm S h
    obtain ⟨st', rm', S', h'⟩ := run_ok C hP _ _ _ _ S h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨_hi, hmask, h1, h2⟩ := h'
    cases hm : mask.testBit (m i) with
    | false =>
      refine ha _ _ ⟨S'.1, fun p hp => aw_tb (C.mb p) (fun s => mask_lt mask 8 s hmask) (S'.2 p hp) ?_⟩ h1
      rintro rfl; exact hm
    | true =>
      have hx : ∀ s, (Nat.xor 255 mask).testBit s = true → s < 8 := by
        intro s hs
        rw [xor_tb, t255] at hs
        by_contra g
        rw [decide_eq_false g, Bool.false_xor] at hs
        exact g (mask_lt mask 8 s hmask hs)
      refine hb _ _ ⟨S'.1, fun p hp => aw_tb (C.mb p) hx (S'.2 p hp) ?_⟩ h2
      rintro rfl
      rw [xor_tb, t255, decide_eq_true (C.mb p), hm]; rfl
  | R n c a b t p q s next ih =>
    intro st rm S h
    obtain ⟨st', rm', S', h'⟩ := run_ok C hP _ _ _ _ S h
    simp only [Bool.and_eq_true, Nat.blt_eq] at h'
    obtain ⟨ha, hb, hp, hq, ht, hs, hab, hpq, hbit, hex, hnext⟩ := h'
    rw [b1_tb] at hbit
    have hrab := C.dr _ _ ha hb hab
    have hrpq := C.dr _ _ hp hq hpq
    have hzab := S'.1 a b ha hb hrab t hbit
    have hzpq := C.rl a b t p q s ha hb hp hq ht hs hrab hrpq hex hzab
    refine ih _ _ ⟨fun u v hu hv huv w hw => ?_, S'.2⟩ hnext
    rcases wr_tb (by omega) (by omega) (fun s' hs' => by rw [bit_tb hs']; exact hs) hw with hw' | ⟨rfl, rfl, hw'⟩
    · exact S'.1 u v hu hv huv w hw'
    · rw [bit_tb hw']; exact hzpq
end run

def cd (Q p : ℕ) : ℕ := Nat.land (Nat.shiftRight Q (16 * p)) 65535
def ei (q a : ℕ) : ℕ := Nat.land (Nat.shiftRight q a) 15
def hs (a : ℕ) : ℕ := Nat.land (Nat.shiftLeft FT a) FT

lemma hs_tb {a t : ℕ} (ht : t < 37) : (hs a).testBit t = decide (a ≤ t) := by
  rw [hs, land_tb, shl_tb, FT_tb, FT_tb]
  by_cases h : a ≤ t
  · simp [h]; omega
  · simp [h]

def p1 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 4 + 3 + 2 * (c % 2) else 3 * ei q 4 + 2 + c % 2
def p2 (q c : ℕ) : ℕ := bif b1 q 1 then 3 * ei q 8 + 3 + 2 * (c / 2 % 2) else 3 * ei q 8 + 2 + c / 2 % 2
def p3 (q c : ℕ) : ℕ := bif b1 q 1 then 1 else 3 * ei q 12 + 2 + c / 4 % 2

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
      cases h : g k
      · simp [h, ih]
      · rw [cond_true, lor_tb, shl_tb, one_tb]; simp
    · have e : decide (k < n + 1) = decide (k < n) := decide_eq_decide.mpr (by omega)
      rw [e]
      cases h : g n
      · exact ih
      · rw [cond_true, lor_tb, ih, shl_tb, one_tb]
        by_cases c' : k < n
        · simp [show ¬ k ≥ n by omega]
        · simp [show k - n ≠ 0 by omega, c']

def sf (Z f : ℕ) (t : ℕ) : Bool := Nat.blt t (3 * Z) && (Nat.beq t 0 || (!Nat.beq (t % 3) 0 || b1 f (t / 3 - 1)))
def SL (Z f : ℕ) : ℕ := bits (sf Z f) 36

def aj (S a b : ℕ) : Bool := Nat.beq (a + 2) b && (Nat.beq (a % 3) 0 && !b1 S a)


def bad (S q c : ℕ) : Bool :=
  bif b1 q 1 then Nat.ble 4 c || (Nat.beq (ei q 4 + 1) (ei q 8) && Nat.beq c 1) else
  ((aj S (p1 q c) (p2 q c) || aj S (p2 q c) (p1 q c)) || ((aj S (p1 q c) (p3 q c) || aj S (p3 q c) (p1 q c)) ||
    (aj S (p2 q c) (p3 q c) || aj S (p3 q c) (p2 q c))))

def M1 : ℕ := bits (fun t => !Nat.beq (t % 3) 2) 37
def M2 : ℕ := bits (fun t => Nat.beq (t % 3) 2 || Nat.blt t 2) 37
def mk (q : ℕ) : ℕ := bif b1 q 1 then M2 else M1

def df (Q p q : ℕ) : Bool :=
  !Nat.beq (Nat.land (Nat.land (Nat.xor (wd (cd Q p) 0) (wd (cd Q q) 0)) (mk (cd Q p))) (mk (cd Q q))) 0

lemma mk_tb {q c t : ℕ} (_hc : c < 8) (h : (mk q).testBit t = true) : t < 37 ∧ (wd q c).testBit t = (wd q 0).testBit t := by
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


def im (Z A E Q p q : ℕ) : Bool := (fun a b =>
  !b1 a 1 && (!b1 b 1 && (Bool.xor (b1 a 0) (!b1 b 0) && (Nat.beq (ei a 4) (ei b 4) &&
    (Nat.beq (ei a 8) (ei b 8) && (Nat.blt (ei a 4) (ei a 8) && (Nat.blt (ei a 8) Z &&
      (Nat.ble (ei a 12) (ei b 12) && (Nat.blt (ei b 12) Z &&
        ((Nat.blt (ei a 4) (ei a 12) || Nat.blt (ei b 12) (ei a 4)) &&
          ((Nat.blt (ei a 8) (ei a 12) || Nat.blt (ei b 12) (ei a 8)) &&
            (!b1 a 0 ||
              ((!(Nat.beq (ei a 4) A && Nat.beq (ei a 8) (A + 2)) || (Nat.blt (ei b 12) E || Nat.blt E (ei a 12))) &&
               ((!(Nat.beq (ei a 4) A && Nat.beq (ei a 8) E) || (Nat.blt (ei b 12) (A + 2) || Nat.blt (A + 2) (ei a 12))) &&
                (!(Nat.beq (ei a 4) (A + 2) && Nat.beq (ei a 8) E) || (Nat.blt (ei b 12) A || Nat.blt A (ei a 12)))))))))))))))))
  (cd Q p) (cd Q q)

def wn1 (A x : ℕ) : Bool := (Nat.beq x A || Nat.beq x (A + 1)) || (Nat.beq x (A + 2) || Nat.beq x (A + 3))
def wn2 (A E x : ℕ) : Bool := (Nat.beq x (A + 1) || Nat.beq x (A + 2)) || (Nat.beq x (E - 1) || Nat.beq x E)

def nx (A E q : ℕ) : Bool :=
  !(b1 q 0 && ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) (A + 2) && Nat.beq (ei q 12) E)) ||
    ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) (A + 2))) ||
      (Nat.beq (ei q 4) (A + 2) && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) A)))))

def okc (Z A E q : ℕ) : Bool :=
  bif b1 q 1 then (Nat.beq (ei q 4) A && Nat.beq (ei q 8) (A + 2)) || (Nat.beq (ei q 4) (A + 1) && Nat.beq (ei q 8) (E - 1)) else
  Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) &&
      (((wn1 A (ei q 4) && wn1 A (ei q 8)) || (wn2 A E (ei q 4) && wn2 A E (ei q 8))) && nx A E q)))))

def ckA (Z f A E P Q : ℕ) (T : Tr) : Bool :=
  Nat.ble P 128 && (allb P (fun p => okc Z A E (cd Q p)) &&
  frc (SL Z f) fun S => frc (tab (fun k => us S (wd (cd Q (k / 8)) (k % 8))) (8 * P)) fun U =>
  frc (tab (fun k => us S (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)) fun D =>
  frc (bits (fun k => bad S (cd Q (k / 8)) (k % 8)) (8 * P)) fun rm =>
    ck P U D (df Q) (im Z A E Q) (fun _ _ _ _ _ _ => false) T 0 rm)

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

lemma ps_c (e r : ℕ) (hr : r < 3) (_he : e < Z) : ps n Z κ (3 * e + 1 + r) = 2 * κ e + 1 + r := by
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
  · rw [ps_top Y (by omega)] at h1
    rw [ps_top Y (by omega)] at h2
    omega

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

def Wc (n : ℕ) (f : ℕ → Bool) (s : Bool) (u v k : ℕ) : Prop :=
  f 0 = s ∧ ∀ m ≤ n - 1, f (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))

lemma dl {a b c d : ℕ} (h : a < b ↔ c < d) : decide (a < b) = decide (c < d) := decide_eq_decide.mpr h
lemma dd {a b c d : ℕ} (h : a ≤ b ↔ c < d) : decide (a ≤ b) = decide (c < d) := decide_eq_decide.mpr h

lemma fill {n : ℕ} {s : Bool} {u v k : ℕ} {f : ℕ → Bool}
    (h : Wc n f s u v k) (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    {q : ℕ} (hq : q < n - 1) (h1 : q ≠ u) (h2 : q ≠ v) (h3 : q ≠ k) :
    f (2 * q + 2) = f (2 * q + 1) := by
  have e : f (2 * q + 3) = f (2 * q + 1) := by
    rw [show 2 * q + 3 = 2 * (q + 1) + 1 by ring, h.2 (q + 1) (by omega), h.2 q (by omega),
      dl (show u < q + 1 ↔ u < q by omega), dl (show v < q + 1 ↔ v < q by omega),
      dl (show k < q + 1 ↔ k < q by omega)]
  by_contra hne
  exact hne ((isl (2 * q + 1) (Ne.symm hne)).trans e)

def lt (f : ℕ → Bool) (t : ℕ) : ℕ := (f (t + 1) == f t).toNat

lemma lt_lt (f : ℕ → Bool) (t : ℕ) : lt f t < 2 := by
  unfold lt; cases (f (t + 1) == f t) <;> decide

lemma lt_eq (f : ℕ → Bool) (t : ℕ) : f (t + 1) = (f t ^^ decide (lt f t = 0)) := by
  unfold lt; cases f (t + 1) <;> cases f t <;> rfl

lemma lt_one (f : ℕ → Bool) (t : ℕ) : lt f t = 1 ↔ f (t + 1) = f t := by
  unfold lt; cases f (t + 1) <;> cases f t <;> simp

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
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) :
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
    by rw [P3]; exact C3, ?_, fun _ => ⟨h, by rw [← l3]; omega⟩⟩
  rw [bad, h0, cond_false, P1, P2, P3]
  rw [aj_no Y C1 C2 C3 D (by omega) (by omega) isl, aj_no Y C2 C1 C3 D.p1 (by omega) (by omega) isl,
    aj_no Y C1 C3 C2 D.p2 (by omega) (by omega) isl, aj_no Y C3 C1 C2 D.p2.p1 (by omega) (by omega) isl,
    aj_no Y C2 C3 C1 D.p1.p2 (by omega) (by omega) isl, aj_no Y C3 C2 C1 D.p2.p1.p2 (by omega) (by omega) isl]
  rfl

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
  have Dorig := D
  refine ⟨g1 + 2 * g2, by omega, by rw [P1, P2, P3, one, E1, E2]; exact D, by rw [P1]; exact ⟨by omega, by omega, by omega⟩,
    by rw [P2]; exact ⟨by omega, by omega, by omega⟩, by rw [P3]; exact ⟨by omega, by omega, by omega⟩, ?_, fun h => ?_⟩
  · rw [bad, h0, cond_true, Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · cases r : Nat.ble 4 (g1 + 2 * g2) with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true r; omega
    · by_contra hadj
      rw [Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hadj
      have hj_eq : j = i + 1 := by rw [← k2, ← hadj.1, k1']
      have hg1 : g1 = 1 := by omega
      have hg2 : g2 = 0 := by omega
      exact Dorig.no isl (by omega) (by omega) (by omega) (by omega) (by omega)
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

lemma differ (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true) {x y : Fin N} (h : x ≠ y) :
    ∃ t < 2 * n - 1, b x t ≠ b y t ∧ b x (t + 1) ≠ b y (t + 1) := by
  have key : ∀ x y : Fin N, x ≠ y → d x y < 2 * n - 1 →
      ∃ t < 2 * n - 1, b x t ≠ b y t ∧ b x (t + 1) ≠ b y (t + 1) := by
    intro x y h hk
    obtain ⟨f1, f2⟩ := fit x y h
    obtain ⟨g1, g2⟩ := fit y x h.symm
    have e : d y x = d x y + (2 * n - 1) := by
      rcases rev x y h with r | r
      · omega
      · exact r.symm
    rw [e, anti] at g1
    rw [e, show d x y + (2 * n - 1) + 1 = d x y + 1 + (2 * n - 1) by ring, anti] at g2
    refine ⟨_, hk, ?_, ?_⟩
    · rw [f1]; intro c; rw [← c] at g1; simp at g1
    · rw [f2]; intro c; rw [← c] at g2; simp at g2
  by_cases hk : d x y < 2 * n - 1
  · exact key x y h hk
  · have := rev x y h
    have := bd x y h
    have := bd y x h.symm
    obtain ⟨t, ht, a, c⟩ := key y x h.symm (by omega)
    exact ⟨t, ht, a.symm, c.symm⟩

lemma step (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v k : ℕ} {x y : Fin N}
    (hx : Wc n (b x) s u v k) (hy : Wc n (b y) s u v (k + 1))
    (hk : k + 1 < n - 1) (h1 : u ≠ k) (h2 : u ≠ k + 1) (h3 : v ≠ k)
    (h4 : v ≠ k + 1) (hh : b x (2 * k + 2) = b x (2 * k + 1)) : b y (2 * k + 4) = b y (2 * k + 3) := by
  have odd : ∀ m ≤ n - 1, m ≠ k + 1 → b x (2 * m + 1) = b y (2 * m + 1) := by
    intro m hm hne
    rw [hx.2 m hm, hy.2 m hm, dl (show k < m ↔ k + 1 < m by omega)]
  have nk : b x (2 * k + 3) = !(b y (2 * k + 3)) := by
    rw [show 2 * k + 3 = 2 * (k + 1) + 1 by ring, hx.2 _ (by omega), hy.2 _ (by omega),
      decide_eq_true (show k < k + 1 by omega), decide_eq_false (show ¬ k + 1 < k + 1 by omega)]
    cases s <;> cases decide (u < k + 1) <;> cases decide (v < k + 1) <;> rfl
  have hne : x ≠ y := by
    rintro rfl
    cases h : b x (2 * k + 3) <;> rw [h] at nk <;> simp at nk
  have fy := fill hy (isl y) (q := k) (by omega) (Ne.symm h1) (Ne.symm h3) (by omega)
  have fx := fill hx (isl x) (q := k + 1) (by omega) (Ne.symm h2) (Ne.symm h4) (by omega)
  obtain ⟨t, ht, d1, d2⟩ := differ bd rev anti fit hne
  have : t = 2 * k + 2 ∨ t = 2 * k + 3 := by
    rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
    · by_cases c : q = k + 1
      · left; omega
      · exact absurd (odd q (by omega) c) d2
    · by_cases c : q = k + 1
      · right; omega
      · exact absurd (odd q (by omega) c) d1
  rcases this with rfl | rfl
  · exact absurd (by rw [hh, fy]; exact odd k (by omega) (by omega)) d1
  · rw [show 2 * k + 3 + 1 = 2 * (k + 1) + 2 by ring, fx, show 2 * (k + 1) + 1 = 2 * k + 3 by ring, nk] at d2
    rw [show 2 * (k + 1) + 2 = 2 * k + 4 by ring] at d2
    revert d2
    cases b y (2 * k + 3) <;> cases b y (2 * k + 4) <;> simp

lemma chain (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v k H : ℕ}
    (full : ∀ m, k ≤ m → m < H → m < n - 1 → m ≠ u → m ≠ v → ∃ x, Wc n (b x) s u v m)
    (_huv : u < v) (_hv : v < n - 1) {x : Fin N} (hx : Wc n (b x) s u v k)
    (hh : b x (2 * k + 2) = b x (2 * k + 1)) : ∀ (j : ℕ) (y : Fin N), k + j ≤ H → k + j < n - 1 → (u < k ∨ k + j < u) →
    (v < k ∨ k + j < v) → Wc n (b y) s u v (k + j) → b y (2 * (k + j) + 2) = b y (2 * (k + j) + 1) := by
  intro j
  induction j with
  | zero =>
    intro y _ _ _ _ hy
    have : x = y := by
      by_contra hne
      obtain ⟨t, _, a1, a2⟩ := differ bd rev anti fit hne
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


lemma nx_ok {n Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) {a e A E q : ℕ} (hAE : A + 4 < E) (hE : E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (A + 2) = a + 2 ∧ κ (A + 3) = a + 3)
    (kE : κ (E - 1) = e - 1 ∧ κ E = e)
    (h : nx A E q = true) (h48 : ei q 4 < ei q 8) (h8 : ei q 8 < Z) (h12 : ei q 12 < Z)
    (n1 : ei q 12 ≠ ei q 4) (n2 : ei q 12 ≠ ei q 8) :
    ¬ (b1 q 0 = true ∧ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ) = {a, a + 2, e}) := by
  have iq : ∀ {c c' : ℕ}, c < Z → c' < Z → κ c = κ c' → c = c' := by
    intro c c' c1 c2 c3; by_contra g; exact Y.ne c1 c2 g c3
  rintro ⟨hs, heq⟩
  have mem : ∀ z ∈ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ), z = a ∨ z = a + 2 ∨ z = e := by
    intro z hz; rw [heq] at hz; simpa using hz
  have m1 := mem (κ (ei q 4)) (by simp)
  have m2 := mem (κ (ei q 8)) (by simp)
  have m3 := mem (κ (ei q 12)) (by simp)
  have e1 : ei q 4 = A ∨ ei q 4 = A + 2 ∨ ei q 4 = E := by
    rcases m1 with m1 | m1 | m1
    · exact Or.inl (iq (by omega) (by omega) (m1.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq (by omega) (by omega) (m1.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq (by omega) hE (m1.trans kE.2.symm)))
  have e2 : ei q 8 = A ∨ ei q 8 = A + 2 ∨ ei q 8 = E := by
    rcases m2 with m2 | m2 | m2
    · exact Or.inl (iq h8 (by omega) (m2.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h8 (by omega) (m2.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq h8 hE (m2.trans kE.2.symm)))
  have e3 : ei q 12 = A ∨ ei q 12 = A + 2 ∨ ei q 12 = E := by
    rcases m3 with m3 | m3 | m3
    · exact Or.inl (iq h12 (by omega) (m3.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h12 (by omega) (m3.trans kA.2.2.1.symm)))
    · exact Or.inr (Or.inr (iq h12 hE (m3.trans kE.2.symm)))
  unfold nx at h
  rw [hs, Bool.true_and, Bool.not_eq_true'] at h
  refine Bool.eq_false_iff.mp h ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;> rcases e3 with e3 | e3 | e3 <;> omega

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
    {a e : ℕ} (hae : a + 4 < e) (he : e < n - 1)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 2 - 1, a + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 2, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 2 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 2 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a + 2 - 1 < m) ^^ decide (e - 1 < m)))
    {A E : ℕ} (hAE : A + 4 < E) (hE : E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (A + 2) = a + 2 ∧ κ (A + 3) = a + 3)
    (kE : κ (E - 1) = e - 1 ∧ κ E = e)
    {P Q : ℕ} {T : Tr} (h : ckA Z f A E P Q T = true) : False := by
  have wnk : ∀ e1 e2, ((wn1 A e1 && wn1 A e2) || (wn2 A E e1 && wn2 A E e2)) = true →
      ({κ e1, κ e2} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 2 + 1} ∨
      ({κ e1, κ e2} : Finset ℕ) ⊆ {a + 2 - 1, a + 2 - 1 + 1, e - 1, e - 1 + 1} := by
    intro e1 e2 hw
    simp only [Bool.or_eq_true, Bool.and_eq_true, wn1, wn2, Nat.beq_eq] at hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · rcases h1 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.1, kA.2.1, kA.2.2.1, kA.2.2.2]
      · rcases h2 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.1, kA.2.1, kA.2.2.1, kA.2.2.2]
    · right
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      have q1 : a + 2 - 1 = a + 1 := by omega
      have q3 : e - 1 + 1 = e := by omega
      rcases hz with rfl | rfl
      · rcases h1 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.2.1, kA.2.2.1, kE.1, kE.2, q1, q3]
      · rcases h2 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.2.1, kA.2.2.1, kE.1, kE.2, q1, q3]
  have ex : ∀ r, okc Z A E r = true → ∃ z m, Mm n Z (SL Z f) κ r (b z) m := by
    intro r hr
    unfold okc at hr
    cases t1 : b1 r 1 with
    | true =>
      rw [t1, cond_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at hr
      rcases hr with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
        cases t0 : b1 r 0 with
        | true =>
          exact ⟨x, mm_x Y (i := a) (j := a + 2) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x) (anti x 0)⟩
        | false =>
          exact ⟨y, mm_x Y (i := a) (j := a + 2) t1 (by omega) (by omega) (by rw [hr1]; exact kA.1)
            (by rw [hr1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1) (by rw [hr2]; exact kA.2.2.2)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y) (anti y 0)⟩
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy'
        cases t0 : b1 r 0 with
        | true =>
          exact ⟨x', mm_x Y (i := a + 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kA.2.1)
            (by rw [hr1]; exact kA.2.2.1) (by rw [hr2]; exact kE.1)
            (by rw [hr2, show E - 1 + 1 = E by omega, kE.2]; omega)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).1
              simp only [show a + 2 - 1 = a + 1 by omega] at h'
              rw [t0, h']; simp) (isl x') (anti x' 0)⟩
        | false =>
          exact ⟨y', mm_x Y (i := a + 1) (j := e - 1) t1 (by omega) (by omega) (by rw [hr1]; exact kA.2.1)
            (by rw [hr1]; exact kA.2.2.1) (by rw [hr2]; exact kE.1)
            (by rw [hr2, show E - 1 + 1 = E by omega, kE.2]; omega)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by
              have h' := (hw m hm).2
              simp only [show a + 2 - 1 = a + 1 by omega] at h'
              rw [t0, h']; simp) (isl y') (anti y' 0)⟩
    | false =>
      rw [t1, cond_false] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
      have T1 := Y.top h2
      have T2 := Y.top h3
      obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4)
        (Y.ne h3 h2 h5) (wnk _ _ h6) (nx_ok Y hAE hE kA kE h7 h1 h2 h3 h4 h5)
      exact ⟨z, mm_std Y t1 (by omega) h2 h3 (by omega) h4 h5 hz (isl z)⟩
  rw [ckA, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨hP, hQ, h⟩ := h
  have hQ := allb_spec hQ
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
  have slot : ∀ e₀ < 2 * n - 1, ∃ e < 36, ps n Z κ e ≤ e₀ ∧ e₀ < ps n Z κ (e + 1) := by
    intro e₀ he
    by_contra g
    have : ∀ e, e ≤ 36 → ps n Z κ e ≤ e₀ := by
      intro e
      induction e with
      | zero => intro _; rw [ps_0]; omega
      | succ e ih =>
        intro h
        have ih' := ih (by omega)
        by_contra hlt
        exact g ⟨e, by omega, ih', by omega⟩
    have := this 36 le_rfl
    omega
  have dm : ∀ u, (8 * u + m u) / 8 = u ∧ (8 * u + m u) % 8 = m u := by
    intro u; have := m8 u; constructor <;> omega
  have main_fl : ∀ u v, u < P → v < P → pt u ≠ pt v → d (pt u) (pt v) < 2 * n - 1 → ∃ e < 36,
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
    ?_ hP T _ _ ?_ h
  · refine ⟨m8, ?_, fun u v h => h.symm, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
      · obtain ⟨e, he, a, b, c⟩ := main_fl u v hu hv hne hd
        exact ⟨e, he, Or.inl ⟨a, b, c⟩⟩
      · have r := rev _ _ hne
        have r1 := bd _ _ hne
        have r2 := bd _ _ hne.symm
        obtain ⟨e, he, a, b, c⟩ := main_fl v u hv hu hne.symm (by omega)
        refine ⟨e, he, Or.inr ⟨fun t ht => ?_, c, b⟩⟩
        rw [Zo_rev (rev _ _ hne.symm) r2 r1, a t ht, ← decide_not]
        exact decide_eq_decide.mpr (by omega)
    · intro u v hu hv hi h4
      simp only [im, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hi
      obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12⟩ := hi
      have i3 : b1 (cd Q u) 0 = b1 (cd Q v) 0 := by
        revert i3; cases b1 (cd Q u) 0 <;> cases b1 (cd Q v) 0 <;> decide
      obtain ⟨w1, l1⟩ := (M u hu).im i1
      obtain ⟨w2, l2⟩ := (M v hv).im i2
      rw [l1] at h4
      rw [l2]
      rw [← i4, ← i5, ← i3] at w2
      have m3 : κ (ei (cd Q u) 12) ≤ κ (ei (cd Q v) 12) := by
        rcases Nat.eq_or_lt_of_le i8 with eq | lt
        · rw [eq]
        · exact (Y.inj lt i9).le
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le m3
      rw [hr] at w2 ⊢
      have t1 := Y.top i9
      have t2 := Y.top i7
      have hu_ok := hQ u hu
      unfold okc at hu_ok
      rw [i1, cond_false] at hu_ok
      simp only [Bool.and_eq_true] at hu_ok
      have hwn := wnk _ _ hu_ok.2.2.2.2.2.1
      refine chain bd rev anti isl fit (fun k g1 g2 h1 h2 h3 => full _ _ _ k (Y.inj i6 i7) (by omega) h1 h2 h3 hwn ?_)
        (Y.inj i6 i7) (by omega) w1 h4 r _ le_rfl (by omega) ?_ ?_ w2
      · rintro ⟨hs, hset⟩
        have iq : ∀ {c c' : ℕ}, c < Z → c' < Z → κ c = κ c' → c = c' := by
          intro c c' c1 c2 c3; by_contra g; exact Y.ne c1 c2 g c3
        rcases i12 with i12 | ⟨c12, c14, c24⟩
        · rw [hs] at i12; cases i12
        · have u_mem : κ (ei (cd Q u) 4) ∈ ({a, a + 2, e} : Finset ℕ) := by rw [← hset]; simp
          have v_mem : κ (ei (cd Q u) 8) ∈ ({a, a + 2, e} : Finset ℕ) := by rw [← hset]; simp
          have k_mem : k ∈ ({a, a + 2, e} : Finset ℕ) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at u_mem v_mem k_mem
          have eu : ei (cd Q u) 4 = A ∨ ei (cd Q u) 4 = A + 2 ∨ ei (cd Q u) 4 = E := by
            rcases u_mem with h' | h' | h'
            · exact Or.inl (iq (by omega) (by omega) (h'.trans kA.1.symm))
            · exact Or.inr (Or.inl (iq (by omega) (by omega) (h'.trans kA.2.2.1.symm)))
            · exact Or.inr (Or.inr (iq (by omega) hE (h'.trans kE.2.symm)))
          have ev : ei (cd Q u) 8 = A ∨ ei (cd Q u) 8 = A + 2 ∨ ei (cd Q u) 8 = E := by
            rcases v_mem with h' | h' | h'
            · exact Or.inl (iq i7 (by omega) (h'.trans kA.1.symm))
            · exact Or.inr (Or.inl (iq i7 (by omega) (h'.trans kA.2.2.1.symm)))
            · exact Or.inr (Or.inr (iq i7 hE (h'.trans kE.2.symm)))
          rcases eu with eu | eu | eu <;> rcases ev with ev | ev | ev
          · omega
          · rcases c12 with hne | (hlt | hgt)
            · simp [eu, ev] at hne
            · have : κ (ei (cd Q v) 12) < e := by rw [← kE.2]; exact Y.inj hlt hE
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = a + 2 := by rw [ev]; exact kA.2.2.1
              omega
            · have : e < κ (ei (cd Q u) 12) := by rw [← kE.2]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = a + 2 := by rw [ev]; exact kA.2.2.1
              omega
          · rcases c14 with hne | (hlt | hgt)
            · simp [eu, ev] at hne
            · have : κ (ei (cd Q v) 12) < a + 2 := by rw [← kA.2.2.1]; exact Y.inj hlt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
            · have : a + 2 < κ (ei (cd Q u) 12) := by rw [← kA.2.2.1]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = a := by rw [eu]; exact kA.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
          · omega
          · omega
          · rcases c24 with hne | (hlt | hgt)
            · simp [eu, ev] at hne
            · have : κ (ei (cd Q v) 12) < a := by rw [← kA.1]; exact Y.inj hlt (by omega)
              have hku : κ (ei (cd Q u) 4) = a + 2 := by rw [eu]; exact kA.2.2.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
            · have : a < κ (ei (cd Q u) 12) := by rw [← kA.1]; exact Y.inj hgt (by omega)
              have hku : κ (ei (cd Q u) 4) = a + 2 := by rw [eu]; exact kA.2.2.1
              have hkv : κ (ei (cd Q u) 8) = e := by rw [ev]; exact kE.2
              omega
          · omega
          · omega
          · omega
      · rw [← hr]
        rcases i10 with i10 | i10
        · exact Or.inl (Y.inj i10 (by omega))
        · exact Or.inr (Y.inj i10 (by omega))
      · rw [← hr]
        rcases i11 with i11 | i11
        · exact Or.inl (Y.inj i11 (by omega))
        · exact Or.inr (Y.inj i11 (by omega))
    · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hex; cases hex
    · intro u hu
      rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]
  · refine ⟨fun p q _ _ _ t ht => ?_, fun u hu => ?_⟩
    · have := ((rd_tb _ _ _ _).mp ht).2
      rw [Nat.zero_testBit] at this; cases this
    · rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]

end close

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


lemma lay_of {n Z f : ℕ} {l : List ℕ} (hl : l.length = Z) (h : 0 < Z ∧ Z ≤ 12) (g : Gd l f) (h0 : l.getD 0 0 = 0)
    (h1 : l.getD (Z - 1) 0 + 2 = n) : Lay n Z f (fun e => l.getD e 0) :=
  ⟨h.1, h.2, h0, h1, fun e he => Gd_ok l f g e (hl.symm ▸ he)⟩

def Q_G21_L0_R2 : ℕ := 0x742154217321432175116511741154117311531143117211521142113211730153014301420132015101410131012101752065207420542073205320432075106510741054107310531043105210421073005300430072005200420032004100310021000412041302020203
def T_G21_L0_R2 : Tr := (.M 0 0 0 254 (.LM 6 0xa04000804000e14000e1000141f001400 1) (.M 0 0 2 254 (.LM 22 0x100c000c0c001c20001c1800203800101c000c14000e10000a10000804002640005a04004c040056b600489a00284f0056a000488c005080004680004008002808 3) (.M 0 0 0 251 (.LM 34 0x2220111e21111c21111821001e2000223c002238002644002a4c002c57002c0800360800366400324800346e00204a00345c002e38002038001c2000182000101c000e10000804000a04000e1400162000161c001a33001a2f00223000100c002400001a00 8) (.M 0 0 1 251 (.LM 37 0x588c2c528d2c508d2c4a8d00528c0058a40058a0005cb00060b80062c300620c006a0c006acc0066b4005e0c0068d6005cbe0056b60068c8005cac0064a00056a000508c004a8c004688004478003c00003e0000447c00488c004888004c97004c93005894004608005a04004c04 35) (.M 0 0 3 253 (.LM 18 0x64a000508c0046080028080068c8004688004478002848003c00002400006ad300265200204a002640002038001c20006a0c00100c 40) (.M 0 0 30 254 (.LM 18 0x100c000c0c001c20001c1800203800101c000c14000e10000a10000804002443005a040024000056b600569c004e7c003e00003c00 3) (.M 0 0 41 239 (.LM 23 0x6a0c005e0c006acc005eb40066a8005aa8005404005a040068d6005cbe0056b60068c8005cac0064a00056a000508c004608004208004688005284004478003c000052aa 3) (.LM 25 0x3a08003608002c0800387600346e002a5a003868003460002a4c00264400303c00223c001e2400120c00620c005e0c0060c6005cbe0060b8005cb00058a40052a000509c004e78003c00 2))))))))
private lemma ok_G21_L0_R2 : ckA 8 64 0 5 54 Q_G21_L0_R2 T_G21_L0_R2 = true := by decide +kernel


def Q_G21_L1_R2 : ℕ := 0x86317631853165318431643154318621762185216521842164215421832163215321432184116411541183117311531143116211521142113211063105310431062105210421032104118630763085306530843064305430862076208520652084206420542083206320532043208410641054108310631053104310521042103210063005300430052004200320041003100522052303120313
def T_G21_L1_R2 : Tr := (.M 0 0 0 254 (.LM 12 0xe04000c04000a04000804001a1c001818001a14001810001e34001e3000243f002400 1) (.M 0 0 1 253 (.LM 64 0x36401b30411b2e4100304000366000365c003a6c003e7400407f004008004a08004a8c004670003c08004896003a7a003472004884003a6800425c00345c002e40002028001424001218091e19001e181b28410f1a190f1819090219090e0500140c00100c00101c000e04001c20001a1c001a18002038001e34001e3000284000264000263c002a53002a4f002a000054000062a80076c4003800003200007cef002c6600365000203c002c30001e30001e2400121c001818007c04000c04 16) (.M 0 0 2 254 (.LM 26 0x140c00100c002028001c20002e40002e3800345c00142400101c001218000e18000c10000804003a68008204007404007f060070ea003c77007ef00070d40078c8006ac80064ac005608003c08 3) (.M 0 0 59 254 (.LM 57 0x36401b30411b2e411b284100304000366000365c003a6c003e7400407f004008004a08004a8c00467000489600347200488400425c00345c002e4000202800140c00100c00284000203c001e3000142400101c001218000e18001810000c10000804000e04001c20001a1c002038001e3400264000263c0074040070ea002a53002a4f0070d00068c40062a0005000003800002a000054000052000062a80060a40076c40076c0003650 16) (.M 0 0 61 127 (.LM 14 0x980c00940c008a0c00860c00973200932a00891600850e00972400931c008908008500008ef40080f4 3) (.M 0 0 46 247 (.LM 54 0x36401b30411b2e411b284100284000203c001e30001810000804000e04001a1c001e3400263c002a53002a4f007404002a000070ea0070d00068c40062a0005000003800003c70003a7a003472003a6800365c00345c003040002e4000202800140c00160c00222c003044003660003a6c003e74008a0c00860c00891600850e00407f0089080085000080f4007acc0066b0005808004008003c08003650005c08 16) (.M 0 0 1 251 (.LM 57 0x80d4407ad54078d50080f0008500008908008b13008a0c00940c00952000910400860c00932a00850e007f060093180084fc008cf0007ef0007ad40078d4006ab8005cb4005aa42d68a50068a44072d53462a53460a52d00a52d54010072d4006ad00068c00062a40060a40052000054000062a80068c40070d0002a000074e70074e30026560080f40080e40068b4005aa800263c001e34001a14005c08008204007404000a040076f6 53) (.M 0 0 2 253 (.LM 19 0x940c00860c0095200087040090f80082f8007c0400820400932a00850e007f060093180084fc008cf0007ef00078d4006ab8005c080076fa 3) (.M 0 0 3 253 (.LM 38 0xe04001a1c006e04006cde006cbc002c34005e08003c0800325b006abc003c70003800003200006ad00068c00060a40052000050000054a0005aa8005cb4006ab80078d4008cf0009318003800009527003a7a003472007ad8003a6800345c002e4000202800940c00140c005c080076f6 1) (.M 0 0 61 191 (.LM 20 0x4e08004008004c9e003e82004c90004888003e74003a6c00446000366000304400222c00160c008a0c00860c00891600850e0089080085000080f4 2) (.M 0 0 62 239 (.LM 13 0x3800003200002a00003472002c6600265600345800263c002c34001e34001a1c000e04007c04 0) (.LM 46 0x7ef00078d4006ad00068c00060a40052000038000034720084fc00345c002e38001c2000100c00870b00860c00160c00222c0030440050000054a0004460005aa8004888005cb4004c90004e9b006abc005eb8004e08006cbc005e08005808006edb0066b000101c000e18000c10006e040008040087040082f8007ad8007acc007c040076fa0076f6 60))))))))))))
private lemma ok_G21_L1_R2 : ckA 9 128 1 6 77 Q_G21_L1_R2 T_G21_L1_R2 = true := by decide +kernel


def Q_G21_L2_R0 : ℕ := 0x7641754176317531653174316431543175216521642154217321632153214321164117311631153114311521064105410731063105310431052176407540763075306530743064305430752065207420642054207320632053204320174016401730163015301430152014200740064005400730063005300430052004200632063304220423
def T_G21_L2_R0 : Tr := (.M 0 0 0 254 (.LM 17 0xe04000c04000a0400080400201f001e1b001c17001a13002c40002a3c002c38002a34003258003254003467003668003600 1) (.M 0 0 1 253 (.LM 62 0x4468224069223e69223a6900447c004068003e6800344c00164e00160c00180c00283300365000406c0044800046880046080058080064b30070c8007ae00082f400850400840c00100c002223002e4400345c00120c0024270070dc006ed00068b4003868003048004cb6003a70003a68003660004c00003a000036000058ac0056a0005000005ea30068bc0040000076d000407c003e78003668003464003c54003254002a3c0078ef000c3e007af0004474007a04000c04 26) (.M 0 0 2 254 (.LM 24 0x180c00160c00120c00283300262f00242700365000344c00304800406c003e6800406000800c0080f8007cf00078d4006ac000448000427c0052c2004688004684005208004608 3) (.M 0 0 59 254 (.LM 68 0x4468224069223e69223a6900447c004068003e6800344c00164e00160c00180c00283300365000406c0044800046880046080058080064b30070c8007ae00082f400850400840c00120c002427003048003660003a68003668003464003254002a3400083600080400100c007a04000e0400222300201f002e44002c4000345c0032580074040074e40072dc0070dc006ed00068b4003868003864004cb6003a70004c00003a000036000058ac0056a0005000004e00005ea3005c9f0068bc0066b80076d00076cc004474 26) (.M 0 0 61 127 (.LM 6 0x840c00800c0085040080fc0082f4007ef4 3) (.M 0 0 0 253 (.LM 50 0x405c203e5d20305d00406000304800124a00120c00100c002223002e44003e5c1f2c5d003e581f405d20345d1f3c591f325900160c00262f00344c004068003e64003464003c58003258002c38000a3a004880000a04004a9000162800141c004a08000e0400201f002c400054080062ab006cc4003c58003e7b007ad800407c003e7800345c00305c002e58007a040040000076f6 23) (.LM 48 0x50be0068bc005000003600006ed0003668003464003660003258003048002c3800124a000a3a0072dc00120c000a040074e400160c00100c007404000e0400262f00222300201f00344c002e44002c4000180c002833003e68003e5c003c5800365000427c00427800406c004487004888004880004a90004a080054080062ab006cc4007ad8007a040044000076f6 47)))))))
private lemma ok_G21_L2_R0 : ckA 8 1 2 7 67 Q_G21_L2_R0 T_G21_L2_R0 = true := by decide +kernel


def Q_G21_L2_R1 : ℕ := 0x8641764165418731863176318531753165318431743164315431852175216521842164215421732163215321432117411641173116311531143115210741064107310631053104310521874086407640854075406540873086307630853075306530843074306430543027608520752065208420742064205420732063205320432017401640173016301530143015201420074006400730063005300430052004200632063304220423
def T_G21_L2_R1 : Tr := (.M 0 0 0 254 (.LM 17 0xe04000c04000a04000804001e1f001c1b001a17001813002a3c002838002a34002830003054003050003463003668003600 1) (.M 0 0 2 254 (.LM 26 0x160c00140c00120c00262f00242b00222700344c003248002e4400446800426400445c004a8800488400a00c00a13c009f300099240093000080e8004e94004e900066ea00509c006608005008 3) (.M 0 0 3 254 (.L 73 0x212c55004258004254214459223259214055213055004464004260003260004054003054002a34000a36005688000a04005aac0088040088f4005eb4005e08000e04006cf6001e1f002a3c006c08006a080078d70095100086f40086f000405400960400448700448300972800952400932000930c0087080090f80084f8007ce00046880050080046000062e2009b28009924005098006200004c00003c00009f34009f3000509c004c94004e90004a90004884003c74003a70003864004258003258002c4000104200a13c004484004280002c5400a00c00100c 21 33) (.M 0 0 41 254 (.LM 53 0xc04000804001c1b001813002838002830003050003263003a641d4a65004a64254465254265000e04001e1f002a3c003054003860008e04003a73008f18008d14008b080084fc007edc003c74003c000060de006000004c00004c94004a90004a8400488400446400426400324800144a00140c00160c00120c00262f00222700344c002e4400446800445c004a88005098004e940052a000529c004a74 1) (.M 0 0 24 254 (.LM 14 0xe04000c04000a04000804001e1f001c1b001a17001813002a3c002838002a34002830003054003050 1) (.M 0 0 33 127 (.LM 65 0xc04000804001c1b001813002838002830003050003263003a641d4a65004a6425446525426500446400324800144a00140c00160c00262f00344c000e04001e1f004468002a3c004a88004a84003054004e9400386000a20c008e04003a7300a33c009f34009b28008f18008d14008b080095040084fc0082ec007edc00529c003c74005208003c000068ee0060de006808005c08006000004c00005cb4005cb0005aa8005898004c94004a90005484004884004a74004264004c0000460000428e 1) (.M 0 0 2 253 (.L 62 0x4d8d0d008d0c0087080084f8007ce00062e20062000064000072cb007ee4003c000084fc003c74003a70003860003054002a34000a36008b08000a04008d17008f18009b0c008e040088040197114d950d4d930d4b9c0500950c009b28009b24009710009f34009d2c009c0400a33c00a13800a20c00a00c00160c00262f00344c00446800568800a80c00a94c00a74800a13c009d34009f30009b3000a52400992400930c0086f0005aac006af2009b18005cb4006a08005c08 67 77) (.M 0 0 3 253 (.LM 39 0x5e08005008005eb4005aac005098005688004688004c00004600003c00003c74003a70003860003054004254213255003254194055004054204255004254213055004464003066004064004260004060004c0000509c004c94004e90004a9000488400428000426400324800144a00305400140c 2) (.M 0 0 41 253 (.LM 11 0x160c00120c00262f00222700344c002e4400446800445c004a88004e9400529c 3) (.LM 98 0x62e2007ce0006200004c000090f8004c94004a90004884004258002c4000952300104200972800101c000e18009604000c04000a04001a17002a34004054204255004254212c55004258214459004458223259213055000e04001e1f001c1b004464002a3c00283800306600426000406000405400405000448700448300468800465c23585d00588c00585c2c448d2c4a892c3a5d0058940058742c5c952e4e952c5c752e3e75005c9c005c7c2e5e9d2e5e7d222e59009d2c005e9c004e94004a88005e7c003e74003a6800445c003a5c00345c002e4400124600a13800120c00100c00a34000a20c00160c00262f00344c004468005898005688005cb0005aac005eb8005eb4004688004484004280003258002e58003054002c54005e08005208004600 56))))))))))
private lemma ok_G21_L2_R1 : ckA 9 1 2 7 85 Q_G21_L2_R1 T_G21_L2_R1 = true := by decide +kernel


def Q_G21_L2_R2 : ℕ := 0x96417641654197318731963176319531753165319431743164315431952175216521942184216421542173216321532143211741164117311631153114311521074106410731063105310431052197408740964076409540754065409730873096307630953075306530943074306430543095207520652094207420642054207320632053204320174016401730163015301430152014200740064005400730063005300430052004200632063304220423
def T_G21_L2_R2 : Tr := (.M 0 0 0 254 (.LM 16 0xe04000c04000a0400080400201f001e1b001c17001a13002c40002a3c002c38002a34003258003254003867003800 1) (.M 0 0 1 247 (.LM 13 0x4c00004600003e0000489a00408e003a7e004880003a64004058003258002c40000e42000e04 0) (.M 0 0 2 254 (.LM 26 0x180c00160c00120c00283300262f00242700365000344c00304800446c004268004460004a8800488400a60c00a54e00a53c009f300099080084f0004e94004e90006af200509f006a08005008 3) (.M 0 0 3 254 (.L 69 0x212e5900425c00425821445d22345d214059213259004468005888004264003464004058003258002c38000a3a005cb0000a040060b8008e04008d1e0062c3008cfc0062080070fe007008006e08007cdf009b18008afc008af8009c0400973a00468b004687004683009b3000992c009914008b100097000089000080e80050080046000066ea00a134009f30005098006600004c00003e00004ea200489a003a7e00a54000a53c004e90004884003a6800425c00345c002e4400a74b001046004484004280002e5800a60c00100c 22 33) (.M 0 0 25 254 (.LM 11 0xc04000a04000804001e1b001c17001a13002a3c002c38002a34003258003254 1) (.M 0 0 33 127 (.LM 58 0xc04000804001e1b001a13002a3c002a34003254003467003c681e4a69004a6825446925426900446800344c00164e00160c00180c00283300365000446c004a88004a84004e9400529c00aa0c00a9560054a700a94800a54000a134009b0c0086f400540800940400912a006cf6003e7b0091100089040082e4006c08005e08003e000064e6005eb4005a98006400004c00005cbe00489a005cac005684004884004a7800426800460000428e 1) (.M 0 0 41 254 (.LM 33 0x4a68254469254269253c69003c68003e7b003e0000460000448e00446800326a004064004c0000489a004a8400488400428000426800344c00164e00160c00180c00120c00283300242700365000304800446c004460004a88004e9400529c004a78 26) (.M 0 0 2 253 (.L 61 0x509315009314008b100089000080e80066ea0066000068000076d30082ec003e00003a7e008904003a64003258002c38000a3a009110000a0400952700952300a114009404008e04019d1d509b155099154ea205009b1400a13400a13000a540009d1c00a94800a33800a20400ab5300a74400aa0c00a60c00180c00283300365000446c00588800b00c00af6200a54e009f4600af5800a53c00ad30009f30009914008af8005cb0006efa005ebb00a124006e08005e08 69 80) (.M 0 0 3 253 (.LM 38 0x60c60060b8005cb000588800620800500800468b005098004c00004600003e00003a7e003a640032580042582134590034581a405900405820425900425821325900446800326a004068004264004064004c00004ea200489a004e9000488400428000426800344c00164e00325800160c 49) (.M 0 0 21 254 (.LM 65 0x425c21445d212c5d00445c00425822345d22305d21405921325900446000304800124a00120c00160c00262f00344c004468005888005cb000162800141c00201f0060b8002c400062c300426400405800620800468b004687004683006a08004600006ad00068000078d70076d30084f00082ec003e00003a7e008b08008904003a64003464003258002c38000a3a009114009110000a04009523009404000e04000c04000804001e1b001a1300448400428000345c00305c002e58002a3c002a34 23) (.M 0 0 22 127 (.LM 10 0x4c00004600003e0000489a00408e003a7e004880003a64004058003258 0) (.M 0 0 23 127 (.LM 67 0x9f30009914008afc00a53c008cfc00a74b008f1b00a74400a338009c04008e04000a04001c17002c38004058204259212e5900425c21445d009b1800a13400a54000a94800ab5300aa0c00a60c00180c00283300365000446c00445c005888005cb00060b8004280009c0400973a0070fe0062c300468b004687009b3000992c008b100097000089000080e80070080062080050080046000066ea005098006600004c00003e00004ea200489a003a7e004e90004884004484003a6800425c00345c002e58002a5a 76) (.M 0 0 41 253 (.LM 11 0x180c00120c00283300242700365000304800446c004460004a88004e9400529c 3) (.LM 56 0x425c21445d212c5d21405900428000445c00405800468b0046870046830046000068000076d30082ec003e00003a7e008904003a64003258002c38000a3a009110000a04009523009404000c0422305d060e05004460003048000e1800124a00101c00120c00100c00180c00283300365000446c005888005cb00060b8000e040062c300222300201f00448400305c002e58002e44002c400062080054080052aa002a5e002a5a 23))))))))))))))
private lemma ok_G21_L2_R2 : ckA 10 257 2 7 89 Q_G21_L2_R2 T_G21_L2_R2 = true := by decide +kernel


def Q_G22_L0_R2 : ℕ := 0x85216521452153218611761185116511461145116311531182116211521183016301530143018201720152014201320161015101310121018620762085206520462045206320532086107610851065104610451083106310531043108210621052104210321083006300430082006200520042003200610051004100310021000512051302020203
def T_G22_L0_R2 : Tr := (.M 0 0 1 247 (.LM 13 0x3200002a00002000001a00002c66002256001c42001236002c44001c24002214001214000a04 0) (.M 0 0 2 254 (.LM 21 0x180c00160c00100c00283000262c002820003050002e4c00366000345c00386c003868007a0c0078f6003a730078e80074e00070d4006aa8005408003a08 3) (.M 0 0 3 254 (.LM 18 0x52000050000058a40058a0005ab3005cb4005c08005608006ab8006cac0072d80070d40076e40074e00078ec0078e8007af3007a0c 0) (.M 0 0 7 254 (.LM 50 0x2614002610130215130a11130211002614002604131215130e0500262400261c130a25130c1d130c15002618132419002418120a19002414131419122215121215002628002424002214002a4f002a4b002a47002a000052000058a40062b0001a000068c7001236002648002444001424001418000e18001214000c14000a10006804000e04000a04000804000e1b000e17000e13 5) (.M 0 0 9 254 (.LM 4 0xa04000804001214001210 1) (.M 0 0 20 254 (.LM 7 0x160c00100c00122e00282c002224002820002847 3) (.M 0 0 2 251 (.L 44 0x181e2d001e2c00203f00200000320000306600302c18282d18262d00162800142400121000080400304c00282c00262c00160c0068040062d20062b00058a400180c005200001a00001836002830002a0000285600305000366000386c00180c003c70007e0c007cfe003e7b007cf00078ec0076e40072d8006cac00303c005608003e08 11 24) (.M 0 0 3 253 (.LM 12 0x52000050000058a40058a0005cb3006ab80080d400830000850400870b00860c005c08 0) (.M 0 0 7 251 (.LM 36 0x72b8396cb9396ab9006cb80072d80072d40076e40078ec007cf0007efb007e0c00160c3966b90b0e0d006ab80066b8005cb4005ab00058a00050000052000058a40062b00068cf0068c70072cc00162800142400161c001214000e0c005c08006804000a04000804000e13 46) (.M 0 0 9 253 (.LM 4 0xa04000804001214001210 1) (.M 0 0 19 251 (.L 30 0x110a11002210000804000a04002214112415002414120c15002418122619002618131419130e1912121500261c000e0c00160c00264800244400262c002628002424001418000e18001214000c14000a1000264b00122e00122a 4 17) (.M 0 0 2 253 (.LM 73 0x1210092c11092411120c11002424002418002c10122c25122619160c11002c24002c18002618161425162e19131619002c48002c28002e1800325f00325b003200002000001c42001c28007a2800161806062d3d0e293d0629170e19130e19067a0d0a160d007a18000c14000c10000a100008040068040062d20062b00058a4005200002a00002656002e1c00261c00141c000e0c007a0c00160c00262c00405c00404c0044800048880078f6004a930078e80074e00070d4006ab8002e58002648001628001424007a1c000e18005c08004a08001a00001236 4) (.L 68 0x3966b90072b80066b8396cb9396ab93304b9335e090066bc005e080060bf006004005c08006e04006804006cde0062d20072d40066c80064c4006cbc006cb8006ab8005cb40062b0005ab00058a4005200002a0000265600424c210e4d00261c13281d00281c14421d00421c21161d00422c21062d00160c0b180d0072d80076e40078ec007cf000425000282000161c00100c000e0c007efb007e0c00180c00283000425000468400488c004c90004e9b0072cc00284c00182c00420c005c08004e08001a0000123600122e 46 57)))))))))))))
private lemma ok_G22_L0_R2 : ckA 9 128 0 6 68 Q_G22_L0_R2 T_G22_L0_R2 = true := by decide +kernel


def Q_G22_L1_R1 : ℕ := 0x863176315731563174316431543187218621762157215621842174216421542183217321632153214321841174116411541183116311531143118211721162115211421132110731063104310721062104210321041102115760476087308630763057305630843074306430872086207620572056208420742064205420832073206320532043208410741064105410831073106310531043108210721062105210421032100730063004300720062004200320041003100622062303120313
def T_G22_L1_R1 : Tr := (.M 0 0 0 254 (.LM 13 0xe04000c04000a04000804001c1c001a18001c14001a10002638002634002c4f002e58002e00 1) (.M 0 0 1 247 (.LM 19 0x480000400000360000488c00468800448400407c003e78003c74004270003a7000366800346400326000304c003838002638001c1c000e04 0) (.M 0 0 2 254 (.LM 25 0x180c00160c00120c002c30002a2c002224003e58003c54003e4400467c004478004c8c004a88004e98004e9400ae0c00af5800ad5000a94400a334009b000080e000509c007008005008 3) (.M 0 0 3 247 (.LM 15 0x62080060080052080062bc0060bc005eb8005cac00529c004e98004c8c00567c00467c003e58002c3000180c 2) (.M 0 0 19 254 (.LM 8 0xc04000a04000804001a18001c14001a10002638002634 1) (.M 0 0 31 254 (.L 15 0x1f2a41003e4000202000100c00160c00120c003e54002a2c002224002656003e5400384c003e44002a40003e73 16 31) (.M 0 0 47 191 (.L 69 0x2f4665005e8c005e642f048d2f4c65236209005e9800628c2f4a992f6295313c8d2f6265314a650062940062780046641e5ec5314e95232a650062bc00629c0046543104bd31529d31049d31528d294c8d264465233e55233c55275e09003e5400467c004678004c8c004c8800529c005298004e98004e94004c94004a88005e78004478003c54002a2c00160c00529c00b00c00ae0c00520800b15800af5800ad5400ab4800a538009d040082e40072080062080062bc0062a4005e9c004a64004464003254006008005e08005ec2 25 47) (.M 0 0 67 254 (.LM 8 0x6e00006c00006a00007cdc007ad8007cd40086f80086f4 0) (.M 0 0 78 254 (.L 648 0x517401515001512e0151240100a2e800a94400500000ad5000a2a000509c005098004e98004e94004c94004a8800447800a248002444003c4000224000202000100c00af5800ae0c00160c002a2c00100c003c54003c4000ae0c00160c00120c005488005478002224005aa8002c44002c24005cb4005cb0004c9000a25c00565800a24800584800484851485d2b58592c2e592c7449247449246e4951484900585c00485c007448006e480058480048483a00b13a00913700912c005d24005d3a00493700492c0049240049122e0100585c002e58005848004848002e4800284000282c002820002e0000265e00265a002656002652003a5000384c0056780042740042700056ab00468b004687005cb00058ac004c9000488c005800004800249b45249d352c9c01249c01009cb000a2a0009c900074902ca33924a33924a2e95148a100a2b000a2902c9b45249b45009ab0009a902ca13524a13500a2b000a0b000a29000a0902cab4524ab452cab4124ab412c05392405392caa0924aa0900aab000aa902c75552c6f55246f555598e9556ee95598dd5534b155349100ab3000aa6800aa081aa955557f3155773155760900aafc00aaec00a868559afd5578ed54306900ab3400aaf000a860186f51558135558af15576f1558aed5498dd558a0900a93000ab1400ab00246f41557f35557f31547f3155891555a911557f0155a8fd5588fd519ce95098dd519c013a98012c980100a33800ad5000ab5000ab4400ab4000a94000a34000a13400a13000ab1000a91000a8fc0098dc006e600098005597115497115596fd5496fd1888dd4474dd4c6add4c7e010097100096fc0088e80088dc0098d400886000a200007e004b6b114b6afd446ae94c6add446add4c7ed5440061519a013f9a010088dc0098d40088d4007ed4009a00009800008800007e004400dd4c76d54476d53f76d54c00d54400d53f00d54e36914e006d289c014d80014e76014d76014c76014476013f76014e74014e70014d70014d0401009ce80076d40080000076000070000050000004004e00e93b00d5409c013b9c01389c01289c01029c01009c6c009c004e00e94e006d4e82014e7201009d04009ce44e8105559d014e70e5009d00009ce0009ca02871394e9b014e9ae1009b00009ae0287f45387f35246f354d7f01549afd519afd4d7edd009afc4d98fd0098fc0082002c7541246f41246f394c7cfd2870fd3f80e15098dd4e8add4178013c6e010070a00080e0009d000098f800a0e80098dc008adc0078dc408b553f89513f89452877452c7541246f413877392877392c7539240539408b353877352c7535246f352405352c7531559d154d9d15549b11519b114b87114e8b014d88fd4c7cfd4b7cfd4c96f94c86f95576f1559ced519ced4d9ced4c9ced4e8aed448aed4c88ed3f88ed5098e94e8ae94d88e94e78e94576e9246ee95098dd4d96dd4c96dd4c74dd3c74dd4d04dd4504dd3c04dd4486d5447cd53f7cd53b00d52c3669243669541e61370061141e21559c094d9c094d8a09457809377409246e093c74013b74010274014172013c6e01386e01026e01002c24004668003e5800568c00567c005658001e20005cac00a83c00283c005eb800346000305000304c0072000034630096f80086f80086d4007cd40074d4006ed40062bc003668007408007208006208006a00005800005000004800003600003000002e00002400000400009cf0008af00082f00088ec0098e80078e80076e8009cdc0096dc0074dc0074b00076a0007490006e90006e6000aa08009a08008a08007808007608007408007208006e08007600007400007200006e00006c00009d14009b10008b1000890c008af0008aec0088ec0086e80082e4007cdc007ad80086d4007cd4008a0800871600871200af5800ad5000ab5000ab4400a94400ab4000a94000a34000ab3800a33800ab3400a93400a33400a134009d3400ab3000a93000a130009d30009b3000ab2c00a92c009b2c00992c009d14009b14009b10009910009710008b1000990c00970c00890c009d04009d00009b00008b000083000098fc0096fc0088fc0080fc0096f80088f80086f8007ef80096f400aaf0009cf0008af00082f000a2ec009cec009aec0098ec008aec0088ec007eec0078ec009ce8009ae80098e8008ae80088e80086e80078e80076e8009ce40082e4009ae00080e0007ee00076e00072e00096dc007edc007cdc0078dc0074dc0070dc007ad80096d40086d4007cd40076d40074d4006ed40062bc005eb8005cb4009cb0009ab00098b00074b0006eb0005cb0005cac0058ac005aa800a2a0007ea00076a00070a000509c005098004e98004e94004c94007490006e90005090004c9000568c00488c005488004a8800567c00547800447800427400427000586c00486c00586800486800466800366800a860006e6000346000585c00485c005658003e58002e58003c54003a5000305000384c00304c00a248005848004848002e48002c44002444003c4000284000224000a83c00303c00283c002a2c00282c002c24002224002820002020001e2000ae0c00160c00120c00100c009c08009a08008a08007808007608007408007208007008006e08006208005808005008006e00006c00006a00005800005000004800003600003000002e00000400009d37009d33009d2f 0 81) (.M 0 0 1 253 (.LM 349 0x34301a36311b2c311a16311b06311a06310c062d1bae0d1a160d00180c003430002c3000342c00340c004668003e5800568c00567c005cac005eb80062bc0062080072080082e4009d0400ae6c00360c1bbf5d1bad5d4e81055f2c6d562c6d56226d5636595636451bac0d009d0000ac6c00be5800ac5800ac4416ab5911ab594e9b0156326d5f306d5f3459553459563259562859563251553445563245009b0000be6800aa6800ac6400be6000aa581aab7d18ab7d16ab7d19ab594d7f0155306955306556286555286555305955265955304d553045009afc00be6000aa6000ac5000aa50189d7d149d59189d55149d554d98fd4e1c614e30510098fc009c6000aa4c009c38189d55139d554c7cfd4e26614e263900bf540098f8009c4c5fbd555fad5518b73913b7395fad393f89314c9b114e8b014d88fd4c7cfd4c96f94c86f95f2a69552a69561e65551e655b2661551c61193459183459550655193051561e51551e514e0251551c4d4e024d1934451834451b2c311a2a2d55bc0d56ae0d141a05131a0500ac3c00aa3c00283c00aa38002638002834002634009d14009b14009b10009d04009b0000aa6400346400346000326000345400325000305000304c00323c00303800340c00346700346300b73800b5340096f80086f8007cd4003668003664003660003658003644006a0000360000bb6c00b968007208006208006008006e0000bd7400bd7000bd54009d14009b10007cdc007cd40062bc0060bc005eb4005cb4005aa8005678005478004678003c54002a2c00ae0c002a0c00180c00160c00360000871600871200bf7800bf58009d34009b3000992c009d14009b1000990c00970c0096f800be0c00bc0c00b00c00ae0c00ac0c006e00006a00004000009d37009d33009d2f00bf7800bd7400bd7000bb6c00b96800bf5c00bf5800b15800af5800bd5400ad5400ab4800b73800ad3800ab3800a538009f3800b534009d34009b3000992c009d14009b14009b1000991000990c00970c009d04009b00008b000083000098fc0088fc0080fc0096f80086f8007ef80082e4007cdc007cd40062bc0060bc005eb8005eb4005cb4005cac005aa800568c00567c00407c005478004678003e78003c74003a7000466800366800ac6400366400346400be6000aa6000366000346000326000be58003e5800365800345800325800305800be54003c54003454002c5400ac5000aa50003250003050002c50002a5000b64c00aa4c00304c002c4c00284c00ac4400aa4400364400344400324400304400224000ac3c00aa3c00323c00283c00203c00aa38009c38003038002638001e38003834002834002634001c34003430002c30002a2c00182c001a1800be0c00bc0c00b00c00ae0c002a0c00180c00160c007208006208006008009e04009c04001a04000c04006e00006a00004000003600 12) (.M 0 0 19 253 (.LM 6 0xa04000804001c14001a10002638002634 1) (.M 0 0 47 127 (.L 37 0x23345500345400366800360000480000488c004654233e55233c55003e54004000003e8200467c004678004c8c004e98003c54002a2c00160c00529c00b00c00ae0c00520800b15800af5800ad5400ab4800a538009d040082e40072080062080062bc004668006008005ec2002656 21 35) (.M 0 0 67 253 (.LM 8 0x6e00006c00006a00007cdc007ad8007cd40086f80086f4 0) (.M 0 0 0 251 (.L 767 0x233c55004678004654004c8c004e9800529c005208007808008cf0009d1800b73800520800bb6c00780800600800bd740060bc005eb4005aa800529c004e94004c94004a88005478004478004654003c54002a2c00160c00bf7800be0c00b00c00ae0c00b15800af5800ad5400ab4800a53c009f38009d18009d140090f0528d3d4535391a91154834f100a518009068520319482a6948206952a60500a60400a74800b72000a5200090540090405b2b2152212148325548324100906419b5215a286500b4505a305100b46019b96918b9695c326100b864197b71007a64198ef5009c68007868008e6400b65400a44019916914916919911d4ea4694e92693c92695b345548325552344148324100b66800a46800926800786800b4640090640090501433215b2c695222694922693c00695a346548346548345548344100b46800906800b65800a4440092440078001a936d15936d1a91691a93491093491a93391a9321159321109321152d211023215b92594892594936595b34594934595292454892454936455234454934453c920149360100926c00b66800a46800926800925400924015352510352549846d5b36695236694936695b365949365952364549364500b66c00a46c00926c00846c0092005b946d52946d49946d42946d49945949944549840100946c0094580094440084001601291101294a006d42006d429401428c01009400008c000084004a0a01460a01420a01009c68000a001a8b3919a11d502865501e65501e51056a01050e01008a6800a05000a03c006a14000e0019b34114b34119b31d45326959286550305150303d350e15076a01008a6400a06000b250006a1c1869411469411987151986f5076ed5056ed559305100866400b260006860006850006e1c006e14187b65077cdd057cdd1874d11474d14328653d2865431e653a30513a14513a302937301d37141d35141d373015371415351415007a60007460006e60008650007a5000863c006e28006a28007c1c007c141886f51486f50a7cdd1874dd0a74dd0a74d51874d14a306d3a146143305143145143303d430e3d4330293e302943301d3e301d3e141d3e30153e14154a300100946c009460008660007c60007a60007c280074281886f90a86f91886f50a74dd4a026d431461430a614a02613a0c29370c29430a2900862800861c007418006e180086140036040030040a750d07750d05750d0a86f9076ef9056ef90774dd0674dd0574dd0774d50574d5010a6d5c14615a14615914613d1461500e613a0e61340e614a0a613a0a613530293a0e29430c293e0c293a0a2935301d3a0e193530151b3015180a05073001053001000e1400141c001414006a2800302800741c00301c008618007c180074140030140094000686f9066ef90774dd0574dd0700d5431c61431e51350c29180c293a0a293a081d37081d18081d431c193a08193708193a08153708151808153a0a114a020100863c00863800741c006a1c006a18003018001418007414007410006e1000301000a60400a404000e000002000474dd0500d5431e513a1e5143663d3a663d4364393a0a293a0a1d35081d43021d3e021d351c19181c190a1c193a08193a64153a6411181c110e0c11530e05520e05070805010a010708010086cc0074cc0086c80074c8001c18006a14003614006410000e10000a005b932952932933570d32570d498d093356e93256e90500d50400d5435ec93a5ec9435cbd3a5cbd05346d4334655c28653d28654300653d00654334613e34615a26615926613d2661501c614a1c614300613e00613d00613a00613700612334551930513d2c513d2c4d3530394302390e26293d1829181c1d4308193a08193708190e0819469415429415181c151a0815000815375611321c11071c110702110502113e8605163601113601043401007a30002c30003410000e04000a04008668007c68004668007a58003e5800a61c00a41c00a01c00681c001c1c009414007c14003014001c14001c10001c04002200009318008cf000568c00567c00a44400364400344000224000a03c00323c00283c00203c00a038009438006a38003038002638001e38001c3400b82800302800182800301c001418000e18007410006410005610001a10000c10008c04007c04000c040008040086f40074d00074c80074bc0074b8006eac0066ac0064ac005cac00346400946000345400325000305000304c00303c003038009414009e0400940400860400346700346300bf7800bd7400bb6c00b96800b15800af5800ad5400ab4800a74800b34000a53c00b73800a538009f3800b72800a52800b72400a524009d2400952400b72000b52000a52000932000b31c00a11c00911c00a518009f18009d18009518009318009d14009114008f0c008b0c009508009308008d080086f800b8f400b2f4008ef40086f40092f00090f0008cf00086e8007cdc0074dc007cd40074d4006ed400a0d00074d00086cc0074cc0086c80074c80086bc0074bc0064bc0060bc0086b80074b8005eb8005eb40086ac0074ac006eac0066ac0064ac005cac005aa800529c004e98004e94004c9400568c004c8c004a8800567c005478004678004478008668007c68004668003668008664007a6400346400b860008660007c60007a60007460006e60006a6000686000366000346000326000b658007a58003e5800365800345800b654003c54003454003254002c5400b85000b45000b250007a50006850003250003050002c5000b44c00b24c007a4c00304c002c4c00a44400364400344400a44000344000324000224000a03c00663c00323c00303c00283c00203c00a038009438006a38006438003038002638001e38001c34007a30002c30002a2c00b82800b42800b228007a28002828002628001c2800182800a61c00a41c00a01c00681c001e1c001c1c00141c008618007418001c18001418000e18009414008c14008614008414007c14006414001c14001414000e14008610007410006410005610001a10000e10000c10000a1000be0c00b00c00ae0c00180c00160c00780800600800520800a60400a404009e04009404008c04008604007c04000e04000c04000a04000804008600007c00007a00007400006e00006a00003600003400003200003000002c0000220000871600265a002656002652 21 35) (.M 0 0 3 254 (.L 65 0x1e3a3d003c3c003a3c1e203d1d1c3d003c40003a381e3e411f2a411e283d1d38391d2639003e54003c50003a4c003838003e7b003e77003e7300407c004000006e00007cdc0086f8008f0c001c14000a0400931f009524009404008c04008cf0007808007608007208008af0008aec0082e4009d18009b14009d0400a53800a33400ab4800a94400567c00ad5400ad50005cac00af58005eb8003e78003c74003a70002a4000283c00203c002638001e3800202000ae0c00100c008716002656002652 15 30) (.M 0 0 28 239 (.L 258 0x1b180100360000366800346400326000325800304c002638003630001c100018001946591b48311b2e31242c310e0e110c2e01004464004460005688004858004658002e30000e10000e04002e002b3c892b3a892b3c7524405923405917123117222507021107a60517220100486c005690005678004058002e4400a6042b3e912b3e792b3e75202259174045172c2553a405529c05528c05113e01009c0400a53800a51800a40400ab48003e0000220000ad5400567c00487c00467c004858004658003658003458003258004044003e44002c44002e24002c2400222400120c00180000b15800483000b00c00180c00160c002a2c003c54005678529f192b46892348812b4679224275243e59243e31242c310702114e8c051f480100180c002c30002c24004668004664004658003e58003e44003e3000282c009d1800569000568c00567c003a50002e4400224000203c001e38001c34000e18001c10001a10000c10008c04000e04000c0400080400a73c00a53c009d18005cac00468800467800447400427400466400446000a61c001c1c009e04009c0400940400360000468b00468700b15800ad5400ab4800a74800a54400a34000a73c00a53c00a538009f38009d34009b3000a12c00992c00952400932000911c00a518009f18009d18008f0c0096f80086f8007cdc005eb8005cac00569000568c00488c00568800468800448400488000468000567c00487c00467c004678004478003e78004474004274003e74003c7400486c00466800366800466400446400346400446000326000405c00365c004858004658004058003e58003658003458003258002e58003c54003a5000384c00304c003e44002e44002c4400224000383c00203c003838002638001e38001c34003e30002e30002c30002a2c00282c002c2400222400182400a61c001c1c000e18001a10000e10000c1000b00c00180c00160c00120c00a60400a404009e04009c04009404008c04000e04000c04000804006e00004800004000003e00003600002e0000388200387e00387a00387600265e00265a002656002652 0 27) (.M 0 0 31 251 (.L 43 0x1c1c35003834001a10000804000a04001c140038381c3a39003a381d1e39003a3c1d3c3d003c3c1e203d003c401e3e41003e401f2a411f22411e283d1d2639003e4400222400120c00160c002a2c003e78003c74003a70003e54003c50003a4c002a4000224000283c00203c002638001e38001c34003e7b003e77002656002652 13 28) (.L 59 0x234059004658004058232a5920225923445500404400222400120c00160c002a2c00445422285522425100425021265100424c002638001c100e38110038380038102348812246551c1a391c0c11003834003818001a10000c1000080400468800448400427000465400940400468b00468700952400932000911c008f0c0086f8007cdc00488c006e00004800004000003e8200568c00567c005cac005eb8004880002c54002a5000284c002c44001c34 22 35))))))))))))))))))
private lemma ok_G22_L1_R1 : ckA 9 0 1 7 96 Q_G22_L1_R1 T_G22_L1_R1 = true := by decide +kernel


def Q_G22_L1_R2 : ℕ := 0x97218721962176215721562174216421932173216321432194115411431172116211421107210621042147609730873096307630573056307430643054309720872096207620572056209420742064205420932073206320532043209410741064105410931073106310531043107210621052104210321007300630043007200620042003200410031002100622062303120313
def T_G22_L1_R2 : Tr := (.M 0 0 1 247 (.LM 14 0x4800004000003600002e0000429200388200306e00265e00427000304c00383c00263c001e20001004 0) (.M 0 0 2 254 (.LM 25 0x1a0c00180c00140c002c34002a30002428003e58003c54003e4800467c004478004c8c004a88004e98004e94008e0c008d1e00509f008d100089080084fc007ee40072d8006c08005008 3) (.M 0 0 14 239 (.LM 39 0x38101c1e111c1c11003838001e10001c101c1e390f0c110f02110e02110f1c05001e1800383c004073004000006a000070d40076e0000804003600002e0000306e00265e0078ec00304c00263c001e18000a10000c04000a04007af3007a04000e04000a04001e38001c1c001c14000c10001c04 4) (.M 0 0 19 254 (.LM 8 0xe04000c04000a04001c1c001e18001c1400263c002638 1) (.M 0 0 31 254 (.L 18 0x1f2a45003e4400222400120c001a0c00180c00140c003e54002c34002a30002428002656003e58003e5400384c003e48002a44003e73 17 31) (.M 0 0 19 253 (.LM 8 0xe04000c04000a04001c1c001e18001c1400263c002638 1) (.M 0 0 31 247 (.LM 14 0x66080062080054080064ce0060c60052aa0064c00060bc005eb400529c004e98004c8c005a7c00467c 2) (.M 0 0 48 191 (.L 45 0x23345500345400366b003600004800004692004654233e55233c55004678003e54003c54002a3000180c001a0c002c34003e58004000003e8200467c004c8c004e9800529c0054a700920c008e0c005408009126008d1e009118008d14008b0c0087000080e80074dc006e080066080064ce0064c0004668006208002e000060c600265e002656 21 35) (.M 0 0 1 251 (.LM 58 0x3e441f3c451f2445003e4800242800140c00120c002224003c441e2045003c401e3a41003a401d1e41003a3c1e3e451f2a451e28411d383d1d263d001a0c00180c002c34002a30003e58003e54003c50003a4c00383c00407f00407b004077004073004000006a000070d40076e00078ec003600007af300306e003e78003c74003a7000304c002a4400244400284000224000263c00203c001e18007a04000c04002e0000265e002656002652 17) (.M 0 0 2 251 (.L 40 0x23345500345400366b003600004800004692004654233e55233c55004678003e54003c54002a3000180c001a0c002c34003e58004000003e8200467c004c8c004e9800529c00920c008e0c009126008d1e0054a7009118008d14008b0c0087000080e80074dc004668006e08005408002e0000265e002656 21 35) (.M 0 0 14 254 (.LM 4 0xe04000a04001c1c001c14 1) (.M 0 0 21 223 (.L 30 0x233c5523345500345400366b003600004800004692004678235a79232a79004668004654005a8c005a78005eb40060bc0064c00066cb0066080062080040000060c6003e820060b8005cb0005878003e54003c54002e0000265e 21 35) (.M 0 0 31 251 (.L 35 0x1f3c451f2445003e4800242800140c00120c002224003c441e20451e3a41003a401d1e411d383d00383c1e3e451c1c3d001a0c00180c002c34002a30003e78003c74003a70003e58003e54003e4400244400224000203c003838001e38003e7b003e77003e73002656 17 31) (.M 0 0 48 127 (.LM 5 0x64ce0064c00066080062080060c6 51) (.M 0 0 29 254 (.LM 84 0x3e441f3c451f2445003e4800242800140c00120c002224003c441e3e451f2a451e2045003e54003c401f44551e284100180c002a30004454003c502228552242511e425100425022467d2144792246552126511e3a4100468800448400465400488f00488b00480000360000306e00424c00304c003a4000263c001e141d1e411d383d0f381500383c003814213a4d1c1c3d1c0e15001a0c002c34003e58000e14000a04005a8c005a7c000e04005eb400381c001c1c0060bc00467c004478003e78004274003c74003a70002a50003a4c00284c002a4400244400284000224000203c003838001e38000e04004000002e00003e82003a7300265e 17) (.M 0 0 15 191 (.LM 73 0x3e3c1f5a3d1f243d005a7c003e4800242800140c00120c002224003c44005a3c1e20452d3c3d1e263d003c4c003c401e444d1e3a411e2841003c5000444c003a401e4251223a4d1d1e411d263d00180c002a30003c54005a78004250003a4c2d467921447921265122424d1d424d1f383d001a0c002c34004678003e5800383c003a7a004484005a7c00447400427400427000424c00488f00488b004887005eb400480000360000306e0060bc005a8c004478003c74003e7000304c00284c00284000224000263c00243c00203c004000002e00003e8200265e 15) (.M 0 0 21 239 (.LM 51 0x480000360000469200346e0046540034542312551a1255235a251a5a25005a242d3e25003e241f2425002424122c25002c24002a241614251f06251606251506251f2a0d162a0d005a7c003e48002c2800242800140c00120c001a0c002c34003e58005a7c005eb400222400180c0060bc005a8c005a68003e54002c54002c48002a44002a30001424002a0c004000002e00003e8200265e 0) (.M 0 0 26 251 (.LM 63 0x44380e3c891e5a39222a39005a78004454003c54002a3000180c00140c00120c002428002224005a480058442d1e492c1e452c5a3d005a3c2d1c3d005a382d2639005a4c2d304d005a602d26612d284d005a502d3251005a642d28652d2a51005a542246552d34552334550e3055001a0c002c34004668003e58005a8c005a7c005eb400263c0026380060bc005ab0004688004478005a68003454003054003250002a5000304c00284c00243c00223c003038001e38003467003463 14) (.M 0 0 7 247 (.L 117 0x1c1e1d00383c00381c1c023d1c021d0038041c16050016040b56050056042b2805002804143a05003a04010e751d441d00441c071089224221004220210221004204013a85003a041d58050058042c2a05002a04153c05003c0422321d1e0e05003c1c00321c1e5a1d195a1d005a1c2d101d005a202d0221005a042d680500565000562c0068042b58512b582d2c282d341e05005a64005854005850001e042d2a652c5a552c5a512d2a510f0e05080a05003c54005a78005a54001e1c0010142d46792c44752d46552c44512b422d0f0a1d081e15001e14004678003a5000383c00382c003a7a00447400427400427000465400445000422c00488f00488b00488700480000360000346e004668005a8c0068b4005eb4000a040060bc005ab00058ac005888005684004484004464003454003254002a5000683c00282c001e2000161c00101c000e14000e04004000002e00003e8200265e002652001c3e 7 28) (.L 91 0x2b441d00568800561c00441c2b288922321d191c1d2b161d00565000445000323800562c071e892b585122265122424d22423d195a392b582d2c282d005a6400585000424c00423c005a3800161c2d2a652c5a512d2a51211c4d211c3d2d68390b261d131c1d005a540068380042380026382d46552c44513438392138391338392b422d00262c001e1c00384c00383c00383800422c00161c000e14000a04004270004654004450008204007d0600488f00488b004887007ce00070d4006a0000480000360000346e004668005a8c0068b4005eb40060bc005ab00058ac005888005684004484006870004464003454003254002a5000284c001e3800282c001c1c000e04004000002e00003e8200265e 7 43))))))))))))))))))))
private lemma ok_G22_L1_R2 : ckA 10 256 1 7 74 Q_G22_L1_R2 T_G22_L1_R2 = true := by decide +kernel


def Q_G22_L2_R0 : ℕ := 0x8741684185418731683167318531753184317431643154318521752165217421642154218321732163215321432118411741183117311531143115210841074108310731053104310521874068408540873068306730853075306530843074306430543085207520652084207420642054208320732063205320432018401740183017301530143015201420084007400830073005300430052004200732073304220423
def T_G22_L2_R0 : Tr := (.M 0 0 0 254 (.LM 17 0xe04000c04000a04000804001e1f001c1b001a17001813002a3c002838002a3400283000325400325000366700386c003800 1) (.M 0 0 2 254 (.LM 27 0x160c00140c00120c00262f00242b00222700384c00364800304400467000446c004660004c8c004a88009c0c009d300099280095200090f8007cdc005098004e940060de0052a000529c006008005208 3) (.M 0 0 44 127 (.LM 67 0xc04000804001c1b001813002838002830003250003667003e6c1f4c6d004c6c26466d26446d000e04001e1f002a3c003254008a04008b1000890c0087000080f00078d0003a64005ad2003c77004c88003e7800466c00446c003648005a00003e0000144a00140c005e00005c00006cbf006abb0078d80076d400160c00262f008cf0008cec00384c00931b009f2400467000a13c004c8c00a34000509800a20c009c0c009d34009b2c0097240092fc007ee00052a00052080062e2004c7c006208005808009204 1) (.M 0 0 73 254 (.L 114 0x2a468900548800445c002e4000104200100c00140c00242b00364800446c00548c0054882a008d2a4c8900120c002227003044003860004600004c8800468800448400428000386c003668003464004050003250002838000c3a000c04007404017ee93f92050092fc497cfd0092f84990f90090f8487af90090f4488ef5008ef44778f5008ef04984f94882f5478cf14780f12a5e01007ee8009204000e040066ea001e1f002a3c0066080064080072cb0084e80084e400325400160c008a0400262f008b1000890c009308009104008504008f00008700008300008cf00080f00078d0003a6400384c005ad2003c77003e78004670005a00004c00003e00003800005ea800549800548c006208005e00005c000070c7006cbf006abb007ee00078d80076d40056a800932000911c008f180092fc0084f8007ef80082f4007cf4008cf0007af0008cec0058ac00580800931f00931b 34 42) (.M 0 0 25 254 (.LM 14 0xe04000c04000a04000804001e1f001c1b001a17001813002a3c002838002a34002830003254003250 1) (.M 0 0 38 191 (.LM 66 0x465c23445d23305d00466000304400124600120c00100c002023002e4000445c222c5d004458224259004258212a5900425422465d23365d223459214055213255004054002a34000a36000a04009204009724009b2c009d34009c0c00140c00242b00364800160c000e0400262f001e1f00466c00446800384c002a3c00327200326e00326a00548c0042640040640040540044870044830056a80046880046000038000058ac00448400428000365c00305c003458002e58003254002c54005808004c00 23) (.M 0 0 25 239 (.LM 32 0x4c8826548926368900548800446c00364800144a00140c00160c00262f00384c004670004c6c009c0c009d34009b2c00972400549800548c009204000e04000a04001e1f001a170056a8002a3c002a340058ac003254005808004c0000326e 34) (.LM 92 0x465c23445d23305d00466000304400124600120c00100c002023002e4000445c222c5d00445822425900425822465d23365d223459212a5900466c004600005e00006cbf0078d80080f0008700004254002a3400890f000a36008b10008a04000a04009204009724009b2c009d34009c0c00140c00242b003648004a6c00446825346d254869224869213255004868004264244a89254c6d243269214865000e04003e00001e1f003e78003c74004c6c003668003a64002a3c00160c00326a00262f00486400406400405400384c004a90004884004880004670004c97004c9300549800548c0056a80058ac004c94004a8800468800448400346400365c00305c003458002e58003254002c54005808004c00 23))))))))
private lemma ok_G22_L2_R0 : ckA 9 1 2 8 82 Q_G22_L2_R0 T_G22_L2_R0 = true := by decide +kernel


def Q_G22_L2_R1 : ℕ := 0x98319731873168316731953185317531653194318431743164315431952185217521652194217421542183217321532143211841174118311731153114311521142108410741083107310531043105210421984097408740684067409540854075406540983097308730683067309530853075306530943084307430643054309520852075206520942084207420642054208320732063205320432018401740183017301530143015201420084007400830073005300430052004200732073304220423
def T_G22_L2_R1 : Tr := (.M 0 0 2 254 (.LM 29 0x160c00140c00120c00262f00242b00222700384c003648003044004a7000486c004a600052940050900058a40056a000c00c00c17c00bf7400bb6800b55800ad2c009714005ab0005aac007b16005cb4007a08005c08 3) (.M 0 0 25 254 (.LM 14 0xe04000c04000a04000804001e1f001c1b001a17001813002a3c002838002a34002830003254003250 1) (.M 0 0 37 254 (.L 22 0x25365d004a5c002e4000104200100c00160c00140c00120c00262f00242b002227004a6c00384c00364800304400326e004a70004a6c004464004a6000365c004a8b 23 37) (.M 0 0 54 191 (.L 75 0x36527d006ca4006c7c3604a536587d297009006cb00070a43656b13670ad3848a536707d38567d0070ac00709000527c246ce1385aad29367d0070d80070b400526c3804d9385eb53804b5385ea52f58a52c507d294a6d29486d2d6c09005eb4005eb0005aac0058ac0058a00056a0006c90005290005090004a6c00486c00364800144a00140c00160c00262f00384c004a700052940058a4005ab000c20c00c00c00c37c00c17c00bf7800bd6c00b75c00af30009918005eb4005e08007d1a007c080070080070d80070bc006cb400567c00507c003e6c006e08006c08006cde 31 54) (.M 0 0 77 254 (.LM 14 0x78000076000074000072000088f30086ef0084eb0082e700951000930c009508009304009b28009b24 0) (.M 0 0 25 253 (.LM 14 0xe04000c04000a04000804001e1f001c1b001a17001813002a3c002838002a34002830003254003250 1) (.M 0 0 54 127 (.L 45 0x29406d00406c0042800042000054000054a400526c294a6d29486d005290004a6c00486c00364800144a00140c00160c00262f00384c004a70004c00004a9a0052940058a4005ab000c20c00c00c00c37c00c17c00bf7800bd6c00b75c00af30009918005eb4005e08007d1a007c080070080070d8005280006e08003a00006cde00327600326e 27 41) (.M 0 0 77 253 (.LM 13 0x78000076000074000088f30086ef0084eb00951000930c009508009b28009b24003a00003276 0) (.M 0 0 95 191 (.L 35 0x29486d29406d00406c0042800042000054000054a4005290296491293691004c00004c9400649000526c004a6c00486c00364800144a00140c00160c00262f00384c005280004a700064a4006494006ac800c20c00c37c006cd400c00c003a0000bf8200327600326e 27 41) (.M 0 0 1 251 (.LM 70 0x4a5c25485d25305d004a6000304400124600120c00100c002023002e4000485c242c5d004858244659004658232a59004654244a5d25365d24345923445523325500140c00242b003648004a6c004868004664004454004a93004a8f004a8b004c9400160c004c0000262f00384c0078000088f3009510004a70009b2800649400420000a134006ac800428000407c003e78003c64003254002a3400a543000a3600a748006cd4004a9000488c00468800365c00305c003458002e58002c5400a604000a04003a0000327600326e00326a 23) (.M 0 0 3 253 (.L 27 0x29486d29406d00406c0042800042000054000054a400529029649129369100528000526c004c00004a9a0064a4006494006490006ac8004a6c00486c00364800144a006cd400140c003a0000327600326e 27 41) (.M 0 0 37 251 (.L 45 0x25485d25305d004a6000304400124600120c00100c002023002e4000485c242c5d244659004658232a59234455004454244a5d222855004a5c00305c002e58002c54004450002a5000283000083200080400160c000e04000c0400262f001e1f001c1b00384c002a3c002838004a9000488c004688004a70004454004450004a93004a8f004a8b 23 37) (.M 0 0 95 127 (.LM 11 0x4a7000384c00164e00649400160c006ac800c20c00c37c006cd400c00c00bf82 28) (.M 0 0 72 223 (.L 25 0x529f21529d2100a53c00a53852b739009f20009e0400b80400b96c00b7385baf395bad3900af3c00af3800b00400af6200b75c00b75800bd6c00bf7800b74800af3800ad38009d20009b3a 72 82) (.M 0 0 0 247 (.L 470 0x333e451f3445003e6800344400407f00428000667c00666c003e6c004e6800364400420033367d33227d33226d2750692836691136691b6645213801212601004270003e7000666c00506c00666000424c00664400260033007d2154711f527133526d28526d29386d33006d333a6133226121544d213a4d2a384d334c45333a451c5401334c01333a01133a010066a4006698006674005470005270003a4c004c44003a44003e00003a00003800003600334aa5333899334a7d00387d33367d3338752a4c71294c7133386d1d224d2638451d30451c4c011b4c011d30010054840064a8006694006670004c70004c6c003a60324aa9334a9933649533387533647126307133646d32386d26306d262e6d1d4c6126305d2a384d1d38452630451f30451b30451a3045184a011b3801133801004a0000380000300000669400649400549400529400507c006670006470005470005270004270004070003e7000486c004c60004a60003e60003860003660003460003e44003a440038440036440034440030440012460062a000629000120c0068c400c00c00c17c00bf7400bb6800b55800ad38009d1c006cd0007f1e006ed8007e08006e0800800800910300992000981c4ca41d4c021d00a41c009804529e1d4c021d4cae0500af30009e1c4cb95d4fa61d00af4800b93000a61c57b9495ca53153021d52021d4f021d00b95c00b948000e18000e04000c045c035d5c9f495c034953021d52021d4f021d07b80506b80500b93c00b8045cb73d07b73d5cb6055b9e0500b73c5cb75d57b7495cb13d5bb13d5baf3d3354a529549933549533547d25527d334c753354712a4a7132526d28526d2746692a4a4d2a384d1f38451b38455cb0195c0e195bae0552a605579e0525540100120c006e0800c00c00160c008008007e08007c08008cfb00262f009f20009918003a6000305c002e58002c54002a5000384c00384400283000b81c00b61c00a61c00a41c000e04001e1f00083200b96000b76000af3c00a53c00af30009f20006698005494004c9400528000527c004c74005270004a7000526c004a60004a4c003444002a3c00b00400ae0400a60400a404009e04009804000c04000804004c00004a00004a9a00b75c00af3c0064a80064a400649400647000466800465800445400b81c00b61c00b01800b80400b60400b00400ae0400a60400bd6c00b96c00b76800b56400b95c00b15c00af5800ad5400b35000ab5000a74800a54400a34000a13400a928009b28009510006ac80052a000509c004e8c004e8800527c00526c0079120052a300529f00c17c00bf7800bf7400bd6c00b96c00bb6800b76800b56400b96000b76000b95c00b75c00b15c00b55800af5800ad5400b35000ab5000b94800b74800af4800a74800a54400a34000b93c00b73c00b13c00af3c00a73c00a53c00ad3800a13400af3000a53000a928009b28009f20009920009d1c009918009510006ed8006cd4006cd0006ac80066c80068c40066a80064a80066a40064a40054a40062a00052a000509c006698005498005298006494005494005294004c94006290004e8c004e8800548400528000428000667c00547c00527c00507c004a7c006674004c74004274006470005470005270004c70004a70004270004070003e70003a7000506c004c6c00486c003e6c00386c004e68004668003e68003668004a60003e60003a6000386000366000346000365c00305c004658002e58004454002c54002a50004a4c003a4c00384c003e44003844003644003444003044002644002a3c00283000b81c00b61c00a61c00a41c00b81800b018000e1800c00c00160c00120c008008007e08007c08006e0800b80400b60400b00400ae0400a60400a404009e04000e04000c04000804007800005400004c00004a00004200003e00003a00009b3a00327600327200326e00326a 17 51) (.M 0 0 3 254 (.L 60 0x35686934366900686c006a68343c6d356c69006878006c68346a79353e79343479346269353e69362e69006a7c006268006c5c35367d35646d31646932366936605d00646c00605c32406d313e69302c5d00345c00605800345800406c003c6c003e68003c6800407f00407b004280004200004c00004a9a006494006ac8003e6c00365c002e40001042006cd4006ad00068c40064c4006cc000648000627c003e78003668002e5800100c003a0000327600326a 26 53) (.L 62 0x333e4500667c00664433347d333669334c4500669800666c004c4433389933406d263845006680004c7033368126307133386d006670004c60336471334271264a61263a61263a451f34451d30451a3045006470004a60003a6000386000346000384400304400124600120c00406c003e68003c6800160c00407f00407b00262f00428000427000384c004200003a00004a70004c00004a9a006494006ac8006cd40066c8004c94006684004c7400386c00366800327600326a 17 51)))))))))))))))))
private lemma ok_G22_L2_R1 : ckA 10 1 2 8 98 Q_G22_L2_R1 T_G22_L2_R1 = true := by decide +kernel


def Q_G22_L2_R2 : ℕ := 0xa741874167417541a8319831a731873168316731a531853175316531a4318431743164315431a52185216521a42194217421542183217321532143211841174118311731153114311521142108410741083107310531043105210421a8409840a740874068406740854075406540a8309830a730873068306730a530853075306530a4308430743064305430a520852075206520a42084207420642054208320732063205320432018401740183017301530143015201420084007400830073005300430052004200732073304220423
def T_G22_L2_R2 : Tr := (.M 0 0 2 254 (.LM 29 0x160c00140c00120c00262f00242b00222700384c003648003044004a7000486c004a600052940050900058a40056a000c20c00c18600c17800bd6c00b75c00af30009918005ab0005aac007d1a005cb7007c08005c08 3) (.M 0 0 3 247 (.LM 18 0x7208006e080060080070e6006cde005ec20070d8006cd4006acc005eb4005ab00058a4006694005294004a7000384c00164e00160c 2) (.M 0 0 25 254 (.LM 14 0xe04000c04000a04000804001e1f001c1b001a17001813002a3c002838002a34002830003254003250 1) (.M 0 0 37 254 (.L 18 0x25365d004a5c002e4000104200100c00140c00120c00242b002227004a6c00364800304400326e004a6c004464004a6000365c004a8b 23 37) (.M 0 0 78 254 (.LM 14 0x7a00007800007600007400008af70088f30086ef0084eb00971400951000970c009508009d2c009d28 0) (.M 0 0 25 253 (.LM 14 0xe04000c04000a04000804001e1f001c1b001a17001813002a3c002838002a34002830003254003250 1) (.M 0 0 37 247 (.LM 14 0x7208006e080060080070e6006cde005ec20070d8006cd4006acc005eb4005ab00058a4006694005294 2) (.M 0 0 78 253 (.LM 13 0x7a00007800007600008af70088f30086ef00971400951000970c009d2c009d28003a00003276 0) (.M 0 0 54 191 (.L 45 0x29406d00406c0042830042000054000052aa00526c294a6d29486d004a6c005294005290004c00004a9a0058a4004a6c00486c00364800144a005ab000140c005eb400c60c00c20c00c58e00c1860060bf00c58000c17c00bf7000b96000b134009b1c006008007f1e007e080072080070e60070d8005280006e08003a00006cde00327600326e 27 41) (.M 0 0 73 239 (.L 41 0x53a125539f2500a74000a12400a34300a20400a80400a75200a73c53b93d00ba0400b97600b93c5cb13d5caf3d00b14000b13c00b20400b16600b96000b95c00bf7000c17c00c58000c78b00c60c00ce0c00c20c00cd9e00c18600cd9400cb9000c17800bd6c00c95c00b75c00b94c00b13c00af3c009f24009d3e 73 83) (.M 0 0 1 251 (.LM 60 0x4a5c25485d25305d004a6000304400124600120c00100c002023002e4000485c242c5d004858244659004658232a59004654244a5d25365d24345923445523325500140c00242b003648004a6c004868004664004454004c97004c93004c8f004c8b004c00007a00008af7009714009d2c004200003c8600a538003c64003254002a3400a94b000a36004a9000488c00468800365c00305c003458002e58002c5400a804000a04003a0000327600326e00326a 23) (.M 0 0 2 251 (.L 39 0x29406d00406c0042830042000054000052aa00526c294a6d29486d004a6c004c00004a9a00529400529000486c00364800144a0058a400140c005ab000c60c00c20c00c58e00c18600c58000c17c00bf7000b96000b134009b1c005eb4007f1e0060bf005280007e08006008003a0000327600326e 27 41) (.M 0 0 3 253 (.L 34 0x29486d29406d00406c0042830042000054000052aa00529029669129369100528000526c0066a4006690006acc006cd40070d80072e3007208006e08004c00006cde004a9a006cd00068c8006490004a6c00486c00364800144a00140c003a0000327600326e 27 41) (.M 0 0 37 251 (.L 41 0x25485d25305d004a6000304400124600120c00100c002023002e4000485c242c5d244659004658232a59234455004454244a5d222855004a5c00305c002e58002c54004450002a50002830000832000804000e04000c04001e1f001c1b002a3c002838004a9000488c004688004454004450004a93004a8f004a8b 23 37) (.M 0 0 54 127 (.LM 5 0x70e60070d8007208006e08006cde 57) (.M 0 0 73 223 (.L 34 0x53a125539f2500a74000a73c53b93d00a12400a34300a20400ba0400b97600b93c5cb13d5caf3d00b14000b13c00b20400b16600b96000b95c00bf7000c17c00c58000c78b00c60c00c20c00c18600c17800bd6c00b75c00b94c00b13c00af3c009f24009d3e 73 83) (.M 0 0 88 127 (.LM 8 0xc60c00c20c00c58e00c18600c58000c17c00bf7000b960 3) (.M 0 0 0 247 (.L 120 0x313251006250003250314e51194e51004e50273c51003c501e6451006450325051005050283e51006478006264003e50142aa1323479316465323465284e55272c551f6651272c5100667c006468004e5800665033367d326669333669275059282e59334a5100666c00505c004a5033526d33386d325069314e6528525d29305d254451253051006694006670005260004a6000386000304400124600120c0068c800c20c00c18600c17800bd6c00b75c00af3c009f20006cd0008122006edb008008006e0800820800930700a12400305c002e58002c54004450002c50002a5000283000a34300083200a20400080400b1400066a400669400ba0400b20400b57600ab6600b15c00af5800b55400ad5400ab2c009714006acc0052a000509c004e8800526c005068004e64007b160054a70054a300549f006cd40066c80064c40064a000629c004a8800507c004e78003e6c00386c003c68003668003464003050007a00005400 20 49) (.M 0 0 3 254 (.L 59 0x35686934366900686c006a68343c6d356c69006878006c68346a79353e79343479346469353e69362e69006a7c006468006c5c35367d35666d32666933366936625d00666c00625c33406d323e69312c5d00345c00625800345800406c003c6c003e68003c6800428300427f00427b006acc003e6c00365c002e40004200001042006cd4006ad00068c80066c8006cc400668000647c003e78003668002e5800100c004c00003a00004a9a00327600326a 26 53) (.LM 57 0xc04000804001c1b001813002838002830003250196651006650332a51006664006654333c65333055006678006660333279333465333461006668333e6900667c33347d33366900666c33406d33386d000e04001e1f002a3c00346000325400667000406c003e68003c68003c6400428300427f00427b006acc003860003044004200001246006cd400668000386c003668003464003054002a5000120c004c00003a00004a9a003276 1))))))))))))))))))))
private lemma ok_G22_L2_R2 : ckA 11 513 2 8 104 Q_G22_L2_R2 T_G22_L2_R2 = true := by decide +kernel


end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro n N hn d b K W bd rev tri anti isl fit gr near a c e hc he34 hen hem full x y x' y' hxy hxy'
  subst hc
  have hfull : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 2, a + 2 + 1} ∨
        ({u, v} : Finset ℕ) ⊆ {a + 2 - 1, a + 2 - 1 + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 2, e}) → ∃ z, Wc n (b z) s u v k := by
    intro s u v k g1 g2 g3 g4 g5 g6 g7
    exact full s u v k g1 g2 g3 g4 g5 g6 g7
  rcases he34 with rfl | rfl
  · rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | ha2
    · have Y := lay_of (n := n) (Z := 8) (f := 64) (l := [0, 1, 2, 3, 4, 5, 6, n - 2])
        rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 0) (E := 5) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ok_G21_L0_R2
    · have Y := lay_of (n := n) (Z := 9) (f := 128) (l := [0, 1, 2, 3, 4, 5, 6, 7, n - 2])
        rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (E := 6) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ok_G21_L1_R2
    · rcases (show a + 2 + 3 = n - 2 ∨ a + 2 + 3 = n - 3 ∨ a + 2 + 3 ≤ n - 4 by omega) with hr0 | hr1 | hr2
      · have Y := lay_of (n := n) (Z := 8) (f := 1)
          (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5])
          rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (E := 7) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ ok_G21_L2_R0
      · have Y := lay_of (n := n) (Z := 9) (f := 1)
          (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (E := 7) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ ok_G21_L2_R1
      · have Y := lay_of (n := n) (Z := 10) (f := 257)
          (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (E := 7) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ ok_G21_L2_R2
  · rcases (show a = 0 ∨ a = 1 ∨ 2 ≤ a by omega) with rfl | rfl | ha2
    · have Y := lay_of (n := n) (Z := 9) (f := 128) (l := [0, 1, 2, 3, 4, 5, 6, 7, n - 2])
        rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
      exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 0) (E := 6) (by omega) (by omega)
        ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ok_G22_L0_R2
    · rcases (show 1 + 2 + 4 = n - 3 ∨ 1 + 2 + 4 ≤ n - 4 by omega) with hr1 | hr2
      · have Y := lay_of (n := n) (Z := 9) (f := 0) (l := [0, 1, 2, 3, 4, 5, 6, 7, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (E := 7) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ok_G22_L1_R1
      · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 1) (E := 7) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ok_G22_L1_R2
    · rcases (show a + 2 + 4 = n - 2 ∨ a + 2 + 4 = n - 3 ∨ a + 2 + 4 ≤ n - 4 by omega) with hr0 | hr1 | hr2
      · have Y := lay_of (n := n) (Z := 9) (f := 1)
          (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6])
          rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (E := 8) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ ok_G22_L2_R0
      · have Y := lay_of (n := n) (Z := 10) (f := 1)
          (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (E := 8) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ ok_G22_L2_R1
      · have Y := lay_of (n := n) (Z := 11) (f := 513)
          (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, n - 2])
          rfl ⟨by omega, by omega⟩ (by simp [Gd]; omega) rfl (by simp; omega)
        exact close Y bd rev tri anti isl fit (by omega) hen hfull hxy hxy' (A := 2) (E := 8) (by omega) (by omega)
          ⟨rfl, rfl, rfl, rfl⟩ ⟨by simp, by simp⟩ ok_G22_L2_R2
