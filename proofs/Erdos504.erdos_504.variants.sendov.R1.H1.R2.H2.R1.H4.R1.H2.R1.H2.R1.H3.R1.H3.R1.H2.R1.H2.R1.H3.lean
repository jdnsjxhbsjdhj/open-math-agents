import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
Wide-gap opposite pairs (a, a + 1) and (a, a + 4) cannot coexist when e = a + 5 < n - 2
and only (true, a, a + 1, a + 5) is empty, for all n >= 10.

Uniform in n via four contracted layout regimes (L0_M1_R2, L1_M1_R2, L2_M1_R1, L2_M1_R2).
In each regime we first certify the forced modes of the two opposite pairs, then prove
one-step order-monotonicity rules across the left/right gaps by induction, and finally
close the base contracted layout with a kernel-checked propagation certificate.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3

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

lemma oC_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 64) {i j st rm : ℕ} {k : ℕ → ℕ → Bool} (hi : i < P) (hj : j < P)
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

lemma oT_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 64) {i j l st rm : ℕ} (hi : i < P) (hj : j < P) (hl : l < P)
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

lemma stp_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 64) {c st rm : ℕ} {k : ℕ → ℕ → Bool}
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

lemma run_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 64) {k : ℕ → ℕ → Bool} : ∀ (n c st rm : ℕ),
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

lemma ck_ok (C : Cf P U D df im ex rm₀ Z m R) (hP : P ≤ 64) : ∀ (T : Tr) (st rm : ℕ),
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

def bad (S A : ℕ) (pmFix : Bool) (q c : ℕ) : Bool :=
  bif b1 q 1 then
    Nat.ble 4 c || (Nat.beq (ei q 4 + 1) (ei q 8) && Nat.beq c 1) ||
    (pmFix && !Nat.beq c (bif Nat.beq (ei q 8) (A + 1) then (bif b1 q 0 then 3 else 0) else (bif b1 q 0 then 1 else 2)))
  else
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

def is_ae (A E e : ℕ) : Bool := Nat.beq e A || (Nat.beq e (A + 1) || Nat.beq e E)

def im (Z A E Q p q : ℕ) : Bool := (fun a b =>
  !b1 a 1 && (!b1 b 1 && (Bool.xor (b1 a 0) (!b1 b 0) && (Nat.beq (ei a 4) (ei b 4) &&
    (Nat.beq (ei a 8) (ei b 8) && (Nat.blt (ei a 4) (ei a 8) && (Nat.blt (ei a 8) Z &&
      (Nat.ble (ei a 12) (ei b 12) && (Nat.blt (ei b 12) Z &&
        ((Nat.blt (ei a 4) (ei a 12) || Nat.blt (ei b 12) (ei a 4)) &&
          ((Nat.blt (ei a 8) (ei a 12) || Nat.blt (ei b 12) (ei a 8)) &&
            (!b1 a 0 || (!(is_ae A E (ei a 4) && is_ae A E (ei a 8)) ||
              (Nat.blt (ei b 12) A || ((Nat.blt (A + 1) (ei a 12) && Nat.blt (ei b 12) E) || Nat.blt E (ei a 12))))))))))))))))
  (cd Q p) (cd Q q)

def wn1 (A e : ℕ) : Bool := (Nat.beq e A || Nat.beq e (A + 1)) || Nat.beq e (A + 2)
def wn2 (A E e : ℕ) : Bool := (Nat.beq e A || Nat.beq e (A + 1)) || (Nat.beq e (E - 1) || Nat.beq e E)

def nx (A E q : ℕ) : Bool :=
  !(b1 q 0 && ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) (A + 1) && Nat.beq (ei q 12) E)) ||
    ((Nat.beq (ei q 4) A && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) (A + 1))) ||
      (Nat.beq (ei q 4) (A + 1) && (Nat.beq (ei q 8) E && Nat.beq (ei q 12) A)))))

def okc (Z A E q : ℕ) : Bool :=
  bif b1 q 1 then Nat.beq (ei q 4) A && (Nat.beq (ei q 8) (A + 1) || Nat.beq (ei q 8) (E - 1)) else
  Nat.blt (ei q 4) (ei q 8) && (Nat.blt (ei q 8) Z && (Nat.blt (ei q 12) Z &&
    (!Nat.beq (ei q 12) (ei q 4) && (!Nat.beq (ei q 12) (ei q 8) &&
      (((wn1 A (ei q 4) && wn1 A (ei q 8)) || (wn2 A E (ei q 4) && wn2 A E (ei q 8))) && nx A E q)))))

def addRm : List (ℕ × ℕ) → ℕ → ℕ
  | [], rm => rm
  | (p, mask) :: rest, rm => addRm rest (aw rm p mask)

def addSt : List (ℕ × ℕ × ℕ) → ℕ → ℕ
  | [], st => st
  | (a, b, t) :: rest, st => addSt rest (wr st a b (Nat.shiftLeft 1 t))

def exList (rl : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (a b t p q s : ℕ) : Bool :=
  rl.any fun r => Nat.beq r.1 a && (Nat.beq r.2.1 b && (Nat.beq r.2.2.1 t &&
    (Nat.beq r.2.2.2.1 p && (Nat.beq r.2.2.2.2.1 q && Nat.beq r.2.2.2.2.2 s))))

def ckA (Z f A E : ℕ) (pmFix : Bool) (P Q : ℕ)
    (rmX : List (ℕ × ℕ)) (stX : List (ℕ × ℕ × ℕ)) (rlX : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) (T : Tr) : Bool :=
  Nat.ble P 64 && (allb P (fun p => okc Z A E (cd Q p)) &&
  frc (SL Z f) fun S => frc (tab (fun k => us S (wd (cd Q (k / 8)) (k % 8))) (8 * P)) fun U =>
  frc (tab (fun k => us S (cm (wd (cd Q (k / 8)) (k % 8)))) (8 * P)) fun D =>
  frc (bits (fun k => bad S A pmFix (cd Q (k / 8)) (k % 8)) (8 * P)) fun rm =>
    ck P U D (df Q) (im Z A E Q) (exList rlX) T (addSt stX 0) (addRm rmX rm))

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

def PmOk (a e : ℕ) (fx fy fx' fy' : ℕ → Bool) : Prop :=
  lt fx (2 * a + 2) + 2 * lt fx (2 * (a + 1) + 2) = 3 ∧
  lt fy (2 * a + 2) + 2 * lt fy (2 * (a + 1) + 2) = 0 ∧
  lt fx' (2 * a + 2) + 2 * lt fx' (2 * (e - 1) + 2) = 1 ∧
  lt fy' (2 * a + 2) + 2 * lt fy' (2 * (e - 1) + 2) = 2

structure Mm (n Z S A : ℕ) (pmFix : Bool) (κ : ℕ → ℕ) (q : ℕ) (f : ℕ → Bool) (m : ℕ) : Prop where
  lt : m < 8
  ds : Ds (2 * n - 1) f (b1 q 0) (ps n Z κ (p1 q m)) (ps n Z κ (p2 q m)) (ps n Z κ (p3 q m))
  c1 : Ct Z (p1 q m)
  c2 : Ct Z (p2 q m)
  c3 : Ct Z (p3 q m)
  nb : bad S A pmFix q m = false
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

lemma mm_std (Y : Lay n Z f κ) {A : ℕ} {pmFix : Bool} {q : ℕ} {g : ℕ → Bool} (h0 : b1 q 1 = false)
    (e1 : ei q 4 < Z) (e2 : ei q 8 < Z) (e3 : ei q 12 < Z) (n1 : ei q 4 ≠ ei q 8) (n2 : ei q 12 ≠ ei q 4) (n3 : ei q 12 ≠ ei q 8)
    (h : Wc n g (b1 q 0) (κ (ei q 4)) (κ (ei q 8)) (κ (ei q 12)))
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) :
    ∃ m, Mm n Z (SL Z f) A pmFix κ q g m := by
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

lemma mm_x (Y : Lay n Z f κ) {A : ℕ} {pmFix : Bool} {q i j : ℕ} {g : ℕ → Bool} (h0 : b1 q 1 = true)
    (e1 : ei q 4 + 1 < Z) (e2 : ei q 8 + 1 < Z)
    (k1 : κ (ei q 4) = i) (k1' : κ (ei q 4 + 1) = i + 1) (k2 : κ (ei q 8) = j) (k2' : κ (ei q 8 + 1) = j + 1)
    (hj : j < n - 2) (hij : i < j) (x0 : g 0 = b1 q 0) (x1 : g 1 = !(b1 q 0))
    (hw : ∀ m ≤ n - 2, g (2 * m + 2) = (!(b1 q 0) ^^ (decide (i < m) ^^ decide (j < m))))
    (isl : ∀ t, g t ≠ g (t + 1) → g (t + 1) = g (t + 2)) (anti : g (0 + (2 * n - 1)) = !(g 0))
    (hfix : pmFix = true → lt g (2 * i + 2) + 2 * lt g (2 * j + 2) =
      (bif Nat.beq (ei q 8) (A + 1) then (bif b1 q 0 then 3 else 0) else (bif b1 q 0 then 1 else 2))) :
    Mm n Z (SL Z f) A pmFix κ q g (lt g (2 * i + 2) + 2 * lt g (2 * j + 2)) := by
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
  refine ⟨by omega, by rw [P1, P2, P3, one, E1, E2]; exact D, by rw [P1]; exact ⟨by omega, by omega, by omega⟩,
    by rw [P2]; exact ⟨by omega, by omega, by omega⟩, by rw [P3]; exact ⟨by omega, by omega, by omega⟩, ?_, fun h => ?_⟩
  · rw [bad, h0, cond_true, Bool.or_eq_false_iff, Bool.or_eq_false_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · cases r : Nat.ble 4 (g1 + 2 * g2) with
      | false => rfl
      | true => have := Nat.le_of_ble_eq_true r; omega
    · by_contra hadj
      rw [Bool.not_eq_false, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at hadj
      have hj_eq : j = i + 1 := by rw [← k2, ← hadj.1, k1']
      have hg1 : g1 = 1 := by omega
      have hg2 : g2 = 0 := by omega
      exact Dorig.no isl (by omega) (by omega) (by omega) (by omega) (by omega)
    · cases pmFix with
      | false => rfl
      | true =>
        rw [Bool.true_and, Bool.not_eq_false', Nat.beq_eq]
        exact hfix rfl
  · rw [h0] at h; cases h

lemma Mm.rd (Y : Lay n Z f κ) {S A q m : ℕ} {pmFix : Bool} {g : ℕ → Bool} (M : Mm n Z S A pmFix κ q g m) {t : ℕ} (ht : t < 37) :
    g (ps n Z κ t) = (wd q m).testBit t := by
  have b : ps n Z κ t ≤ 2 * n - 1 := by
    have := ps_mono Y (show t ≤ 36 by omega)
    rwa [ps_top Y (show 3 * Z ≤ 36 by have := Y.z1; omega)] at this
  rw [wd_tb ht, M.ds _ b, decide_eq_decide.mpr (ps_ct Y M.c1 t), decide_eq_decide.mpr (ps_ct Y M.c2 t),
    decide_eq_decide.mpr (ps_ct Y M.c3 t)]

lemma Mm.sl (Y : Lay n Z f κ) {S A q m : ℕ} {pmFix : Bool} {g : ℕ → Bool} (M : Mm n Z S A pmFix κ q g m) {e d : ℕ} (he : e < 36)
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


lemma nx_ok {n Z f : ℕ} {κ : ℕ → ℕ} (Y : Lay n Z f κ) {a e A E q : ℕ} (hA : A + 2 < Z) (hE : A + 3 < E ∧ E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (A + 2) = a + 2 ∧ κ (E - 1) = e - 1 ∧ κ E = e)
    (h : nx A E q = true) (h48 : ei q 4 < ei q 8) (h8 : ei q 8 < Z) (h12 : ei q 12 < Z)
    (n1 : ei q 12 ≠ ei q 4) (n2 : ei q 12 ≠ ei q 8) :
    ¬ (b1 q 0 = true ∧ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ) = {a, a + 1, e}) := by
  have iq : ∀ {c c' : ℕ}, c < Z → c' < Z → κ c = κ c' → c = c' := by
    intro c c' c1 c2 c3; by_contra g; exact Y.ne c1 c2 g c3
  rintro ⟨hs, heq⟩
  have mem : ∀ z ∈ ({κ (ei q 4), κ (ei q 8), κ (ei q 12)} : Finset ℕ), z = a ∨ z = a + 1 ∨ z = e := by
    intro z hz; rw [heq] at hz; simpa using hz
  have m1 := mem (κ (ei q 4)) (by simp)
  have m2 := mem (κ (ei q 8)) (by simp)
  have m3 := mem (κ (ei q 12)) (by simp)
  have e1 : ei q 4 = A ∨ ei q 4 = A + 1 ∨ ei q 4 = E := by
    rcases m1 with m1 | m1 | m1
    · exact Or.inl (iq (by omega) (by omega) (m1.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq (by omega) (by omega) (m1.trans kA.2.1.symm)))
    · exact Or.inr (Or.inr (iq (by omega) hE.2 (m1.trans kA.2.2.2.2.symm)))
  have e2 : ei q 8 = A ∨ ei q 8 = A + 1 ∨ ei q 8 = E := by
    rcases m2 with m2 | m2 | m2
    · exact Or.inl (iq h8 (by omega) (m2.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h8 (by omega) (m2.trans kA.2.1.symm)))
    · exact Or.inr (Or.inr (iq h8 hE.2 (m2.trans kA.2.2.2.2.symm)))
  have e3 : ei q 12 = A ∨ ei q 12 = A + 1 ∨ ei q 12 = E := by
    rcases m3 with m3 | m3 | m3
    · exact Or.inl (iq h12 (by omega) (m3.trans kA.1.symm))
    · exact Or.inr (Or.inl (iq h12 (by omega) (m3.trans kA.2.1.symm)))
    · exact Or.inr (Or.inr (iq h12 hE.2 (m3.trans kA.2.2.2.2.symm)))
  unfold nx at h
  rw [hs, Bool.true_and, Bool.not_eq_true'] at h
  refine Bool.eq_false_iff.mp h ?_
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq]
  rcases e1 with e1 | e1 | e1 <;> rcases e2 with e2 | e2 | e2 <;> rcases e3 with e3 | e3 | e3 <;> omega

def HasCode {N : ℕ} (n : ℕ) (b : Fin N → ℕ → Bool) (κ : ℕ → ℕ) (A : ℕ) (x y x' y' : Fin N) (q : ℕ) (z : Fin N) (m : ℕ) : Prop :=
  if b1 q 1 then
    if ei q 8 = A + 1 then
      if b1 q 0 then z = x ∧ m = lt (b x) (2 * κ A + 2) + 2 * lt (b x) (2 * (κ A + 1) + 2)
      else z = y ∧ m = lt (b y) (2 * κ A + 2) + 2 * lt (b y) (2 * (κ A + 1) + 2)
    else
      if b1 q 0 then z = x' ∧ m = lt (b x') (2 * κ A + 2) + 2 * lt (b x') (2 * κ (ei q 8) + 2)
      else z = y' ∧ m = lt (b y') (2 * κ A + 2) + 2 * lt (b y') (2 * κ (ei q 8) + 2)
  else
    Wc n (b z) (b1 q 0) (κ (ei q 4)) (κ (ei q 8)) (κ (ei q 12))

lemma ps_val {n Z : ℕ} {κ : ℕ → ℕ} {t e r : ℕ} (ht : t = 3 * e + 1 + r) (hr : r < 3) (he : e < Z) :
    ps n Z κ t = 2 * κ e + 1 + r := by
  subst ht; exact ps_c e r hr he

lemma hc_std {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    {s : Bool} {u v k : ℕ}
    (h : b1 q 1 = false ∧ b1 q 0 = s ∧ ei q 4 = u ∧ ei q 8 = v ∧ ei q 12 = k)
    (hc : HasCode n b κ A x y x' y' q z m) : Wc n (b z) s (κ u) (κ v) (κ k) := by
  simp only [HasCode, h.1, Bool.false_eq_true, ↓reduceIte, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2] at hc
  exact hc

lemma hc_y {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    (h : b1 q 1 = true ∧ ei q 8 = A + 1 ∧ b1 q 0 = false)
    (hc : HasCode n b κ A x y x' y' q z m) : z = y := by
  simp only [HasCode, h.1, h.2.1, h.2.2, ↓reduceIte, Bool.false_eq_true] at hc
  exact hc.1

lemma hc_y' {N n A q m : ℕ} {b : Fin N → ℕ → Bool} {κ : ℕ → ℕ} {x y x' y' z : Fin N}
    (h : b1 q 1 = true ∧ ei q 8 ≠ A + 1 ∧ b1 q 0 = false)
    (hc : HasCode n b κ A x y x' y' q z m) : z = y' := by
  simp only [HasCode, h.1, h.2.1, h.2.2, ↓reduceIte, Bool.false_eq_true] at hc
  exact hc.1

lemma addRm_ok {P : ℕ} {m : ℕ → ℕ} (hm : ∀ p, m p < 8) : ∀ (L : List (ℕ × ℕ)) (rm : ℕ),
    (∀ p, p < P → rm.testBit (8 * p + m p) = false) →
    (∀ p mask, (p, mask) ∈ L → mask < 256 ∧ mask.testBit (m p) = false) →
    ∀ p, p < P → (addRm L rm).testBit (8 * p + m p) = false := by
  intro L
  induction L with
  | nil => intro rm h _; exact h
  | cons hd tl ih =>
    rcases hd with ⟨i, mask⟩
    intro rm h hL
    refine ih (aw rm i mask) (fun p hp => ?_) (fun p ms hmem => hL p ms (List.mem_cons_of_mem _ hmem))
    obtain ⟨hmask, hbit⟩ := hL i mask (List.mem_cons_self ..)
    refine aw_tb (hm p) (fun s => mask_lt mask 8 s hmask) (h p hp) ?_
    rintro rfl; exact hbit

lemma addSt_ok {P : ℕ} {R : ℕ → ℕ → Prop} {Z : ℕ → ℕ → ℕ → Bool} (hP : P ≤ 64) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (st : ℕ),
    (∀ p q, p < P → q < P → R p q → ∀ t, (rd st p q).testBit t = true → Z p q t = true) →
    (∀ a b t, (a, b, t) ∈ L → a < P ∧ b < P ∧ t < 37 ∧ (R a b → Z a b t = true)) →
    ∀ p q, p < P → q < P → R p q → ∀ t, (rd (addSt L st) p q).testBit t = true → Z p q t = true := by
  intro L
  induction L with
  | nil => intro st h _; exact h
  | cons hd tl ih =>
    rcases hd with ⟨a, b, t₀⟩
    intro st h hL
    refine ih (wr st a b (Nat.shiftLeft 1 t₀)) (fun p q hp hq hpq t ht => ?_)
      (fun u v w hmem => hL u v w (List.mem_cons_of_mem _ hmem))
    obtain ⟨ha, hb, ht₀, hz⟩ := hL a b t₀ (List.mem_cons_self ..)
    rcases wr_tb (by omega) (by omega) (fun s hs => by rw [bit_tb hs]; exact ht₀) ht with ht | ⟨rfl, rfl, hw⟩
    · exact h p q hp hq hpq t ht
    · rw [bit_tb hw]; exact hz hpq

lemma wc_uniq (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v k : ℕ} {z₁ z₂ : Fin N}
    (h1 : Wc n (b z₁) s u v k) (h2 : Wc n (b z₂) s u v k) : z₁ = z₂ := by
  by_contra hne
  obtain ⟨t, ht, a1, a2⟩ := differ bd rev anti fit hne
  rcases Nat.even_or_odd' t with ⟨m, rfl | rfl⟩
  · exact a2 (by rw [h1.2 m (by omega), h2.2 m (by omega)])
  · exact a1 (by rw [h1.2 m (by omega), h2.2 m (by omega)])

lemma rule_bwd (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    {p₁ p₂ q : Fin N} {t₁ t₂ : ℕ} (h1 : p₁ ≠ q) (h2 : p₂ ≠ q)
    (h : Zo (2 * n - 1) (d p₁ q) t₁ = true → Zo (2 * n - 1) (d p₂ q) t₂ = true) :
    Zo (2 * n - 1) (d q p₂) t₂ = true → Zo (2 * n - 1) (d q p₁) t₁ = true := by
  intro hz
  rw [Zo_rev (rev p₂ q h2) (bd p₂ q h2) (bd q p₂ h2.symm)] at hz
  rw [Zo_rev (rev p₁ q h1) (bd p₁ q h1) (bd q p₁ h1.symm)]
  cases h1z : Zo (2 * n - 1) (d p₁ q) t₁ with
  | false => rfl
  | true =>
    have := h h1z
    rw [this] at hz; simp at hz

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
    {a e : ℕ} (hae : a + 3 < e) (hen : e < n - 1)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m)))
    {A E : ℕ} (hA : A + 2 < Z) (hE : A + 3 < E ∧ E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (A + 2) = a + 2 ∧ κ (E - 1) = e - 1 ∧ κ E = e)
    {pmFix : Bool} (hpm : pmFix = true → PmOk a e (b x) (b y) (b x') (b y'))
    {P Q : ℕ} {rmX : List (ℕ × ℕ)} {stX : List (ℕ × ℕ × ℕ)} {rlX : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)} {T : Tr}
    (hrmX : ∀ p mask, (p, mask) ∈ rmX → p < P ∧ mask < 256 ∧
      ∀ z m, HasCode n b κ A x y x' y' (cd Q p) z m → mask.testBit m = false)
    (hstX : ∀ u v t, (u, v, t) ∈ stX → u < P ∧ v < P ∧ t < 37 ∧
      ∀ z₁ m₁ z₂ m₂, z₁ ≠ z₂ → HasCode n b κ A x y x' y' (cd Q u) z₁ m₁ →
        HasCode n b κ A x y x' y' (cd Q v) z₂ m₂ → Zo (2 * n - 1) (d z₁ z₂) (ps n Z κ t) = true)
    (hrlX : ∀ u v t p q s, (u, v, t, p, q, s) ∈ rlX →
      ∀ z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄, z₁ ≠ z₂ → z₃ ≠ z₄ →
        HasCode n b κ A x y x' y' (cd Q u) z₁ m₁ → HasCode n b κ A x y x' y' (cd Q v) z₂ m₂ →
        HasCode n b κ A x y x' y' (cd Q p) z₃ m₃ → HasCode n b κ A x y x' y' (cd Q q) z₄ m₄ →
        Zo (2 * n - 1) (d z₁ z₂) (ps n Z κ t) = true → Zo (2 * n - 1) (d z₃ z₄) (ps n Z κ s) = true)
    (h : ckA Z f A E pmFix P Q rmX stX rlX T = true) : False := by
  have wnk : ∀ e1 e2, ((wn1 A e1 && wn1 A e2) || (wn2 A E e1 && wn2 A E e2)) = true →
      ({κ e1, κ e2} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨
      ({κ e1, κ e2} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1} := by
    intro e1 e2 hw
    simp only [Bool.or_eq_true, Bool.and_eq_true, wn1, wn2, Nat.beq_eq] at hw
    rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl
      · rcases h1 with (rfl | rfl) | rfl <;> simp [kA.1, kA.2.1, kA.2.2.1]
      · rcases h2 with (rfl | rfl) | rfl <;> simp [kA.1, kA.2.1, kA.2.2.1]
    · right
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      have he1 : e - 1 + 1 = e := by omega
      rcases hz with rfl | rfl
      · rcases h1 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.1, kA.2.1, kA.2.2.2.1, kA.2.2.2.2, he1]
      · rcases h2 with (rfl | rfl) | (rfl | rfl) <;> simp [kA.1, kA.2.1, kA.2.2.2.1, kA.2.2.2.2, he1]
  have ex : ∀ r, okc Z A E r = true → ∃ z m, Mm n Z (SL Z f) A pmFix κ r (b z) m ∧ HasCode n b κ A x y x' y' r z m := by
    intro r hr
    unfold okc at hr
    cases t1 : b1 r 1 with
    | true =>
      rw [t1, cond_true, Bool.and_eq_true, Nat.beq_eq, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at hr
      rcases hr.2 with hr2 | hr2
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy
        cases t0 : b1 r 0 with
        | true =>
          refine ⟨x, _, mm_x Y (i := a) (j := a + 1) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1)
            (by rw [hr.1]; exact kA.2.1) (by rw [hr2]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1)
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x) (anti x 0)
            (fun hp => by rw [hr2, t0]; simpa using (hpm hp).1), ?_⟩
          simp [HasCode, t1, hr2, t0, kA.1]
        | false =>
          refine ⟨y, _, mm_x Y (i := a) (j := a + 1) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1)
            (by rw [hr.1]; exact kA.2.1) (by rw [hr2]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.1)
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y) (anti y 0)
            (fun hp => by rw [hr2, t0]; simpa using (hpm hp).2.1), ?_⟩
          simp [HasCode, t1, hr2, t0, kA.1]
      · obtain ⟨x0, x1, y0, y1, hw⟩ := hxy'
        have hne : ei r 8 ≠ A + 1 := by omega
        have hneE : E - 1 ≠ A + 1 := by omega
        have kE1 : κ (ei r 8 + 1) = e - 1 + 1 := by
          rw [hr2, show E - 1 + 1 = E by omega, kA.2.2.2.2]; omega
        cases t0 : b1 r 0 with
        | true =>
          refine ⟨x', _, mm_x Y (i := a) (j := e - 1) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1)
            (by rw [hr.1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.2.1) kE1
            (by omega) (by omega) (by rw [t0, x0]) (by rw [t0, x1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).1]; simp) (isl x') (anti x' 0)
            (fun hp => by rw [show Nat.beq (ei r 8) (A + 1) = false from beqf.mpr hne, t0]; simpa using (hpm hp).2.2.1), ?_⟩
          simp [HasCode, t1, hr2, hneE, t0, kA.1, kA.2.2.2.1]
        | false =>
          refine ⟨y', _, mm_x Y (i := a) (j := e - 1) t1 (by omega) (by omega) (by rw [hr.1]; exact kA.1)
            (by rw [hr.1]; exact kA.2.1) (by rw [hr2]; exact kA.2.2.2.1) kE1
            (by omega) (by omega) (by rw [t0, y0]) (by rw [t0, y1]; rfl)
            (fun m hm => by rw [t0, (hw m hm).2]; simp) (isl y') (anti y' 0)
            (fun hp => by rw [show Nat.beq (ei r 8) (A + 1) = false from beqf.mpr hne, t0]; simpa using (hpm hp).2.2.2), ?_⟩
          simp [HasCode, t1, hr2, hneE, t0, kA.1, kA.2.2.2.1]
    | false =>
      rw [t1, cond_false] at hr
      simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at hr
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hr
      have T1 := Y.top h2
      have T2 := Y.top h3
      obtain ⟨z, hz⟩ := full (b1 r 0) _ _ _ (Y.inj h1 h2) (by omega) (by omega) (Y.ne h3 (by omega) h4)
        (Y.ne h3 h2 h5) (wnk _ _ h6) (nx_ok Y hA hE kA h7 h1 h2 h3 h4 h5)
      obtain ⟨m, hm⟩ := mm_std Y (A := A) (pmFix := pmFix) t1 (by omega) h2 h3 (by omega) h4 h5 hz (isl z)
      exact ⟨z, m, hm, by simp [HasCode, t1, hz]⟩
  rw [ckA, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, frc_eq, frc_eq, frc_eq, frc_eq] at h
  obtain ⟨hP, hQ, h⟩ := h
  have hQ := allb_spec hQ
  have pick : ∀ u, ∃ z m, m < 8 ∧ (u < P → Mm n Z (SL Z f) A pmFix κ (cd Q u) (b z) m ∧ HasCode n b κ A x y x' y' (cd Q u) z m) := by
    intro u
    by_cases g : u < P
    · obtain ⟨z, m, M, hc⟩ := ex _ (hQ u g)
      exact ⟨z, m, M.lt, fun _ => ⟨M, hc⟩⟩
    · exact ⟨x, 0, by omega, fun h => absurd h g⟩
  choose pt m m8 Mhc using pick
  have M : ∀ u, u < P → Mm n Z (SL Z f) A pmFix κ (cd Q u) (b (pt u)) (m u) := fun u hu => (Mhc u hu).1
  have HC : ∀ u, u < P → HasCode n b κ A x y x' y' (cd Q u) (pt u) (m u) := fun u hu => (Mhc u hu).2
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
  refine ck_ok (P := P) (rm₀ := bits (fun k => bad (SL Z f) A pmFix (cd Q (k / 8)) (k % 8)) (8 * P))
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
        rcases i12 with i12 | i12 | i12
        · rw [hs] at i12; cases i12
        · have u_mem : κ (ei (cd Q u) 4) ∈ ({a, a + 1, e} : Finset ℕ) := by rw [← hset]; simp
          have v_mem : κ (ei (cd Q u) 8) ∈ ({a, a + 1, e} : Finset ℕ) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at u_mem v_mem
          have iu : is_ae A E (ei (cd Q u) 4) = true := by
            unfold is_ae; simp only [Bool.or_eq_true, Nat.beq_eq]
            rcases u_mem with h' | h' | h'
            · exact Or.inl (iq (by omega) (by omega) (h'.trans kA.1.symm))
            · exact Or.inr (Or.inl (iq (by omega) (by omega) (h'.trans kA.2.1.symm)))
            · exact Or.inr (Or.inr (iq (by omega) hE.2 (h'.trans kA.2.2.2.2.symm)))
          have iv : is_ae A E (ei (cd Q u) 8) = true := by
            unfold is_ae; simp only [Bool.or_eq_true, Nat.beq_eq]
            rcases v_mem with h' | h' | h'
            · exact Or.inl (iq i7 (by omega) (h'.trans kA.1.symm))
            · exact Or.inr (Or.inl (iq i7 (by omega) (h'.trans kA.2.1.symm)))
            · exact Or.inr (Or.inr (iq i7 hE.2 (h'.trans kA.2.2.2.2.symm)))
          rw [iu, iv] at i12; cases i12
        · have k_mem : k ∈ ({a, a + 1, e} : Finset ℕ) := by rw [← hset]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at k_mem
          rcases i12 with hlt | ⟨hgt, hlt⟩ | hgt
          · have : κ (ei (cd Q v) 12) < a := by rw [← kA.1]; exact Y.inj hlt (by omega)
            omega
          · have : a + 1 < κ (ei (cd Q u) 12) := by rw [← kA.2.1]; exact Y.inj hgt (by omega)
            have : κ (ei (cd Q v) 12) < e := by rw [← kA.2.2.2.2]; exact Y.inj hlt hE.2
            omega
          · have : e < κ (ei (cd Q u) 12) := by rw [← kA.2.2.2.2]; exact Y.inj hgt (by omega)
            omega
      · rw [← hr]
        rcases i10 with i10 | i10
        · exact Or.inl (Y.inj i10 (by omega))
        · exact Or.inr (Y.inj i10 (by omega))
      · rw [← hr]
        rcases i11 with i11 | i11
        · exact Or.inl (Y.inj i11 (by omega))
        · exact Or.inr (Y.inj i11 (by omega))
    · intro u v t p q s hu hv hp hq _ _ huv hpq hex hz
      rw [exList, List.any_eq_true] at hex
      obtain ⟨r, hr, heq⟩ := hex
      simp only [Bool.and_eq_true, Nat.beq_eq] at heq
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := heq
      rcases r with ⟨ru, rv, rt, rp, rq, rs⟩
      dsimp only at r1 r2 r3 r4 r5 r6
      rw [r1, r2, r3, r4, r5, r6] at hr
      exact hrlX u v t p q s hr _ _ _ _ _ _ _ _ huv hpq (HC u hu) (HC v hv) (HC p hp) (HC q hq) hz
    · intro u hu
      rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]
  · refine ⟨?_, ?_⟩
    · refine addSt_ok hP stX 0 (fun p q _ _ _ t ht => ?_) (fun u v t hmem => ?_)
      · have := ((rd_tb _ _ _ _).mp ht).2
        rw [Nat.zero_testBit] at this; cases this
      · obtain ⟨hu, hv, ht, hz⟩ := hstX u v t hmem
        exact ⟨hu, hv, ht, fun huv => hz _ _ _ _ huv (HC u hu) (HC v hv)⟩
    · refine addRm_ok m8 rmX _ (fun u hu => ?_) (fun p mask hmem => ?_)
      · rw [bits_tb, (dm u).1, (dm u).2, (M u hu).nb, Bool.and_false]
      · obtain ⟨hp, hm, hb⟩ := hrmX p mask hmem
        exact ⟨hm, hb _ _ (HC p hp)⟩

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

lemma pm_of_certs {n N Z f a e A E : ℕ} {κ : ℕ → ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool}
    (Y : Lay n Z f κ) (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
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
    (hae : a + 3 < e) (hen : e < n - 1)
    (full : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m)))
    (hA : A + 2 < Z) (hE : A + 3 < E ∧ E < Z)
    (kA : κ A = a ∧ κ (A + 1) = a + 1 ∧ κ (A + 2) = a + 2 ∧ κ (E - 1) = e - 1 ∧ κ E = e)
    {P1 Q1 P0 Q0 P2 Q2 P3 Q3 : ℕ} {T1 T0 T2 T3 : Tr}
    (hp1 : 1 < P1 ∧ b1 (cd Q1 1) 1 = true ∧ ei (cd Q1 1) 8 = A + 1 ∧ b1 (cd Q1 1) 0 = false)
    (hp0 : 1 < P0 ∧ b1 (cd Q0 0) 1 = true ∧ ei (cd Q0 0) 8 = A + 1 ∧ b1 (cd Q0 0) 0 = true ∧
      b1 (cd Q0 1) 1 = true ∧ ei (cd Q0 1) 8 = A + 1 ∧ b1 (cd Q0 1) 0 = false)
    (hp2 : 2 < P2 ∧ b1 (cd Q2 0) 1 = true ∧ ei (cd Q2 0) 8 = A + 1 ∧ b1 (cd Q2 0) 0 = true ∧
      b1 (cd Q2 1) 1 = true ∧ ei (cd Q2 1) 8 = A + 1 ∧ b1 (cd Q2 1) 0 = false ∧
      b1 (cd Q2 2) 1 = true ∧ ei (cd Q2 2) 8 = E - 1 ∧ b1 (cd Q2 2) 0 = true)
    (hp3 : 3 < P3 ∧ b1 (cd Q3 0) 1 = true ∧ ei (cd Q3 0) 8 = A + 1 ∧ b1 (cd Q3 0) 0 = true ∧
      b1 (cd Q3 1) 1 = true ∧ ei (cd Q3 1) 8 = A + 1 ∧ b1 (cd Q3 1) 0 = false ∧
      b1 (cd Q3 2) 1 = true ∧ ei (cd Q3 2) 8 = E - 1 ∧ b1 (cd Q3 2) 0 = true ∧
      b1 (cd Q3 3) 1 = true ∧ ei (cd Q3 3) 8 = E - 1 ∧ b1 (cd Q3 3) 0 = false)
    (c1 : ckA Z f A E false P1 Q1 [(1, 1)] [] [] T1 = true)
    (c0 : ckA Z f A E false P0 Q0 [(0, 8), (1, 254)] [] [] T0 = true)
    (c2 : ckA Z f A E false P2 Q2 [(2, 2), (1, 254), (0, 247)] [] [] T2 = true)
    (c3 : ckA Z f A E false P3 Q3 [(3, 4), (1, 254), (0, 247), (2, 253)] [] [] T3 = true) :
    PmOk a e (b x) (b y) (b x') (b y') := by
  have my_lt : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 1) + 2) < 4 := by
    have := lt_lt (b y) (2 * a + 2); have := lt_lt (b y) (2 * (a + 1) + 2); omega
  have mx_lt : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) < 4 := by
    have := lt_lt (b x) (2 * a + 2); have := lt_lt (b x) (2 * (a + 1) + 2); omega
  have mx'_lt : lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b x') (2 * a + 2); have := lt_lt (b x') (2 * (e - 1) + 2); omega
  have my'_lt : lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) < 4 := by
    have := lt_lt (b y') (2 * a + 2); have := lt_lt (b y') (2 * (e - 1) + 2); omega
  have hy0 : lt (b y) (2 * a + 2) + 2 * lt (b y) (2 * (a + 1) + 2) = 0 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit hae hen full hxy hxy' hA hE kA (fun h => by cases h)
      (fun p mask hm => ?_) (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) c1
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨hp1.1, by decide, fun z m hc => ?_⟩
    simp only [HasCode, hp1.2.1, hp1.2.2.1, hp1.2.2.2, ↓reduceIte, Bool.false_eq_true, kA.1] at hc
    rw [hc.2, one_tb, decide_eq_false hne]
  have hx3 : lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) = 3 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit hae hen full hxy hxy' hA hE kA (fun h => by cases h)
      (fun p mask hm => ?_) (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) c0
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by omega, by decide, fun z m hc => ?_⟩
      simp only [HasCode, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, ↓reduceIte, kA.1] at hc
      rw [hc.2]; revert hne mx_lt; generalize lt (b x) (2 * a + 2) + 2 * lt (b x) (2 * (a + 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    · refine ⟨hp0.1, by decide, fun z m hc => ?_⟩
      simp only [HasCode, hp0.2.2.2.2.1, hp0.2.2.2.2.2.1, hp0.2.2.2.2.2.2, ↓reduceIte, Bool.false_eq_true, kA.1] at hc
      rw [hc.2, hy0]; decide
  have hx'1 : lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = 1 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit hae hen full hxy hxy' hA hE kA (fun h => by cases h)
      (fun p mask hm => ?_) (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) c2
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by omega, by decide, fun z m hc => ?_⟩
      have hneE : E - 1 ≠ A + 1 := by omega
      simp only [HasCode, hp2.2.2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.2.2.1, hneE, hp2.2.2.2.2.2.2.2.2.2, ↓reduceIte, kA.1, kA.2.2.2.1] at hc
      rw [hc.2]; revert hne mx'_lt; generalize lt (b x') (2 * a + 2) + 2 * lt (b x') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    · refine ⟨by omega, by decide, fun z m hc => ?_⟩
      simp only [HasCode, hp2.2.2.2.2.1, hp2.2.2.2.2.2.1, hp2.2.2.2.2.2.2.1, ↓reduceIte, Bool.false_eq_true, kA.1] at hc
      rw [hc.2, hy0]; decide
    · refine ⟨by omega, by decide, fun z m hc => ?_⟩
      simp only [HasCode, hp2.2.1, hp2.2.2.1, hp2.2.2.2.1, ↓reduceIte, kA.1] at hc
      rw [hc.2, hx3]; decide
  have hy'2 : lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = 2 := by
    by_contra hne
    refine close Y bd rev tri anti isl fit hae hen full hxy hxy' hA hE kA (fun h => by cases h)
      (fun p mask hm => ?_) (fun _ _ _ hm => by simp at hm) (fun _ _ _ _ _ _ hm => by simp at hm) c3
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by omega, by decide, fun z m hc => ?_⟩
      have hneE : E - 1 ≠ A + 1 := by omega
      simp only [HasCode, hp3.2.2.2.2.2.2.2.2.2.2.1, hp3.2.2.2.2.2.2.2.2.2.2.2.1, hneE, hp3.2.2.2.2.2.2.2.2.2.2.2.2, ↓reduceIte, Bool.false_eq_true, kA.1, kA.2.2.2.1] at hc
      rw [hc.2]; revert hne my'_lt; generalize lt (b y') (2 * a + 2) + 2 * lt (b y') (2 * (e - 1) + 2) = v; intro hne hv; interval_cases v <;> first | omega | decide
    · refine ⟨by omega, by decide, fun z m hc => ?_⟩
      simp only [HasCode, hp3.2.2.2.2.1, hp3.2.2.2.2.2.1, hp3.2.2.2.2.2.2.1, ↓reduceIte, Bool.false_eq_true, kA.1] at hc
      rw [hc.2, hy0]; decide
    · refine ⟨by omega, by decide, fun z m hc => ?_⟩
      simp only [HasCode, hp3.2.1, hp3.2.2.1, hp3.2.2.2.1, ↓reduceIte, kA.1] at hc
      rw [hc.2, hx3]; decide
    · refine ⟨by omega, by decide, fun z m hc => ?_⟩
      have hneE : E - 1 ≠ A + 1 := by omega
      simp only [HasCode, hp3.2.2.2.2.2.2.2.1, hp3.2.2.2.2.2.2.2.2.1, hneE, hp3.2.2.2.2.2.2.2.2.2.1, ↓reduceIte, kA.1, kA.2.2.2.1] at hc
      rw [hc.2, hx'1]; decide
  exact ⟨hx3, hy0, hx'1, hy'2⟩

lemma mono_const {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool}
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v lo hi t : ℕ} {q : Fin N}
    (ex : ∀ k, lo ≤ k → k ≤ hi → ∃ p, Wc n (b p) s u v k)
    (step : ∀ k, lo ≤ k → k < hi → ∀ p₁ p₂, Wc n (b p₁) s u v k → Wc n (b p₂) s u v (k + 1) →
      p₁ ≠ q → p₂ ≠ q → Zo (2 * n - 1) (d p₁ q) t = true → Zo (2 * n - 1) (d p₂ q) t = true)
    (neq : ∀ k p, lo ≤ k → k ≤ hi → Wc n (b p) s u v k → p ≠ q)
    {k₁ k₂ : ℕ} (hk1 : lo ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ hi)
    {p₁ p₂ : Fin N} (hp1 : Wc n (b p₁) s u v k₁) (hp2 : Wc n (b p₂) s u v k₂)
    (hz : Zo (2 * n - 1) (d p₁ q) t = true) : Zo (2 * n - 1) (d p₂ q) t = true := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk12
  clear hk12
  induction j generalizing p₂ with
  | zero =>
    have := wc_uniq bd rev anti fit hp1 hp2
    subst this; exact hz
  | succ j ih =>
    obtain ⟨pm, hpm⟩ := ex (k₁ + j) (by omega) (by omega)
    have hprev := ih (by omega) hpm
    exact step (k₁ + j) (by omega) (by omega) pm p₂ hpm hp2
      (neq _ _ (by omega) (by omega) hpm) (neq _ _ (by omega) (by omega) hp2) hprev

lemma mono_shift {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool}
    (bd : ∀ x y, x ≠ y → d x y < 2 * (2 * n - 1))
    (rev : ∀ x y, x ≠ y → d y x + (2 * n - 1) = d x y ∨ d x y + (2 * n - 1) = d y x)
    (anti : ∀ x t, b x (t + (2 * n - 1)) = !(b x t))
    (fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true)
    {s : Bool} {u v lo hi : ℕ} {q : Fin N}
    (ex : ∀ k, lo ≤ k → k ≤ hi → ∃ p, Wc n (b p) s u v k)
    (step : ∀ k, lo ≤ k → k < hi → ∀ p₁ p₂, Wc n (b p₁) s u v k → Wc n (b p₂) s u v (k + 1) →
      p₁ ≠ q → p₂ ≠ q → Zo (2 * n - 1) (d p₁ q) (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ q) (2 * (k + 1) + 2) = true)
    (neq : ∀ k p, lo ≤ k → k ≤ hi → Wc n (b p) s u v k → p ≠ q)
    {k₁ k₂ : ℕ} (hk1 : lo ≤ k₁) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ hi)
    {p₁ p₂ : Fin N} (hp1 : Wc n (b p₁) s u v k₁) (hp2 : Wc n (b p₂) s u v k₂)
    (hz : Zo (2 * n - 1) (d p₁ q) (2 * k₁ + 2) = true) : Zo (2 * n - 1) (d p₂ q) (2 * k₂ + 2) = true := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk12
  clear hk12
  induction j generalizing p₂ with
  | zero =>
    have := wc_uniq bd rev anti fit hp1 hp2
    subst this; exact hz
  | succ j ih =>
    obtain ⟨pm, hpm⟩ := ex (k₁ + j) (by omega) (by omega)
    have hprev := ih (by omega) hpm
    exact step (k₁ + j) (by omega) (by omega) pm p₂ hpm hp2
      (neq _ _ (by omega) (by omega) hpm) (neq _ _ (by omega) (by omega) hp2) hprev

lemma ne_of_wc_sign {n N : ℕ} {b : Fin N → ℕ → Bool} {u v k u' v' k' : ℕ} {p q : Fin N}
    (hp : Wc n (b p) true u v k) (hq : Wc n (b q) false u' v' k') : p ≠ q := by
  rintro rfl
  have h1 := hp.1; rw [hq.1] at h1; cases h1

lemma ne_of_wc_y {n N : ℕ} {b : Fin N → ℕ → Bool} {u v k : ℕ} {p y : Fin N}
    (hp : Wc n (b p) false u v k) (hy0 : b y 0 = false) (hy1 : b y 1 = true) (_hn : 1 ≤ n) : p ≠ y := by
  rintro rfl
  have h1 := hp.2 0 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add, Nat.not_lt_zero, decide_false, Bool.xor_false, hy1] at h1
  cases h1

lemma ne_of_wc_y' {n N : ℕ} {b : Fin N → ℕ → Bool} {u v k : ℕ} {p y' : Fin N}
    (hp : Wc n (b p) true u v k) (hy0 : b y' 0 = false) : p ≠ y' := by
  rintro rfl
  have h1 := hp.1; rw [hy0] at h1; cases h1


private theorem cert_pm_L0_p1 : ckA 8 64 0 5 false 11 0x72113211720132012101720032007100210001020103 [(1, 1)] [] [] (.LM 13 0xa0400080400092820072020091800071800060000050000030000041420020c2004080002040 1) = true := by decide +kernel

private theorem cert_pm_L0_p0 : ckA 8 64 0 5 false 44 0x74115411341142117501650174015401350134015201420171016101410131012101751065107410541035103410521042107500650074005400350034007200520042003200710051004100310021000402040301020103 [(0, 8), (1, 254)] [] [] (.M 0 0x0 2 2 (.L 53 0x85e08185d08101e0800217800217400238400248c00269000279830270c00070c00141c00165000175800195c002b0c002aac201a64302aa40029a0002874001d08001a0800120800114820113c000f38000e2c000c2c30250c001008000c00000800002494201f78300f40200420202488002280002074001d70001c6c000f34000d28000b18000a1800061400051000060c001d08001f04000404001b000 2 33) (.L 31 0x4c91010132400131004c42414c51014c11010131400130404ca1414c61414c60411840410131800040400154c000a14000910000c28300c24301754000c0000080000185c30042020132800061400061000051000060c0018080004040 4 19)) = true := by decide +kernel

private theorem cert_pm_L0_p2 : ckA 8 64 0 5 false 36 0x750165017401540135013401520142017101610141013101210175106510541035107210521032107500650074005400350034005200420051004100310021000402040301020103 [(2, 2), (1, 254), (0, 247)] [] [] (.M 0 0x0 2 4 (.L 40 0x75a08175908101a08001d68001d64001f7400207c00228000238830230c00060c00111800134400144c00155000165430210c001908001608000d08002084201b68301244300c34202078001e70001c6400196000185c000c28000a2000081800061400051000060c001908001b040004040017000012000 2 29) (.LM 64 0x142c050a2c15082c10142800142005082815132015092010142400132005032414c62014d11815060c10141800111800090c050c2814cb2015111815101814491812470c12460c10101800060c00070c00091c000918000b24000b20000c2c000c28000e3000111800210c002084201244301240300f38302078001e70001c6400196000185c00144c00144400134400144000143000132c000b28001124000a2000092000081800061400051000060c001908000f080004040017000012000 11)) = true := by decide +kernel

private theorem cert_pm_L0_p3 : ckA 8 64 0 5 false 16 0x7401540134014201410174105410341042104100310021000402040301020103 [(3, 4), (1, 254), (0, 247), (2, 253)] [] [] (.LM 15 0x81c00071800060c000920000f0c000e3c200a24300e34000d30000c2c000614000510000b08000a080004040 7) = true := by decide +kernel

private theorem cert_pm_L1_p1 : ckA 9 128 1 6 false 15 0x832143218311431132110321031183104310821032100320031002120213 [(1, 1)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 4 (.LM 8 0xe04000c04000d38200b30200d28000b28000a240009000 1) (.LM 10 0x40c000304000610000c04000b30200718300b28000a200008000007000 3)) (.LM 6 0x30400020400040c0004080005103005000 1)) = true := by decide +kernel

private theorem cert_pm_L1_p0 : ckA 9 128 1 6 false 53 0x85216521452153218611761185116511461145116311531143118211721152114211321106210521051103118620762085206520462063208610761085106510461045108310631053104310821062105210421032100620052003200610051002100512051302120213 [(0, 8), (1, 254)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 2 2 (.M 0 0x0 2 4 (.M 0 0x0 3 1 (.L 43 0xaa6881aa588102a94002588002688002a98002ca8002db0002fb40030bc30300c00080c000c2000193006513010090c000d24001934001a64001b68001130001244302aa40029a000259000288c00248c00237c001d6c001f00001200000e00002798301e74300a38201944000c2c000b28000a10002208001e080027040004040 34 42) (.LM 24 0x2688002588002a98002994002ca8002ba4002db0002dac002aa40029a000259000288c00248c00237c001f00000e00002eb4302798300a38200a10002e0c0022080027040004040 34)) (.LM 23 0x90c00080c00060c00050c000d24000c20000d18000c14001134001130001444001550001244301754001200000e0000185c300a38200c2c000b28000a100018080004040 3)) (.L 68 0x64f1c164b1c10193c00192c06473c16502c10194000191c000f1c064b40164c2c16441c13c41c101930001910000f10000710065130164d3016491c164d1013ca10134a1011ca10101934000d1800060c00090c001924000d24001934000a10001a6400113000102c000f2800090c00124430124030123c301b6800340c002e0c001200000e000033d0202db8201c6c300a382033c80032c4002dac002ba4003194002994002584001944000d30000c2c000d28000b28000b1c000a1c00091c000a10002108001c080004040 7 25)) (.LM 21 0x90c00080c00060c000d24000c20000d1800113400103000144400134000155000154c002e0c002db8201654302dac002ba40029940025800020080016080 3)) = true := by decide +kernel

private theorem cert_pm_L1_p2 : ckA 9 128 1 6 false 45 0x861176118511651146114511631153114311821172115211421132110621032106110511862076206520462083206320432086107610851065104610451063105310621052104210321006200520061002100512051302120213 [(2, 2), (1, 254), (0, 247)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 2 4 (.M 0 0x0 3 1 (.L 38 0x9a27819a1781026840021780022780026880028980029a0002ba4002cac302c0c00070c00060c000b1c000a1800152c00152800175400185c001960002388301a6430165430269400259000218000247c00207c001f74000a24000920000810001e08001a08002304000404001d000016000 30 38) (.LM 20 0x22780021780026880025840028980027940029a000299c002aa430238830269400259000218000247c00207c001f74002a0c001e08002304001d000 30)) (.M 0 0x0 3 1 (.LM 60 0x183c060e3c160c3c101838001830060c38161730160d3010183400173006063415ca3015d528160a18101828001528000d1806103815cf30161528161428154d28134b18134a18101038000f30000e30001428000d28000c28000b18000a1800060c00070c00050c000b1c000b14000d2c000f3400103c00124000152800165430165030134830185c00185400175400185000184000173c000f38001534000d30000a240009200008100013080004040016000 15) (.LM 20 0x22700021700026880025840028980027940029a000299c002aa430238830269400259000218000247c00207c001f74002a0c001c08002304001d000 28))) (.LM 21 0x70c00060c00050c000b1c000a18000b14000d2c000c28000f34000e3000103c001038002a0c0029a820114030299c00279400258400216c001b080011080 3)) = true := by decide +kernel

private theorem cert_pm_L1_p3 : ckA 9 128 1 6 false 20 0x85216521452153218511651145115311521105218520652046206320621006200512051302120213 [(3, 4), (1, 254), (0, 247), (2, 253)] [] [] (.LM 19 0x71800061400051000040c00081c00130c000f0c00124c200e3c200920301244001140000e34000d3000102c000c2c000b28000a080009080 6) = true := by decide +kernel

private theorem cert_pm_L2R1_p1 : ckA 9 1 2 7 false 25 0x8431743164315431842174216421542143211431142104310421842074205420832073204320143014200430042003220323 [(1, 1)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 4 (.LM 13 0x180400140400185c00175800165400144c00134800124400154000114000103c000d3c200d000 1) (.LM 15 0x30400050c30061400140400144c001348001244001140001038000918000c38200a24300b28000c00000b000 1)) (.LM 9 0x30400020400050c30040830061400061000071830081c0008000 1)) = true := by decide +kernel

private theorem cert_pm_L2R1_p0 : ckA 9 1 2 7 false 58 0x8631763156316431872186217621572156217421642154218321632153214321173116311621142107310631062104218730863076305730743087208620762057205620842074206420542083207320632053204320173016301430172016201320073006300720062003200622062303220323 [(0, 8), (1, 254)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 2 2 (.M 0 0x0 2 4 (.M 0 0x0 3 1 (.L 46 0xc2da41c2ca41030b0002ca4002da40030b40032c00033c80035cc00350c00070c000d1c301134001d4407564410080c000e203012380030bc002fb8002cac002ea8002ba8002a98001d48001644002298201e74001758002200001700001300001f7800134800124400114000103c000f240025a420042420217c001d58002508002108002d040004040 41 48) (.LM 29 0x30b4002da4002ca40030bc002fb8002fb0002cac002ea8002ba8002a980022982032c00031bc0022000013000033c80033c400134800124400114000103c000f240025a42004242034cc00340c002508002d040004040 45)) (.LM 28 0x80c00070c00060c00050c000e20300d1c300b18300a1430123800113400122c001128001648001644001958001758001700001300001a6400134800124400114000103c000f24000424201c68001c080004040 3)) (.L 72 0x75430175030101d50001d40074c50175540101d54001d30001430075054175140174930150930101d44001d24001424000c24075644175244174e30175224150f24148f24130f24101d48001d3800122c000e2c00062c20060c00080c000e20301238000f24001d4800164400154000143c001654301650301e7400175800390c00340c0017000013000039e00038dc0037d80034cc0033c40031bc0036b0002fb0002ca0001f7800134800124400114000103c000f240024a020042420207c001d5800123c001030000f30000e300024080020080004040 12 29)) (.LM 25 0x80c00070c00060c000e20300d1c300b1830123800113400122c00164800154400195800185400340c0034cc0033c40031bc002fb0002c9c001a64001a6000239c201b68002308001b080 3)) = true := by decide +kernel

private theorem cert_pm_L2R1_p2 : ckA 9 1 2 7 false 49 0x8721862176215721562174216421542183216321532143211731143117211621073104310721062187307630573084307430543087208620762057205620742064207320632053204320173016301720132007300630072003200622062303220323 [(2, 2), (1, 254), (0, 247)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 2 4 (.M 0 0x0 3 1 (.L 40 0xae8901ae790102b9c002790002890002ba0002dac002eb40030b800300c00070c00060c000b1c300a18300f2c000e2800183c001838001a60002ba8002aa400279800299400269400258c001b68000e34000d30000c20002090201f8c200420201c6c001960002008001c08002804000404001f000019000 36 43) (.LM 21 0x2890002790002ba0002a9c002dac002ca8002eb4002eb0002ba8002aa400279800299400269400258c002090201f8c202fb8002f0c002008002804001f000 36)) (.M 0 0x0 3 1 (.LM 63 0x1b4c06d24c16d04c101b48001b4006d04816da4016d140101b44001a4006ca44168e4016983816ce28101b3800183800112806d44816934016d83816d738161138144f28144e28101448001340001240001738001138001038000f28000e2800062820060c00070c00050c000b1c300914300f2c000f2400113c00134400144c001838000e34000d30000c2000185c300420201b68001b60001a60001960001b5c001b50001650001a4c0013480018440011400016080004040019000 19) (.LM 21 0x2888002788002ba0002a9c002dac002ca8002eb4002eb0002ba8002aa400279800299400269400258c001f8c201e88202fb8002f0c001e08002804001f000 34))) (.LM 25 0x70c00060c00050c000b1c300a18300914300f2c000e28000f2400113c001038001344001240002f0c002fb8002eb0002ca8002a9c00278400144c001448001d84201550001d080015080 3)) = true := by decide +kernel

private theorem cert_pm_L2R1_p3 : ckA 9 1 2 7 false 22 0x8631763156316431862176215621642163211631063186307630573074307320173007300622062303220323 [(3, 4), (1, 254), (0, 247), (2, 253)] [] [] (.LM 21 0x61400041420071800040c00081c00150c00110c00155000144c00134800114000103c000f38001234000e34000d30000920000b30200a24000b08000a080 5) = true := by decide +kernel

private theorem cert_pm_L2R2_p1 : ckA 10 257 2 7 false 19 0x9431543194215421432114311421043104219420542093204320143014200430042003220323 [(1, 1)] [] [] (.M 0 0x0 0 1 (.M 0 0x0 0 4 (.LM 9 0x1204001004001148200f40201138000f38000e34000b34200b000 1) (.LM 12 0x30400050c300614001004000f40200f38000e30000818000a30200920300a000009000 1)) (.LM 8 0x30400020400050c3004083006140006100007183007000 1)) = true := by decide +kernel

private theorem cert_pm_L2R2_p0 : ckA 10 257 2 7 false 62 0x96317631563164319721872196217621572156217421642154219321832163215321432117311631162114210731063106210421973087309630763057307430972087209620762057205620942074206420542093207320632053204320173016301430172016201320073006300720062003200622062303220323 [(0, 8), (1, 254)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 2 2 (.M 0 0x0 2 4 (.M 0 0x0 3 1 (.L 48 0xcefac1ceeac1033b8002eac002fac0033bc0035cc0036d40038d80039e030390c00070c000d1c301134001e4407964410080c000e20301238001e480033c80032c4002eb40031b0002db0002ca0001f780016440024a020175830207c002400001700001300000f4c20228000114000103c000f240030bc3027ac202388300424201e580027080023080030040004040 43 51) (.LM 27 0x33bc002fac002eac0033c80032c40032b8002eb40031b0002db0002ca00024a02035cc0034c8002400001300000f4c2036d40036d0000f240037d83030bc3027ac20042420370c0027080030040004040 47)) (.LM 28 0x80c00070c00060c00050c000e20300d1c300b18300a1430123800113400122c001128001648001644001958001758301a64001700001300000f4c201c6800114000103c000f24001d70300424201d080004040 3)) (.L 72 0x79430179030101e50001e40078c50179540101e54001e30001430079054179140178930150930101e44001e24001424000c24079644179244178e30179224150f24148f24130f24101e48001e3800122c000e2c00062c20060c00080c000e20301238000f24001e4800164400154000143c001758301754301750301f78003d0c00370c001700001300003cf42036dc200f4c203cec003be80036d00034c8003ab80032b8002ea800207c00114000103c000f240026a8202180300424201e5800124400123c001030000f30000e300026080021080004040 12 30)) (.LM 25 0x80c00070c00060c000e20300d1c300b1830123800113400122c00164800154400195800185400370c0036dc2036d00034c80032b8002ea4001a64001a600025a4201b68302508001b080 3)) = true := by decide +kernel

private theorem cert_pm_L2R2_p2 : ckA 10 257 2 7 false 53 0x97218721962176215721562174216421542193218321632153214321173114311721162107310431072106219730873076305730943074305430972087209620762057205620742064207320632053204320173016301720132007300630072003200622062303220323 [(2, 2), (1, 254), (0, 247)] [] [] (.M 0 0x0 2 1 (.M 0 0x0 2 4 (.M 0 0x0 3 1 (.L 43 0xbaa981ba998102ea4002998002a98002ea80030b80031c00033c40034cc30340c00070c00060c000b1c300a18300f2c000e2800193c001938001b64001c6c002eb4002db00029a0002c9c00289c002794001d70000e34000d30000c20002ba8302298202194201e74301a64300420202208001e08002b04000404002100001a000 38 46) (.LM 22 0x2a98002998002ea8002da40030b8002fb40031c00031bc002eb4002db00029a0002c9c00289c0027940032c4302ba830229820219420320c002208002b040021000 38)) (.M 0 0x0 3 1 (.LM 64 0x1c4c07124c17104c101c48001c40071048171b40171140101c44001b40070a4416ce4016d938170e28101c3800193800112807144816d340171938171838165138144f28144e28101448001340001240001838001138001038000f28000e2800062820060c00070c00050c000b1c300914300f2c000f2400113c00134400144c001650001938000e34000d30000c20001a64301a60301758300420201c6c001c64001b64001c60001c50001b4c001348001944001140001708000404001a000 19) (.LM 22 0x2a90002990002ea8002da40030b8002fb40031c00031bc002eb4002db00029a0002c9c00289c0027940032c4302ba830219420209020320c002008002b040021000 36))) (.LM 25 0x70c00060c00050c000b1c300a18300914300f2c000e28000f2400113c00103800134400124000320c0031c82031bc002fb4002da400298c00144c001448001f8c201550301f080015080 3)) = true := by decide +kernel

private theorem cert_pm_L2R2_p3 : ckA 10 257 2 7 false 22 0x9631763156316431962176215621642163211631063196307630573074307320173007300622062303220323 [(3, 4), (1, 254), (0, 247), (2, 253)] [] [] (.LM 21 0x61400041420071800040c00081c00150c00110c00145420104420144c00134800103c000f38001234000e34000d30000920000b30200a24300b08000a080 5) = true := by decide +kernel

private theorem cert_L0_M1_R2_R0_pos1 : ckA 9 128 0 5 true 20 0x62015201420132018101710161012101841054103410821042104100310021000402040301020103 [] [(13, 6, 6), (6, 14, 6)] [] (.L 37 0x38718100e1c000e1803851c138418139314139310101314000714001310014d4c110d4c13461411c61413461010071800091c001338000a24000f38300b2830081c301348001244001140001334001030000d1800061400061000051000060c000b08000f04000404000c000008000 6 14) = true := by decide +kernel

private theorem cert_L0_M1_R2_R0_pos2 : ckA 9 64 0 5 true 25 0x8401540134017201420132018101710141012101841074105410341082107210421032104100310021000402040301020103 [] [(17, 6, 6), (6, 18, 6)] [] (.L 45 0x4871410121c00121400071401c54814981414951411c81410181400151400081401515414461412061416031411460c10060c000818000b20001548000c2c00180c001760201354200d3030092030175800165000184800154400144000133c000e34000a2400081c00111800061400051000060c001008000e08001204000404000f00000a000 5 18) = true := by decide +kernel

private theorem cert_L0_M1_R2_R0_pos0 : ckA 10 320 0 5 true 18 0x720132019101810171012101941054103410921042104100310021000402040301020103 [] [(13, 6, 6), (6, 14, 6)] [] (.L 35 0x38718100e1c000e1803851c138418139114139110101114000714001110014d44110d4413461411c61413461010071800091c001138000a24001044200f38300b2830081c301134001030000d1800061400061000051000060c000b08000f04000404000c000008000 6 14) = true := by decide +kernel

private theorem cert_L0_M1_R2_BASE : ckA 8 64 0 5 true 26 0x75016501540135017201520132017101610141013101210174105410341072104210420032004100310021000402040301020103 [] [] [(6, 18, 6, 6, 17, 6)] (.R 40 0x121800091402c81c14831812461414950c10144400060c001650000918001758000b24000b2000185c000c2c00150c001960301354201244300d30300a2430154800144000103c001338000f3800081c00081800071400061400051000190c00060c001008000d08001204001104000404000e00000a000 6 18 6 6 17 6 (.LM 14 0xb0402c70410070401c904100904024604100b1c00091c00060402c51c12451c12c9141191041011180 1)) = true := by decide +kernel

private theorem cert_L1_M1_R2_R0_pos3 : ckA 9 0 1 6 true 30 0x861183117311631153114311821172113211032185207520652046208320732063206210521042103210062005200320061002100512051302120213 [] [(22, 8, 9), (8, 23, 9)] [] (.L 64 0x5cc1410173000171405cd3015c81410173400172005c73415c63015c12015db1c15db18121d04101d20001b1c000d1c001b1802167411d66c11966c175b58134b1c15881c13481c158818175c04100c14000d30000d20001034001b5c001140000d2c001c04001244300e34301d70001d6c001c6c001b68001a64001960001b58001854001550001348000f38000b28000a24001620000b1c00081c000c18000818000c14000814000910001d0c00050c001308001704000404001400000f000 5 23) = true := by decide +kernel

private theorem cert_L1_M1_R2_R0_pos1 : ckA 10 256 1 6 true 27 0x731163115311431192118211721132110321952065204620932063206210521042103210062005200320061002100512051302120213 [] [(20, 8, 9), (8, 21, 9)] [] (.L 53 0x54c14101530001514054d30154814101534001520054734154630154620155a1c155a18101a1c000d1c001a1801d468119468134b1c15081c13481c150818100c14000d30000d20000f34001a5400103c000d2c001654301140300e34301a6400196000185c001a5000174c001348000b28000a24001420000b1c00081c000c18000818000c1400081400091000050c001108001604000404001200000e000 5 21) = true := by decide +kernel

private theorem cert_L1_M1_R2_R0_pos2 : ckA 10 128 1 6 true 28 0x9611931183114311921182113211032195208520652046209320832063206210521042103210062005200320061002100512051302120213 [] [(22, 8, 9), (8, 23, 9)] [] (.L 62 0x5cc1410173000171405cd3015c81410173400172005c73415c63015c12015d91c15d918121b04101b2000191c000d1c00191802166c11d66411966416d958134b1c15881c13481c15881816da04100c14000d30000d20001034001b6400195c001140000d2c001a04001868201864201244300e34301b68001958001854001550001348000f38000b28000a24001620000b1c00081c000c18000818000c14000814000910001b0c00050c001308001704000404001400000f000 5 23) = true := by decide +kernel

private theorem cert_L1_M1_R2_R0_pos0 : ckA 11 640 1 6 true 25 0x83114311a2119211821132110321a52065204620a32063206210521042103210062005200320061002100512051302120213 [] [(20, 8, 9), (8, 21, 9)] [] (.L 51 0x54c14101530001514054d3015481410153400152005473415463015462015581c15581810181c000d1c00181801d460119460134b1c15081c13481c150818100c14000d30000d20000f3400185400103c000d2c001760201654301140300e3430185000174c001348000b28000a24001420000b1c00081c000c18000818000c1400081400091000050c001108001604000404001200000e000 5 21) = true := by decide +kernel

private theorem cert_L1_M1_R2_BASE : ckA 9 128 1 6 true 35 0x86117611651146118311631143118211721152114211321105210321852065204620452083206320532063105310431062105210421032100620061002100512051302120213 [] [] [(6, 27, 9, 6, 26, 9)] (.R 55 0xf24001b18048d3013ca2416c31816de0c10060c001d68000a18000a14001f74000f2800207c00123c001138001234002180001348001344001e0c002284301c78201b6830144c30103c301038301e6c001d64001960001c5c00185c001958001754001244000f38000d30000c2c000d28000c24000a24000b2000092000081c000a1400061400071000220c00050c001608001408001b04001a040004040015000010000 6 27 9 6 26 9 (.LM 34 0xb0402d104101104044c04100c04030f04100f04044e2c13ca0410113000112c000e2c000a0404523014522c148c2c14482c13882c144e20128604128504101230000f30000e2000060400050404893013c930148f24138f2013c920104614119a04101a180 1)) = true := by decide +kernel

private theorem cert_L2_M1_R1_R0_pos3 : ckA 9 0 2 7 true 28 0x8431743164315431872176215721742183216321532143211631143106310431863076305730743073201730172007200622062303220323 [] [(4, 1, 2), (1, 5, 5)] [] (.L 37 0x6c604101b0400060406d304118504118404100610000718001b4c00144c00081c001550000920001654000a24001b68001a6400196000175800144800124400184000114000123c001038000f34000e30000b28001b1800061400170c00040c000d08000b08001304000404000c000 1 27) = true := by decide +kernel

private theorem cert_L2_M1_R1_R0_pos1 : ckA 10 2 3 8 true 29 0x95418541754165419831873168318531943174316431543127412541074105419740874068408540843028401840183008300732073304320433 [] [(4, 1, 2), (1, 5, 5)] [] (.L 38 0x70604101c0400060407140411850411840410061000071830081c001c50001550000920001654000a24001c6c001b68001a6400175800154c00134800194400124400134000113c000b28000e40200d3c20185c000c2c001c1800061400180c00040c000e08000c08001404000404000d000 1 28) = true := by decide +kernel

private theorem cert_L2_M1_R1_R0_pos2 : ckA 10 1 3 8 true 29 0x95418541754165419831873168318531943174316431543127412541074105419740874068408540843028402830183008300732073304320433 [] [(5, 1, 5), (1, 6, 8)] [] (.L 38 0x70704101c0400070407140411c60411c50410071400081c001c50001550000920001654000a24001c6c001b68001a6400175800154c00134800194400124400134000113c000b28000e40200d3c20041420185c000c2c001c1c00071800180c00040c000e08000c08001404000504000d000 1 28) = true := by decide +kernel

private theorem cert_L2_M1_R1_R0_pos0 : ckA 11 5 4 9 true 30 0xa651965186517651a941984179419641a5418541754165413851365108510651a8509850795096509540395029502940194009400842084305420543 [] [(5, 1, 5), (1, 6, 8)] [] (.L 39 0x74704101d0400070407550411c60411c50410071400081c300920001d54001654000a24001758000b28001d70001c6c001b6800185c00165000144c001a48001348001444001240000c2c000f44200e40200414201960000d30001d1c00071800190c00040c000f08000d08001504000504000e000 1 29) = true := by decide +kernel

private theorem cert_L2_M1_R1_BASE : ckA 9 1 2 7 true 52 0x8631763156318431743164315431872186217621572156217421642154218321632153214321163114310631043186307630573056308430743064305430542073206320532043201730163014301720142013200730063004300720042003200622062303220323 [] [] [(6, 1, 2, 12, 1, 5)] (.R 288 0x524c01469a81c27901c07581915501591501a474415911c15910415c70415870414c70414870413c70413070411870410309c00309000305800245400164800164400291c00161c001304001204000f040007040587c01c019c1567901c019015974815974415d24415971c15c81c1a411c15f30414f00414b00414700413f00411f00410335c00275400174800174400172000171c00330400300405459c1cc85c19c15415d3481b0c481b084815d34415d22015c9201b032015c91c13051c154b141306141a67041ce4041c2404130304101724003320002c2000080c000f24300e2030133c00123c00123800133000123000122000339000309000279000174c002c48002b48002a4800174800164800164400173c00172400301c00291c00091c002704000704000d1c30299c002790001a5c00195800304c00304800304400303c00123c00113800103400332000301c002714002b040033c80032c40030bc0031b8002fb8002eb4002ca8002ba8002aa4002aa00029a0002998002898002798002694002f8c002e8c00278c00268c002388002d8400258400228400238000217c001b68001b6400245400165000155000174c001748001348002a4400294400164400154400134400124400154000114000173c001330001230000f3000152c001028000d28000b28001704001604001504001e80201d7c2017583017543006302004282033c80032c40030bc0031b8002fb8002eb4002cac002ca8002ba8002aa4002aa00029a000309c00299c002998002898002798002694003390003090002790002e8c00278c00268c00238800258400228400238000217c001c6c001b68001b64001a5c00185c00195800175800245400165000155000304c00174c003048002c48002b48002a48001648001348003044002a4400294400154400144400134400124400114000303c00173c00133c00123c001238001138001034002c30001330001230000f30000d28000b28001724003320002c2000122000092000301c00291c00131c00121c00111c000f1c000c1c00091c00081c000c18000718002714000c14000b1400071400061400330c002c0c002b0c000c0c00090c00080c00060c001e08001c08003304003004002b04002904002704002404001704001604001504000c04000704000604000504000404000304001d000018000 6 1 2 12 1 5 (.LM 28 0x120404ab04149704149604102b4800170400160404acac14aaac14aca815b00415d30415cf04103058002c48002a48001304000f0404aab01c14581a914814cc0413cc04103090003050001650002a44000c040 1)) = true := by decide +kernel

private theorem cert_L2_M1_R2_R0_pos3 : ckA 10 1 2 7 true 14 0x97219621862176215621642193216321163106310760062206230322 [] [(11, 3, 20), (3, 12, 20)] [] (.LM 20 0xc0c00c730130d0c100d0c00070c00cb3410cb1c100b1c000d2c000b28000a24000920000818000614000414200d30000c1c000d080004040007000 3) = true := by decide +kernel

private theorem cert_L2_M1_R2_R0_pos1 : ckA 11 513 2 7 true 16 0xa721972196218621762156216421a32193216321163106310760062206230322 [] [(12, 3, 20), (3, 13, 20)] [] (.LM 22 0xd0c00c734134e0c100e0c00070c00cc3810cc1c100c1c000e30000c2c000b28000a24000918000614000f3830081c300414200e34000d1c000f080004040008000 3) = true := by decide +kernel

private theorem cert_L2_M1_R2_R0_pos2 : ckA 11 257 2 7 true 14 0xa721a6219621762156216421a3216321163106310760062206230322 [] [(11, 3, 20), (3, 12, 20)] [] (.LM 20 0xc0c00c730130d0c100d0c00070c00cb3410cb1c100d2c000b1c000a2c200a24000920000818000614000414200d30000c1c000d080004040007000 3) = true := by decide +kernel

private theorem cert_L2_M1_R2_R0_pos0 : ckA 12 1281 2 7 true 16 0xb721a721a6219621762156216421b321a3216321163106310760062206230322 [] [(12, 3, 20), (3, 13, 20)] [] (.LM 22 0xd0c00c734134e0c100e0c00070c00cc3810cc1c100e30000c1c000b30200b28000a24000918000614000f3830081c300414200e34000d1c000f080004040008000 3) = true := by decide +kernel

private theorem cert_L2_M1_R2_R1_pos3 : ckA 10 1 2 7 true 45 0x972187219621862176215721562194218421742164215421932183216321532143211631143106310431963086307630573056309430843074306430732063205320432017301720132007600730072003200622062303220323 [] [(36, 3, 0), (3, 37, 0)] [(7, 42, 20, 7, 41, 20)] (.R 208 0x783a816c3a81a839c1a838c1a838810e37810db781a837810e36c18df6c10df6c18de6c1a816c16de1c17861c1ac31c1a831c1a431c1a031c19c31c19831c18c31c18831c17a31818c3181a6c0c1a2b0c19eb0c18eb0c1a640c1a240c19e40c19a40c18e40c18a40c17e40c17a40c11c60c18a30416df04101f6c00071800060c000a1830237c002378000e28000d2800230400278c002788001038000f34002a9c00289c002998002898002990002a8c002a8800237c002a7800144000133c000d28001e1c002a0c00290c00280c00270c00240c00230c002a04002ca4002ba4002aa4002ba00029a0002b9c002a9c002998002898002798002b8c002a8c00248c002a88002788002688002488002388002284002a78002478002378002278001f78001e74002170001d70001f6c001e6c001c6800155000154c001038000e34000d30000c2c000e24000a24000b20001b1c001b0400196c20186820165430114030113c300524200420202cac002ca4002ba4002aa4002ba00029a0002b9c002a9c00289c002998002898002798002990002890002790002690002b8c002a8c00278c00248c002a8800278800268800248800238800228400247c00237c00207c002a78002478002378002278001f78001e74002170001d70001f6c001e6c001c6800175800155000154c00124400144000133c001038000f34000e34000d30000c2c000e28000d28000e24000a24002b1c00261c00221c001e1c001b1c000718002c0c002b0c002a0c00290c00280c00270c00260c00240c00230c00220c001f0c001e0c00070c00060c00050c001908001708002a04002304002204002004001f04001b040004040018000012000 7 42 20 7 41 20 (.LM 42 0x1f1c07de1c17db1c17c11c101e1c001b1c00070407a31c16e31c11e30410231c00070408e21c11e20410221c08a71c10271c09e61c10261c09a81c10281c0a2b1c19ea1c18ea1c18aa1c17aa1c16ea1c102b1c002a1c0ae91c1aa91c1a291c19a91c16c31c102a9c002a8c002a88002a78002a6c002a1c00291c001b0c0 7)) = true := by decide +kernel

private theorem cert_L2_M1_R2_R1_pos1 : ckA 11 513 2 7 true 44 0xa72197218721a621862176215721562194218421742164215421a32183216321532143211631143106310431a630763057305630a43074306430732063205320432017301720132007600730072003200622062303220323 [] [(34, 3, 0), (3, 35, 0)] [(7, 40, 20, 7, 39, 20)] (.R 210 0x703a01643a01a03941a03841a038010e17010d9701a037010e164185d6410dd64185c641a0164165c1c17061c1a431c1a031c19c31c19831c19431c19031c18431c18031c17211818431819ea0c19a90c19690c18690c19e20c19a20c19620c19220c18620c18220c17620c17220c11c60c182104165d04101d6400071800060c000a18302174002170000e28000d28002104002584002580001038000f3400289400269400279000269000278800288400288000217400287000134000123c000d28001c1c00280c00270c00260c00250c00220c00210c0028040026a0202a9c00299c00289c00299800279800299400289400279000269000259000298400288400228400288000258000248000228000218000207c002174002870002270002170002070001d70001c6c001f68001b68001d64001c64001a6000144c001448001038000e34000d30000c2c000e24000a24000b2000191c001904002ba8302ba4301e7430176420166020155030114030113c300524200420202a9c00299c00289c00299800279800299400289400269400279000269000259000278800268800258800248800298400288400258400228400288000258000248000228000218000207c002274002174002870002270002170002070001d70001c6c001f68001b68001d64001c64001a6000144c00144800134000123c001038000f34000e34000d30000c2c000e28000d28000e24000a2400291c00241c00201c001c1c00191c000718002b0c002a0c00290c00280c00270c00260c00250c00240c00220c00210c00200c001d0c001c0c00070c00060c00050c001708001508002804002104002004001e04001d040019040004040016000011000 7 40 20 7 39 20 (.LM 42 0x1d1c075c1c17591c17411c101c1c00191c00070407211c16611c11e10410211c00070408601c11e00410201c08251c10251c09641c10241c09261c10261c09a91c19681c18681c18281c17281c16681c10291c00281c0a671c1a271c19a71c19271c16431c10289400288400288000287000286400281c00271c00190c0 7)) = true := by decide +kernel

private theorem cert_L2_M1_R2_R1_pos2 : ckA 11 257 2 7 true 48 0xa72197218721a62196218621762157215621a4219421742164215421a321932183216321532143211631143106310431a6309630763057305630a430943074306430732063205320432017301720132007600730072003200622062303220323 [] [(37, 3, 0), (3, 38, 0)] [(7, 44, 20, 7, 42, 20), (7, 44, 20, 7, 43, 20)] (.R 225 0x783b016c3b01b03a01b03901b038c10e47810db781b037810e46c191f6c10df6c191e6c1b016c16de1c17861c1b431c1b031c1ac31c1a831c1a431c1a031c19c31c19031c18c31c17a4181903181aef0c1a6d0c1a2d0c192d0c17ea0c1ae50c1aa50c1a650c1a250c19e50c19250c18e50c17e50c17a50c11c60c18e40416df04101f6c00071800060c000a1830247c002478000e28000d2800240400289000288c001038000f34002fac002cac002ca00029a0002a9c00299c002c90002c8c002a7c00247c002c7800144000133c000d28001e1c002c0c002b0c002a0c00290c00280c00250c00240c002c040029b02029ac202294202da8002ca8002ba8002da4002aa4002da0002ca0002a9c00299c00289c002d90002c90002590002c8c00288c00278c00258c00248c00238800247c002c78002578002478002378001f78001e74002270001d70001f6c001e6c001c6800155000154c001038000e34000d30000c2c000e24000a24000b20001b1c001b04002eb430207c30196c20186820165430114030113c300524200420202fb8002fac002cac002da8002ca8002ba8002da4002aa4002da0002ca00029a0002a9c00299c00289c002b94002a94002994002894002794002d90002c90002890002590002c8c00288c00278c00258c00248c002388002180002a7c00257c00247c002c78002578002478002378001f78001e74002270001d70001f6c001e6c001c6800175800155000154c00124400144000133c001038000f34000e34000d30000c2c000e28000d28000e24000a24002d1c00271c00231c001e1c001b1c000718002f0c002d0c002c0c002b0c002a0c00290c00280c00270c00250c00240c00230c001f0c001e0c00070c00060c00050c001908001708002c04002404002304002104001f04001b040004040018000012000 7 44 20 7 42 20 (.R 0 0x0 7 44 20 7 43 20 (.LM 45 0x1f1c07de1c17db1c17c11c101e1c001b1c00070407a41c16e41c11e40410241c00070409231c11e30410231c08e81c10281c0a271c10271c09e91c10291c0a6d1c1a2c1c192c1c18ec1c17ac1c16ec1c102d1c002c1c0b2b1c1b6a1c1b2a1c1aea1c1a6a1c19ea1c16c31c102ca0002c90002c8c002c78002c6c002c1c002b1c002a1c001b0c0 7))) = true := by decide +kernel

private theorem cert_L2_M1_R2_R1_pos0 : ckA 12 1281 2 7 true 45 0xb721a7218721b62196218621762157215621a4219421742164215421b32183216321532143211631143106310431b630763057305630b43074306430732063205320432017301720132007600730072003200622062303220323 [] [(34, 3, 0), (3, 35, 0)] [(7, 41, 20, 7, 39, 20), (7, 41, 20, 7, 40, 20)] (.R 223 0x703a41643a41a43941a43841a438010e17010d9701a437010e164185d6410dd64185c641a4164165c1c17061c1a831c1a431c1a031c19c31c19831c19431c19031c18431c18031c1721181843181a2b0c19aa0c196a0c186a0c17670c1a220c19e20c19a20c19620c19220c18620c18220c17620c17220c11c60c182104165d04101d6400071800060c000a18302174002170000e28000d28002104002584002580001038000f34002ba00029a000299400269400279000269000298400298000277400217400297000134000123c000d28001c1c00290c00280c00270c00260c00250c00220c00210c0029040026a42026a0201f88202a9c00299c00289c002a98002798002a94002994002790002690002590002a8400298400228400298000258000248000228000218000207c002174002970002270002170002070001d70001c6c001f68001b68001d64001c64001a6000144c001448001038000e34000d30000c2c000e24000a24000b2000191c001904002cac302ca8301e7430176420166020155030114030113c300524200420202ba00029a0002a9c00299c00289c002a98002798002a94002994002694002790002690002590002888002788002688002588002488002a8400298400258400228400298000258000248000228000218000207c002774002274002174002970002270002170002070001d70001c6c001f68001b68001d64001c64001a6000144c00144800134000123c001038000f34000e34000d30000c2c000e28000d28000e24000a24002a1c00241c00201c001c1c00191c000718002c0c002b0c002a0c00290c00280c00270c00260c00250c00240c00220c00210c00200c001d0c001c0c00070c00060c00050c001708001508002904002104002004001e04001d040019040004040016000011000 7 41 20 7 39 20 (.R 0 0x0 7 41 20 7 40 20 (.LM 45 0x1d1c075c1c17591c17411c101c1c00191c00070407211c16611c11e10410211c00070408601c11e00410201c08251c10251c09641c10241c09261c10261c09aa1c19691c18691c18291c17291c16691c102a1c00291c0a681c1aa71c1a671c1a271c19a71c19271c16431c10299400298400298000297000296400291c00281c00271c00190c0 7))) = true := by decide +kernel

private theorem cert_L2_M1_R2_R2_pos3 : ckA 10 256 2 7 true 30 0x972187217621572194218421742154219321832163215321432116311431063104319630763057307430732017301720073007200622062303220323 [] [(4, 1, 2), (1, 6, 5)] [(3, 25, 0, 3, 24, 0)] (.R 26 0x1c6c000b2800190c001d70301664201550300c2c30185000174c00134800164400124400134000113c001038000f34000718000714001d0c00040c000e08000c08001504001404000404000d000 3 25 0 3 24 0 (.LM 19 0x50401540411470410141400070405031415180c11c60411c40410071000050c00071430175000081c001a5c000920001b68000a2400180c0 1)) = true := by decide +kernel

private theorem cert_L2_M1_R2_R2_pos1 : ckA 11 514 3 8 true 31 0xa831983187316831a531953185316531a43194317431643154312741254107410541a7408740684085408430284018401830084008300732073304320433 [] [(4, 1, 2), (1, 6, 5)] [(3, 26, 0, 3, 25, 0)] (.R 28 0x1c6c000b28001a0c001768201d7000185000144c001748001348001444001240000c2c001e74301654300f44200e40200d30301954000718000714001e0c00040c000f08000d08001604001504000404000e000 3 26 0 3 25 0 (.LM 18 0x50401550411470410151400070405431415590c11c60411c40410071000050c00081c300814301854000920001b60000a2400190c0 1)) = true := by decide +kernel

private theorem cert_L2_M1_R2_R2_pos2 : ckA 11 513 3 8 true 31 0xa831983187316831a531953185316531a43194317431643154312741254107410541a7408740684085408430284028301830084008300732073304320433 [] [(6, 1, 5), (1, 7, 8)] [(3, 26, 0, 3, 25, 0)] (.R 29 0x1c6c000b28001a0c001768201d7000185000144c001748001348001444001240000c2c001e74301654300f44200e40200d3030041820195400081c000814001e0c00040c000f08000d08001604001504000604000e000 3 26 0 3 25 0 (.LM 17 0x50401550411480410151400080405431415590c12070412060410081800050c000814301854000920001b60000a2400190c0 1)) = true := by decide +kernel

private theorem cert_L2_M1_R2_R2_pos0 : ckA 12 1029 4 9 true 32 0xb941a94198417941b641a64196417641b541a5418541754165413851365108510651b85098507950965095403950295029401940095009400842084305420543 [] [(6, 1, 5), (1, 7, 8)] [(3, 27, 0, 3, 26, 0)] (.R 29 0x1d70000c2c001b0c00186c201e7400195400155000184c00144c001548001344000d30001f78301758301048200f44200e34300418201a5800081c000814001f0c00040c001008000e08001704001604000604000f000 3 27 0 3 26 0 (.LM 18 0x504015604114804101614000804058314159a0c12070412060410081800050c000920300914301958000a24001c64000b28001a0c0 1)) = true := by decide +kernel

private theorem cert_L2_M1_R2_BASE : ckA 10 257 2 7 true 41 0x97218721762157219421842174215421932183216321532143211631143106310431963076305730563094307430643074206420542073206320532043201730172013200730072003200622062303220323 [] [] [(3, 36, 0, 3, 35, 0), (5, 1, 2, 8, 1, 5)] (.R 48 0x269400154800144400154000240c002190202798002278001e74002170001d70001e6c001c68001654001650001034000c2c000b28000d20000a1c00289c30207c30196c20186820175830134830134430052020041c20237c00155000124400103c000f38000f30000d30000e2c000d1800061400280c00050c001908001708002004001f040004040018000013000 3 36 0 3 35 0 (.R 32 0x5153c151538154f38150b38144b3815112c13460411460410153c00123c00112c000604054c3c148c3c15523014522c148c2c119f04101230001f1805503c148d3017c31817e30c10060c00091830227c000d24000d2000258800123400230c0 5 1 2 8 1 5 (.LM 15 0xe04039404101404050f04100f0403d204101204048d04100d0405113813480410143c0014380011380008040 1))) = true := by decide +kernel


private lemma case_L0 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (he : e = a + 5) (hen : e < n - 2)
    (full' : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m))) (ha0 : a = 0) : False := by
  subst ha0 he
  have hae3 : 0 + 3 < 0 + 5 := by decide
  have hen' : 0 + 5 < n - 1 := by omega
  have Yb := lay_of (n := n) (Z := 8) (f := 64) (l := [0, 1, 2, 3, 4, 5, 6, n - 2]) rfl (show 0 < 8 ∧ 8 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  have hpm : PmOk 0 5 (b x) (b y) (b x') (b y') :=
    pm_of_certs Yb bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 0) (E := 5)
      (show 0 + 2 < 8 by decide) ⟨show 0 + 3 < 5 by decide, show 5 < 8 by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
      (by decide) (by decide) (by decide) (by decide)
      cert_pm_L0_p1 cert_pm_L0_p0 cert_pm_L0_p2 cert_pm_L0_p3
  obtain ⟨q0, hq0⟩ := full' false 0 1 4 (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inl (by decide)) (by simp)
  have hR0_step : ∀ k, 6 ≤ k → k < n - 2 → ∀ p₁ p₂, Wc n (b p₁) true 0 1 k → Wc n (b p₂) true 0 1 (k + 1) →
      p₁ ≠ q0 → p₂ ≠ q0 → Zo (2 * n - 1) (d p₁ q0) 5 = true → Zo (2 * n - 1) (d p₂ q0) 5 = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d q0 p₂) 5 = true := by
      rw [Zo_rev (rev p₂ q0 hne2) (bd p₂ q0 hne2) (bd q0 p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ q0) 5 <;> simp_all
    rcases (show k = 6 ∨ (6 < k ∧ k + 1 = n - 2) ∨ (6 < k ∧ k + 1 < n - 2) by omega) with
      rfl | ⟨hk6, hkR⟩ | ⟨hk6, hkR⟩
    · have Y := lay_of (n := n) (Z := 9) (f := 128) (l := [0, 1, 2, 3, 4, 5, 6, 7, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 0) (E := 5)
        (show 0 + 2 < 9 by decide) ⟨show 0 + 3 < 5 by decide, show 5 < 9 by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M1_R2_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 6) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 1) (r := 2) (by decide) (by decide) (show 1 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e1 e2; rw [ps_val (e := 1) (r := 2) (by decide) (by decide) (show 1 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 9) (f := 64) (l := [0, 1, 2, 3, 4, 5, 6, k, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 0) (E := 5)
        (show 0 + 2 < 9 by decide) ⟨show 0 + 3 < 5 by decide, show 5 < 9 by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M1_R2_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 1) (r := 2) (by decide) (by decide) (show 1 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        rw [← hkR] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e1 e2; rw [ps_val (e := 1) (r := 2) (by decide) (by decide) (show 1 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 320) (l := [0, 1, 2, 3, 4, 5, 6, k, k + 1, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 0) (E := 5)
        (show 0 + 2 < 10 by decide) ⟨show 0 + 3 < 5 by decide, show 5 < 10 by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L0_M1_R2_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 1) (r := 2) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e1 e2; rw [ps_val (e := 1) (r := 2) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR0 : ∀ k₁ k₂, 6 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true 0 1 k₁ → Wc n (b p₂) true 0 1 k₂ →
      Zo (2 * n - 1) (d p₁ q0) 5 = true → Zo (2 * n - 1) (d p₂ q0) 5 = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const bd rev anti fit
      (fun k hk1 hk2 => full' true 0 1 k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by decide)) (fun h => by
          have hk : k ∈ ({0, 1, 5} : Finset ℕ) := by rw [← h.2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p _ _ hp => ne_of_wc_sign hp hq0) h1 h12 h2 hp1 hp2 hz
  refine close Yb bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 0) (E := 5)
    (show 0 + 2 < 8 by decide) ⟨show 0 + 3 < 5 by decide, show 5 < 8 by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => hpm)
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L0_M1_R2_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
  intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
  have w_hc1 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
  have w_hc2 := hc_std (s := true) (u := 0) (v := 1) (k := 7) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
  have w_hc3 := hc_std (s := false) (u := 0) (v := 1) (k := 4) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
  have w_hc4 := hc_std (s := true) (u := 0) (v := 1) (k := 6) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
  rw [ps_val (e := 1) (r := 2) (by decide) (by decide) (show 1 < 8 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 2) (by decide) (by decide) (show 1 < 8 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have e1 := wc_uniq bd rev anti fit w_hc1 hq0; have e3 := wc_uniq bd rev anti fit w_hc3 hq0; subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 6 (n - 2) le_rfl (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz


private lemma case_L1 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (he : e = a + 5) (hen : e < n - 2)
    (full' : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m))) (ha1 : a = 1) : False := by
  subst ha1 he
  have hae3 : 1 + 3 < 1 + 5 := by decide
  have hen' : 1 + 5 < n - 1 := by omega
  have Yb := lay_of (n := n) (Z := 9) (f := 128) (l := [0, 1, 2, 3, 4, 5, 6, 7, n - 2]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  have hpm : PmOk 1 6 (b x) (b y) (b x') (b y') :=
    pm_of_certs Yb bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 1) (E := 6)
      (show 1 + 2 < 9 by decide) ⟨show 1 + 3 < 6 by decide, show 6 < 9 by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
      (by decide) (by decide) (by decide) (by decide)
      cert_pm_L1_p1 cert_pm_L1_p0 cert_pm_L1_p2 cert_pm_L1_p3
  obtain ⟨q0, hq0⟩ := full' false 2 6 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by decide)) (by simp)
  have hR0_step : ∀ k, 7 ≤ k → k < n - 2 → ∀ p₁ p₂, Wc n (b p₁) true 1 2 k → Wc n (b p₂) true 1 2 (k + 1) →
      p₁ ≠ q0 → p₂ ≠ q0 → Zo (2 * n - 1) (d p₁ q0) 7 = true → Zo (2 * n - 1) (d p₂ q0) 7 = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d q0 p₂) 7 = true := by
      rw [Zo_rev (rev p₂ q0 hne2) (bd p₂ q0 hne2) (bd q0 p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ q0) 7 <;> simp_all
    rcases (show (k = 7 ∧ k + 1 = n - 2) ∨ (k = 7 ∧ k + 1 < n - 2) ∨ (7 < k ∧ k + 1 = n - 2) ∨ (7 < k ∧ k + 1 < n - 2) by omega) with
      ⟨rfl, hkR⟩ | ⟨rfl, hkR⟩ | ⟨hk7, hkR⟩ | ⟨hk7, hkR⟩
    · have Y := lay_of (n := n) (Z := 9) (f := 0) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show 8 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 1) (E := 6)
        (show 1 + 2 < 9 by decide) ⟨show 1 + 3 < 6 by decide, show 6 < 9 by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M1_R2_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 6) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 6) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, 2, 3, 4, 5, 6, 7, 8, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 1) (E := 6)
        (show 1 + 2 < 10 by decide) ⟨show 1 + 3 < 6 by decide, show 6 < 10 by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M1_R2_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 7) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 6) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 6) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 128) (l := [0, 1, 2, 3, 4, 5, 6, 7, k, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 1) (E := 6)
        (show 1 + 2 < 10 by decide) ⟨show 1 + 3 < 6 by decide, show 6 < 10 by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M1_R2_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 6) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 6) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        rw [← hkR] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 640) (l := [0, 1, 2, 3, 4, 5, 6, 7, k, k + 1, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 1) (E := 6)
        (show 1 + 2 < 11 by decide) ⟨show 1 + 3 < 6 by decide, show 6 < 11 by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L1_M1_R2_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 6) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 6) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e1 e2; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  have hR0 : ∀ k₁ k₂, 7 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true 1 2 k₁ → Wc n (b p₂) true 1 2 k₂ →
      Zo (2 * n - 1) (d p₁ q0) 7 = true → Zo (2 * n - 1) (d p₂ q0) 7 = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_const bd rev anti fit
      (fun k hk1 hk2 => full' true 1 2 k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inl (by decide)) (fun h => by
          have hk : k ∈ ({1, 2, 6} : Finset ℕ) := by rw [← h.2]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
      hR0_step (fun k p _ _ hp => ne_of_wc_sign hp hq0) h1 h12 h2 hp1 hp2 hz
  refine close Yb bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 1) (E := 6)
    (show 1 + 2 < 9 by decide) ⟨show 1 + 3 < 6 by decide, show 6 < 9 by decide⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun _ => hpm)
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L1_M1_R2_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
  intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
  have w_hc1 := hc_std (s := false) (u := 2) (v := 6) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
  have w_hc2 := hc_std (s := true) (u := 1) (v := 2) (k := 8) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
  have w_hc3 := hc_std (s := false) (u := 2) (v := 6) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
  have w_hc4 := hc_std (s := true) (u := 1) (v := 2) (k := 7) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
  rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 9 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 2) (r := 2) (by decide) (by decide) (show 2 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have e1 := wc_uniq bd rev anti fit w_hc1 hq0; have e3 := wc_uniq bd rev anti fit w_hc3 hq0; subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 7 (n - 2) le_rfl (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz


private lemma case_L2R1 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (he : e = a + 5) (hen : e < n - 2)
    (full' : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m))) (ha2 : 2 ≤ a) (hR1 : e + 1 = n - 2) : False := by
  subst he
  have hae3 : a + 3 < a + 5 := by omega
  have hen' : a + 5 < n - 1 := by omega
  have Yb := lay_of (n := n) (Z := 9) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show a + 6 + 2 = n by omega)
  have hpm : PmOk a (a + 5) (b x) (b y) (b x') (b y') :=
    pm_of_certs Yb bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
      (show 2 + 2 < 9 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 9 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩
      (by decide) (by decide) (by decide) (by decide)
      cert_pm_L2R1_p1 cert_pm_L2R1_p0 cert_pm_L2R1_p2 cert_pm_L2R1_p3
  have hR0_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂, Wc n (b p₁) false a (a + 5) k → Wc n (b p₂) false a (a + 5) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d p₁ y) (2 * k + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ y hne2) (bd p₂ y hne2) (bd y p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) <;> simp_all
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨ (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨rfl, hkL⟩ | ⟨rfl, hkL⟩ | ⟨hk0, hkL⟩ | ⟨hk0, hkL⟩
    · have Y := lay_of (n := n) (Z := 9) (f := 0) (l := [0, 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6]) rfl (show 0 < 9 ∧ 9 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show a + 6 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
        (show 2 + 2 < 9 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 9 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M1_R1_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (show 0 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 2) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show a + 6 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 3) (E := 8)
        (show 3 + 2 < 10 by decide) ⟨show 3 + 3 < 8 by decide, show 8 < 10 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M1_R1_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (show 0 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact hz2'
    · have Y := lay_of (n := n) (Z := 10) (f := 1) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show a + 6 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 3) (E := 8)
        (show 3 + 2 < 10 by decide) ⟨show 3 + 3 < 8 by decide, show 8 < 10 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M1_R1_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        rw [← hkL] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (show 2 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        rw [← hkL]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 5) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show a + 6 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 4) (E := 9)
        (show 4 + 2 < 11 by decide) ⟨show 4 + 3 < 9 by decide, show 9 < 11 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M1_R1_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have e_hc2 := hc_y (by decide) hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        subst e1 e_hc2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have e_hc1 := hc_y (by decide) hc1
        have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e_hc1 e2; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        exact hz2'
  have hR0 : ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false a (a + 5) k₁ → Wc n (b p₂) false a (a + 5) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * k₂ + 2) = true := fun k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz =>
    mono_shift bd rev anti fit
      (fun k hk1 hk2 => full' false a (a + 5) k (by omega) (by omega) (by omega) (by omega) (by omega)
        (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
      hR0_step (fun k p _ _ hp => ne_of_wc_y hp hxy.2.2.1 hxy.2.2.2.1 (by omega)) h1 h12 h2 hp1 hp2 hz
  refine close Yb bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
    (show 2 + 2 < 9 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 9 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_M1_R1_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
  intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
  have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
  have e_hc2 := hc_y (by decide) hc2
  have w_hc3 := hc_std (s := false) (u := 2) (v := 7) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
  have e_hc4 := hc_y (by decide) hc4
  rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (show 0 < 9 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 9 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  subst e_hc2 e_hc4; exact hR0 0 (a - 1) le_rfl (by omega) le_rfl z₁ z₃ w_hc1 w_hc3 hz


private lemma l2r2_R0 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (he : e = a + 5) (hen : e < n - 2)
    (full' : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m))) (ha2 : 2 ≤ a) (hR2 : e + 1 < n - 2)
    (hpm : PmOk a e (b x) (b y) (b x') (b y'))
    {q0 : Fin N} (hq0 : Wc n (b q0) false (a + 4) (a + 5) 0) :
    ∀ k₁ k₂, a + 6 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true a (a + 4) k₁ → Wc n (b p₂) true a (a + 4) k₂ →
      Zo (2 * n - 1) (d p₁ q0) (2 * (a + 4) + 1 + 1) = true → Zo (2 * n - 1) (d p₂ q0) (2 * (a + 4) + 1 + 1) = true := by
  subst he
  have hae3 : a + 3 < a + 5 := by omega
  have hen' : a + 5 < n - 1 := by omega
  have hR0_step : ∀ k, a + 6 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true a (a + 4) k → Wc n (b p₂) true a (a + 4) (k + 1) →
      p₁ ≠ q0 → p₂ ≠ q0 → Zo (2 * n - 1) (d p₁ q0) (2 * (a + 4) + 1 + 1) = true →
      Zo (2 * n - 1) (d p₂ q0) (2 * (a + 4) + 1 + 1) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d q0 p₂) (2 * (a + 4) + 1 + 1) = true := by
      rw [Zo_rev (rev p₂ q0 hne2) (bd p₂ q0 hne2) (bd q0 p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ q0) (2 * (a + 4) + 1 + 1) <;> simp_all
    rcases (show (k = a + 6 ∧ k + 1 = n - 2) ∨ (k = a + 6 ∧ k + 1 < n - 2) ∨
                 (a + 6 < k ∧ k + 1 = n - 2) ∨ (a + 6 < k ∧ k + 1 < n - 2) by omega) with
      ⟨rfl, hkR⟩ | ⟨rfl, hkR⟩ | ⟨hk6, hkR⟩ | ⟨hk6, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show a + 7 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
        (show 2 + 2 < 10 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 10 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M1_R2_R0_pos3
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 6) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 6) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 513) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
        (show 2 + 2 < 11 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 11 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M1_R2_R0_pos1
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 6) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 6) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 11) (f := 257) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, k, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
        (show 2 + 2 < 11 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 11 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M1_R2_R0_pos2
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 6) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 6) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        rw [← hkR] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
    · have Y := lay_of (n := n) (Z := 12) (f := 1281) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, k, k + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
        (show 2 + 2 < 12 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 12 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun _ _ _ _ _ _ hm => by simp at hm) cert_L2_M1_R2_R0_pos0
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
      rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := true) (u := 2) (v := 6) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hp1
        have e2 := wc_uniq bd rev anti fit w_hc2 hq0
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
      · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
        have w_hc1 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 6) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0
        have e2 := wc_uniq bd rev anti fit w_hc2 hp2
        subst e1 e2; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz2'
  intro k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz
  exact mono_const bd rev anti fit
    (fun k hk1 hk2 => full' true a (a + 4) k (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega))
      (fun h => by
        have hk : k ∈ ({a, a + 1, a + 5} : Finset ℕ) := by rw [← h.2]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
    hR0_step (fun k p _ _ hp => ne_of_wc_sign hp hq0) h1 h12 h2 hp1 hp2 hz

private lemma l2r2_R1 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (he : e = a + 5) (hen : e < n - 2)
    (full' : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m))) (ha2 : 2 ≤ a) (hR2 : e + 1 < n - 2)
    (hpm : PmOk a e (b x) (b y) (b x') (b y'))
    {q0 : Fin N} (hq0 : Wc n (b q0) false (a + 4) (a + 5) 0)
    (hR0 : ∀ k₁ k₂, a + 6 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true a (a + 4) k₁ → Wc n (b p₂) true a (a + 4) k₂ →
      Zo (2 * n - 1) (d p₁ q0) (2 * (a + 4) + 1 + 1) = true → Zo (2 * n - 1) (d p₂ q0) (2 * (a + 4) + 1 + 1) = true) :
    ∀ k₁ k₂, a + 6 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true a (a + 2) k₁ → Wc n (b p₂) true a (a + 2) k₂ →
      Zo (2 * n - 1) (d p₁ y') 0 = true → Zo (2 * n - 1) (d p₂ y') 0 = true := by
  subst he
  have hae3 : a + 3 < a + 5 := by omega
  have hen' : a + 5 < n - 1 := by omega
  have hR1_step : ∀ k, a + 6 ≤ k → k < n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true a (a + 2) k → Wc n (b p₂) true a (a + 2) (k + 1) →
      p₁ ≠ y' → p₂ ≠ y' → Zo (2 * n - 1) (d p₁ y') 0 = true → Zo (2 * n - 1) (d p₂ y') 0 = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y' p₂) 0 = true := by
      rw [Zo_rev (rev p₂ y' hne2) (bd p₂ y' hne2) (bd y' p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y') 0 <;> simp_all
    rcases (show (k = a + 6 ∧ k + 1 = n - 2) ∨ (k = a + 6 ∧ k + 1 < n - 2) ∨
                 (a + 6 < k ∧ k + 1 = n - 2) ∨ (a + 6 < k ∧ k + 1 < n - 2) by omega) with
      ⟨rfl, hkR⟩ | ⟨rfl, hkR⟩ | ⟨hk6, hkR⟩ | ⟨hk6, hkR⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 1) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show a + 7 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
        (show 2 + 2 < 10 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 10 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M1_R2_R1_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_0]
          exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 6) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have w_hc3 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have w_hc4 := hc_std (s := true) (u := 2) (v := 6) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0; have e3 := wc_uniq bd rev anti fit w_hc3 hq0; subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (a + 6) (a + 7) le_rfl (by omega) (by omega) z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 11) (f := 513) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, a + 7, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
        (show 2 + 2 < 11 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 11 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M1_R2_R1_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 8) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_0]
          exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have w_hc1 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 6) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have w_hc3 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
        have w_hc4 := hc_std (s := true) (u := 2) (v := 6) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        have e1 := wc_uniq bd rev anti fit w_hc1 hq0; have e3 := wc_uniq bd rev anti fit w_hc3 hq0; subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (a + 6) (n - 2) le_rfl (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 11) (f := 257) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, k, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
        (show 2 + 2 < 11 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 11 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M1_R2_R1_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          rw [← hkR] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_0]
          exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 6) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 6) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq0; have e3 := wc_uniq bd rev anti fit w_hc3 hq0; subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (a + 6) (n - 2) le_rfl (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 6) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 6) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq0; have e3 := wc_uniq bd rev anti fit w_hc3 hq0; subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 k (n - 2) (by omega) (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1281) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, k, k + 1, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
        (show 2 + 2 < 12 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 12 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M1_R2_R1_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := true) (u := 2) (v := 4) (k := 9) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y' (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_0]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y' (by decide) hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_0]
          exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 6) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 6) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq0; have e3 := wc_uniq bd rev anti fit w_hc3 hq0; subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 (a + 6) (n - 2) le_rfl (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz
        · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
          have w_hc1 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have w_hc2 := hc_std (s := true) (u := 2) (v := 6) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have w_hc3 := hc_std (s := false) (u := 6) (v := 7) (k := 0) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
          have w_hc4 := hc_std (s := true) (u := 2) (v := 6) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
          rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 6) (r := 1) (by decide) (by decide) (show 6 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          have e1 := wc_uniq bd rev anti fit w_hc1 hq0; have e3 := wc_uniq bd rev anti fit w_hc3 hq0; subst e1 e3; exact rule_bwd bd rev hne34.symm hne12.symm (hR0 k (n - 2) (by omega) (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz
  intro k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz
  exact mono_const bd rev anti fit
    (fun k hk1 hk2 => full' true a (a + 2) k (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inl (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega))
      (fun h => by
        have hk : a + 2 ∈ ({a, a + 1, a + 5} : Finset ℕ) := by rw [← h.2]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega))
    hR1_step (fun k p _ _ hp => ne_of_wc_y' hp hxy'.2.2.1) h1 h12 h2 hp1 hp2 hz

private lemma l2r2_R2 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (he : e = a + 5) (hen : e < n - 2)
    (full' : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m))) (ha2 : 2 ≤ a) (hR2 : e + 1 < n - 2)
    (hpm : PmOk a e (b x) (b y) (b x') (b y'))
    (hR1 : ∀ k₁ k₂, a + 6 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ n - 2 → ∀ p₁ p₂,
      Wc n (b p₁) true a (a + 2) k₁ → Wc n (b p₂) true a (a + 2) k₂ →
      Zo (2 * n - 1) (d p₁ y') 0 = true → Zo (2 * n - 1) (d p₂ y') 0 = true) :
    ∀ k₁ k₂, 0 ≤ k₁ → k₁ ≤ k₂ → k₂ ≤ a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false a (a + 5) k₁ → Wc n (b p₂) false a (a + 5) k₂ →
      Zo (2 * n - 1) (d p₁ y) (2 * k₁ + 2) = true → Zo (2 * n - 1) (d p₂ y) (2 * k₂ + 2) = true := by
  subst he
  have hae3 : a + 3 < a + 5 := by omega
  have hen' : a + 5 < n - 1 := by omega
  have hR2_step : ∀ k, 0 ≤ k → k < a - 1 → ∀ p₁ p₂,
      Wc n (b p₁) false a (a + 5) k → Wc n (b p₂) false a (a + 5) (k + 1) →
      p₁ ≠ y → p₂ ≠ y → Zo (2 * n - 1) (d p₁ y) (2 * k + 2) = true →
      Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) = true := by
    intro k hk1 hk2 p₁ p₂ hp1 hp2 hne1 hne2 hz1
    by_contra hz2
    have hz2' : Zo (2 * n - 1) (d y p₂) (2 * (k + 1) + 2) = true := by
      rw [Zo_rev (rev p₂ y hne2) (bd p₂ y hne2) (bd y p₂ hne2.symm)]
      cases h : Zo (2 * n - 1) (d p₂ y) (2 * (k + 1) + 2) <;> simp_all
    rcases (show (k = 0 ∧ k + 1 = a - 1) ∨ (k = 0 ∧ k + 1 < a - 1) ∨
                 (0 < k ∧ k + 1 = a - 1) ∨ (0 < k ∧ k + 1 < a - 1) by omega) with
      ⟨rfl, hkL⟩ | ⟨rfl, hkL⟩ | ⟨hk0, hkL⟩ | ⟨hk0, hkL⟩
    · have Y := lay_of (n := n) (Z := 10) (f := 256) (l := [0, 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
        (show 2 + 2 < 10 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 10 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M1_R2_R2_pos3
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (show 0 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 2) (v := 7) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (a + 6) (n - 2) le_rfl (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 11) (f := 514) (l := [0, 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 3) (E := 8)
        (show 3 + 2 < 11 by decide) ⟨show 3 + 3 < 8 by decide, show 8 < 11 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M1_R2_R2_pos1
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (show 0 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 3) (v := 5) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (a + 6) (n - 2) le_rfl (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 11) (f := 513) (l := [0, k, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, n - 2]) rfl (show 0 < 11 ∧ 11 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 3) (E := 8)
        (show 3 + 2 < 11 by decide) ⟨show 3 + 3 < 8 by decide, show 8 < 11 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M1_R2_R2_pos2
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 3) (v := 8) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 3) (v := 8) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          rw [← hkL] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (show 2 < 11 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          rw [← hkL]; exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 3) (v := 5) (k := 10) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 3) (v := 5) (k := 9) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (a + 6) (n - 2) le_rfl (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz
    · have Y := lay_of (n := n) (Z := 12) (f := 1029) (l := [0, k, k + 1, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, n - 2]) rfl (show 0 < 12 ∧ 12 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
      refine close Y bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 4) (E := 9)
        (show 4 + 2 < 12 by decide) ⟨show 4 + 3 < 9 by decide, show 9 < 12 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
        (fun _ _ hm => by simp at hm) (fun u v t hm => ?_) (fun u v t p q s hm => ?_) cert_L2_M1_R2_R2_pos0
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have w_hc1 := hc_std (s := false) (u := 4) (v := 9) (k := 1) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
          have e_hc2 := hc_y (by decide) hc2
          have e1 := wc_uniq bd rev anti fit w_hc1 hp1
          subst e1 e_hc2; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; exact hz1
        · refine ⟨by decide, by decide, by decide, fun z₁ m₁ z₂ m₂ _ hc1 hc2 => ?_⟩
          have e_hc1 := hc_y (by decide) hc1
          have w_hc2 := hc_std (s := false) (u := 4) (v := 9) (k := 2) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
          have e2 := wc_uniq bd rev anti fit w_hc2 hp2
          subst e_hc1 e2; rw [ps_val (e := 2) (r := 1) (by decide) (by decide) (show 2 < 12 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
          exact hz2'
      · simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hm
        intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
        have e_hc1 := hc_y' (by decide) hc1
        have w_hc2 := hc_std (s := true) (u := 4) (v := 6) (k := 11) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
        have e_hc3 := hc_y' (by decide) hc3
        have w_hc4 := hc_std (s := true) (u := 4) (v := 6) (k := 10) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
        rw [ps_0] at hz; rw [ps_0]
        subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (a + 6) (n - 2) le_rfl (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz
  intro k₁ k₂ h1 h12 h2 p₁ p₂ hp1 hp2 hz
  exact mono_shift bd rev anti fit
    (fun k hk1 hk2 => full' false a (a + 5) k (by omega) (by omega) (by omega) (by omega) (by omega)
      (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp))
    hR2_step (fun k p _ _ hp => ne_of_wc_y hp hxy.2.2.1 hxy.2.2.2.1 (by omega)) h1 h12 h2 hp1 hp2 hz

private lemma case_L2R2 {n N a e : ℕ} (hn : 10 ≤ n) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool)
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
    (he : e = a + 5) (hen : e < n - 2)
    (full' : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v →
      (({u, v} : Finset ℕ) ⊆ {a, a + 1, a + 1, a + 1 + 1} ∨ ({u, v} : Finset ℕ) ⊆ {a, a + 1, e - 1, e - 1 + 1}) →
      ¬ (s = true ∧ ({u, v, k} : Finset ℕ) = {a, a + 1, e}) → ∃ x, Wc n (b x) s u v k)
    {x y x' y' : Fin N}
    (hxy : b x 0 = true ∧ b x 1 = false ∧ b y 0 = false ∧ b y 1 = true ∧
      ∀ m ≤ n - 2, b x (2 * m + 2) = (decide (a < m) ^^ decide (a + 1 < m)) ∧
        b y (2 * m + 2) = !(decide (a < m) ^^ decide (a + 1 < m)))
    (hxy' : b x' 0 = true ∧ b x' 1 = false ∧ b y' 0 = false ∧ b y' 1 = true ∧
      ∀ m ≤ n - 2, b x' (2 * m + 2) = (decide (a < m) ^^ decide (e - 1 < m)) ∧
        b y' (2 * m + 2) = !(decide (a < m) ^^ decide (e - 1 < m))) (ha2 : 2 ≤ a) (hR2 : e + 1 < n - 2) : False := by
  have hae3 : a + 3 < e := by omega
  have hen' : e < n - 1 := by omega
  have Yb := lay_of (n := n) (Z := 10) (f := 257) (l := [0, a - 1, a, a + 1, a + 2, a + 3, a + 4, a + 5, a + 6, n - 2]) rfl (show 0 < 10 ∧ 10 ≤ 12 by decide)
          ⟨⟨by omega, fun h => absurd h (by decide)⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun _ => by omega⟩, ⟨⟨by omega, fun h => absurd h (by decide)⟩, trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (show 0 = 0 from rfl) (show n - 2 + 2 = n by omega)
  have hpm : PmOk a e (b x) (b y) (b x') (b y') :=
    pm_of_certs Yb bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
      (show 2 + 2 < 10 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 10 by decide⟩
      ⟨rfl, rfl, rfl, by show a + 4 = e - 1; omega, by show a + 5 = e; omega⟩
      (by decide) (by decide) (by decide) (by decide)
      cert_pm_L2R2_p1 cert_pm_L2R2_p0 cert_pm_L2R2_p2 cert_pm_L2R2_p3
  obtain ⟨q0, hq0⟩ := full' false (a + 4) (a + 5) 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; omega)) (by simp)
  have hR0 := l2r2_R0 hn d b bd rev tri anti isl fit he hen full' hxy hxy' ha2 hR2 hpm hq0
  have hR1 := l2r2_R1 hn d b bd rev tri anti isl fit he hen full' hxy hxy' ha2 hR2 hpm hq0 hR0
  have hR2m := l2r2_R2 hn d b bd rev tri anti isl fit he hen full' hxy hxy' ha2 hR2 hpm hR1
  subst he
  refine close Yb bd rev tri anti isl fit hae3 hen' full' hxy hxy' (A := 2) (E := 7)
    (show 2 + 2 < 10 by decide) ⟨show 2 + 3 < 7 by decide, show 7 < 10 by decide⟩ ⟨rfl, rfl, rfl, by show a + 4 = a + 5 - 1; omega, rfl⟩ (fun _ => hpm)
    (fun _ _ hm => by simp at hm) (fun _ _ _ hm => by simp at hm) (fun u v t p q s hm => ?_) cert_L2_M1_R2_BASE
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have e_hc1 := hc_y' (by decide) hc1
    have w_hc2 := hc_std (s := true) (u := 2) (v := 4) (k := 9) (by decide) hc2; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc2
    have e_hc3 := hc_y' (by decide) hc3
    have w_hc4 := hc_std (s := true) (u := 2) (v := 4) (k := 8) (by decide) hc4; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc4
    rw [ps_0] at hz; rw [ps_0]
    subst e_hc1 e_hc3; exact rule_bwd bd rev hne34.symm hne12.symm (hR1 (a + 6) (n - 2) le_rfl (by omega) le_rfl z₄ z₂ w_hc4 w_hc2) hz
  · intro z₁ m₁ z₂ m₂ z₃ m₃ z₄ m₄ hne12 hne34 hc1 hc2 hc3 hc4 hz
    have w_hc1 := hc_std (s := false) (u := 2) (v := 7) (k := 0) (by decide) hc1; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc1
    have e_hc2 := hc_y (by decide) hc2
    have w_hc3 := hc_std (s := false) (u := 2) (v := 7) (k := 1) (by decide) hc3; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at w_hc3
    have e_hc4 := hc_y (by decide) hc4
    rw [ps_val (e := 0) (r := 1) (by decide) (by decide) (show 0 < 10 by decide)] at hz; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at hz; rw [ps_val (e := 1) (r := 1) (by decide) (by decide) (show 1 < 10 by decide)]; dsimp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    subst e_hc2 e_hc4; exact hR2m 0 (a - 1) le_rfl (by omega) le_rfl z₁ z₃ w_hc1 w_hc3 hz


theorem sol : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro n N hn d b K W bd rev tri anti isl fit _gr near a e he hen _hem full x y x' y' hxy hxy'
  rcases (show a = 0 ∨ a = 1 ∨ (2 ≤ a ∧ e + 1 = n - 2) ∨ (2 ≤ a ∧ e + 1 < n - 2) by omega) with
    ha0 | ha1 | ⟨ha2, hR1⟩ | ⟨ha2, hR2⟩
  · exact case_L0 hn d b bd rev tri anti isl fit he hen full hxy hxy' ha0
  · exact case_L1 hn d b bd rev tri anti isl fit he hen full hxy hxy' ha1
  · exact case_L2R1 hn d b bd rev tri anti isl fit he hen full hxy hxy' ha2 hR1
  · exact case_L2R2 hn d b bd rev tri anti isl fit he hen full hxy hxy' ha2 hR2


end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3.sol
