import OMAReductions.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

/-!
# Grade three: no opposite pair with adjacent cells, although bad classes can be empty, for every n

Only the classes with two cells in i, i+1, i+2 are used.  The classes (i, i+1 | r < i) and (i+1, i+2 | r > i+2) with the
sign true are not used, so they can be empty.
* Chain rule: fix a sign and two cells and move the third cell k.  If the point of cell k changes at
  the second tick of its cell, then so does the point of each later cell in the same gap.
* So only the cells 0, i-1, i, i+1, i+2, i+3, n-2 matter.  The ticks between them carry no change.  A
  range of ticks without a change is contracted to three slots; turns stay in their ranges.
* This gives five finite configurations (positions of i near the ends) with 14 to 24 points.  Each has a
  short propagation certificate, checked step by step in the kernel.
-/

-- Credit: @bigdegenenergy

namespace OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1

lemma beqf {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

/-- Bit `n` of `m`. -/
def tb (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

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

def tn (D p q : ℕ) : ℕ := bif Nat.ble p q then q - p else q + D - p

lemma tn_spec (D p q : ℕ) : (p ≤ q ∧ tn D p q = q - p) ∨ (q < p ∧ tn D p q = q + D - p) := by
  unfold tn
  by_cases h : p ≤ q
  · left; rw [Nat.ble_eq_true_of_le h]; exact ⟨h, rfl⟩
  · right
    have : Nat.ble p q = false := by
      cases e : Nat.ble p q with
      | false => rfl
      | true => exact absurd (Nat.le_of_ble_eq_true e) h
    rw [this]; exact ⟨by omega, rfl⟩

lemma tn_ite (D p q : ℕ) : tn D p q = if p ≤ q then q - p else q + D - p := by
  rcases tn_spec D p q with ⟨h, e⟩ | ⟨h, e⟩
  · rw [e, if_pos h]
  · rw [e, if_neg (by omega)]

/-- The two ranges of a turn. -/
def ra (K u : ℕ) : Bool := Nat.ble 2 u && Nat.ble u K
def rb (K u : ℕ) : Bool := Nat.ble K u && Nat.ble (u + 2) (2 * K)

def Tb (K p q r : ℕ) : Bool :=
  (ra K (tn (2 * K) p q) && (ra K (tn (2 * K) q r) && ra K (tn (2 * K) r p))) ||
  (rb K (tn (2 * K) p q) && (rb K (tn (2 * K) q r) && rb K (tn (2 * K) r p)))

lemma ra_iff (K u : ℕ) : ra K u = true ↔ 2 ≤ u ∧ u ≤ K := by
  rw [ra, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]
lemma rb_iff (K u : ℕ) : rb K u = true ↔ K ≤ u ∧ u + 2 ≤ 2 * K := by
  rw [rb, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq]

/-- Direction `D` leaves a point with word `w` (ticks `0 .. K`). -/
def dr (K w D : ℕ) : Bool :=
  bif Nat.blt D K then tb w D && tb w (D + 1) else !tb w (D - K) && !tb w (D - K + 1)

def iso (K w : ℕ) : Bool :=
  !allb (K - 1) (fun t => Nat.beq (tb w t).toNat (tb w (t + 1)).toNat ||
    Nat.beq (tb w (t + 1)).toNat (tb w (t + 2)).toNat)

/-- A finite configuration: points `0 .. P-1`, point `p` has the word number `8 p + m p` of `WD`. -/
structure Cf (K P : ℕ) (WD : List ℕ) (e : ℕ → ℕ → ℕ) (m : ℕ → ℕ) : Prop where
  bd : ∀ p q, p < P → q < P → p ≠ q → e p q < 2 * K
  rv : ∀ p q, p < P → q < P → p ≠ q → e q p + K = e p q ∨ e p q + K = e q p
  tr : ∀ p q r, p < P → q < P → r < P → p ≠ q → q ≠ r → p ≠ r → Tb K (e p q) (e q r) (e r p) = true
  mb : ∀ p, p < P → m p < 8
  is : ∀ p, p < P → iso K (WD.getD (8 * p + m p) 0) = false
  ft : ∀ p q, p < P → q < P → p ≠ q → dr K (WD.getD (8 * p + m p) 0) (e p q) = true

section steps
variable {K P : ℕ} {WD : List ℕ} {e : ℕ → ℕ → ℕ} {m : ℕ → ℕ}

lemma im {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by
  subst ha; simpa using h

lemma sFull (C : Cf K P WD e m) (S p q : ℕ)
    (s : (Nat.blt p P && Nat.blt q P && !Nat.beq p q && allb (2 * K) (fun D => tb S D)) = true) :
    tb S (e p q) = true := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at s
  exact allb_spec s.2 _ (C.bd p q s.1.1.1 s.1.1.2 s.1.2)

lemma sW0 (C : Cf K P WD e m) (w p : ℕ)
    (s : (Nat.blt p P && allb 8 (fun i => iso K (WD.getD (8 * p + i) 0) || tb w i)) = true) :
    tb w (m p) = true := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at s
  have := allb_spec s.2 _ (C.mb p s.1)
  rw [C.is p s.1] at this
  simpa using this

lemma sFlip (C : Cf K P WD e m) {S p q : ℕ} (S' : ℕ) (h : tb S (e p q) = true)
    (s : (Nat.blt p P && Nat.blt q P && !Nat.beq p q &&
      allb (2 * K) (fun D => !tb S D || tb S' (bif Nat.blt D K then D + K else D - K))) = true) :
    tb S' (e q p) = true := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at s
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := s
  have h5 := im (allb_spec h4 _ (C.bd p q h1 h2 h3)) h
  have b1 := C.bd p q h1 h2 h3
  have b2 := C.bd q p h2 h1 (Ne.symm h3)
  rcases C.rv p q h1 h2 h3 with r | r
  · have : Nat.blt (e p q) K = false := by
      cases c : Nat.blt (e p q) K with
      | false => rfl
      | true => rw [Nat.blt_eq] at c; omega
    rw [this, cond_false, show e p q - K = e q p by omega] at h5
    exact h5
  · have : Nat.blt (e p q) K = true := by rw [Nat.blt_eq]; omega
    rw [this, cond_true, r] at h5
    exact h5

lemma sD (C : Cf K P WD e m) {w S p q : ℕ} (S' : ℕ) (hw : tb w (m p) = true)
    (h : tb S (e p q) = true)
    (s : (Nat.blt p P && Nat.blt q P && !Nat.beq p q &&
      allb 8 (fun i => !tb w i || allb (2 * K) (fun D => !tb S D ||
        (tb S' D || !dr K (WD.getD (8 * p + i) 0) D)))) = true) :
    tb S' (e p q) = true := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at s
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := s
  have h5 := im (allb_spec (im (allb_spec h4 _ (C.mb p h1)) hw) _ (C.bd p q h1 h2 h3)) h
  rw [C.ft p q h1 h2 h3] at h5
  simpa using h5

lemma sW (C : Cf K P WD e m) {w S p : ℕ} (w' q : ℕ) (hw : tb w (m p) = true)
    (h : tb S (e p q) = true)
    (s : (Nat.blt p P && Nat.blt q P && !Nat.beq p q &&
      allb 8 (fun i => !tb w i || (tb w' i || allb (2 * K) (fun D => !tb S D ||
        !dr K (WD.getD (8 * p + i) 0) D)))) = true) :
    tb w' (m p) = true := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at s
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := s
  have h5 := im (allb_spec h4 _ (C.mb p h1)) hw
  rcases (Bool.or_eq_true _ _).mp h5 with h6 | h6
  · exact h6
  · have h7 := im (allb_spec h6 _ (C.bd p q h1 h2 h3)) h
    rw [C.ft p q h1 h2 h3] at h7
    simp at h7

lemma sT (C : Cf K P WD e m) {A B S i j k : ℕ} (S' : ℕ) (hA : tb A (e j k) = true)
    (hB : tb B (e k i) = true) (hS : tb S (e i j) = true)
    (s : (Nat.blt i P && Nat.blt j P && Nat.blt k P && !Nat.beq j k && !Nat.beq k i && !Nat.beq j i &&
      allb (2 * K) (fun a => !tb A a || allb (2 * K) (fun b => !tb B b ||
        allb (2 * K) (fun c => !tb S c || (tb S' c || !Tb K a b c))))) = true) :
    tb S' (e i j) = true := by
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', beqf] at s
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := s
  have := im (allb_spec (im (allb_spec (im (allb_spec h7 _ (C.bd j k h2 h3 h4)) hA) _
    (C.bd k i h3 h1 h5)) hB) _ (C.bd i j h1 h2 (Ne.symm h6))) hS
  rw [C.tr j k i h2 h3 h1 h4 h5 h6] at this
  simpa using this

/-- The point is high in the cell that starts at tick `t`. -/
def hi (w t : ℕ) : Bool := Nat.beq (tb w (t + 1)).toNat (tb w t).toNat

lemma sI (C : Cf K P WD e m) {v w a b s t : ℕ} (w' : ℕ)
    (H : hi (WD.getD (8 * a + m a) 0) s = true → hi (WD.getD (8 * b + m b) 0) t = true)
    (ha : tb v (m a) = true) (hb : tb w (m b) = true)
    (c : (Nat.blt a P && Nat.blt b P && allb 8 (fun i => !tb v i || hi (WD.getD (8 * a + i) 0) s) &&
      allb 8 (fun i => !tb w i || (tb w' i || !hi (WD.getD (8 * b + i) 0) t))) = true) :
    tb w' (m b) = true := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at c
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := c
  have := im (allb_spec h4 _ (C.mb b h2)) hb
  rw [H (im (allb_spec h3 _ (C.mb a h1)) ha)] at this
  simpa using this

lemma sJ (C : Cf K P WD e m) {v w a b s t : ℕ} (v' : ℕ)
    (H : hi (WD.getD (8 * a + m a) 0) s = true → hi (WD.getD (8 * b + m b) 0) t = true)
    (ha : tb v (m a) = true) (hb : tb w (m b) = true)
    (c : (Nat.blt a P && Nat.blt b P && allb 8 (fun i => !tb w i || !hi (WD.getD (8 * b + i) 0) t) &&
      allb 8 (fun i => !tb v i || (tb v' i || hi (WD.getD (8 * a + i) 0) s))) = true) :
    tb v' (m a) = true := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at c
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := c
  have h5 := im (allb_spec h4 _ (C.mb a h1)) ha
  have h6 := im (allb_spec h3 _ (C.mb b h2)) hb
  rcases (Bool.or_eq_true _ _).mp h5 with h | h
  · exact h
  · rw [H h] at h6; simp at h6

lemma sX (C : Cf K P WD e m) {w p : ℕ} (u v : ℕ) (hw : tb w (m p) = true)
    (c : (Nat.blt p P && allb 8 (fun i => !tb w i || (tb u i || tb v i))) = true) :
    tb u (m p) = true ∨ tb v (m p) = true := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at c
  exact (Bool.or_eq_true _ _).mp (im (allb_spec c.2 _ (C.mb p c.1)) hw)

lemma tb0 (n : ℕ) (h : tb 0 n = true) : False := by
  have : Nat.shiftRight 0 n = 0 := Nat.zero_shiftRight n
  rw [tb, this] at h
  exact absurd h (by decide)
end steps
/-! ## Contraction of two ranges of ticks -/

def phi (h₁ p₁ q₁ h₂ p₂ q₂ t : ℕ) : ℕ :=
  if t < p₁ then t else if t < q₁ then p₁ + 1 else if t < p₂ then t + p₁ + h₁ - q₁ else
  if t < q₂ then p₂ + p₁ + h₁ - q₁ + 1 else t + p₁ + h₁ + p₂ + h₂ - q₁ - q₂

def psi (h₁ p₁ q₁ h₂ p₂ q₂ t : ℕ) : ℕ :=
  if t ≤ p₁ then t else if t < p₁ + h₁ then p₁ else if t ≤ p₂ + p₁ + h₁ - q₁ then t + q₁ - p₁ - h₁ else
  if t < p₂ + p₁ + h₁ - q₁ + h₂ then p₂ else t + q₁ + q₂ - p₁ - h₁ - p₂ - h₂

/-- The parameters of a contraction. -/
def Pr (h₁ p₁ q₁ h₂ p₂ q₂ K L : ℕ) : Prop :=
  p₁ ≤ q₁ ∧ q₁ ≤ p₂ ∧ p₂ ≤ q₂ ∧ q₂ ≤ K ∧ (h₁ = 3 ∨ (h₁ = 0 ∧ p₁ = q₁)) ∧
  (h₂ = 3 ∨ (h₂ = 0 ∧ p₂ = q₂)) ∧ L + q₁ + q₂ = K + p₁ + h₁ + p₂ + h₂

section contraction
variable {h₁ p₁ q₁ h₂ p₂ q₂ K L : ℕ}

lemma phi_spec (H : Pr h₁ p₁ q₁ h₂ p₂ q₂ K L) (t : ℕ) :
    (t < p₁ ∧ phi h₁ p₁ q₁ h₂ p₂ q₂ t = t) ∨
    (p₁ ≤ t ∧ t < q₁ ∧ phi h₁ p₁ q₁ h₂ p₂ q₂ t = p₁ + 1) ∨
    (q₁ ≤ t ∧ t < p₂ ∧ phi h₁ p₁ q₁ h₂ p₂ q₂ t + q₁ = t + p₁ + h₁) ∨
    (p₂ ≤ t ∧ t < q₂ ∧ phi h₁ p₁ q₁ h₂ p₂ q₂ t + q₁ = p₂ + p₁ + h₁ + 1) ∨
    (q₂ ≤ t ∧ phi h₁ p₁ q₁ h₂ p₂ q₂ t + q₁ + q₂ = t + p₁ + h₁ + p₂ + h₂) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
  unfold phi
  split_ifs <;> omega

/-- The contraction of a direction. -/
def Ph (h₁ p₁ q₁ h₂ p₂ q₂ K L t : ℕ) : ℕ :=
  if t < K then phi h₁ p₁ q₁ h₂ p₂ q₂ t else phi h₁ p₁ q₁ h₂ p₂ q₂ (t - K) + L

lemma phi_lt (H : Pr h₁ p₁ q₁ h₂ p₂ q₂ K L) {t : ℕ} (ht : t < K) : phi h₁ p₁ q₁ h₂ p₂ q₂ t < L := by
  have h := phi_spec H t
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
  omega

/-- `t` and `s` lie in the same contracted range. -/
def Bk (p₁ q₁ p₂ q₂ s t : ℕ) : Prop :=
  (p₁ ≤ s ∧ s < q₁ ∧ p₁ ≤ t ∧ t < q₁) ∨ (p₂ ≤ s ∧ s < q₂ ∧ p₂ ≤ t ∧ t < q₂)

lemma phi_two (H : Pr h₁ p₁ q₁ h₂ p₂ q₂ K L) {s t : ℕ} (hs : s < K) (ht : t < K) (hst : s + 2 ≤ t)
    (nb : ¬ Bk p₁ q₁ p₂ q₂ s t) :
    phi h₁ p₁ q₁ h₂ p₂ q₂ s + 2 ≤ phi h₁ p₁ q₁ h₂ p₂ q₂ t := by
  have h := phi_spec H s
  have h' := phi_spec H t
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
  unfold Bk at nb
  rcases h with h | h | h | h | h <;> rcases h' with h' | h' | h' | h' | h' <;> omega

lemma phi_wrap (H : Pr h₁ p₁ q₁ h₂ p₂ q₂ K L) {s t : ℕ} (hs : s < K) (ht : t < K) (hst : s + 2 ≤ t + K) :
    phi h₁ p₁ q₁ h₂ p₂ q₂ s + 2 ≤ phi h₁ p₁ q₁ h₂ p₂ q₂ t + L := by
  have h := phi_spec H s
  have h' := phi_spec H t
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
  rcases h with h | h | h | h | h <;> rcases h' with h' | h' | h' | h' | h' <;> omega

lemma phi_mono (H : Pr h₁ p₁ q₁ h₂ p₂ q₂ K L) {s t : ℕ} (hs : s < K) (ht : t < K) (hst : s ≤ t) :
    phi h₁ p₁ q₁ h₂ p₂ q₂ s ≤ phi h₁ p₁ q₁ h₂ p₂ q₂ t := by
  have h := phi_spec H s
  have h' := phi_spec H t
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
  rcases h with h | h | h | h | h <;> rcases h' with h' | h' | h' | h' | h' <;> omega

lemma Ph_spec (t : ℕ) (ht : t < 2 * K) : ∃ s < K, (t = s ∧ Ph h₁ p₁ q₁ h₂ p₂ q₂ K L t = phi h₁ p₁ q₁ h₂ p₂ q₂ s)
    ∨ (t = s + K ∧ Ph h₁ p₁ q₁ h₂ p₂ q₂ K L t = phi h₁ p₁ q₁ h₂ p₂ q₂ s + L) := by
  unfold Ph
  by_cases h : t < K
  · exact ⟨t, h, Or.inl ⟨rfl, if_pos h⟩⟩
  · exact ⟨t - K, by omega, Or.inr ⟨by omega, if_neg h⟩⟩

lemma turn_num {K L s t f g p q P Q u v : ℕ} (hs : s < K) (ht : t < K) (l1 : f < L) (l2 : g < L)
    (m1 : s ≤ t → f ≤ g) (m2 : t ≤ s → g ≤ f) (w1 : s + 2 ≤ t + K → f + 2 ≤ g + L)
    (w2 : t + 2 ≤ s + K → g + 2 ≤ f + L)
    (e : (p = s ∧ P = f) ∨ (p = s + K ∧ P = f + L)) (e' : (q = t ∧ Q = g) ∨ (q = t + K ∧ Q = g + L))
    (s1 : (p ≤ q ∧ u = q - p) ∨ (q < p ∧ u = q + 2 * K - p))
    (s2 : (P ≤ Q ∧ v = Q - P) ∨ (Q < P ∧ v = Q + 2 * L - P))
    (two : ((p = s ∧ q = t) ∨ (p = s + K ∧ q = t + K)) → (s + 2 ≤ t → f + 2 ≤ g) ∧ (t + 2 ≤ s → g + 2 ≤ f)) :
    ((2 ≤ u ∧ u ≤ K) → 2 ≤ v ∧ v ≤ L) ∧ ((K ≤ u ∧ u + 2 ≤ 2 * K) → L ≤ v ∧ v + 2 ≤ 2 * L) := by
  rcases e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases e' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨a, c⟩ := two (Or.inl ⟨rfl, rfl⟩)
    clear two w1 w2
    rcases s1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases s2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> constructor <;> intro hu <;> omega
  · clear two
    rcases s1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases s2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> constructor <;> intro hu <;> omega
  · clear two
    rcases s1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases s2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> constructor <;> intro hu <;> omega
  · obtain ⟨a, c⟩ := two (Or.inr ⟨rfl, rfl⟩)
    clear two w1 w2
    rcases s1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases s2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> constructor <;> intro hu <;> omega

lemma turn_ok (H : Pr h₁ p₁ q₁ h₂ p₂ q₂ K L) {p q : ℕ} (hp : p < 2 * K) (hq : q < 2 * K)
    (nb : p < K → q < K → ¬ Bk p₁ q₁ p₂ q₂ p q) (nb' : K ≤ p → K ≤ q → ¬ Bk p₁ q₁ p₂ q₂ (p - K) (q - K)) :
    ((2 ≤ tn (2 * K) p q ∧ tn (2 * K) p q ≤ K) →
      2 ≤ tn (2 * L) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L p) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L q) ∧
      tn (2 * L) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L p) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L q) ≤ L) ∧
    ((K ≤ tn (2 * K) p q ∧ tn (2 * K) p q + 2 ≤ 2 * K) →
      L ≤ tn (2 * L) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L p) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L q) ∧
      tn (2 * L) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L p) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L q) + 2 ≤ 2 * L) := by
  obtain ⟨s, hs, e⟩ := Ph_spec (h₁ := h₁) (p₁ := p₁) (q₁ := q₁) (h₂ := h₂) (p₂ := p₂) (q₂ := q₂) (L := L) p hp
  obtain ⟨t, ht, e'⟩ := Ph_spec (h₁ := h₁) (p₁ := p₁) (q₁ := q₁) (h₂ := h₂) (p₂ := p₂) (q₂ := q₂) (L := L) q hq
  have nb1 : Bk p₁ q₁ p₂ q₂ s t → Bk p₁ q₁ p₂ q₂ t s := by unfold Bk; omega
  have l1 := phi_lt H hs
  have l2 := phi_lt H ht
  have m1 := phi_mono H hs ht
  have m2 := phi_mono H ht hs
  have w1 := phi_wrap H hs ht
  have w2 := phi_wrap H ht hs
  have t1 := fun h => phi_two H hs ht h
  have t2 := fun h => phi_two H ht hs h
  have s1 := tn_spec (2 * K) p q
  have s2 := tn_spec (2 * L) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L p) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L q)
  generalize tn (2 * K) p q = u at *
  generalize tn (2 * L) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L p) (Ph h₁ p₁ q₁ h₂ p₂ q₂ K L q) = v at *
  generalize Ph h₁ p₁ q₁ h₂ p₂ q₂ K L p = P at *
  generalize Ph h₁ p₁ q₁ h₂ p₂ q₂ K L q = Q at *
  generalize phi h₁ p₁ q₁ h₂ p₂ q₂ s = f at *
  generalize phi h₁ p₁ q₁ h₂ p₂ q₂ t = g at *
  have nb2 : ¬ Bk p₁ q₁ p₂ q₂ s t ∨ (p = s ∧ q = t + K) ∨ (p = s + K ∧ q = t) := by
    rcases e with ⟨e, -⟩ | ⟨e, -⟩ <;> rcases e' with ⟨e', -⟩ | ⟨e', -⟩
    · subst e e'; exact Or.inl (nb hs ht)
    · exact Or.inr (Or.inl ⟨e, e'⟩)
    · exact Or.inr (Or.inr ⟨e, e'⟩)
    · subst e e'
      have := nb' (by omega) (by omega)
      rw [Nat.add_sub_cancel, Nat.add_sub_cancel] at this
      exact Or.inl this
  refine turn_num hs ht l1 l2 m1 m2 w1 w2 e e' s1 s2 ?_
  intro hc
  have n0 : ¬ Bk p₁ q₁ p₂ q₂ s t := by
    rcases nb2 with h | h | h
    · exact h
    · exfalso; omega
    · exfalso; omega
  exact ⟨fun h => t1 h n0, fun h => t2 h (fun h' => n0 (by unfold Bk at *; omega))⟩

lemma psi_spec (H : Pr h₁ p₁ q₁ h₂ p₂ q₂ K L) (t : ℕ) :
    (t ≤ p₁ ∧ psi h₁ p₁ q₁ h₂ p₂ q₂ t = t) ∨
    (p₁ < t ∧ t < p₁ + h₁ ∧ psi h₁ p₁ q₁ h₂ p₂ q₂ t = p₁) ∨
    (p₁ + h₁ ≤ t ∧ p₁ < t ∧ t + q₁ ≤ p₂ + p₁ + h₁ ∧ psi h₁ p₁ q₁ h₂ p₂ q₂ t + p₁ + h₁ = t + q₁) ∨
    (p₂ + p₁ + h₁ < t + q₁ ∧ t + q₁ < p₂ + p₁ + h₁ + h₂ ∧ psi h₁ p₁ q₁ h₂ p₂ q₂ t = p₂) ∨
    (p₂ + p₁ + h₁ + h₂ ≤ t + q₁ ∧ p₂ + p₁ + h₁ < t + q₁ ∧
      psi h₁ p₁ q₁ h₂ p₂ q₂ t + p₁ + h₁ + p₂ + h₂ = t + q₁ + q₂) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
  unfold psi
  split_ifs <;> omega

/-- A word that is constant on the two ranges can be read from the contracted ticks. -/
lemma read (H : Pr h₁ p₁ q₁ h₂ p₂ q₂ K L) {f : ℕ → Bool}
    (c1 : ∀ t, p₁ ≤ t → t ≤ q₁ → f t = f p₁) (c2 : ∀ t, p₂ ≤ t → t ≤ q₂ → f t = f p₂)
    {t : ℕ} (ht : t < K) :
    f (psi h₁ p₁ q₁ h₂ p₂ q₂ (phi h₁ p₁ q₁ h₂ p₂ q₂ t)) = f t ∧
    f (psi h₁ p₁ q₁ h₂ p₂ q₂ (phi h₁ p₁ q₁ h₂ p₂ q₂ t + 1)) = f (t + 1) := by
  have h := phi_spec H t
  generalize phi h₁ p₁ q₁ h₂ p₂ q₂ t = u at *
  have a : (psi h₁ p₁ q₁ h₂ p₂ q₂ u = t) ∨ (psi h₁ p₁ q₁ h₂ p₂ q₂ u = p₁ ∧ p₁ ≤ t ∧ t ≤ q₁) ∨
      (psi h₁ p₁ q₁ h₂ p₂ q₂ u = p₂ ∧ p₂ ≤ t ∧ t ≤ q₂) := by
    have x := psi_spec H u
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
    clear c1 c2
    rcases x with x | x | x | x | x <;> rcases h with h | h | h | h | h <;> omega
  have b : (psi h₁ p₁ q₁ h₂ p₂ q₂ (u + 1) = t + 1) ∨
      (psi h₁ p₁ q₁ h₂ p₂ q₂ (u + 1) = p₁ ∧ p₁ ≤ t + 1 ∧ t + 1 ≤ q₁) ∨
      (psi h₁ p₁ q₁ h₂ p₂ q₂ (u + 1) = p₂ ∧ p₂ ≤ t + 1 ∧ t + 1 ≤ q₂) := by
    have x := psi_spec H (u + 1)
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
    clear c1 c2 a
    rcases x with x | x | x | x | x <;> rcases h with h | h | h | h | h <;> omega
  constructor
  · rcases a with a | ⟨a, a', a''⟩ | ⟨a, a', a''⟩
    · rw [a]
    · rw [a, c1 t a' a'']
    · rw [a, c2 t a' a'']
  · rcases b with a | ⟨a, a', a''⟩ | ⟨a, a', a''⟩
    · rw [a]
    · rw [a, c1 _ a' a'']
    · rw [a, c2 _ a' a'']

lemma psi_isl (H : Pr h₁ p₁ q₁ h₂ p₂ q₂ K L) {f : ℕ → Bool}
    (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    (c1 : ∀ t, p₁ ≤ t → t ≤ q₁ → f t = f p₁) (c2 : ∀ t, p₂ ≤ t → t ≤ q₂ → f t = f p₂) (t : ℕ) :
    f (psi h₁ p₁ q₁ h₂ p₂ q₂ t) = f (psi h₁ p₁ q₁ h₂ p₂ q₂ (t + 1)) ∨
    f (psi h₁ p₁ q₁ h₂ p₂ q₂ (t + 1)) = f (psi h₁ p₁ q₁ h₂ p₂ q₂ (t + 2)) := by
  have st : ∀ t, psi h₁ p₁ q₁ h₂ p₂ q₂ (t + 1) = psi h₁ p₁ q₁ h₂ p₂ q₂ t + 1 ∨
      f (psi h₁ p₁ q₁ h₂ p₂ q₂ t) = f (psi h₁ p₁ q₁ h₂ p₂ q₂ (t + 1)) := by
    intro t
    have a : psi h₁ p₁ q₁ h₂ p₂ q₂ (t + 1) = psi h₁ p₁ q₁ h₂ p₂ q₂ t + 1 ∨
        psi h₁ p₁ q₁ h₂ p₂ q₂ (t + 1) = psi h₁ p₁ q₁ h₂ p₂ q₂ t ∨
        (psi h₁ p₁ q₁ h₂ p₂ q₂ t = p₁ ∧ psi h₁ p₁ q₁ h₂ p₂ q₂ (t + 1) = q₁) ∨
        (psi h₁ p₁ q₁ h₂ p₂ q₂ t = p₂ ∧ psi h₁ p₁ q₁ h₂ p₂ q₂ (t + 1) = q₂) := by
      have x := psi_spec H t
      have y := psi_spec H (t + 1)
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := H
      clear c1 c2 isl
      rcases x with x | x | x | x | x <;> rcases y with y | y | y | y | y <;> omega
    rcases a with a | a | ⟨a, a'⟩ | ⟨a, a'⟩
    · exact Or.inl a
    · exact Or.inr (by rw [a])
    · exact Or.inr (by rw [a, a', c1 q₁ H.1 le_rfl])
    · exact Or.inr (by rw [a, a', c2 q₂ H.2.2.1 le_rfl])
  rcases st t with a | a
  · rcases st (t + 1) with a' | a'
    · rw [a', a]
      by_cases h : f (psi h₁ p₁ q₁ h₂ p₂ q₂ t) = f (psi h₁ p₁ q₁ h₂ p₂ q₂ t + 1)
      · exact Or.inl h
      · exact Or.inr (isl _ h)
    · exact Or.inr a'
  · exact Or.inl a
end contraction
/-! ## From the points to a finite configuration -/

lemma allb_intro {n : ℕ} {f : ℕ → Bool} (h : ∀ i < n, f i = true) : allb n f = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allb, Bool.and_eq_true]
    exact ⟨h n (by omega), ih (fun i hi => h i (by omega))⟩

/-- The hypotheses on the points. -/
structure Pts (K N : ℕ) (d : Fin N → Fin N → ℕ) (b : Fin N → ℕ → Bool) : Prop where
  bd : ∀ x y, x ≠ y → d x y < 2 * K
  rev : ∀ x y, x ≠ y → d y x + K = d x y ∨ d x y + K = d y x
  tri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
    (2 ≤ tn (2 * K) (d x y) (d y z) ∧ tn (2 * K) (d x y) (d y z) ≤ K ∧
      2 ≤ tn (2 * K) (d y z) (d z x) ∧ tn (2 * K) (d y z) (d z x) ≤ K ∧
      2 ≤ tn (2 * K) (d z x) (d x y) ∧ tn (2 * K) (d z x) (d x y) ≤ K) ∨
    (K ≤ tn (2 * K) (d x y) (d y z) ∧ tn (2 * K) (d x y) (d y z) + 2 ≤ 2 * K ∧
      K ≤ tn (2 * K) (d y z) (d z x) ∧ tn (2 * K) (d y z) (d z x) + 2 ≤ 2 * K ∧
      K ≤ tn (2 * K) (d z x) (d x y) ∧ tn (2 * K) (d z x) (d x y) + 2 ≤ 2 * K)
  anti : ∀ x t, b x (t + K) = !(b x t)
  isl : ∀ x t, b x t ≠ b x (t + 1) → b x (t + 1) = b x (t + 2)
  fit : ∀ x y, x ≠ y → b x (d x y) = true ∧ b x (d x y + 1) = true

section link
variable {h₁ p₁ q₁ h₂ p₂ q₂ K L N P : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool}

lemma no_block (T : Pts K N d b) {x y z : Fin N} (hxy : x ≠ y) (hyz : y ≠ z)
    (c1 : ∀ t, p₁ ≤ t → t ≤ q₁ → b y t = b y p₁) (c2 : ∀ t, p₂ ≤ t → t ≤ q₂ → b y t = b y p₂) :
    (d x y < K → d y z < K → ¬ Bk p₁ q₁ p₂ q₂ (d x y) (d y z)) ∧
    (K ≤ d x y → K ≤ d y z → ¬ Bk p₁ q₁ p₂ q₂ (d x y - K) (d y z - K)) := by
  have f1 := (T.fit y x hxy.symm).1
  have f2 := (T.fit y z hyz).1
  have a1 := T.bd x y hxy
  have a2 := T.bd y x hxy.symm
  have r := T.rev x y hxy
  constructor
  · intro h1 h2 hb
    have e : d y x = d x y + K := by omega
    rw [e, T.anti] at f1
    rcases hb with ⟨u1, u2, u3, u4⟩ | ⟨u1, u2, u3, u4⟩
    · rw [c1 _ u1 u2.le, ← c1 _ u3 u4.le, f2] at f1; simp at f1
    · rw [c2 _ u1 u2.le, ← c2 _ u3 u4.le, f2] at f1; simp at f1
  · intro h1 h2 hb
    have e : d y x = d x y - K := by omega
    rw [e] at f1
    rw [show d y z = d y z - K + K by omega, T.anti] at f2
    rcases hb with ⟨u1, u2, u3, u4⟩ | ⟨u1, u2, u3, u4⟩
    · rw [c1 _ u3 u4.le, ← c1 _ u1 u2.le, f1] at f2; simp at f2
    · rw [c2 _ u3 u4.le, ← c2 _ u1 u2.le, f1] at f2; simp at f2

lemma mkCf (T : Pts K N d b) (H : Pr h₁ p₁ q₁ h₂ p₂ q₂ K L) (pt : ℕ → Fin N) (m : ℕ → ℕ) (WD : List ℕ)
    (inj : ∀ p q, p < P → q < P → p ≠ q → pt p ≠ pt q)
    (c1 : ∀ p < P, ∀ t, p₁ ≤ t → t ≤ q₁ → b (pt p) t = b (pt p) p₁)
    (c2 : ∀ p < P, ∀ t, p₂ ≤ t → t ≤ q₂ → b (pt p) t = b (pt p) p₂)
    (hm : ∀ p < P, m p < 8 ∧ ∀ t ≤ L, b (pt p) (psi h₁ p₁ q₁ h₂ p₂ q₂ t) = tb (WD.getD (8 * p + m p) 0) t) :
    Cf L P WD (fun p q => Ph h₁ p₁ q₁ h₂ p₂ q₂ K L (d (pt p) (pt q))) m := by
  refine ⟨?_, ?_, ?_, fun p hp => (hm p hp).1, ?_, ?_⟩
  · intro p q hp hq hne
    obtain ⟨s, hs, e⟩ := Ph_spec (h₁ := h₁) (p₁ := p₁) (q₁ := q₁) (h₂ := h₂) (p₂ := p₂) (q₂ := q₂) (L := L)
      _ (T.bd _ _ (inj p q hp hq hne))
    have := phi_lt H hs
    try dsimp only
    omega
  · intro p q hp hq hne
    have a1 := T.bd _ _ (inj p q hp hq hne)
    have a2 := T.bd _ _ (inj p q hp hq hne).symm
    try dsimp only
    unfold Ph
    rcases T.rev _ _ (inj p q hp hq hne) with r | r
    · left
      rw [if_pos (show d (pt q) (pt p) < K by omega), if_neg (show ¬ d (pt p) (pt q) < K by omega),
        show d (pt p) (pt q) - K = d (pt q) (pt p) by omega]
    · right
      rw [if_pos (show d (pt p) (pt q) < K by omega), if_neg (show ¬ d (pt q) (pt p) < K by omega),
        show d (pt q) (pt p) - K = d (pt p) (pt q) by omega]
  · intro p q r hp hq hr h1 h2 h3
    have i1 := inj p q hp hq h1
    have i2 := inj q r hq hr h2
    have i3 := inj r p hr hp (Ne.symm h3)
    have n1 := no_block T i1 i2 (c1 q hq) (c2 q hq)
    have n2 := no_block T i2 i3 (c1 r hr) (c2 r hr)
    have n3 := no_block T i3 i1 (c1 p hp) (c2 p hp)
    have t1 := turn_ok H (T.bd _ _ i1) (T.bd _ _ i2) n1.1 n1.2
    have t2 := turn_ok H (T.bd _ _ i2) (T.bd _ _ i3) n2.1 n2.2
    have t3 := turn_ok H (T.bd _ _ i3) (T.bd _ _ i1) n3.1 n3.2
    try dsimp only
    rw [Tb, Bool.or_eq_true]
    simp only [Bool.and_eq_true, ra_iff, rb_iff]
    rcases T.tri _ _ _ i1 i2 (Ne.symm i3) with ⟨a, a', c, c', e, e'⟩ | ⟨a, a', c, c', e, e'⟩
    · exact Or.inl ⟨t1.1 ⟨a, a'⟩, t2.1 ⟨c, c'⟩, t3.1 ⟨e, e'⟩⟩
    · exact Or.inr ⟨t1.2 ⟨a, a'⟩, t2.2 ⟨c, c'⟩, t3.2 ⟨e, e'⟩⟩
  · intro p hp
    have hw := (hm p hp).2
    rw [iso, Bool.not_eq_false']
    apply allb_intro
    intro t ht
    rw [← hw t (by omega), ← hw (t + 1) (by omega), ← hw (t + 2) (by omega)]
    rcases psi_isl H (T.isl (pt p)) (c1 p hp) (c2 p hp) t with h | h
    · rw [h]; simp
    · rw [h]; simp
  · intro p q hp hq hne
    have hw := (hm p hp).2
    have i1 := inj p q hp hq hne
    obtain ⟨f1, f2⟩ := T.fit _ _ i1
    have a1 := T.bd _ _ i1
    try dsimp only
    rw [dr]
    unfold Ph
    by_cases h : d (pt p) (pt q) < K
    · have l := phi_lt H h
      obtain ⟨r1, r2⟩ := read H (c1 p hp) (c2 p hp) h
      rw [if_pos h, (Nat.blt_eq).mpr l, cond_true, ← hw _ l.le, ← hw _ l, r1, r2, f1, f2]
      rfl
    · have h' : d (pt p) (pt q) - K < K := by omega
      have l := phi_lt H h'
      obtain ⟨r1, r2⟩ := read H (c1 p hp) (c2 p hp) h'
      have g1 := T.anti (pt p) (d (pt p) (pt q) - K)
      have g2 := T.anti (pt p) (d (pt p) (pt q) - K + 1)
      rw [show d (pt p) (pt q) - K + K = d (pt p) (pt q) by omega, f1] at g1
      rw [show d (pt p) (pt q) - K + 1 + K = d (pt p) (pt q) + 1 by omega, f2] at g2
      have hb : Nat.blt (phi h₁ p₁ q₁ h₂ p₂ q₂ (d (pt p) (pt q) - K) + L) L = false := by
        cases c : Nat.blt (phi h₁ p₁ q₁ h₂ p₂ q₂ (d (pt p) (pt q) - K) + L) L with
        | false => rfl
        | true => rw [Nat.blt_eq] at c; omega
      rw [if_neg h, hb, cond_false, Nat.add_sub_cancel, ← hw _ l.le, ← hw _ l, r1, r2, ← g1, ← g2]
      rfl

/-- Two different points have opposite values at two consecutive ticks. -/
lemma differ (T : Pts K N d b) {x y : Fin N} (h : x ≠ y) :
    ∃ t < K, b x t ≠ b y t ∧ b x (t + 1) ≠ b y (t + 1) := by
  have key : ∀ x y : Fin N, x ≠ y → d x y < K → ∃ t < K, b x t ≠ b y t ∧ b x (t + 1) ≠ b y (t + 1) := by
    intro x y h hk
    obtain ⟨f1, f2⟩ := T.fit x y h
    obtain ⟨g1, g2⟩ := T.fit y x h.symm
    have e : d y x = d x y + K := by
      rcases T.rev x y h with r | r
      · omega
      · exact r.symm
    rw [e, T.anti] at g1
    rw [e, show d x y + K + 1 = d x y + 1 + K by ring, T.anti] at g2
    refine ⟨_, hk, ?_, ?_⟩
    · rw [f1]; intro c; rw [← c] at g1; simp at g1
    · rw [f2]; intro c; rw [← c] at g2; simp at g2
  by_cases hk : d x y < K
  · exact key x y h hk
  · have := T.rev x y h
    have := T.bd x y h
    have := T.bd y x h.symm
    obtain ⟨t, ht, a, c⟩ := key y x h.symm (by omega)
    exact ⟨t, ht, a.symm, c.symm⟩
end link

/-! ## The words -/

/-- Class of a point without a change at slot 0. -/
def Wd (n : ℕ) (s : Bool) (u v k : ℕ) (f : ℕ → Bool) : Prop :=
  f 0 = s ∧ ∀ m ≤ n - 1, f (2 * m + 1) = (s ^^ (decide (u < m) ^^ (decide (v < m) ^^ decide (k < m))))

/-- Class of a point with a change at slot 0. -/
def Wc (n : ℕ) (s : Bool) (i : ℕ) (f : ℕ → Bool) : Prop :=
  f 0 = s ∧ f 1 = !s ∧ ∀ m ≤ n - 2, f (2 * m + 2) = (!s ^^ (decide (i < m) ^^ decide (i + 1 < m)))

lemma Wd.p1 {n s u v k f} (h : Wd n s u v k f) : Wd n s u k v f :=
  ⟨h.1, fun m hm => by rw [h.2 m hm, Bool.xor_comm (decide (v < m))]⟩

lemma Wd.p2 {n s u v k f} (h : Wd n s u v k f) : Wd n s v k u f :=
  ⟨h.1, fun m hm => by
    rw [h.2 m hm]
    cases decide (u < m) <;> cases decide (v < m) <;> cases decide (k < m) <;> cases s <;> rfl⟩

lemma Wd.q1 {n s u v k f} (h : Wd n s u v k f) : Wd n s k u v f :=
  ⟨h.1, fun m hm => by rw [h.2 m hm]; cases decide (u < m) <;> cases decide (v < m) <;> cases decide (k < m) <;> cases s <;> rfl⟩

lemma Wd.q2 {n s u v k f} (h : Wd n s u v k f) : Wd n s u k v f :=
  ⟨h.1, fun m hm => by rw [h.2 m hm]; cases decide (u < m) <;> cases decide (v < m) <;> cases decide (k < m) <;> cases s <;> rfl⟩

lemma dl {a b c d : ℕ} (h : a < b ↔ c < d) : decide (a < b) = decide (c < d) := decide_eq_decide.mpr h

lemma Wd.fill {n s u v k f} (h : Wd n s u v k f) (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    {q : ℕ} (hq : q < n - 1) (h1 : q ≠ u) (h2 : q ≠ v) (h3 : q ≠ k) :
    f (2 * q + 3) = f (2 * q + 1) ∧ f (2 * q + 2) = f (2 * q + 1) := by
  have e : f (2 * q + 3) = f (2 * q + 1) := by
    rw [show 2 * q + 3 = 2 * (q + 1) + 1 by ring, h.2 (q + 1) (by omega), h.2 q (by omega),
      dl (show u < q + 1 ↔ u < q by omega), dl (show v < q + 1 ↔ v < q by omega),
      dl (show k < q + 1 ↔ k < q by omega)]
  refine ⟨e, ?_⟩
  by_contra hne
  have := isl (2 * q + 1) (Ne.symm hne)
  exact hne (this.trans e)

lemma Wd.const {n s u v k f} (h : Wd n s u v k f) (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    {A B : ℕ} (hB : B ≤ n - 1) (h1 : u ≤ A ∨ B ≤ u) (h2 : v ≤ A ∨ B ≤ v) (h3 : k ≤ A ∨ B ≤ k) :
    ∀ t, 2 * A + 3 ≤ t → t ≤ 2 * B + 1 → f t = f (2 * A + 3) := by
  have odd : ∀ m, A < m → m ≤ B → f (2 * m + 1) = f (2 * A + 3) := by
    intro m a c
    rw [show 2 * A + 3 = 2 * (A + 1) + 1 by ring, h.2 m (by omega), h.2 (A + 1) (by omega),
      dl (show u < m ↔ u < A + 1 by omega), dl (show v < m ↔ v < A + 1 by omega),
      dl (show k < m ↔ k < A + 1 by omega)]
  intro t a c
  rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
  · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    rw [show 2 * (r + 1) = 2 * r + 2 by ring,
      (h.fill isl (by omega) (by omega) (by omega) (by omega)).2]
    exact odd r (by omega) (by omega)
  · exact odd q (by omega) (by omega)

lemma Wc.fill {n s i f} (h : Wc n s i f) (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    (anti : ∀ t, f (t + (2 * n - 1)) = !(f t)) (hi : i + 1 < n - 2)
    {q : ℕ} (hq : q ≤ n - 2) (h1 : q ≠ i) (h2 : q ≠ i + 1) : f (2 * q + 3) = f (2 * q + 2) := by
  rcases Nat.eq_or_lt_of_le hq with e | e
  · have a := anti 0
    rw [Nat.zero_add, h.1] at a
    rw [show 2 * q + 3 = 2 * n - 1 by omega, a, h.2.2 q hq, decide_eq_true (show i < q by omega),
      decide_eq_true (show i + 1 < q by omega)]
    simp
  · have e : f (2 * q + 4) = f (2 * q + 2) := by
      rw [show 2 * q + 4 = 2 * (q + 1) + 2 by ring, h.2.2 (q + 1) (by omega), h.2.2 q hq,
        dl (show i < q + 1 ↔ i < q by omega), dl (show i + 1 < q + 1 ↔ i + 1 < q by omega)]
    by_contra hne
    have := isl (2 * q + 2) (Ne.symm hne)
    exact hne (this.trans e)

lemma Wc.const {n s i f} (h : Wc n s i f) (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    (anti : ∀ t, f (t + (2 * n - 1)) = !(f t)) (hi : i + 1 < n - 2)
    {A B : ℕ} (hB : B ≤ n - 2) (h1 : i + 1 < A ∨ B ≤ i + 1) (h2 : i + 1 < A ∨ B ≤ i) :
    ∀ t, 2 * A + 3 ≤ t → t ≤ 2 * B + 1 → f t = f (2 * A + 3) := by
  have ev : ∀ m, A ≤ m → m < B → f (2 * m + 2) = f (2 * A + 2) := by
    intro m a c
    rw [h.2.2 m (by omega), h.2.2 A (by omega), dl (show i < m ↔ i < A by omega),
      dl (show i + 1 < m ↔ i + 1 < A by omega)]
  have al : ∀ t, 2 * A + 3 ≤ t → t ≤ 2 * B + 1 → f t = f (2 * A + 2) := by
    intro t a c
    rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
    · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      exact ev r (by omega) (by omega)
    · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      rw [show 2 * (r + 1) + 1 = 2 * r + 3 by ring, h.fill isl anti hi (by omega) (by omega) (by omega)]
      exact ev r (by omega) (by omega)
  intro t a c
  rw [al t a c, al (2 * A + 3) le_rfl (by omega)]

/-! ## The chain rule -/

section chain
variable {n N : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool}

lemma same_class (T : Pts (2 * n - 1) N d b) (hn : 1 ≤ n) {s u v k} {x y : Fin N} (hx : Wd n s u v k (b x))
    (hy : Wd n s u v k (b y)) : x = y := by
  by_contra hne
  obtain ⟨t, ht, h1, h2⟩ := differ T hne
  rcases Nat.even_or_odd' t with ⟨q, rfl | rfl⟩
  · exact h2 (by rw [hx.2 q (by omega), hy.2 q (by omega)])
  · exact h1 (by rw [hx.2 q (by omega), hy.2 q (by omega)])

lemma step (T : Pts (2 * n - 1) N d b) {s u v k} {x y : Fin N} (hx : Wd n s u v k (b x))
    (hy : Wd n s u v (k + 1) (b y)) (hk : k + 1 < n - 1) (h1 : u ≠ k) (h2 : u ≠ k + 1) (h3 : v ≠ k)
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
  have fy := (hy.fill (T.isl y) (q := k) (by omega) (Ne.symm h1) (Ne.symm h3) (by omega)).2
  have fx := (hx.fill (T.isl x) (q := k + 1) (by omega) (Ne.symm h2) (Ne.symm h4) (by omega)).2
  obtain ⟨t, ht, d1, d2⟩ := differ T hne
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

lemma chain {i : ℕ} (T : Pts (2 * n - 1) N d b)
    (hf : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → i ≤ u → v ≤ i + 2 → ¬ (s = true ∧ ((v = i + 1 ∧ k < i) ∨ (u = i + 1 ∧ i + 2 < k))) → ∃ x, Wd n s u v k (b x))
    {s u v k k'} (hiu : i ≤ u) (hiv : v ≤ i + 2) (hex : ∀ m, k ≤ m → m < k' → ¬ (s = true ∧ ((v = i + 1 ∧ m < i) ∨ (u = i + 1 ∧ i + 2 < m)))) (huv : u < v) (hv : v < n - 1) (hk : k ≤ k') (hk' : k' < n - 1)
    (hu : u < k ∨ k' < u) (hv' : v < k ∨ k' < v) {x y : Fin N}
    (hx : Wd n s u v k (b x)) (hy : Wd n s u v k' (b y))
    (hh : b x (2 * k + 2) = b x (2 * k + 1)) : b y (2 * k' + 2) = b y (2 * k' + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction j generalizing y with
  | zero =>
    have := same_class T (by omega) hx hy
    subst this
    exact hh
  | succ j ih =>
    obtain ⟨z, hz⟩ := hf s u v (k + j) huv hv (by omega) (by omega) (by omega) hiu hiv (hex (k + j) (by omega) (by omega))
    have := ih (fun m g h => hex m g (by omega)) (by omega) (by omega) (by omega) hz
    have hy' : Wd n s u v (k + j + 1) (b y) := hy
    have g1 : k + j + 1 < n - 1 := by omega
    have g2 : u ≠ k + j := by omega
    have g3 : u ≠ k + j + 1 := by omega
    have g4 : v ≠ k + j := by omega
    have g5 : v ≠ k + j + 1 := by omega
    exact step T hz hy' g1 g2 g3 g4 g5 this
end chain

/-! ## The contracted words -/

/-- Value of a word without a change at slot 0; the tick is `r = 0, 1, 2` steps after the start of cell `e`. -/
def vs (s : Bool) (e₁ e₂ e₃ g e r : ℕ) : Bool :=
  let σ := s ^^ (Nat.blt e₁ e ^^ (Nat.blt e₂ e ^^ Nat.blt e₃ e))
  bif Nat.beq r 0 then σ else
  bif Nat.beq r 1 then σ ^^ ((Nat.beq e e₁ && Nat.beq (g % 2) 0) ^^ ((Nat.beq e e₂ && Nat.beq (g / 2 % 2) 0) ^^
    (Nat.beq e e₃ && Nat.beq (g / 4 % 2) 0))) else
  s ^^ (Nat.blt e₁ (e + 1) ^^ (Nat.blt e₂ (e + 1) ^^ Nat.blt e₃ (e + 1)))

/-- The same for a word with a change at slot 0. -/
def vc (s : Bool) (a g e r : ℕ) : Bool :=
  let τ := !s ^^ (Nat.blt a e ^^ Nat.blt (a + 1) e)
  bif Nat.beq r 1 then τ else
  let e' := bif Nat.beq r 0 then e else e + 1
  bif Nat.beq e' (a + 1) then !s ^^ Nat.beq (g % 2) 0 else
  bif Nat.beq e' (a + 2) then s ^^ Nat.beq (g / 2 % 2) 0 else τ

lemma blt_dec (a b : ℕ) : Nat.blt a b = decide (a < b) := by
  by_cases h : a < b
  · rw [decide_eq_true h]; exact (Nat.blt_eq).mpr h
  · rw [decide_eq_false h]
    cases e : Nat.blt a b with
    | false => rfl
    | true => exact absurd ((Nat.blt_eq).mp e) h

lemma beq_dec (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · rw [decide_eq_true h, h]; exact Nat.beq_refl b
  · rw [decide_eq_false h]; exact beqf.mpr h

lemma vs_ok {n s u v k f} (h : Wd n s u v k f) (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    (κ : ℕ → ℕ) (Z e₁ e₂ e₃ : ℕ) (mono : ∀ e e', e < Z → e' < Z → (κ e < κ e' ↔ e < e'))
    (top : ∀ e < Z, κ e < n - 1) (h1 : e₁ < Z) (h2 : e₂ < Z) (h3 : e₃ < Z)
    (hu : κ e₁ = u) (hv : κ e₂ = v) (hk : κ e₃ = k) (h12 : e₁ < e₂) (h23 : e₂ < e₃) :
    ∃ g < 8, ∀ e < Z, ∀ r ≤ 2, f (2 * κ e + 1 + r) = vs s e₁ e₂ e₃ g e r := by
  let G : ℕ → ℕ := fun q => (f (2 * q + 2) == f (2 * q + 1)).toNat
  have hG : ∀ q, G q < 2 := by intro q; dsimp only [G]; cases (f (2 * q + 2) == f (2 * q + 1)) <;> decide
  have gb : ∀ q, f (2 * q + 2) = (f (2 * q + 1) ^^ decide (G q = 0)) := by
    intro q
    have : ∀ a c : Bool, a = (c ^^ decide ((a == c).toNat = 0)) := by decide
    exact this _ _
  have a1 := hG u
  have a2 := hG v
  have a3 := hG k
  subst hu hv hk
  have eqv : ∀ e e', e < Z → e' < Z → (κ e = κ e' ↔ e = e') := by
    intro e e' x1 x2
    have := mono e e' x1 x2
    have := mono e' e x2 x1
    omega
  refine ⟨G (κ e₁) + 2 * G (κ e₂) + 4 * G (κ e₃), by omega, ?_⟩
  intro e he r hr
  have l1 := mono e₁ e h1 he
  have l2 := mono e₂ e h2 he
  have l3 := mono e₃ e h3 he
  have q1 := eqv e e₁ he h1
  have q2 := eqv e e₂ he h2
  have q3 := eqv e e₃ he h3
  have tp := top e he
  have b0 : f (2 * κ e + 1) = (s ^^ (decide (e₁ < e) ^^ (decide (e₂ < e) ^^ decide (e₃ < e)))) := by
    rw [h.2 _ (by omega), dl l1, dl l2, dl l3]
  simp only [vs, blt_dec, beq_dec]
  rw [show (G (κ e₁) + 2 * G (κ e₂) + 4 * G (κ e₃)) % 2 = G (κ e₁) by omega,
    show (G (κ e₁) + 2 * G (κ e₂) + 4 * G (κ e₃)) / 2 % 2 = G (κ e₂) by omega,
    show (G (κ e₁) + 2 * G (κ e₂) + 4 * G (κ e₃)) / 4 % 2 = G (κ e₃) by omega]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · simpa using b0
  · rw [← b0]
    show f (2 * κ e + 2) = _
    by_cases c1 : e = e₁
    · subst c1
      rw [gb]
      simp [show e ≠ e₂ by omega, show e ≠ e₃ by omega]
    by_cases c2 : e = e₂
    · subst c2
      rw [gb]
      simp [c1, show e ≠ e₃ by omega]
    by_cases c3 : e = e₃
    · subst c3
      rw [gb]
      simp [c1, c2]
    · rw [(h.fill isl tp (fun x => c1 (q1.mp x)) (fun x => c2 (q2.mp x)) (fun x => c3 (q3.mp x))).2]
      simp [c1, c2, c3]
  · show f (2 * κ e + 3) = _
    rw [show 2 * κ e + 3 = 2 * (κ e + 1) + 1 by ring, h.2 _ (by omega),
      dl (show κ e₁ < κ e + 1 ↔ e₁ < e + 1 by omega), dl (show κ e₂ < κ e + 1 ↔ e₂ < e + 1 by omega),
      dl (show κ e₃ < κ e + 1 ↔ e₃ < e + 1 by omega)]
    simp

lemma vc_ok {n s i f} (h : Wc n s i f) (isl : ∀ t, f t ≠ f (t + 1) → f (t + 1) = f (t + 2))
    (anti : ∀ t, f (t + (2 * n - 1)) = !(f t)) (hi : i + 1 < n - 2)
    (κ : ℕ → ℕ) (Z a : ℕ) (mono : ∀ e e', e < Z → e' < Z → (κ e < κ e' ↔ e < e'))
    (top : ∀ e < Z, κ e < n - 1) (ha : a + 2 < Z) (h0 : κ a = i) (h1 : κ (a + 1) = i + 1)
    (h2 : κ (a + 2) = i + 2) :
    ∃ g < 8, ∀ e < Z, ∀ r ≤ 2, f (2 * κ e + 1 + r) = vc s a g e r := by
  let g1 := (f (2 * i + 3) == !s).toNat
  let g2 := (f (2 * i + 5) == s).toNat
  have b1 : g1 < 2 := by dsimp only [g1]; cases (f (2 * i + 3) == !s) <;> decide
  have b2 : g2 < 2 := by dsimp only [g2]; cases (f (2 * i + 5) == s) <;> decide
  have v1 : f (2 * i + 3) = (!s ^^ decide (g1 = 0)) := by
    have : ∀ a s : Bool, a = (!s ^^ decide ((a == !s).toNat = 0)) := by decide
    exact this _ _
  have v2 : f (2 * i + 5) = (s ^^ decide (g2 = 0)) := by
    have : ∀ a s : Bool, a = (s ^^ decide ((a == s).toNat = 0)) := by decide
    exact this _ _
  refine ⟨g1 + 2 * g2, by omega, ?_⟩
  intro e he r hr
  have l0 := mono a e (by omega) he
  have l0' := mono e a he (by omega)
  have l1 := mono (a + 1) e (by omega) he
  have l1' := mono e (a + 1) he (by omega)
  have l2 := mono (a + 2) e (by omega) he
  have l2' := mono e (a + 2) he (by omega)
  rw [h0] at l0 l0'
  rw [h1] at l1 l1'
  rw [h2] at l2 l2'
  have tp := top e he
  have b0 : f (2 * κ e + 2) = (!s ^^ (decide (a < e) ^^ decide (a + 1 < e))) := by
    rw [h.2.2 _ (by omega), dl l0, dl l1]
  simp only [vc, blt_dec, beq_dec]
  rw [show (g1 + 2 * g2) % 2 = g1 by omega, show (g1 + 2 * g2) / 2 % 2 = g2 by omega]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
  · by_cases c1 : e = a + 1
    · rw [show 2 * κ e + 1 + 0 = 2 * i + 3 by omega, v1]
      simp [c1]
    by_cases c2 : e = a + 2
    · rw [show 2 * κ e + 1 + 0 = 2 * i + 5 by omega, v2]
      simp [c2]
    · have : f (2 * κ e + 1) = f (2 * κ e + 2) := by
        rcases Nat.eq_zero_or_pos (κ e) with z | z
        · rw [z]
          have := isl 0 (by rw [h.1, Nat.zero_add, h.2.1]; cases s <;> simp)
          simpa using this
        · obtain ⟨q, hq⟩ : ∃ q, κ e = q + 1 := ⟨κ e - 1, by omega⟩
          have e1 := h.fill isl anti hi (q := q) (by omega) (by omega) (by omega)
          rw [hq, show 2 * (q + 1) + 1 = 2 * q + 3 by ring, e1, h.2.2 q (by omega),
            h.2.2 (q + 1) (by omega), dl (show i < q ↔ i < q + 1 by omega),
            dl (show i + 1 < q ↔ i + 1 < q + 1 by omega)]
      rw [Nat.add_zero, this, b0]
      simp [c1, c2]
  · show f (2 * κ e + 2) = _
    rw [b0]
    simp
  · show f (2 * κ e + 3) = _
    by_cases c1 : e = a
    · rw [show 2 * κ e + 3 = 2 * i + 3 by omega, v1]
      simp [c1]
    by_cases c2 : e = a + 1
    · rw [show 2 * κ e + 3 = 2 * i + 5 by omega, v2]
      simp [c2]
    · rw [h.fill isl anti hi (by omega) (by omega) (by omega), b0]
      simp [c1, c2]
/-! ## Assembly lemmas -/

lemma conv {f : ℕ → Bool} {ψ κ : ℕ → ℕ} {Z L p : ℕ} {LE LR WD : List ℕ} (s : Bool) (V : ℕ → ℕ → ℕ → Bool)
    (hv : ∃ g < 8, ∀ e < Z, ∀ r ≤ 2, f (2 * κ e + 1 + r) = V g e r) (h0 : f 0 = s) (z0 : ψ 0 = 0)
    (lay : ∀ t, 1 ≤ t → t ≤ L → LE.getD t 0 < Z ∧ LR.getD t 0 ≤ 2 ∧
      ψ t = 2 * κ (LE.getD t 0) + 1 + LR.getD t 0)
    (chk : allb 8 (fun g => Nat.beq (tb (WD.getD (8 * p + g) 0) 0).toNat s.toNat &&
      allb L (fun t => Nat.beq (tb (WD.getD (8 * p + g) 0) (t + 1)).toNat
        (V g (LE.getD (t + 1) 0) (LR.getD (t + 1) 0)).toNat)) = true) :
    ∃ g < 8, ∀ t ≤ L, f (ψ t) = tb (WD.getD (8 * p + g) 0) t := by
  have nb : ∀ a b : Bool, Nat.beq a.toNat b.toNat = true → b = a := by decide
  obtain ⟨g, hg, h⟩ := hv
  refine ⟨g, hg, ?_⟩
  have c := allb_spec chk g hg
  rw [Bool.and_eq_true] at c
  intro t ht
  rcases Nat.eq_zero_or_pos t with rfl | hp
  · rw [z0, h0]; exact nb _ _ c.1
  · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    obtain ⟨l1, l2, l3⟩ := lay (u + 1) hp ht
    rw [l3, h _ l1 _ l2]
    exact nb _ _ (allb_spec c.2 u (by omega))

lemma inj_of {N L P : ℕ} {b : Fin N → ℕ → Bool} {ψ m : ℕ → ℕ} {pt : ℕ → Fin N} {WD : List ℕ}
    (hm : ∀ p < P, m p < 8 ∧ ∀ t ≤ L, b (pt p) (ψ t) = tb (WD.getD (8 * p + m p) 0) t)
    (chk : allb P (fun p => allb P (fun q => Nat.beq p q || allb 8 (fun i => allb 8 (fun j =>
      !allb (L + 1) (fun t => Nat.beq (tb (WD.getD (8 * p + i) 0) t).toNat
        (tb (WD.getD (8 * q + j) 0) t).toNat))))) = true) :
    ∀ p q, p < P → q < P → p ≠ q → pt p ≠ pt q := by
  intro p q hp hq hne he
  have c := allb_spec (allb_spec chk p hp) q hq
  rw [beqf.mpr hne, Bool.false_or] at c
  have c := allb_spec (allb_spec c _ (hm p hp).1) _ (hm q hq).1
  rw [Bool.not_eq_true'] at c
  have : allb (L + 1) (fun t => Nat.beq (tb (WD.getD (8 * p + m p) 0) t).toNat
        (tb (WD.getD (8 * q + m q) 0) t).toNat) = true := by
    apply allb_intro
    intro t ht
    rw [← (hm p hp).2 t (by omega), ← (hm q hq).2 t (by omega), he]
    exact Nat.beq_refl _
  rw [this] at c
  simp at c

lemma hi_iff {f : ℕ → Bool} {ψ : ℕ → ℕ} {L w : ℕ} (σ k : ℕ) (hw : ∀ t ≤ L, f (ψ t) = tb w t) (hs : σ + 1 ≤ L)
    (e1 : ψ σ = 2 * k + 1) (e2 : ψ (σ + 1) = 2 * k + 2) :
    hi w σ = true ↔ f (2 * k + 2) = f (2 * k + 1) := by
  have nb : ∀ a b : Bool, Nat.beq a.toNat b.toNat = true ↔ a = b := by decide
  rw [hi, nb, ← hw σ (by omega), ← hw (σ + 1) hs, e1, e2]

/-! ### Case G: 2 ≤ i ∧ i + 5 < n -/

def WDG : List ℕ := [6655, 7167, 4607, 5119, 14847, 15359, 12799, 13311, 1047039, 1047551, 1044991, 1045503, 2095615, 2096127, 2093567, 2094079, 31231, 31743, 29183, 29695, 63999, 64511, 61951, 62463, 1040895, 1041407, 1032703, 1033215, 2089471, 2089983, 2081279, 2081791, 25087, 25599, 16895, 17407, 57855, 58367, 49663, 50175, 7683, 7687, 7171, 7175, 15875, 15879, 15363, 15367, 6147, 6151, 4099, 4103, 14339, 14343, 12291, 12295, 7807, 7935, 7295, 7423, 15999, 16127, 15487, 15615, 6271, 6399, 4223, 4351, 14463, 14591, 12415, 12543, 4187648, 4187136, 4189696, 4189184, 4179456, 4178944, 4181504, 4180992, 3147264, 3146752, 3149312, 3148800, 2098688, 2098176, 2100736, 2100224, 4163072, 4162560, 4165120, 4164608, 4130304, 4129792, 4132352, 4131840, 3153408, 3152896, 3161600, 3161088, 2104832, 2104320, 2113024, 2112512, 4169216, 4168704, 4177408, 4176896, 4136448, 4135936, 4144640, 4144128, 3151872, 3149824, 3160064, 3158016, 2103296, 2101248, 2111488, 2109440, 4167680, 4165632, 4175872, 4173824, 4134912, 4132864, 4143104, 4141056, 4192764, 4192760, 4193276, 4193272, 4190716, 4190712, 4191228, 4191224, 4186620, 4186616, 4187132, 4187128, 4178428, 4178424, 4178940, 4178936, 4188156, 4188152, 4190204, 4190200, 4179964, 4179960, 4182012, 4182008, 4192640, 4192512, 4193152, 4193024, 4190592, 4190464, 4191104, 4190976, 4186496, 4186368, 4187008, 4186880, 4178304, 4178176, 4178816, 4178688, 4188032, 4187904, 4190080, 4189952, 4179840, 4179712, 4181888, 4181760, 3073, 2049, 7169, 6145, 3073, 2049, 7169, 6145, 4191230, 4192254, 4187134, 4188158, 4191230, 4192254, 4187134, 4188158]

def LEG : List ℕ := [0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 5, 5, 5, 6, 6, 6]

def LRG : List ℕ := [0, 0, 1, 2, 2, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1, 2]

def κG (n i : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => i - 1
  | 2 => i
  | 3 => i + 1
  | 4 => i + 2
  | 5 => i + 3
  | _ => n - 2

set_option maxHeartbeats 4000000 in
theorem certG {e : ℕ → ℕ → ℕ} {m : ℕ → ℕ} (C : Cf 21 24 WDG e m)
    (I0 : hi (WDG.getD (8 * 8 + m 8) 0) 6 = true → hi (WDG.getD (8 * 0 + m 0) 0) 8 = true)
    (I1 : hi (WDG.getD (8 * 6 + m 6) 0) 1 = true → hi (WDG.getD (8 * 8 + m 8) 0) 6 = true)
    (I2 : hi (WDG.getD (8 * 5 + m 5) 0) 1 = true → hi (WDG.getD (8 * 7 + m 7) 0) 6 = true)
    (I3 : hi (WDG.getD (8 * 11 + m 11) 0) 14 = true → hi (WDG.getD (8 * 10 + m 10) 0) 19 = true)
    (I4 : hi (WDG.getD (8 * 9 + m 9) 0) 12 = true → hi (WDG.getD (8 * 11 + m 11) 0) 14 = true)
    (I5 : hi (WDG.getD (8 * 21 + m 21) 0) 6 = true → hi (WDG.getD (8 * 9 + m 9) 0) 8 = true)
    (I6 : hi (WDG.getD (8 * 18 + m 18) 0) 1 = true → hi (WDG.getD (8 * 21 + m 21) 0) 6 = true)
    (I7 : hi (WDG.getD (8 * 17 + m 17) 0) 1 = true → hi (WDG.getD (8 * 20 + m 20) 0) 6 = true)
    (I8 : hi (WDG.getD (8 * 16 + m 16) 0) 1 = true → hi (WDG.getD (8 * 19 + m 19) 0) 6 = true)
    (I9 : hi (WDG.getD (8 * 0 + m 0) 0) 12 = true → hi (WDG.getD (8 * 2 + m 2) 0) 14 = true)
    (I10 : hi (WDG.getD (8 * 2 + m 2) 0) 14 = true → hi (WDG.getD (8 * 1 + m 1) 0) 19 = true)
    (I11 : hi (WDG.getD (8 * 4 + m 4) 0) 14 = true → hi (WDG.getD (8 * 3 + m 3) 0) 19 = true)
    (I12 : hi (WDG.getD (8 * 15 + m 15) 0) 14 = true → hi (WDG.getD (8 * 14 + m 14) 0) 19 = true)
    (I13 : hi (WDG.getD (8 * 13 + m 13) 0) 14 = true → hi (WDG.getD (8 * 12 + m 12) 0) 19 = true)
    : False := by
  have h1 := sFull C 4398046511103 0 4 (by decide +kernel)
  have h2 := sW0 C 209 0 (by decide +kernel)
  have h3 := sD C 4384087874047 h2 h1 (by decide +kernel)
  have h4 := sFull C 4398046511103 0 7 (by decide +kernel)
  have h5 := sD C 4384087874047 h2 h4 (by decide +kernel)
  have h6 := sFull C 4398046511103 1 23 (by decide +kernel)
  have h7 := sW0 C 221 1 (by decide +kernel)
  have h8 := sD C 2202245528063 h7 h6 (by decide +kernel)
  have h9 := sFull C 4398046511103 3 23 (by decide +kernel)
  have h10 := sW0 C 255 3 (by decide +kernel)
  have h11 := sD C 2215130423807 h10 h9 (by decide +kernel)
  have h12 := sFlip C 13958637056 h3 (by decide +kernel)
  have h13 := sW0 C 243 4 (by decide +kernel)
  have h14 := sD C 12884926464 h13 h12 (by decide +kernel)
  have h15 := sFull C 4398046511103 5 22 (by decide +kernel)
  have h16 := sW0 C 255 5 (by decide +kernel)
  have h17 := sD C 4381932002819 h16 h15 (by decide +kernel)
  have h18 := sFull C 4398046511103 6 22 (by decide +kernel)
  have h19 := sW0 C 243 6 (by decide +kernel)
  have h20 := sD C 4385153226755 h19 h18 (by decide +kernel)
  have h21 := sFlip C 13958637056 h5 (by decide +kernel)
  have h22 := sW0 C 221 7 (by decide +kernel)
  have h23 := sD C 805307904 h22 h21 (by decide +kernel)
  have h24 := sFull C 4398046511103 9 13 (by decide +kernel)
  have h25 := sW0 C 209 9 (by decide +kernel)
  have h26 := sD C 13958637056 h25 h24 (by decide +kernel)
  have h27 := sFull C 4398046511103 9 15 (by decide +kernel)
  have h28 := sD C 13958637056 h25 h27 (by decide +kernel)
  have h29 := sFull C 4398046511103 9 19 (by decide +kernel)
  have h30 := sD C 13958637056 h25 h29 (by decide +kernel)
  have h31 := sFull C 4398046511103 9 20 (by decide +kernel)
  have h32 := sD C 13958637056 h25 h31 (by decide +kernel)
  have h33 := sFull C 4398046511103 10 12 (by decide +kernel)
  have h34 := sW0 C 221 10 (by decide +kernel)
  have h35 := sD C 2195800983040 h34 h33 (by decide +kernel)
  have h36 := sFull C 4398046511103 10 22 (by decide +kernel)
  have h37 := sD C 2195800983040 h34 h36 (by decide +kernel)
  have h38 := sFlip C 2202245528063 h35 (by decide +kernel)
  have h39 := sW0 C 255 12 (by decide +kernel)
  have h40 := sD C 6144 h39 h38 (by decide +kernel)
  have h41 := sFull C 4398046511103 12 22 (by decide +kernel)
  have h42 := sD C 2182916087296 h39 h41 (by decide +kernel)
  have h43 := sFlip C 4384087874047 h26 (by decide +kernel)
  have h44 := sW0 C 243 13 (by decide +kernel)
  have h45 := sD C 51539613696 h44 h43 (by decide +kernel)
  have h46 := sFull C 4398046511103 14 22 (by decide +kernel)
  have h47 := sW0 C 221 14 (by decide +kernel)
  have h48 := sD C 2186137311232 h47 h46 (by decide +kernel)
  have h49 := sFlip C 4384087874047 h28 (by decide +kernel)
  have h50 := sW0 C 209 15 (by decide +kernel)
  have h51 := sD C 54760839168 h50 h49 (by decide +kernel)
  have h52 := sFull C 4398046511103 16 17 (by decide +kernel)
  have h53 := sW0 C 243 16 (by decide +kernel)
  have h54 := sD C 3229612540 h53 h52 (by decide +kernel)
  have h55 := sFull C 4398046511103 16 23 (by decide +kernel)
  have h56 := sD C 3229612540 h53 h55 (by decide +kernel)
  have h57 := sFlip C 4394816898563 h54 (by decide +kernel)
  have h58 := sW0 C 255 17 (by decide +kernel)
  have h59 := sD C 12884901888 h58 h57 (by decide +kernel)
  have h60 := sFull C 4398046511103 17 23 (by decide +kernel)
  have h61 := sD C 16114508284 h58 h60 (by decide +kernel)
  have h62 := sFull C 4398046511103 18 23 (by decide +kernel)
  have h63 := sW0 C 243 18 (by decide +kernel)
  have h64 := sD C 12893284348 h63 h62 (by decide +kernel)
  have h65 := sFlip C 4384087874047 h30 (by decide +kernel)
  have h66 := sW0 C 209 19 (by decide +kernel)
  have h67 := sD C 3221232000 h66 h65 (by decide +kernel)
  have h68 := sFlip C 4384087874047 h32 (by decide +kernel)
  have h69 := sW0 C 221 20 (by decide +kernel)
  have h70 := sD C 3221225856 h69 h68 (by decide +kernel)
  have h71 := sFlip C 16114508284 h17 (by decide +kernel)
  have h72 := sW0 C 221 22 (by decide +kernel)
  have h73 := sD C 9667870720 h72 h71 (by decide +kernel)
  have h74 := sFlip C 12893284348 h20 (by decide +kernel)
  have h75 := sD C 8594129920 h72 h74 (by decide +kernel)
  have h76 := sFlip C 2202245528063 h37 (by decide +kernel)
  have h77 := sD C 2200096999424 h72 h76 (by decide +kernel)
  have h78 := sFlip C 2215130423807 h42 (by decide +kernel)
  have h79 := sD C 2208686931968 h72 h78 (by decide +kernel)
  have h80 := sFlip C 2211909199871 h48 (by decide +kernel)
  have h81 := sD C 2207613191168 h72 h80 (by decide +kernel)
  have h82 := sFlip C 2195800983040 h8 (by decide +kernel)
  have h83 := sW0 C 221 23 (by decide +kernel)
  have h84 := sD C 4296016384 h83 h82 (by decide +kernel)
  have h85 := sFlip C 2182916087296 h11 (by decide +kernel)
  have h86 := sD C 1053184 h83 h85 (by decide +kernel)
  have h87 := sFlip C 4394816898563 h56 (by decide +kernel)
  have h88 := sD C 4294967810 h83 h87 (by decide +kernel)
  have h89 := sFlip C 4381932002819 h61 (by decide +kernel)
  have h90 := sD C 4610 h83 h89 (by decide +kernel)
  have h91 := sFlip C 4385153226755 h64 (by decide +kernel)
  have h92 := sD C 2147487746 h83 h91 (by decide +kernel)
  have h93 := sFlip C 4610 h73 (by decide +kernel)
  have h94 := sW C 251 22 h16 h93 (by decide +kernel)
  have h95 := sFlip C 2200096999424 h84 (by decide +kernel)
  have h96 := sW C 93 23 h7 h95 (by decide +kernel)
  have h97 := sFlip C 8594129920 h92 (by decide +kernel)
  have h98 := sW C 242 23 h63 h97 (by decide +kernel)
  have h99 := sFlip C 9667870720 h90 (by decide +kernel)
  have h100 := sW C 251 23 h58 h99 (by decide +kernel)
  have h101 := sFlip C 4296016384 h77 (by decide +kernel)
  have h102 := sW C 93 22 h34 h101 (by decide +kernel)
  have h103 := sFlip C 1053184 h79 (by decide +kernel)
  have h104 := sW C 223 22 h39 h103 (by decide +kernel)
  have h105 := sFlip C 2147487746 h75 (by decide +kernel)
  have h106 := sW C 242 22 h19 h105 (by decide +kernel)
  have h107 := sFlip C 2208686931968 h86 (by decide +kernel)
  have h108 := sW C 223 23 h10 h107 (by decide +kernel)
  have h109 := sFlip C 2148536320 h81 (by decide +kernel)
  have h110 := sW C 205 22 h47 h109 (by decide +kernel)
  have h111 := sFlip C 1077938176 h88 (by decide +kernel)
  have h112 := sW C 179 23 h53 h111 (by decide +kernel)
  rcases sX C 17 192 h2 (by decide +kernel) with h113 | h113
  ·
    have h114 := sFlip C 3221225856 h23 (by decide +kernel)
    have h115 := sD C 1073741952 h113 h114 (by decide +kernel)
    have h116 := sW0 C 243 8 (by decide +kernel)
    have h117 := sJ C 81 I0 h116 h113 (by decide +kernel)
    have h118 := sJ C 80 I1 h106 h117 (by decide +kernel)
    have h119 := sD C 2147487744 h118 h105 (by decide +kernel)
    have h120 := sFlip C 268435968 h115 (by decide +kernel)
    have h121 := sW C 85 0 h22 h120 (by decide +kernel)
    have h122 := sJ C 81 I2 h94 h121 (by decide +kernel)
    have h123 := sD C 4608 h122 h93 (by decide +kernel)
    have h124 := sFlip C 9663676416 h123 (by decide +kernel)
    have h125 := sW C 153 5 h72 h124 (by decide +kernel)
    have h126 := sFlip C 8589935616 h119 (by decide +kernel)
    have h127 := sW C 17 6 h125 h126 (by decide +kernel)
    have h128 := sD C 2199023255552 h127 h77 (by decide +kernel)
    have h129 := sFlip C 1048576 h128 (by decide +kernel)
    have h130 := sW C 13 22 h102 h129 (by decide +kernel)
    have h131 := sW0 C 221 11 (by decide +kernel)
    have h132 := sJ C 13 I3 h131 h130 (by decide +kernel)
    have h133 := sJ C 1 I4 h25 h132 (by decide +kernel)
    have h134 := sFlip C 13690209792 h67 (by decide +kernel)
    have h135 := sD C 4563403264 h133 h134 (by decide +kernel)
    have h136 := sFlip C 805307904 h70 (by decide +kernel)
    have h137 := sD C 268435968 h133 h136 (by decide +kernel)
    have h138 := sW0 C 243 21 (by decide +kernel)
    have h139 := sJ C 81 I5 h138 h133 (by decide +kernel)
    have h140 := sJ C 80 I6 h98 h139 (by decide +kernel)
    have h141 := sD C 8589935616 h140 h97 (by decide +kernel)
    have h142 := sFlip C 1073741952 h137 (by decide +kernel)
    have h143 := sW C 85 9 h69 h142 (by decide +kernel)
    have h144 := sJ C 81 I7 h100 h143 (by decide +kernel)
    have h145 := sD C 9663676416 h144 h99 (by decide +kernel)
    have h146 := sFlip C 2147487744 h141 (by decide +kernel)
    have h147 := sW C 85 18 h83 h146 (by decide +kernel)
    have h148 := sD C 4294967298 h147 h88 (by decide +kernel)
    have h149 := sFlip C 4608 h145 (by decide +kernel)
    have h150 := sD C 4096 h147 h149 (by decide +kernel)
    have h151 := sFlip C 6144 h59 (by decide +kernel)
    have h152 := sFlip C 8589934592 h150 (by decide +kernel)
    have h153 := sT C 4096 h152 h148 h151 (by decide +kernel)
    have h154 := sT C 2 h153 h152 h148 (by decide +kernel)
    have h155 := sFlip C 1073744000 h135 (by decide +kernel)
    have h156 := sW C 81 9 h66 h155 (by decide +kernel)
    have h157 := sJ C 17 I8 h112 h156 (by decide +kernel)
    have h158 := sFlip C 4194304 h154 (by decide +kernel)
    have h159 := sD C 0 h157 h158 (by decide +kernel)
    exact tb0 _ h159
  ·
    have h160 := sFlip C 51539613696 h14 (by decide +kernel)
    have h161 := sD C 34359742464 h113 h160 (by decide +kernel)
    have h162 := sW0 C 221 2 (by decide +kernel)
    have h163 := sI C 208 I9 h113 h162 (by decide +kernel)
    have h164 := sI C 80 I10 h163 h96 (by decide +kernel)
    have h165 := sD C 1073743872 h164 h95 (by decide +kernel)
    have h166 := sFlip C 8589950976 h161 (by decide +kernel)
    have h167 := sW C 240 0 h13 h166 (by decide +kernel)
    have h168 := sI C 208 I11 h167 h108 (by decide +kernel)
    have h169 := sD C 9663676416 h168 h107 (by decide +kernel)
    have h170 := sFlip C 4608 h169 (by decide +kernel)
    have h171 := sW C 153 3 h83 h170 (by decide +kernel)
    have h172 := sFlip C 4294967808 h165 (by decide +kernel)
    have h173 := sW C 136 1 h171 h172 (by decide +kernel)
    have h174 := sD C 2 h173 h92 (by decide +kernel)
    have h175 := sFlip C 4194304 h174 (by decide +kernel)
    have h176 := sW C 162 23 h98 h175 (by decide +kernel)
    have h177 := sW0 C 243 21 (by decide +kernel)
    have h178 := sI C 162 I6 h176 h177 (by decide +kernel)
    have h179 := sI C 128 I5 h178 h25 (by decide +kernel)
    have h180 := sFlip C 12884926464 h45 (by decide +kernel)
    have h181 := sD C 8589950976 h179 h180 (by decide +kernel)
    have h182 := sFlip C 12884928000 h51 (by decide +kernel)
    have h183 := sD C 8589952000 h179 h182 (by decide +kernel)
    have h184 := sW0 C 221 11 (by decide +kernel)
    have h185 := sI C 208 I4 h179 h184 (by decide +kernel)
    have h186 := sI C 80 I3 h185 h102 (by decide +kernel)
    have h187 := sD C 4294967808 h186 h101 (by decide +kernel)
    have h188 := sFlip C 36507226112 h183 (by decide +kernel)
    have h189 := sW C 208 9 h50 h188 (by decide +kernel)
    have h190 := sI C 192 I12 h189 h110 (by decide +kernel)
    have h191 := sD C 2147487744 h190 h109 (by decide +kernel)
    have h192 := sFlip C 8589935616 h191 (by decide +kernel)
    have h193 := sW C 85 14 h72 h192 (by decide +kernel)
    have h194 := sFlip C 1073743872 h187 (by decide +kernel)
    have h195 := sD C 2048 h193 h194 (by decide +kernel)
    have h196 := sD C 2207613190144 h193 h79 (by decide +kernel)
    have h197 := sFlip C 4294967296 h195 (by decide +kernel)
    have h198 := sT C 2199023255552 h40 h197 h196 (by decide +kernel)
    have h199 := sFlip C 1048576 h198 (by decide +kernel)
    have h200 := sW C 15 22 h104 h199 (by decide +kernel)
    have h201 := sJ C 3 I13 h44 h200 (by decide +kernel)
    have h202 := sFlip C 34359742464 h181 (by decide +kernel)
    have h203 := sD C 0 h201 h202 (by decide +kernel)
    exact tb0 _ h203

set_option maxHeartbeats 4000000 in
theorem caseG {n N i : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (T : Pts (2 * n - 1) N d b)
    (hn : 10 ≤ n) (hc : 2 ≤ i ∧ i + 5 < n)
    (hf : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → i ≤ u → v ≤ i + 2 → ¬ (s = true ∧ ((v = i + 1 ∧ k < i) ∨ (u = i + 1 ∧ i + 2 < k))) → ∃ x, Wd n s u v k (b x))
    {x y : Fin N} (hx : Wc n true i (b x)) (hy : Wc n false i (b y)) : False := by
  have mono : ∀ e e', e < 7 → e' < 7 → (κG n i e < κG n i e' ↔ e < e') := by
    intro e e' h h'
    interval_cases e <;> interval_cases e' <;> simp only [κG] <;> omega
  have top : ∀ e < 7, κG n i e < n - 1 := by
    intro e h
    interval_cases e <;> simp only [κG] <;> omega
  have lay : ∀ t, 1 ≤ t → t ≤ 21 → LEG.getD t 0 < 7 ∧ LRG.getD t 0 ≤ 2 ∧
      psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) t = 2 * κG n i (LEG.getD t 0) + 1 + LRG.getD t 0 := by
    intro t h1 h2
    interval_cases t
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 1 = 2 * (0) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 2 = 2 * (0) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 3 = 2 * (0) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 4 = 2 * (0) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 5 = 2 * (0) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 6 = 2 * (i - 1) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 7 = 2 * (i - 1) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 8 = 2 * (i) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 9 = 2 * (i) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 10 = 2 * (i + 1) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 11 = 2 * (i + 1) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 12 = 2 * (i + 2) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 13 = 2 * (i + 2) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 14 = 2 * (i + 3) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 15 = 2 * (i + 3) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 16 = 2 * (i + 3) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 17 = 2 * (i + 3) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 18 = 2 * (i + 3) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 19 = 2 * (n - 2) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 20 = 2 * (n - 2) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 21 = 2 * (n - 2) + 1 + 2
      unfold psi; split_ifs <;> omega
  obtain ⟨z0, w0⟩ := hf true (i) (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z1, w1⟩ := hf true (i) (i + 1) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z2, w2⟩ := hf true (i) (i + 1) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z3, w3⟩ := hf true (i) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z4, w4⟩ := hf true (i) (i + 2) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z5, w5'⟩ := hf true (i) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w5 := w5'.q1
  obtain ⟨z6, w6'⟩ := hf true (i + 1) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w6 := w6'.q1
  obtain ⟨z7, w7'⟩ := hf true (i) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w7 := w7'.q1
  obtain ⟨z8, w8'⟩ := hf true (i + 1) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w8 := w8'.q1
  obtain ⟨z9, w9⟩ := hf false (i) (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z10, w10⟩ := hf false (i) (i + 1) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z11, w11⟩ := hf false (i) (i + 1) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z12, w12⟩ := hf false (i) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z13, w13⟩ := hf false (i) (i + 2) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z14, w14⟩ := hf false (i + 1) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z15, w15⟩ := hf false (i + 1) (i + 2) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z16, w16'⟩ := hf false (i) (i + 1) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w16 := w16'.q1
  obtain ⟨z17, w17'⟩ := hf false (i) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w17 := w17'.q1
  obtain ⟨z18, w18'⟩ := hf false (i + 1) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w18 := w18'.q1
  obtain ⟨z19, w19'⟩ := hf false (i) (i + 1) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w19 := w19'.q1
  obtain ⟨z20, w20'⟩ := hf false (i) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w20 := w20'.q1
  obtain ⟨z21, w21'⟩ := hf false (i + 1) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w21 := w21'.q1
  let pt : ℕ → Fin N := fun p => [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, z17, z18, z19, z20, z21, x, y].getD p x
  have hw : ∀ p < 24, ∃ g < 8, ∀ t ≤ 21, b (pt p) (psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) t) = tb (WDG.getD (8 * p + g) 0) t := by
    intro p hp
    interval_cases p
    · exact conv true (fun g e r => vs true 2 3 4 g e r) (vs_ok w0 (T.isl _) (κG n i) 7 2 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w0.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 2 3 6 g e r) (vs_ok w1 (T.isl _) (κG n i) 7 2 3 6 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w1.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 2 3 5 g e r) (vs_ok w2 (T.isl _) (κG n i) 7 2 3 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w2.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 2 4 6 g e r) (vs_ok w3 (T.isl _) (κG n i) 7 2 4 6 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w3.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 2 4 5 g e r) (vs_ok w4 (T.isl _) (κG n i) 7 2 4 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w4.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 2 4 g e r) (vs_ok w5 (T.isl _) (κG n i) 7 0 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w5.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 3 4 g e r) (vs_ok w6 (T.isl _) (κG n i) 7 0 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w6.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 1 2 4 g e r) (vs_ok w7 (T.isl _) (κG n i) 7 1 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w7.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 1 3 4 g e r) (vs_ok w8 (T.isl _) (κG n i) 7 1 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w8.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 2 3 4 g e r) (vs_ok w9 (T.isl _) (κG n i) 7 2 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w9.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 2 3 6 g e r) (vs_ok w10 (T.isl _) (κG n i) 7 2 3 6 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w10.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 2 3 5 g e r) (vs_ok w11 (T.isl _) (κG n i) 7 2 3 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w11.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 2 4 6 g e r) (vs_ok w12 (T.isl _) (κG n i) 7 2 4 6 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w12.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 2 4 5 g e r) (vs_ok w13 (T.isl _) (κG n i) 7 2 4 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w13.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 3 4 6 g e r) (vs_ok w14 (T.isl _) (κG n i) 7 3 4 6 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w14.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 3 4 5 g e r) (vs_ok w15 (T.isl _) (κG n i) 7 3 4 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w15.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 2 3 g e r) (vs_ok w16 (T.isl _) (κG n i) 7 0 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w16.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 2 4 g e r) (vs_ok w17 (T.isl _) (κG n i) 7 0 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w17.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 3 4 g e r) (vs_ok w18 (T.isl _) (κG n i) 7 0 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w18.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 2 3 g e r) (vs_ok w19 (T.isl _) (κG n i) 7 1 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w19.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 2 4 g e r) (vs_ok w20 (T.isl _) (κG n i) 7 1 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w20.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 3 4 g e r) (vs_ok w21 (T.isl _) (κG n i) 7 1 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w21.1 rfl lay (by decide +kernel)
    · exact conv true (vc true 2) (vc_ok hx (T.isl _) (T.anti _) (by omega) (κG n i) 7 2 mono top (by omega) rfl rfl rfl) hx.1 rfl lay (by decide +kernel)
    · exact conv false (vc false 2) (vc_ok hy (T.isl _) (T.anti _) (by omega) (κG n i) 7 2 mono top (by omega) rfl rfl rfl) hy.1 rfl lay (by decide +kernel)
  choose! m hm using hw
  have hr : Pr (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) (2 * n - 1) 21 := by unfold Pr; omega
  have c1 : ∀ p < 24, ∀ t, 2 * 0 + 3 ≤ t → t ≤ 2 * (i - 1) + 1 → b (pt p) t = b (pt p) (2 * 0 + 3) := by
    intro p hp
    interval_cases p
    · exact w0.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w1.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w2.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w3.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w4.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w5.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w6.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w7.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w8.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w9.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w10.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w11.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w12.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w13.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w14.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w15.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w16.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w17.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w18.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w19.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w20.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w21.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact hx.const (T.isl _) (T.anti _) (by omega) (A := 0) (B := i - 1) (by omega) (by omega) (by omega)
    · exact hy.const (T.isl _) (T.anti _) (by omega) (A := 0) (B := i - 1) (by omega) (by omega) (by omega)
  have c2 : ∀ p < 24, ∀ t, 2 * (i + 3) + 3 ≤ t → t ≤ 2 * (n - 2) + 1 → b (pt p) t = b (pt p) (2 * (i + 3) + 3) := by
    intro p hp
    interval_cases p
    · exact w0.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w1.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w2.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w3.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w4.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w5.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w6.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w7.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w8.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w9.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w10.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w11.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w12.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w13.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w14.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w15.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w16.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w17.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w18.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w19.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w20.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w21.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact hx.const (T.isl _) (T.anti _) (by omega) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega)
    · exact hy.const (T.isl _) (T.anti _) (by omega) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega)
  have C := mkCf T hr pt m WDG (inj_of hm (by decide +kernel)) c1 c2 hm
  have J0 := fun h => (hi_iff (f := b z0) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 8 (i) (hm 0 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w8.p2 w0.p2 ((hi_iff (f := b z8) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 6 (i - 1) (hm 8 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J1 := fun h => (hi_iff (f := b z8) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 6 (i - 1) (hm 8 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w6.p2 w8.p2 ((hi_iff (f := b z6) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 1 (0) (hm 6 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J2 := fun h => (hi_iff (f := b z7) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 6 (i - 1) (hm 7 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w5.p2 w7.p2 ((hi_iff (f := b z5) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 1 (0) (hm 5 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J3 := fun h => (hi_iff (f := b z10) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 19 (n - 2) (hm 10 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w11 w10 ((hi_iff (f := b z11) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (i + 3) (hm 11 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J4 := fun h => (hi_iff (f := b z11) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (i + 3) (hm 11 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w9 w11 ((hi_iff (f := b z9) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 12 (i + 2) (hm 9 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J5 := fun h => (hi_iff (f := b z9) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 8 (i) (hm 9 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w21.p2 w9.p2 ((hi_iff (f := b z21) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 6 (i - 1) (hm 21 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J6 := fun h => (hi_iff (f := b z21) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 6 (i - 1) (hm 21 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w18.p2 w21.p2 ((hi_iff (f := b z18) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 1 (0) (hm 18 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J7 := fun h => (hi_iff (f := b z20) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 6 (i - 1) (hm 20 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w17.p2 w20.p2 ((hi_iff (f := b z17) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 1 (0) (hm 17 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J8 := fun h => (hi_iff (f := b z19) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 6 (i - 1) (hm 19 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w16.p2 w19.p2 ((hi_iff (f := b z16) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 1 (0) (hm 16 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J9 := fun h => (hi_iff (f := b z2) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (i + 3) (hm 2 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w0 w2 ((hi_iff (f := b z0) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 12 (i + 2) (hm 0 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J10 := fun h => (hi_iff (f := b z1) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 19 (n - 2) (hm 1 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w2 w1 ((hi_iff (f := b z2) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (i + 3) (hm 2 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J11 := fun h => (hi_iff (f := b z3) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 19 (n - 2) (hm 3 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w4 w3 ((hi_iff (f := b z4) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (i + 3) (hm 4 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J12 := fun h => (hi_iff (f := b z14) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 19 (n - 2) (hm 14 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w15 w14 ((hi_iff (f := b z15) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (i + 3) (hm 15 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J13 := fun h => (hi_iff (f := b z12) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 19 (n - 2) (hm 12 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w13 w12 ((hi_iff (f := b z13) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (i + 3) (hm 13 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  exact certG C J0 J1 J2 J3 J4 J5 J6 J7 J8 J9 J10 J11 J12 J13
/-! ### Case L1: i = 1 -/

def WDL1 : List ℕ := [207, 223, 143, 159, 463, 479, 399, 415, 32719, 32735, 32655, 32671, 65487, 65503, 65423, 65439, 975, 991, 911, 927, 1999, 2015, 1935, 1951, 32527, 32543, 32271, 32287, 65295, 65311, 65039, 65055, 783, 799, 527, 543, 1807, 1823, 1551, 1567, 243, 247, 227, 231, 499, 503, 483, 487, 195, 199, 131, 135, 451, 455, 387, 391, 130864, 130848, 130928, 130912, 130608, 130592, 130672, 130656, 98352, 98336, 98416, 98400, 65584, 65568, 65648, 65632, 130096, 130080, 130160, 130144, 129072, 129056, 129136, 129120, 98544, 98528, 98800, 98784, 65776, 65760, 66032, 66016, 130288, 130272, 130544, 130528, 129264, 129248, 129520, 129504, 98496, 98432, 98752, 98688, 65728, 65664, 65984, 65920, 130240, 130176, 130496, 130432, 129216, 129152, 129472, 129408, 131020, 131016, 131036, 131032, 130956, 130952, 130972, 130968, 130828, 130824, 130844, 130840, 130572, 130568, 130588, 130584, 130876, 130872, 130940, 130936, 130620, 130616, 130684, 130680, 97, 65, 225, 193, 97, 65, 225, 193, 130974, 131006, 130846, 130878, 130974, 131006, 130846, 130878]

def LEL1 : List ℕ := [0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5]

def LRL1 : List ℕ := [0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1, 2]

def κL1 (n i : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => i
  | 2 => i + 1
  | 3 => i + 2
  | 4 => i + 3
  | _ => n - 2

set_option maxHeartbeats 4000000 in
theorem certL1 {e : ℕ → ℕ → ℕ} {m : ℕ → ℕ} (C : Cf 16 19 WDL1 e m)
    (I0 : hi (WDL1.getD (8 * 6 + m 6) 0) 1 = true → hi (WDL1.getD (8 * 0 + m 0) 0) 3 = true)
    (I1 : hi (WDL1.getD (8 * 9 + m 9) 0) 9 = true → hi (WDL1.getD (8 * 8 + m 8) 0) 14 = true)
    (I2 : hi (WDL1.getD (8 * 7 + m 7) 0) 7 = true → hi (WDL1.getD (8 * 9 + m 9) 0) 9 = true)
    (I3 : hi (WDL1.getD (8 * 16 + m 16) 0) 1 = true → hi (WDL1.getD (8 * 7 + m 7) 0) 3 = true)
    (I4 : hi (WDL1.getD (8 * 0 + m 0) 0) 7 = true → hi (WDL1.getD (8 * 2 + m 2) 0) 9 = true)
    (I5 : hi (WDL1.getD (8 * 2 + m 2) 0) 9 = true → hi (WDL1.getD (8 * 1 + m 1) 0) 14 = true)
    (I6 : hi (WDL1.getD (8 * 4 + m 4) 0) 9 = true → hi (WDL1.getD (8 * 3 + m 3) 0) 14 = true)
    (I7 : hi (WDL1.getD (8 * 11 + m 11) 0) 9 = true → hi (WDL1.getD (8 * 10 + m 10) 0) 14 = true)
    (I8 : hi (WDL1.getD (8 * 13 + m 13) 0) 9 = true → hi (WDL1.getD (8 * 12 + m 12) 0) 14 = true)
    : False := by
  have h1 := sFull C 4294967295 0 4 (by decide +kernel)
  have h2 := sW0 C 209 0 (by decide +kernel)
  have h3 := sD C 4281336015 h2 h1 (by decide +kernel)
  have h4 := sFull C 4294967295 0 5 (by decide +kernel)
  have h5 := sD C 4281336015 h2 h4 (by decide +kernel)
  have h6 := sFull C 4294967295 1 18 (by decide +kernel)
  have h7 := sW0 C 221 1 (by decide +kernel)
  have h8 := sD C 2150662095 h7 h6 (by decide +kernel)
  have h9 := sFull C 4294967295 3 18 (by decide +kernel)
  have h10 := sW0 C 255 3 (by decide +kernel)
  have h11 := sD C 2163244815 h10 h9 (by decide +kernel)
  have h12 := sFlip C 13631280 h3 (by decide +kernel)
  have h13 := sW0 C 243 4 (by decide +kernel)
  have h14 := sD C 12583680 h13 h12 (by decide +kernel)
  have h15 := sFlip C 13631280 h5 (by decide +kernel)
  have h16 := sW0 C 221 5 (by decide +kernel)
  have h17 := sD C 786480 h16 h15 (by decide +kernel)
  have h18 := sFull C 4294967295 5 17 (by decide +kernel)
  have h19 := sD C 4278976755 h16 h18 (by decide +kernel)
  have h20 := sFull C 4294967295 6 17 (by decide +kernel)
  have h21 := sW0 C 243 6 (by decide +kernel)
  have h22 := sD C 4282122435 h21 h20 (by decide +kernel)
  have h23 := sFull C 4294967295 7 11 (by decide +kernel)
  have h24 := sW0 C 209 7 (by decide +kernel)
  have h25 := sD C 13631280 h24 h23 (by decide +kernel)
  have h26 := sFull C 4294967295 7 13 (by decide +kernel)
  have h27 := sD C 13631280 h24 h26 (by decide +kernel)
  have h28 := sFull C 4294967295 7 14 (by decide +kernel)
  have h29 := sD C 13631280 h24 h28 (by decide +kernel)
  have h30 := sFull C 4294967295 7 15 (by decide +kernel)
  have h31 := sD C 13631280 h24 h30 (by decide +kernel)
  have h32 := sFull C 4294967295 8 17 (by decide +kernel)
  have h33 := sW0 C 221 8 (by decide +kernel)
  have h34 := sD C 2144305200 h33 h32 (by decide +kernel)
  have h35 := sFull C 4294967295 10 17 (by decide +kernel)
  have h36 := sW0 C 255 10 (by decide +kernel)
  have h37 := sD C 2131722480 h36 h35 (by decide +kernel)
  have h38 := sFlip C 4281336015 h25 (by decide +kernel)
  have h39 := sW0 C 243 11 (by decide +kernel)
  have h40 := sD C 50331840 h39 h38 (by decide +kernel)
  have h41 := sFull C 4294967295 12 17 (by decide +kernel)
  have h42 := sW0 C 221 12 (by decide +kernel)
  have h43 := sD C 2134868160 h42 h41 (by decide +kernel)
  have h44 := sFlip C 4281336015 h27 (by decide +kernel)
  have h45 := sW0 C 209 13 (by decide +kernel)
  have h46 := sD C 53477568 h45 h44 (by decide +kernel)
  have h47 := sFlip C 4281336015 h29 (by decide +kernel)
  have h48 := sW0 C 209 14 (by decide +kernel)
  have h49 := sD C 3145932 h48 h47 (by decide +kernel)
  have h50 := sFull C 4294967295 14 18 (by decide +kernel)
  have h51 := sD C 3407820 h48 h50 (by decide +kernel)
  have h52 := sFlip C 4281336015 h31 (by decide +kernel)
  have h53 := sW0 C 221 15 (by decide +kernel)
  have h54 := sD C 3145740 h53 h52 (by decide +kernel)
  have h55 := sFull C 4294967295 15 18 (by decide +kernel)
  have h56 := sD C 15990540 h53 h55 (by decide +kernel)
  have h57 := sFull C 4294967295 16 18 (by decide +kernel)
  have h58 := sW0 C 243 16 (by decide +kernel)
  have h59 := sD C 12844860 h58 h57 (by decide +kernel)
  have h60 := sFlip C 15990540 h19 (by decide +kernel)
  have h61 := sW0 C 221 17 (by decide +kernel)
  have h62 := sD C 9568256 h61 h60 (by decide +kernel)
  have h63 := sFlip C 12844860 h22 (by decide +kernel)
  have h64 := sD C 8519712 h61 h63 (by decide +kernel)
  have h65 := sFlip C 2150662095 h34 (by decide +kernel)
  have h66 := sD C 2148532288 h61 h65 (by decide +kernel)
  have h67 := sFlip C 2163244815 h37 (by decide +kernel)
  have h68 := sD C 2156920832 h61 h67 (by decide +kernel)
  have h69 := sFlip C 2160099135 h43 (by decide +kernel)
  have h70 := sD C 2155872288 h61 h69 (by decide +kernel)
  have h71 := sFlip C 2144305200 h8 (by decide +kernel)
  have h72 := sW0 C 221 18 (by decide +kernel)
  have h73 := sD C 4227088 h72 h71 (by decide +kernel)
  have h74 := sFlip C 2131722480 h11 (by decide +kernel)
  have h75 := sD C 32912 h72 h74 (by decide +kernel)
  have h76 := sFlip C 4291559475 h51 (by decide +kernel)
  have h77 := sD C 4194322 h72 h76 (by decide +kernel)
  have h78 := sFlip C 4278976755 h56 (by decide +kernel)
  have h79 := sD C 146 h72 h78 (by decide +kernel)
  have h80 := sFlip C 4282122435 h59 (by decide +kernel)
  have h81 := sD C 2097282 h72 h80 (by decide +kernel)
  have h82 := sFlip C 9568256 h79 (by decide +kernel)
  have h83 := sW C 217 18 h53 h82 (by decide +kernel)
  have h84 := sFlip C 2156920832 h75 (by decide +kernel)
  have h85 := sW C 223 18 h10 h84 (by decide +kernel)
  have h86 := sFlip C 32912 h68 (by decide +kernel)
  have h87 := sW C 223 17 h36 h86 (by decide +kernel)
  have h88 := sFlip C 2130048 h70 (by decide +kernel)
  have h89 := sW C 205 17 h42 h88 (by decide +kernel)
  have h90 := sFlip C 2148532288 h73 (by decide +kernel)
  have h91 := sW C 93 18 h7 h90 (by decide +kernel)
  have h92 := sFlip C 1179712 h77 (by decide +kernel)
  have h93 := sW C 145 18 h48 h92 (by decide +kernel)
  have h94 := sFlip C 146 h62 (by decide +kernel)
  have h95 := sW C 217 17 h16 h94 (by decide +kernel)
  have h96 := sFlip C 4227088 h66 (by decide +kernel)
  have h97 := sW C 93 17 h33 h96 (by decide +kernel)
  have h98 := sFlip C 8519712 h81 (by decide +kernel)
  have h99 := sW C 242 18 h58 h98 (by decide +kernel)
  have h100 := sFlip C 2097282 h64 (by decide +kernel)
  have h101 := sW C 242 17 h21 h100 (by decide +kernel)
  rcases sX C 17 192 h2 (by decide +kernel) with h102 | h102
  ·
    have h103 := sFlip C 3145740 h17 (by decide +kernel)
    have h104 := sD C 1048580 h102 h103 (by decide +kernel)
    have h105 := sJ C 80 I0 h101 h102 (by decide +kernel)
    have h106 := sD C 2097280 h105 h100 (by decide +kernel)
    have h107 := sFlip C 262160 h104 (by decide +kernel)
    have h108 := sW C 81 0 h95 h107 (by decide +kernel)
    have h109 := sD C 144 h108 h94 (by decide +kernel)
    have h110 := sFlip C 9437184 h109 (by decide +kernel)
    have h111 := sW C 153 5 h61 h110 (by decide +kernel)
    have h112 := sFlip C 8388640 h106 (by decide +kernel)
    have h113 := sW C 17 6 h111 h112 (by decide +kernel)
    have h114 := sD C 2147483648 h113 h66 (by decide +kernel)
    have h115 := sFlip C 32768 h114 (by decide +kernel)
    have h116 := sW C 13 17 h97 h115 (by decide +kernel)
    have h117 := sW0 C 221 9 (by decide +kernel)
    have h118 := sJ C 13 I1 h117 h116 (by decide +kernel)
    have h119 := sJ C 1 I2 h24 h118 (by decide +kernel)
    have h120 := sFlip C 13369392 h49 (by decide +kernel)
    have h121 := sD C 4456464 h119 h120 (by decide +kernel)
    have h122 := sFlip C 786480 h54 (by decide +kernel)
    have h123 := sD C 262160 h119 h122 (by decide +kernel)
    have h124 := sJ C 80 I3 h99 h119 (by decide +kernel)
    have h125 := sD C 8388640 h124 h98 (by decide +kernel)
    have h126 := sFlip C 1048580 h123 (by decide +kernel)
    have h127 := sW C 81 7 h83 h126 (by decide +kernel)
    have h128 := sD C 9437184 h127 h82 (by decide +kernel)
    have h129 := sFlip C 144 h128 (by decide +kernel)
    have h130 := sW C 153 15 h72 h129 (by decide +kernel)
    have h131 := sFlip C 1048644 h121 (by decide +kernel)
    have h132 := sW C 17 7 h93 h131 (by decide +kernel)
    have h133 := sD C 1048640 h132 h92 (by decide +kernel)
    have h134 := sFlip C 4194320 h133 (by decide +kernel)
    have h135 := sW C 136 14 h130 h134 (by decide +kernel)
    have h136 := sFlip C 2097280 h125 (by decide +kernel)
    have h137 := sD C 0 h135 h136 (by decide +kernel)
    exact tb0 _ h137
  ·
    have h138 := sFlip C 50331840 h14 (by decide +kernel)
    have h139 := sD C 33554560 h102 h138 (by decide +kernel)
    have h140 := sW0 C 221 2 (by decide +kernel)
    have h141 := sI C 208 I4 h102 h140 (by decide +kernel)
    have h142 := sI C 80 I5 h141 h91 (by decide +kernel)
    have h143 := sD C 1048640 h142 h90 (by decide +kernel)
    have h144 := sFlip C 8389120 h139 (by decide +kernel)
    have h145 := sW C 240 0 h13 h144 (by decide +kernel)
    have h146 := sI C 208 I6 h145 h85 (by decide +kernel)
    have h147 := sD C 9437184 h146 h84 (by decide +kernel)
    have h148 := sFlip C 144 h147 (by decide +kernel)
    have h149 := sW C 153 3 h72 h148 (by decide +kernel)
    have h150 := sFlip C 4194320 h143 (by decide +kernel)
    have h151 := sW C 136 1 h149 h150 (by decide +kernel)
    have h152 := sD C 2 h151 h81 (by decide +kernel)
    have h153 := sFlip C 131072 h152 (by decide +kernel)
    have h154 := sW C 162 18 h99 h153 (by decide +kernel)
    have h155 := sI C 128 I3 h154 h24 (by decide +kernel)
    have h156 := sFlip C 12583680 h40 (by decide +kernel)
    have h157 := sD C 8389120 h155 h156 (by decide +kernel)
    have h158 := sFlip C 12583728 h46 (by decide +kernel)
    have h159 := sD C 8389152 h155 h158 (by decide +kernel)
    have h160 := sW0 C 221 9 (by decide +kernel)
    have h161 := sI C 208 I2 h155 h160 (by decide +kernel)
    have h162 := sI C 80 I1 h161 h97 (by decide +kernel)
    have h163 := sD C 4194320 h162 h96 (by decide +kernel)
    have h164 := sFlip C 33554560 h157 (by decide +kernel)
    have h165 := sW C 240 7 h39 h164 (by decide +kernel)
    have h166 := sI C 208 I7 h165 h87 (by decide +kernel)
    have h167 := sD C 144 h166 h86 (by decide +kernel)
    have h168 := sFlip C 9437184 h167 (by decide +kernel)
    have h169 := sW C 153 10 h61 h168 (by decide +kernel)
    have h170 := sFlip C 35651712 h159 (by decide +kernel)
    have h171 := sW C 208 7 h45 h170 (by decide +kernel)
    have h172 := sI C 192 I8 h171 h89 (by decide +kernel)
    have h173 := sD C 2097280 h172 h88 (by decide +kernel)
    have h174 := sFlip C 1048640 h163 (by decide +kernel)
    have h175 := sW C 136 8 h169 h174 (by decide +kernel)
    have h176 := sFlip C 8388640 h173 (by decide +kernel)
    have h177 := sD C 0 h175 h176 (by decide +kernel)
    exact tb0 _ h177

set_option maxHeartbeats 4000000 in
theorem caseL1 {n N i : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (T : Pts (2 * n - 1) N d b)
    (hn : 10 ≤ n) (hc : i = 1)
    (hf : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → i ≤ u → v ≤ i + 2 → ¬ (s = true ∧ ((v = i + 1 ∧ k < i) ∨ (u = i + 1 ∧ i + 2 < k))) → ∃ x, Wd n s u v k (b x))
    {x y : Fin N} (hx : Wc n true i (b x)) (hy : Wc n false i (b y)) : False := by
  have mono : ∀ e e', e < 6 → e' < 6 → (κL1 n i e < κL1 n i e' ↔ e < e') := by
    intro e e' h h'
    interval_cases e <;> interval_cases e' <;> simp only [κL1] <;> omega
  have top : ∀ e < 6, κL1 n i e < n - 1 := by
    intro e h
    interval_cases e <;> simp only [κL1] <;> omega
  have lay : ∀ t, 1 ≤ t → t ≤ 16 → LEL1.getD t 0 < 6 ∧ LRL1.getD t 0 ≤ 2 ∧
      psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) t = 2 * κL1 n i (LEL1.getD t 0) + 1 + LRL1.getD t 0 := by
    intro t h1 h2
    interval_cases t
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 1 = 2 * (0) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 2 = 2 * (0) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 3 = 2 * (i) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 4 = 2 * (i) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 5 = 2 * (i + 1) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 6 = 2 * (i + 1) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 7 = 2 * (i + 2) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 8 = 2 * (i + 2) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 9 = 2 * (i + 3) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 10 = 2 * (i + 3) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 11 = 2 * (i + 3) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 12 = 2 * (i + 3) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 13 = 2 * (i + 3) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 14 = 2 * (n - 2) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 15 = 2 * (n - 2) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 16 = 2 * (n - 2) + 1 + 2
      unfold psi; split_ifs <;> omega
  obtain ⟨z0, w0⟩ := hf true (i) (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z1, w1⟩ := hf true (i) (i + 1) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z2, w2⟩ := hf true (i) (i + 1) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z3, w3⟩ := hf true (i) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z4, w4⟩ := hf true (i) (i + 2) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z5, w5'⟩ := hf true (i) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w5 := w5'.q1
  obtain ⟨z6, w6'⟩ := hf true (i + 1) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w6 := w6'.q1
  obtain ⟨z7, w7⟩ := hf false (i) (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z8, w8⟩ := hf false (i) (i + 1) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z9, w9⟩ := hf false (i) (i + 1) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z10, w10⟩ := hf false (i) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z11, w11⟩ := hf false (i) (i + 2) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z12, w12⟩ := hf false (i + 1) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z13, w13⟩ := hf false (i + 1) (i + 2) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z14, w14'⟩ := hf false (i) (i + 1) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w14 := w14'.q1
  obtain ⟨z15, w15'⟩ := hf false (i) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w15 := w15'.q1
  obtain ⟨z16, w16'⟩ := hf false (i + 1) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w16 := w16'.q1
  let pt : ℕ → Fin N := fun p => [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, x, y].getD p x
  have hw : ∀ p < 19, ∃ g < 8, ∀ t ≤ 16, b (pt p) (psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) t) = tb (WDL1.getD (8 * p + g) 0) t := by
    intro p hp
    interval_cases p
    · exact conv true (fun g e r => vs true 1 2 3 g e r) (vs_ok w0 (T.isl _) (κL1 n i) 6 1 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w0.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 1 2 5 g e r) (vs_ok w1 (T.isl _) (κL1 n i) 6 1 2 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w1.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 1 2 4 g e r) (vs_ok w2 (T.isl _) (κL1 n i) 6 1 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w2.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 1 3 5 g e r) (vs_ok w3 (T.isl _) (κL1 n i) 6 1 3 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w3.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 1 3 4 g e r) (vs_ok w4 (T.isl _) (κL1 n i) 6 1 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w4.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 1 3 g e r) (vs_ok w5 (T.isl _) (κL1 n i) 6 0 1 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w5.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 2 3 g e r) (vs_ok w6 (T.isl _) (κL1 n i) 6 0 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w6.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 2 3 g e r) (vs_ok w7 (T.isl _) (κL1 n i) 6 1 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w7.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 2 5 g e r) (vs_ok w8 (T.isl _) (κL1 n i) 6 1 2 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w8.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 2 4 g e r) (vs_ok w9 (T.isl _) (κL1 n i) 6 1 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w9.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 3 5 g e r) (vs_ok w10 (T.isl _) (κL1 n i) 6 1 3 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w10.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 3 4 g e r) (vs_ok w11 (T.isl _) (κL1 n i) 6 1 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w11.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 2 3 5 g e r) (vs_ok w12 (T.isl _) (κL1 n i) 6 2 3 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w12.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 2 3 4 g e r) (vs_ok w13 (T.isl _) (κL1 n i) 6 2 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w13.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 1 2 g e r) (vs_ok w14 (T.isl _) (κL1 n i) 6 0 1 2 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w14.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 1 3 g e r) (vs_ok w15 (T.isl _) (κL1 n i) 6 0 1 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w15.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 2 3 g e r) (vs_ok w16 (T.isl _) (κL1 n i) 6 0 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w16.1 rfl lay (by decide +kernel)
    · exact conv true (vc true 1) (vc_ok hx (T.isl _) (T.anti _) (by omega) (κL1 n i) 6 1 mono top (by omega) rfl rfl rfl) hx.1 rfl lay (by decide +kernel)
    · exact conv false (vc false 1) (vc_ok hy (T.isl _) (T.anti _) (by omega) (κL1 n i) 6 1 mono top (by omega) rfl rfl rfl) hy.1 rfl lay (by decide +kernel)
  choose! m hm using hw
  have hr : Pr (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) (2 * n - 1) 16 := by unfold Pr; omega
  have c1 : ∀ p < 19, ∀ t, 0 ≤ t → t ≤ 0 → b (pt p) t = b (pt p) (0) := by
    intro p hp
    intro t h1 h2
    rw [show t = 0 by omega]
  have c2 : ∀ p < 19, ∀ t, 2 * (i + 3) + 3 ≤ t → t ≤ 2 * (n - 2) + 1 → b (pt p) t = b (pt p) (2 * (i + 3) + 3) := by
    intro p hp
    interval_cases p
    · exact w0.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w1.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w2.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w3.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w4.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w5.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w6.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w7.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w8.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w9.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w10.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w11.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w12.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w13.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w14.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w15.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w16.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact hx.const (T.isl _) (T.anti _) (by omega) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega)
    · exact hy.const (T.isl _) (T.anti _) (by omega) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega)
  have C := mkCf T hr pt m WDL1 (inj_of hm (by decide +kernel)) c1 c2 hm
  have J0 := fun h => (hi_iff (f := b z0) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 3 (i) (hm 0 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w6.p2 w0.p2 ((hi_iff (f := b z6) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 1 (0) (hm 6 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J1 := fun h => (hi_iff (f := b z8) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (n - 2) (hm 8 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w9 w8 ((hi_iff (f := b z9) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 9 (i + 3) (hm 9 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J2 := fun h => (hi_iff (f := b z9) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 9 (i + 3) (hm 9 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w7 w9 ((hi_iff (f := b z7) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 7 (i + 2) (hm 7 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J3 := fun h => (hi_iff (f := b z7) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 3 (i) (hm 7 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w16.p2 w7.p2 ((hi_iff (f := b z16) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 1 (0) (hm 16 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J4 := fun h => (hi_iff (f := b z2) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 9 (i + 3) (hm 2 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w0 w2 ((hi_iff (f := b z0) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 7 (i + 2) (hm 0 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J5 := fun h => (hi_iff (f := b z1) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (n - 2) (hm 1 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w2 w1 ((hi_iff (f := b z2) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 9 (i + 3) (hm 2 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J6 := fun h => (hi_iff (f := b z3) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (n - 2) (hm 3 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w4 w3 ((hi_iff (f := b z4) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 9 (i + 3) (hm 4 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J7 := fun h => (hi_iff (f := b z10) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (n - 2) (hm 10 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w11 w10 ((hi_iff (f := b z11) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 9 (i + 3) (hm 11 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J8 := fun h => (hi_iff (f := b z12) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 14 (n - 2) (hm 12 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w13 w12 ((hi_iff (f := b z13) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 9 (i + 3) (hm 13 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  exact certL1 C J0 J1 J2 J3 J4 J5 J6 J7 J8
/-! ### Case L0: i = 0 -/

def WDL0 : List ℕ := [51, 55, 35, 39, 115, 119, 99, 103, 8179, 8183, 8163, 8167, 16371, 16375, 16355, 16359, 243, 247, 227, 231, 499, 503, 483, 487, 8131, 8135, 8067, 8071, 16323, 16327, 16259, 16263, 195, 199, 131, 135, 451, 455, 387, 391, 32716, 32712, 32732, 32728, 32652, 32648, 32668, 32664, 24588, 24584, 24604, 24600, 16396, 16392, 16412, 16408, 32524, 32520, 32540, 32536, 32268, 32264, 32284, 32280, 24636, 24632, 24700, 24696, 16444, 16440, 16508, 16504, 32572, 32568, 32636, 32632, 32316, 32312, 32380, 32376, 24624, 24608, 24688, 24672, 16432, 16416, 16496, 16480, 32560, 32544, 32624, 32608, 32304, 32288, 32368, 32352, 25, 17, 57, 49, 25, 17, 57, 49, 32742, 32750, 32710, 32718, 32742, 32750, 32710, 32718]

def LEL0 : List ℕ := [0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4]

def LRL0 : List ℕ := [0, 0, 1, 0, 1, 0, 1, 0, 1, 2, 2, 2, 0, 1, 2]

def κL0 (n i : ℕ) : ℕ → ℕ
  | 0 => i
  | 1 => i + 1
  | 2 => i + 2
  | 3 => i + 3
  | _ => n - 2

set_option maxHeartbeats 4000000 in
theorem certL0 {e : ℕ → ℕ → ℕ} {m : ℕ → ℕ} (C : Cf 14 14 WDL0 e m)
    (I0 : hi (WDL0.getD (8 * 5 + m 5) 0) 5 = true → hi (WDL0.getD (8 * 7 + m 7) 0) 7 = true)
    (I1 : hi (WDL0.getD (8 * 7 + m 7) 0) 7 = true → hi (WDL0.getD (8 * 6 + m 6) 0) 12 = true)
    (I2 : hi (WDL0.getD (8 * 0 + m 0) 0) 5 = true → hi (WDL0.getD (8 * 2 + m 2) 0) 7 = true)
    (I3 : hi (WDL0.getD (8 * 2 + m 2) 0) 7 = true → hi (WDL0.getD (8 * 1 + m 1) 0) 12 = true)
    (I4 : hi (WDL0.getD (8 * 4 + m 4) 0) 7 = true → hi (WDL0.getD (8 * 3 + m 3) 0) 12 = true)
    (I5 : hi (WDL0.getD (8 * 9 + m 9) 0) 7 = true → hi (WDL0.getD (8 * 8 + m 8) 0) 12 = true)
    (I6 : hi (WDL0.getD (8 * 11 + m 11) 0) 7 = true → hi (WDL0.getD (8 * 10 + m 10) 0) 12 = true)
    : False := by
  have h1 := sFull C 268435455 0 4 (by decide +kernel)
  have h2 := sW0 C 209 0 (by decide +kernel)
  have h3 := sD C 267583539 h2 h1 (by decide +kernel)
  have h4 := sFull C 268435455 0 12 (by decide +kernel)
  have h5 := sD C 267583539 h2 h4 (by decide +kernel)
  have h6 := sFull C 268435455 1 13 (by decide +kernel)
  have h7 := sW0 C 221 1 (by decide +kernel)
  have h8 := sD C 134422515 h7 h6 (by decide +kernel)
  have h9 := sFull C 268435455 3 13 (by decide +kernel)
  have h10 := sW0 C 255 3 (by decide +kernel)
  have h11 := sD C 135208899 h10 h9 (by decide +kernel)
  have h12 := sFlip C 851916 h3 (by decide +kernel)
  have h13 := sW0 C 243 4 (by decide +kernel)
  have h14 := sD C 786624 h13 h12 (by decide +kernel)
  have h15 := sFull C 268435455 5 9 (by decide +kernel)
  have h16 := sW0 C 209 5 (by decide +kernel)
  have h17 := sD C 851916 h16 h15 (by decide +kernel)
  have h18 := sFull C 268435455 5 11 (by decide +kernel)
  have h19 := sD C 851916 h16 h18 (by decide +kernel)
  have h20 := sFull C 268435455 5 13 (by decide +kernel)
  have h21 := sD C 851916 h16 h20 (by decide +kernel)
  have h22 := sFull C 268435455 6 12 (by decide +kernel)
  have h23 := sW0 C 221 6 (by decide +kernel)
  have h24 := sD C 134012940 h23 h22 (by decide +kernel)
  have h25 := sFull C 268435455 8 10 (by decide +kernel)
  have h26 := sW0 C 255 8 (by decide +kernel)
  have h27 := sD C 133226556 h26 h25 (by decide +kernel)
  have h28 := sFull C 268435455 8 12 (by decide +kernel)
  have h29 := sD C 133226556 h26 h28 (by decide +kernel)
  have h30 := sFlip C 267583539 h17 (by decide +kernel)
  have h31 := sW0 C 243 9 (by decide +kernel)
  have h32 := sD C 3145776 h31 h30 (by decide +kernel)
  have h33 := sFlip C 135208899 h27 (by decide +kernel)
  have h34 := sW0 C 221 10 (by decide +kernel)
  have h35 := sD C 196608 h34 h33 (by decide +kernel)
  have h36 := sFull C 268435455 10 12 (by decide +kernel)
  have h37 := sD C 133423152 h34 h36 (by decide +kernel)
  have h38 := sFlip C 267583539 h19 (by decide +kernel)
  have h39 := sW0 C 209 11 (by decide +kernel)
  have h40 := sD C 3342384 h39 h38 (by decide +kernel)
  have h41 := sFull C 268435455 11 13 (by decide +kernel)
  have h42 := sD C 3407664 h39 h41 (by decide +kernel)
  have h43 := sFlip C 851916 h5 (by decide +kernel)
  have h44 := sW0 C 221 12 (by decide +kernel)
  have h45 := sD C 557064 h44 h43 (by decide +kernel)
  have h46 := sFlip C 134422515 h24 (by decide +kernel)
  have h47 := sD C 134283280 h44 h46 (by decide +kernel)
  have h48 := sFlip C 135208899 h29 (by decide +kernel)
  have h49 := sD C 134807552 h44 h48 (by decide +kernel)
  have h50 := sFlip C 135012303 h37 (by decide +kernel)
  have h51 := sD C 134742024 h44 h50 (by decide +kernel)
  have h52 := sFlip C 134012940 h8 (by decide +kernel)
  have h53 := sW0 C 221 13 (by decide +kernel)
  have h54 := sD C 270340 h53 h52 (by decide +kernel)
  have h55 := sFlip C 133226556 h11 (by decide +kernel)
  have h56 := sD C 8228 h53 h55 (by decide +kernel)
  have h57 := sFlip C 267583539 h21 (by decide +kernel)
  have h58 := sD C 131106 h53 h57 (by decide +kernel)
  have h59 := sFlip C 265027791 h42 (by decide +kernel)
  have h60 := sD C 262342 h53 h59 (by decide +kernel)
  have h61 := sFlip C 557064 h58 (by decide +kernel)
  have h62 := sW C 208 13 h16 h61 (by decide +kernel)
  have h63 := sFlip C 786624 h32 (by decide +kernel)
  have h64 := sD C 786560 h62 h63 (by decide +kernel)
  have h65 := sFlip C 786636 h40 (by decide +kernel)
  have h66 := sD C 786572 h62 h65 (by decide +kernel)
  have h67 := sW0 C 221 7 (by decide +kernel)
  have h68 := sI C 208 I0 h62 h67 (by decide +kernel)
  have h69 := sI C 208 I1 h68 h23 (by decide +kernel)
  have h70 := sFlip C 270340 h47 (by decide +kernel)
  have h71 := sD C 262148 h69 h70 (by decide +kernel)
  have h72 := sFlip C 65552 h71 (by decide +kernel)
  have h73 := sW C 204 6 h44 h72 (by decide +kernel)
  have h74 := sD C 32776 h73 h45 (by decide +kernel)
  have h75 := sD C 134283264 h73 h49 (by decide +kernel)
  have h76 := sD C 134217736 h73 h51 (by decide +kernel)
  have h77 := sFlip C 131074 h74 (by decide +kernel)
  have h78 := sW C 192 12 h2 h77 (by decide +kernel)
  have h79 := sFlip C 3145776 h14 (by decide +kernel)
  have h80 := sD C 2097184 h78 h79 (by decide +kernel)
  have h81 := sW0 C 221 2 (by decide +kernel)
  have h82 := sI C 208 I2 h78 h81 (by decide +kernel)
  have h83 := sI C 208 I3 h82 h7 (by decide +kernel)
  have h84 := sFlip C 134283280 h54 (by decide +kernel)
  have h85 := sD C 65552 h83 h84 (by decide +kernel)
  have h86 := sFlip C 524416 h80 (by decide +kernel)
  have h87 := sW C 240 0 h13 h86 (by decide +kernel)
  have h88 := sI C 240 I4 h87 h10 (by decide +kernel)
  have h89 := sFlip C 134807552 h56 (by decide +kernel)
  have h90 := sD C 589824 h88 h89 (by decide +kernel)
  have h91 := sFlip C 36 h90 (by decide +kernel)
  have h92 := sW C 153 3 h53 h91 (by decide +kernel)
  have h93 := sFlip C 262148 h85 (by decide +kernel)
  have h94 := sW C 136 1 h92 h93 (by decide +kernel)
  have h95 := sD C 2 h94 h58 (by decide +kernel)
  have h96 := sFlip C 32768 h95 (by decide +kernel)
  have h97 := sW C 128 13 h62 h96 (by decide +kernel)
  have h98 := sFlip C 2293808 h66 (by decide +kernel)
  have h99 := sT C 2228272 h96 h60 h98 (by decide +kernel)
  have h100 := sD C 524416 h97 h64 (by decide +kernel)
  have h101 := sFlip C 786568 h99 (by decide +kernel)
  have h102 := sD C 524424 h97 h101 (by decide +kernel)
  have h103 := sFlip C 2097184 h100 (by decide +kernel)
  have h104 := sW C 240 5 h31 h103 (by decide +kernel)
  have h105 := sI C 240 I5 h104 h26 (by decide +kernel)
  have h106 := sFlip C 8196 h75 (by decide +kernel)
  have h107 := sD C 4 h105 h106 (by decide +kernel)
  have h108 := sT C 65536 h107 h76 h35 (by decide +kernel)
  have h109 := sT C 134217728 h108 h107 h76 (by decide +kernel)
  have h110 := sFlip C 8192 h109 (by decide +kernel)
  have h111 := sW C 13 12 h34 h110 (by decide +kernel)
  have h112 := sJ C 1 I6 h39 h111 (by decide +kernel)
  have h113 := sFlip C 2228256 h102 (by decide +kernel)
  have h114 := sD C 0 h112 h113 (by decide +kernel)
  exact tb0 _ h114

set_option maxHeartbeats 4000000 in
theorem caseL0 {n N i : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (T : Pts (2 * n - 1) N d b)
    (hn : 10 ≤ n) (hc : i = 0)
    (hf : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → i ≤ u → v ≤ i + 2 → ¬ (s = true ∧ ((v = i + 1 ∧ k < i) ∨ (u = i + 1 ∧ i + 2 < k))) → ∃ x, Wd n s u v k (b x))
    {x y : Fin N} (hx : Wc n true i (b x)) (hy : Wc n false i (b y)) : False := by
  have mono : ∀ e e', e < 5 → e' < 5 → (κL0 n i e < κL0 n i e' ↔ e < e') := by
    intro e e' h h'
    interval_cases e <;> interval_cases e' <;> simp only [κL0] <;> omega
  have top : ∀ e < 5, κL0 n i e < n - 1 := by
    intro e h
    interval_cases e <;> simp only [κL0] <;> omega
  have lay : ∀ t, 1 ≤ t → t ≤ 14 → LEL0.getD t 0 < 5 ∧ LRL0.getD t 0 ≤ 2 ∧
      psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) t = 2 * κL0 n i (LEL0.getD t 0) + 1 + LRL0.getD t 0 := by
    intro t h1 h2
    interval_cases t
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 1 = 2 * (i) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 2 = 2 * (i) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 3 = 2 * (i + 1) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 4 = 2 * (i + 1) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 5 = 2 * (i + 2) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 6 = 2 * (i + 2) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 7 = 2 * (i + 3) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 8 = 2 * (i + 3) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 9 = 2 * (i + 3) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 10 = 2 * (i + 3) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 11 = 2 * (i + 3) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 12 = 2 * (n - 2) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 13 = 2 * (n - 2) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) 14 = 2 * (n - 2) + 1 + 2
      unfold psi; split_ifs <;> omega
  obtain ⟨z0, w0⟩ := hf true (i) (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z1, w1⟩ := hf true (i) (i + 1) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z2, w2⟩ := hf true (i) (i + 1) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z3, w3⟩ := hf true (i) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z4, w4⟩ := hf true (i) (i + 2) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z5, w5⟩ := hf false (i) (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z6, w6⟩ := hf false (i) (i + 1) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z7, w7⟩ := hf false (i) (i + 1) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z8, w8⟩ := hf false (i) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z9, w9⟩ := hf false (i) (i + 2) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z10, w10⟩ := hf false (i + 1) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z11, w11⟩ := hf false (i + 1) (i + 2) (i + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  let pt : ℕ → Fin N := fun p => [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, x, y].getD p x
  have hw : ∀ p < 14, ∃ g < 8, ∀ t ≤ 14, b (pt p) (psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) t) = tb (WDL0.getD (8 * p + g) 0) t := by
    intro p hp
    interval_cases p
    · exact conv true (fun g e r => vs true 0 1 2 g e r) (vs_ok w0 (T.isl _) (κL0 n i) 5 0 1 2 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w0.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 1 4 g e r) (vs_ok w1 (T.isl _) (κL0 n i) 5 0 1 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w1.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 1 3 g e r) (vs_ok w2 (T.isl _) (κL0 n i) 5 0 1 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w2.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 2 4 g e r) (vs_ok w3 (T.isl _) (κL0 n i) 5 0 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w3.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 2 3 g e r) (vs_ok w4 (T.isl _) (κL0 n i) 5 0 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w4.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 1 2 g e r) (vs_ok w5 (T.isl _) (κL0 n i) 5 0 1 2 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w5.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 1 4 g e r) (vs_ok w6 (T.isl _) (κL0 n i) 5 0 1 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w6.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 1 3 g e r) (vs_ok w7 (T.isl _) (κL0 n i) 5 0 1 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w7.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 2 4 g e r) (vs_ok w8 (T.isl _) (κL0 n i) 5 0 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w8.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 2 3 g e r) (vs_ok w9 (T.isl _) (κL0 n i) 5 0 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w9.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 2 4 g e r) (vs_ok w10 (T.isl _) (κL0 n i) 5 1 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w10.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 2 3 g e r) (vs_ok w11 (T.isl _) (κL0 n i) 5 1 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w11.1 rfl lay (by decide +kernel)
    · exact conv true (vc true 0) (vc_ok hx (T.isl _) (T.anti _) (by omega) (κL0 n i) 5 0 mono top (by omega) rfl rfl rfl) hx.1 rfl lay (by decide +kernel)
    · exact conv false (vc false 0) (vc_ok hy (T.isl _) (T.anti _) (by omega) (κL0 n i) 5 0 mono top (by omega) rfl rfl rfl) hy.1 rfl lay (by decide +kernel)
  choose! m hm using hw
  have hr : Pr (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1) (2 * n - 1) 14 := by unfold Pr; omega
  have c1 : ∀ p < 14, ∀ t, 0 ≤ t → t ≤ 0 → b (pt p) t = b (pt p) (0) := by
    intro p hp
    intro t h1 h2
    rw [show t = 0 by omega]
  have c2 : ∀ p < 14, ∀ t, 2 * (i + 3) + 3 ≤ t → t ≤ 2 * (n - 2) + 1 → b (pt p) t = b (pt p) (2 * (i + 3) + 3) := by
    intro p hp
    interval_cases p
    · exact w0.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w1.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w2.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w3.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w4.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w5.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w6.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w7.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w8.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w9.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w10.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact w11.const (T.isl _) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega) (by omega)
    · exact hx.const (T.isl _) (T.anti _) (by omega) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega)
    · exact hy.const (T.isl _) (T.anti _) (by omega) (A := i + 3) (B := n - 2) (by omega) (by omega) (by omega)
  have C := mkCf T hr pt m WDL0 (inj_of hm (by decide +kernel)) c1 c2 hm
  have J0 := fun h => (hi_iff (f := b z7) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 7 (i + 3) (hm 7 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w5 w7 ((hi_iff (f := b z5) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 5 (i + 2) (hm 5 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J1 := fun h => (hi_iff (f := b z6) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 12 (n - 2) (hm 6 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w7 w6 ((hi_iff (f := b z7) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 7 (i + 3) (hm 7 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J2 := fun h => (hi_iff (f := b z2) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 7 (i + 3) (hm 2 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w0 w2 ((hi_iff (f := b z0) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 5 (i + 2) (hm 0 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J3 := fun h => (hi_iff (f := b z1) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 12 (n - 2) (hm 1 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w2 w1 ((hi_iff (f := b z2) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 7 (i + 3) (hm 2 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J4 := fun h => (hi_iff (f := b z3) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 12 (n - 2) (hm 3 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w4 w3 ((hi_iff (f := b z4) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 7 (i + 3) (hm 4 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J5 := fun h => (hi_iff (f := b z8) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 12 (n - 2) (hm 8 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w9 w8 ((hi_iff (f := b z9) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 7 (i + 3) (hm 9 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J6 := fun h => (hi_iff (f := b z10) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 12 (n - 2) (hm 10 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w11 w10 ((hi_iff (f := b z11) (ψ := psi (0) (0) (0) (3) (2 * (i + 3) + 3) (2 * (n - 2) + 1)) 7 (i + 3) (hm 11 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  exact certL0 C J0 J1 J2 J3 J4 J5 J6
/-! ### Case U1: i + 5 = n -/

def WDU1 : List ℕ := [6655, 7167, 4607, 5119, 14847, 15359, 12799, 13311, 31231, 31743, 29183, 29695, 63999, 64511, 61951, 62463, 25087, 25599, 16895, 17407, 57855, 58367, 49663, 50175, 7683, 7687, 7171, 7175, 15875, 15879, 15363, 15367, 6147, 6151, 4099, 4103, 14339, 14343, 12291, 12295, 7807, 7935, 7295, 7423, 15999, 16127, 15487, 15615, 6271, 6399, 4223, 4351, 14463, 14591, 12415, 12543, 124416, 123904, 126464, 125952, 116224, 115712, 118272, 117760, 99840, 99328, 101888, 101376, 67072, 66560, 69120, 68608, 105984, 105472, 114176, 113664, 73216, 72704, 81408, 80896, 104448, 102400, 112640, 110592, 71680, 69632, 79872, 77824, 129532, 129528, 130044, 130040, 127484, 127480, 127996, 127992, 123388, 123384, 123900, 123896, 115196, 115192, 115708, 115704, 124924, 124920, 126972, 126968, 116732, 116728, 118780, 118776, 129408, 129280, 129920, 129792, 127360, 127232, 127872, 127744, 123264, 123136, 123776, 123648, 115072, 114944, 115584, 115456, 124800, 124672, 126848, 126720, 116608, 116480, 118656, 118528, 3073, 2049, 7169, 6145, 3073, 2049, 7169, 6145, 127998, 129022, 123902, 124926, 127998, 129022, 123902, 124926]

def LEU1 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 5]

def LRU1 : List ℕ := [0, 0, 1, 2, 2, 2, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 2]

def κU1 (n i : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => i - 1
  | 2 => i
  | 3 => i + 1
  | 4 => i + 2
  | _ => n - 2

set_option maxHeartbeats 4000000 in
theorem certU1 {e : ℕ → ℕ → ℕ} {m : ℕ → ℕ} (C : Cf 16 19 WDU1 e m)
    (I0 : hi (WDU1.getD (8 * 6 + m 6) 0) 6 = true → hi (WDU1.getD (8 * 0 + m 0) 0) 8 = true)
    (I1 : hi (WDU1.getD (8 * 4 + m 4) 0) 1 = true → hi (WDU1.getD (8 * 6 + m 6) 0) 6 = true)
    (I2 : hi (WDU1.getD (8 * 3 + m 3) 0) 1 = true → hi (WDU1.getD (8 * 5 + m 5) 0) 6 = true)
    (I3 : hi (WDU1.getD (8 * 7 + m 7) 0) 12 = true → hi (WDU1.getD (8 * 8 + m 8) 0) 14 = true)
    (I4 : hi (WDU1.getD (8 * 16 + m 16) 0) 6 = true → hi (WDU1.getD (8 * 7 + m 7) 0) 8 = true)
    (I5 : hi (WDU1.getD (8 * 13 + m 13) 0) 1 = true → hi (WDU1.getD (8 * 16 + m 16) 0) 6 = true)
    (I6 : hi (WDU1.getD (8 * 12 + m 12) 0) 1 = true → hi (WDU1.getD (8 * 15 + m 15) 0) 6 = true)
    (I7 : hi (WDU1.getD (8 * 11 + m 11) 0) 1 = true → hi (WDU1.getD (8 * 14 + m 14) 0) 6 = true)
    (I8 : hi (WDU1.getD (8 * 0 + m 0) 0) 12 = true → hi (WDU1.getD (8 * 1 + m 1) 0) 14 = true)
    : False := by
  have h1 := sFull C 4294967295 0 2 (by decide +kernel)
  have h2 := sW0 C 209 0 (by decide +kernel)
  have h3 := sD C 3858766335 h2 h1 (by decide +kernel)
  have h4 := sFull C 4294967295 0 5 (by decide +kernel)
  have h5 := sD C 3858766335 h2 h4 (by decide +kernel)
  have h6 := sFull C 4294967295 1 18 (by decide +kernel)
  have h7 := sW0 C 221 1 (by decide +kernel)
  have h8 := sD C 2248178175 h7 h6 (by decide +kernel)
  have h9 := sFlip C 436200960 h3 (by decide +kernel)
  have h10 := sW0 C 243 2 (by decide +kernel)
  have h11 := sD C 402677760 h10 h9 (by decide +kernel)
  have h12 := sFull C 4294967295 2 18 (by decide +kernel)
  have h13 := sD C 2650825215 h10 h12 (by decide +kernel)
  have h14 := sFull C 4294967295 3 17 (by decide +kernel)
  have h15 := sW0 C 255 3 (by decide +kernel)
  have h16 := sD C 3791396355 h15 h14 (by decide +kernel)
  have h17 := sFull C 4294967295 4 17 (by decide +kernel)
  have h18 := sW0 C 243 4 (by decide +kernel)
  have h19 := sD C 3892058115 h18 h17 (by decide +kernel)
  have h20 := sFlip C 436200960 h5 (by decide +kernel)
  have h21 := sW0 C 221 5 (by decide +kernel)
  have h22 := sD C 25167360 h21 h20 (by decide +kernel)
  have h23 := sFull C 4294967295 7 9 (by decide +kernel)
  have h24 := sW0 C 209 7 (by decide +kernel)
  have h25 := sD C 436200960 h24 h23 (by decide +kernel)
  have h26 := sFull C 4294967295 7 10 (by decide +kernel)
  have h27 := sD C 436200960 h24 h26 (by decide +kernel)
  have h28 := sFull C 4294967295 7 14 (by decide +kernel)
  have h29 := sD C 436200960 h24 h28 (by decide +kernel)
  have h30 := sFull C 4294967295 7 15 (by decide +kernel)
  have h31 := sD C 436200960 h24 h30 (by decide +kernel)
  have h32 := sFull C 4294967295 8 17 (by decide +kernel)
  have h33 := sW0 C 221 8 (by decide +kernel)
  have h34 := sD C 2046789120 h33 h32 (by decide +kernel)
  have h35 := sFlip C 3858766335 h25 (by decide +kernel)
  have h36 := sW0 C 243 9 (by decide +kernel)
  have h37 := sD C 1610618880 h36 h35 (by decide +kernel)
  have h38 := sFull C 4294967295 9 17 (by decide +kernel)
  have h39 := sD C 1644142080 h36 h38 (by decide +kernel)
  have h40 := sFlip C 3858766335 h27 (by decide +kernel)
  have h41 := sW0 C 209 10 (by decide +kernel)
  have h42 := sD C 1711282176 h41 h40 (by decide +kernel)
  have h43 := sFull C 4294967295 10 17 (by decide +kernel)
  have h44 := sD C 1744803840 h41 h43 (by decide +kernel)
  have h45 := sFull C 4294967295 11 18 (by decide +kernel)
  have h46 := sW0 C 243 11 (by decide +kernel)
  have h47 := sD C 100923900 h46 h45 (by decide +kernel)
  have h48 := sFull C 4294967295 12 13 (by decide +kernel)
  have h49 := sW0 C 255 12 (by decide +kernel)
  have h50 := sD C 503570940 h49 h48 (by decide +kernel)
  have h51 := sFull C 4294967295 12 18 (by decide +kernel)
  have h52 := sD C 503570940 h49 h51 (by decide +kernel)
  have h53 := sFlip C 3791396355 h50 (by decide +kernel)
  have h54 := sW0 C 243 13 (by decide +kernel)
  have h55 := sD C 1536 h54 h53 (by decide +kernel)
  have h56 := sFull C 4294967295 13 18 (by decide +kernel)
  have h57 := sD C 402909180 h54 h56 (by decide +kernel)
  have h58 := sFlip C 3858766335 h29 (by decide +kernel)
  have h59 := sW0 C 209 14 (by decide +kernel)
  have h60 := sD C 100669824 h59 h58 (by decide +kernel)
  have h61 := sFlip C 3858766335 h31 (by decide +kernel)
  have h62 := sW0 C 221 15 (by decide +kernel)
  have h63 := sD C 100663680 h62 h61 (by decide +kernel)
  have h64 := sFlip C 503570940 h16 (by decide +kernel)
  have h65 := sW0 C 221 17 (by decide +kernel)
  have h66 := sD C 302120960 h65 h64 (by decide +kernel)
  have h67 := sFlip C 402909180 h19 (by decide +kernel)
  have h68 := sD C 268567552 h65 h67 (by decide +kernel)
  have h69 := sFlip C 2248178175 h34 (by decide +kernel)
  have h70 := sD C 2181040128 h65 h69 (by decide +kernel)
  have h71 := sFlip C 2650825215 h39 (by decide +kernel)
  have h72 := sD C 2449473536 h65 h71 (by decide +kernel)
  have h73 := sFlip C 2550163455 h44 (by decide +kernel)
  have h74 := sD C 2415920128 h65 h73 (by decide +kernel)
  have h75 := sFlip C 2046789120 h8 (by decide +kernel)
  have h76 := sW0 C 221 18 (by decide +kernel)
  have h77 := sD C 134251008 h76 h75 (by decide +kernel)
  have h78 := sFlip C 1644142080 h13 (by decide +kernel)
  have h79 := sD C 37376 h76 h78 (by decide +kernel)
  have h80 := sFlip C 4194043395 h47 (by decide +kernel)
  have h81 := sD C 134218242 h76 h80 (by decide +kernel)
  have h82 := sFlip C 3791396355 h52 (by decide +kernel)
  have h83 := sD C 4610 h76 h82 (by decide +kernel)
  have h84 := sFlip C 3892058115 h57 (by decide +kernel)
  have h85 := sD C 67112962 h76 h84 (by decide +kernel)
  have h86 := sFlip C 33687552 h81 (by decide +kernel)
  have h87 := sW C 179 18 h46 h86 (by decide +kernel)
  have h88 := sFlip C 302120960 h83 (by decide +kernel)
  have h89 := sW C 251 18 h49 h88 (by decide +kernel)
  have h90 := sFlip C 2181040128 h77 (by decide +kernel)
  have h91 := sW C 93 18 h7 h90 (by decide +kernel)
  have h92 := sFlip C 67145728 h74 (by decide +kernel)
  have h93 := sW C 193 17 h41 h92 (by decide +kernel)
  have h94 := sFlip C 2449473536 h79 (by decide +kernel)
  have h95 := sW C 211 18 h10 h94 (by decide +kernel)
  have h96 := sFlip C 67112962 h68 (by decide +kernel)
  have h97 := sW C 242 17 h18 h96 (by decide +kernel)
  have h98 := sFlip C 4610 h66 (by decide +kernel)
  have h99 := sW C 251 17 h15 h98 (by decide +kernel)
  have h100 := sFlip C 37376 h72 (by decide +kernel)
  have h101 := sW C 211 17 h36 h100 (by decide +kernel)
  have h102 := sFlip C 268567552 h85 (by decide +kernel)
  have h103 := sW C 242 18 h54 h102 (by decide +kernel)
  have h104 := sFlip C 134251008 h70 (by decide +kernel)
  have h105 := sW C 93 17 h33 h104 (by decide +kernel)
  rcases sX C 17 192 h2 (by decide +kernel) with h106 | h106
  ·
    have h107 := sFlip C 100663680 h22 (by decide +kernel)
    have h108 := sD C 33554560 h106 h107 (by decide +kernel)
    have h109 := sW0 C 243 6 (by decide +kernel)
    have h110 := sJ C 81 I0 h109 h106 (by decide +kernel)
    have h111 := sJ C 80 I1 h97 h110 (by decide +kernel)
    have h112 := sD C 67112960 h111 h96 (by decide +kernel)
    have h113 := sFlip C 8389120 h108 (by decide +kernel)
    have h114 := sW C 85 0 h21 h113 (by decide +kernel)
    have h115 := sJ C 81 I2 h99 h114 (by decide +kernel)
    have h116 := sD C 4608 h115 h98 (by decide +kernel)
    have h117 := sFlip C 301989888 h116 (by decide +kernel)
    have h118 := sW C 153 3 h65 h117 (by decide +kernel)
    have h119 := sFlip C 268436480 h112 (by decide +kernel)
    have h120 := sW C 17 4 h118 h119 (by decide +kernel)
    have h121 := sD C 2147483648 h120 h70 (by decide +kernel)
    have h122 := sFlip C 32768 h121 (by decide +kernel)
    have h123 := sW C 13 17 h105 h122 (by decide +kernel)
    have h124 := sJ C 1 I3 h24 h123 (by decide +kernel)
    have h125 := sFlip C 427820544 h60 (by decide +kernel)
    have h126 := sD C 142606848 h124 h125 (by decide +kernel)
    have h127 := sFlip C 25167360 h63 (by decide +kernel)
    have h128 := sD C 8389120 h124 h127 (by decide +kernel)
    have h129 := sW0 C 243 16 (by decide +kernel)
    have h130 := sJ C 81 I4 h129 h124 (by decide +kernel)
    have h131 := sJ C 80 I5 h103 h130 (by decide +kernel)
    have h132 := sD C 268436480 h131 h102 (by decide +kernel)
    have h133 := sFlip C 33554560 h128 (by decide +kernel)
    have h134 := sW C 85 7 h62 h133 (by decide +kernel)
    have h135 := sJ C 81 I6 h89 h134 (by decide +kernel)
    have h136 := sD C 301989888 h135 h88 (by decide +kernel)
    have h137 := sFlip C 33556608 h126 (by decide +kernel)
    have h138 := sW C 81 7 h59 h137 (by decide +kernel)
    have h139 := sJ C 17 I7 h87 h138 (by decide +kernel)
    have h140 := sD C 33556480 h139 h86 (by decide +kernel)
    have h141 := sFlip C 134218240 h140 (by decide +kernel)
    have h142 := sW C 204 11 h76 h141 (by decide +kernel)
    have h143 := sFlip C 4608 h136 (by decide +kernel)
    have h144 := sD C 512 h142 h143 (by decide +kernel)
    have h145 := sFlip C 67112960 h132 (by decide +kernel)
    have h146 := sD C 67108864 h142 h145 (by decide +kernel)
    have h147 := sFlip C 100663296 h55 (by decide +kernel)
    have h148 := sFlip C 1024 h146 (by decide +kernel)
    have h149 := sT C 0 h148 h144 h147 (by decide +kernel)
    exact tb0 _ h149
  ·
    have h150 := sFlip C 1610618880 h11 (by decide +kernel)
    have h151 := sD C 1073745920 h106 h150 (by decide +kernel)
    have h152 := sI C 80 I8 h106 h91 (by decide +kernel)
    have h153 := sD C 33556480 h152 h90 (by decide +kernel)
    have h154 := sFlip C 268451840 h151 (by decide +kernel)
    have h155 := sW C 208 0 h95 h154 (by decide +kernel)
    have h156 := sD C 301989888 h155 h94 (by decide +kernel)
    have h157 := sFlip C 4608 h156 (by decide +kernel)
    have h158 := sW C 153 2 h76 h157 (by decide +kernel)
    have h159 := sFlip C 134218240 h153 (by decide +kernel)
    have h160 := sW C 136 1 h158 h159 (by decide +kernel)
    have h161 := sD C 2 h160 h85 (by decide +kernel)
    have h162 := sFlip C 131072 h161 (by decide +kernel)
    have h163 := sW C 162 18 h103 h162 (by decide +kernel)
    have h164 := sW0 C 243 16 (by decide +kernel)
    have h165 := sI C 162 I5 h163 h164 (by decide +kernel)
    have h166 := sI C 128 I4 h165 h24 (by decide +kernel)
    have h167 := sFlip C 402677760 h37 (by decide +kernel)
    have h168 := sD C 268451840 h166 h167 (by decide +kernel)
    have h169 := sFlip C 402679296 h42 (by decide +kernel)
    have h170 := sD C 268452864 h166 h169 (by decide +kernel)
    have h171 := sI C 80 I3 h166 h105 (by decide +kernel)
    have h172 := sD C 134218240 h171 h104 (by decide +kernel)
    have h173 := sFlip C 1140854784 h170 (by decide +kernel)
    have h174 := sW C 192 7 h93 h173 (by decide +kernel)
    have h175 := sD C 67112960 h174 h92 (by decide +kernel)
    have h176 := sFlip C 1073745920 h168 (by decide +kernel)
    have h177 := sW C 208 7 h101 h176 (by decide +kernel)
    have h178 := sD C 4608 h177 h100 (by decide +kernel)
    have h179 := sFlip C 301989888 h178 (by decide +kernel)
    have h180 := sW C 153 9 h65 h179 (by decide +kernel)
    have h181 := sFlip C 33556480 h172 (by decide +kernel)
    have h182 := sW C 136 8 h180 h181 (by decide +kernel)
    have h183 := sFlip C 268436480 h175 (by decide +kernel)
    have h184 := sD C 0 h182 h183 (by decide +kernel)
    exact tb0 _ h184

set_option maxHeartbeats 4000000 in
theorem caseU1 {n N i : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (T : Pts (2 * n - 1) N d b)
    (hn : 10 ≤ n) (hc : i + 5 = n)
    (hf : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → i ≤ u → v ≤ i + 2 → ¬ (s = true ∧ ((v = i + 1 ∧ k < i) ∨ (u = i + 1 ∧ i + 2 < k))) → ∃ x, Wd n s u v k (b x))
    {x y : Fin N} (hx : Wc n true i (b x)) (hy : Wc n false i (b y)) : False := by
  have mono : ∀ e e', e < 6 → e' < 6 → (κU1 n i e < κU1 n i e' ↔ e < e') := by
    intro e e' h h'
    interval_cases e <;> interval_cases e' <;> simp only [κU1] <;> omega
  have top : ∀ e < 6, κU1 n i e < n - 1 := by
    intro e h
    interval_cases e <;> simp only [κU1] <;> omega
  have lay : ∀ t, 1 ≤ t → t ≤ 16 → LEU1.getD t 0 < 6 ∧ LRU1.getD t 0 ≤ 2 ∧
      psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) t = 2 * κU1 n i (LEU1.getD t 0) + 1 + LRU1.getD t 0 := by
    intro t h1 h2
    interval_cases t
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 1 = 2 * (0) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 2 = 2 * (0) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 3 = 2 * (0) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 4 = 2 * (0) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 5 = 2 * (0) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 6 = 2 * (i - 1) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 7 = 2 * (i - 1) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 8 = 2 * (i) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 9 = 2 * (i) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 10 = 2 * (i + 1) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 11 = 2 * (i + 1) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 12 = 2 * (i + 2) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 13 = 2 * (i + 2) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 14 = 2 * (n - 2) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 15 = 2 * (n - 2) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 16 = 2 * (n - 2) + 1 + 2
      unfold psi; split_ifs <;> omega
  obtain ⟨z0, w0⟩ := hf true (i) (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z1, w1⟩ := hf true (i) (i + 1) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z2, w2⟩ := hf true (i) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z3, w3'⟩ := hf true (i) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w3 := w3'.q1
  obtain ⟨z4, w4'⟩ := hf true (i + 1) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w4 := w4'.q1
  obtain ⟨z5, w5'⟩ := hf true (i) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w5 := w5'.q1
  obtain ⟨z6, w6'⟩ := hf true (i + 1) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w6 := w6'.q1
  obtain ⟨z7, w7⟩ := hf false (i) (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z8, w8⟩ := hf false (i) (i + 1) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z9, w9⟩ := hf false (i) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z10, w10⟩ := hf false (i + 1) (i + 2) (n - 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z11, w11'⟩ := hf false (i) (i + 1) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w11 := w11'.q1
  obtain ⟨z12, w12'⟩ := hf false (i) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w12 := w12'.q1
  obtain ⟨z13, w13'⟩ := hf false (i + 1) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w13 := w13'.q1
  obtain ⟨z14, w14'⟩ := hf false (i) (i + 1) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w14 := w14'.q1
  obtain ⟨z15, w15'⟩ := hf false (i) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w15 := w15'.q1
  obtain ⟨z16, w16'⟩ := hf false (i + 1) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w16 := w16'.q1
  let pt : ℕ → Fin N := fun p => [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, z16, x, y].getD p x
  have hw : ∀ p < 19, ∃ g < 8, ∀ t ≤ 16, b (pt p) (psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) t) = tb (WDU1.getD (8 * p + g) 0) t := by
    intro p hp
    interval_cases p
    · exact conv true (fun g e r => vs true 2 3 4 g e r) (vs_ok w0 (T.isl _) (κU1 n i) 6 2 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w0.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 2 3 5 g e r) (vs_ok w1 (T.isl _) (κU1 n i) 6 2 3 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w1.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 2 4 5 g e r) (vs_ok w2 (T.isl _) (κU1 n i) 6 2 4 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w2.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 2 4 g e r) (vs_ok w3 (T.isl _) (κU1 n i) 6 0 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w3.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 3 4 g e r) (vs_ok w4 (T.isl _) (κU1 n i) 6 0 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w4.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 1 2 4 g e r) (vs_ok w5 (T.isl _) (κU1 n i) 6 1 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w5.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 1 3 4 g e r) (vs_ok w6 (T.isl _) (κU1 n i) 6 1 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w6.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 2 3 4 g e r) (vs_ok w7 (T.isl _) (κU1 n i) 6 2 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w7.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 2 3 5 g e r) (vs_ok w8 (T.isl _) (κU1 n i) 6 2 3 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w8.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 2 4 5 g e r) (vs_ok w9 (T.isl _) (κU1 n i) 6 2 4 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w9.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 3 4 5 g e r) (vs_ok w10 (T.isl _) (κU1 n i) 6 3 4 5 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w10.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 2 3 g e r) (vs_ok w11 (T.isl _) (κU1 n i) 6 0 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w11.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 2 4 g e r) (vs_ok w12 (T.isl _) (κU1 n i) 6 0 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w12.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 3 4 g e r) (vs_ok w13 (T.isl _) (κU1 n i) 6 0 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w13.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 2 3 g e r) (vs_ok w14 (T.isl _) (κU1 n i) 6 1 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w14.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 2 4 g e r) (vs_ok w15 (T.isl _) (κU1 n i) 6 1 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w15.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 3 4 g e r) (vs_ok w16 (T.isl _) (κU1 n i) 6 1 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w16.1 rfl lay (by decide +kernel)
    · exact conv true (vc true 2) (vc_ok hx (T.isl _) (T.anti _) (by omega) (κU1 n i) 6 2 mono top (by omega) rfl rfl rfl) hx.1 rfl lay (by decide +kernel)
    · exact conv false (vc false 2) (vc_ok hy (T.isl _) (T.anti _) (by omega) (κU1 n i) 6 2 mono top (by omega) rfl rfl rfl) hy.1 rfl lay (by decide +kernel)
  choose! m hm using hw
  have hr : Pr (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) (2 * n - 1) 16 := by unfold Pr; omega
  have c1 : ∀ p < 19, ∀ t, 2 * 0 + 3 ≤ t → t ≤ 2 * (i - 1) + 1 → b (pt p) t = b (pt p) (2 * 0 + 3) := by
    intro p hp
    interval_cases p
    · exact w0.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w1.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w2.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w3.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w4.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w5.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w6.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w7.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w8.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w9.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w10.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w11.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w12.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w13.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w14.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w15.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w16.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact hx.const (T.isl _) (T.anti _) (by omega) (A := 0) (B := i - 1) (by omega) (by omega) (by omega)
    · exact hy.const (T.isl _) (T.anti _) (by omega) (A := 0) (B := i - 1) (by omega) (by omega) (by omega)
  have c2 : ∀ p < 19, ∀ t, 2 * n - 1 ≤ t → t ≤ 2 * n - 1 → b (pt p) t = b (pt p) (2 * n - 1) := by
    intro p hp
    intro t h1 h2
    rw [show t = 2 * n - 1 by omega]
  have C := mkCf T hr pt m WDU1 (inj_of hm (by decide +kernel)) c1 c2 hm
  have J0 := fun h => (hi_iff (f := b z0) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 8 (i) (hm 0 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w6.p2 w0.p2 ((hi_iff (f := b z6) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 6 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J1 := fun h => (hi_iff (f := b z6) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 6 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w4.p2 w6.p2 ((hi_iff (f := b z4) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 1 (0) (hm 4 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J2 := fun h => (hi_iff (f := b z5) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 5 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w3.p2 w5.p2 ((hi_iff (f := b z3) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 1 (0) (hm 3 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J3 := fun h => (hi_iff (f := b z8) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 14 (n - 2) (hm 8 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w7 w8 ((hi_iff (f := b z7) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 12 (i + 2) (hm 7 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J4 := fun h => (hi_iff (f := b z7) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 8 (i) (hm 7 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w16.p2 w7.p2 ((hi_iff (f := b z16) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 16 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J5 := fun h => (hi_iff (f := b z16) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 16 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w13.p2 w16.p2 ((hi_iff (f := b z13) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 1 (0) (hm 13 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J6 := fun h => (hi_iff (f := b z15) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 15 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w12.p2 w15.p2 ((hi_iff (f := b z12) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 1 (0) (hm 12 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J7 := fun h => (hi_iff (f := b z14) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 14 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w11.p2 w14.p2 ((hi_iff (f := b z11) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 1 (0) (hm 11 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J8 := fun h => (hi_iff (f := b z1) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 14 (n - 2) (hm 1 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w0 w1 ((hi_iff (f := b z0) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 12 (i + 2) (hm 0 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  exact certU1 C J0 J1 J2 J3 J4 J5 J6 J7 J8
/-! ### Case U0: i + 4 = n -/

def WDU0 : List ℕ := [6655, 7167, 4607, 5119, 14847, 15359, 12799, 13311, 7683, 7687, 7171, 7175, 15875, 15879, 15363, 15367, 6147, 6151, 4099, 4103, 14339, 14343, 12291, 12295, 7807, 7935, 7295, 7423, 15999, 16127, 15487, 15615, 6271, 6399, 4223, 4351, 14463, 14591, 12415, 12543, 26112, 25600, 28160, 27648, 17920, 17408, 19968, 19456, 31228, 31224, 31740, 31736, 29180, 29176, 29692, 29688, 25084, 25080, 25596, 25592, 16892, 16888, 17404, 17400, 26620, 26616, 28668, 28664, 18428, 18424, 20476, 20472, 31104, 30976, 31616, 31488, 29056, 28928, 29568, 29440, 24960, 24832, 25472, 25344, 16768, 16640, 17280, 17152, 26496, 26368, 28544, 28416, 18304, 18176, 20352, 20224, 3073, 2049, 7169, 6145, 3073, 2049, 7169, 6145, 29694, 30718, 25598, 26622, 29694, 30718, 25598, 26622]

def LEU0 : List ℕ := [0, 0, 0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 4]

def LRU0 : List ℕ := [0, 0, 1, 2, 2, 2, 0, 1, 0, 1, 0, 1, 0, 1, 2]

def κU0 (n i : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => i - 1
  | 2 => i
  | 3 => i + 1
  | _ => i + 2

set_option maxHeartbeats 4000000 in
theorem certU0 {e : ℕ → ℕ → ℕ} {m : ℕ → ℕ} (C : Cf 14 14 WDU0 e m)
    (I0 : hi (WDU0.getD (8 * 11 + m 11) 0) 6 = true → hi (WDU0.getD (8 * 5 + m 5) 0) 8 = true)
    (I1 : hi (WDU0.getD (8 * 8 + m 8) 0) 1 = true → hi (WDU0.getD (8 * 11 + m 11) 0) 6 = true)
    (I2 : hi (WDU0.getD (8 * 4 + m 4) 0) 6 = true → hi (WDU0.getD (8 * 0 + m 0) 0) 8 = true)
    (I3 : hi (WDU0.getD (8 * 2 + m 2) 0) 1 = true → hi (WDU0.getD (8 * 4 + m 4) 0) 6 = true)
    (I4 : hi (WDU0.getD (8 * 1 + m 1) 0) 1 = true → hi (WDU0.getD (8 * 3 + m 3) 0) 6 = true)
    (I5 : hi (WDU0.getD (8 * 6 + m 6) 0) 1 = true → hi (WDU0.getD (8 * 9 + m 9) 0) 6 = true)
    (I6 : hi (WDU0.getD (8 * 7 + m 7) 0) 1 = true → hi (WDU0.getD (8 * 10 + m 10) 0) 6 = true)
    : False := by
  have h1 := sFull C 268435455 0 3 (by decide +kernel)
  have h2 := sW0 C 209 0 (by decide +kernel)
  have h3 := sD C 159390207 h2 h1 (by decide +kernel)
  have h4 := sFull C 268435455 0 13 (by decide +kernel)
  have h5 := sD C 159390207 h2 h4 (by decide +kernel)
  have h6 := sFull C 268435455 1 12 (by decide +kernel)
  have h7 := sW0 C 255 1 (by decide +kernel)
  have h8 := sD C 142548483 h7 h6 (by decide +kernel)
  have h9 := sFull C 268435455 2 12 (by decide +kernel)
  have h10 := sW0 C 243 2 (by decide +kernel)
  have h11 := sD C 167712771 h10 h9 (by decide +kernel)
  have h12 := sFlip C 109045248 h3 (by decide +kernel)
  have h13 := sW0 C 221 3 (by decide +kernel)
  have h14 := sD C 6292992 h13 h12 (by decide +kernel)
  have h15 := sFull C 268435455 5 9 (by decide +kernel)
  have h16 := sW0 C 209 5 (by decide +kernel)
  have h17 := sD C 109045248 h16 h15 (by decide +kernel)
  have h18 := sFull C 268435455 5 10 (by decide +kernel)
  have h19 := sD C 109045248 h16 h18 (by decide +kernel)
  have h20 := sFull C 268435455 5 12 (by decide +kernel)
  have h21 := sD C 109045248 h16 h20 (by decide +kernel)
  have h22 := sFull C 268435455 6 7 (by decide +kernel)
  have h23 := sW0 C 243 6 (by decide +kernel)
  have h24 := sD C 25229820 h23 h22 (by decide +kernel)
  have h25 := sFull C 268435455 6 13 (by decide +kernel)
  have h26 := sD C 25229820 h23 h25 (by decide +kernel)
  have h27 := sFlip C 243205635 h24 (by decide +kernel)
  have h28 := sW0 C 255 7 (by decide +kernel)
  have h29 := sD C 100663296 h28 h27 (by decide +kernel)
  have h30 := sFull C 268435455 7 13 (by decide +kernel)
  have h31 := sD C 125886972 h28 h30 (by decide +kernel)
  have h32 := sFull C 268435455 8 13 (by decide +kernel)
  have h33 := sW0 C 243 8 (by decide +kernel)
  have h34 := sD C 100722684 h33 h32 (by decide +kernel)
  have h35 := sFlip C 159390207 h17 (by decide +kernel)
  have h36 := sW0 C 209 9 (by decide +kernel)
  have h37 := sD C 25172352 h36 h35 (by decide +kernel)
  have h38 := sFull C 268435455 9 12 (by decide +kernel)
  have h39 := sD C 27261312 h36 h38 (by decide +kernel)
  have h40 := sFlip C 159390207 h19 (by decide +kernel)
  have h41 := sW0 C 221 10 (by decide +kernel)
  have h42 := sD C 25166208 h41 h40 (by decide +kernel)
  have h43 := sFlip C 125886972 h8 (by decide +kernel)
  have h44 := sW0 C 221 12 (by decide +kernel)
  have h45 := sD C 75530240 h44 h43 (by decide +kernel)
  have h46 := sFlip C 100722684 h11 (by decide +kernel)
  have h47 := sD C 67142656 h44 h46 (by decide +kernel)
  have h48 := sFlip C 159390207 h21 (by decide +kernel)
  have h49 := sD C 142608384 h44 h48 (by decide +kernel)
  have h50 := sFlip C 241174143 h39 (by decide +kernel)
  have h51 := sD C 207619072 h44 h50 (by decide +kernel)
  have h52 := sFlip C 109045248 h5 (by decide +kernel)
  have h53 := sW0 C 221 13 (by decide +kernel)
  have h54 := sD C 33563136 h53 h52 (by decide +kernel)
  have h55 := sFlip C 243205635 h26 (by decide +kernel)
  have h56 := sD C 33554946 h53 h55 (by decide +kernel)
  have h57 := sFlip C 142548483 h31 (by decide +kernel)
  have h58 := sD C 4610 h53 h57 (by decide +kernel)
  have h59 := sFlip C 167712771 h34 (by decide +kernel)
  have h60 := sD C 16781314 h53 h59 (by decide +kernel)
  have h61 := sFlip C 33563136 h49 (by decide +kernel)
  have h62 := sW C 81 12 h16 h61 (by decide +kernel)
  have h63 := sFlip C 106956288 h37 (by decide +kernel)
  have h64 := sD C 102761984 h62 h63 (by decide +kernel)
  have h65 := sFlip C 6292992 h42 (by decide +kernel)
  have h66 := sD C 2098688 h62 h65 (by decide +kernel)
  have h67 := sW0 C 243 11 (by decide +kernel)
  have h68 := sJ C 81 I0 h67 h62 (by decide +kernel)
  have h69 := sJ C 81 I1 h33 h68 (by decide +kernel)
  have h70 := sFlip C 67142656 h60 (by decide +kernel)
  have h71 := sD C 67109888 h69 h70 (by decide +kernel)
  have h72 := sFlip C 16781312 h71 (by decide +kernel)
  have h73 := sW C 85 8 h53 h72 (by decide +kernel)
  have h74 := sD C 33562624 h73 h54 (by decide +kernel)
  have h75 := sD C 33554434 h73 h56 (by decide +kernel)
  have h76 := sD C 4098 h73 h58 (by decide +kernel)
  have h77 := sFlip C 134219776 h74 (by decide +kernel)
  have h78 := sW C 17 13 h2 h77 (by decide +kernel)
  have h79 := sFlip C 25166208 h14 (by decide +kernel)
  have h80 := sD C 8388736 h78 h79 (by decide +kernel)
  have h81 := sW0 C 243 4 (by decide +kernel)
  have h82 := sJ C 81 I2 h81 h78 (by decide +kernel)
  have h83 := sJ C 81 I3 h10 h82 (by decide +kernel)
  have h84 := sFlip C 16781314 h47 (by decide +kernel)
  have h85 := sD C 16781312 h83 h84 (by decide +kernel)
  have h86 := sFlip C 2097664 h80 (by decide +kernel)
  have h87 := sW C 85 0 h13 h86 (by decide +kernel)
  have h88 := sJ C 85 I4 h7 h87 (by decide +kernel)
  have h89 := sFlip C 4610 h45 (by decide +kernel)
  have h90 := sD C 4608 h88 h89 (by decide +kernel)
  have h91 := sFlip C 75497472 h90 (by decide +kernel)
  have h92 := sW C 153 1 h44 h91 (by decide +kernel)
  have h93 := sFlip C 67109888 h85 (by decide +kernel)
  have h94 := sW C 17 2 h92 h93 (by decide +kernel)
  have h95 := sD C 134217728 h94 h49 (by decide +kernel)
  have h96 := sFlip C 8192 h95 (by decide +kernel)
  have h97 := sW C 1 12 h62 h96 (by decide +kernel)
  have h98 := sFlip C 25172096 h64 (by decide +kernel)
  have h99 := sT C 25168000 h96 h51 h98 (by decide +kernel)
  have h100 := sFlip C 35653120 h99 (by decide +kernel)
  have h101 := sD C 35652096 h97 h100 (by decide +kernel)
  have h102 := sD C 2097664 h97 h66 (by decide +kernel)
  have h103 := sFlip C 8390784 h101 (by decide +kernel)
  have h104 := sW C 81 5 h36 h103 (by decide +kernel)
  have h105 := sJ C 81 I5 h23 h104 (by decide +kernel)
  have h106 := sFlip C 34816 h75 (by decide +kernel)
  have h107 := sD C 2048 h105 h106 (by decide +kernel)
  have h108 := sFlip C 8388736 h102 (by decide +kernel)
  have h109 := sW C 85 5 h41 h108 (by decide +kernel)
  have h110 := sJ C 85 I6 h28 h109 (by decide +kernel)
  have h111 := sFlip C 67141632 h76 (by decide +kernel)
  have h112 := sD C 67108864 h110 h111 (by decide +kernel)
  have h113 := sFlip C 6144 h29 (by decide +kernel)
  have h114 := sFlip C 33554432 h107 (by decide +kernel)
  have h115 := sT C 0 h112 h114 h113 (by decide +kernel)
  exact tb0 _ h115

set_option maxHeartbeats 4000000 in
theorem caseU0 {n N i : ℕ} {d : Fin N → Fin N → ℕ} {b : Fin N → ℕ → Bool} (T : Pts (2 * n - 1) N d b)
    (hn : 10 ≤ n) (hc : i + 4 = n)
    (hf : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → i ≤ u → v ≤ i + 2 → ¬ (s = true ∧ ((v = i + 1 ∧ k < i) ∨ (u = i + 1 ∧ i + 2 < k))) → ∃ x, Wd n s u v k (b x))
    {x y : Fin N} (hx : Wc n true i (b x)) (hy : Wc n false i (b y)) : False := by
  have mono : ∀ e e', e < 5 → e' < 5 → (κU0 n i e < κU0 n i e' ↔ e < e') := by
    intro e e' h h'
    interval_cases e <;> interval_cases e' <;> simp only [κU0] <;> omega
  have top : ∀ e < 5, κU0 n i e < n - 1 := by
    intro e h
    interval_cases e <;> simp only [κU0] <;> omega
  have lay : ∀ t, 1 ≤ t → t ≤ 14 → LEU0.getD t 0 < 5 ∧ LRU0.getD t 0 ≤ 2 ∧
      psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) t = 2 * κU0 n i (LEU0.getD t 0) + 1 + LRU0.getD t 0 := by
    intro t h1 h2
    interval_cases t
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 1 = 2 * (0) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 2 = 2 * (0) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 3 = 2 * (0) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 4 = 2 * (0) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 5 = 2 * (0) + 1 + 2
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 6 = 2 * (i - 1) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 7 = 2 * (i - 1) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 8 = 2 * (i) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 9 = 2 * (i) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 10 = 2 * (i + 1) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 11 = 2 * (i + 1) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 12 = 2 * (i + 2) + 1 + 0
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 13 = 2 * (i + 2) + 1 + 1
      unfold psi; split_ifs <;> omega
    · refine ⟨by decide, by decide, ?_⟩
      show psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) 14 = 2 * (i + 2) + 1 + 2
      unfold psi; split_ifs <;> omega
  obtain ⟨z0, w0⟩ := hf true (i) (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  obtain ⟨z1, w1'⟩ := hf true (i) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w1 := w1'.q1
  obtain ⟨z2, w2'⟩ := hf true (i + 1) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w2 := w2'.q1
  obtain ⟨z3, w3'⟩ := hf true (i) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w3 := w3'.q1
  obtain ⟨z4, w4'⟩ := hf true (i + 1) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => by have := h.2; omega)
  have w4 := w4'.q1
  obtain ⟨z5, w5⟩ := hf false (i) (i + 1) (i + 2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  obtain ⟨z6, w6'⟩ := hf false (i) (i + 1) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w6 := w6'.q1
  obtain ⟨z7, w7'⟩ := hf false (i) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w7 := w7'.q1
  obtain ⟨z8, w8'⟩ := hf false (i + 1) (i + 2) (0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w8 := w8'.q1
  obtain ⟨z9, w9'⟩ := hf false (i) (i + 1) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w9 := w9'.q1
  obtain ⟨z10, w10'⟩ := hf false (i) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w10 := w10'.q1
  obtain ⟨z11, w11'⟩ := hf false (i + 1) (i + 2) (i - 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun h => absurd h.1 (by decide))
  have w11 := w11'.q1
  let pt : ℕ → Fin N := fun p => [z0, z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, x, y].getD p x
  have hw : ∀ p < 14, ∃ g < 8, ∀ t ≤ 14, b (pt p) (psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) t) = tb (WDU0.getD (8 * p + g) 0) t := by
    intro p hp
    interval_cases p
    · exact conv true (fun g e r => vs true 2 3 4 g e r) (vs_ok w0 (T.isl _) (κU0 n i) 5 2 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w0.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 2 4 g e r) (vs_ok w1 (T.isl _) (κU0 n i) 5 0 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w1.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 0 3 4 g e r) (vs_ok w2 (T.isl _) (κU0 n i) 5 0 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w2.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 1 2 4 g e r) (vs_ok w3 (T.isl _) (κU0 n i) 5 1 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w3.1 rfl lay (by decide +kernel)
    · exact conv true (fun g e r => vs true 1 3 4 g e r) (vs_ok w4 (T.isl _) (κU0 n i) 5 1 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w4.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 2 3 4 g e r) (vs_ok w5 (T.isl _) (κU0 n i) 5 2 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w5.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 2 3 g e r) (vs_ok w6 (T.isl _) (κU0 n i) 5 0 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w6.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 2 4 g e r) (vs_ok w7 (T.isl _) (κU0 n i) 5 0 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w7.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 0 3 4 g e r) (vs_ok w8 (T.isl _) (κU0 n i) 5 0 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w8.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 2 3 g e r) (vs_ok w9 (T.isl _) (κU0 n i) 5 1 2 3 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w9.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 2 4 g e r) (vs_ok w10 (T.isl _) (κU0 n i) 5 1 2 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w10.1 rfl lay (by decide +kernel)
    · exact conv false (fun g e r => vs false 1 3 4 g e r) (vs_ok w11 (T.isl _) (κU0 n i) 5 1 3 4 mono top (by omega) (by omega) (by omega) rfl rfl rfl (by omega) (by omega)) w11.1 rfl lay (by decide +kernel)
    · exact conv true (vc true 2) (vc_ok hx (T.isl _) (T.anti _) (by omega) (κU0 n i) 5 2 mono top (by omega) rfl rfl rfl) hx.1 rfl lay (by decide +kernel)
    · exact conv false (vc false 2) (vc_ok hy (T.isl _) (T.anti _) (by omega) (κU0 n i) 5 2 mono top (by omega) rfl rfl rfl) hy.1 rfl lay (by decide +kernel)
  choose! m hm using hw
  have hr : Pr (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1) (2 * n - 1) 14 := by unfold Pr; omega
  have c1 : ∀ p < 14, ∀ t, 2 * 0 + 3 ≤ t → t ≤ 2 * (i - 1) + 1 → b (pt p) t = b (pt p) (2 * 0 + 3) := by
    intro p hp
    interval_cases p
    · exact w0.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w1.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w2.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w3.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w4.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w5.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w6.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w7.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w8.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w9.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w10.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact w11.const (T.isl _) (A := 0) (B := i - 1) (by omega) (by omega) (by omega) (by omega)
    · exact hx.const (T.isl _) (T.anti _) (by omega) (A := 0) (B := i - 1) (by omega) (by omega) (by omega)
    · exact hy.const (T.isl _) (T.anti _) (by omega) (A := 0) (B := i - 1) (by omega) (by omega) (by omega)
  have c2 : ∀ p < 14, ∀ t, 2 * n - 1 ≤ t → t ≤ 2 * n - 1 → b (pt p) t = b (pt p) (2 * n - 1) := by
    intro p hp
    intro t h1 h2
    rw [show t = 2 * n - 1 by omega]
  have C := mkCf T hr pt m WDU0 (inj_of hm (by decide +kernel)) c1 c2 hm
  have J0 := fun h => (hi_iff (f := b z5) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 8 (i) (hm 5 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w11.p2 w5.p2 ((hi_iff (f := b z11) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 11 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J1 := fun h => (hi_iff (f := b z11) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 11 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w8.p2 w11.p2 ((hi_iff (f := b z8) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 1 (0) (hm 8 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J2 := fun h => (hi_iff (f := b z0) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 8 (i) (hm 0 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w4.p2 w0.p2 ((hi_iff (f := b z4) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 4 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J3 := fun h => (hi_iff (f := b z4) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 4 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i + 1) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w2.p2 w4.p2 ((hi_iff (f := b z2) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 1 (0) (hm 2 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J4 := fun h => (hi_iff (f := b z3) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 3 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w1.p2 w3.p2 ((hi_iff (f := b z1) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 1 (0) (hm 1 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J5 := fun h => (hi_iff (f := b z9) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 9 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 1) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w6.p2 w9.p2 ((hi_iff (f := b z6) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 1 (0) (hm 6 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  have J6 := fun h => (hi_iff (f := b z10) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 6 (i - 1) (hm 10 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mpr (chain T hf (u := i) (v := i + 2) (by omega) (by omega) (by intro m h1 h2 h; first | exact absurd h.1 (by decide) | (have := h.2; omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) w7.p2 w10.p2 ((hi_iff (f := b z7) (ψ := psi (3) (2 * 0 + 3) (2 * (i - 1) + 1) (0) (2 * n - 1) (2 * n - 1)) 1 (0) (hm 7 (by omega)).2 (by omega) (by unfold psi; split_ifs <;> omega) (by unfold psi; split_ifs <;> omega)).mp h))
  exact certU0 C J0 J1 J2 J3 J4 J5 J6
end OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1

open OMA.P_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Erdos504_erdos_504_variants_sendov_R1_H1_R2_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro n N hn d b K W bd rev tri anti isl fit _ i hi full x y h
  obtain ⟨x0, x1, y0, y1, w⟩ := h
  have T : Pts (2 * n - 1) N d b := by
    refine ⟨bd, rev, ?_, anti, isl, fit⟩
    intro x y z h1 h2 h3
    have h := tri x y z h1 h2 h3
    simp only [tn_ite]
    exact h
  have hf : ∀ (s : Bool) (u v k : ℕ), u < v → v < n - 1 → k < n - 1 → k ≠ u → k ≠ v → i ≤ u → v ≤ i + 2 → ¬ (s = true ∧ ((v = i + 1 ∧ k < i) ∨ (u = i + 1 ∧ i + 2 < k))) → ∃ x, Wd n s u v k (b x) := full
  have hx : Wc n true i (b x) := ⟨x0, x1, fun m hm => by rw [(w m hm).1]; simp⟩
  have hy : Wc n false i (b y) := ⟨y0, y1, fun m hm => by rw [(w m hm).2]; simp⟩
  rcases (show i = 0 ∨ i = 1 ∨ (2 ≤ i ∧ i + 5 < n) ∨ i + 5 = n ∨ i + 4 = n by omega) with c | c | c | c | c
  · exact caseL0 T hn c hf hx hy
  · exact caseL1 T hn c hf hx hy
  · exact caseG T hn c hf hx hy
  · exact caseU1 T hn c hf hx hy
  · exact caseU0 T hn c hf hx hy
